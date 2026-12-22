module Agda2Hs.Compile.Utils where

import Control.Arrow ( Arrow((***)) )
import Control.Monad.Reader
import Control.Monad.Writer ( tell )
import Control.Monad.State ( modify )
import Data.IORef
import Data.List ( isPrefixOf, stripPrefix )
import qualified Data.Map as M
import Data.String ( IsString(..) )
import Data.Set ( Set )
import qualified Data.Set as S

import GHC.Stack (HasCallStack)

import qualified Language.Haskell.Exts as Hs

import System.FilePath ( (</>) )

import Agda.Compiler.Backend hiding ( Args, Strict, Strictness )
import Agda.Compiler.Common ( compileDir )

import Agda.Syntax.Common
import qualified Agda.Syntax.Concrete.Name as C
import Agda.Syntax.Internal
import Agda.Syntax.Internal.Generic ( foldTerm )
import Agda.Syntax.Position ( Range, noRange )
import Agda.Syntax.Scope.Base
import Agda.Syntax.Scope.Monad ( bindVariable )
import Agda.Syntax.TopLevelModuleName
import Agda.Syntax.Common.Pretty ( prettyShow )

import Agda.TypeChecking.Level ( isLevelType )
import Agda.TypeChecking.Pretty ( Doc, (<+>), text, PrettyTCM(..), pretty )
import Agda.TypeChecking.Records ( isRecordConstructor, getRecordOfField )
import Agda.TypeChecking.Reduce ( reduce )
import Agda.TypeChecking.Substitute ( Subst, TelV(TelV) )
import Agda.TypeChecking.Telescope ( telView )
import Agda.TypeChecking.Warnings ( MonadWarning, warning )

import Agda.Utils.Haskell.Syntax ( Strictness(..) )
import Agda.Utils.Either
import Agda.Utils.Maybe
import qualified Agda.Utils.Maybe.Strict as Strict
import Agda.Utils.Monad
import Agda.Utils.Singleton
import Agda.Utils.Tuple.Strict ( Pair(..) )

import Agda2Hs.AgdaUtils ( (~~), isPublicName, isExportedFromDefiningModule, getTopLevelModuleForModuleName )
import Agda2Hs.Compile.Types
import Agda2Hs.Pragma
import qualified Data.List as L
import Agda.Utils.Impossible ( __IMPOSSIBLE__ )

import Agda2Hs.Language.Haskell.Utils
  ( validVarName, validTypeName, validConName, hsName, hsModuleName, eApp )

agda2hsError :: (HasCallStack, MonadTCError m) => Doc -> m a
agda2hsError msg = typeError $ CustomBackendError "agda2hs" msg

agda2hsErrorM :: (HasCallStack, MonadTCError m) => m Doc -> m a
agda2hsErrorM msg = agda2hsError =<< msg

agda2hsStringError :: (HasCallStack, MonadTCError m) => String -> m a
agda2hsStringError = agda2hsError . fromString

agda2hsWarning :: (HasCallStack, MonadWarning m) => Doc -> m ()
agda2hsWarning msg = warning $ CustomBackendWarning "agda2hs" msg

agda2hsWarningM :: (HasCallStack, MonadWarning m) => m Doc -> m ()
agda2hsWarningM msg = agda2hsWarning =<< msg


data HsModuleKind
  = PrimModule
  | HsModule
  | AgdaModule
  deriving (Eq)

-- | Primitive modules provided by the agda2hs library.
-- None of those (and none of their children) will get processed.
primModules =
  [ "Agda.Builtin"
  , "Agda.Primitive"
  , "Haskell.Prim"
  , "Haskell.Prelude"
  ]

hsModuleKind :: TopLevelModuleName -> HsModuleKind
hsModuleKind = moduleKindOfName . prettyShow

-- | The kind of a module, given its (printed) name. Also works for submodules,
--   as only the prefix of the name matters.
moduleKindOfName :: String -> HsModuleKind
moduleKindOfName ppmod
  | any (`isPrefixOf` ppmod) primModules = PrimModule
  | "Haskell." `isPrefixOf` ppmod        = HsModule
  | otherwise                            = AgdaModule

dropHaskellPrefix :: Hs.ModuleName () -> Hs.ModuleName ()
dropHaskellPrefix (Hs.ModuleName l s) =
  Hs.ModuleName l $ fromMaybe s $ stripPrefix "Haskell." s

concatUnzip :: [([a], [b])] -> ([a], [b])
concatUnzip = (concat *** concat) . unzip

infixr 0 /\, \/
(/\), (\/) :: (a -> Bool) -> (a -> Bool) -> a -> Bool
f /\ g = \x -> f x && g x
f \/ g = \x -> f x || g x

toDataTarget :: DataTarget -> Hs.DataOrNew ()
toDataTarget ToNewType = Hs.NewType ()
toDataTarget ToData    = Hs.DataType ()
toDataTarget ToGadt    = Hs.DataType ()

showTCM :: PrettyTCM a => a -> C String
showTCM x = liftTCM $ show <$> prettyTCM x

setCurrentRangeQ :: QName -> C a -> C a
setCurrentRangeQ = setCurrentRange . nameBindingSite . qnameName

freshString :: String -> C String
freshString s = liftTCM $ do
  scope <- getScope
  ctxNames <- map (prettyShow . nameConcrete) <$> getContextNames
  let freshName = L.uncons $ filter (isFresh scope ctxNames) $ s : map (\i -> s ++ show i) [0..]
  return (maybe __IMPOSSIBLE__ fst freshName)
  where
    dummyName s = C.QName $ C.Name noRange C.NotInScope $ singleton $ C.Id s
    isFresh scope ctxNames s =
      null (scopeLookup (dummyName s) scope :: [AbstractName]) &&
      notElem s ctxNames

makeList :: C Doc -> Term -> C [Term]
makeList = makeList' "Agda.Builtin.List.List.[]" "Agda.Builtin.List.List._∷_"

makeList' :: String -> String -> C Doc -> Term -> C [Term]
makeList' nil cons err v = do
  v <- reduce v
  case v of
    Con c _ es
      | []      <- vis es, conName c ~~ nil  -> return []
      | [x, xs] <- vis es, conName c ~~ cons -> (x :) <$> makeList' nil cons err xs
    _ -> agda2hsErrorM err
  where
    vis es = [ unArg a | Apply a <- es, visible a ]

makeListP' :: String -> String -> C Doc -> DeBruijnPattern -> C [DeBruijnPattern]
makeListP' nil cons err p = do
  case p of
    ConP c _ ps
      | []      <- vis ps, conName c ~~ nil  -> return []
      | [x, xs] <- vis ps, conName c ~~ cons -> (x :) <$> makeListP' nil cons err xs
    _ -> agda2hsErrorM err
  where
    vis ps = [ namedArg p | p <- ps, visible p ]

-- When going under a binder we need to update the scope as well as the context in order to get
-- correct printing of variable names (Issue #14).
bindVar :: Int -> C ()
bindVar i = do
  x <- nameOfBV i
  liftTCM $ bindVariable LambdaBound (nameConcrete x) x

underAbstr  :: Subst a => Dom Type -> Abs a -> (a -> C b) -> C b
underAbstr = underAbstraction' KeepNames

underAbstr_ :: Subst a => Abs a -> (a -> C b) -> C b
underAbstr_ = underAbstr __DUMMY_DOM__

isPropSort :: Sort -> C Bool
isPropSort s = reduce s <&> \case
  Prop _ -> True
  _      -> False


-- Determine whether it is ok to erase arguments of this type,
-- even in the absence of an erasure annotation.
canErase :: Type -> C Bool
canErase a = do
  TelV tel b <- telView a
  addContext tel $ orM
    [ isErasedBaseType (unEl b)
    , isPropSort (getSort b)            -- _ : Prop
    ]

isErasedBaseType :: Term -> C Bool
isErasedBaseType x = orM
  [ isLevelType b                       -- Level
  , isJust <$> isSizeType b             -- Size
  ]
  where b = El __DUMMY_SORT__ x

-- | The Haskell name of an Agda name, ignoring module qualification.
-- We use the canonical name rather than the concrete name so that a renamed
-- reference (e.g. @monusNat@ for @Agda.Builtin.Nat._-_@) compiles to the name
-- of the original definition. See Issue #529.
compileName :: Name -> Hs.Name ()
compileName = hsName . prettyShow . nameCanonical

hasCompilePragma :: QName -> C Bool
hasCompilePragma q = (/= NoPragma) <$> processPragma q

-- | Check whether a record field is exported from the module that defines its
-- record. Otherwise the Haskell selector, if generated at all, is not part of
-- the module's interface and a projection of the field is rejected.
isExportedProjection :: QName -> C Bool
isExportedProjection = liftTCM . isExportedFromDefiningModule

-- Exploits the fact that the name of the record type and the name of the record module are the
-- same, including the unique name ids.
isClassFunction :: QName -> C Bool
isClassFunction = isClassModule . qnameModule

isClassModule :: ModuleName -> C Bool
isClassModule m
  | null $ mnameToList m = return False
  | otherwise            = do
    minRec <- asks minRecordName
    if Just m == minRec then return True else isClassName (mnameToQName m)

-- | Check whether a pragma compiles a record to a Haskell type class.
isClassPragma :: ParsedPragma -> Bool
isClassPragma = \case
  ClassPragma{}         -> True
  ExistingClassPragma{} -> True
  _                     -> False

-- | Check if the given name corresponds to a type class in Haskell.
isClassName :: (MonadTCM m) => QName -> m Bool
isClassName q = liftTCM (getConstInfo' q) >>= \case
  Right Defn{defName = r, theDef = Record{}} ->
    -- It would be nicer if we remembered this from when we looked at the record the first time.
    isClassPragma <$> processPragma r
  _                       -> return False

-- | Check if the given type corresponds to a class constraint in Haskell.
isClassType :: Type -> C Bool
isClassType a = do
  TelV _ t <- telView a
  case unEl t of
    Def cl _ -> isClassName cl
    _        -> return False

-- | Check if the given type corresponds to the Agda built-in equality.
isBuiltinEqualityType :: Type -> C Bool
isBuiltinEqualityType a = do
  TelV _ t <- telView a
  case unEl t of
    Def f _ -> do
      name <- getBuiltinName' builtinEquality
      return $ Just f == name
    _ -> return False

-- Drops the last (record) module for typeclass methods
dropClassModule :: ModuleName -> C ModuleName
dropClassModule m@(MName ns) = isClassModule m >>= \case
  True  -> dropClassModule $ MName $ init ns
  False -> return m

-- Gets the path of the Haskell file to be generated
moduleFileName :: Options -> TopLevelModuleName -> TCM FilePath
moduleFileName opts name = do
  outDir <- compileDir
  return $ fromMaybe outDir (optOutDir opts) </> moduleNameToFileName name "hs"

getDefAndPragma :: QName -> C (Definition, ParsedPragma)
getDefAndPragma q = do
  def <- getConstInfo q
  pgm <- processPragma $ defName def
  return (def, pgm)

getPragma :: QName -> C ParsedPragma
getPragma q = snd <$> getDefAndPragma q

isUnboxRecord :: QName -> C (Maybe UnboxMode)
isUnboxRecord q = getPragma q <&> \case
  UnboxPragma mode -> Just mode
  _ -> Nothing

isUnboxConstructor :: QName -> C (Maybe UnboxMode)
isUnboxConstructor q =
  caseMaybeM (isRecordConstructor q) (return Nothing) $ isUnboxRecord . fst

isUnboxProjection :: QName -> C (Maybe UnboxMode)
isUnboxProjection q =
  caseMaybeM (liftTCM $ getRecordOfField q) (return Nothing) isUnboxRecord

unboxModeStrictness :: UnboxMode -> Strictness
unboxModeStrictness UnboxLazy   = Lazy
unboxModeStrictness UnboxStrict = Strict

isTupleRecord :: QName -> C (Maybe Hs.Boxed)
isTupleRecord q = getPragma q <&> \case
  TuplePragma b -> Just b
  _ -> Nothing

isTupleConstructor :: QName -> C (Maybe Hs.Boxed)
isTupleConstructor q =
  caseMaybeM (isRecordConstructor q) (return Nothing) $ isTupleRecord . fst

isTupleProjection :: QName -> C (Maybe Hs.Boxed)
isTupleProjection q =
  caseMaybeM (liftTCM $ getRecordOfField q) (return Nothing) isTupleRecord

isTransparentFunction :: QName -> C Bool
isTransparentFunction q = (== TransparentPragma) <$> getPragma q

getInlineSymbols :: C (Set QName)
getInlineSymbols = do
  ilSetRef <- asks $ inlineSymbols . globalEnv
  liftIO $ readIORef ilSetRef

debugInlineSymbols :: C ()
debugInlineSymbols = do
  ilSetRef <- asks $ inlineSymbols . globalEnv
  ilSet <- liftIO $ readIORef ilSetRef
  reportSDoc "agda2hs.compile.inline" 50 $ text $
    show $ map prettyShow $ S.toList ilSet

isInlinedFunction :: QName -> C Bool
isInlinedFunction q = S.member q <$> getInlineSymbols

addInlineSymbols :: [QName] -> C ()
addInlineSymbols qs = do
  reportSDoc "agda2hs.compile.inline" 15 $
    "Adding inline rules for" <+> pretty qs
  ilSetRef <- asks $ inlineSymbols . globalEnv
  liftIO $ modifyIORef ilSetRef $ \s -> foldr S.insert s qs


debugCompileToMap :: C ()
debugCompileToMap = do
  ctMapRef <- asks $ compileToMap . globalEnv
  ctMap <- liftIO $ readIORef ctMapRef
  reportSDoc "agda2hs.compile.to" 50 $ text $
    show $ map (\(x,y) -> prettyShow x ++ " |-> " ++ prettyShow y) $ M.toList ctMap

getCompileToName :: QName -> C (Maybe QName)
getCompileToName q = do
  reportSDoc "agda2hs.compile.to" 35 $ text $
    "Checking if there is a compile-to rule for " <> prettyShow q
  debugCompileToMap
  M.lookup q <$> getCompileToMap

-- | The recorded compile-to rules, mapping a name to the name it is compiled
--   to.
getCompileToMap :: C (M.Map QName QName)
getCompileToMap = do
  ctMapRef <- asks $ compileToMap . globalEnv
  liftIO $ readIORef ctMapRef

addCompileToName :: QName -> QName -> C ()
addCompileToName q r = do
  reportSDoc "agda2hs.compile.to" 15 $ text $
    "Adding rule to compile " <> prettyShow q <>
    " to " <> prettyShow r
  debugCompileToMap
  ctMapRef <- asks $ compileToMap . globalEnv
  liftIO $ modifyIORef ctMapRef $ M.insert q r
  debugCompileToMap

-- | Record the compile-to mapping for a datatype, including the mappings
--   of its constructors to those of the target datatype.
--   Assumes the two datatypes have already been validated to be compatible.
recordCompileToData :: QName -> QName -> C ()
recordCompileToData d r = do
  addCompileToName d r
  ddef <- getConstInfo d
  rdef <- getConstInfo r
  forM_ (zip (dataCons $ theDef ddef) (dataCons $ theDef rdef)) $ \(c1, c2) ->
    addCompileToName c1 c2

-- | If the type of an instance is compiled to another Haskell type, either
--   because it has a compile-to pragma or because it is an unboxed or tuple
--   record, return that type. Instances for such types must themselves have a
--   compile-to pragma so that agda2hs can check that they are consistent with
--   the instance of the target type.
instanceCompileToType :: Definition -> C (Maybe QName)
instanceCompileToType def = do
  TelV _ t <- telView (defType def)
  -- 'compiledAway' checks whether a name is compiled to another Haskell type,
  -- either via a compile-to pragma or because it is an unboxed or tuple record.
  let compiledAway q = orM
        [ isJust <$> getCompileToName q
        , isJust <$> isUnboxRecord q
        , isJust <$> isTupleRecord q
        ]
      -- Keep the first name that is compiled away, in the order in which the
      -- names occur in the type.
      go []       = pure Nothing
      go (q : qs) = ifM (compiledAway q) (pure $ Just q) (go qs)
  go $ foldTerm (\case Def q _ -> [q]; _ -> []) t

-- | Raise an error for an instance that is compiled to Haskell but is for a
--   type that is itself compiled to another Haskell type. Such an instance must
--   be given a compile-to pragma so that agda2hs can check that it is
--   consistent with the instance of the target type.
requireCompileToInstancePragma :: Definition -> C ()
requireCompileToInstancePragma def =
  -- Instances from primitive or Haskell modules are trusted to match the
  -- Haskell definitions and are never compiled, so they do not need a pragma.
  when (isCompiledModule (qnameModule $ defName def)) $
    whenM (isNothing <$> getCompileToName (defName def)) $
      whenJustM (instanceCompileToType def) $ \t -> agda2hsErrorM $
        "The instance" <+> prettyTCM (defName def) <+> "is for the type" <+> prettyTCM t
          <+> "which is compiled to another Haskell type, so it must also have a"
          <+> "`to` pragma."

-- | Require that an instance defined in a compiled module has a COMPILE
--   pragma, so that a corresponding Haskell instance is generated, derived,
--   bound to an existing Haskell definition, or redirected via a compile-to
--   pragma. Instances from primitive or Haskell modules are trusted instead.
requireCompilePragmaForInstance :: Definition -> C ()
requireCompilePragmaForInstance def =
  when (isCompiledModule (qnameModule $ defName def)) $
    processPragma (defName def) >>= \case
      DefaultPragma{} -> return ()
      DerivePragma{}  -> return ()
      CompileToPragma{} -> return ()
      ExistingPragma  -> return ()
      NoPragma -> agda2hsErrorM $
        "The instance" <+> prettyTCM (defName def)
          <+> "is used in compiled code, but it has no COMPILE pragma, so no"
          <+> "corresponding Haskell instance is generated. Add a COMPILE"
          <+> "pragma to the instance."
      _ -> agda2hsErrorM $
        "The instance" <+> prettyTCM (defName def)
          <+> "has a COMPILE pragma that does not generate a Haskell instance."

-- | Whether agda2hs compiles code for the given module. Definitions in
--   primitive or Haskell modules (such as the Prelude) are trusted instead.
isCompiledModule :: ModuleName -> Bool
isCompiledModule m = moduleKindOfName (prettyShow m) == AgdaModule

withNestedType :: C a -> C a
withNestedType = local $ \e -> e { isNestedInType = True }

-- | Run a computation in the context of the module where the given definition
--   is defined, so that its local definitions and scope are available. The
--   type-checking state is restored afterwards, so the module and scope do not
--   leak out of the computation.
withModuleOf :: QName -> C a -> C a
withModuleOf q act = do
  let m = qnameModule q
  tlm <- liftTCM $ getTopLevelModuleForModuleName m
  liftTCM (getVisitedModule tlm) >>= \case
    Nothing -> act
    Just mi -> localCState $ do
      liftTCM $ setTCLens stCurrentModule (Strict.Just (m :!: tlm))
      liftTCM $ setScope (iInsideScope $ miInterface mi)
      local (\e -> e { currModule = tlm }) act

compileLocal :: C a -> C a
compileLocal = local $ \e -> e { compilingLocal = True }

addWhereModule :: ModuleName  -> C a -> C a
addWhereModule mName = local $ \e -> e { whereModules = mName : whereModules e }

modifyLCase :: (Int -> Int) -> CompileState -> CompileState
modifyLCase f (CompileState {lcaseUsed = n}) = CompileState {lcaseUsed = f n}

incrementLCase, decrementLCase :: C ()
incrementLCase = modify $ modifyLCase (+ 1)
decrementLCase = modify $ modifyLCase (\n -> n - 1)

-- Always construct lambda cases with this function.
hsLCase :: [Hs.Alt ()] -> C (Hs.Exp ())
hsLCase = (incrementLCase >>) . return . Hs.LCase ()

ensureNoLocals :: String -> C ()
ensureNoLocals msg = unlessM (null <$> asks locals) $ agda2hsStringError msg

withLocals :: LocalDecls -> C a -> C a
withLocals ls = local $ \e -> e { locals = ls }

checkValidVarName :: Hs.Name () -> C ()
checkValidVarName x = whenM doNameCheck $ unless (validVarName x) $ agda2hsErrorM $ do
  text "Invalid name for Haskell variable: " <+> text (Hs.prettyPrint x)

checkValidTyVarName :: Hs.Name () -> C ()
checkValidTyVarName x = whenM doNameCheck $ unless (validVarName x) $ agda2hsErrorM $ do
  text "Invalid name for Haskell type variable: " <+> text (Hs.prettyPrint x)

checkValidFunName :: Hs.Name () -> C ()
checkValidFunName x = whenM doNameCheck $ unless (validVarName x) $ agda2hsErrorM $ do
  text "Invalid name for Haskell function: " <+> text (Hs.prettyPrint x)

checkValidTypeName :: Hs.Name () -> C ()
checkValidTypeName x = whenM doNameCheck $ unless (validTypeName x) $ agda2hsErrorM $ do
  text "Invalid name for Haskell type: " <+> text (Hs.prettyPrint x)

checkValidConName :: Hs.Name () -> C ()
checkValidConName x = whenM doNameCheck $ unless (validConName x) $ agda2hsErrorM $ do
  text "Invalid name for Haskell constructor: " <+> text (Hs.prettyPrint x)

-- | Set the source range recorded on an import. Ranges are only recorded for
--   ordinary imports since instance imports are never checked for clashes.
setImportRange :: Range -> Import -> Import
setImportRange r (Import mod qual parent name _) = Import mod qual parent name r
setImportRange _ imp@ImportInstances{} = imp

tellImport :: Import -> C ()
tellImport imp = do
  -- The internal syntax does not retain the range of the name that triggers
  -- the import, but the range of the enclosing definition is still available.
  r <- getCurrentRange
  tell $ CompileOutput [setImportRange r imp] [] [] mempty

tellUsedPreludeName :: Hs.Name () -> C ()
tellUsedPreludeName name = tell $ CompileOutput [] [] [] (M.singleton name mempty)

-- | Record a constructor used from the Haskell Prelude, grouped under its
-- parent type so that the generated import is valid Haskell (e.g.
-- @Maybe(Just)@ rather than a standalone @Just@).
tellUsedPreludeConstructor :: Hs.Name () -> Hs.Name () -> C ()
tellUsedPreludeConstructor parent con =
  tell $ CompileOutput [] [] [] (M.singleton parent (S.singleton con))

-- | Construct a Prelude name (e.g. one emitted by a compiler rule) and record
-- that it is used from the Prelude.
hsPreludeName :: String -> C (Hs.Name ())
hsPreludeName s = do
  let n = hsName s
  tellUsedPreludeName n
  pure n

-- | Construct a variable referring to a Prelude name, recording its use.
hsPreludeVar :: String -> C (Hs.Exp ())
hsPreludeVar s = do
  n <- hsPreludeName s
  pure $ Hs.Var () (Hs.UnQual () n)

-- | Construct a call to @undefined@, recording its use.
hsPreludeUndefined :: C (Hs.Exp ())
hsPreludeUndefined = hsPreludeVar "undefined"

-- | Construct a call to @error@ with the given message, recording its use.
hsPreludeError :: String -> C (Hs.Exp ())
hsPreludeError s = do
  err <- hsPreludeVar "error"
  pure $ err `eApp` [Hs.strE s]

-- | Construct an unqualified variable from a specific module, recording the
-- import of that name.
hsModuleVar :: String -> String -> C (Hs.Exp ())
hsModuleVar mod s = do
  let n = hsName s
      imp = Import (hsModuleName mod) (Unqualified Nothing) Nothing
              (NamespacedName (Hs.NoNamespace ()) n) noRange
  tellImport imp
  tellTypeOperatorsImport imp
  pure $ Hs.Var () (Hs.UnQual () n)


tellExport :: Export -> C ()
tellExport exp = tell $ CompileOutput [] [exp] [] mempty

tellExtension :: Hs.KnownExtension -> C ()
tellExtension pr = tell $ CompileOutput [] [] [pr] mempty

-- | Enable the language extensions required by a deriving strategy.
enableStrategy :: Maybe (Hs.DerivStrategy ()) -> C ()
enableStrategy Nothing = return ()
enableStrategy (Just s) = do
  tellExtension Hs.DerivingStrategies
  case s of
    Hs.DerivStock ()    -> return () -- is included in GHC
    Hs.DerivAnyclass () -> tellExtension Hs.DeriveAnyClass -- since 7.10.1
    Hs.DerivNewtype ()  -> tellExtension Hs.GeneralizedNewtypeDeriving -- since 6.8.1
    Hs.DerivVia () _    -> tellExtension Hs.DerivingVia -- since 8.6.1

-- | Enable the language extensions required by a list of deriving clauses.
enableDerivingExtensions :: [Hs.Deriving ()] -> C ()
enableDerivingExtensions = mapM_ enableDeriving
  where
    enableDeriving (Hs.Deriving _ strategy _) = enableStrategy strategy

tellUnboxedTuples :: Hs.Boxed -> C ()
tellUnboxedTuples Hs.Boxed = return ()
tellUnboxedTuples Hs.Unboxed = tellExtension $ Hs.UnboxedTuples

tellTypeOperators :: Hs.Name () -> C ()
tellTypeOperators (Hs.Symbol {}) = tellExtension Hs.TypeOperators
tellTypeOperators _ = pure ()

tellTypeOperatorsImport :: Import -> C ()
tellTypeOperatorsImport (Import _ _ parent name _)
  | Just (Hs.TypeNamespace {}) <- nnNamespace <$> parent = tellExtension Hs.TypeOperators
  | Hs.TypeNamespace {} <- nnNamespace name = tellExtension Hs.TypeOperators
tellTypeOperatorsImport _ = pure ()

addPatBang :: UnboxMode -> Hs.Pat () -> C (Hs.Pat ())
addPatBang UnboxStrict p = tellExtension Hs.BangPatterns >>
  return (Hs.PBangPat () p)
addPatBang UnboxLazy   p = return p

addTyBang :: Strictness -> Hs.Type () -> C (Hs.Type ())
addTyBang Strict ty = tellExtension Hs.BangPatterns >>
  return (Hs.TyBang () (Hs.BangedTy ()) (Hs.NoUnpackPragma ()) ty)
addTyBang Lazy   ty = return ty

checkSingleElement :: Hs.Name () -> [b] -> String -> C ()
checkSingleElement name fs s = unless (length fs == 1) $ agda2hsErrorM $ do
  text (s ++ ":") <+> text (Hs.prettyPrint name)

checkNewtypeCon :: Hs.Name () -> [b] -> C ()
checkNewtypeCon name tys =
  checkSingleElement name tys "Newtype must have exactly one field in constructor"

checkFixityLevel :: QName -> FixityLevel -> C (Maybe Int)
checkFixityLevel name Unrelated = pure Nothing
checkFixityLevel name (Related lvl) =
  if lvl /= fromInteger (round lvl) || lvl < 0
    then agda2hsErrorM $ text "Invalid fixity" <+> pretty lvl
                     <+> text "for operator"   <+> prettyTCM name
    else pure (Just (round lvl))

maybePrependFixity :: QName -> Fixity -> C [Hs.Decl ()] -> C [Hs.Decl ()]
maybePrependFixity n f comp | f /= noFixity = do
  hsLvl <- checkFixityLevel n (fixityLevel f)
  let x = compileName (qnameName n)
  let hsAssoc = case fixityAssoc f of
        NonAssoc   -> Hs.AssocNone ()
        LeftAssoc  -> Hs.AssocLeft ()
        RightAssoc -> Hs.AssocRight ()
  (Hs.InfixDecl () hsAssoc hsLvl [Hs.VarOp () x]:) <$> comp
maybePrependFixity n f comp = comp


checkNoAsPatterns :: DeBruijnPattern -> C ()
checkNoAsPatterns = \case
    VarP i _ -> checkPatternInfo i
    DotP i _ -> checkPatternInfo i
    ConP _ cpi ps -> do
      checkPatternInfo $ conPInfo cpi
      forM_ ps $ checkNoAsPatterns . namedArg
    LitP i _ -> checkPatternInfo $ litPInfo i
    ProjP{} -> return ()
    IApplyP i _ _ _ -> checkPatternInfo i
    DefP i _ ps -> do
      checkPatternInfo i
      forM_ ps $ checkNoAsPatterns . namedArg
  where
    checkPatternInfo :: PatternInfo -> C ()
    checkPatternInfo i = unless (null $ patAsNames i) $
      agda2hsError "not supported: as patterns"

noWriteImports :: C a -> C a
noWriteImports = local $ \e -> e { writeImports = False }

-- | There are places we want to suppress adding exports e.g.) 'checkCompileToFunctionPragma'
noWriteExports :: C a -> C a
noWriteExports = local $ \e -> e { writeExports = False }

noCheckNames :: C a -> C a
noCheckNames = local $ \e -> e { checkNames = False }

doNameCheck :: C Bool
doNameCheck = reader checkNames

withoutSignature :: C a -> C a
withoutSignature = local $ \e -> e { genSignature = False }

shouldGenerateSignature :: C Bool
shouldGenerateSignature = reader genSignature

shouldBeExported :: (MonadTCM m) => QName -> m Bool
shouldBeExported name = isPublicName name `and2M` hasHaskellEntity name

-- | Does this Agda name have a corresponding Haskell entity?
-- Assumes the name is not subject to rewrite rules, compile-to, or special compilation rule!

-- TODO(satoshi): refactor compileQName
hasHaskellEntity :: (MonadTCM m) => QName -> m Bool
hasHaskellEntity = liftTCM . go
  where
    go name =
      caseEitherM (getConstInfo' name) (const $ pure False) $ \def ->
      andM
        [ pure $ usableModality def
        , processPragma name >>= \case
            InlinePragma -> pure False
            -- NOTE: an instance has no name in Haskell, but it should still be exported
            DefaultPragma {} -> pure True
            ClassPragma {} -> pure True
            ExistingPragma -> pure True
            ExistingClassPragma -> pure True
            UnboxPragma {} -> pure False
            TransparentPragma -> pure False
            NewTypePragma {} -> pure True
            GadtPragma {} -> pure True
            TuplePragma {} -> pure False
            CompileToPragma {} -> pure False
            -- an instance has no name in Haskell, but it should still be exported
            DerivePragma {} -> pure True
            NoPragma
              | Constructor {conData = dt} <- theDef def -> go dt
              | Function {funProjection = proj} <- theDef def
              , Right (Projection {projProper = Just{}, projFromType = rt}) <- proj -> go $ unArg rt
              | otherwise -> pure False
        ]
