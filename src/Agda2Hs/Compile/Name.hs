module Agda2Hs.Compile.Name where

import Control.Applicative ( (<|>) )
import Control.Arrow ( (>>>) )
import Control.Monad
import Control.Monad.Except ( catchError )
import Control.Monad.Reader

import Data.Foldable1
import Data.List ( intercalate )
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text

import Agda.Compiler.Backend hiding ( topLevelModuleName )

import Agda.Syntax.Common hiding ( Rewrite )
import Agda.Syntax.Common.Pretty ( prettyShow )
import qualified Agda.Syntax.Common.Pretty as P
import qualified Agda.Syntax.Concrete as C
import Agda.Syntax.Internal
import Agda.Syntax.Position ( noRange )
import Agda.Syntax.Scope.Base ( inverseScopeLookupName )
import Agda.Syntax.Scope.Monad ( isDatatypeModule )

import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Records ( isRecordConstructor )

import qualified Agda.Utils.List1 as List1
import Agda.Utils.Maybe
import Agda.Utils.Monad ( orM, whenM )

import Agda2Hs.AgdaUtils
import Agda2Hs.Compile.Types
import Agda2Hs.Compile.Utils

import qualified Agda2Hs.Language.Haskell as Hs
import Agda2Hs.Language.Haskell.Utils
  ( hsModuleName, hsName, pp, validModuleName )


-- | Check the module-prefix part of a concrete qualified name.
validModuleQualifier :: C.QName -> Bool
validModuleQualifier C.QName{} = True
validModuleQualifier q@C.Qual{} =
  validModuleName $ hsModuleName $ intercalate "." $ map prettyShow $ moduleQualifierParts q

moduleQualifierParts :: C.QName -> [C.Name]
moduleQualifierParts = \case
  C.QName{}        -> []
  C.Qual name rest -> name : moduleQualifierParts rest


isSpecialCon :: QName -> Maybe (Hs.QName ())
isSpecialCon = prettyShow >>> \case
    "Agda.Builtin.List.List"     -> special Hs.ListCon
    "Agda.Builtin.List.List._∷_" -> special Hs.Cons
    "Agda.Builtin.List.List.[]"  -> special Hs.ListCon
    "Agda.Builtin.Unit.⊤"        -> special Hs.UnitCon
    "Agda.Builtin.Unit.tt"       -> special Hs.UnitCon
    _ -> Nothing
  where special c = Just (Hs.Special () $ c ())

-- | Convert identifier and import module strings into the Haskell equivalent syntax.
-- The namespace of the import is filled in by 'compileQName' once the Agda
-- definition is known.

-- FIXME(satoshi): support constructors in rewrite rules. currently we assume there the identifier is not constructor by 'Nothing'
toNameImport :: String -> Maybe String -> (Hs.Name (), Maybe Import)
toNameImport x Nothing = (hsName x, Nothing)
toNameImport x (Just mod) =
  ( hsName x
  , Just $ Import (hsModuleName mod) (Unqualified Nothing) Nothing (NamespacedName (Hs.NoNamespace ()) (hsName x)) noRange
  )

-- | Default rewrite rules.
defaultSpecialRules :: SpecialRules
defaultSpecialRules = Map.fromList
  [ "Agda.Builtin.Nat.Nat"          `to` "Natural"      `importing` Just "Numeric.Natural"
  , "Agda.Builtin.Nat.Nat.zero"     `to` "0"            `importing` Nothing
  , "Agda.Builtin.Nat.Nat.suc"      `to` "succ"         `importing` Nothing
  , "Haskell.Prelude.coerce"        `to` "unsafeCoerce" `importing` Just "Unsafe.Coerce"
  , "Agda.Builtin.Int.Int"          `to` "Integer"      `importing` Nothing
  , "Agda.Builtin.Word.Word64"      `to` "Word"         `importing` Nothing
  , "Agda.Builtin.Float.Float"      `to` "Double"       `importing` Nothing
  , "Agda.Builtin.Bool.Bool.false"  `to` "False"        `importing` Nothing
  , "Agda.Builtin.Bool.Bool.true"   `to` "True"         `importing` Nothing
  , "Haskell.Prim._∘_"              `to` "_._"          `importing` Nothing
  , "Haskell.Prim.Integer.integerToNat"
                                    `to` "fromInteger"  `importing` Nothing
  , "Haskell.Prim.Int.intToNat"     `to` "fromIntegral" `importing` Nothing
  , "Haskell.Prim.Int.intToWord"    `to` "fromIntegral" `importing` Nothing
  , "Haskell.Prim.Int.integerToInt" `to` "fromIntegral" `importing` Nothing
  , "Haskell.Prim.Integer.integerFromNat" `to` "toInteger" `importing` Nothing
  , "Haskell.Prim.Integer.integerNegate" `to` "negate"    `importing` Nothing
  , "Haskell.Prim.Integer.integerLt" `to` "_<_"          `importing` Nothing
  , "Haskell.Prim.Integer.integerEq" `to` "_==_"         `importing` Nothing
  , "Haskell.Prim.Int.intToInteger" `to` "toInteger"    `importing` Nothing
  , "Haskell.Prim.Word.wordToInteger"
                                    `to` "toInteger"    `importing` Nothing
  , "Haskell.Prim.Word.integerToWord"
                                    `to` "fromIntegral" `importing` Nothing
  , "Haskell.Prim.Enum.minBoundInt" `to` "minBound"     `importing` Nothing
  , "Haskell.Prim.Enum.maxBoundInt" `to` "maxBound"     `importing` Nothing
  , "Haskell.Prim.Enum.minBoundWord"
                                    `to` "minBound"     `importing` Nothing
  , "Haskell.Prim.Enum.maxBoundWord"
                                    `to` "maxBound"     `importing` Nothing
  , "Agda.Builtin.Float.primFloatNegate"           `to` "negate"         `importing` Nothing
  , "Agda.Builtin.Float.primFloatIsNaN"            `to` "isNaN"          `importing` Nothing
  , "Agda.Builtin.Float.primFloatIsNegativeZero"   `to` "isNegativeZero" `importing` Nothing
  , "Agda.Builtin.Char.primCharToNat"              `to` "fromEnum"       `importing` Nothing
  , "Agda.Builtin.Float.primShowFloat"             `to` "show"           `importing` Nothing
  , "Agda.Builtin.Int.primShowInteger"             `to` "show"           `importing` Nothing
  , "Agda.Builtin.String.primStringToList"         `to` "id"             `importing` Nothing
  , "Agda.Builtin.String.primStringFromList"       `to` "id"             `importing` Nothing
  , "Agda.Builtin.String.primStringAppend"         `to` "_++_"           `importing` Nothing
  , "Agda.Builtin.String.primStringEquality"       `to` "_==_"           `importing` Nothing
  , "Agda.Builtin.String.primShowString"           `to` "show"           `importing` Nothing
  , "Agda.Builtin.String.primShowChar"             `to` "show"           `importing` Nothing
  , "Agda.Builtin.String.primShowNat"              `to` "show"           `importing` Nothing
  , "Agda.Builtin.Word.primWord64ToNat"            `to` "fromIntegral"   `importing` Nothing
  , "Haskell.Prelude.Sized.until"   `to` "until"        `importing` Nothing
  , "Haskell.Prim.Monad.Dont._>>=_" `to` "_>>=_"        `importing` Nothing
  , "Haskell.Prim.Monad.Dont._>>_"  `to` "_>>_"         `importing` Nothing
  , "Haskell.Prim.Alternative.Alternative"       `to` "Alternative"  `importing` Just "Control.Applicative"
  , "Haskell.Prim.Alternative.Alternative._<|>_" `to` "_<|>_" `importing` Just "Control.Applicative"
  , "Haskell.Prim.Alternative.Alternative.empty" `to` "empty" `importing` Just "Control.Applicative"
  , "Haskell.Prim.MonadPlus.MonadPlus" `to` "MonadPlus" `importing` Just "Control.Monad"
  , "Haskell.Prim.MonadPlus.MonadPlus.mzero" `to` "mzero" `importing` Just "Control.Monad"
  , "Haskell.Prim.MonadPlus.MonadPlus.mplus" `to` "mplus" `importing` Just "Control.Monad"
  , "Haskell.Prim.Tuple.first"      `to` "first"        `importing` Just "Control.Arrow"
  , "Haskell.Prim.Tuple.second"     `to` "second"       `importing` Just "Control.Arrow"
  , "Haskell.Prim.Tuple._***_"      `to` "_***_"        `importing` Just "Control.Arrow"
  , "Haskell.Prim.Rational.Ratio"             `to` "Ratio"       `importing` Just "Data.Ratio"
  , "Haskell.Prim.Rational.Rational"          `to` "Rational"    `importing` Just "Data.Ratio"
  , "Haskell.Prim.Rational.Ratio.numerator"   `to` "numerator"   `importing` Just "Data.Ratio"
  , "Haskell.Prim.Rational.Ratio.denominator" `to` "denominator" `importing` Just "Data.Ratio"
  , "Haskell.Prim.Rational._:%_"              `to` "_%_"         `importing` Just "Data.Ratio"
  , "Haskell.Control.Exception.MayThrow.throw" `to` "throw"       `importing` Just "Control.Exception"
  ]
  where infixr 6 `to`, `importing`
        to = (,)
        importing = toNameImport

-- | Check whether the given name should be rewritten to a special Haskell name, possibly with new imports.
isSpecialName :: QName -> C (Maybe (Hs.Name (), Maybe Import))
isSpecialName f = asks (Map.lookup (prettyShow f) . rewrites)

compileQName :: QName -> C (Hs.QName ())
compileQName f = do
  whenM (isInlinedFunction f) $
    agda2hsErrorM $ "Failed to inline definition of" <+> prettyTCM f
  whenJustM (getCompileToName f) $ \g ->
    reportSDoc "agda2hs.compile.to" 20 $ text $
      "compiling name " <> prettyShow f <> " to " <> prettyShow g
  f <- fromMaybe f <$> getCompileToName f
  let compileSpecialCon c = do
        reportSDoc "agda2hs.name" 25 $ text $
          "compiling name: " ++ prettyShow f ++
          " to special constructor: " ++ Hs.prettyPrint c
        return c
  ifJust (isSpecialCon f) compileSpecialCon $ do
    -- For unnamed record constructors the constructor is named after the
    -- record, but we still have to register it as a child of the record so
    -- that importing modules also bring the constructor into scope.
    (f, mparent) <- isRecordConstructor f <&> \case
      Just (r, def) | not (_recNamedCon def) -> (r, Just r) -- use record name for unnamed constructors
      _                                      -> (f, Nothing)
    let hf0 = compileName (qnameName f)
    special <- isSpecialName f
    let (hf, mimpSpecial) = fromMaybe (hf0, Nothing) special
    hf <- computeNamespacedName f hf
    -- The rewrite rule does not know whether the target is a type operator,
    -- so use the namespace computed from the Agda name.
    let mimpSpecial' = fmap (\imp -> imp { _importName = hf }) mimpSpecial

    (parent, proj) <- case mparent of
      Just p  -> return (Just p, False)
      Nothing -> parentName f
    -- A record field is only compiled to a Haskell selector if the record
    -- module is opened publicly in the module that defines the record.
    when proj $ do
      isClassMethod <- isClassFunction f
      isUnboxed     <- isJust <$> isUnboxProjection f
      isTuple       <- isJust <$> isTupleProjection f
      unless (isClassMethod || isUnboxed || isTuple) $
        whenM (not <$> isExportedProjection f) $
          agda2hsErrorM $
            "Cannot project the field" <+> prettyTCM f <+> "of the record" <+>
            prettyTCM (fromMaybe f parent) <+>
            "since the record module is not opened publicly." <+>
            "Add `open" <+>
            text (Hs.prettyPrint (compileName (qnameName (fromMaybe f parent)))) <+>
            "public` to make the projection available in Haskell."
    par <- forM parent $ \parent ->
      computeNamespacedName parent (compileName (qnameName parent))

    let mod0 = qnameModule $ fromMaybe f parent
    (mkind, mod, mod0Top) <- compileModuleName mod0

    existsInHaskell <- orM
      [ pure $ isJust special
      , pure $ mkind == PrimModule
      , hasCompilePragma f
      , isClassFunction f
      , isWhereFunction f
      , maybe (pure False) hasCompilePragma parent
      ]

    unless existsInHaskell $ do
      reportSDoc "agda2hs.name" 20 $ text "DOES NOT EXIST IN HASKELL"
      typeError $ CustomBackendError "agda2hs" $ P.text $
        "Symbol " ++ Hs.prettyPrint (nnName hf) ++ " is missing a COMPILE pragma or rewrite rule"

    currMod <- asks currModule
    let skipModule = mod0Top == currMod
                  || isJust mimpSpecial
                  || prettyShow mod0 `elem` primMonadModules
    qual <- if skipModule then return (Unqualified Nothing)
              else getQualifier (fromMaybe f parent) mod
    let
      -- We generate import statements for everything except
      -- unqualified prim modules (Prelude)
      mimp = if mkind == PrimModule && not (isQualified qual)
             then Nothing
             else Just (Import mod qual par hf noRange)
      qf = qualify mod (nnName hf) qual

    -- add (possibly qualified) import
    whenM (asks writeImports) $
      whenJust (mimpSpecial' <|> mimp) $ \imp -> do
        tellImport imp
        tellTypeOperatorsImport imp

    reportSDoc "agda2hs.name" 25 $ text
       $ "-------------------------------------------------"
      ++ "\ncompiling name: " ++ prettyShow f
      ++ "\nhaskell name: " ++ Hs.prettyPrint (nnName hf)
      ++ "\nparent name: " ++ prettyShow parent
      ++ "\nmod0: " ++ prettyShow mod0
      ++ "\nmodule name: " ++ Hs.prettyPrint mod
      ++ "\ncurrent module: " ++ prettyShow currMod
      ++ "\nqualifier: " ++ prettyQualifier qual
      ++ "\n(qualified) haskell name: " ++ pp qf
    return qf
  where
    -- | The parent of a constructor or projection, and whether the name is a
    -- proper projection (as opposed to e.g. a constructor or a function).
    parentName :: QName -> C (Maybe QName, Bool)
    parentName q = (theDef <$> getConstInfo q) <&> \case
      Constructor {conData = dt} -> (Just dt, False)
      Function {funProjection = Right Projection {projProper = Just{}, projFromType = rt}} ->
        (Just (unArg rt), True)
      _ -> (Nothing, False)

    getQualifier :: QName -> Hs.ModuleName () -> C Qualifier
    getQualifier f mod = do
      recomputeInverseScope
      scope <- getScope
      let names = inverseScopeLookupName f scope
          validNames = filter validModuleQualifier names
          noValidQualifier = agda2hsErrorM $
            "No valid Haskell module qualifier for" <+> prettyTCM f <+>
            "among" <+> prettyTCM names
      reportSDoc "agda2hs.name.scope" 40 $
        "qualifier candidates for" <+> prettyTCM f <+> "=>" <+> prettyTCM names
      case foldl1' pickQName <$> (List1.nonEmpty validNames) of
        Just (C.QName{}) -> return (Unqualified Nothing)
        Just (C.Qual as C.QName{}) -> liftTCM $ do
          let qual = hsModuleName $ prettyShow as
          lookupModuleInCurrentModule as >>= \case
            (x:_) | qual /= mod -> do
              isDataMod <- isJust <$> isDatatypeModule (amodName x)
              return $ QualifiedAs (if isDataMod then Nothing else Just qual)
            _ -> return $ QualifiedAs Nothing
          `catchError` \_ -> return $ QualifiedAs Nothing
        -- Preserve the fallback for deeper qualified names after validating
        -- their complete module prefix above.
        Just C.Qual{} -> return $ QualifiedAs Nothing
        Nothing | null names -> case mod of
          -- Names that map to the Haskell Prelude are available unqualified,
          -- either because the Prelude is imported implicitly or because the
          -- configured Prelude import provides them. This case can be reached
          -- for names that are only accessible through a re-exporting wrapper,
          -- in which case the underlying primitive name is not itself in scope.
          Hs.ModuleName _ _ | mod == Hs.prelude_mod () ->
            return (Unqualified Nothing)
          Hs.ModuleName _ _ | validModuleName mod ->
            return $ QualifiedAs Nothing
          _ -> noValidQualifier
        _ -> noValidQualifier

    pickQName :: C.QName -> C.QName -> C.QName
    pickQName a@C.QName{} _ = a
    pickQName a@(C.Qual as C.QName{}) b@(C.Qual bs C.QName{}) =
      if as < bs then a else b
    pickQName a b = a

    qualify :: Hs.ModuleName () -> Hs.Name () -> Qualifier -> Hs.QName ()
    qualify mod n = \case
      QualifiedAs as -> Hs.Qual () (fromMaybe mod as) n
      Unqualified _  -> Hs.UnQual () n

    primMonadModules = ["Haskell.Prim.Monad.Dont", "Haskell.Prim.Monad.Do"]

    computeNamespacedName :: QName -> Hs.Name () -> C NamespacedName
    computeNamespacedName name compiledName =
      -- we only calculate namespace when dealing with type operators; usually that's where 'type' prefixes are needed in imports
      flip NamespacedName compiledName <$> case compiledName of
        Hs.Symbol {} -> computeNamespace name
        Hs.Ident {} -> pure $ Hs.NoNamespace ()

    -- Determine whether it is a type operator or an "ordinary" operator.
    -- _getSort is not for that; e. g. a data has the same sort as its constructor.
    computeNamespace :: QName -> C (Hs.Namespace ())
    computeNamespace qName = do
      qType <- unEl . getResultType . defType <$> getConstInfo qName
      if isJust $ isSort qType then do
        let fname = nameCanonical $ qnameName f
        reportSDoc "agda2hs.name" 25 $ pretty fname <+>
          " is a type operator; will add \"type\" prefix before it"
        return $ Hs.TypeNamespace ()
      else return $ Hs.NoNamespace ()

    -- Gets the type of the result of the function (the type after the last "->").
    getResultType :: Type -> Type
    getResultType typ = case unEl typ of
      (Pi _ absType) -> getResultType $ unAbs absType
      _              -> typ

isWhereFunction :: QName -> C Bool
isWhereFunction f = do
  whereMods <- asks whereModules
  return $ any (qnameModule f `isLeChildModuleOf`) whereMods

hsTopLevelModuleName :: TopLevelModuleName -> Hs.ModuleName ()
hsTopLevelModuleName = hsModuleName . Text.unpack . Text.intercalate "."
                     . List1.toList . moduleNameParts

-- | Given a module name (assumed to be a toplevel module),
-- compute the associated Haskell module name, together with the top-level
-- Agda module it belongs to.
compileModuleName :: (MonadTCM m) => ModuleName -> m (HsModuleKind, Hs.ModuleName (), TopLevelModuleName)
compileModuleName m = liftTCM $ do
  tlm <- getTopLevelModuleForModuleName m
  reportSDoc "agda2hs.name" 25 $
    "Top-level module name for" <+> prettyTCM m <+> "is" <+> pretty tlm
  (kind, hmod) <- compileTopLevelModuleName tlm
  return (kind, hmod, tlm)

-- | Given a toplevel module name compute the associated Haskell module name.
compileTopLevelModuleName :: (MonadTCM m) => TopLevelModuleName -> m (HsModuleKind, Hs.ModuleName ())
compileTopLevelModuleName tlm0 = liftTCM $ do
  let tlm = hsTopLevelModuleName tlm0
  case hsModuleKind tlm0 of
    PrimModule -> return (PrimModule, Hs.prelude_mod ())
    HsModule   -> return (HsModule, dropHaskellPrefix tlm)
    AgdaModule -> return (AgdaModule, tlm)

importInstance :: QName -> C ()
importInstance f = do
  (kind, mod, _) <- compileModuleName $ qnameModule f
  unless (kind == PrimModule) $ do
    reportSLn "agda2hs.import" 20 $ "Importing instances from " ++ pp mod
    tellImport $ ImportInstances mod
