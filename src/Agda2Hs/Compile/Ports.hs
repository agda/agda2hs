-- Compiling (im|ex)ports
module Agda2Hs.Compile.Ports ( compilePorts, hasHaskellExports, tellDefinitionExport ) where

import Control.Monad.Reader ( asks )

import Data.Char ( isUpper )
import Data.Maybe ( catMaybes, mapMaybe )
import qualified Data.List as L
import Data.Map ( Map )
import qualified Data.Map as Map
import Data.Set ( Set )
import qualified Data.Set as Set
import Data.Containers.ListUtils ( nubOrd )

import qualified Agda2Hs.Language.Haskell as Hs
import Agda2Hs.Language.Haskell.Utils ( validVarId, validConId, validVarSym, validConSym, validModuleName, hsModuleName, pp )

import Agda.Compiler.Backend hiding (ModuleInfo)
import Agda.TypeChecking.Pretty ( pretty, text, prettyList_, (<+>) )
import Agda.Syntax.Position ( Range, getRange, HasRange )
import qualified Agda.Syntax.Concrete as C
import qualified Agda.Syntax.Abstract as A
import Agda.Syntax.Info
import Agda.Syntax.Translation.ConcreteToAbstract
import Agda.Syntax.Scope.Base
import Agda.Syntax.Common
import Agda.Syntax.Internal ( unDom, conName )
import Agda.Syntax.Common.Pretty ( prettyShow, Pretty, Doc )
import Agda.Utils.Maybe ( fromMaybe, isJust )
import Agda.Utils.Monad ( liftM2, andM, anyM, ifM, ifNotM, forM_, when, whenM, unless, filterM )
import Agda.Utils.Impossible
import qualified Agda.Utils.Null as Null

import Agda2Hs.AgdaUtils
import Agda2Hs.Compile.Name
import Agda2Hs.Compile.Types
import Agda2Hs.Compile.Utils
import Agda2Hs.Pragma ( processPragma )

--------------------------------------------------------------------------------
-- main

-- | Compile the imports and exports of a module,
--   with special handling for the @Prelude@ as prescribed by the 'PreludeOptions'.
compilePorts
  :: Options -> String -> ModuleEnv -> Imports -> Exports -> PreludeImportMap
  -> TCM ([Hs.ImportDecl ()], Hs.ExportSpecList ())
compilePorts opts top menv imps0 es0 usedPreludeNames = do
  topInfo <- moduleAbstrSyn menv
  preOpts@PreludeOpts{..} <- preludeOptionsFromAgda opts topInfo usedPreludeNames
  reexps <- collectReexports topInfo
  reexps <- foldMap (translateReexport (moduleName menv)) reexps

  let isPrelude = (== Hs.prelude_mod ())

  -- The Prelude is configured either by importing it implicitly (with an
  -- optional hiding list) or by importing it explicitly with a using list.
  -- In both cases we drop the per-name Prelude imports and add back a single
  -- configured import instead.
  let preludeCustom = preludeImplicit || isJust preludeImports

  -- Reexported names from Prelude must not be hidden by the config,
  -- otherwise they would silently not be exported.
  when (preludeImplicit && not (null preludeHiding)) $
    forM_ reexps $ \(ReexportModule m _ r) ->
      when (isPrelude m) $
        badReexport r (pp m) "not supported when the prelude config has 'hiding'"

  let -- if Prelude is imported implicitly or explicitly, we remove all prelude
      -- imports, including those of reexports
      is0 = map toImport reexps ++ imps0
      is1 | preludeCustom = filter (not . isPrelude . importModule) is0
          | otherwise     = is0

      -- and add back the configured one:
      preludeImport = [preludeImportDecl preOpts | preludeCustom]

      toExport' r@(ReexportModule m _ _)
        -- export Prelude directly because we throwed away explicit imports of Prelude
        | preludeCustom && isPrelude m = ExportModule m
        | otherwise = toExport r

  let is = filter ((top /=) . Hs.prettyPrint . importModule) is1
  checkClashingImports is
  let imps = Map.toList $ groupImports is
  reportSLn "agda2hs.import" 10 $ "All imported modules: " ++ show (map (pp . fst . fst) imps)
  let impDecls = preludeImport ++ map (uncurry $ uncurry makeImportDecl) imps

  let exps = map compileExport $ nubOrd $ map toExport' reexps ++ es0
  -- TODO(satoshi): check clashing exports
  reportSDoc "agda2hs.export" 10 $
    "All exports:" <+> prettyList_ (map (text . pp) exps)

  return (impDecls, Hs.ExportSpecList () exps)

-- | Derive the effective Prelude options for a module from its
-- @open import Haskell.Prelude@ directives, unless the Prelude handling was set
-- explicitly in the config file, in which case the config takes precedence.
preludeOptionsFromAgda :: Options -> TopLevelInfo -> PreludeImportMap -> TCM PreludeOptions
preludeOptionsFromAgda opts topInfo usedPreludeUsage =
  case preludeDirectives topInfo of
    [] -> return preludeOpts
    dirs@((_, d0) : _) -> do
      let rules = optRewrites opts
          hidings = [ n | (_, d) <- dirs, n <- hiding d ]
      hsHiding <- catMaybes <$> mapM (translatePreludeName rules) hidings
      -- Do not hide a name that the generated code actually uses from the
      -- Prelude: hiding it would make the generated Haskell fail to compile
      -- (for example when the same Haskell name is reachable through
      -- another Agda name, such as an Agda.Builtin definition).
      let usedNames = usedPreludeNameSet usedPreludeUsage
          hsHiding' = filter (`Set.notMember` usedNames) hsHiding
          hasUsing' = any (isUsing . snd) dirs
          needDerive = hasUsing' || not (null hsHiding')
      derived <- if not needDerive then return preludeOpts else do
        let warnIgnore reason = do
              setCurrentRange (importDirRange d0) $
                agda2hsWarningM $ text "Ignoring the `using`/`hiding` directive of `open import Haskell.Prelude` because " <> reason
              return preludeOpts
        qualifiers <- mapM (directiveQualifier . fst) dirs
        case sequence qualifiers of
          Nothing -> warnIgnore "a Prelude import has an invalid Haskell module alias."
          Just (q : qs)
            | all (== q) qs ->
                if hasUsing'
                  -- A `using` directive restricts the Agda scope, so the
                  -- generated code can only use those names. Import exactly the
                  -- Prelude names that are actually used: this is always valid
                  -- Haskell (unlike emitting the Agda names directly, which
                  -- need not be Haskell Prelude exports).
                  then return $ PreludeOpts False (Just (preludeImportsFromUsage usedPreludeUsage)) [] q
                  else return $ PreludeOpts True Nothing hsHiding' q
            | otherwise ->
                warnIgnore "the Prelude imports use different qualifiers or aliases."
          Just [] -> return preludeOpts
      if derived /= preludeOpts && optPreludeConfigured opts
        then do
          setCurrentRange (importDirRange d0) $
            agda2hsWarningM $ text "Ignoring the `using`/`hiding` directive of `open import Haskell.Prelude` because the Prelude handling is set in the configuration file."
          return preludeOpts
        else return derived
  where
    preludeOpts = optPrelude opts

    isUsing d = case using d of
      Using _       -> True
      UseEverything -> False

-- | The qualifier/alias of a Haskell Prelude import, if it can be preserved in
-- the generated single import declaration.
directiveQualifier :: ModuleInfo -> TCM (Maybe Qualifier)
directiveQualifier minfo = case minfoAsName minfo of
  Nothing -> Just <$> qual Nothing
  Just name -> do
    let hmod = hsModuleName $ prettyShow name
    if validModuleName hmod
      then Just <$> qual (Just hmod)
      else return Nothing
  where
    isOpen = case minfoOpenShort minfo of
      C.DoOpen{} -> True
      C.DontOpen -> False
    qual ma = return $ case (isOpen, ma) of
      (True,  Nothing) -> Unqualified Nothing
      (True,  Just a)  -> Unqualified (Just a)
      (False, Nothing) -> QualifiedAs Nothing
      (False, Just a)  -> QualifiedAs (Just a)

-- | The import directives of the top-level @Haskell.Prelude@ imports of a
-- module, together with their module information. Imports inside nested modules
-- are ignored, since Haskell cannot scope imports per nested module. Other
-- primitive modules (such as @Haskell.Prim@) are left alone.
preludeDirectives :: TopLevelInfo -> [(ModuleInfo, A.ImportDirective)]
preludeDirectives topInfo = mapMaybe getDirective $ insideDecls topInfo
  where
    getDirective = \case
      A.Import minfo m dir | isPreludeModule m -> Just (minfo, dir)
      A.Open   minfo m dir | isPreludeModule m -> Just (minfo, dir)
      _ -> Nothing

    isPreludeModule m = prettyShow m == "Haskell.Prelude"

translatePreludeName :: SpecialRules -> ImportedName' QName ModuleName -> TCM (Maybe (Hs.Name ()))
translatePreludeName rules = \case
  ImportedName q -> do
    info <- compileNameInfo rules q
    let hf = nameInfoName info
    return $ if nameInfoModule info == Hs.prelude_mod () && validHsName hf then Just hf else Nothing
  ImportedModule _ -> return Nothing

validHsName :: Hs.Name () -> Bool
validHsName (Hs.Ident  _ s) = validVarId s || validConId s
-- '.', '-' and '!' are valid operators but lex as special tokens, so
-- 'validVarSym' and 'validConSym' reject them.
validHsName (Hs.Symbol _ s) = validVarSym s || validConSym s || s `elem` [".", "-", "!"]

-- | All names referenced by a used-Prelude map, including constructors.
usedPreludeNameSet :: PreludeImportMap -> Set (Hs.Name ())
usedPreludeNameSet usage =
  Map.keysSet usage `Set.union` Set.unions (Map.elems usage)

-- | Convert the recorded used-Prelude names into valid Haskell import items.
preludeImportsFromUsage :: PreludeImportMap -> [PreludeImport]
preludeImportsFromUsage usage =
  [ PreludeImport name cons
  | (name, cons0) <- Map.toAscList usage
  , validHsName name
  , let cons = Set.filter validHsName cons0
  , Set.null cons0 || not (Set.null cons)
  ]

-- | Generate a prelude import considering prelude config options (hiding, implicit, etc).
preludeImportDecl :: PreludeOptions -> Hs.ImportDecl ()
preludeImportDecl (PreludeOpts{..}) =
  let -- if the prelude is implicit, we use the provided hiding list.
      -- if it is explicit, we use the import list.
      spec = Hs.ImportSpecList () preludeImplicit $
              if preludeImplicit
                then map (Hs.IVar ()) preludeHiding
                else map preludeImportToSpec (fromMaybe [] preludeImports)
  in Hs.ImportDecl
    { importAnn       = ()
    , importModule    = Hs.prelude_mod ()
    , importQualified = isQualified preludeQualifier
    , importSrc       = False
    , importSafe      = False
    , importPkg       = Nothing
    , importAs        = importAlias preludeQualifier
    , importSpecs     = Just spec
    }

--------------------------------------------------------------------------------
-- extract re-exports

-- | Does the Haskell module corresponding to the given Agda module export anything?
hasHaskellExports :: TopLevelModuleName -> TCM Bool
hasHaskellExports mname = do
  iface <- maybe __IMPOSSIBLE__ miInterface <$> getVisitedModule mname
  let pubNames = publicNames $ iInsideScope iface
  reportSDoc "agda2hs.export" 30 $ do
    hsNames <- filterSetA (hasHaskellEntity . anameName) pubNames
    pretty mname <+> "exports:" <+> pretty hsNames
  anyM (hasHaskellEntity . anameName) pubNames
  where
    -- TODO(satoshi): use Set.filterA when we start using containers>=0.8.1
    filterSetA :: (Applicative m) => (a -> m Bool) -> Set a -> m (Set a)
    filterSetA p = fmap Set.fromDistinctAscList . filterM p . Set.toAscList

data Reexport
  = ReexportModule (Hs.ModuleName ()) (Maybe (Hs.ModuleName ())) Range

type Reexports = [Reexport]

toImport :: Reexport -> Import
toImport = \case
  ReexportModule m as _ -> ImportModule m as

toExport :: Reexport -> Export
toExport = \case
  ReexportModule m as _ -> ExportModule (fromMaybe m as)

data AgdaReexport = AgdaReexport
  { agdaReexpRange  :: Range
  , agdaReexpModule :: TopLevelModuleName
  , agdaReexpAs     :: Maybe C.Name
  }

collectReexports :: TopLevelInfo -> TCM [AgdaReexport]
collectReexports topInfo = go False $ insideDecls topInfo
  where
    go nested = foldMap $ \case
      A.Section _ _ m _ decls | isPubMod m -> go True decls

      A.Import minfo m dir@(isOpenPublic -> True)
        | nested ->
            [] <$ warnDropReexport minfo m "reexports inside nested modules are not supported"
        | not (null (impRenaming dir)) ->
            [] <$ warnDropReexport minfo m "'renaming' directive is not supported"
        | not (Null.null dir) -> do
            -- TODO(satoshi): support 'using' and 'hiding'
            [] <$ warnDropReexport minfo m "'using' and 'hiding' are not supported yet"
        | otherwise -> do
            tlm <- getTopLevelModuleForModuleName m
            pure [AgdaReexport (getRange minfo) tlm (minfoAsName minfo)]

      -- 'import M' followed by a separate 'open M public'
      A.Open minfo m dir@(isOpenPublic -> True)
        | not (isInCurrMod m) ->
            [] <$ warnDropReexport minfo m "reexporting with a separate 'open ... public' is not supported"

      _ -> pure []

    isInCurrMod =
      let curr = _scopeCurrent $ topLevelScope topInfo
       in (`A.isLeChildModuleOf` curr)

    isPubMod =
      let pubMods = publicModules $ topLevelScope topInfo
       in \m -> A.isAnonymousModuleName m || Map.member m pubMods

    isOpenPublic = isJust . publicOpen


translateReexport :: TopLevelModuleName -> AgdaReexport -> TCM Reexports
translateReexport current (AgdaReexport range tlm asName) =
  case hsModuleKind tlm of
    -- TODO(satoshi): once PrimModules only contain items with a Prelude
    -- counterpart, compile this to an explicit list of those items.
    PrimModule
      | prettyShow tlm /= "Haskell.Prelude"
      , prettyShow tlm /= "Haskell.Prelude.Sized" ->
          [] <$ warnDropReexport range tlm "not supported yet"
      | otherwise -> translate
    _ -> ifNotM (hasHaskellExports tlm) (pure []) translate
  where
    translate = do
      (kind, mod) <- compileTopLevelModuleName tlm
      checkNameClash kind mod
      asName <- traverse compileModuleAlias asName
      pure [ReexportModule mod asName range]

    -- Dropping the 'Haskell' prefix of a reexported Haskell module may result
    -- in a name clash, e.g. reexporting 'Haskell.Data.Map' from 'Data.Map'.
    checkNameClash kind mod' =
      when (kind == HsModule && pp mod' == prettyShow current) $
        badReexport range tlm "name clash after dropping the 'Haskell.' prefix"

    compileModuleAlias name = do
      let name' = Hs.hsModuleName $ prettyShow name
      unless (validModuleName name') $
        badReexport name tlm $ pretty name <+> "is not a valid Haskell module name"
      pure name'


badReexport :: (HasRange r, Pretty mod) => r -> mod -> TCM Doc -> TCM a
badReexport range mod reason = setCurrentRange range $ agda2hsErrorM $
  "Cannot compile reexport of" <+> (pretty mod <> ":") <+> reason

warnDropReexport :: (HasRange r, Pretty mod) => r -> mod -> TCM Doc -> TCM ()
warnDropReexport range mod reason = setCurrentRange range $ agda2hsWarningM $
  "Dropping reexport of" <+> (pretty mod <> ":") <+> reason

--------------------------------------------------------------------------------
-- compile imports

type ImportSpecMap = Map NamespacedName (Set (Hs.Name ()))
type ImportDeclMap = Map (Hs.ModuleName (), Qualifier) (Maybe ImportSpecMap)

checkClashingImports :: Imports -> TCM ()
checkClashingImports [] = return ()
checkClashingImports (Import mod as p (NamespacedName _ q) r : is) =
  case filter isClashing is of
    (i : _) -> setCurrentRange r $ agda2hsStringError $ mkErrorMsg i
    []      -> checkClashingImports is
  where
    isClashing (Import _ as' p' (NamespacedName _ q') _) =
      (as' == as) && (p' /= p) && (q' == q) && not (bareWithSelfParent p p')
      where
        -- An unnamed record constructor is imported under the record
        -- name, which is also the name of the constructor itself
        -- (e.g. @Example(Example)@). Importing it together with the bare
        -- record name is not a clash: both refer to the same entity.
        bareWithSelfParent Nothing  (Just p) = nnName p == q
        bareWithSelfParent (Just p) Nothing  = nnName p == q
        bareWithSelfParent _        _        = False
    isClashing ImportInstances{} = False
    isClashing ImportModule{} = False
    mkErrorMsg (Import _ _ p' (NamespacedName _ q') _) =
          "Clashing import: " ++ pp q ++ " (both from "
      ++ prettyShow (pp . nnName <$> p) ++ " and "
      ++ prettyShow (pp . nnName <$> p') ++ ")"
checkClashingImports (ImportInstances mod : is) = checkClashingImports is
checkClashingImports (ImportModule mod _ : is) = checkClashingImports is

groupImports :: Imports -> ImportDeclMap
groupImports = flip foldr Map.empty $ \case
  (Import mod as parent name _) ->
    Map.insertWith mergeChildren (mod,as) (makeSingle parent name)
  (ImportInstances mod) ->
    Map.insertWith mergeChildren (mod, Unqualified Nothing) (Just mempty)
  (ImportModule mod as) ->
    Map.insertWith mergeChildren (mod, Unqualified as) Nothing
  where
    mergeChildren :: Maybe ImportSpecMap -> Maybe ImportSpecMap -> Maybe ImportSpecMap
    mergeChildren = liftM2 (Map.unionWith Set.union)

    makeSingle :: Maybe NamespacedName -> NamespacedName -> Maybe ImportSpecMap
    makeSingle Nothing  q = Just $ Map.singleton q Set.empty
    makeSingle (Just p) q = Just $ Map.singleton p $ Set.singleton (nnName q)

-- TODO: avoid having to do this by having a CName instead of a
-- Name in the Import datatype
makeCName :: Hs.Name () -> Hs.CName ()
makeCName n@(Hs.Ident _ s)
  | Just True == (isUpper . fst <$> L.uncons s) = Hs.ConName () n
  | otherwise        = Hs.VarName () n
makeCName n@(Hs.Symbol _ s)
  | (fst <$> L.uncons s) == Just ':' = Hs.ConName () n
  | otherwise     = Hs.VarName () n

makeImportSpec :: NamespacedName -> Set (Hs.Name ()) -> Hs.ImportSpec ()
makeImportSpec (NamespacedName namespace q) qs
  | Set.null qs = Hs.IAbs () namespace q
  | otherwise   = Hs.IThingWith () q $ map makeCName $ Set.toList qs

preludeImportToSpec :: PreludeImport -> Hs.ImportSpec ()
preludeImportToSpec (PreludeImport name cons)
  | Set.null cons = Hs.IVar () name
  | otherwise     = Hs.IThingWith () name (map makeCName (Set.toAscList cons))

makeImportDecl :: Hs.ModuleName () -> Qualifier -> Maybe ImportSpecMap -> Hs.ImportDecl ()
makeImportDecl mod qual specs = Hs.ImportDecl ()
  mod (isQualified qual) False False Nothing (importAlias qual)
  (Hs.ImportSpecList ()
        False                                             -- whether the list should be a list of hidden identifiers ('hiding')
        . map (uncurry makeImportSpec) . Map.toList <$> specs)

--------------------------------------------------------------------------------
-- compile exports

compileExport :: Export -> Hs.ExportSpec ()
compileExport = \case
  ExportFun name -> Hs.EVar () (Hs.UnQual () name)
  ExportType name | Hs.isOpName name ->
    Hs.EAbs () (Hs.TypeNamespace ()) (Hs.UnQual () name)
  ExportType name -> Hs.EAbs () (Hs.NoNamespace ()) (Hs.UnQual () name)
  ExportData name -> Hs.EThingWith () (Hs.EWildcard () 0) (Hs.UnQual () name) []
  ExportDataCons name cons ->
    Hs.EThingWith () (Hs.NoWildcard ()) (Hs.UnQual () name) (map (Hs.ConName ()) cons)
  ExportClass name -> Hs.EThingWith () (Hs.EWildcard () 0) (Hs.UnQual () name) []
  ExportModule mname -> Hs.EModuleContents () mname

-- | Register the export list entries for a definition that is being compiled,
-- unless it should not be exported.
tellDefinitionExport :: Definition -> C ()
tellDefinitionExport def =
  whenM (andM [shouldBeExported (defName def), asks (not . compilingLocal), asks writeExports]) $
    mapM_ tellExport =<< definitionExport def

-- | The export list entries corresponding to a definition, if any.
--
-- This is the single source of truth for how definitions are exported: it is
-- used both for definitions compiled by agda2hs and for definitions that are
-- bound to an existing Haskell definition (marked with the @existing@ or
-- @existing-class@ keyword).
definitionExport :: Definition -> C [Export]
definitionExport def = case theDef def of
  Function{} -> do
    e <- ifM (endsInSort $ defType def)
           (ExportType <$> functionName)
           (ExportFun <$> functionName)
    pure [e]
  Axiom{}    -> pure [ExportFun typeName]
  Datatype{} -> pure [ExportData typeName]
  Record{}   -> do
    p <- processPragma (defName def)
    if isClassPragma p then pure [ExportClass typeName] else recordExport def
  _          -> pure []
  where
    typeName     = compileName (qnameName $ defName def)
    functionName = Hs.unQual <$> compileQName (defName def)

-- | The export entries for a record compiled as a Haskell data type. The
-- constructor is always exported, but a field is only exported if its
-- projection is exported from the module that defines the record, i.e. if the
-- record module is opened publicly there.
recordExport :: Definition -> C [Export]
recordExport def = do
  let tn = compileName (qnameName $ defName def)
      Record{ recFields, recConHead, recNamedCon } = theDef def
      cn = if recNamedCon then compileName (qnameName $ conName recConHead) else tn
  publicFields <- filterM (isExportedProjection . unDom) recFields
  if length publicFields == length recFields then pure [ExportData tn] else
    pure $ ExportDataCons tn [cn] : map (ExportFun . compileName . qnameName . unDom) publicFields
