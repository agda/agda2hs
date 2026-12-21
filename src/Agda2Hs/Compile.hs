module Agda2Hs.Compile where

import Prelude hiding (null)

import Control.Monad.IO.Class
import Control.Monad.Trans.RWS.CPS ( evalRWST )
import Control.Monad.State ( gets )
import Control.Arrow ((>>>))
import Data.IORef
import Data.List ( isPrefixOf, group, sort )

import qualified Data.Map as M
import qualified Data.Set as S

import qualified Agda.Interaction.Imports as Imp
import Agda.Interaction.FindFile ( findFile )
import Agda.Compiler.Backend
import Agda.Compiler.Common ( curIF, curDefs, sortDefs )
import Agda.Utils.FileName ( isNewerThan )
import Agda.Syntax.Scope.Base ( emptyScopeInfo )
import Agda.Syntax.Common.Pretty ( prettyShow )
import Agda.Syntax.Translation.ConcreteToAbstract
import Agda.TypeChecking.Pretty
import qualified Agda.Syntax.Concrete as C
import Agda.Utils.Impossible
import Agda.Utils.Maybe
import Agda.Utils.List
import Agda.Utils.Null
import Agda.Utils.Monad ( whenM, anyM, when )

import Agda2Hs.AgdaUtils ( resolveStringName )
import Agda2Hs.Compile.ClassInstance ( compileInstance, checkCompileToInstancePragma )
import Agda2Hs.Compile.Data ( compileData, checkCompileToDataPragma )
import Agda2Hs.Compile.Name ( tellDerivingNames, tellDerivingStrategyNames )
import Agda2Hs.Compile.Ports ( tellDefinitionExport )
import Agda2Hs.Compile.Function ( compileFun, checkTransparentPragma, checkCompileToFunctionPragma, recordInlineSymbols )
import Agda2Hs.Compile.Postulate ( compilePostulate )
import Agda2Hs.Compile.Record ( compileRecord, checkUnboxPragma )
import Agda2Hs.Compile.Types
import Agda2Hs.Compile.Utils
import Agda2Hs.Config
import Agda2Hs.Pragma
import Agda2Hs.Language.Haskell.Utils ( declaredNames )

import qualified Agda2Hs.Language.Haskell as Hs

globalSetup :: Options -> TCM GlobalEnv
globalSetup opts = do
  opts <- checkConfig opts
  ctMap <- liftIO $ newIORef M.empty
  ilMap <- liftIO $ newIORef S.empty
  return $ GlobalEnv opts ctMap ilMap

initCompileEnv :: GlobalEnv -> ModuleEnv -> SpecialRules -> CompileEnv
initCompileEnv genv menv rewrites = CompileEnv
  { globalEnv          = genv
  , currModule         = moduleName menv
  , currModuleAbstrSyn = moduleAbstrSyn menv
  , minRecordName      = Nothing
  , isNestedInType     = False
  , locals             = []
  , compilingLocal     = False
  , whereModules       = []
  , copatternsEnabled  = False
  , rewrites           = rewrites
  , writeImports       = True
  , writeExports       = True
  , checkNames         = True
  , genSignature       = True
  }

initCompileState :: CompileState
initCompileState = CompileState { lcaseUsed = 0 }

runC :: GlobalEnv -> ModuleEnv -> SpecialRules -> C a -> TCM (a, CompileOutput)
runC genv menv rewrites c = evalRWST c (initCompileEnv genv menv rewrites) initCompileState

moduleSetup :: GlobalEnv -> IsMain -> TopLevelModuleName -> Maybe FilePath -> TCM (Recompile ModuleEnv ModuleRes)
moduleSetup genv _ m mifile = do
  let opts = globalOptions genv
  -- we never compile primitive modules
  if any (`isPrefixOf` prettyShow m) primModules then pure $ Skip ()
  else do
    -- check whether the file needs to be recompiled
    uptodate <- case mifile of
      Nothing -> pure False
      Just ifile -> let ofile = moduleFileName opts m in
        liftIO =<< isNewerThan <$> ofile <*> pure ifile
    if uptodate then do
      reportSDoc "agda2hs.compile" 3 $ text "Module " <+> prettyTCM m <+> text " is already up-to-date"
      -- Even though we skip compilation, we still need to record the pragmas
      -- of this module so that modules depending on it are compiled correctly
      -- (see Issue #486).
      setScope . iInsideScope =<< curIF
      defs <- map snd . sortDefs <$> curDefs
      -- recording pragmas does not need the abstract syntax of the module
      let menv = ModuleEnv { moduleName = m, moduleAbstrSyn = __IMPOSSIBLE__ }
      mapM_ (runC genv menv (optRewrites opts) . recordPragma) defs
      return $ Skip ()
    else do
      reportSDoc "agda2hs.compile" 3 $ text "Compiling module: " <+> prettyTCM m
      recover <- recoverAbstrSynAction m
      setScope . iInsideScope =<< curIF
      -- Agda 2.9 no longer recomputes inverse-scope maps in setScope.
      recomputeInverseScope
      return $ Recompile ModuleEnv {moduleName = m, moduleAbstrSyn = recover}

-- | Returns an action that computes the abstract syntax for a module.
-- The way this works is not great: re-parsing and re-scope-checking the module (in a suitable environment).

-- FIXME(satoshi): better way?
-- TODO(satoshi): preprocess syntax so it's easier to use in later phases
recoverAbstrSynAction :: TopLevelModuleName -> TCM (TCM TopLevelInfo)
recoverAbstrSynAction m = do
  env <- askTC
  ref <- liftIO $ newIORef Nothing
  pure $
    ifJustM (liftIO $ readIORef ref) pure $ localTC (const env) $ do
      srcFile <- findFile m
      src <- Imp.parseSource srcFile
      let srcOrigin = Imp.srcOrigin src
          topDecls = C.modDecls (Imp.srcModule src)
      info <- localTCState $ localTC (set eCurrentPath (Just (srcFileId srcFile))) $ do
        setScope emptyScopeInfo
        concreteToAbstract_ (TopLevel srcOrigin m topDecls)
      liftIO $ writeIORef ref (Just info)
      return info

-- | Record the side effects of a definition's pragma without compiling it.
-- Used for up-to-date modules that are skipped during compilation (Issue #486).
recordPragma :: Definition -> C ()
recordPragma def = processPragma (defName def) >>= \case
  InlinePragma      -> recordInlineSymbols def
  CompileToPragma s -> do
    r <- resolveStringName s
    case theDef def of
      Datatype{} -> recordCompileToData (defName def) r
      _          -> addCompileToName (defName def) r
  _                 -> return ()

-- Main compile function
------------------------

compile
  :: GlobalEnv -> ModuleEnv -> IsMain -> Definition
  -> TCM (CompiledDef, CompileOutput)
compile genv tlm _ def =
  withCurrentModule (qnameModule qname)
    $ runC genv tlm (optRewrites opts)
    $ setCurrentRangeQ qname
    $ compileAndTag <* postCompile
  where
    opts = globalOptions genv
    qname = defName def

    tag []   = []
    tag code = [(nameBindingSite $ qnameName qname, code)]

    compileAndTag :: C CompiledDef
    compileAndTag = tag <$> do
      p <- processPragma qname

      reportSDoc "agda2hs.compile" 5  $ text "Compiling definition:" <+> prettyTCM qname
      reportSDoc "agda2hs.compile" 45 $ text "Pragma:" <+> text (show p)
      reportSDoc "agda2hs.compile" 65 $ text "Compiling definition:" <+> pretty (theDef def)

      -- Record the classes of a deriving clause as used Prelude names, so that
      -- they are imported even when the Prelude import is restricted by a
      -- `using` directive (see issue #356).
      case p of
        DefaultPragma ds -> tellDerivingNames ds
        NewTypePragma ds -> tellDerivingNames ds
        GadtPragma ds    -> tellDerivingNames ds
        DerivePragma s   -> tellDerivingStrategyNames s
        _                -> return ()

      isInstance <- anyM (isClassName . instanceClass) $ defInstance def

      reportSDoc "agda2hs.compile" 15  $ text "Is instance?" <+> prettyTCM isInstance

      case (p , theDef def) of
        (NoPragma            , _         ) -> return []
        (ExistingPragma      , _         ) -> [] <$ tellDefinitionExport def
        (ExistingClassPragma , Record{}  ) -> [] <$ tellDefinitionExport def
        (ExistingClassPragma , _         ) -> agda2hsErrorM $
          text "The `existing-class` keyword can only be applied to a record, but"
            <+> prettyTCM (defName def) <+> text "is not a record"
        (UnboxPragma s       , Record{}  ) -> [] <$ checkUnboxPragma def
        (TransparentPragma   , Function{}) -> [] <$ checkTransparentPragma def
        (InlinePragma        , Function{}) -> [] <$ recordInlineSymbols def
        (TuplePragma b       , Record{}  ) -> return []
        (CompileToPragma s   , _         ) | isInstance -> [] <$ checkCompileToInstancePragma def s
        (CompileToPragma s   , Datatype{}) -> [] <$ checkCompileToDataPragma def s
        (CompileToPragma s   , Function{}) -> [] <$ checkCompileToFunctionPragma def s

        (ClassPragma ms      , Record{}  ) -> pure <$> compileRecord (ToClass ms) def
        (NewTypePragma ds    , Record{}  ) -> pure <$> compileRecord (ToRecord ToNewType ds) def
        (NewTypePragma ds    , Datatype{}) -> compileData ToNewType ds def
        (GadtPragma ds       , Datatype{}) -> compileData ToGadt ds def
        (GadtPragma _        , _         ) -> agda2hsErrorM $
          text "The `gadt` keyword can only be applied to a datatype, but"
            <+> prettyTCM (defName def) <+> text "is not a datatype"
        (DefaultPragma ds    , Datatype{}) -> compileData ToData ds def
        (DerivePragma s      , _         ) | isInstance -> compileInstanceChecked (ToDerivation s)
        (DefaultPragma _     , Axiom{}   ) | isInstance -> compileInstanceChecked (ToDerivation Nothing)
        (DefaultPragma _     , _         ) | isInstance -> compileInstanceChecked ToDefinition
        (DefaultPragma _     , Axiom{}   ) -> compilePostulate def
        (DefaultPragma _     , Function{}) -> compileFun def
        (DefaultPragma ds    , Record{}  ) -> pure <$> compileRecord (ToRecord ToData ds) def

        _ -> agda2hsErrorM $ text "Don't know how to compile" <+> prettyTCM (defName def)

    postCompile :: C ()
    postCompile = whenM (gets $ lcaseUsed >>> (> 0)) $ tellExtension Hs.LambdaCase

    -- Compile an instance, first checking that it is not for a type that is
    -- itself compiled to another Haskell type (in which case it must have a
    -- compile-to pragma instead).
    compileInstanceChecked :: InstanceTarget -> C [Hs.Decl ()]
    compileInstanceChecked target = do
      requireCompileToInstancePragma def
      pure <$> compileInstance target def

verifyOutput ::
  GlobalEnv -> ModuleEnv -> IsMain -> TopLevelModuleName
  -> [(CompiledDef, CompileOutput)] -> TCM ()
verifyOutput _ _ _ m ls = do
  reportSDoc "agda2hs.compile" 5 $ text "Checking generated output before rendering: " <+> prettyTCM m
  ensureUniqueConstructors
  ensureUniqueTopLevelNames
  ensureNoOutputFromHsModules
  where
    ensureUniqueConstructors = do
      let allCons = do
            (r, _) <- ls
            (_, a) <- r
            Hs.DataDecl _ _ _ _ cons _ <- a
            Hs.QualConDecl _ _ _ con <- cons
            return $ case con of
              Hs.ConDecl _ n _ -> n
              Hs.InfixConDecl _ _ n _ -> n
              Hs.RecDecl _ n _ -> n
          duplicateCons = filter ((> 1) . length) . group . sort  $ allCons
      when (length duplicateCons > 0) $
        agda2hsErrorM $ vcat (map (\x -> text $ "Cannot generate multiple constructors with the same identifier: " <> Hs.prettyPrint (headWithDefault __IMPOSSIBLE__ x)) duplicateCons)

    -- Haskell does not have local modules, so definitions from different
    -- modules are all compiled to the top level and must have distinct names
    -- (see Issue #122).
    ensureUniqueTopLevelNames = do
      let allNames = [ n | (cdef, _) <- ls, (_, ds) <- cdef, d <- ds, n <- declaredNames d ]
          duplicateNames = filter ((> 1) . length) . group . sort $ allNames
      when (length duplicateNames > 0) $
        agda2hsErrorM $ vcat (map (\x -> text $ "Cannot generate multiple definitions with the same name: " <> Hs.prettyPrint (headWithDefault __IMPOSSIBLE__ x)) duplicateNames)

    -- Haskell modules bind existing Haskell modules, so they must not produce any code.
    ensureNoOutputFromHsModules = when (hsModuleKind m == HsModule) $ do
      case [ r | (cdef, _) <- ls, (r, ds) <- cdef, not (null ds) ] of
        r : _ -> setCurrentRange r $ do
          reportSDoc "agda2hs.compile" 10 $ text "Haskell module" <+> prettyTCM m <+> text "has non-null output."
          rejectInHsModule "`{-# COMPILE AGDA2HS ... #-}` pragmas that produce Haskell code."
        [] -> return ()
      getForeignCode >>= \case
        ForeignCode r _ : _ -> setCurrentRange r $
          rejectInHsModule "`{-# FOREIGN AGDA2HS ... #-}` pragmas."
        [] -> return ()

    rejectInHsModule what = agda2hsErrorM $ hsep
      (  pwords "The `Haskell.` namespace is reserved for binding existing Haskell modules, so the module"
      ++ [text "`" <> prettyTCM m <> text "`"]
      ++ pwords "should not contain any"
      ++ pwords what
      )
