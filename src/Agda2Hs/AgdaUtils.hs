module Agda2Hs.AgdaUtils where

import qualified Data.Map as Map
import Data.Maybe ( fromMaybe, isJust )
import qualified Data.Set as Set
import Data.String ( fromString )

import Agda.Compiler.Backend hiding ( Args )

import Agda.Interaction.BasicOps ( parseName )
import Agda.Interaction.FindFile ( findFile' )

import qualified Agda.Syntax.Abstract as A
import qualified Agda.Syntax.Abstract.Views as A
import Agda.Syntax.Common ( defaultArg )
import Agda.Syntax.Common.Pretty ( prettyShow )
import qualified Agda.Syntax.Concrete as C
import Agda.Syntax.Internal
import Agda.Syntax.Position ( noRange )
import Agda.Syntax.Scope.Base
import Agda.Syntax.Scope.Monad
import Agda.Syntax.TopLevelModuleName
import Agda.Syntax.Translation.ConcreteToAbstract
  ( TopLevelInfo, topLevelDecls )

import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Reduce ( reduceDefCopy )
import Agda.TypeChecking.Sort
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Telescope

import Agda.Utils.Either ( isRight )
import Agda.Utils.GetOpt ( ArgDescr (..), OptDescr (..) )
import Agda.Utils.Impossible ( __IMPOSSIBLE__ )
import qualified Agda.Utils.List1 as List1
import Agda.Utils.Monad ( foldM, ifM )

import AgdaInternals ()

multilineText :: Monad m => String -> m Doc
multilineText s = vcat $ map text $ lines s

(~~) :: QName -> String -> Bool
q ~~ s = prettyShow q == s

-- | Apply a clause's telescope arguments to a local where definition.
-- i.e. reverse Agda's λ-lifting
applyUnderTele :: Definition -> Args -> Definition
applyUnderTele d as = raise (length as) d `apply` as

-- | Convert the final 'Proj' projection elimination into a
--   'Def' projection application.
unSpine1 :: Term -> Term
unSpine1 v =
  case hasElims v of
    Just (h, es) -> fromMaybe v $ loop h [] es
    Nothing      -> v
  where
    loop :: (Elims -> Term) -> Elims -> Elims -> Maybe Term
    loop h res es =
      case es of
        []             -> Nothing
        Proj o f : es' -> Just $ fromMaybe (Def f (Apply (defaultArg v) : es')) $ loop h (Proj o f : res) es'
        e        : es' -> loop h (e : res) es'
      where v = h $ reverse res

-- | Map over the body of all clauses of a function definition.
mapDef :: (Term -> Term) -> Definition -> Definition
mapDef f d = d{ theDef = mapDefn (theDef d) }
  where
    mapDefn def@Function{} = def{ funClauses = map mapClause (funClauses def) }
    mapDefn defn = defn

    mapClause c = c{ clauseBody = f <$> clauseBody c }

topLevelModuleNameForModuleName :: ModuleName -> TCM TopLevelModuleName
topLevelModuleNameForModuleName = topLevelModuleName . rawTopLevelModuleNameForModuleName

isTopLevelModule :: ModuleName -> TCM (Maybe TopLevelModuleName)
isTopLevelModule m = do
  tlm <- topLevelModuleNameForModuleName m
  ifM (isRight <$> findFile' tlm) (return $ Just tlm) (return Nothing)

-- | Get the toplevel module parent to a given module.
getTopLevelModuleForModuleName :: ModuleName -> TCM TopLevelModuleName
getTopLevelModuleForModuleName = loop . mnameToList
  where
    loop ns
      | null ns   = __IMPOSSIBLE__
      | otherwise = isTopLevelModule (MName ns) >>= \case
          Nothing  -> loop (init ns)
          Just tlm -> return tlm

-- | Get the toplevel module parent to a given a name.
getTopLevelModuleForQName :: QName -> TCM TopLevelModuleName
getTopLevelModuleForQName = getTopLevelModuleForModuleName . qnameModule

-- | Group names by their defining toplevel module.
groupByTopLevelModule :: (Foldable t) => t QName -> TCM (Map.Map TopLevelModuleName (Set.Set QName))
groupByTopLevelModule = flip foldM Map.empty $ \acc name -> do
  mod <- getTopLevelModuleForQName name
  pure $! Map.insertWith (<>) mod (Set.singleton name) acc

-- | Make the active module parameters visible to Agda's instance canonicity
-- checks. The checker reconstructs the module context from its checkpoint;
-- in nested compilation contexts, the original checkpoint omits parameters
-- currently in scope. Recording the active checkpoint preserves them.
setModuleCheckpointForInstanceChecking :: ModuleName -> TCM ()
setModuleCheckpointForInstanceChecking m =
  asksTC (envCurrentCheckpoint . envTCContext) >>= setModuleCheckpoint m

lookupModuleInCurrentModule :: C.Name -> TCM [AbstractModule]
lookupModuleInCurrentModule x =
  List1.toList' . Map.lookup x . nsModules . thingsInScope [PublicNS, PrivateNS] <$> getCurrentScope

-- | Try to unfold a definition if introduced by module application.
maybeUnfoldCopy
  :: PureTCM m
  => QName -- ^ Name of the definition.
  -> Elims
  -> (Term -> m a)
  -- ^ Callback if the definition is indeed a copy.
  -> (QName -> Elims -> m a)
  -- ^ Callback if the definition isn't a copy.
  -> m a
maybeUnfoldCopy f es onTerm onDef =
  reduceDefCopy f es >>= \case
    NoReduction ()   -> onDef f es
    YesReduction _ t -> onTerm t

-- | Check whether the given definition comes from a record module.
inRecordMod :: MonadTCM m => QName -> m Bool
inRecordMod = liftTCM . fmap isJust . isDatatypeModule . qnameModule


-- | Check whether a pattern is forced.
isForcedPat :: DeBruijnPattern -> Bool
isForcedPat = \case
  VarP{}        -> False
  DotP{}        -> True
  ConP c cpi ps -> conPLazy cpi
  LitP{}        -> False
  ProjP{}       -> False
  IApplyP{}     -> False
  DefP{}        -> False

endsInSort :: (PureTCM m, MonadBlock m) => Type -> m Bool
endsInSort t = do
  TelV tel b <- telView t
  addContext tel $ ifIsSort b (\_ -> return True) (return False)

-- Heavily butchered version of the private function informationOptions in
-- Agda.Interaction.Options.Base, just for the purpose of checking if the
-- user has requested any information so we can disable the backend.
infoFlags :: [OptDescr ()]
infoFlags =
    [ Option ['V']  ["version"] (NoArg ()) ""
    , Option []     ["numeric-version"] (NoArg ()) ""
    , Option ['?']  ["help"] (OptArg (const ()) "HELP_TOPIC") ""
    , Option []     ["emacs-mode"] (ReqArg (const ()) "EMACS_MODE_COMMAND") ""
    , Option []     ["print-agda-dir"] (NoArg ()) ""
    , Option []     ["print-agda-app-dir"] (NoArg ()) ""
    , Option []     ["print-agda-data-dir"] (NoArg ()) ""
    , Option []     ["print-options"] (NoArg ()) ""
    , Option []     ["setup"] (NoArg ()) ""
    ]

resolveStringName :: MonadTCM m => String -> m QName
resolveStringName s = do
  rname  <- liftTCM $ resolveName =<< parseName noRange s
  case rname of
    DefinedName _ aname _ -> return $ anameName aname
    _ -> liftTCM $ typeError $ CustomBackendError "agda2hs" $ fromString $ "Couldn't find " ++ s

isPublicName :: (MonadTCM m) => QName -> m Bool
isPublicName qname = liftTCM $ do
  scopeInfo <- getScope
  let pubNames = Set.mapMonotonic anameName $ publicNames scopeInfo
  reportSDoc "agda2hs.public" 40 $ pretty pubNames
  pure $! Set.member qname pubNames

-- | The names that a module exports itself, as opposed to the names that are
-- only reachable through one of its public submodules. In particular, this
-- excludes the fields of a record, which live in the module named after the
-- record, unless they are explicitly opened with @open R public@.
moduleExports :: ScopeInfo -> Set.Set QName
moduleExports scopeInfo =
  Set.fromList $ map anameName $ concatMap List1.toList $
    maybe [] (Map.elems . exportedNamesInScope)
      (Map.lookup (scopeInfo ^. scopeCurrent) (scopeInfo ^. scopeModules))

-- | Check whether a name is exported from the module in which it is defined.
-- For a record field this holds exactly when the record module is opened
-- publicly (with @open R public@) in the module that defines the record.
isExportedFromDefiningModule :: QName -> TCM Bool
isExportedFromDefiningModule qname = do
  current    <- getScope
  tlm        <- getTopLevelModuleForQName qname
  currentTLM <- getTopLevelModuleForModuleName (current ^. scopeCurrent)
  scopeInfo  <- if tlm == currentTLM then pure (Just current) else
    fmap (fmap (iInsideScope . miInterface)) (getVisitedModule tlm)
  pure $! maybe False (Set.member qname . moduleExports) scopeInfo

isPatternSyn :: (MonadTCM m) => QName -> m Bool
isPatternSyn qname = liftTCM $ Map.member qname <$> getAllPatternSyns

currentScope :: ScopeInfo -> Scope
currentScope info = fromMaybe __IMPOSSIBLE__ $ Map.lookup (_scopeCurrent info) (_scopeModules info)

insideDecls :: TopLevelInfo -> [A.Declaration]
insideDecls = A.deepUnscopeDecls . go . topLevelDecls
  where
    go = \case
      [A.Section _ _ _ _ decls] -> decls
      (_ : decls) -> go decls
      [] -> []
