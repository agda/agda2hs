{-# LANGUAGE FlexibleInstances, MultiParamTypeClasses, TypeFamilies #-}
module Agda2Hs.Compile.Types where

import Control.Monad.Trans ( MonadTrans(lift) )
import Control.Monad.Trans.RWS.CPS (RWST(..), runRWST, rwsT )
import Control.Monad.Trans.Control (MonadTransControl(..))
import Control.Monad.State ( StateT(..) )
import Control.DeepSeq ( NFData(..) )

import Data.IORef
import Data.Set ( Set )
import qualified Data.Set as Set
import Data.Map ( Map )
import qualified Data.Map as Map
import Data.String ( IsString(..) )

import Agda.Compiler.Backend hiding ( Strictness )
import Agda.Syntax.Position ( Range )
import Agda.Syntax.Translation.ConcreteToAbstract ( TopLevelInfo )
import Agda.TypeChecking.Warnings ( MonadWarning )
import Agda.Utils.Haskell.Syntax ( Strictness )
import Agda.Utils.Monad ( bracket_ )
import Agda.Utils.Null
import Agda.Utils.Impossible

import qualified Agda2Hs.Language.Haskell as Hs

data GlobalEnv = GlobalEnv
  { globalOptions :: Options
  , compileToMap :: IORef (Map QName QName)
  -- ^ names with a compile-to pragma
  , inlineSymbols :: IORef (Set QName)
  -- ^ names of functions that should be inlined
  }

data ModuleEnv = ModuleEnv
  { moduleName :: TopLevelModuleName
  , moduleAbstrSyn :: TCM TopLevelInfo
  -- ^ recovers the abstract syntax of the current module on first use
  }

type ModuleRes   = ()
type CompiledDef = [Ranged [Hs.Decl ()]]
type Ranged a    = (Range, a)

type Code = (Hs.Module Hs.SrcSpanInfo, [Hs.Comment])

-- | Custom substitution for a given definition.
data Rewrite = Rewrite
  { rewFrom   :: String
    -- ^ The fully qualified name.
  , rewTo     :: String
    -- ^ The corresponding Haskell name.
  , rewImport :: Maybe String
    -- ^ Haskell module to import.
  }

type Rewrites = [Rewrite]

-- | A lookup table for rewrite rules.
type SpecialRules = Map String (Hs.Name (), Maybe Import)

-- | An item in an explicit Prelude import list. Constructors are grouped under
-- the type they belong to, so that both @Maybe(Just)@ and @Just@ can be
-- recorded while emitting a valid Haskell import.
data PreludeImport = PreludeImport
  { preludeImportName         :: Hs.Name ()
  , preludeImportConstructors :: Set (Hs.Name ())
  }
  deriving (Eq, Ord)

-- | The Prelude names used by a module, grouped by imported name. An entry with
-- a non-empty set of constructors corresponds to @Name(Con1, Con2)@; an empty
-- set corresponds to importing just @Name@.
type PreludeImportMap = Map (Hs.Name ()) (Set (Hs.Name ()))

data PreludeOptions = PreludeOpts
  { preludeImplicit  :: Bool
  , preludeImports   :: Maybe [PreludeImport]
  , preludeHiding    :: [Hs.Name ()]
  , preludeQualifier :: Qualifier
  }
  deriving (Eq)
  -- ^ whether Prelude functions should be implicitly imported; if yes, then NamesToImport is a "hiding" list


data Options = Options
  { optIsEnabled  :: Bool
  , optOutDir     :: Maybe FilePath
  , optConfigFile :: Maybe FilePath
  , optExtensions :: [Hs.Extension]
  , optRewrites   :: SpecialRules
  , optPrelude    :: PreludeOptions
  , optPreludeConfigured :: Bool
    -- ^ whether the Prelude handling was set explicitly in the config file;
    -- if so it takes precedence over the @open import Haskell.Prelude@
    -- directives in the source module.
  }

-- Required by Agda-2.6.2, but we don't really care.
instance NFData Options where
  rnf _ = ()

-- | Names of local declarations (in @where@ blocks).
type LocalDecls = [QName]

data CompileEnv = CompileEnv
  { globalEnv :: GlobalEnv
  -- ^ global environment
  , currModule :: TopLevelModuleName
  -- ^ the current module we are compiling
  , currModuleAbstrSyn :: TCM TopLevelInfo
  -- ^ recovers the abstract syntax of the current module on first use
  , minRecordName :: Maybe ModuleName
  -- ^ keeps track of the current minimal record we are compiling
  , isNestedInType :: Bool
  -- ^ if we're inside an argument of a type and need an explicit forall
  , locals :: LocalDecls
  -- ^ keeps track of the current clause's where declarations
  , compilingLocal :: Bool
  -- ^ whether we are currently compiling a where clause or pattern-matching lambda
  , whereModules :: [ModuleName]
  -- ^ the where-blocks currently in scope
  , copatternsEnabled :: Bool
  -- ^ whether copatterns should be allowed when compiling patterns
  , rewrites :: SpecialRules
  -- ^ Special compilation rules.
  , writeImports :: Bool
  -- ^ whether we should add imports of compiled names
  , writeExports :: Bool
  -- ^ whether we should add exports of compiled names
  , checkNames :: Bool
  -- ^ whether we should check validity of compiled names
  , genSignature :: Bool
  -- ^ whether we should generate type signatures for functions
  }

data Qualifier
  = Unqualified (Maybe (Hs.ModuleName ()))
  | QualifiedAs (Maybe (Hs.ModuleName ()))
  deriving (Eq, Ord)

isQualified :: Qualifier -> Bool
isQualified QualifiedAs{} = True
isQualified _             = False

-- | The @as@ part of the import, if any.
importAlias :: Qualifier -> Maybe (Hs.ModuleName ())
importAlias = \case
  Unqualified m   -> m
  QualifiedAs m   -> m

prettyQualifier :: Qualifier -> String
prettyQualifier = \case
  Unqualified Nothing    -> "unqualified"
  Unqualified (Just m)   -> "as " ++ Hs.pp m
  QualifiedAs Nothing    -> "qualified"
  QualifiedAs (Just m)   -> "qualified as " ++ Hs.pp m

-- | Encoding of a Haskell module import statement.
data Import = Import
  { _importModule    :: Hs.ModuleName ()
  , _importQualified :: Qualifier
  , _importParent    :: Maybe NamespacedName
  , _importName      :: NamespacedName
                    -- ^^ the namespace part is 'Hs.TypeNamespace' when the name is type operator
  , _importRange     :: Range
                    -- ^^ source range of the definition that triggered this import
  }
  | ImportInstances (Hs.ModuleName ())
  | ImportModule (Hs.ModuleName ()) (Maybe (Hs.ModuleName ())) -- for reexport

importModule :: Import -> Hs.ModuleName ()
importModule (Import{ _importModule = mod }) = mod
importModule (ImportInstances mod) = mod
importModule (ImportModule mod _) = mod

type Imports = [Import]

-- | Encoding of a Haskell module export list.
data Export
  = ExportFun (Hs.Name ())
  | ExportType (Hs.Name ())
  | ExportData (Hs.Name ())
  | ExportDataCons (Hs.Name ()) [Hs.Name ()]
  | ExportClass (Hs.Name ())
  | ExportModule (Hs.ModuleName ())
  deriving (Eq, Ord)

type Exports = [Export]

-- | Output produced during the compilation of a module
data CompileOutput = CompileOutput
  { imports :: Imports
  -- ^ Haskell import statements.
  , exports :: Exports
  -- ^ Haskell export list.
  , haskellExtensions :: [Hs.KnownExtension]
  -- ^ Required language extensions.
  , usedPreludeNames :: PreludeImportMap
  -- ^ Names that are used from the Haskell Prelude (qualified or not). These
  -- must not be hidden by the @hiding@ directive of
  -- @open import Haskell.Prelude@, and must be imported when a @using@
  -- directive restricts the Prelude import; otherwise the generated code would
  -- no longer compile.
  }

instance Semigroup CompileOutput where
  CompileOutput imps exps exts names <> CompileOutput imps' exps' exts' names' =
    CompileOutput (imps <> imps') (exps <> exps') (exts <> exts')
      (Map.unionWith Set.union names names')

instance Monoid CompileOutput where
  mempty = CompileOutput mempty mempty mempty mempty

-- | State used while compiling a single module.
newtype CompileState = CompileState
  { lcaseUsed :: Int
    -- ^ How many @\case@ have been generated in the output Haskell code.
    --   Can be removed by subsequent program transformations, hence the StateT.
  }


-- NOTE: C should really be a newtype for abstraction's sake
--       but none of the Agda instances are defined for RWST(.CPS)

-- | Compilation monad.
type C = RWST CompileEnv CompileOutput CompileState TCM

-- some missing instances from the Agda side
instance HasFresh i => MonadFresh i C
instance MonadTCState C
instance MonadFileId C
instance Monoid w => MonadTransControl (RWST r w s) where
  type StT (RWST r w s) a = (a, s, w)
  liftWith f = rwsT $ \r s -> fmap (, s, mempty) (f $ \t -> runRWST t r s)
  restoreT mSt = rwsT $ \_ _ -> mSt
instance MonadTCEnv C
instance HasOptions C
instance ReadTCState C
instance MonadTCM C
instance MonadTrace C where
  traceClosureCall c f = rwsT $ \ r s -> traceClosureCall c $ runRWST f r s
instance MonadInteractionPoints C where
instance MonadDebug C where
instance HasConstInfo C where
instance MonadReduce C where
instance MonadAddContext C where
instance HasBuiltins C where
instance MonadBlock C where
  catchPatternErr h m = rwsT $ \ r s ->
    let run x = runRWST x r s in catchPatternErr (run . h) (run m)
instance MonadStConcreteNames C where
  runStConcreteNames m = rwsT $ \r s -> runStConcreteNames $ StateT $ \ns -> do
    ((x, ns'), s', w) <- runRWST (runStateT m ns) r s
    pure ((x, s', w), ns')
instance MonadWarning C where
instance IsString a => IsString (C a) where fromString = pure . fromString
instance PureTCM C where
instance Null a => Null (C a) where
  empty = lift empty
  null = __IMPOSSIBLE__
instance Semigroup a => Semigroup (C a) where (<>) = liftA2 (<>)

-- | Run a computation with the type checking state restored afterwards, like
--   'Agda.TypeChecking.Monad.localTCState' but for the compilation monad.
localCState :: C a -> C a
localCState = bracket_ getTC (liftTCM . putTCPreservingStats)

-- | Determines how a 'Dom Type' is treated during compilation.
data DomOutput = DODropped | DOInstance | DOType | DOTerm

-- | Agda @Dom Type@ can get compiled in three ways.
data CompiledDom
  = DomType Strictness (Hs.Type ())
    -- ^ To a Haskell type (with perhaps a strictness annotation)
  | DomConstraint (Hs.Asst ())
    -- ^ To a typeclass constraint
  | DomForall (Maybe (Hs.TyVarBind ()))
    -- ^ To a forall, with an optional type variable declaration. If Nothing, this is an implicit forall; otherwise, explicit.
  | DomDropped
    -- ^ To nothing (e.g. erased proofs)

-- | Whether a datatype/record should be compiled as a @newtype@ haskell definition,
--   a gadt-style datatype, or a regular datatype.
data DataTarget
  = ToNewType
  | ToGadt
  | ToData
  deriving (Eq)

-- | Compilation target for an Agda record definition.
data RecordTarget
  = ToRecord DataTarget [Hs.Deriving ()]
  | ToClass [String]

-- | Compilation target for an Agda instance declaration.
-- Either to an actual declaration, or a derived instance.
data InstanceTarget
  = ToDefinition
  | ToDerivation (Maybe (Hs.DerivStrategy ()))

-- Used when compiling imports. If there is a type operator, we can append a "type" namespace here.
data NamespacedName = NamespacedName
  { nnNamespace :: Hs.Namespace ()
  , nnName      :: Hs.Name ()
  } deriving (Eq, Ord)
