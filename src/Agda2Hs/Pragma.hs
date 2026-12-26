module Agda2Hs.Pragma where

import Data.List ( isPrefixOf )
import qualified Data.Map as Map
import qualified Data.Text as Text

import Agda.Compiler.Backend hiding ( Strictness )
import Agda.Compiler.Common ( curIF )

import Agda.Syntax.Position
import Agda.TypeChecking.Pretty ( text )

import Agda.Utils.FileName ( filePath )
import Agda.Utils.Maybe ( caseMaybeM )
import Agda.Utils.Maybe.Strict ( toLazy )
import Agda.Utils.Monad ( ifM )

import Agda2Hs.AgdaUtils ( isPatternSyn )
import Agda2Hs.Compile.Types

import qualified Agda2Hs.Language.Haskell as Hs
import Agda2Hs.Language.Haskell.Utils ( srcLocToRange )

pragmaName :: Text.Text
pragmaName = "AGDA2HS"

languagePragmas :: Code -> [Hs.Extension]
languagePragmas (Hs.Module _ _ ps _ _, _) =
  [ Hs.parseExtension s | Hs.LanguagePragma _ ss <- ps, Hs.Ident _ s <- ss ]
languagePragmas _ = []

getForeignCode :: TCM [ForeignCode]
getForeignCode =
  reverse . maybe [] getForeignCodeStack . Map.lookup pragmaName . iForeignCode <$> curIF

getForeignPragmas :: [Hs.Extension] -> TCM [(Range, Code)]
getForeignPragmas exts = getCode exts =<< getForeignCode
  where
    getCode :: [Hs.Extension] -> [ForeignCode] -> TCM [(Range, Code)]
    getCode _ [] = return []
    getCode exts (ForeignCode r code : pragmas) = do
          let Just file = fmap (filePath . rangeFilePath) $ toLazy $ rangeFile r
              pmode = Hs.defaultParseMode { Hs.parseFilename     = file,
                                            Hs.ignoreLinePragmas = False,
                                            Hs.extensions        = exts }
              line = case posLine <$> rStart r of
                       Just l  -> "{-# LINE " ++ show l ++ show file ++ " #-}\n"
                       Nothing -> ""
          case Hs.parseWithComments pmode (line ++ code) of
            Hs.ParseFailed loc msg -> setCurrentRange (srcLocToRange loc) $ typeError <$> CustomBackendError "agda2hs" =<< text msg
            Hs.ParseOk m           -> ((r, m) :) <$> getCode (exts ++ languagePragmas m) pragmas

data ParsedPragma
  = NoPragma
  | InlinePragma
  | DefaultPragma [Hs.Deriving ()]
  | ClassPragma [String]
  | ExistingPragma
  | ExistingClassPragma
  | UnboxPragma UnboxMode
  | TransparentPragma
  | NewTypePragma [Hs.Deriving ()]
  | TuplePragma Hs.Boxed
  | GadtPragma [Hs.Deriving ()]
  | CompileToPragma String
  | DerivePragma (Maybe (Hs.DerivStrategy ()))
  deriving (Eq, Show)

data UnboxMode = UnboxLazy | UnboxStrict
  deriving (Eq, Show)

derivePragma :: String
derivePragma = "derive"

newtypePragma :: String
newtypePragma = "newtype"

gadtPragma :: String
gadtPragma = "gadt"

-- | Extensions needed to parse deriving clauses with strategies.
derivingParseExtensions :: [Hs.Extension]
derivingParseExtensions = map Hs.EnableExtension
  [ Hs.DerivingStrategies
  , Hs.DeriveAnyClass
  , Hs.GeneralizedNewtypeDeriving
  , Hs.DerivingVia
  ]

processDeriving :: (MonadTCM m) => Range -> String -> ([Hs.Deriving ()] -> ParsedPragma) -> m ParsedPragma
processDeriving r d pragma = liftTCM $ do
  -- parse a deriving clause for a datatype by tacking it onto a
  -- dummy datatype and then only keeping the deriving part
  let pmode = Hs.defaultParseMode { Hs.extensions = derivingParseExtensions }
  case Hs.parseDeclWithMode pmode ("data X = X " ++ d) of
    Hs.ParseFailed loc msg -> do
      setCurrentRange r $ typeError <$> CustomBackendError "agda2hs" =<< text msg
    Hs.ParseOk (Hs.DataDecl _ _ _ _ _ ds) ->
      return $ pragma (map (() <$) ds)
    Hs.ParseOk _ -> return $ pragma []

processStrategy :: (MonadTCM m) => Range -> String -> m (Maybe (Hs.DerivStrategy ()))
processStrategy r d = liftTCM $ do
  let exts = Hs.EnableExtension Hs.StandaloneDeriving : derivingParseExtensions
      pmode = Hs.defaultParseMode { Hs.extensions = exts }
  case Hs.parseDeclWithMode pmode ("deriving " ++ d ++ " instance Eq X") of
    Hs.ParseFailed loc msg -> do
      setCurrentRange r $ typeError <$> CustomBackendError "agda2hs" =<< text msg
    Hs.ParseOk (Hs.DerivDecl _ strategy _ _) ->
      return (fmap (() <$) strategy)
    Hs.ParseOk _ -> return Nothing

processPragma :: (MonadTCM m) => QName -> m ParsedPragma
processPragma qn =
  ifM (isPatternSyn qn) (pure NoPragma) $
  caseMaybeM (liftTCM $ getUniqueCompilerPragma pragmaName qn) (return NoPragma) $ \case
    CompilerPragma r s
      | "class" `isPrefixOf` s      -> return $ ClassPragma (words $ drop 5 s)
      | s == "inline"               -> return InlinePragma
      | s == "existing"             -> return ExistingPragma
      | s == "existing-class"       -> return ExistingClassPragma
      | s == "unboxed"              -> return $ UnboxPragma UnboxLazy
      | s == "unboxed-strict"       -> return $ UnboxPragma UnboxStrict
      | s == "transparent"          -> return TransparentPragma
      | s == "tuple"                -> return $ TuplePragma Hs.Boxed
      | s == "unboxed-tuple"        -> return $ TuplePragma Hs.Unboxed
      | s == "gadt"                 -> return $ GadtPragma []
      | "to" `isPrefixOf` s         -> return $ CompileToPragma (drop 3 s)
      | s == newtypePragma          -> return $ NewTypePragma []
      | s == derivePragma           -> return $ DerivePragma Nothing
      | derivePragma `isPrefixOf` s -> DerivePragma <$> processStrategy r (drop (length derivePragma + 1) s)
      | "deriving"   `isPrefixOf` s -> processDeriving r s DefaultPragma
      | (newtypePragma ++ " deriving") `isPrefixOf` s -> processDeriving r (drop (length newtypePragma + 1) s) NewTypePragma
      | (gadtPragma ++ " deriving") `isPrefixOf` s -> processDeriving r (drop (length gadtPragma + 1) s) GadtPragma
    _ -> return $ DefaultPragma []
