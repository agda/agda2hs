-- | Simple generator for conformance-test modules.
--
-- A @.copy@ file lists which definitions to copy from the library, one line
-- per source module:
--
-- > Haskell.Prim.Integral: even odd gcd
--
-- The generator extracts the definitions (including any preceding
-- @TERMINATING@ pragmas and any fixity declarations) from the given library
-- modules and wraps them in a standalone Agda module outside the @Haskell.@
-- namespace, with @COMPILE AGDA2HS@ pragmas for every copied name.
module ConformanceCopy ( generateConformanceModule ) where

import Data.Char ( isAlphaNum, isSpace )
import Data.List ( dropWhileEnd, intercalate, isPrefixOf, nub )
import System.Directory ( doesFileExist )
import System.FilePath ( (</>) )

-- | Generate the text of a conformance module.
--
-- @baseDir@ is the path to @lib/base@, @modName@ is the module name to
-- generate and @spec@ is the contents of the corresponding @.copy@ file.
generateConformanceModule :: FilePath -> String -> String -> IO (Either String String)
generateConformanceModule baseDir modName spec = do
  let specs = parseSpec spec
      names = concatMap csNames specs
      tupleNames = concatMap csNames
        [ s | s <- specs, csModule s == "Haskell.Prim.Tuple" ]
      copySpecs = map (\s -> s { csNames = filter (not . isSpecialPrim) (csNames s) }) specs
  results <- mapM (extractFromSpec baseDir) copySpecs
  case sequence results of
    Left err -> return (Left err)
    Right extracted -> do
      let fixities = nub (concatMap exFixities extracted)
          blocks = concatMap exBlocks extracted
      return $ Right $ unlines $
        [ "module " ++ modName ++ " where"
        , ""
        , "-- This file was generated from the .copy specification."
        , "-- Do not edit by hand."
        , ""
        , "{-# FOREIGN AGDA2HS"
        , "import Prelude hiding (" ++ intercalate ", " (map toHsName names) ++ ")"
        , "#-}"
        , ""
        , "open import Haskell.Prelude hiding (" ++ intercalate "; " names ++ ")"
        , "open import Haskell.Prim using (eqNat; ltNat; addNat; monusNat; mulNat; the; pos; negsuc; w2n; n2w; Word64; c2n; primStringToList; primStringFromList; primStringAppend; primStringEquality; primShowNat; primShowChar; primShowInteger)"
        , "open import Haskell.Prim.Dec"
        , "open import Haskell.Prim.Refinement"
        , "open import Haskell.Prim.EqLaw"
        , "open import Haskell.Prim.RecNat using (predNat)"
        , "open import Haskell.Prim.Alternative"
        , "open import Haskell.Prim.MonadPlus"
        , "open import Haskell.Prim.Foldable using (toList)"
        , "open import Haskell.Prim.Tuple" ++
            if null tupleNames then "" else
              " hiding (" ++ intercalate "; " tupleNames ++ ")"
        , "open import Haskell.Prim.Integer using (integerFromNat; integerNegate; integerLt; integerEq; integerToNat; absIsNonNegative)"
        , "open import Haskell.Prim.Word using (2⁶⁴)"
        , "open import Haskell.Prim.Int using (2⁶³; maxIntNat)"
        , "open import Haskell.Prim.Enum using (errorEnumBounds; nonNegativeInteger)"
        , "open import Haskell.Prim.Bounded using (minBoundInt; maxBoundInt; minBoundWord; maxBoundWord)"
        , "open import Haskell.Prim.Integral using (errorNegativeExponent; absNonNegative)"
        , "open import Haskell.Prim.Num using (errorNumFromIntegerNat)"
        , ""
        ] ++ fixities ++ [ "" ] ++ map snd blocks

-- | Definitions that are compiled specially by agda2hs and therefore must
-- not be copied (their implementations use Nat/Integer pattern matching).
isSpecialPrim :: String -> Bool
isSpecialPrim n = n `elem` ["predNat", "integerToNat"]

data CopySpec = CopySpec
  { csModule :: String
  , csNames  :: [String]
  }

data Extracted = Extracted
  { exFixities :: [String]
  , exBlocks   :: [(String, String)]
  }

parseSpec :: String -> [CopySpec]
parseSpec = concatMap parseLine . lines
  where
    parseLine raw
      | null line = []
      | "--" `isPrefixOf` line = []
      | otherwise =
          case break (== ':') line of
            (modName, ':' : rest) ->
              let modName' = trim modName
              in [ CopySpec modName' (words rest) | not (null modName') ]
            _ -> []
      where
        line = trim raw

trim :: String -> String
trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

-- | Extract the requested definitions from one source module.
extractFromSpec :: FilePath -> CopySpec -> IO (Either String Extracted)
extractFromSpec baseDir (CopySpec modName names) = do
  let path = baseDir </> moduleFilePath modName
  exists <- doesFileExist path
  if not exists
    then return (Left $ "source module not found: " ++ path)
    else do
      src <- lines <$> readFile path
      let fixities =
            [ line
            | line <- src
            , isFixityLine line
            , any (`elem` words line) names
            ]
          extractAll [] acc = Right (reverse acc)
          extractAll (n:ns) acc =
            case extractDefinition modName src n of
              Left err -> Left err
              Right block ->
                let withPragma = unlines block ++
                      "\n{-# COMPILE AGDA2HS " ++ n ++ " #-}\n"
                in extractAll ns ((n, withPragma) : acc)
      return $ fmap (Extracted fixities) (extractAll names [])

moduleFilePath :: String -> FilePath
moduleFilePath modName =
  case break (== '.') modName of
    (a, []) -> a ++ ".agda"
    (a, _ : rest) -> a </> moduleFilePath rest

isFixityLine :: String -> Bool
isFixityLine line =
  any (`isPrefixOf` line) ["infix ", "infixl ", "infixr "]

extractDefinition :: String -> [String] -> String -> Either String [String]
extractDefinition modName src name =
  case findIndex (\l -> matchesDecl name l) src of
    Nothing -> Left ("definition not found: " ++ modName ++ "." ++ name)
    Just i ->
      let pragmaStart = findPragmaStart src i
          block = takeBlock name src i
          pragmas = take (i - pragmaStart) (drop pragmaStart src)
      in Right (pragmas ++ block)
  where
    findIndex p = go 0
      where
        go _ [] = Nothing
        go n (x:xs)
          | p x = Just n
          | otherwise = go (n + 1) xs

    findPragmaStart src' i = go i
      where
        go 0 = 0
        go j =
          case drop (j - 1) src' of
            (prev : _) -> if isLocalPragma prev then go (j - 1) else j
            [] -> j

    isLocalPragma l =
      "{-" `isPrefixOf` trim l &&
      not ("{-# OPTIONS" `isPrefixOf` trim l) &&
      not ("{-# LANGUAGE" `isPrefixOf` trim l) &&
      not ("{-# COMPILE" `isPrefixOf` trim l)

    takeBlock name' src' i = trimBlock (go (drop i src'))
      where
        go [] = []
        go (l:ls)
          | null l = l : go ls
          | isTopLevel l && not (matchesDecl name' l) = []
          | otherwise = l : go ls

    isTopLevel l = case l of
      (c:_) -> not (isSpace c)
      []    -> False

    trimBlock = dropWhileEnd null

-- | A line starts a declaration or clause of @name@ if it begins with the
-- name at column 0 followed by a separator.
matchesDecl :: String -> String -> Bool
matchesDecl name line =
  (name `isPrefixOf` line &&
    case drop (length name) line of
      []    -> True
      (c:_) -> isSeparator c) ||
  isInfixClause name line
  where
    isSeparator :: Char -> Bool
    isSeparator c = c `elem` (" \t:=({" :: String)

-- | An operator definition can also be written with infix clauses, e.g.
-- @[] ++ ys = ys@ for @_++_@. Match such clauses by checking for the
-- operator on the left-hand side of the definition.
isInfixClause :: String -> String -> Bool
isInfixClause name line =
  case name of
    '_' : rest
      | not (null rest) && last rest == '_' ->
          let op  = init rest
              lhs = takeWhile (/= "=") (words line)
          in not (null op) && op `elem` lhs
    _ -> False

-- | Translate an Agda name to the corresponding Haskell name for hiding from
-- the Haskell Prelude.
toHsName :: String -> String
toHsName name = map subscript $ case name of
  '_' : rest ->
    case reverse rest of
      '_' : revMid ->
        let mid = reverse revMid
        in if null mid
             then name
             else if all isSymbolChar mid
                    then "(" ++ mid ++ ")"
                    else mid
      _ -> name
  _ -> name
  where
    isSymbolChar c = not (isAlphaNum c) && c /= '_' && not (isSpace c)
    -- Keep this in sync with agda2hs's hsName translation.
    subscript '₋' = '_'
    subscript c   = c
