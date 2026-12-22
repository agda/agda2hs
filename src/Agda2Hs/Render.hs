module Agda2Hs.Render where

import Control.Monad ( when )
import Control.Monad.IO.Class ( MonadIO(liftIO) )

import Data.Bifunctor ( bimap )
import Data.Function ( on )
import Data.Generics ( listify )
import Data.List ( sortBy, nub, unzip5 )
import Data.Maybe ( fromMaybe )
import qualified Data.Map as Map
import qualified Data.Set as Set

import System.FilePath ( takeDirectory )
import System.Directory ( createDirectoryIfMissing )

import Agda.Compiler.Backend

import Agda.Syntax.Position
import Agda.Syntax.Common.Pretty ( prettyShow )
import Agda.Utils.Monad ( and2M, orM )

import Agda2Hs.Compile.Types
import Agda2Hs.Compile.Ports
import Agda2Hs.Compile.Utils ( moduleFileName, hsModuleKind, HsModuleKind(..) )
import qualified Agda2Hs.Language.Haskell as Hs
import Agda2Hs.Language.Haskell.Utils
  ( extToName, pp, moveToTop, insertParens )
import Agda2Hs.Pragma ( getForeignPragmas )

-- Rendering --------------------------------------------------------------

type Block = Ranged [String]

sortRanges :: [Ranged a] -> [a]
sortRanges = map snd . sortBy (compare `on` rLine . fst)

rLine :: Range -> Int
rLine r = fromIntegral $ fromMaybe 0 $ posLine <$> rStart r

renderBlocks :: [Block] -> String
renderBlocks = unlines . map unlines . sortRanges . filter (not . null . snd)

defBlock :: [Ranged [Hs.Decl ()]] -> [Block]
defBlock def = [ (r, map (pp . insertParens) ds) | (r, ds) <- def ]

renderLangExts :: [Hs.KnownExtension] -> String
renderLangExts exts
  | null exts = ""
  | otherwise = pp (Hs.LanguagePragma () $ nub $ map extToName exts) ++ "\n"

codePragmas :: [Ranged Code] -> [Block]
codePragmas code = [ (r, map pp ps) | (r, (Hs.Module _ _ ps _ _, _)) <- code ]

codeBlocks :: [Ranged Code] -> [Block]
codeBlocks code = [(r, [uncurry Hs.exactPrint $ moveToTop $ noPragmas mcs]) | (r, mcs) <- code, nonempty mcs]
  where noPragmas (Hs.Module l h _ is ds, cs) = (Hs.Module l h [] is ds, cs)
        noPragmas m                           = m
        nonempty (Hs.Module _ _ _ is ds, cs) = not $ null is && null ds && null cs
        nonempty _                           = True

-- Generating the files -------------------------------------------------------

ensureDirectory :: FilePath -> IO ()
ensureDirectory = createDirectoryIfMissing True . takeDirectory

-- | Render the @.hs@ module as a 'String' and write it to a file.
writeModule :: GlobalEnv -> ModuleEnv -> IsMain -> TopLevelModuleName
            -> [(CompiledDef, CompileOutput)] -> TCM ModuleRes
writeModule genv menv isMain m outs = do
  let opts = globalOptions genv
  code <- getForeignPragmas (optExtensions opts)
  let mod  = prettyShow m
      (cdefs, impss, expss, extss, namess) = unzip5 $ flip map outs $
        \(cdef, CompileOutput imps exps exts names) -> (cdef, imps, exps, exts, names)
      defs = concatMap defBlock cdefs ++ codeBlocks code
      imps = concat impss
      exps = concat expss
      exts = concat extss
      -- Only import the Prelude names that actually occur in the generated
      -- declarations. Names from terms that were compiled and then discarded
      -- (such as proof arguments of primitive class methods) may have been
      -- recorded in the usage map, but must not end up in the import list.
      declNames = Set.fromList
        (listify (const True) [ ds | def <- cdefs, (_, ds) <- def ] :: [Hs.Name ()])
      usedPreludeNames = Map.filterWithKey keepName
        (Map.unionsWith Set.union namess)
      keepName parent cons =
        parent `Set.member` declNames || any (`Set.member` declNames) (Set.toList cons)

  write <- pure (hsModuleKind m == AgdaModule) `and2M`
    orM [pure $ not (null code && null defs), pure $ isMain == IsMain, hasHaskellExports m]
  when write $ do

    let unlines' [] = []
        unlines' ss = unlines ss ++ "\n"

        prettyImps = unlines' . map Hs.prettyShowImportDecl
        prettyExps = Hs.prettyShowExportSpecList

    (autoImports, autoExports) <- bimap prettyImps prettyExps <$> compilePorts opts mod menv imps exps usedPreludeNames

    -- The comments make it hard to generate and pretty print a full module
    hsFile <- moduleFileName opts m

    -- We do pretty-printing manually because haskell-src-exts has an issue that produces invalid Haskell code.
    -- Wait until the following PR gets merged https://github.com/haskell-suite/haskell-src-exts/pull/485
    let output = concat
          [ renderLangExts exts
          , renderBlocks $ codePragmas code
          , "module " ++ mod ++ "\n  "
          , autoExports
          , "\nwhere\n\n"
          , autoImports
          , renderBlocks defs
          ]

    reportSLn "" 1 $ "Writing " ++ hsFile

    liftIO $ ensureDirectory hsFile >> writeFile hsFile output
