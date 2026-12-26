module Main where

import Control.Monad (forM, filterM)
import qualified Data.ByteString.Lazy as LBS
import Data.List (isPrefixOf, isSuffixOf, isInfixOf, sort)
import Data.Ord (Down(..))
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import System.Directory
  ( createDirectoryIfMissing
  , doesDirectoryExist
  , doesFileExist
  , findExecutable
  , getCurrentDirectory
  , getModificationTime
  , getTemporaryDirectory
  , listDirectory
  , removeFile
  , removePathForcibly
  , setCurrentDirectory
  )
import System.Exit (ExitCode(..))
import System.FilePath ((</>), dropExtension, makeRelative, splitDirectories, takeDirectory)
import System.Process
  ( CreateProcess(..)
  , proc
  , readCreateProcessWithExitCode
  , readProcessWithExitCode
  )
import Test.Tasty (TestTree, defaultMain, testGroup)
import Test.Tasty.Golden (goldenVsStringDiff)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, (@?=))

import ConformanceCopy (generateConformanceModule)

-- | Convert a String to a lazy ByteString using UTF-8 encoding.
stringToLBS :: String -> LBS.ByteString
stringToLBS = LBS.fromStrict . TE.encodeUtf8 . T.pack

-- | Packages exposed to GHC when checking that generated code compiles.
-- Passing them explicitly (together with @-hide-all-packages@ and
-- @-package-env -@) keeps the check independent of which packages happen to
-- be exposed in the local GHC installation or active package environment.
-- Add a package here when a generated test imports a module from it.
ghcPackages :: [String]
ghcPackages = ["base", "bytestring"]

main :: IO ()
main = do
  -- Discover the test directory path (relative to the current working directory)
  cwd <- getCurrentDirectory
  let testDir = cwd </> "test"

  -- Change to the test directory so that agda2hs can find the agda-lib
  setCurrentDirectory testDir

  -- Create a temporary build directory
  tmpDir <- getTemporaryDirectory
  let buildDir = tmpDir </> "agda2hs-test-build"
  removePathForcibly buildDir
  createDirectoryIfMissing True buildDir

  -- Discover test cases
  succeedTests <- discoverSucceedTests testDir buildDir
  failTests <- discoverFailTests testDir buildDir
  warnTests <- discoverWarnTests testDir buildDir
  customTests <- discoverIncrementalTests testDir buildDir
  conformanceTests <- discoverConformanceTests testDir buildDir

  -- Run tests
  defaultMain $ testGroup "agda2hs"
    [ testGroup "Succeed" succeedTests
    , testGroup "Fail" failTests
    , testGroup "Warn" warnTests
    , testGroup "Custom"
        [ testGroup "Incremental" customTests ]
    , testGroup "Conformance" conformanceTests
    , testGroup "CLI" (cliTests testDir)
    ]

-- | Discover all .agda files under the Succeed directory recursively.
-- Modules under @Succeed/Haskell@ are bindings, so they have no golden value.
-- Files are ordered by: modification date (newest first), then golden value
-- modification date (newest first), then alphabetically.
discoverSucceedTests :: FilePath -> FilePath -> IO [TestTree]
discoverSucceedTests testDir buildDir =
  discoverTests testDir buildDir "Succeed" ".hs" (HelpersUnder "Haskell") succeedTest

-- | Discover all .agda files under the Fail directory.
-- Files are ordered by: modification date (newest first), then golden value
-- modification date (newest first), then alphabetically.
discoverFailTests :: FilePath -> FilePath -> IO [TestTree]
discoverFailTests testDir buildDir =
  discoverTests testDir buildDir "Fail" ".err" NoHelpers failTest

-- | Discover all .agda files under the Warn directory. A test is an @<Name>.agda@
-- file that has a matching golden @<Name>.warn@; other @.agda@ files are
-- treated as helper modules and skipped. The test compiles successfully and the
-- warnings it produces are the golden value.
discoverWarnTests :: FilePath -> FilePath -> IO [TestTree]
discoverWarnTests testDir buildDir =
  discoverTests testDir buildDir "Warn" ".warn" SkipHelpers warnTest

-- | Discover the incremental tests under the Custom/Incremental directory.
-- A test is an @<Name>.agda@ file that has a matching golden @<Name>.hs@;
-- other @.agda@ files are treated as helper modules and skipped. The golden
-- file is the output of a clean compilation; the test recompiles the module
-- after deleting only its output, forcing its dependencies to be skipped, and
-- checks that the regenerated output still matches the golden file
-- (see Issue #486).
discoverIncrementalTests :: FilePath -> FilePath -> IO [TestTree]
discoverIncrementalTests testDir buildDir =
  discoverTests testDir buildDir "Custom/Incremental" ".hs" SkipHelpers incrementalTest

-- | Discover the conformance tests under the Conformance directory.
-- A test is an @<Name>.copy@ file that has a matching @<Name>Driver.hs@.
-- The @.copy@ file lists the library definitions to copy into an Agda module;
-- that module is compiled with agda2hs and the driver compares the generated
-- Haskell code against the real Haskell implementation using smallcheck.
discoverConformanceTests :: FilePath -> FilePath -> IO [TestTree]
discoverConformanceTests testDir buildDir = do
  let dir = testDir </> "Conformance"
      driverOf f = dropExtension f ++ "Driver.hs"
  copyFiles <- findFilesWithExt ".copy" dir
  testFiles <- filterM (doesFileExist . driverOf) copyFiles
  sorted <- sortByModTime testFiles driverOf
  forM sorted $ \copyFile -> do
    let testName = dropExtension (makeRelative dir copyFile)
    return $ conformanceTest testDir buildDir testName copyFile (driverOf copyFile)

-- | Whether .agda files without a matching golden file are helper modules that
-- are skipped, or tests for which a missing golden is an error.
-- With @HelpersUnder dir@, the .agda files under the subdirectory @dir@ are
-- helper modules and all others are tests.
data Helpers = SkipHelpers | NoHelpers | HelpersUnder FilePath

-- | Generic test discovery function.
-- Takes the directory (relative to the test directory), golden file extension,
-- helper policy, and test function.
-- Files are ordered by: modification date (newest first), then golden value
-- modification date (newest first), then alphabetically.
discoverTests :: FilePath -> FilePath -> String -> String -> Helpers
              -> (FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree)
              -> IO [TestTree]
discoverTests testDir buildDir dirName goldenExt helpers testFn = do
  let dir = testDir </> dirName
      goldenOf f = dropExtension f ++ goldenExt
  agdaFiles <- findAgdaFiles dir
  files <- case helpers of
    SkipHelpers      -> filterM (doesFileExist . goldenOf) agdaFiles
    NoHelpers        -> return agdaFiles
    HelpersUnder sub -> return $
      filter ((/= [sub]) . take 1 . splitDirectories . makeRelative dir) agdaFiles
  sortedFiles <- sortByModTime files goldenOf
  forM sortedFiles $ \agdaFile -> do
    let testName = dropExtension (makeRelative dir agdaFile)
    return $ testFn testDir buildDir testName agdaFile (goldenOf agdaFile)

-- | Sort files by modification time (newest first), then by golden value
-- modification time (if it exists), then alphabetically.
sortByModTime :: [FilePath] -> (FilePath -> FilePath) -> IO [FilePath]
sortByModTime files goldenPath = do
  filesWithTimes <- forM files $ \f -> do
    agdaTime <- getModificationTime f
    let golden = goldenPath f
    goldenExists <- doesFileExist golden
    goldenTime <- if goldenExists
                    then Just <$> getModificationTime golden
                    else return Nothing
    -- Use Down to sort newest first; standard tuple ordering does the rest
    return (Down agdaTime, Down goldenTime, f)
  return $ map (\(_,_,f) -> f) $ sort filesWithTimes

-- | Find all .agda files recursively in a directory.
findAgdaFiles :: FilePath -> IO [FilePath]
findAgdaFiles = findFilesWithExt ".agda"

-- | Find all files with the given extension recursively in a directory.
findFilesWithExt :: String -> FilePath -> IO [FilePath]
findFilesWithExt ext dir = do
  entries <- listDirectory dir
  let paths = map (dir </>) entries
  files <- filterM doesFileExist paths
  dirs <- filterM doesDirectoryExist paths
  let matching = filter (ext `isSuffixOf`) files
  subFiles <- concat <$> mapM (findFilesWithExt ext) dirs
  return $ matching ++ subFiles

-- | Create a test for a succeed case.
-- Runs agda2hs on the .agda file, checks that it produces no warnings, compares
-- the output .hs to the golden file, then compiles the .hs file with ghc.
succeedTest :: FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
succeedTest testDir buildDir testName agdaFile goldenFile =
  goldenVsStringDiff testName diffCmd goldenFile $ do
    let succeedDir = testDir </> "Succeed"
        -- Get the relative path from Succeed to the agda file
        relAgdaPath = makeRelative succeedDir agdaFile
        -- Output to build directory to avoid polluting source tree. Each test
        -- gets its own directory so that tests which import each other do not
        -- race on the generated .hs files when the suite runs in parallel.
        outDir = buildDir </> "Succeed" </> dropExtension relAgdaPath
        -- Compute the expected output file path (same relative path, but .hs)
        generatedFile = outDir </> dropExtension relAgdaPath ++ ".hs"
        generatedDir = takeDirectory generatedFile

    -- Ensure output directory exists (including subdirectories)
    createDirectoryIfMissing True generatedDir

    -- An optional configuration file with the same base name as the test is
    -- passed to agda2hs. This lets tests exercise the prelude and rewrite
    -- configuration.
    let configFile = dropExtension agdaFile ++ ".yaml"
    hasConfig <- doesFileExist configFile
    let configArgs = if hasConfig then ["--config", configFile] else []

    -- Run agda2hs with include path for Succeed directory. Warnings are enabled
    -- so that a test that produces any must be moved to the Warn directory.
    (exitCode, stdout, stderr) <- runAgda2Hs succeedDir
      ([agdaFile, "-o", outDir, "-v0", "-v", "warning:1", "-i" ++ succeedDir] ++ configArgs)

    case exitCode of
      ExitSuccess
        | not (null (stdout ++ stderr)) ->
            return $ stringToLBS $
              "agda2hs produced unexpected warnings:\n" ++ stdout ++ stderr
        | otherwise -> do
            -- Also run ghc to check the generated code compiles
            -- Add include path for finding imported modules
            (ghcExit, ghcOut, ghcErr) <- readProcessWithExitCode
              "ghc"
              ( [ "-fno-code", "-package-env", "-", "-hide-all-packages" ]
                  ++ concatMap (\p -> ["-package", p]) ghcPackages
                  ++ [ "-i" ++ outDir, generatedFile ]
              )
              ""

            case ghcExit of
              -- The generated .hs file is the golden value
              ExitSuccess -> LBS.readFile generatedFile
              ExitFailure _ -> return $ stringToLBS $
                "GHC compilation failed:\n" ++ ghcOut ++ ghcErr

      ExitFailure _ -> return $ stringToLBS $
        "agda2hs failed:\n" ++ stdout ++ stderr

-- | Create a test for a fail case.
-- Runs agda2hs on the .agda file, expects it to fail, and compares the error
-- message to the golden file.
failTest :: FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
failTest testDir buildDir testName agdaFile goldenFile =
  goldenVsStringDiff testName diffCmd goldenFile $ do
    let failDir = testDir </> "Fail"
        succeedDir = testDir </> "Succeed"
        -- Output to build directory to avoid polluting source tree. Each test
        -- gets its own directory so that tests which import each other do not
        -- race on the generated .hs files when the suite runs in parallel.
        outDir = buildDir </> "Fail" </> testName

    -- Ensure output directory exists
    createDirectoryIfMissing True outDir

    -- Run agda2hs (expecting failure) with include paths for both directories
    -- Fail tests may depend on modules from Succeed
    (exitCode, stdout, stderr) <- runAgda2Hs failDir
      [agdaFile, "-o", outDir, "-v0", "-i" ++ failDir, "-i" ++ succeedDir]

    let output = stdout ++ stderr
        -- Relativize paths in the output
        relativizedOutput = relativizePaths output

    case exitCode of
      ExitSuccess ->
        return $ stringToLBS "UNEXPECTED SUCCESS"
      ExitFailure _ ->
        return $ stringToLBS relativizedOutput

-- | Create a test for a case that should compile successfully but produce a
-- warning. The warnings printed by agda2hs are the golden value.
warnTest :: FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
warnTest testDir buildDir testName agdaFile goldenFile =
  goldenVsStringDiff testName diffCmd goldenFile $ do
    let warnDir = testDir </> "Warn"
        -- Output to build directory to avoid polluting source tree. Each test
        -- gets its own directory so that tests which import each other do not
        -- race on the generated .hs files when the suite runs in parallel.
        outDir = buildDir </> "Warn" </> testName

    -- Ensure output directory exists
    createDirectoryIfMissing True outDir

    -- Warnings are only printed at verbosity 1 or higher, so we cannot use -v0
    -- here. Instead we set the default verbosity to 0 and enable only warnings,
    -- so that the output consists of the warnings alone.
    (exitCode, stdout, stderr) <- runAgda2Hs warnDir
      [agdaFile, "-o", outDir, "-v0", "-v", "warning:1", "-i" ++ warnDir]

    let output = stdout ++ stderr
        -- Relativize paths in the output
        relativizedOutput = relativizePaths output

    case exitCode of
      ExitSuccess ->
        return $ stringToLBS relativizedOutput
      ExitFailure _ ->
        return $ stringToLBS $ "UNEXPECTED FAILURE:\n" ++ relativizedOutput

-- | Create a test for an incremental compilation scenario (Issue #486).
-- First compiles the module from scratch, then deletes only its output so that
-- it is recompiled while its dependencies are considered up-to-date (and thus
-- skipped). The regenerated output must still match the clean output.
incrementalTest :: FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
incrementalTest testDir buildDir testName agdaFile goldenFile =
  goldenVsStringDiff testName diffCmd goldenFile $ do
    let incrDir = testDir </> "Custom" </> "Incremental"
        -- Output to build directory to avoid polluting source tree
        outDir = buildDir </> "Custom" </> "Incremental"

    createDirectoryIfMissing True outDir

    -- First, compile from scratch so that both this module and its
    -- dependencies are generated and their interface files are written.
    (exitCode1, stdout1, stderr1) <- runAgda2Hs incrDir
      [agdaFile, "-o", outDir, "-v0", "-i" ++ incrDir]
    case exitCode1 of
      ExitFailure _ -> return $ stringToLBS $
        "agda2hs (clean) failed:\n" ++ stdout1 ++ stderr1
      ExitSuccess -> do
        let generatedFile = outDir </> dropExtension (makeRelative incrDir agdaFile) ++ ".hs"
        -- Delete only this module's output. Its dependencies keep their output
        -- and interface files, so they will be skipped on the next run.
        removeFile generatedFile
        -- Recompile. This module is rebuilt; its dependencies are skipped.
        (exitCode2, stdout2, stderr2) <- runAgda2Hs incrDir
          [agdaFile, "-o", outDir, "-v0", "-i" ++ incrDir]
        case exitCode2 of
          ExitFailure _ -> return $ stringToLBS $
            "agda2hs (incremental) failed:\n" ++ stdout2 ++ stderr2
          ExitSuccess   -> LBS.readFile generatedFile

-- | Create a test for a conformance case.
-- Generates an Agda module by copying the definitions listed in the .copy
-- file from the library, runs agda2hs on it, then compiles and runs the
-- matching @<Name>Driver.hs@, which checks the generated Haskell code against
-- the real Haskell implementation using smallcheck.
conformanceTest :: FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
conformanceTest testDir buildDir testName copyFile driverFile =
  testCase testName $ do
    let confDir = testDir </> "Conformance"
        baseDir = testDir </> ".." </> "lib" </> "base"
        moduleName = map (\c -> if c == '/' then '.' else c) testName
        -- Output to build directory to avoid polluting source tree. Each test
        -- gets its own directory so that tests which import each other do not
        -- race on the generated .hs files when the suite runs in parallel.
        outDir = buildDir </> "Conformance" </> testName
        agdaFile = outDir </> moduleName ++ ".agda"

    createDirectoryIfMissing True outDir

    spec <- readFile copyFile
    generated <- generateConformanceModule baseDir moduleName spec
    source <- case generated of
      Left err -> assertFailure ("copying definitions failed:\n" ++ err)
      Right source -> return source
    writeFile agdaFile source

    (exitCode, stdout, stderr) <- runAgda2Hs confDir
      [ "--sized-types", "--erasure", "--no-projection-like"
      , agdaFile, "-o", outDir, "-v0", "-i" ++ confDir, "-i" ++ outDir
      ]

    case exitCode of
      ExitFailure _ -> assertFailure $
        "agda2hs failed:\n" ++ stdout ++ stderr ++
        "\nGenerated Agda module:\n" ++ source
      ExitSuccess -> do
        let objDir = outDir </> "obj"
            driverDir = takeDirectory driverFile
        createDirectoryIfMissing True objDir
        compiled <- compileConformanceDriver (testDir </> "..") outDir objDir driverDir driverFile
        case compiled of
          Left err -> assertFailure err
          Right exe -> do
            (runExit, runOut, runErr) <- readProcessWithExitCode exe [] ""
            case runExit of
              ExitSuccess -> return ()
              ExitFailure _ -> assertFailure $
                "Conformance test failed:\n" ++ runOut ++ runErr

-- | Compile a conformance driver against the generated module.
--
-- We first try invoking @ghc@ directly with explicit package flags; this
-- works in environments such as the Nix build, where the packages of the
-- test suite are already exposed to @ghc@ via its package environment. In a
-- plain Cabal checkout the packages live in the Cabal store, so we fall back
-- to @cabal exec -- ghc@ to pick up the project's package environment.
compileConformanceDriver :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO (Either String FilePath)
compileConformanceDriver projectDir outDir objDir driverDir driverFile = do
  let exe = outDir </> "conformance-driver"
      commonArgs =
        [ "-O0"
        , "-i" ++ outDir, "-i" ++ driverDir
        , "-outputdir", objDir
        , driverFile, "-o", exe
        ]
      packageArgs = concatMap (\p -> ["-package", p]) conformanceGhcPackages
      directArgs = ["-package-env", "-", "-hide-all-packages"] ++ packageArgs ++ commonArgs
  ghc <- findExecutable "ghc"
  case ghc of
    Nothing -> return (Left "ghc not found")
    Just ghcPath -> do
      (directExit, directOut, directErr) <-
        readCreateProcessWithExitCode (proc ghcPath directArgs) ""
      case directExit of
        ExitSuccess -> return (Right exe)
        ExitFailure _ -> do
          cabal <- findExecutable "cabal"
          case cabal of
            Nothing -> return (Left $
              "GHC compilation failed:\n" ++ directOut ++ directErr)
            Just cabalPath -> do
              (exitCode, out, err) <- readCreateProcessWithExitCode
                ((proc cabalPath (["exec", "--", "ghc"] ++ commonArgs))
                  { cwd = Just projectDir }) ""
              return $ case exitCode of
                ExitSuccess -> Right exe
                ExitFailure _ -> Left $
                  "GHC compilation failed:\n" ++ out ++ err

-- | Packages exposed to GHC when compiling conformance drivers.
conformanceGhcPackages :: [String]
conformanceGhcPackages =
  [ "base", "smallcheck", "tasty", "tasty-hunit", "tasty-smallcheck" ]

-- | Tests for command-line behaviour that is not covered by golden tests.
cliTests :: FilePath -> [TestTree]
cliTests testDir =
  [ testCase "help mentions locate" $ do
      (exitCode, stdout, stderr) <- runAgda2Hs testDir ["--help"]
      exitCode @?= ExitSuccess
      assertBool ("Expected --help output to mention locate:\n" ++ stdout ++ stderr)
        ("locate" `isInfixOf` stdout)
  , testCase "locate and --locate print the same path" $ do
      (code1, out1, err1) <- runAgda2Hs testDir ["locate"]
      (code2, out2, _) <- runAgda2Hs testDir ["--locate"]
      code1 @?= ExitSuccess
      code2 @?= ExitSuccess
      assertBool ("Expected locate to print a path:\n" ++ out1 ++ err1)
        (not (null (lines out1)))
      out2 @?= out1
  ]

-- | Run agda2hs from the test project's directory so Agda picks up the
-- corresponding per-directory .agda-lib file. Include paths alone do not
-- select a project library.
runAgda2Hs :: FilePath -> [String] -> IO (ExitCode, String, String)
runAgda2Hs cwd args =
  readCreateProcessWithExitCode ((proc "agda2hs" args) { cwd = Just cwd }) ""

-- | Relativize absolute paths in error messages.
-- This replaces absolute paths with relative paths to make tests portable.
relativizePaths :: String -> String
relativizePaths = unlines . map relativizeLine . lines
  where
    relativizeLine line =
      -- Look for patterns like /path/to/test/Foo.agda:line:col
      -- and replace with test/Foo.agda:line:col or just Foo.agda:line:col
      case break (== '/') line of
        (prefix, '/':rest) ->
          if any (`isInfixOf` rest) ["test/", "Fail/", "Succeed/"]
            then prefix ++ extractRelativePath rest
            else line
        _ -> line

    extractRelativePath :: String -> String
    extractRelativePath path =
      -- Find "test/" in the path and take from there
      case findTestPrefix path of
        Just relPath -> relPath
        Nothing -> path

    findTestPrefix :: String -> Maybe String
    findTestPrefix s
      | "test/" `isPrefixOf` s = Just s
      | null s = Nothing
      | otherwise = case break (== '/') s of
          (_, '/':rest) -> findTestPrefix rest
          _ -> Nothing

-- | Diff command for golden tests.
diffCmd :: FilePath -> FilePath -> [String]
diffCmd ref new = ["diff", "-u", ref, new]
