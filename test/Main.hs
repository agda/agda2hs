module Main where

import Control.Concurrent.MVar ( MVar, modifyMVar_, newMVar, withMVar )
import Control.Monad ( filterM, forM )
import qualified Data.ByteString.Lazy as LBS
import Data.List ( intercalate, isInfixOf, isPrefixOf, isSuffixOf, nub, sort )
import Data.Ord ( Down (..) )
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import GHC.Conc ( getNumProcessors )
import System.Directory
  ( createDirectoryIfMissing
  , doesDirectoryExist
  , doesFileExist
  , getCurrentDirectory
  , getModificationTime
  , getTemporaryDirectory
  , listDirectory
  , removeFile
  , removePathForcibly
  , setCurrentDirectory
  )
import System.Environment ( getArgs, withArgs )
import System.Exit ( ExitCode (..) )
import System.FilePath
  ( dropExtension, makeRelative, splitDirectories, takeDirectory, (</>) )
import System.Process
  ( CreateProcess (..)
  , proc
  , readCreateProcessWithExitCode
  , readProcessWithExitCode
  )
import Test.Tasty ( TestTree, defaultMain, testGroup, withResource )
import Test.Tasty.Golden ( goldenVsStringDiff )
import Test.Tasty.HUnit ( assertBool, testCase, (@?=) )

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
  args <- getArgs
  if any isNumThreadsArg args
    then runTests
    else do
      -- Default to running one test per processor, like the Agda test suite.
      -- An explicit @--num-threads@/@-j@ option on the command line takes
      -- precedence.
      numProcessors <- getNumProcessors
      withArgs (args ++ ["-j" ++ show (max 1 numProcessors)]) runTests
  where
    isNumThreadsArg arg =
      "-j" `isPrefixOf` arg || "--num-threads" `isPrefixOf` arg

runTests :: IO ()
runTests = do
  -- Discover the test directory path (relative to the current working directory)
  cwd <- getCurrentDirectory
  let testDir = cwd </> "test"
      baseDir = cwd </> "lib" </> "base"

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
  incrLock <- newMVar ()
  customTests <- discoverIncrementalTests testDir buildDir incrLock

  -- Pre-compile lib/base and the local modules imported by the Fail and Warn
  -- tests once before running tests in parallel. Otherwise every test process
  -- would race to write the same .agdai files, and on a cold checkout they
  -- would all duplicate the work of type checking the base library.
  -- (Succeed tests use --no-write-interfaces and incremental tests are
  -- serialised, so they do not need their local modules pre-compiled.)
  failImports <- findLocalImports testDir ["Fail"]
  warnImports <- findLocalImports testDir ["Warn"]
  baseLock <- newMVar False
  failLock <- newMVar False
  warnLock <- newMVar False
  let runOnce lock action = modifyMVar_ lock $ \alreadyDone ->
        if alreadyDone
          then return True
          else action >> return True
      withOnce lock action test =
        withResource (runOnce lock action) (const (return ())) (const test)
      warmBase = checkWarmup "lib/base" $ runAgda2Hs baseDir
        ["--disable-backend", "--build-library", "-v0"]
      warmBaseOnce = runOnce baseLock warmBase
      warmImports imports = mapM_ (uncurry warmModule) imports

  -- Run tests
  defaultMain $ testGroup "agda2hs"
    [ withOnce baseLock warmBase $ testGroup "Succeed" succeedTests
    , withOnce failLock (warmBaseOnce >> warmImports failImports) $
        testGroup "Fail" failTests
    , withOnce warnLock (warmBaseOnce >> warmImports warnImports) $
        testGroup "Warn" warnTests
    , withOnce baseLock warmBase $ testGroup "Custom"
        [ testGroup "Incremental" customTests ]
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
discoverIncrementalTests :: FilePath -> FilePath -> MVar () -> IO [TestTree]
discoverIncrementalTests testDir buildDir lock =
  discoverTests testDir buildDir "Custom/Incremental" ".hs" SkipHelpers (incrementalTest lock)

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
findAgdaFiles dir = do
  entries <- listDirectory dir
  let paths = map (dir </>) entries
  files <- filterM doesFileExist paths
  dirs <- filterM doesDirectoryExist paths
  let agdaFiles = filter (".agda" `isSuffixOf`) files
  subFiles <- concat <$> mapM findAgdaFiles dirs
  return $ agdaFiles ++ subFiles

-- | Find local modules (relative to test/Succeed, test/Fail or test/Warn)
-- imported by any .agda file in the given test directories.
-- Returns pairs of project root and module path relative to that root.
findLocalImports :: FilePath -> [FilePath] -> IO [(FilePath, FilePath)]
findLocalImports testDir dirs = do
  let roots = [testDir </> dir | dir <- ["Fail", "Warn", "Succeed"]]
  modules <- concat <$> forM roots (\root -> do
    files <- findAgdaFiles root
    return
      [ ( intercalate "." (splitDirectories (dropExtension (makeRelative root file)))
        , (root, makeRelative root file)
        )
      | file <- files
      ])
  sourceFiles <- concat <$> mapM (findAgdaFiles . (testDir </>)) dirs
  importedNames <- concat <$> mapM importedModuleNames sourceFiles
  return $ nub [ entry | name <- importedNames, Just entry <- [lookup name modules] ]

-- | Extract module names from import statements in an Agda source file.
importedModuleNames :: FilePath -> IO [String]
importedModuleNames file = do
  contents <- TIO.readFile file
  return $ concatMap (parseImport . map T.unpack . T.words) (T.lines contents)
  where
    parseImport tokens = case tokens of
      ("open" : "import" : name : _) -> [name]
      ("import" : name : _) -> [name]
      ("private" : "open" : "import" : name : _) -> [name]
      ("private" : "import" : name : _) -> [name]
      _ -> []

-- | Type check a module from the given project root.
warmModule :: FilePath -> FilePath -> IO ()
warmModule root file =
  checkWarmup (root </> file) $ runAgda2Hs root ["--disable-backend", file, "-v0"]

-- | Fail the test run with a helpful message if pre-compiling a module fails.
checkWarmup :: String -> IO (ExitCode, String, String) -> IO ()
checkWarmup label action = do
  (exitCode, stdout, stderr) <- action
  case exitCode of
    ExitSuccess -> return ()
    ExitFailure _ -> ioError $ userError $
      "Failed to pre-compile " ++ label ++ ":\n" ++ stdout ++ stderr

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
    -- --no-write-interfaces keeps concurrent tests from writing the same
    -- shared interface files for imported modules.
    (exitCode, stdout, stderr) <- runAgda2Hs succeedDir
      ([agdaFile, "-o", outDir, "-v0", "--no-write-interfaces", "-v", "warning:1", "-i" ++ succeedDir] ++ configArgs)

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
incrementalTest :: MVar () -> FilePath -> FilePath -> String -> FilePath -> FilePath -> TestTree
incrementalTest lock testDir buildDir testName agdaFile goldenFile =
  goldenVsStringDiff testName diffCmd goldenFile $ withMVar lock $ \_ -> do
    let incrDir = testDir </> "Custom" </> "Incremental"
        -- Output to build directory to avoid polluting source tree. Each test
        -- gets its own directory so that incremental tests do not race on
        -- generated files or interface files. They are also serialised with a
        -- lock because all incremental tests share the same Agda project and
        -- interface build directory.
        outDir = buildDir </> "Custom" </> "Incremental" </> testName
        generatedFile = outDir </> dropExtension (makeRelative incrDir agdaFile) ++ ".hs"

    createDirectoryIfMissing True (takeDirectory generatedFile)

    -- First, compile from scratch so that both this module and its
    -- dependencies are generated and their interface files are written.
    (exitCode1, stdout1, stderr1) <- runAgda2Hs incrDir
      [agdaFile, "-o", outDir, "-v0", "-i" ++ incrDir]
    case exitCode1 of
      ExitFailure _ -> return $ stringToLBS $
        "agda2hs (clean) failed:\n" ++ stdout1 ++ stderr1
      ExitSuccess -> do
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
