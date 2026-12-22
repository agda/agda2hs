module Main where

import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified DataString as Agda

propLines :: String -> Bool
propLines s = Agda.lines s == lines s

propWords :: String -> Bool
propWords s = Agda.words s == words s

propUnlines :: [String] -> Bool
propUnlines xs = Agda.unlines xs == unlines xs

propUnwords :: [String] -> Bool
propUnwords xs = Agda.unwords xs == unwords xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "DataString"
  [ testProperty "lines" propLines
  , testProperty "words" propWords
  , testProperty "unlines" propUnlines
  , testProperty "unwords" propUnwords
  , testCase "lines edge cases" $ do
      let check s = assertBool (show s) (Agda.lines s == lines s)
      mapM_ check ["", "\n", "\n\n", "a\nb\n", "a\n\nb", "abc"]
  , testCase "words edge cases" $ do
      let check s = assertBool (show s) (Agda.words s == words s)
      mapM_ check
        [ "", " ", "  a  b  ", "\t a\n b \r c ", "abc"
        , "\160a\5760b\8192c\8239d\8287e\12288f"
        ]
  , testCase "unlines edge cases" $ do
      let check xs = assertBool (show xs) (Agda.unlines xs == unlines xs)
      mapM_ check [[], [""], ["a"], ["a", "", "b"]]
  , testCase "unwords edge cases" $ do
      let check xs = assertBool (show xs) (Agda.unwords xs == unwords xs)
      mapM_ check [[], [""], ["a"], ["a", "", "b"], ["a", "b", "c"]]
  ]
