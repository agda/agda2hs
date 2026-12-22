module Main where

import qualified Data.Char as C
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Char as Agda

propEqChar :: Char -> Char -> Bool
propEqChar a b = Agda.eqChar a b == (a == b)

propIsSpace :: Char -> Bool
propIsSpace c = Agda.isSpace c == C.isSpace c

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Char"
  [ testProperty "eqChar" propEqChar
  , testProperty "isSpace" propIsSpace
  , testCase "isSpace whitespace characters" $ do
      let check c = assertBool (show c) (Agda.isSpace c == C.isSpace c)
          whitespace =
            [ '\t', '\n', '\v', '\f', '\r', ' '
            , '\160', '\5760', '\8192', '\8193', '\8194', '\8195'
            , '\8196', '\8197', '\8198', '\8199', '\8200', '\8201'
            , '\8202', '\8239', '\8287', '\12288'
            ]
      mapM_ check whitespace
  , testCase "eqChar special characters" $ do
      let check a b =
            assertBool (show (a, b)) (Agda.eqChar a b == (a == b))
          pairs =
            [ ('\0', '\0'), ('\0', '\1'), ('a', 'a'), ('a', 'b')
            , ('\160', '\160'), ('\1114111', '\1114111')
            , ('\1114111', '\0'), ('\955', '\956')
            ]
      mapM_ (uncurry check) pairs
  , testCase "isSpace non-whitespace boundaries" $ do
      let check c = assertBool (show c) (Agda.isSpace c == C.isSpace c)
          nonWhitespace =
            [ '\0', '\b', '\14', '\17', '!', '\DEL'
            , '\159', '\161', '\5759', '\5761'
            , '\8191', '\8203', '\8238', '\8240'
            , '\8286', '\8288', '\12287', '\12289'
            , '\1114111'
            ]
      mapM_ check nonWhitespace
  ]
