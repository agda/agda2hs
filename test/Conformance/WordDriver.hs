module Main where

import Data.Word (Word)
import Numeric.Natural (Natural)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Word as Agda

propAddWord :: Word -> Word -> Bool
propAddWord x y = Agda.addWord x y == x + y

propSubWord :: Word -> Word -> Bool
propSubWord x y = Agda.subWord x y == x - y

propMulWord :: Word -> Word -> Bool
propMulWord x y = Agda.mulWord x y == x * y

propNegateWord :: Word -> Bool
propNegateWord x = Agda.negateWord x == negate x

propEqWord :: Word -> Word -> Bool
propEqWord x y = Agda.eqWord x y == (x == y)

propLtWord :: Word -> Word -> Bool
propLtWord x y = Agda.ltWord x y == (x < y)

propWordToInteger :: Word -> Bool
propWordToInteger x = Agda.wordToInteger x == toInteger x

propIntegerToWord :: Integer -> Bool
propIntegerToWord x = Agda.integerToWord x == fromInteger x

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Word"
  [ testProperty "addWord" propAddWord
  , testProperty "subWord" propSubWord
  , testProperty "mulWord" propMulWord
  , testProperty "negateWord" propNegateWord
  , testProperty "eqWord" propEqWord
  , testProperty "ltWord" propLtWord
  , testProperty "wordToInteger" propWordToInteger
  , testProperty "integerToWord" propIntegerToWord
  , testCase "boundary values" $ do
      assertBool "add wraps" (Agda.addWord maxBound 1 == 0)
      assertBool "sub wraps" (Agda.subWord 0 1 == maxBound)
      assertBool "negate 0" (Agda.negateWord 0 == 0)
      assertBool "negate 1" (Agda.negateWord 1 == maxBound)
      assertBool "wordToInteger maxBound" (Agda.wordToInteger (maxBound :: Word) == toInteger (maxBound :: Word))
      assertBool "integerToWord (-1)" (Agda.integerToWord (-1) == maxBound)
      assertBool "integerToWord twoTo64" (Agda.integerToWord (2 ^ (64 :: Int)) == 0)
      assertBool "integerToWord large" (Agda.integerToWord (2 ^ (100 :: Int)) == 0)
  ]
