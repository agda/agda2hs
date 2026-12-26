module Main where

import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Int as Agda

propAddInt :: Int -> Int -> Bool
propAddInt x y = Agda.addInt x y == x + y

propSubInt :: Int -> Int -> Bool
propSubInt x y = Agda.subInt x y == x - y

propMulInt :: Int -> Int -> Bool
propMulInt x y = Agda.mulInt x y == x * y

propNegateInt :: Int -> Bool
propNegateInt x = Agda.negateInt x == negate x

propAbsInt :: Int -> Bool
propAbsInt x = Agda.absInt x == abs x

propSignInt :: Int -> Bool
propSignInt x = Agda.signInt x == signum x

propEqInt :: Int -> Int -> Bool
propEqInt x y = Agda.eqInt x y == (x == y)

propLtInt :: Int -> Int -> Bool
propLtInt x y = Agda.ltInt x y == (x < y)

propIntToInteger :: Int -> Bool
propIntToInteger x = Agda.intToInteger x == toInteger x

propIntegerToInt :: Integer -> Bool
propIntegerToInt x = Agda.integerToInt x == fromInteger x

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Int"
  [ testProperty "addInt" propAddInt
  , testProperty "subInt" propSubInt
  , testProperty "mulInt" propMulInt
  , testProperty "negateInt" propNegateInt
  , testProperty "absInt" propAbsInt
  , testProperty "signInt" propSignInt
  , testProperty "eqInt" propEqInt
  , testProperty "ltInt" propLtInt
  , testProperty "intToInteger" propIntToInteger
  , testProperty "integerToInt" propIntegerToInt
  , testCase "boundary values" $ do
      let vals = [minBound, minBound + 1, -2, -1, 0, 1, 2, maxBound - 1, maxBound] :: [Int]
      mapM_ (\x -> do
        assertBool "negate" (Agda.negateInt x == negate x)
        assertBool "abs" (Agda.absInt x == abs x)
        assertBool "sign" (Agda.signInt x == signum x)
        assertBool "toInteger" (Agda.intToInteger x == toInteger x)) vals
      assertBool "add wraps" (Agda.addInt maxBound 1 == minBound)
      assertBool "sub wraps" (Agda.subInt minBound 1 == maxBound)
      assertBool "integerToInt maxBound+1" (Agda.integerToInt (toInteger (maxBound :: Int) + 1) == minBound)
      assertBool "integerToInt minBound-1" (Agda.integerToInt (toInteger (minBound :: Int) - 1) == maxBound)
      assertBool "integerToInt large" (Agda.integerToInt (2 ^ (100 :: Int)) == 0)
  ]
