module Main where

import Numeric.Natural (Natural)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Integer as Agda

propNegNat :: Natural -> Bool
propNegNat n = Agda.negNat n == negate (fromIntegral n)

propSubNat :: Natural -> Natural -> Bool
propSubNat x y = Agda.subNat x y == fromIntegral x - fromIntegral y

propAddInteger :: Integer -> Integer -> Bool
propAddInteger x y = Agda.addInteger x y == x + y

propSubInteger :: Integer -> Integer -> Bool
propSubInteger x y = Agda.subInteger x y == x - y

propMulInteger :: Integer -> Integer -> Bool
propMulInteger x y = Agda.mulInteger x y == x * y

propNegateInteger :: Integer -> Bool
propNegateInteger x = Agda.negateInteger x == negate x

propAbsInteger :: Integer -> Bool
propAbsInteger x = Agda.absInteger x == abs x

propSignInteger :: Integer -> Bool
propSignInteger x = Agda.signInteger x == signum x

propEqInteger :: Integer -> Integer -> Bool
propEqInteger x y = Agda.eqInteger x y == (x == y)

propLtInteger :: Integer -> Integer -> Bool
propLtInteger x y = Agda.ltInteger x y == (x < y)

propIsNegativeInteger :: Integer -> Bool
propIsNegativeInteger x = Agda.isNegativeInteger x == (x < 0)

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Integer"
  [ testProperty "negNat" propNegNat
  , testProperty "subNat" propSubNat
  , testProperty "addInteger" propAddInteger
  , testProperty "subInteger" propSubInteger
  , testProperty "mulInteger" propMulInteger
  , testProperty "negateInteger" propNegateInteger
  , testProperty "absInteger" propAbsInteger
  , testProperty "signInteger" propSignInteger
  , testProperty "eqInteger" propEqInteger
  , testProperty "ltInteger" propLtInteger
  , testProperty "isNegativeInteger" propIsNegativeInteger
  , testCase "large values" $ do
      let big = 2 ^ (100 :: Int) :: Integer
      assertBool "add large" (Agda.addInteger big (negate big) == 0)
      assertBool "mul large" (Agda.mulInteger big big == big * big)
      assertBool "negate large" (Agda.negateInteger big == negate big)
      assertBool "abs large negative" (Agda.absInteger (negate big) == big)
      assertBool "compare large" (Agda.ltInteger (negate big) big)
      assertBool "isNegativeInteger negative" (Agda.isNegativeInteger (negate big))
      assertBool "isNegativeInteger positive" (not (Agda.isNegativeInteger big))
      assertBool "isNegativeInteger zero" (not (Agda.isNegativeInteger 0))
  ]
