module Main where

import Control.Exception (SomeException, evaluate, try)
import Data.Either (isLeft)
import Test.SmallCheck (Property)
import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (monadic, testProperty)

import qualified Numeric as Agda

propFromIntegralIntInteger :: Int -> Bool
propFromIntegralIntInteger x =
  (Agda.fromIntegral x :: Integer) == fromIntegral x

propFromIntegralIntDouble :: Int -> Bool
propFromIntegralIntDouble x =
  (Agda.fromIntegral x :: Double) == fromIntegral x

propFromIntegralIntegerDouble :: Integer -> Bool
propFromIntegralIntegerDouble x =
  (Agda.fromIntegral x :: Double) == fromIntegral x

propRealToFracIntDouble :: Int -> Bool
propRealToFracIntDouble x =
  (Agda.realToFrac x :: Double) == realToFrac x

propRealToFracIntegerDouble :: Integer -> Bool
propRealToFracIntegerDouble x =
  (Agda.realToFrac x :: Double) == realToFrac x

propRealToFracDoubleDouble :: Double -> Bool
propRealToFracDoubleDouble x =
  (Agda.realToFrac x :: Double) == realToFrac x

propEvenInt :: Int -> Bool
propEvenInt x = (Agda.even x :: Bool) == even x

propEvenInteger :: Integer -> Bool
propEvenInteger x = (Agda.even x :: Bool) == even x

propOddInt :: Int -> Bool
propOddInt x = (Agda.odd x :: Bool) == odd x

propOddInteger :: Integer -> Bool
propOddInteger x = (Agda.odd x :: Bool) == odd x

propGcdInteger :: Integer -> Integer -> Bool
propGcdInteger x y = Agda.gcd x y == gcd x y

propLcmInteger :: Integer -> Integer -> Bool
propLcmInteger x y = Agda.lcm x y == lcm x y

propGcdInt :: Int -> Int -> Bool
propGcdInt x y = (Agda.gcd x y :: Int) == gcd x y

propLcmInt :: Int -> Int -> Bool
propLcmInt x y = (Agda.lcm x y :: Int) == lcm x y

sameResult :: Eq a => Either SomeException a -> Either SomeException a -> Bool
sameResult (Right x) (Right y) = x == y
sameResult (Left _)  (Left _)  = True
sameResult _         _         = False

propPowInt :: Int -> Int -> Property IO
propPowInt x n = monadic $ do
  agdaRes <- try (evaluate ((Agda.^) x n :: Int)) :: IO (Either SomeException Int)
  haskRes <- try (evaluate (x ^ n)) :: IO (Either SomeException Int)
  return $ sameResult agdaRes haskRes

propPowInteger :: Integer -> Int -> Property IO
propPowInteger x n = monadic $ do
  agdaRes <- try (evaluate ((Agda.^) x n :: Integer)) :: IO (Either SomeException Integer)
  haskRes <- try (evaluate (x ^ n)) :: IO (Either SomeException Integer)
  return $ sameResult agdaRes haskRes

propPowFrac :: Double -> Int -> Bool
propPowFrac x n = ((Agda.^^) x n :: Double) == x ^^ n

main :: IO ()
main = defaultMain $ testGroup "Numeric"
  [ testProperty "fromIntegral Int -> Integer" propFromIntegralIntInteger
  , testProperty "fromIntegral Int -> Double" propFromIntegralIntDouble
  , testProperty "fromIntegral Integer -> Double" propFromIntegralIntegerDouble
  , testProperty "realToFrac Int -> Double" propRealToFracIntDouble
  , testProperty "realToFrac Integer -> Double" propRealToFracIntegerDouble
  , testProperty "realToFrac Double -> Double" propRealToFracDoubleDouble
  , testProperty "even Int" propEvenInt
  , testProperty "even Integer" propEvenInteger
  , testProperty "odd Int" propOddInt
  , testProperty "odd Integer" propOddInteger
  , testProperty "gcd Integer" propGcdInteger
  , testProperty "lcm Integer" propLcmInteger
  , testProperty "gcd Int" propGcdInt
  , testProperty "lcm Int" propLcmInt
  , testProperty "(^) Int" propPowInt
  , testProperty "(^) Integer" propPowInteger
  , testProperty "(^^) Double" propPowFrac
  , testCase "negative exponent throws" $ do
      agdaRes <- try (evaluate ((Agda.^) (2 :: Int) (-1))) :: IO (Either SomeException Int)
      haskRes <- try (evaluate ((2 :: Int) ^ (-1))) :: IO (Either SomeException Int)
      assertBool "Agda (^) should throw on a negative exponent" (isLeft agdaRes)
      assertBool "Haskell (^) should throw on a negative exponent" (isLeft haskRes)
  ]
