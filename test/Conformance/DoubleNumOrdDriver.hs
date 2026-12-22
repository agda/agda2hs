module Main where

import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (testProperty)

import qualified DoubleNumOrd as Agda

sameDouble :: Double -> Double -> Bool
sameDouble x y =
  (isNaN x == isNaN y) &&
  (isNaN x || (x == y && isNegativeZero x == isNegativeZero y))

propNegate :: Double -> Bool
propNegate x = sameDouble (Agda.negateDouble x) (negate x)

propAbs :: Double -> Bool
propAbs x = sameDouble (Agda.absDouble x) (abs x)

propSignum :: Double -> Bool
propSignum x = sameDouble (Agda.signumDouble x) (signum x)

propMax :: Double -> Double -> Bool
propMax x y = sameDouble (Agda.maxFromLessThan (<) x y) (max x y)

propMin :: Double -> Double -> Bool
propMin x y = sameDouble (Agda.minFromLessThan (<) x y) (min x y)

main :: IO ()
main = defaultMain $ testGroup "DoubleNumOrd"
  [ testProperty "negate" propNegate
  , testProperty "abs" propAbs
  , testProperty "signum" propSignum
  , testProperty "max" propMax
  , testProperty "min" propMin
  , testCase "negative zero and NaN edge cases" $ do
      let pzero = 0.0 :: Double
          nzero = -0.0 :: Double
          nan = pzero / 0.0
      assertBool "negate 0.0 is -0.0"
        (isNegativeZero (Agda.negateDouble pzero) &&
         sameDouble (Agda.negateDouble pzero) (negate pzero))
      assertBool "abs (-0.0) is 0.0"
        (not (isNegativeZero (Agda.absDouble nzero)) &&
         sameDouble (Agda.absDouble nzero) (abs nzero))
      assertBool "signum NaN is NaN"
        (isNaN (Agda.signumDouble nan) &&
         sameDouble (Agda.signumDouble nan) (signum nan))
      assertBool "signum (-0.0) is -0.0"
        (isNegativeZero (Agda.signumDouble nzero) &&
         sameDouble (Agda.signumDouble nzero) (signum nzero))
      assertBool "max 0.0 (-0.0) is -0.0"
        (isNegativeZero (Agda.maxFromLessThan (<) pzero nzero) &&
         sameDouble (Agda.maxFromLessThan (<) pzero nzero) (max pzero nzero))
      assertBool "min 0.0 (-0.0) is 0.0"
        (not (isNegativeZero (Agda.minFromLessThan (<) pzero nzero)) &&
         sameDouble (Agda.minFromLessThan (<) pzero nzero) (min pzero nzero))
      assertBool "max NaN 1.0 is NaN"
        (isNaN (Agda.maxFromLessThan (<) nan 1.0) &&
         sameDouble (Agda.maxFromLessThan (<) nan 1.0) (max nan 1.0))
      assertBool "min NaN 1.0 is 1.0"
        (not (isNaN (Agda.minFromLessThan (<) nan 1.0)) &&
         sameDouble (Agda.minFromLessThan (<) nan 1.0) (min nan 1.0))
  ]
