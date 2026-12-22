module Main where

import qualified Control.Arrow as A
import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.SmallCheck (testProperty)

import qualified Tuple as Agda

propUncurry :: Int -> Int -> Bool
propUncurry x y =
  Agda.uncurry (\a b -> a - b) (x, y) == uncurry (-) (x, y)

propCurry :: Int -> Int -> Bool
propCurry x y =
  Agda.curry (\(a, b) -> a - b) x y == curry (\(a, b) -> a - b) x y

propFirst :: Int -> Int -> Bool
propFirst x y =
  Agda.first (+ 1) (x, y) == A.first (+ 1) (x, y)

propSecond :: Int -> Int -> Bool
propSecond x y =
  Agda.second (+ 1) (x, y) == A.second (+ 1) (x, y)

propStar :: Int -> Int -> Bool
propStar x y =
  (Agda.***) (+ 1) (* 2) (x, y) == ((+ 1) A.*** (* 2)) (x, y)

main :: IO ()
main = defaultMain $ testGroup "Tuple"
  [ testProperty "uncurry" propUncurry
  , testProperty "curry" propCurry
  , testProperty "first" propFirst
  , testProperty "second" propSecond
  , testProperty "(***)" propStar
  ]
