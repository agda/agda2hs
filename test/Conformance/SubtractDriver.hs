module Main where

import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.SmallCheck (testProperty)

import qualified Subtract as Agda

main :: IO ()
main = defaultMain $ testGroup "Subtract"
  [ testProperty "subtract Int" $ \x y ->
      (Agda.subtract :: Int -> Int -> Int) x y == subtract x y
  , testProperty "subtract Integer" $ \x y ->
      (Agda.subtract :: Integer -> Integer -> Integer) x y == subtract x y
  , testProperty "subtract Double" $ \x y ->
      (Agda.subtract :: Double -> Double -> Double) x y == subtract x y
  ]
