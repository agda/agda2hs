module Main where

import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.SmallCheck (testProperty)

import qualified MaybeEither as Agda

propMaybeNothing :: Int -> Bool
propMaybeNothing n =
  Agda.maybe n (+ 1) Nothing == maybe n (+ 1) (Nothing :: Maybe Int)

propMaybeJust :: Int -> Int -> Bool
propMaybeJust n x =
  Agda.maybe n (+ 1) (Just x) == maybe n (+ 1) (Just x)

propEitherLeft :: Int -> Bool
propEitherLeft x =
  Agda.either (+ 1) (subtract 1) (Left x :: Either Int Int) ==
    either (+ 1) (subtract 1) (Left x :: Either Int Int)

propEitherRight :: Int -> Bool
propEitherRight y =
  Agda.either (+ 1) (subtract 1) (Right y :: Either Int Int) ==
    either (+ 1) (subtract 1) (Right y :: Either Int Int)

main :: IO ()
main = defaultMain $ testGroup "MaybeEither"
  [ testProperty "maybe Nothing" propMaybeNothing
  , testProperty "maybe Just" propMaybeJust
  , testProperty "either Left" propEitherLeft
  , testProperty "either Right" propEitherRight
  ]
