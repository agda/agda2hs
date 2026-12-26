module Main where

import qualified Control.Applicative as A
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), changeDepth, testProperty)

import qualified ControlApplicative as Agda

propLiftAMaybe :: Int -> Maybe Int -> Bool
propLiftAMaybe k mx = Agda.liftA (+ k) mx == A.liftA (+ k) mx

propLiftAList :: Int -> [Int] -> Bool
propLiftAList k xs = Agda.liftA (+ k) xs == A.liftA (+ k) xs

propLiftAEither :: Int -> Either Int Int -> Bool
propLiftAEither k ex = Agda.liftA (+ k) ex == A.liftA (+ k) ex

step3 :: Int -> Int -> Int -> Int
step3 a b c = a * 2 - b + c

propLiftA3Maybe :: Maybe Int -> Maybe Int -> Maybe Int -> Bool
propLiftA3Maybe ma mb mc =
  Agda.liftA3 step3 ma mb mc == A.liftA3 step3 ma mb mc

propLiftA3List :: [Int] -> [Int] -> [Int] -> Bool
propLiftA3List xs ys zs =
  Agda.liftA3 step3 xs ys zs == A.liftA3 step3 xs ys zs

propLiftA3Either :: Either Int Int -> Either Int Int -> Either Int Int -> Bool
propLiftA3Either ea eb ec =
  Agda.liftA3 step3 ea eb ec == A.liftA3 step3 ea eb ec

propOptionalMaybe :: Maybe Int -> Bool
propOptionalMaybe mx = Agda.optional mx == A.optional mx

propOptionalList :: [Int] -> Bool
propOptionalList xs = Agda.optional xs == A.optional xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "ControlApplicative"
  [ testProperty "liftA Maybe" propLiftAMaybe
  , testProperty "liftA List" propLiftAList
  , testProperty "liftA Either" propLiftAEither
  , testProperty "liftA3 Maybe" propLiftA3Maybe
  , testProperty "liftA3 List" (changeDepth (const 3) propLiftA3List)
  , testProperty "liftA3 Either" propLiftA3Either
  , testProperty "optional Maybe" propOptionalMaybe
  , testProperty "optional List" propOptionalList
  ]
