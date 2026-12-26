module Main where

import qualified Data.Functor as F
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), changeDepth, testProperty)

import qualified DataFunctor as Agda

propFmapMaybe :: Int -> Maybe Int -> Bool
propFmapMaybe k mx =
  (Agda.<$>) (+ k) mx == ((+ k) <$> mx)

propFmapList :: Int -> [Int] -> Bool
propFmapList k xs =
  (Agda.<$>) (+ k) xs == ((+ k) <$> xs)

propFmapEither :: Int -> Either Int Int -> Bool
propFmapEither k ex =
  (Agda.<$>) (+ k) ex == ((+ k) <$> ex)

propFmapRightMaybe :: Int -> Maybe Int -> Bool
propFmapRightMaybe k mx =
  (Agda.<&>) mx (+ k) == (mx F.<&> (+ k))

propFmapRightList :: Int -> [Int] -> Bool
propFmapRightList k xs =
  (Agda.<&>) xs (+ k) == (xs F.<&> (+ k))

propFmapRightEither :: Int -> Either Int Int -> Bool
propFmapRightEither k ex =
  (Agda.<&>) ex (+ k) == (ex F.<&> (+ k))

propUnzipList :: [(Int, Bool)] -> Bool
propUnzipList xs = Agda.unzip xs == F.unzip xs

propUnzipMaybe :: Maybe (Int, Bool) -> Bool
propUnzipMaybe mx = Agda.unzip mx == F.unzip mx

propUnzipEither :: Either Int (Int, Bool) -> Bool
propUnzipEither ex = Agda.unzip ex == F.unzip ex

propVoidMaybe :: Maybe Int -> Bool
propVoidMaybe mx = Agda.void mx == F.void mx

propVoidList :: [Int] -> Bool
propVoidList xs = Agda.void xs == F.void xs

propVoidEither :: Either Int Int -> Bool
propVoidEither ex = Agda.void ex == F.void ex

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "DataFunctor"
  [ testProperty "(<$>) Maybe" propFmapMaybe
  , testProperty "(<$>) List" propFmapList
  , testProperty "(<$>) Either" propFmapEither
  , testProperty "(<&>) Maybe" propFmapRightMaybe
  , testProperty "(<&>) List" propFmapRightList
  , testProperty "(<&>) Either" propFmapRightEither
  , testProperty "unzip List" (changeDepth (const 3) propUnzipList)
  , testProperty "unzip Maybe" propUnzipMaybe
  , testProperty "unzip Either" propUnzipEither
  , testProperty "void Maybe" propVoidMaybe
  , testProperty "void List" propVoidList
  , testProperty "void Either" propVoidEither
  ]
