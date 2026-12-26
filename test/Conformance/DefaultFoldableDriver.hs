module Main where

import qualified Data.Foldable as F
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), changeDepth, testProperty)

import qualified DefaultFoldable as Agda

stepR :: Int -> Int -> Int
stepR x acc = x * 2 - acc

stepL :: Int -> Int -> Int
stepL acc x = acc * 2 - x

toLists :: Int -> [Int]
toLists x = [x, x * 2]

propFold :: [[Int]] -> Bool
propFold xs = Agda.foldDefault Agda.foldMapList xs == F.fold xs

propFoldr :: [Int] -> Bool
propFoldr xs =
  Agda.foldrDefault (Agda.foldMapListWith (.) id) stepR 0 xs == foldr stepR 0 xs

propFoldr' :: [Int] -> Bool
propFoldr' xs =
  Agda.foldr'Default (Agda.foldMapListWith (.) id) stepR 0 xs == F.foldr' stepR 0 xs

propFoldl :: [Int] -> Bool
propFoldl xs =
  Agda.foldlDefault (Agda.foldMapListWith (flip (.)) id) stepL 0 xs == foldl stepL 0 xs

propFoldl' :: [Int] -> Bool
propFoldl' xs =
  Agda.foldl'Default (Agda.foldMapListWith (flip (.)) id) stepL 0 xs == F.foldl' stepL 0 xs

propFoldMap' :: [Int] -> Bool
propFoldMap' xs =
  Agda.foldMap'Default (Agda.foldMapListWith (flip (.)) id) toLists xs == F.foldMap' toLists xs

propToList :: [Int] -> Bool
propToList xs =
  Agda.toListDefault (Agda.foldMapListWith (.) id) xs == F.toList xs

propFoldr1 :: Int -> [Int] -> Bool
propFoldr1 x xs =
  Agda.foldr1Default id stepR (x : xs) == F.foldr1 stepR (x : xs)

propFoldl1 :: Int -> [Int] -> Bool
propFoldl1 x xs =
  Agda.foldl1Default id stepL (x : xs) == F.foldl1 stepL (x : xs)

propNull :: [Int] -> Bool
propNull xs = Agda.nullDefault (Agda.foldMapListWith (&&) True) xs == null xs

propLength :: [Int] -> Bool
propLength xs = Agda.lengthDefault (Agda.foldMapListWith (+) 0) xs == length xs

propElem :: Int -> [Int] -> Bool
propElem x xs = Agda.elemDefault (Agda.foldMapListWith (||) False) x xs == elem x xs

propMaximum :: Int -> [Int] -> Bool
propMaximum x xs =
  Agda.maximumDefault id (x : xs) == maximum (x : xs)

propMinimum :: Int -> [Int] -> Bool
propMinimum x xs =
  Agda.minimumDefault id (x : xs) == minimum (x : xs)

propSum :: [Int] -> Bool
propSum xs = Agda.sumDefault (Agda.foldMapListWith (+) (0 :: Int)) xs == sum xs

propProduct :: [Int] -> Bool
propProduct xs = Agda.productDefault (Agda.foldMapListWith (*) (1 :: Int)) xs == product xs

propFoldMapList :: [Int] -> Bool
propFoldMapList xs =
  Agda.foldMapList toLists xs == F.foldMap toLists xs

propFoldMapMaybe :: Maybe Int -> Bool
propFoldMapMaybe xs =
  Agda.foldMapMaybe toLists xs == F.foldMap toLists xs

propFoldMapEither :: Either Int Int -> Bool
propFoldMapEither xs =
  Agda.foldMapEither toLists xs == F.foldMap toLists xs

propFoldMapPair :: (Int, Int) -> Bool
propFoldMapPair xs =
  Agda.foldMapPair toLists xs == F.foldMap toLists xs

propFoldMaybe :: Maybe [Int] -> Bool
propFoldMaybe xs =
  Agda.foldDefault Agda.foldMapMaybe xs == F.fold xs

propToListMaybe :: Maybe Int -> Bool
propToListMaybe xs =
  Agda.toListDefault (Agda.foldMapMaybeWith (.) id) xs == F.toList xs

propFoldEither :: Either Int [Int] -> Bool
propFoldEither xs =
  Agda.foldDefault Agda.foldMapEither xs == F.fold xs

propToListEither :: Either Int Int -> Bool
propToListEither xs =
  Agda.toListDefault (Agda.foldMapEitherWith (.) id) xs == F.toList xs

propFoldPair :: (Int, [Int]) -> Bool
propFoldPair xs =
  Agda.foldDefault Agda.foldMapPair xs == F.fold xs

propToListPair :: (Int, Int) -> Bool
propToListPair xs =
  Agda.toListDefault (Agda.foldMapPairWith (.) id) xs == F.toList xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "DefaultFoldable"
  [ testProperty "fold" propFold
  , testProperty "foldr" propFoldr
  , testProperty "foldr'" propFoldr'
  , testProperty "foldl" propFoldl
  , testProperty "foldl'" propFoldl'
  , testProperty "foldMap'" propFoldMap'
  , testProperty "toList" propToList
  , testProperty "foldr1" (changeDepth (const 3) propFoldr1)
  , testProperty "foldl1" (changeDepth (const 3) propFoldl1)
  , testProperty "null" propNull
  , testProperty "length" propLength
  , testProperty "elem" propElem
  , testProperty "maximum" (changeDepth (const 3) propMaximum)
  , testProperty "minimum" (changeDepth (const 3) propMinimum)
  , testProperty "sum" propSum
  , testProperty "product" propProduct
  , testProperty "foldMapList" propFoldMapList
  , testProperty "foldMapMaybe" propFoldMapMaybe
  , testProperty "foldMapEither" propFoldMapEither
  , testProperty "foldMapPair" propFoldMapPair
  , testProperty "fold Maybe" propFoldMaybe
  , testProperty "toList Maybe" propToListMaybe
  , testProperty "fold Either" propFoldEither
  , testProperty "toList Either" propToListEither
  , testProperty "fold Pair" propFoldPair
  , testProperty "toList Pair" propToListPair
  ]
