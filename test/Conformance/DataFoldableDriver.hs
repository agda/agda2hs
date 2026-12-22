module Main where

import qualified Data.Foldable as F
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), changeDepth, testProperty)

import qualified DataFoldable as Agda

evenPos :: Int -> Bool
evenPos x = x > 0 && even x

stepMaybe :: Int -> Int -> Maybe Int
stepMaybe x acc = if x >= 0 then Just (x + acc) else Nothing

stepMaybeL :: Int -> Int -> Maybe Int
stepMaybeL acc x = if x >= 0 then Just (acc * 2 + x) else Nothing

toMaybe :: Int -> Maybe Int
toMaybe x = if x > 0 then Just (x * 2) else Nothing

propConcat :: [[Int]] -> Bool
propConcat xs = Agda.concat xs == concat xs

propConcatMap :: [Int] -> Bool
propConcatMap xs =
  Agda.concatMap (\x -> [x, x - 1]) xs == concatMap (\x -> [x, x - 1]) xs

propAny :: [Int] -> Bool
propAny xs = Agda.any evenPos xs == any evenPos xs

propAll :: [Int] -> Bool
propAll xs = Agda.all evenPos xs == all evenPos xs

propAnd :: [Bool] -> Bool
propAnd xs = Agda.and xs == and xs

propOr :: [Bool] -> Bool
propOr xs = Agda.or xs == or xs

propMaximumBy :: Int -> [Int] -> Bool
propMaximumBy x xs =
  Agda.maximumBy compare (x : xs) == F.maximumBy compare (x : xs)

propMinimumBy :: Int -> [Int] -> Bool
propMinimumBy x xs =
  Agda.minimumBy compare (x : xs) == F.minimumBy compare (x : xs)

propNotElem :: Int -> [Int] -> Bool
propNotElem x xs = Agda.notElem x xs == notElem x xs

propFind :: [Int] -> Bool
propFind xs = Agda.find evenPos xs == F.find evenPos xs

propFoldrM :: [Int] -> Bool
propFoldrM xs = Agda.foldrM stepMaybe 0 xs == F.foldrM stepMaybe 0 xs

propFoldlM :: [Int] -> Bool
propFoldlM xs = Agda.foldlM stepMaybeL 0 xs == F.foldlM stepMaybeL 0 xs

propTraverse :: [Int] -> Bool
propTraverse xs = Agda.traverse_ toMaybe xs == F.traverse_ toMaybe xs

propFor :: [Int] -> Bool
propFor xs = Agda.for_ xs toMaybe == F.for_ xs toMaybe

propAsumList :: [[Int]] -> Bool
propAsumList xs = Agda.asum xs == F.asum xs

propAsumMaybe :: [Maybe Int] -> Bool
propAsumMaybe xs = Agda.asum xs == F.asum xs

propMsumList :: [[Int]] -> Bool
propMsumList xs = Agda.msum xs == F.msum xs

propMsumMaybe :: [Maybe Int] -> Bool
propMsumMaybe xs = Agda.msum xs == F.msum xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "DataFoldable"
  [ testProperty "concat" propConcat
  , testProperty "concatMap" propConcatMap
  , testProperty "any" propAny
  , testProperty "all" propAll
  , testProperty "and" propAnd
  , testProperty "or" propOr
  , testProperty "maximumBy" (changeDepth (const 3) propMaximumBy)
  , testProperty "minimumBy" (changeDepth (const 3) propMinimumBy)
  , testProperty "notElem" propNotElem
  , testProperty "find" propFind
  , testProperty "foldrM" propFoldrM
  , testProperty "foldlM" propFoldlM
  , testProperty "traverse_" propTraverse
  , testProperty "for_" propFor
  , testProperty "asum List" propAsumList
  , testProperty "asum Maybe" propAsumMaybe
  , testProperty "msum List" propMsumList
  , testProperty "msum Maybe" propMsumMaybe
  ]
