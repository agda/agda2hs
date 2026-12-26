module Main where

import qualified Data.List as L
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), changeDepth, testProperty)

import qualified DataList as Agda

-- Bound the generated integer so that the non-negativity proof required by
-- take/drop/splitAt/replicate/!! can be discharged at runtime.
nonNeg :: Int -> Int
nonNeg n = n `mod` 17

step :: Int -> Int -> Int
step a b = a * 2 - b

step3 :: Int -> Int -> Int -> Int
step3 a b c = a * 2 - b + c

sameMod3 :: Int -> Int -> Bool
sameMod3 x y = x `mod` 3 == y `mod` 3

cmpMod3 :: Int -> Int -> Ordering
cmpMod3 x y = compare (x `mod` 3) (y `mod` 3)

propAppend :: [Int] -> [Int] -> Bool
propAppend xs ys = (Agda.++) xs ys == xs L.++ ys

propMap :: [Int] -> Bool
propMap xs = Agda.map (+ 1) xs == L.map (+ 1) xs

propLengthNat :: [Int] -> Bool
propLengthNat xs = Agda.lengthNat xs == fromIntegral (L.length xs)

propHead :: Int -> [Int] -> Bool
propHead x xs = Agda.head (x : xs) == L.head (x : xs)

propLast :: Int -> [Int] -> Bool
propLast x xs = Agda.last (x : xs) == L.last (x : xs)

propTail :: Int -> [Int] -> Bool
propTail x xs = Agda.tail (x : xs) == L.tail (x : xs)

propInit :: Int -> [Int] -> Bool
propInit x xs = Agda.init (x : xs) == L.init (x : xs)

propTake :: Int -> [Int] -> Bool
propTake n xs = Agda.take (nonNeg n) xs == L.take (nonNeg n) xs

propDrop :: Int -> [Int] -> Bool
propDrop n xs = Agda.drop (nonNeg n) xs == L.drop (nonNeg n) xs

propSplitAt :: Int -> [Int] -> Bool
propSplitAt n xs = Agda.splitAt (nonNeg n) xs == L.splitAt (nonNeg n) xs

propReplicate :: Int -> Int -> Bool
propReplicate n x = Agda.replicate (nonNeg n) x == L.replicate (nonNeg n) x

propIndex :: Int -> Int -> [Int] -> Bool
propIndex x n xs =
  let ys = x : xs
      k  = nonNeg n `mod` L.length ys
  in (Agda.!!) ys k == (L.!!) ys k

propPartition :: [Int] -> Bool
propPartition xs = Agda.partition even xs == L.partition even xs

propNub :: [Int] -> Bool
propNub xs = Agda.nub xs == L.nub xs

propSort :: [Int] -> Bool
propSort xs = Agda.sort xs == L.sort xs

propSortBy :: [Int] -> Bool
propSortBy xs = Agda.sortBy compare xs == L.sortBy compare xs

propSortOn :: [Int] -> Bool
propSortOn xs = Agda.sortOn (`mod` 3) xs == L.sortOn (`mod` 3) xs

propScanl :: [Int] -> Bool
propScanl xs = Agda.scanl step 0 xs == L.scanl step 0 xs

propScanl' :: [Int] -> Bool
propScanl' xs = Agda.scanl' step 0 xs == L.scanl' step 0 xs

propScanl1 :: [Int] -> Bool
propScanl1 xs = Agda.scanl1 step xs == L.scanl1 step xs

propScanr :: [Int] -> Bool
propScanr xs = Agda.scanr step 0 xs == L.scanr step 0 xs

propScanr1 :: [Int] -> Bool
propScanr1 xs = Agda.scanr1 step xs == L.scanr1 step xs

propTakeWhile :: [Int] -> Bool
propTakeWhile xs = Agda.takeWhile even xs == L.takeWhile even xs

propDropWhile :: [Int] -> Bool
propDropWhile xs = Agda.dropWhile even xs == L.dropWhile even xs

propDropWhileEnd :: [Int] -> Bool
propDropWhileEnd xs = Agda.dropWhileEnd even xs == L.dropWhileEnd even xs

propSpan :: [Int] -> Bool
propSpan xs = Agda.span even xs == L.span even xs

propBreak :: [Int] -> Bool
propBreak xs = Agda.break even xs == L.break even xs

propReverse :: [Int] -> Bool
propReverse xs = Agda.reverse xs == L.reverse xs

propInits :: [Int] -> Bool
propInits xs = Agda.inits xs == L.inits xs

propTails :: [Int] -> Bool
propTails xs = Agda.tails xs == L.tails xs

propIsPrefixOf :: [Int] -> [Int] -> Bool
propIsPrefixOf xs ys = Agda.isPrefixOf xs ys == L.isPrefixOf xs ys

propIsSuffixOf :: [Int] -> [Int] -> Bool
propIsSuffixOf xs ys = Agda.isSuffixOf xs ys == L.isSuffixOf xs ys

propIsInfixOf :: [Int] -> [Int] -> Bool
propIsInfixOf xs ys = Agda.isInfixOf xs ys == L.isInfixOf xs ys

propIsSubsequenceOf :: [Int] -> [Int] -> Bool
propIsSubsequenceOf xs ys = Agda.isSubsequenceOf xs ys == L.isSubsequenceOf xs ys

propLookup :: Int -> [Int] -> [Int] -> Bool
propLookup k ks vs =
  let pairs = L.zip ks vs
  in Agda.lookup k pairs == L.lookup k pairs

propFilter :: [Int] -> Bool
propFilter xs = Agda.filter even xs == L.filter even xs

propZipWith :: [Int] -> [Int] -> Bool
propZipWith xs ys = Agda.zipWith (-) xs ys == L.zipWith (-) xs ys

propZipWith3 :: [Int] -> [Int] -> [Int] -> Bool
propZipWith3 xs ys zs = Agda.zipWith3 step3 xs ys zs == L.zipWith3 step3 xs ys zs

propZip :: [Int] -> [Int] -> Bool
propZip xs ys = Agda.zip xs ys == L.zip xs ys

propZip3 :: [Int] -> [Int] -> [Int] -> Bool
propZip3 xs ys zs = Agda.zip3 xs ys zs == L.zip3 xs ys zs

propUnzip :: [Int] -> [Int] -> Bool
propUnzip xs ys =
  let pairs = L.zip xs ys
  in Agda.unzip pairs == L.unzip pairs

propUnzip3 :: [Int] -> [Int] -> [Int] -> Bool
propUnzip3 xs ys zs =
  let triples = L.zip3 xs ys zs
  in Agda.unzip3 triples == L.unzip3 triples

propIntersperse :: Int -> [Int] -> Bool
propIntersperse sep xs = Agda.intersperse sep xs == L.intersperse sep xs

propIntercalate :: [Int] -> [[Int]] -> Bool
propIntercalate sep xss = Agda.intercalate sep xss == L.intercalate sep xss

propSubsequences :: [Int] -> Bool
propSubsequences xs = Agda.subsequences xs == L.subsequences xs

propNubBy :: [Int] -> Bool
propNubBy xs = Agda.nubBy sameMod3 xs == L.nubBy sameMod3 xs

propDeleteBy :: Int -> [Int] -> Bool
propDeleteBy x xs = Agda.deleteBy sameMod3 x xs == L.deleteBy sameMod3 x xs

propInsertBy :: Int -> [Int] -> Bool
propInsertBy x xs = Agda.insertBy cmpMod3 x xs == L.insertBy cmpMod3 x xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "DataList"
  [ testProperty "(++)" propAppend
  , testProperty "map" propMap
  , testProperty "lengthNat" propLengthNat
  , testProperty "head" propHead
  , testProperty "last" propLast
  , testProperty "tail" propTail
  , testProperty "init" propInit
  , testProperty "take" propTake
  , testProperty "drop" propDrop
  , testProperty "splitAt" propSplitAt
  , testProperty "replicate" propReplicate
  , testProperty "(!!)" propIndex
  , testProperty "partition" propPartition
  , testProperty "nub" propNub
  , testProperty "sort" propSort
  , testProperty "sortBy" propSortBy
  , testProperty "sortOn" propSortOn
  , testProperty "scanl" propScanl
  , testProperty "scanl'" propScanl'
  , testProperty "scanl1" propScanl1
  , testProperty "scanr" propScanr
  , testProperty "scanr1" propScanr1
  , testProperty "takeWhile" propTakeWhile
  , testProperty "dropWhile" propDropWhile
  , testProperty "dropWhileEnd" propDropWhileEnd
  , testProperty "span" propSpan
  , testProperty "break" propBreak
  , testProperty "reverse" propReverse
  , testProperty "inits" propInits
  , testProperty "tails" propTails
  , testProperty "isPrefixOf" propIsPrefixOf
  , testProperty "isSuffixOf" propIsSuffixOf
  , testProperty "isInfixOf" propIsInfixOf
  , testProperty "isSubsequenceOf" propIsSubsequenceOf
  , testProperty "lookup" propLookup
  , testProperty "filter" propFilter
  , testProperty "zipWith" propZipWith
  , testProperty "zipWith3" (changeDepth (const 3) propZipWith3)
  , testProperty "zip" propZip
  , testProperty "zip3" (changeDepth (const 3) propZip3)
  , testProperty "unzip" propUnzip
  , testProperty "unzip3" (changeDepth (const 3) propUnzip3)
  , testProperty "intersperse" propIntersperse
  , testProperty "intercalate" propIntercalate
  , testProperty "subsequences" propSubsequences
  , testProperty "nubBy" propNubBy
  , testProperty "deleteBy" propDeleteBy
  , testProperty "insertBy" propInsertBy
  ]
