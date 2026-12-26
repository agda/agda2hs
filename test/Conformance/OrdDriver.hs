module Main where

import Numeric.Natural (Natural)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Ord as Agda

-- * OrdFromCompare

propMaxFromCompare :: Int -> Int -> Bool
propMaxFromCompare x y = Agda.maxFromCompare compare x y == max x y

propMinFromCompare :: Int -> Int -> Bool
propMinFromCompare x y = Agda.minFromCompare compare x y == min x y

-- * OrdFromLessThan

propCompareFromLt :: Int -> Int -> Bool
propCompareFromLt x y = Agda.compareFromLt (<) x y == compare x y

propGtFromLt :: Int -> Int -> Bool
propGtFromLt x y = Agda.gtFromLt (<) x y == (x > y)

propGteFromLt :: Int -> Int -> Bool
propGteFromLt x y = Agda.gteFromLt (<) x y == (x >= y)

propLteFromLt :: Int -> Int -> Bool
propLteFromLt x y = Agda.lteFromLt (<) x y == (x <= y)

-- * Nat ordering

propMaxNat :: Natural -> Natural -> Bool
propMaxNat x y = Agda.maxNat x y == max x y

propMinNat :: Natural -> Natural -> Bool
propMinNat x y = Agda.minNat x y == min x y

-- * Ord instances

propCompareList :: [Int] -> [Int] -> Bool
propCompareList xs ys = Agda.compareList xs ys == compare xs ys

propCompareBool :: Bool -> Bool -> Bool
propCompareBool x y = Agda.compareBool x y == compare x y

propLessThanChar :: Char -> Char -> Bool
propLessThanChar x y = Agda.lessThanChar x y == (x < y)

propCompareChar :: Char -> Char -> Bool
propCompareChar x y = Agda.compareFromLt Agda.lessThanChar x y == compare x y

propCompareTuple2 :: (Int, Bool) -> (Int, Bool) -> Bool
propCompareTuple2 x y = Agda.compareTuple2 x y == compare x y

propCompareTuple3 :: (Int, Bool, Int) -> (Int, Bool, Int) -> Bool
propCompareTuple3 x y = Agda.compareTuple3 x y == compare x y

propCompareMaybe :: Maybe Int -> Maybe Int -> Bool
propCompareMaybe x y = Agda.compareMaybe x y == compare x y

propCompareEither :: Either Int Bool -> Either Int Bool -> Bool
propCompareEither x y = Agda.compareEither x y == compare x y

propCompareOrdering :: Ordering -> Ordering -> Bool
propCompareOrdering x y = Agda.compareOrdering x y == compare x y

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Ord"
  [ testProperty "maxFromCompare" propMaxFromCompare
  , testProperty "minFromCompare" propMinFromCompare
  , testProperty "compareFromLt" propCompareFromLt
  , testProperty "gtFromLt" propGtFromLt
  , testProperty "gteFromLt" propGteFromLt
  , testProperty "lteFromLt" propLteFromLt
  , testProperty "maxNat" propMaxNat
  , testProperty "minNat" propMinNat
  , testProperty "compareList" propCompareList
  , testProperty "compare Bool" propCompareBool
  , testProperty "lessThan Char" propLessThanChar
  , testProperty "compare Char" propCompareChar
  , testProperty "compare Tuple2" propCompareTuple2
  , testProperty "compare Tuple3" propCompareTuple3
  , testProperty "compare Maybe" propCompareMaybe
  , testProperty "compare Either" propCompareEither
  , testProperty "compare Ordering" propCompareOrdering
  ]
