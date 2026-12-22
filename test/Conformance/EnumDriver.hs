module Main where

import Control.Applicative (empty)
import Control.Exception (SomeException, evaluate, try)
import Data.Word (Word)
import Numeric.Natural (Natural)
import Test.SmallCheck (Property, over)
import Test.SmallCheck.Series (Serial, Series, series)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), monadic, testProperty)

import qualified Enum as Agda

tryAny :: IO a -> IO (Either SomeException a)
tryAny = try

sameResult :: Eq a => Either SomeException a -> Either SomeException a -> Bool
sameResult (Right x) (Right y) = x == y
sameResult (Left _)  (Left _)  = True
sameResult _         _         = False

sameIO :: Eq a => IO a -> IO a -> IO Bool
sameIO agdaAct haskAct = do
  agdaRes <- tryAny agdaAct
  haskRes <- tryAny haskAct
  return $ sameResult agdaRes haskRes

assertSameIO :: Eq a => String -> IO a -> IO a -> Assertion
assertSameIO label agdaAct haskAct = do
  ok <- sameIO agdaAct haskAct
  assertBool label ok

-- | Pairs of unequal values, for functions whose Haskell counterpart returns
-- an infinite list (and whose Agda counterpart therefore carries an
-- inequality constraint).
unequalPairs :: (Eq a, Serial m a) => Series m (a, a)
unequalPairs = do
  x <- series
  y <- series
  if x == y then empty else pure (x, y)

-- * Integer Enum helpers

propDivNat :: Natural -> Natural -> Property IO
propDivNat a b =
  monadic $ sameIO (evaluate (Agda.divNat a b)) (evaluate (div a b))

propDiff :: Integer -> Integer -> Bool
propDiff a b =
  Agda.diff a b == if a >= b then Just (fromInteger (a - b)) else Nothing

propUnsafeIntegerToNat :: Integer -> Property IO
propUnsafeIntegerToNat x =
  monadic $ sameIO
    (evaluate (Agda.unsafeIntegerToNat x))
    (evaluate (fromInteger x :: Natural))

propIntegerFromCount :: Integer -> Integer -> Natural -> Bool
propIntegerFromCount a step n =
  Agda.integerFromCount a step n
    == take (fromIntegral n) (iterate (+ step) a)

propIntegerFromTo :: Integer -> Integer -> Bool
propIntegerFromTo a b = Agda.integerFromTo a b == [a .. b]

propIntegerFromThenTo :: Property IO
propIntegerFromThenTo =
  over (unequalPairs :: Series IO (Integer, Integer)) $ \(a, a1) -> \b ->
    Agda.integerFromThenTo a a1 b == [a, a1 .. b]

-- * Generic Enum helpers

propFromToInt :: Int -> Int -> Bool
propFromToInt x y =
  Agda.fromTo toInteger fromIntegral x y == [x .. y]

propFromToInteger :: Integer -> Integer -> Bool
propFromToInteger x y =
  Agda.fromTo toInteger fromIntegral x y == [x .. y]

propFromToNat :: Natural -> Natural -> Bool
propFromToNat x y =
  Agda.fromTo toInteger fromIntegral x y == [x .. y]

propFromThenToInt :: Property IO
propFromThenToInt =
  over (unequalPairs :: Series IO (Int, Int)) $ \(x, x1) -> \y ->
    Agda.fromThenTo toInteger fromIntegral x x1 y == [x, x1 .. y]

propFromThenToInteger :: Property IO
propFromThenToInteger =
  over (unequalPairs :: Series IO (Integer, Integer)) $ \(x, x1) -> \y ->
    Agda.fromThenTo toInteger fromIntegral x x1 y == [x, x1 .. y]

-- * Enum instance methods

-- Integer

propFromEnumInteger :: Integer -> Bool
propFromEnumInteger x = Agda.fromEnumInteger x == fromEnum x

propToEnumInteger :: Int -> Bool
propToEnumInteger n = Agda.toEnumInteger n == toEnum n

propSuccInteger :: Integer -> Bool
propSuccInteger x = Agda.succInteger x == succ x

propPredInteger :: Integer -> Bool
propPredInteger x = Agda.predInteger x == pred x

-- Nat

propFromEnumNat :: Natural -> Property IO
propFromEnumNat n =
  monadic $ sameIO
    (evaluate (Agda.fromEnumNat n))
    (evaluate (fromEnum n :: Int))

propToEnumNat :: Int -> Property IO
propToEnumNat n =
  monadic $ sameIO
    (evaluate (Agda.toEnumNat n))
    (evaluate (toEnum n :: Natural))

propSuccNat :: Natural -> Bool
propSuccNat n = Agda.succNat n == succ n

propPredNat :: Natural -> Property IO
propPredNat n =
  monadic $ sameIO
    (evaluate (Agda.predNatEnum n))
    (evaluate (pred n))

propEnumFromToNat :: Natural -> Natural -> Bool
propEnumFromToNat x y = Agda.enumFromToNat x y == [x .. y]

propEnumFromThenToNat :: Property IO
propEnumFromThenToNat =
  over (unequalPairs :: Series IO (Natural, Natural)) $ \(x, x1) -> \y ->
    Agda.enumFromThenToNat x x1 y == [x, x1 .. y]

-- Int

propFromEnumInt :: Int -> Bool
propFromEnumInt x = Agda.fromEnumInt x == fromEnum x

propToEnumInt :: Int -> Bool
propToEnumInt n = Agda.toEnumInt n == toEnum n

propSuccInt :: Int -> Property IO
propSuccInt x =
  monadic $ sameIO (evaluate (Agda.succInt x)) (evaluate (succ x))

propPredInt :: Int -> Property IO
propPredInt x =
  monadic $ sameIO (evaluate (Agda.predInt x)) (evaluate (pred x))

propEnumFromToInt :: Int -> Int -> Bool
propEnumFromToInt x y = Agda.enumFromToInt x y == [x .. y]

propEnumFromThenToInt :: Property IO
propEnumFromThenToInt =
  over (unequalPairs :: Series IO (Int, Int)) $ \(x, x1) -> \y ->
    Agda.enumFromThenToInt x x1 y == [x, x1 .. y]

propEnumFromInt :: Natural -> Bool
propEnumFromInt k =
  let x = maxBound - fromIntegral k
  in Agda.enumFromInt x == [x ..]

propEnumFromThenIntAsc :: Natural -> Bool
propEnumFromThenIntAsc k =
  let d  = fromIntegral (k `mod` 5) + 1
      x  = maxBound - 2 * d
      x1 = x + d
  in Agda.enumFromThenInt x x1 == [x, x1 ..]

propEnumFromThenIntDesc :: Natural -> Bool
propEnumFromThenIntDesc k =
  let d  = fromIntegral (k `mod` 5) + 1
      x  = minBound + 2 * d
      x1 = x - d
  in Agda.enumFromThenInt x x1 == [x, x1 ..]

-- Word

propFromEnumWord :: Word -> Property IO
propFromEnumWord x =
  monadic $ sameIO
    (evaluate (Agda.fromEnumWord x))
    (evaluate (fromEnum x :: Int))

propToEnumWord :: Int -> Property IO
propToEnumWord n =
  monadic $ sameIO
    (evaluate (Agda.toEnumWord n))
    (evaluate (toEnum n :: Word))

propSuccWord :: Word -> Property IO
propSuccWord x =
  monadic $ sameIO (evaluate (Agda.succWord x)) (evaluate (succ x))

propPredWord :: Word -> Property IO
propPredWord x =
  monadic $ sameIO (evaluate (Agda.predWord x)) (evaluate (pred x))

propEnumFromToWord :: Word -> Word -> Bool
propEnumFromToWord x y = Agda.enumFromToWord x y == [x .. y]

propEnumFromThenToWord :: Property IO
propEnumFromThenToWord =
  over (unequalPairs :: Series IO (Word, Word)) $ \(x, x1) -> \y ->
    Agda.enumFromThenToWord x x1 y == [x, x1 .. y]

propEnumFromWord :: Natural -> Bool
propEnumFromWord k =
  let x = maxBound - fromIntegral k
  in Agda.enumFromWord x == [x ..]

propEnumFromThenWordAsc :: Natural -> Bool
propEnumFromThenWordAsc k =
  let d  = fromIntegral (k `mod` 5) + 1
      x  = maxBound - 2 * d
      x1 = x + d
  in Agda.enumFromThenWord x x1 == [x, x1 ..]

propEnumFromThenWordDesc :: Natural -> Bool
propEnumFromThenWordDesc k =
  let d  = fromIntegral (k `mod` 5) + 1
      x  = 2 * d
      x1 = x - d
  in Agda.enumFromThenWord x x1 == [x, x1 ..]

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Enum"
  [ testProperty "divNat" propDivNat
  , testProperty "diff" propDiff
  , testProperty "unsafeIntegerToNat" propUnsafeIntegerToNat
  , testProperty "integerFromCount" propIntegerFromCount
  , testProperty "integerFromTo (enumFromTo Integer)" propIntegerFromTo
  , testProperty "integerFromThenTo (enumFromThenTo Integer)" propIntegerFromThenTo
  , testProperty "fromTo Int" propFromToInt
  , testProperty "fromTo Integer" propFromToInteger
  , testProperty "fromTo Nat" propFromToNat
  , testProperty "fromThenTo Int" propFromThenToInt
  , testProperty "fromThenTo Integer" propFromThenToInteger
  -- Integer and Nat are unbounded, so they have no enumFrom or
  -- enumFromThen methods.
  , testProperty "fromEnum Integer" propFromEnumInteger
  , testProperty "toEnum Integer" propToEnumInteger
  , testProperty "succ Integer" propSuccInteger
  , testProperty "pred Integer" propPredInteger
  , testProperty "fromEnum Nat" propFromEnumNat
  , testProperty "toEnum Nat" propToEnumNat
  , testProperty "succ Nat" propSuccNat
  , testProperty "pred Nat" propPredNat
  , testProperty "enumFromTo Nat" propEnumFromToNat
  , testProperty "enumFromThenTo Nat" propEnumFromThenToNat
  , testProperty "fromEnum Int" propFromEnumInt
  , testProperty "toEnum Int" propToEnumInt
  , testProperty "succ Int" propSuccInt
  , testProperty "pred Int" propPredInt
  , testProperty "enumFromTo Int" propEnumFromToInt
  , testProperty "enumFromThenTo Int" propEnumFromThenToInt
  , testProperty "enumFrom Int" propEnumFromInt
  , testProperty "enumFromThen Int (ascending)" propEnumFromThenIntAsc
  , testProperty "enumFromThen Int (descending)" propEnumFromThenIntDesc
  , testProperty "fromEnum Word" propFromEnumWord
  , testProperty "toEnum Word" propToEnumWord
  , testProperty "succ Word" propSuccWord
  , testProperty "pred Word" propPredWord
  , testProperty "enumFromTo Word" propEnumFromToWord
  , testProperty "enumFromThenTo Word" propEnumFromThenToWord
  , testProperty "enumFrom Word" propEnumFromWord
  , testProperty "enumFromThen Word (ascending)" propEnumFromThenWordAsc
  , testProperty "enumFromThen Word (descending)" propEnumFromThenWordDesc
  , testCase "succ Int at maxBound errors" $
      assertSameIO "succ Int should error at maxBound"
        (evaluate (Agda.succInt maxBound))
        (evaluate (succ (maxBound :: Int)))
  , testCase "pred Int at minBound errors" $
      assertSameIO "pred Int should error at minBound"
        (evaluate (Agda.predInt minBound))
        (evaluate (pred (minBound :: Int)))
  , testCase "fromEnum Nat out of Int range errors" $
      assertSameIO "fromEnum Nat should error out of Int range"
        (evaluate (Agda.fromEnumNat (fromIntegral (maxBound :: Int) + 1)))
        (evaluate (fromEnum (fromIntegral (maxBound :: Int) + 1 :: Natural) :: Int))
  , testCase "fromEnum Word out of Int range errors" $
      assertSameIO "fromEnum Word should error out of Int range"
        (evaluate (Agda.fromEnumWord maxBound))
        (evaluate (fromEnum (maxBound :: Word) :: Int))
  , testCase "succ Word at maxBound errors" $
      assertSameIO "succ Word should error at maxBound"
        (evaluate (Agda.succWord maxBound))
        (evaluate (succ (maxBound :: Word)))
  ]
