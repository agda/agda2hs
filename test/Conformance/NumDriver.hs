module Main where

import Control.Exception (SomeException, evaluate, try)
import Data.Word (Word)
import Numeric.Natural (Natural)
import Test.SmallCheck (Property)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), monadic, testProperty)

import qualified Num as Agda

sameResult :: Eq a => Either SomeException a -> Either SomeException a -> Bool
sameResult (Right x) (Right y) = x == y
sameResult (Left _)  (Left _)  = True
sameResult _         _         = False

-- * Nat instance methods

propPlusNat :: Natural -> Natural -> Bool
propPlusNat x y = Agda.numPlusNat x y == x + y

propMinusNat :: Natural -> Natural -> Bool
propMinusNat x y = x < y || Agda.numMinusNat x y == x - y

propTimesNat :: Natural -> Natural -> Bool
propTimesNat x y = Agda.numTimesNat x y == x * y

propNegateNat :: Bool
propNegateNat = Agda.numNegateNat 0 == negate (0 :: Natural)

propAbsNat :: Natural -> Bool
propAbsNat x = Agda.numAbsNat x == abs x

propSignumNat :: Natural -> Bool
propSignumNat x = Agda.numSignumNat x == signum x

propFromIntegerNat :: Integer -> Property IO
propFromIntegerNat n = monadic $ do
  agdaRes <- try (evaluate (Agda.numFromIntegerNat n)) :: IO (Either SomeException Natural)
  haskRes <- try (evaluate (fromInteger n :: Natural))
  return $ sameResult agdaRes haskRes

-- * Int instance methods

propPlusInt :: Int -> Int -> Bool
propPlusInt x y = Agda.numPlusInt x y == x + y

propMinusInt :: Int -> Int -> Bool
propMinusInt x y = Agda.numMinusInt x y == x - y

propTimesInt :: Int -> Int -> Bool
propTimesInt x y = Agda.numTimesInt x y == x * y

propNegateInt :: Int -> Bool
propNegateInt x = Agda.numNegateInt x == negate x

propAbsInt :: Int -> Bool
propAbsInt x = Agda.numAbsInt x == abs x

propSignumInt :: Int -> Bool
propSignumInt x = Agda.numSignumInt x == signum x

propFromIntegerInt :: Integer -> Bool
propFromIntegerInt n = Agda.numFromIntegerInt n == fromInteger n

-- * Integer instance methods

propPlusInteger :: Integer -> Integer -> Bool
propPlusInteger x y = Agda.numPlusInteger x y == x + y

propMinusInteger :: Integer -> Integer -> Bool
propMinusInteger x y = Agda.numMinusInteger x y == x - y

propTimesInteger :: Integer -> Integer -> Bool
propTimesInteger x y = Agda.numTimesInteger x y == x * y

propNegateInteger :: Integer -> Bool
propNegateInteger x = Agda.numNegateInteger x == negate x

propAbsInteger :: Integer -> Bool
propAbsInteger x = Agda.numAbsInteger x == abs x

propSignumInteger :: Integer -> Bool
propSignumInteger x = Agda.numSignumInteger x == signum x

propFromIntegerInteger :: Integer -> Bool
propFromIntegerInteger n = Agda.numFromIntegerInteger n == fromInteger n

-- * Word instance methods

propPlusWord :: Word -> Word -> Bool
propPlusWord x y = Agda.numPlusWord x y == x + y

propMinusWord :: Word -> Word -> Bool
propMinusWord x y = Agda.numMinusWord x y == x - y

propTimesWord :: Word -> Word -> Bool
propTimesWord x y = Agda.numTimesWord x y == x * y

propNegateWord :: Word -> Bool
propNegateWord x = Agda.numNegateWord x == negate x

propAbsWord :: Word -> Bool
propAbsWord x = Agda.numAbsWord x == abs x

propSignumWord :: Word -> Bool
propSignumWord x = Agda.numSignumWord x == signum x

propFromIntegerWord :: Integer -> Bool
propFromIntegerWord n = Agda.numFromIntegerWord n == fromInteger n

-- * MonoidSum and MonoidProduct

propSumMemptyNat :: Bool
propSumMemptyNat = (Agda.monoidSumMempty :: Natural) == 0

propSumAppendNat :: Natural -> Natural -> Bool
propSumAppendNat x y = Agda.monoidSumAppend x y == x + y

propSumConcatNat :: [Natural] -> Bool
propSumConcatNat xs = Agda.monoidSumConcat xs == sum xs

propProductMemptyNat :: Bool
propProductMemptyNat = (Agda.monoidProductMempty :: Natural) == 1

propProductAppendNat :: Natural -> Natural -> Bool
propProductAppendNat x y = Agda.monoidProductAppend x y == x * y

propProductConcatNat :: [Natural] -> Bool
propProductConcatNat xs = Agda.monoidProductConcat xs == product xs

propSumMemptyInt :: Bool
propSumMemptyInt = (Agda.monoidSumMempty :: Int) == 0

propSumAppendInt :: Int -> Int -> Bool
propSumAppendInt x y = Agda.monoidSumAppend x y == x + y

propSumConcatInt :: [Int] -> Bool
propSumConcatInt xs = Agda.monoidSumConcat xs == sum xs

propProductMemptyInt :: Bool
propProductMemptyInt = (Agda.monoidProductMempty :: Int) == 1

propProductAppendInt :: Int -> Int -> Bool
propProductAppendInt x y = Agda.monoidProductAppend x y == x * y

propProductConcatInt :: [Int] -> Bool
propProductConcatInt xs = Agda.monoidProductConcat xs == product xs

propSumMemptyInteger :: Bool
propSumMemptyInteger = (Agda.monoidSumMempty :: Integer) == 0

propSumAppendInteger :: Integer -> Integer -> Bool
propSumAppendInteger x y = Agda.monoidSumAppend x y == x + y

propSumConcatInteger :: [Integer] -> Bool
propSumConcatInteger xs = Agda.monoidSumConcat xs == sum xs

propProductMemptyInteger :: Bool
propProductMemptyInteger = (Agda.monoidProductMempty :: Integer) == 1

propProductAppendInteger :: Integer -> Integer -> Bool
propProductAppendInteger x y = Agda.monoidProductAppend x y == x * y

propProductConcatInteger :: [Integer] -> Bool
propProductConcatInteger xs = Agda.monoidProductConcat xs == product xs

propSumMemptyWord :: Bool
propSumMemptyWord = (Agda.monoidSumMempty :: Word) == 0

propSumAppendWord :: Word -> Word -> Bool
propSumAppendWord x y = Agda.monoidSumAppend x y == x + y

propSumConcatWord :: [Word] -> Bool
propSumConcatWord xs = Agda.monoidSumConcat xs == sum xs

propProductMemptyWord :: Bool
propProductMemptyWord = (Agda.monoidProductMempty :: Word) == 1

propProductAppendWord :: Word -> Word -> Bool
propProductAppendWord x y = Agda.monoidProductAppend x y == x * y

propProductConcatWord :: [Word] -> Bool
propProductConcatWord xs = Agda.monoidProductConcat xs == product xs

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Num"
  [ testProperty "Nat _+_" propPlusNat
  , testProperty "Nat _-_" propMinusNat
  , testProperty "Nat _*_" propTimesNat
  , testProperty "Nat negate" propNegateNat
  , testProperty "Nat abs" propAbsNat
  , testProperty "Nat signum" propSignumNat
  , testProperty "Nat fromInteger" propFromIntegerNat
  , testProperty "Int _+_" propPlusInt
  , testProperty "Int _-_" propMinusInt
  , testProperty "Int _*_" propTimesInt
  , testProperty "Int negate" propNegateInt
  , testProperty "Int abs" propAbsInt
  , testProperty "Int signum" propSignumInt
  , testProperty "Int fromInteger" propFromIntegerInt
  , testProperty "Integer _+_" propPlusInteger
  , testProperty "Integer _-_" propMinusInteger
  , testProperty "Integer _*_" propTimesInteger
  , testProperty "Integer negate" propNegateInteger
  , testProperty "Integer abs" propAbsInteger
  , testProperty "Integer signum" propSignumInteger
  , testProperty "Integer fromInteger" propFromIntegerInteger
  , testProperty "Word _+_" propPlusWord
  , testProperty "Word _-_" propMinusWord
  , testProperty "Word _*_" propTimesWord
  , testProperty "Word negate" propNegateWord
  , testProperty "Word abs" propAbsWord
  , testProperty "Word signum" propSignumWord
  , testProperty "Word fromInteger" propFromIntegerWord
  , testProperty "MonoidSum mempty Nat" propSumMemptyNat
  , testProperty "MonoidSum append Nat" propSumAppendNat
  , testProperty "MonoidSum concat Nat" propSumConcatNat
  , testProperty "MonoidProduct mempty Nat" propProductMemptyNat
  , testProperty "MonoidProduct append Nat" propProductAppendNat
  , testProperty "MonoidProduct concat Nat" propProductConcatNat
  , testProperty "MonoidSum mempty Int" propSumMemptyInt
  , testProperty "MonoidSum append Int" propSumAppendInt
  , testProperty "MonoidSum concat Int" propSumConcatInt
  , testProperty "MonoidProduct mempty Int" propProductMemptyInt
  , testProperty "MonoidProduct append Int" propProductAppendInt
  , testProperty "MonoidProduct concat Int" propProductConcatInt
  , testProperty "MonoidSum mempty Integer" propSumMemptyInteger
  , testProperty "MonoidSum append Integer" propSumAppendInteger
  , testProperty "MonoidSum concat Integer" propSumConcatInteger
  , testProperty "MonoidProduct mempty Integer" propProductMemptyInteger
  , testProperty "MonoidProduct append Integer" propProductAppendInteger
  , testProperty "MonoidProduct concat Integer" propProductConcatInteger
  , testProperty "MonoidSum mempty Word" propSumMemptyWord
  , testProperty "MonoidSum append Word" propSumAppendWord
  , testProperty "MonoidSum concat Word" propSumConcatWord
  , testProperty "MonoidProduct mempty Word" propProductMemptyWord
  , testProperty "MonoidProduct append Word" propProductAppendWord
  , testProperty "MonoidProduct concat Word" propProductConcatWord
  , testCase "Nat fromInteger negative errors" $ do
      let check n = do
            agdaRes <- try (evaluate (Agda.numFromIntegerNat n)) :: IO (Either SomeException Natural)
            haskRes <- try (evaluate (fromInteger n :: Natural))
            assertBool "same result" (sameResult agdaRes haskRes)
      check (-1)
      check (-(2 ^ (100 :: Int)))
  ]
