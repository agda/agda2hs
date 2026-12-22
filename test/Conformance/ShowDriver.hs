module Main where

import Data.Word (Word)
import GHC.Show (showList__)
import Numeric.Natural (Natural)
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.HUnit (assertBool, testCase)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Show as Agda

-- * Show functions

propShowParen :: Bool -> String -> String -> Bool
propShowParen b s suffix =
  Agda.showParen b (showString s) suffix == showParen b (showString s) suffix

propShowChar :: Char -> String -> Bool
propShowChar c suffix = Agda.showChar c suffix == showChar c suffix

propShowString :: String -> String -> Bool
propShowString s suffix = Agda.showString s suffix == showString s suffix

propDefaultShowList :: [Int] -> String -> Bool
propDefaultShowList xs suffix =
  Agda.defaultShowList shows xs suffix == showList__ shows xs suffix

propShows :: Int -> String -> Bool
propShows x suffix = Agda.shows x suffix == shows x suffix

-- * Show instances

propShowNat :: Natural -> Bool
propShowNat n = Agda.showNat n == show n

propShowInteger :: Integer -> Bool
propShowInteger x = Agda.showInteger x == show x

propShowInt :: Int -> Bool
propShowInt x = Agda.showInt x == show x

propShowWord :: Word -> Bool
propShowWord x = Agda.showWord x == show x

propShowDouble :: Double -> Bool
propShowDouble x = Agda.showDouble x == show x

propShowBool :: Bool -> Bool
propShowBool x = Agda.showBool x == show x

propShowsPrecChar :: Int -> Char -> String -> Bool
propShowsPrecChar p c suffix =
  Agda.showsPrecChar p c suffix == showsPrec p c suffix

propShowsPrecList :: Int -> [Int] -> String -> Bool
propShowsPrecList p xs suffix =
  Agda.showsPrecList p xs suffix == showsPrec p xs suffix

propShowsPrecMaybe :: Int -> Maybe Int -> String -> Bool
propShowsPrecMaybe p x suffix =
  Agda.showsPrecMaybe p x suffix == showsPrec p x suffix

propShowsPrecMaybeNested :: Int -> Maybe (Maybe Int) -> String -> Bool
propShowsPrecMaybeNested p x suffix =
  Agda.showsPrecMaybe p x suffix == showsPrec p x suffix

propShowsPrecEither :: Int -> Either Int Bool -> String -> Bool
propShowsPrecEither p x suffix =
  Agda.showsPrecEither p x suffix == showsPrec p x suffix

propShowsPrecTuple2 :: Int -> (Int, Bool) -> String -> Bool
propShowsPrecTuple2 p x suffix =
  Agda.showsPrecTuple2 p x suffix == showsPrec p x suffix

propShowsPrecTuple3 :: Int -> (Int, Bool, Int) -> String -> Bool
propShowsPrecTuple3 p x suffix =
  Agda.showsPrecTuple3 p x suffix == showsPrec p x suffix

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Show"
  [ testProperty "showParen" propShowParen
  , testProperty "showChar" propShowChar
  , testProperty "showString" propShowString
  , testProperty "defaultShowList" propDefaultShowList
  , testProperty "shows" propShows
  , testProperty "show Nat" propShowNat
  , testProperty "show Integer" propShowInteger
  , testProperty "show Int" propShowInt
  , testProperty "show Word" propShowWord
  , testProperty "show Double" propShowDouble
  , testProperty "show Bool" propShowBool
  , testProperty "showsPrec Char" propShowsPrecChar
  , testProperty "showsPrec List" propShowsPrecList
  , testProperty "showsPrec Maybe" propShowsPrecMaybe
  , testProperty "showsPrec Maybe (nested)" propShowsPrecMaybeNested
  , testProperty "showsPrec Either" propShowsPrecEither
  , testProperty "showsPrec Tuple2" propShowsPrecTuple2
  , testProperty "showsPrec Tuple3" propShowsPrecTuple3
  , testCase "showInt boundary values" $ do
      assertBool "showInt minBound" (Agda.showInt minBound == show (minBound :: Int))
      assertBool "showInt maxBound" (Agda.showInt maxBound == show (maxBound :: Int))
      assertBool "showInt (-1)" (Agda.showInt (-1) == show (-1 :: Int))
  , testCase "showWord boundary values" $ do
      assertBool "showWord minBound" (Agda.showWord minBound == show (minBound :: Word))
      assertBool "showWord maxBound" (Agda.showWord maxBound == show (maxBound :: Word))
  , testCase "showDouble special values" $ do
      let pzero = 0.0 :: Double
          nzero = -0.0 :: Double
          nan = pzero / 0.0
          inf = 1.0 / 0.0
      assertBool "showDouble NaN" (Agda.showDouble nan == show nan)
      assertBool "showDouble Infinity" (Agda.showDouble inf == show inf)
      assertBool "showDouble -Infinity" (Agda.showDouble (-inf) == show (-inf))
      assertBool "showDouble negative zero" (Agda.showDouble nzero == show nzero)
  , testCase "showChar escapes" $ do
      assertBool "showChar newline" (Agda.showsPrecChar 0 '\n' "" == show '\n')
      assertBool "showChar quote" (Agda.showsPrecChar 0 '\'' "" == show '\'')
      assertBool "showChar unicode" (Agda.showsPrecChar 0 'λ' "" == show 'λ')
  , testCase "tuple formatting" $ do
      assertBool "pair" (Agda.showsPrecTuple2 0 (1 :: Int, True) "" == "(1,True)")
      assertBool "triple" (Agda.showsPrecTuple3 0 (1 :: Int, True, 2) "" == "(1,True,2)")
  ]
