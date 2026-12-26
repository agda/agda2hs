module Main where

import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Eq as Agda

propNeqInt :: Int -> Int -> Bool
propNeqInt x y = (Agda./=) x y == (x /= y)

propNeqBool :: Bool -> Bool -> Bool
propNeqBool x y = (Agda./=) x y == (x /= y)

propNeqChar :: Char -> Char -> Bool
propNeqChar x y = (Agda./=) x y == (x /= y)

propNeqList :: [Int] -> [Int] -> Bool
propNeqList x y = (Agda./=) x y == (x /= y)

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Eq"
  [ testProperty "(/=) Int" propNeqInt
  , testProperty "(/=) Bool" propNeqBool
  , testProperty "(/=) Char" propNeqChar
  , testProperty "(/=) [Int]" propNeqList
  ]
