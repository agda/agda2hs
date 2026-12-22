module Main where

import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.SmallCheck (testProperty)

import qualified Bool as Agda

propAnd :: Bool -> Bool -> Bool
propAnd x y = (Agda.&&) x y == (x && y)

propOr :: Bool -> Bool -> Bool
propOr x y = (Agda.||) x y == (x || y)

propNot :: Bool -> Bool
propNot x = Agda.not x == not x

propOtherwise :: Bool
propOtherwise = Agda.otherwise == otherwise

main :: IO ()
main = defaultMain $ testGroup "Bool"
  [ testProperty "(&&)" propAnd
  , testProperty "(||)" propOr
  , testProperty "not" propNot
  , testProperty "otherwise" propOtherwise
  ]
