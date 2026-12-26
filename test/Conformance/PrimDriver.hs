module Main where

import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.SmallCheck (testProperty)

import qualified Prim as Agda

propId :: Int -> Bool
propId x = Agda.id x == x

propFlip :: Int -> Int -> Bool
propFlip x y = Agda.flip (-) x y == flip (-) x y

propConst :: Int -> Bool -> Bool
propConst x y = Agda.const x y == (const x y :: Int)

propDollar :: Int -> Bool
propDollar x = (Agda.$) (+ 1) x == ((+ 1) $ x)

propItInt :: Int -> Bool
propItInt x = Agda.it x == x

propItBool :: Bool -> Bool
propItBool x = Agda.it x == x

main :: IO ()
main = defaultMain $ testGroup "Prim"
  [ testProperty "id" propId
  , testProperty "flip" propFlip
  , testProperty "const" propConst
  , testProperty "($)" propDollar
  , testProperty "it Int" propItInt
  , testProperty "it Bool" propItBool
  ]
