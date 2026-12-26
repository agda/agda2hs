module Main where

import qualified Data.Monoid as M
import Test.Tasty (defaultMain, localOption, testGroup)
import Test.Tasty.SmallCheck (SmallCheckDepth(..), testProperty)

import qualified Monoid as Agda

-- * MonoidEndo
-- Functions cannot be compared for equality, so we compare them pointwise.

propEndoMempty :: Int -> Bool
propEndoMempty x =
  Agda.monoidEndoMempty x == M.appEndo (mempty :: M.Endo Int) x

propEndoAppend :: Int -> Int -> Int -> Bool
propEndoAppend a b x =
  let f y = y * 2 + a
      g y = y - b
  in Agda.monoidEndoAppend f g x == M.appEndo (M.mappend (M.Endo f) (M.Endo g)) x

propEndoConcat :: [Int] -> Int -> Bool
propEndoConcat ks x =
  let fs = map (\k y -> k * y + k) ks
  in Agda.monoidEndoConcat fs x == M.appEndo (M.mconcat (map M.Endo fs)) x

-- * MonoidConj

propConjMempty :: Bool
propConjMempty = M.All Agda.monoidConjMempty == (mempty :: M.All)

propConjAppend :: Bool -> Bool -> Bool
propConjAppend x y =
  M.All (Agda.monoidConjAppend x y) == M.mappend (M.All x) (M.All y)

propConjConcat :: [Bool] -> Bool
propConjConcat xs =
  M.All (Agda.monoidConjConcat xs) == M.mconcat (map M.All xs)

-- * MonoidDisj

propDisjMempty :: Bool
propDisjMempty = M.Any Agda.monoidDisjMempty == (mempty :: M.Any)

propDisjAppend :: Bool -> Bool -> Bool
propDisjAppend x y =
  M.Any (Agda.monoidDisjAppend x y) == M.mappend (M.Any x) (M.Any y)

propDisjConcat :: [Bool] -> Bool
propDisjConcat xs =
  M.Any (Agda.monoidDisjConcat xs) == M.mconcat (map M.Any xs)

-- * MonoidFirst

propFirstMempty :: Bool
propFirstMempty =
  M.First (Agda.monoidFirstMempty :: Maybe Int) == (mempty :: M.First Int)

propFirstAppend :: Maybe Int -> Maybe Int -> Bool
propFirstAppend x y =
  M.First (Agda.monoidFirstAppend x y) == M.mappend (M.First x) (M.First y)

propFirstConcat :: [Maybe Int] -> Bool
propFirstConcat xs =
  M.First (Agda.monoidFirstConcat xs) == M.mconcat (map M.First xs)

-- * MonoidLast

propLastMempty :: Bool
propLastMempty =
  M.Last (Agda.monoidLastMempty :: Maybe Int) == (mempty :: M.Last Int)

propLastAppend :: Maybe Int -> Maybe Int -> Bool
propLastAppend x y =
  M.Last (Agda.monoidLastAppend x y) == M.mappend (M.Last x) (M.Last y)

propLastConcat :: [Maybe Int] -> Bool
propLastConcat xs =
  M.Last (Agda.monoidLastConcat xs) == M.mconcat (map M.Last xs)

main :: IO ()
main = defaultMain $ localOption (SmallCheckDepth 4) $ testGroup "Monoid"
  [ testProperty "Endo mempty" propEndoMempty
  , testProperty "Endo append" propEndoAppend
  , testProperty "Endo concat" propEndoConcat
  , testProperty "Conj mempty" propConjMempty
  , testProperty "Conj append" propConjAppend
  , testProperty "Conj concat" propConjConcat
  , testProperty "Disj mempty" propDisjMempty
  , testProperty "Disj append" propDisjAppend
  , testProperty "Disj concat" propDisjConcat
  , testProperty "First mempty" propFirstMempty
  , testProperty "First append" propFirstAppend
  , testProperty "First concat" propFirstConcat
  , testProperty "Last mempty" propLastMempty
  , testProperty "Last append" propLastAppend
  , testProperty "Last concat" propLastConcat
  ]
