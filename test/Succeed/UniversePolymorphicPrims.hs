{-# LANGUAGE BangPatterns #-}
module UniversePolymorphicPrims
  (Big(..), Small(..), Bigger(..), compose, apply, flipped, constant, testCase, testIf, testPair, testTriple, testPairHetero, testTripleHetero, testEither, testEitherHetero, testMaybe, mapBig, appendBig, testStrict, eqBig)
where

import Prelude hiding (head, last, tail, init, NonEmpty)
import Numeric.Natural (Natural)

data Big = MkBig Natural

data Small = MkSmall

data Bigger = MkBigger Big

compose :: (b -> c) -> (a -> b) -> a -> c
compose = (.)

apply :: (a -> a) -> a -> a
apply f x = id $ f (id x)

flipped :: (a -> b -> c) -> b -> a -> c
flipped = flip

constant :: a -> b -> a
constant = const

testCase :: Big -> Big
testCase x
  = case x of
        y -> y

testIf :: Bool -> Big -> Big
testIf b x = if b then x else x

testPair :: Big -> Big -> (Big, Big)
testPair x y = (x, y)

testTriple :: Big -> Big -> Big -> (Big, Big, Big)
testTriple x y z = (x, y, z)

testPairHetero :: Big -> Small -> (Big, Small)
testPairHetero x y = (x, y)

testTripleHetero :: Small -> Big -> Bigger -> (Small, Big, Bigger)
testTripleHetero x y z = (x, y, z)

testEither :: Either Big Big -> Big
testEither (Left x) = x
testEither (Right y) = y

testEitherHetero :: Either Big Small -> Big
testEitherHetero (Left x) = x
testEitherHetero (Right _) = MkBig 0

testMaybe :: Maybe Big -> Big
testMaybe (Just x) = x
testMaybe Nothing = MkBig 0

mapBig :: (Big -> Big) -> [Big] -> [Big]
mapBig = map

appendBig :: [Big] -> [Big] -> [Big]
appendBig = (++)

testStrict :: Big -> Big
testStrict !x = x

instance Eq Big where
    MkBig x == MkBig y = x == y

instance Eq Small where
    _ == _ = True

instance Eq Bigger where
    MkBigger x == MkBigger y = x == y

eqBig :: Big -> Big -> Bool
eqBig x y = x == y

