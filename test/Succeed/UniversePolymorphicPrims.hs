{-# LANGUAGE BangPatterns #-}
module UniversePolymorphicPrims
  (Big(..), compose, apply, flipped, constant, testCase, testIf, testPair, testTriple, testEither, testMaybe, mapBig, appendBig, testStrict, eqBig)
where

import Numeric.Natural (Natural)

data Big = MkBig Natural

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

testEither :: Either Big Big -> Big
testEither (Left x) = x
testEither (Right y) = y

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

eqBig :: Big -> Big -> Bool
eqBig x y = x == y

