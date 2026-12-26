{-# OPTIONS --no-auto-inline #-}

module UniversePolymorphicPrims where

open import Haskell.Prelude hiding (head; last; tail; init; NonEmpty)
open import Haskell.Prim using (the; magic; All; Any; NonEmpty; it; ⊥)
open import Haskell.Prim.Natural
open import Haskell.Prelude.List using (head; last; tail; init)
open import Haskell.Control.Arrow using (first; second; _***_)
open import Haskell.Prim.Strict

-- Datatypes living in different universes, used to exercise universe
-- polymorphism of primitive definitions.
data Big : Set₁ where
  MkBig : Nat → Big
{-# COMPILE AGDA2HS Big #-}

data Small : Set where
  MkSmall : Small
{-# COMPILE AGDA2HS Small #-}

data Bigger : Set₂ where
  MkBigger : Big → Bigger
{-# COMPILE AGDA2HS Bigger #-}

-- ** Compiled functions

compose : ∀ {a b c : Set₁} → (b → c) → (a → b) → a → c
compose = _∘_
{-# COMPILE AGDA2HS compose #-}

apply : ∀ {a : Set₁} → (a → a) → a → a
apply f x = id $ f (id x)
{-# COMPILE AGDA2HS apply #-}

flipped : ∀ {a b c : Set₁} → (a → b → c) → b → a → c
flipped = flip
{-# COMPILE AGDA2HS flipped #-}

constant : ∀ {a b : Set₁} → a → b → a
constant = const
{-# COMPILE AGDA2HS constant #-}

testCase : Big → Big
testCase x = case x of λ y → y
{-# COMPILE AGDA2HS testCase #-}

testIf : Bool → Big → Big
testIf b x = if b then x else x
{-# COMPILE AGDA2HS testIf #-}

testPair : Big → Big → Big × Big
testPair x y = x , y
{-# COMPILE AGDA2HS testPair #-}

testTriple : Big → Big → Big → Big × Big × Big
testTriple x y z = x , y , z
{-# COMPILE AGDA2HS testTriple #-}

testPairHetero : Big → Small → Big × Small
testPairHetero x y = x , y
{-# COMPILE AGDA2HS testPairHetero #-}

testTripleHetero : Small → Big → Bigger → Small × Big × Bigger
testTripleHetero x y z = x , y , z
{-# COMPILE AGDA2HS testTripleHetero #-}

testEither : Either Big Big → Big
testEither (Left  x) = x
testEither (Right y) = y
{-# COMPILE AGDA2HS testEither #-}

testEitherHetero : Either Big Small → Big
testEitherHetero (Left  x) = x
testEitherHetero (Right _) = MkBig 0
{-# COMPILE AGDA2HS testEitherHetero #-}

testMaybe : Maybe Big → Big
testMaybe (Just x) = x
testMaybe Nothing  = MkBig 0
{-# COMPILE AGDA2HS testMaybe #-}

mapBig : (Big → Big) → List Big → List Big
mapBig = map
{-# COMPILE AGDA2HS mapBig #-}

appendBig : List Big → List Big → List Big
appendBig = _++_
{-# COMPILE AGDA2HS appendBig #-}

testStrict : Strict Big → Big
testStrict (! x) = x
{-# COMPILE AGDA2HS testStrict #-}

-- ** A type class instance in a higher universe

instance
  iEqBig : Eq Big
  iEqBig ._==_ (MkBig x) (MkBig y) = x == y
{-# COMPILE AGDA2HS iEqBig #-}

instance
  iEqSmall : Eq Small
  iEqSmall ._==_ _ _ = True
{-# COMPILE AGDA2HS iEqSmall #-}

instance
  iEqBigger : Eq Bigger
  iEqBigger ._==_ (MkBigger x) (MkBigger y) = x == y
{-# COMPILE AGDA2HS iEqBigger #-}

eqBig : Big → Big → Bool
eqBig x y = x == y
{-# COMPILE AGDA2HS eqBig #-}

-- ** Typechecking-only checks

theBig : Big → Big
theBig x = the Big x

magicBig : ⊥ → Big
magicBig x = magic {A = Big} x

allBig : All (λ (_ : Big) → ⊤) (MkBig 0 ∷ [])
allBig = allCons ⦃ tt ⦄ ⦃ allNil ⦄

anyBig : Any (λ (_ : Big) → ⊤) (MkBig 0 ∷ [])
anyBig = anyHere ⦃ tt ⦄

nonEmptyBig : NonEmpty (MkBig 0 ∷ [])
nonEmptyBig = it

headBig : (xs : List Big) → @0 ⦃ NonEmpty xs ⦄ → Big
headBig = head

lastBig : (xs : List Big) → @0 ⦃ NonEmpty xs ⦄ → Big
lastBig = last

tailBig : (xs : List Big) → @0 ⦃ NonEmpty xs ⦄ → List Big
tailBig = tail

initBig : (xs : List Big) → @0 ⦃ NonEmpty xs ⦄ → List Big
initBig = init

-- ** Heterogeneous universe levels

eitherHetero : ∀ {a : Set} {b : Set₁} {c : Set₂}
             → (a → c) → (b → c) → Either a b → c
eitherHetero = either

uncurryHetero : ∀ {a : Set} {b : Set₁} {c : Set₂}
              → (a → b → c) → a × b → c
uncurryHetero = uncurry

curryHetero : ∀ {a : Set} {b : Set₁} {c : Set₂}
            → (a × b → c) → a → b → c
curryHetero = curry

firstHetero : ∀ {a : Set} {b : Set₁} {c : Set₂}
            → (a → b) → a × c → b × c
firstHetero = first

secondHetero : ∀ {a : Set} {b : Set₁} {c : Set₂}
             → (a → b) → c × a → c × b
secondHetero = second

mapStarHetero : ∀ {a : Set} {b : Set₁} {c : Set₂} {d : Set₃}
              → (a → b) → (c → d) → a × c → b × d
mapStarHetero = _***_

eqHeteroPair : (Big × Small) → (Big × Small) → Bool
eqHeteroPair x y = x == y

eqHeteroTriple : (Big × Small × Bigger) → (Big × Small × Bigger) → Bool
eqHeteroTriple x y = x == y

eqHeteroEither : Either Big Small → Either Big Small → Bool
eqHeteroEither x y = x == y
