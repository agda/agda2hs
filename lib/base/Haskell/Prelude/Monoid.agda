module Haskell.Prelude.Monoid where

open import Haskell.Prim

open import Haskell.Prelude.Semigroup hiding (module Instances)
open import Haskell.Prelude.Bool
open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Either
open import Haskell.Prelude.Tuple


--------------------------------------------------------------------------------
-- Monoid

-- ** base
record Monoid {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    mempty : a
    overlap ⦃ super ⦄ : Semigroup a
    mappend : a → a → a
    mconcat : List a → a

-- ** defaults
record DefaultMonoid {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    mempty : a
    overlap ⦃ super ⦄ : Semigroup a

  mappend : a → a → a
  mappend = _<>_

  mconcat : List a → a
  mconcat []       = mempty
  mconcat (x ∷ xs) = x <> mconcat xs

-- ** export
open Monoid ⦃...⦄ public
{-# COMPILE AGDA2HS Monoid existing-class #-}

-- ** instances
module Instances where
  instance
    iDefaultMonoidList : DefaultMonoid (List a)
    iDefaultMonoidList .DefaultMonoid.mempty = []

    iMonoidList : Monoid (List a)
    iMonoidList = record{DefaultMonoid iDefaultMonoidList}

    iDefaultMonoidMaybe : ⦃ Semigroup a ⦄ → DefaultMonoid (Maybe a)
    iDefaultMonoidMaybe .DefaultMonoid.mempty = Nothing

    iMonoidMaybe : ⦃ Semigroup a ⦄ → Monoid (Maybe a)
    iMonoidMaybe = record{DefaultMonoid iDefaultMonoidMaybe}

    iDefaultMonoidFun : ⦃ Monoid b ⦄ → DefaultMonoid (a → b)
    iDefaultMonoidFun .DefaultMonoid.mempty = λ _ → mempty

    iMonoidFun : ⦃ Monoid b ⦄ → Monoid (a → b)
    iMonoidFun = record{DefaultMonoid iDefaultMonoidFun}

    iDefaultMonoidUnit : DefaultMonoid ⊤
    iDefaultMonoidUnit .DefaultMonoid.mempty = tt

    iMonoidUnit : Monoid ⊤
    iMonoidUnit = record{DefaultMonoid iDefaultMonoidUnit}

    iDefaultMonoidTuple₂ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → DefaultMonoid (a × b)
    iDefaultMonoidTuple₂ .DefaultMonoid.mempty = (mempty , mempty)

    iMonoidTuple₂ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → Monoid (a × b)
    iMonoidTuple₂ = record{DefaultMonoid iDefaultMonoidTuple₂}

    iDefaultMonoidTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → ⦃ Monoid c ⦄ → DefaultMonoid (a × b × c)
    iDefaultMonoidTuple₃ .DefaultMonoid.mempty = (mempty , mempty , mempty)

    iMonoidTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → ⦃ Monoid c ⦄ →  Monoid (a × b × c)
    iMonoidTuple₃ = record{DefaultMonoid iDefaultMonoidTuple₃}

open Instances public

open DefaultMonoid

-- ** Monoid method helpers
-- These expose the methods of the Agda-specific monoid values below as
-- standalone functions so they can be tested independently.

monoidEndoMempty : a → a
monoidEndoMempty = id

monoidEndoAppend : (a → a) → (a → a) → (a → a)
monoidEndoAppend f g = f ∘ g

monoidEndoConcat : List (a → a) → a → a
monoidEndoConcat [] = id
monoidEndoConcat (f ∷ fs) = f ∘ monoidEndoConcat fs

monoidConjMempty : Bool
monoidConjMempty = True

monoidConjAppend : Bool → Bool → Bool
monoidConjAppend = _&&_

monoidConjConcat : List Bool → Bool
monoidConjConcat [] = True
monoidConjConcat (x ∷ xs) = x && monoidConjConcat xs

monoidDisjMempty : Bool
monoidDisjMempty = False

monoidDisjAppend : Bool → Bool → Bool
monoidDisjAppend = _||_

monoidDisjConcat : List Bool → Bool
monoidDisjConcat [] = False
monoidDisjConcat (x ∷ xs) = x || monoidDisjConcat xs

monoidFirstMempty : Maybe a
monoidFirstMempty = Nothing

monoidFirstAppend : Maybe a → Maybe a → Maybe a
monoidFirstAppend Nothing b = b
monoidFirstAppend (Just x) _ = Just x

monoidFirstConcat : List (Maybe a) → Maybe a
monoidFirstConcat [] = Nothing
monoidFirstConcat (x ∷ xs) = monoidFirstAppend x (monoidFirstConcat xs)

monoidLastMempty : Maybe a
monoidLastMempty = Nothing

monoidLastAppend : Maybe a → Maybe a → Maybe a
monoidLastAppend a Nothing = a
monoidLastAppend _ (Just y) = Just y

monoidLastConcat : List (Maybe a) → Maybe a
monoidLastConcat [] = Nothing
monoidLastConcat (x ∷ xs) = monoidLastAppend x (monoidLastConcat xs)

MonoidEndo : Monoid (a → a)
MonoidEndo = record {DefaultMonoid (λ where
  .mempty      → monoidEndoMempty
  .super ._<>_ → monoidEndoAppend)}

MonoidEndoᵒᵖ : Monoid (a → a)
MonoidEndoᵒᵖ = record {DefaultMonoid (λ where
  .mempty      → id
  .super ._<>_ → flip _∘_) }

MonoidConj : Monoid Bool
MonoidConj = record {DefaultMonoid (λ where
  .mempty      → monoidConjMempty
  .super ._<>_ → monoidConjAppend)}

MonoidDisj : Monoid Bool
MonoidDisj = record {DefaultMonoid (λ where
  .mempty      → monoidDisjMempty
  .super ._<>_ → monoidDisjAppend)}

MonoidFirst : Monoid (Maybe a)
MonoidFirst = record {DefaultMonoid (λ where
  .mempty      → monoidFirstMempty
  .super ._<>_ → monoidFirstAppend)}

MonoidLast : Monoid (Maybe a)
MonoidLast = record {DefaultMonoid (λ where
  .mempty      → monoidLastMempty
  .super ._<>_ → monoidLastAppend)}
