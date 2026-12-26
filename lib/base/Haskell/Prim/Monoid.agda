module Haskell.Prim.Monoid where

open import Haskell.Prim
open import Haskell.Prim.Semigroup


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
