module Haskell.Prim.Ord where

open import Haskell.Prim
open import Haskell.Prim.Eq


--------------------------------------------------------------------------------
-- Ordering

data Ordering : Type where
  LT EQ GT : Ordering


--------------------------------------------------------------------------------
-- Ord

record Ord {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    compare : a → a → Ordering
    _<_  : a → a → Bool
    _>_  : a → a → Bool
    _>=_ : a → a → Bool
    _<=_ : a → a → Bool
    max  : a → a → a
    min  : a → a → a
    overlap ⦃ super ⦄ : Eq a

  infix 4 _<_ _>_ _<=_ _>=_

open Ord ⦃...⦄ public
{-# COMPILE AGDA2HS Ord existing-class #-}
