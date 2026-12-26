{-# OPTIONS --no-auto-inline #-}

module Haskell.Prim.Fractional where

open import Haskell.Prim
open import Haskell.Prim.Double
open import Haskell.Prim.Rational

open import Haskell.Prelude.Num

--------------------------------------------------
-- Fractional

record Fractional {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  field
    overlap ⦃ num ⦄ : Num a

    _/_          : a → a → a
    recip        : a → a
    fromRational : Rational → a
open Fractional ⦃...⦄ public hiding (num)

{-# COMPILE AGDA2HS Fractional existing-class #-}

instance
  postulate iFractionalDouble   : Fractional Double
  postulate iFractionalRational : Fractional Rational
