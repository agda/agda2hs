module Haskell.Prim.Integral where

open import Haskell.Prim
open import Haskell.Prim.Enum hiding (_<=_; _==_)
open import Haskell.Prim.Real
open import Haskell.Prim.Tuple

--------------------------------------------------
-- Integral

record Integral {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  field
    overlap ⦃ real ⦄ : Real a
    overlap ⦃ enum ⦄ : Enum a

    quot rem div mod : a → a → a
    quotRem divMod   : a → a → _×_ {ℓ₁ = ℓ} {ℓ₂ = ℓ} a a
    toInteger        : a → Integer
open Integral ⦃...⦄ public hiding (real; enum)

{-# COMPILE AGDA2HS Integral existing-class #-}
