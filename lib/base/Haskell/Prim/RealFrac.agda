{-# OPTIONS --no-auto-inline #-}

module Haskell.Prim.RealFrac where

open import Haskell.Prim
open import Haskell.Prim.Double
open import Haskell.Prim.Fractional
open import Haskell.Prim.Rational
open import Haskell.Prim.Real

open import Haskell.Prelude.Integral
open import Haskell.Prelude.Tuple

--------------------------------------------------
-- RealFrac

record RealFrac {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  field
    overlap ⦃ real ⦄ : Real a
    overlap ⦃ fractional ⦄ : Fractional a

    properFraction               : ∀ {b : Type ℓ} → ⦃ Integral b ⦄ → a → _×_ {ℓ₁ = ℓ} {ℓ₂ = ℓ} b a
    truncate round ceiling floor : ∀ {b : Type ℓ} → ⦃ Integral b ⦄ → a → b
open RealFrac ⦃...⦄ public hiding (real; fractional)

{-# COMPILE AGDA2HS RealFrac existing-class #-}

instance
  postulate iRealFracDouble   : RealFrac Double
  postulate iRealFracRational : RealFrac Rational
