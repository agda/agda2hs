{-# OPTIONS --no-auto-inline #-}

module Haskell.Prim.Num where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Eq
open import Haskell.Prim.Ord
open import Haskell.Prim.Word
open import Haskell.Prim.Int
open import Haskell.Prim.Integer using (integerFromNat)
open import Haskell.Prim.Double
open import Haskell.Prim.String


--------------------------------------------------------------------------------
-- Num

record Num {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  infixl 6 _+_ _-_
  infixl 7 _*_
  field
    @0 MinusOK       : a → a → Type ℓ
    @0 NegateOK      : a → Type ℓ
    @0 FromIntegerOK : Integer → Type ℓ
    _+_           : a → a → a
    _-_           : (x y : a) → @0 ⦃ MinusOK x y ⦄ → a
    _*_           : a → a → a
    negate        : (x : a) → @0 ⦃ NegateOK x ⦄ → a
    abs           : a → a
    signum        : a → a
    fromInteger   : (n : Integer) → @0 ⦃ FromIntegerOK n ⦄ → a
    overlap ⦃ zeroOK ⦄ : FromIntegerOK (integerFromNat 0)
    overlap ⦃ oneOK ⦄  : FromIntegerOK (integerFromNat 1)

  record FromIntegerOK' (i : Integer) : Type ℓ where
    field
      @0 force : FromIntegerOK i

  numberFromNum : Number a
  numberFromNum .Number.Constraint n = FromIntegerOK' (integerFromNat n)
  numberFromNum .Number.fromNat n {{i}} = fromInteger (integerFromNat n) {{FromIntegerOK'.force i}}

open Num ⦃...⦄ public hiding (FromIntegerOK)

{-# COMPILE AGDA2HS Num existing-class #-}

-- | @subtract x y = y - x@.
subtract : ⦃ iNum : Num a ⦄ → (x y : a) → @0 ⦃ Num.MinusOK iNum y x ⦄ → a
subtract x y = y - x
