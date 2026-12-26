{-# OPTIONS --no-auto-inline #-}

module Haskell.Prelude.Integral where

open import Haskell.Prim
open import Haskell.Prim.Fractional
open import Haskell.Prim.Real
open import Haskell.Prim.String

open import Haskell.Prelude.Bool
open import Haskell.Prelude.Enum
open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Int
open import Haskell.Prelude.Num hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Word
open Haskell.Prelude.Eq.Instances
open Haskell.Prelude.Num.Instances
open Haskell.Prelude.Ord.Instances

open import Haskell.Prelude.RecNat public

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

instance
  postulate iIntegralNat     : Integral Nat
  postulate iIntegralInt     : Integral Int
  postulate iIntegralInteger : Integral Integer
  postulate iIntegralWord    : Integral Word

--------------------------------------------------
-- Numeric functions from the Haskell Prelude

postulate
  errorNegativeExponent : ⊥

evenNat : Nat → Bool
evenNat n = eqNat (mod n 2) 0

oddNat : Nat → Bool
oddNat n = not (evenNat n)

@0 absNonNegative : (x : Integer) → IsNonNegativeInteger (if x < 0 then negate x else x)
absNonNegative (pos _)    = tt
absNonNegative (negsuc _) = tt

absPos : Integer → Nat
absPos x = integerToNat (if x < 0 then negate x else x) ⦃ absNonNegative x ⦄

evenInteger : Integer → Bool
evenInteger x = evenNat (absPos x)

oddInteger : Integer → Bool
oddInteger x = oddNat (absPos x)

even : ⦃ Integral a ⦄ → a → Bool
even x = evenInteger (toInteger x)

odd : ⦃ Integral a ⦄ → a → Bool
odd x = oddInteger (toInteger x)

natToNum : ⦃ Num a ⦄ → Nat → a
natToNum = recNat (λ _ → _) (fromInteger 0) (λ _ acc → fromInteger 1 + acc)

gcdNatGo : Nat → Nat → Nat → Nat
gcdNatGo = recNat (λ _ → Nat → Nat → Nat)
  (λ x y → x)
  (λ _ rec x y → if eqNat y 0 then x else rec y (mod x y))

gcdNat : Nat → Nat → Nat
gcdNat x y = if ltNat x y then gcdNatGo (addNat x y) y x
                          else gcdNatGo (addNat x y) x y

quotNat : Nat → Nat → Nat
quotNat x y = if eqNat y 0 then 0 else div x y

lcmNat : Nat → Nat → Nat
lcmNat x y = if eqNat x 0 then 0
             else if eqNat y 0 then 0
             else quotNat (mulNat x y) (gcdNat x y)

gcd : ⦃ Integral a ⦄ → a → a → a
gcd x y = natToNum (gcdNat (absPos (toInteger x)) (absPos (toInteger y)))

lcm : ⦃ Integral a ⦄ → a → a → a
lcm x y = natToNum (lcmNat (absPos (toInteger x)) (absPos (toInteger y)))

powNat : ⦃ Num a ⦄ → a → Nat → a
powNat x = recNat (λ _ → _) (fromInteger 1) (λ _ acc → x * acc)

infixr 8 _^_
infixr 8 _^^_

_^_ : ⦃ Num a ⦄ → ⦃ Integral b ⦄ → a → b → a
_^_ x n = if toInteger n < 0 then error {i = errorNegativeExponent} "Negative exponent"
          else powNat x (absPos (toInteger n))

_^^_ : ⦃ Fractional a ⦄ → ⦃ Integral b ⦄ → a → b → a
_^^_ x n = if toInteger n < 0 then recip (powNat x (absPos (toInteger n)))
           else powNat x (absPos (toInteger n))

fromIntegral : ⦃ i : Integral a ⦄ → ⦃ n : Num b ⦄ → (x : a)
             → @0 ⦃ n .Num.FromIntegerOK (toInteger x) ⦄ → b
fromIntegral x = fromInteger (toInteger x)

realToFrac : ⦃ Real a ⦄ → ⦃ Fractional b ⦄ → a → b
realToFrac x = fromRational (toRational x)
