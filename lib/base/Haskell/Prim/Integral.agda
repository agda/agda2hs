{-# OPTIONS --no-auto-inline #-}

module Haskell.Prim.Integral where

open import Haskell.Prim
open import Haskell.Prim.Bool
open import Haskell.Prim.Enum
open import Haskell.Prim.Fractional
open import Haskell.Prim.Integer
open import Haskell.Prim.Int
open import Haskell.Prim.Num
open import Haskell.Prim.Real
open import Haskell.Prim.Tuple
open import Haskell.Prim.Word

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

evenNat : Nat → Bool
evenNat zero          = True
evenNat (suc zero)    = False
evenNat (suc (suc n)) = evenNat n

oddNat : Nat → Bool
oddNat n = not (evenNat n)

evenInteger : Integer → Bool
evenInteger (pos n)    = evenNat n
evenInteger (negsuc n) = evenNat (suc n)

oddInteger : Integer → Bool
oddInteger (pos n)    = oddNat n
oddInteger (negsuc n) = oddNat (suc n)

even : ⦃ Integral a ⦄ → a → Bool
even x = evenInteger (toInteger x)

odd : ⦃ Integral a ⦄ → a → Bool
odd x = oddInteger (toInteger x)

natToNum : ⦃ Num a ⦄ → Nat → a
natToNum zero    = fromInteger 0
natToNum (suc n) = fromInteger 1 + natToNum n

gcdNatGo : Nat → Nat → Nat → Nat
gcdNatGo zero    x y       = x
gcdNatGo (suc f) x zero    = x
gcdNatGo (suc f) x (suc y) = gcdNatGo f (suc y) (mod-helper 0 y x y)

gcdNat : Nat → Nat → Nat
gcdNat x y = if ltNat x y then gcdNatGo (addNat x y) y x
                          else gcdNatGo (addNat x y) x y

quotNat : Nat → Nat → Nat
quotNat x zero    = zero
quotNat x (suc y) = div-helper 0 y x y

lcmNat : Nat → Nat → Nat
lcmNat x y = if eqNat x 0 then 0
             else if eqNat y 0 then 0
             else quotNat (mulNat x y) (gcdNat x y)

absPos : Integer → Nat
absPos (pos n)    = n
absPos (negsuc n) = suc n

gcd : ⦃ Integral a ⦄ → a → a → a
gcd x y = natToNum (gcdNat (absPos (toInteger x)) (absPos (toInteger y)))

lcm : ⦃ Integral a ⦄ → a → a → a
lcm x y = natToNum (lcmNat (absPos (toInteger x)) (absPos (toInteger y)))

powNat : ⦃ Num a ⦄ → a → Nat → a
powNat x zero    = fromInteger 1
powNat x (suc n) = x * powNat x n

infixr 8 _^_
infixr 8 _^^_

_^_ : ⦃ Num a ⦄ → ⦃ Integral b ⦄ → a → b → a
_^_ x n = case toInteger n of λ where
  (pos m)    → powNat x m
  (negsuc _) → fromInteger 0

_^^_ : ⦃ Fractional a ⦄ → ⦃ Integral b ⦄ → a → b → a
_^^_ x n = case toInteger n of λ where
  (pos m)    → powNat x m
  (negsuc m) → recip (powNat x (suc m))

fromIntegral : ⦃ i : Integral a ⦄ → ⦃ n : Num b ⦄ → (x : a)
             → @0 ⦃ n .Num.FromIntegerOK (toInteger x) ⦄ → b
fromIntegral x = fromInteger (toInteger x)

realToFrac : ⦃ Real a ⦄ → ⦃ Fractional b ⦄ → a → b
realToFrac x = fromRational (toRational x)
