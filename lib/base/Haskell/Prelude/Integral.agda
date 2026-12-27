{-# OPTIONS --no-auto-inline #-}

module Haskell.Prelude.Integral where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Fractional
open import Haskell.Prim.Integral public
open import Haskell.Prim.Real
open import Haskell.Prim.String

open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Int
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Natural
  using (absPos; evenInteger; gcdNat; lcmNat; natToNum; oddInteger; powNat)
open import Haskell.Prelude.Natural public using (predNat; recNat)
open import Haskell.Prelude.Num hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Word
open Haskell.Prelude.Eq.Instances
open Haskell.Prelude.Num.Instances
open Haskell.Prelude.Ord.Instances

--------------------------------------------------
-- Numeric functions from the Haskell Prelude

postulate
  errorNegativeExponent : ⊥

even : ⦃ Integral a ⦄ → a → Bool
even x = evenInteger (toInteger x)

odd : ⦃ Integral a ⦄ → a → Bool
odd x = oddInteger (toInteger x)

gcd : ⦃ Integral a ⦄ → a → a → a
gcd x y = natToNum (gcdNat (absPos (toInteger x)) (absPos (toInteger y)))

lcm : ⦃ Integral a ⦄ → a → a → a
lcm x y = natToNum (lcmNat (absPos (toInteger x)) (absPos (toInteger y)))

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

module Instances where
  instance
    postulate iIntegralInt     : Integral Int
    postulate iIntegralInteger : Integral Integer
    postulate iIntegralWord    : Integral Word
open Instances public
