{-# OPTIONS --no-auto-inline #-}

-- Agda doesn't have an Int type (only Word64). With some work we
-- can represent signed ints using Word64.

module Haskell.Prim.Int where

open import Haskell.Prim
open import Haskell.Prim.Word using (2⁶⁴)

open import Haskell.Prelude.Integer using (integerFromNat; integerNegate; integerLt; integerAbsToNat; showInteger)


--------------------------------------------------
-- Definition

data Int : Type where
  int64 : Word64 → Int

intToWord : Int → Word64
intToWord (int64 a) = a

unsafeIntToNat : Int → Nat
unsafeIntToNat a = w2n (the Word64 (intToWord a))


--------------------------------------------------
-- Literals

2⁶³ : Nat
2⁶³ = 9223372036854775808
{-# COMPILE AGDA2HS 2⁶³ inline #-}

maxIntNat : Nat
maxIntNat = monusNat 2⁶³ 1
{-# COMPILE AGDA2HS maxIntNat inline #-}


--------------------------------------------------
-- Arithmetic

isNegativeInt : Int → Bool
isNegativeInt a = ltNat maxIntNat (unsafeIntToNat a)

negateInt : Int → Int
negateInt a = int64 (n2w (monusNat 2⁶⁴ (unsafeIntToNat a)))

intToInteger : Int → Integer
intToInteger a = if isNegativeInt a
                 then integerNegate (integerFromNat (unsafeIntToNat (negateInt a)))
                 else integerFromNat (unsafeIntToNat a)

integerToInt : Integer → Int
integerToInt x =
  if integerLt x 0
  then negateInt (int64 (n2w (integerAbsToNat x)))
  else int64 (n2w (integerAbsToNat x))


--------------------------------------------------
-- Constraints

@0 IsNonNegativeInt : Int → Type
IsNonNegativeInt a =
  if isNegativeInt a then UnsatisfiedConstraint (primStringAppend (primStringFromList (showInteger (intToInteger a))) " is negative")
                     else ⊤

intToNat : (a : Int) → @0 ⦃ IsNonNegativeInt a ⦄ → Nat
intToNat a = w2n (the Word64 (intToWord a))
