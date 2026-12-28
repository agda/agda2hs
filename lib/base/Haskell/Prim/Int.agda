{-# OPTIONS --no-auto-inline #-}

-- Agda doesn't have an Int type (only Word64). With some work we
-- can represent signed ints using Word64.

module Haskell.Prim.Int where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Word
open import Haskell.Prim.Integer using (integerFromNat; integerNegate; integerLt; integerAbsToNat)


--------------------------------------------------
-- Definition

data Int : Type where
  int64 : Word64 → Int

wordToInt : Word64 → Int
wordToInt = int64

intToWord : Int → Word64
intToWord (int64 a) = a

unsafeIntToNat : Int → Nat
unsafeIntToNat a = w2n (intToWord a)

unsafeIntFromNat : Nat → Int
unsafeIntFromNat n = wordToInt (n2w n)

--------------------------------------------------
-- Literals

2⁶³ : Nat
2⁶³ = 9223372036854775808
{-# COMPILE AGDA2HS 2⁶³ inline #-}

maxIntNat : Nat
maxIntNat = monusNat 2⁶³ 1
{-# COMPILE AGDA2HS maxIntNat inline #-}

minBoundInt : Int
minBoundInt = int64 (n2w 2⁶³)
{-# COMPILE AGDA2HS minBoundInt inline #-}

maxBoundInt : Int
maxBoundInt = int64 (n2w maxIntNat)
{-# COMPILE AGDA2HS maxBoundInt inline #-}

IsIntNat : Nat → Type
IsIntNat n = IsTrue (ltNat n 2⁶³)

intFromNat : (n : Nat) → @0 ⦃ IsIntNat n ⦄ → Int
intFromNat n = int64 (n2w n)

IsNegIntNat : Nat → Type
IsNegIntNat n = IsTrue (ltNat n (addNat 1 2⁶³))

intFromNeg : (n : Nat) → @0 ⦃ IsNegIntNat n ⦄ → Int
intFromNeg n = int64 (n2w (monusNat 2⁶⁴ n))

instance
  iNumberInt : Number Int
  iNumberInt .Number.Constraint n = IsIntNat n
  iNumberInt .fromNat n = intFromNat n

  iNegativeInt : Negative Int
  iNegativeInt .Negative.Constraint n = IsNegIntNat n
  iNegativeInt .fromNeg n = intFromNeg n

--------------------------------------------------
-- Comparisons

isNegativeInt : Int → Bool
isNegativeInt a = ltNat maxIntNat (unsafeIntToNat a)

negateInt : Int → Int
negateInt a = unsafeIntFromNat (monusNat 2⁶⁴ (unsafeIntToNat a))

eqInt : Int → Int → Bool
eqInt a b = eqNat (unsafeIntToNat a) (unsafeIntToNat b)

ltPosInt : Int → Int → Bool
ltPosInt a b = ltWord (intToWord a) (intToWord b)

ltInt : Int → Int → Bool
ltInt a b =
  if isNegativeInt a
  then if isNegativeInt b then ltPosInt (negateInt b) (negateInt a) else True
  else if isNegativeInt b then False else ltPosInt a b
