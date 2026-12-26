{-# OPTIONS --no-auto-inline #-}

-- Agda doesn't have an Int type (only Word64). With some work we
-- can represent signed ints using Word64.

module Haskell.Prelude.Int where

open import Haskell.Prim
import Haskell.Prelude.Primitive
open import Haskell.Prelude.Word
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Bool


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

instance
  iNumberInt : Number Int
  iNumberInt .Number.Constraint n = IsTrue (ltNat n 2⁶³)
  iNumberInt .fromNat n = int64 (n2w n)

  iNegativeInt : Negative Int
  iNegativeInt .Negative.Constraint n = IsTrue (ltNat n (addNat 1 2⁶³))
  iNegativeInt .fromNeg n = int64 (n2w (monusNat 2⁶⁴ n))


--------------------------------------------------
-- Arithmetic

isNegativeInt : Int → Bool
isNegativeInt a = ltNat maxIntNat (unsafeIntToNat a)

eqInt : Int → Int → Bool
eqInt a b = eqNat (unsafeIntToNat a) (unsafeIntToNat b)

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

ltPosInt : Int → Int → Bool
ltPosInt a b = ltWord (intToWord a) (intToWord b)

ltInt : Int → Int → Bool
ltInt a b =
  if isNegativeInt a
  then if isNegativeInt b then ltPosInt (negateInt b) (negateInt a) else True
  else if isNegativeInt b then False else ltPosInt a b

addInt : Int → Int → Int
addInt a b = int64 (addWord (intToWord a) (intToWord b))

subInt : Int → Int → Int
subInt a b = addInt a (negateInt b)

mulInt : Int → Int → Int
mulInt a b = int64 (mulWord (intToWord a) (intToWord b))

absInt : Int → Int
absInt a = if isNegativeInt a then negateInt a else a

signInt : Int → Int
signInt a = if      isNegativeInt a then -1
            else if eqInt a 0       then 0 else 1

showInt : Int → List Char
showInt a = showInteger (intToInteger a)


--------------------------------------------------
-- Constraints

@0 IsNonNegativeInt : Int → Type
IsNonNegativeInt a =
  if isNegativeInt a then UnsatisfiedConstraint (primStringAppend (primStringFromList (showInt a)) " is negative")
                     else ⊤

intToNat : (a : Int) → @0 ⦃ IsNonNegativeInt a ⦄ → Nat
intToNat a = w2n (the Word64 (intToWord a))
{-# COMPILE AGDA2HS intToInteger to Haskell.Prelude.Primitive.toInteger #-}
{-# COMPILE AGDA2HS integerToInt to Haskell.Prelude.Primitive.fromIntegral #-}
-- | Trusted primitive corresponding to Haskell's 'fromIntegral' from 'Int'
-- to 'Nat', used for non-negative 'Int' values such as character codes.
primIntToNat : Int → Nat
primIntToNat = unsafeIntToNat
{-# COMPILE AGDA2HS primIntToNat to Haskell.Prelude.Primitive.fromIntegral #-}
