module Haskell.Prelude.Int where

open import Haskell.Prim
open import Haskell.Prim.Integer
open import Haskell.Prim.Natural
open import Haskell.Prim.Num
open import Haskell.Prim.Word

open import Haskell.Prim.Int public

--------------------------------------------------
-- Conversions

intToInteger : Int → Integer
intToInteger a = if isNegativeInt a
                 then integerNegate (integerFromNat (unsafeIntToNat (negateInt a)))
                 else integerFromNat (unsafeIntToNat a)

@0 IsNonNegativeInt : Int → Type
IsNonNegativeInt a =
  if isNegativeInt a then UnsatisfiedConstraint (primStringAppend (primShowInteger (intToInteger a)) " is negative")
                     else ⊤

intToNat : (a : Int) → @0 ⦃ IsNonNegativeInt a ⦄ → Nat
intToNat a = unsafeIntToNat a


--------------------------------------------------
-- Arithmetic

addInt : Int → Int → Int
addInt a b = int64 (addWord (intToWord a) (intToWord b))

mulInt : Int → Int → Int
mulInt a b = int64 (mulWord (intToWord a) (intToWord b))

subInt : Int → Int → Int
subInt a b = addInt a (negateInt b)

absInt : Int → Int
absInt a = if isNegativeInt a then negateInt a else a

signInt : Int → Int
signInt a =
  if isNegativeInt a then intFromNeg 1
  else if eqInt a (intFromNat 0) then intFromNat 0
  else intFromNat 1

integerToInt : Integer → Int
integerToInt x =
  if integerLt x (integerFromNat 0)
  then negateInt (unsafeIntFromNat (integerAbsToNat x))
  else unsafeIntFromNat (integerAbsToNat x)


showInt : Int → List Char
showInt a = primStringToList (primShowInteger (intToInteger a))

--------------------------------------------------
-- Instances

instance
  iNumInt : Num Int
  iNumInt .MinusOK _ _         = ⊤
  iNumInt .NegateOK _          = ⊤
  iNumInt .Num.FromIntegerOK _ = ⊤
  iNumInt ._+_ x y             = addInt x y
  iNumInt ._-_ x y             = subInt x y
  iNumInt ._*_ x y             = mulInt x y
  iNumInt .negate x            = negateInt x
  iNumInt .abs x               = absInt x
  iNumInt .signum x            = signInt x
  iNumInt .fromInteger n       = integerToInt n
