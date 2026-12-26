module Haskell.Prelude.Int where

open import Haskell.Prim
open import Haskell.Prim.Int public

open import Haskell.Prelude.Word
open import Haskell.Prelude.Integer


--------------------------------------------------
-- Literals

instance
  iNumberInt : Number Int
  iNumberInt .Number.Constraint n = IsTrue (ltNat n 2⁶³)
  iNumberInt .fromNat n = int64 (n2w n)

  iNegativeInt : Negative Int
  iNegativeInt .Negative.Constraint n = IsTrue (ltNat n (addNat 1 2⁶³))
  iNegativeInt .fromNeg n = int64 (n2w (monusNat 2⁶⁴ n))


--------------------------------------------------
-- Arithmetic

eqInt : Int → Int → Bool
eqInt a b = eqNat (unsafeIntToNat a) (unsafeIntToNat b)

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
