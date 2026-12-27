
module Haskell.Prim.Double where

open import Agda.Builtin.Float

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Ord

Double : Set
Double = Float

plusDouble : Double → Double → Double
plusDouble = primFloatPlus

minusDouble : Double → Double → Double
minusDouble = primFloatMinus

timesDouble : Double → Double → Double
timesDouble = primFloatTimes

eqDouble : Double → Double → Bool
eqDouble = primFloatEquality

ltDouble : Double → Double → Bool
ltDouble = primFloatLess

negateDouble : Double → Double
negateDouble x = primFloatNegate x

absDouble : Double → Double
absDouble x = if primFloatLess x 0.0 then primFloatNegate x
              else if primFloatIsNegativeZero x then primFloatNegate x
              else x

signumDouble : Double → Double
signumDouble x = if primFloatIsNaN x then x
                 else case compareDouble x 0.0 of λ where
                   LT → -1.0
                   EQ → x
                   GT → 1.0
  where
    compareDouble : Double → Double → Ordering
    compareDouble x y =
      if primFloatLess x y then LT
      else if primFloatEquality x y then EQ
      else GT

instance
  iNumberDouble : Number Double
  iNumberDouble .Number.Constraint _ = ⊤
  iNumberDouble .fromNat n = primNatToFloat n

  iNegativeDouble : Negative Double
  iNegativeDouble .Negative.Constraint _ = ⊤
  iNegativeDouble .fromNeg n = primFloatMinus 0.0 (fromNat n)

doubleFromInteger : Integer → Double
doubleFromInteger (pos n) = fromNat n
doubleFromInteger (negsuc n) = fromNeg (suc n)
