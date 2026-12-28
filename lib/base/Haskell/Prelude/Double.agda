module Haskell.Prelude.Double where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Num
open import Haskell.Prim.Ord

open import Haskell.Prim.Double public

absDouble : Double → Double
absDouble x =
  if ltDouble x 0.0 then negateDouble x
  else if isNegativeZeroDouble x then negateDouble x
  else x

compareDouble : Double → Double → Ordering
compareDouble x y =
  if ltDouble x y then LT
  else if eqDouble x y then EQ
  else GT

signumDouble : Double → Double
signumDouble x = if isNaNDouble x then x
                 else case compareDouble x 0.0 of λ where
                   LT → -1.0
                   EQ → x
                   GT → 1.0

doubleFromNeg : Nat → Double
doubleFromNeg n = negateDouble (doubleFromNat n)

doubleFromInteger : Integer → Double
doubleFromInteger (pos n) = doubleFromNat n
doubleFromInteger (negsuc n) = doubleFromNeg (suc n)


instance
  iNumberDouble : Number Double
  iNumberDouble .Number.Constraint _ = ⊤
  iNumberDouble .fromNat n = doubleFromNat n

  iNegativeDouble : Negative Double
  iNegativeDouble .Negative.Constraint _ = ⊤
  iNegativeDouble .fromNeg n = doubleFromNeg n

  iNumDouble : Num Double
  iNumDouble .MinusOK _ _         = ⊤
  iNumDouble .NegateOK _          = ⊤
  iNumDouble .Num.FromIntegerOK _ = ⊤
  iNumDouble ._+_ x y             = plusDouble x y
  iNumDouble ._-_ x y             = minusDouble x y
  iNumDouble ._*_ x y             = timesDouble x y
  iNumDouble .negate x            = negateDouble x
  iNumDouble .abs x               = absDouble x
  iNumDouble .signum x            = signumDouble x
  iNumDouble .fromInteger x       = doubleFromInteger x
