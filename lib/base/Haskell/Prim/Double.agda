
module Haskell.Prim.Double where

open import Agda.Builtin.Float

open import Haskell.Prim
open import Haskell.Prim.Natural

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

isNegativeZeroDouble : Double → Bool
isNegativeZeroDouble = primFloatIsNegativeZero

isNaNDouble : Double → Bool
isNaNDouble = primFloatIsNaN

doubleFromNat : Nat → Double
doubleFromNat = primNatToFloat
