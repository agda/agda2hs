
module Haskell.Prim.Double where

open import Agda.Builtin.Float

open import Haskell.Prim

Double : Set
Double = Float

eqDouble : Double → Double → Bool
eqDouble = primFloatEquality

ltDouble : Double → Double → Bool
ltDouble = primFloatLess

instance
  iNumberDouble : Number Double
  iNumberDouble .Number.Constraint _ = ⊤
  iNumberDouble .fromNat n = primNatToFloat n

  iNegativeDouble : Negative Double
  iNegativeDouble .Negative.Constraint _ = ⊤
  iNegativeDouble .fromNeg n = primFloatMinus 0.0 (fromNat n)
