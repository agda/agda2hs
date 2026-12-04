
module Haskell.Prim.Double where

open import Agda.Builtin.Float public
  using (primACos; primASin; primATan; primATan2; primCeiling; primCos; primExp;
         primFloatACos; primFloatACosh; primFloatASin; primFloatASinh;
         primFloatATan; primFloatATan2; primFloatATanh; primFloatCeiling;
         primFloatCos; primFloatCosh; primFloatDecode; primFloatDiv;
         primFloatEncode; primFloatEquality; primFloatExp; primFloatFloor;
         primFloatInequality; primFloatIsInfinite; primFloatIsNaN;
         primFloatIsNegativeZero; primFloatIsSafeInteger; primFloatLess;
         primFloatLog; primFloatMinus; primFloatNegate;
         primFloatNumericalEquality; primFloatNumericalLess; primFloatPlus;
         primFloatPow; primFloatRound; primFloatSin; primFloatSinh;
         primFloatSqrt; primFloatTan; primFloatTanh; primFloatTimes;
         primFloatToRatio; primFloatToWord64; primFloor; primIntToFloat;
         primLog; primNatToFloat; primRatioToFloat; primRound; primShowFloat;
         primSin; primTan)
  renaming (Float to Double)

open import Haskell.Prim

instance
  iNumberDouble : Number Double
  iNumberDouble .Number.Constraint _ = ⊤
  iNumberDouble .fromNat n = primNatToFloat n

  iNegativeDouble : Negative Double
  iNegativeDouble .Negative.Constraint _ = ⊤
  iNegativeDouble .fromNeg n = primFloatMinus 0.0 (fromNat n)
