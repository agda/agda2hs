module Haskell.Law.Eq where

open import Haskell.Law.Eq.Def public
  using (_≟_; IsLawfulEq; eqExtensionality; eqNegation; eqReflexivity;
         eqSymmetry; eqTransitivity; equality; equality'; isEquality; nequality;
         nequality'; module IsLawfulEq)
open import Haskell.Law.Eq.Instances public
  using (iLawfulEqBool; iLawfulEqChar; iLawfulEqEither; iLawfulEqInt;
         iLawfulEqInteger; iLawfulEqList; iLawfulEqMaybe; iLawfulEqNat;
         iLawfulEqOrdering; iLawfulEqTuple₂; iLawfulEqTuple₃; iLawfulEqUnit;
         iLawfulEqWord)
