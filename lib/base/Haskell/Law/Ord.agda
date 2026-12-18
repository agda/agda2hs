module Haskell.Law.Ord where

open import Haskell.Law.Ord.Def public
  using (IsLawfulOrd; antisymmetry; comparability; compareEq; compareGt;
         compareLt; eq2gte; eq2lte; eq2ngt; eq2nlt; gt2gte; gte2GtEq; gte2nLT;
         gte2nlt; iLawfulOrdChar; iLawfulOrdEither; iLawfulOrdInt;
         iLawfulOrdInteger; iLawfulOrdList; iLawfulOrdNat; iLawfulOrdTuple₂;
         iLawfulOrdTuple₃; iLawfulOrdUnit; iLawfulOrdWord; lt2LteNeq; lt2gt;
         lt2lte; lte2LtEq; lte2gte; lte2nGT; lte2ngt; max2if; min2if;
         reflexivity; super; transitivity; module IsLawfulOrd)
open import Haskell.Law.Ord.Bool public
  using (iLawfulOrdBool)
open import Haskell.Law.Ord.Maybe public
  using (antisymmetryMaybe; compMaybe; compareEqMaybe; compareGtMaybe;
         compareLtMaybe; iLawfulOrdMaybe; lt2LteNeqMaybe; lt2gtMaybe;
         lte2gteMaybe; max2ifMaybe; min2ifMaybe; reflMaybe; transMaybe)
open import Haskell.Law.Ord.Ordering public
  using (iLawfulOrdOrdering)
