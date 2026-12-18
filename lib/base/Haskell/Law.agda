module Haskell.Law where

open import Haskell.Prim
open import Haskell.Prim.Bool

open import Haskell.Law.Def public
  using (Injective)
open import Haskell.Law.Applicative public
  using (IsLawfulApplicative; composition; functor; homomorphism;
         iLawfulApplicativeEither; iLawfulApplicativeFun; iLawfulApplicativeIO;
         iLawfulApplicativeList; iLawfulApplicativeMaybe;
         iLawfulApplicativeTuple₂; iLawfulApplicativeTuple₃; identity;
         interchange; super; module IsLawfulApplicative)
open import Haskell.Law.Bool public
  using (&&-leftAssoc; &&-leftAssoc'; &&-leftTrue; &&-leftTrue'; &&-rightTrue;
         &&-rightTrue'; &&-semantics; &&-sym; ifFalseEqElse; ifFlip;
         ifTrueEqThen; not-involution; not-not; prop-&&-absorb; prop-&&-assoc;
         prop-&&-complement; prop-&&-idem; prop-&&-identity; prop-&&-sym;
         prop-&&-||-distribute; prop-deMorgan-not-&&; prop-deMorgan-not-||;
         prop-x-&&-False; prop-x-&&-True; prop-x-||-False; prop-x-||-True;
         prop-||-&&-distribute; prop-||-absorb; prop-||-assoc;
         prop-||-complement; prop-||-idem; prop-||-identity; prop-||-sym;
         ||-excludedMiddle; ||-leftTrue; ||-rightTrue)
open import Haskell.Law.Either public
  using (Left-injective; Right-injective)
open import Haskell.Law.Eq public
  using (_≟_; IsLawfulEq; eqExtensionality; eqNegation; eqReflexivity;
         eqSymmetry; eqTransitivity; equality; equality'; iLawfulEqBool;
         iLawfulEqChar; iLawfulEqEither; iLawfulEqInt; iLawfulEqInteger;
         iLawfulEqList; iLawfulEqMaybe; iLawfulEqNat; iLawfulEqOrdering;
         iLawfulEqTuple₂; iLawfulEqTuple₃; iLawfulEqUnit; iLawfulEqWord;
         isEquality; nequality; nequality'; module IsLawfulEq)
open import Haskell.Law.Equality public
  using (_∎; _≠_; _≡⟨⟩_; begin_; cong; cong₂; step-≡; step-≡˘; subst; subst0;
         sym; trans; trustMe)
open import Haskell.Law.Functor public
  using (IsLawfulFunctor; composition; iLawfulFunctorEither; iLawfulFunctorFun;
         iLawfulFunctorList; iLawfulFunctorMaybe; iLawfulFunctorTuple₂;
         iLawfulFunctorTuple₃; identity; isLawFulFunctorIO;
         module IsLawfulFunctor)
open import Haskell.Law.Int public
  using (int64-injective)
open import Haskell.Law.Integer public
  using (neg-injective; pos-injective)
open import Haskell.Law.List public
  using (++-[]; ++-assoc; ++-cancel-left; ++-cancel-right; ++-conical-left;
         ++-conical-right; ++-identity-left-unique; ++-identity-right-unique;
         ++-∷-assoc; []-++; []≠∷; concatMap-++-distr; foldr-cong; foldr-fusion;
         foldr-universal; lengthMap; lengthNat-++; map-++; map-<*>-recomp;
         map-concatMap; map-id; map-∘; ∷-++-assoc; ∷-injective-left;
         ∷-injective-right; ∷-not-identity)
open import Haskell.Law.Maybe public
  using (Just-injective)
open import Haskell.Law.Monad public
  using (IsLawfulMonad; PreLawfulMonad; applicative; associativity; cong-monad;
         def-<*>->>=; def->>->>=; def-fmap->>=; def-pure-return;
         iIsLawfulMonadEither; iIsLawfulMonadIO; iIsLawfulMonadList;
         iIsLawfulMonadMaybe; iLawfulMonadFun; iLawfulMonadTuple₂;
         iLawfulMonadTuple₃; iPreLawfulMonadEither; iPreLawfulMonadIO;
         iPreLawfulMonadList; iPreLawfulMonadMaybe; leftIdentity; monad;
         rightIdentity; module IsLawfulMonad; module PreLawfulMonad)
open import Haskell.Law.Monoid public
  using (IsLawfulMonoid; IsLawfulSemigroup; associativity; concatenation;
         iLawfulMonoidFun; iLawfulMonoidList; iLawfulMonoidMaybe;
         iLawfulMonoidTuple₂; iLawfulMonoidTuple₃; iLawfulMonoidUnit;
         iLawfulSemigroupEither; iLawfulSemigroupFun; iLawfulSemigroupList;
         iLawfulSemigroupMaybe; iLawfulSemigroupTuple₂; iLawfulSemigroupTuple₃;
         iLawfulSemigroupUnit; leftIdentity; rightIdentity; super;
         module IsLawfulMonoid; module IsLawfulSemigroup)
open import Haskell.Law.Nat public
  using (_≤_; suc-injective; s≤s; x+[y-x]≡y; x≤x+1; y-x≤y; z≤n; ≤-antisym;
         ≤-refl; ≤-trans; module _≤_)
open import Haskell.Law.Ord public
  using (IsLawfulOrd; antisymmetry; antisymmetryMaybe; compMaybe; comparability;
         compareEq; compareEqMaybe; compareGt; compareGtMaybe; compareLt;
         compareLtMaybe; eq2gte; eq2lte; eq2ngt; eq2nlt; gt2gte; gte2GtEq;
         gte2nLT; gte2nlt; iLawfulOrdBool; iLawfulOrdChar; iLawfulOrdEither;
         iLawfulOrdInt; iLawfulOrdInteger; iLawfulOrdList; iLawfulOrdMaybe;
         iLawfulOrdNat; iLawfulOrdOrdering; iLawfulOrdTuple₂; iLawfulOrdTuple₃;
         iLawfulOrdUnit; iLawfulOrdWord; lt2LteNeq; lt2LteNeqMaybe; lt2gt;
         lt2gtMaybe; lt2lte; lte2LtEq; lte2gte; lte2gteMaybe; lte2nGT; lte2ngt;
         max2if; max2ifMaybe; min2if; min2ifMaybe; reflMaybe; reflexivity;
         super; transMaybe; transitivity; module IsLawfulOrd)
