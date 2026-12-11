module Haskell.Law.Monoid where

open import Haskell.Law.Semigroup.Def public
  using (IsLawfulSemigroup; associativity; iLawfulSemigroupFun;
         iLawfulSemigroupTuple₂; iLawfulSemigroupTuple₃; iLawfulSemigroupUnit;
         module IsLawfulSemigroup)
open import Haskell.Law.Semigroup.Either public
  using (iLawfulSemigroupEither)
open import Haskell.Law.Semigroup.List public
  using (iLawfulSemigroupList)
open import Haskell.Law.Semigroup.Maybe public
  using (iLawfulSemigroupMaybe)

open import Haskell.Law.Monoid.Def public
  using (IsLawfulMonoid; concatenation; iLawfulMonoidFun; iLawfulMonoidTuple₂;
         iLawfulMonoidTuple₃; iLawfulMonoidUnit; leftIdentity; rightIdentity;
         super; module IsLawfulMonoid)
open import Haskell.Law.Monoid.List public
  using (iLawfulMonoidList)
open import Haskell.Law.Monoid.Maybe public
  using (iLawfulMonoidMaybe)
