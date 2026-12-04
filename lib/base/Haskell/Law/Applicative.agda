module Haskell.Law.Applicative where

open import Haskell.Law.Applicative.Def public
  using (IsLawfulApplicative; composition; functor; homomorphism;
         iLawfulApplicativeFun; iLawfulApplicativeTuple₂;
         iLawfulApplicativeTuple₃; identity; interchange; super;
         module IsLawfulApplicative)
open import Haskell.Law.Applicative.Either public
  using (iLawfulApplicativeEither)
open import Haskell.Law.Applicative.IO public
  using (iLawfulApplicativeIO)
open import Haskell.Law.Applicative.List public
  using (iLawfulApplicativeList)
open import Haskell.Law.Applicative.Maybe public
  using (iLawfulApplicativeMaybe)
