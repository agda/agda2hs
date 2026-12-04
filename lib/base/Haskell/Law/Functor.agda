module Haskell.Law.Functor where

open import Haskell.Law.Functor.Def public
  using (IsLawfulFunctor; composition; iLawfulFunctorFun; iLawfulFunctorTuple₂;
         iLawfulFunctorTuple₃; identity; module IsLawfulFunctor)
open import Haskell.Law.Functor.Either public
  using (iLawfulFunctorEither)
open import Haskell.Law.Functor.IO public
  using (isLawFulFunctorIO)
open import Haskell.Law.Functor.List public
  using (iLawfulFunctorList)
open import Haskell.Law.Functor.Maybe public
  using (iLawfulFunctorMaybe)
