module Haskell.Law.Semigroup.List where

open import Haskell.Prim
open import Haskell.Prelude.List

open import Haskell.Prelude.Semigroup

open import Haskell.Law.Equality
open import Haskell.Law.List
open import Haskell.Law.Semigroup.Def

instance
  iLawfulSemigroupList : IsLawfulSemigroup (List a)
  iLawfulSemigroupList .associativity []       _  _  = refl
  iLawfulSemigroupList .associativity (x ∷ xs) ys zs
    rewrite sym (++-assoc xs ys zs)
    = refl
