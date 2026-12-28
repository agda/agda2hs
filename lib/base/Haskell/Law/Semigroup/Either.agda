module Haskell.Law.Semigroup.Either where

open import Haskell.Prim

open import Haskell.Prelude.Either
open import Haskell.Prelude.Semigroup

open import Haskell.Law.Equality
open import Haskell.Law.Semigroup.Def

instance
  iLawfulSemigroupEither : IsLawfulSemigroup (Either a b)
  iLawfulSemigroupEither .associativity  = λ { (Left _) _ _ → refl; (Right _) _ _ → refl }
