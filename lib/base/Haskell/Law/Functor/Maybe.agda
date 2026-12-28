module Haskell.Law.Functor.Maybe where

open import Haskell.Prim

open import Haskell.Prelude.Functor
open import Haskell.Prelude.Maybe

open import Haskell.Law.Functor.Def

instance
  iLawfulFunctorMaybe : IsLawfulFunctor Maybe
  iLawfulFunctorMaybe .identity = λ { Nothing → refl; (Just _) → refl }

  iLawfulFunctorMaybe .composition = λ { Nothing _ _ → refl; (Just _) _ _ → refl }
