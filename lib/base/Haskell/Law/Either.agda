module Haskell.Law.Either where

open import Haskell.Prim

open import Haskell.Prelude.Either

open import Haskell.Law.Def

Left-injective : Injective (Left {a = a}{b = b})
Left-injective refl = refl

Right-injective : Injective (Right {a = a}{b = b})
Right-injective refl = refl
