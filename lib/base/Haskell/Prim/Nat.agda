module Haskell.Prim.Nat where

open import Haskell.Prim

suc-injective : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
suc-injective refl = refl
