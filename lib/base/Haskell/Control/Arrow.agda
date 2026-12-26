module Haskell.Control.Arrow where

open import Haskell.Prim

open import Haskell.Prelude.Tuple

first : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
      → (a → b) → a × c → b × c
first f (x , y) = f x , y

second : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
       → (a → b) → c × a → c × b
second f (x , y) = x , f y

_***_ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃ ℓ₄} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃} {d : Type ℓ₄}
      → (a → b) → (c → d) → a × c → b × d
(f *** g) (x , y) = f x , g y

{-# COMPILE AGDA2HS first existing #-}
{-# COMPILE AGDA2HS second existing #-}
{-# COMPILE AGDA2HS _***_ existing #-}
