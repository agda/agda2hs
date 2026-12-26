module Haskell.Prelude.Function where

open import Agda.Primitive renaming (Set to Type)

id : ∀ {@0 ℓ} {a : Type ℓ} → a → a
id x = x

infixr 9 _∘_
_∘_ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {@0 a : Type ℓ₁} {@0 b : Type ℓ₂} {@0 c : Type ℓ₃}
    → (b → c) → (a → b) → a → c
(f ∘ g) x = f (g x)

flip : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
     → (a → b → c) → b → a → c
flip f x y = f y x

const : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂} → a → b → a
const x _ = x

infixr 0 _$_
_$_ : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂} → (a → b) → a → b
f $ x = f x

it : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ a ⦄ → a
it ⦃ x ⦄ = x
