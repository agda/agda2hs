
module Haskell.Prelude.Either where

open import Haskell.Prim
open import Haskell.Prelude.Bool

--------------------------------------------------
-- Either

data Either {@0 ℓ₁ ℓ₂} (a : Type ℓ₁) (b : Type ℓ₂) : Type (ℓ₁ ⊔ ℓ₂) where
  Left  : a → Either a b
  Right : b → Either a b

either : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
       → (a → c) → (b → c) → Either a b → c
either f g (Left  x) = f x
either f g (Right y) = g y

testBool : (b : Bool) → Either (IsFalse b) (IsTrue b)
testBool False = Left  itsFalse
testBool True  = Right itsTrue
