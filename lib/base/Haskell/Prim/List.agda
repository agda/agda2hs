module Haskell.Prim.List where

open import Haskell.Prim
open import Haskell.Prim.Natural

--------------------------------------------------
-- List

infixr 5 _++_
_++_ : ∀ {@0 ℓ} {a : Type ℓ} → List a → List a → List a
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ xs ++ ys

head : ∀ {@0 ℓ} {a : Type ℓ} → (xs : List a) → @0 ⦃ NonEmpty xs ⦄ → a
head (x ∷ _) = x

last : ∀ {@0 ℓ} {a : Type ℓ} → (xs : List a) → @0 ⦃ NonEmpty xs ⦄ → a
last (x ∷ [])         = x
last (_ ∷ (y ∷ ys))   = last (y ∷ ys)

tail : ∀ {@0 ℓ} {a : Type ℓ} → (xs : List a) → @0 ⦃ NonEmpty xs ⦄ → List a
tail (_ ∷ xs) = xs

init : ∀ {@0 ℓ} {a : Type ℓ} → (xs : List a) → @0 ⦃ NonEmpty xs ⦄ → List a
init (x ∷ [])         = []
init (x ∷ (y ∷ ys))   = x ∷ init (y ∷ ys)

map : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂} → (a → b) → List a → List b
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

concatMapList : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂} → (a → List b) → List a → List b
concatMapList f []       = []
concatMapList f (x ∷ xs) = f x ++ concatMapList f xs

lengthNat : ∀ {@0 ℓ} {a : Type ℓ} → List a → Nat
lengthNat []       = 0
lengthNat (_ ∷ xs) = addNat 1 (lengthNat xs)
