module Haskell.Prelude.Semigroup where

open import Haskell.Prim

open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Either
open import Haskell.Prelude.Tuple


--------------------------------------------------------------------------------
-- Semigroup

-- ** base
record Semigroup {@0 ℓ} (a : Type ℓ) : Type ℓ where
  infixr 6 _<>_
  field _<>_ : a → a → a

-- ** export
open Semigroup ⦃...⦄ public
{-# COMPILE AGDA2HS Semigroup existing-class #-}

-- ** instances
module Instances where
  instance
    iSemigroupList : ∀ {@0 ℓ} {a : Type ℓ} → Semigroup (List a)
    iSemigroupList ._<>_ = _++_

    iSemigroupMaybe : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Semigroup a ⦄ → Semigroup (Maybe a)
    iSemigroupMaybe ._<>_          Nothing m = m
    iSemigroupMaybe ._<>_ m        Nothing   = m
    iSemigroupMaybe ._<>_ (Just x) (Just y)  = Just (x <> y)

    iSemigroupEither : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                     → Semigroup {ℓ₁ ⊔ ℓ₂} (Either {ℓ₁} {ℓ₂} a b)
    iSemigroupEither ._<>_ (Left _) e = e
    iSemigroupEither ._<>_ e        _ = e

    iSemigroupFun : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                  → ⦃ Semigroup {ℓ₂} b ⦄ → Semigroup {ℓ₁ ⊔ ℓ₂} (a → b)
    iSemigroupFun ._<>_ f g x = f x <> g x

    iSemigroupUnit : Semigroup ⊤
    iSemigroupUnit ._<>_ _ _ = tt

    iSemigroupTuple₂ : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                     → ⦃ Semigroup {ℓ₁} a ⦄ → ⦃ Semigroup {ℓ₂} b ⦄
                     → Semigroup {ℓ₁ ⊔ ℓ₂} (_×_ {ℓ₁} {ℓ₂} a b)
    iSemigroupTuple₂ ._<>_ (x₁ , y₁) (x₂ , y₂) = x₁ <> x₂ , y₁ <> y₂

    iSemigroupTuple₃ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
                     → ⦃ Semigroup {ℓ₁} a ⦄ → ⦃ Semigroup {ℓ₂} b ⦄ → ⦃ Semigroup {ℓ₃} c ⦄
                     → Semigroup {ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃} (_×_×_ {ℓ₁} {ℓ₂} {ℓ₃} a b c)
    iSemigroupTuple₃ ._<>_ (x₁ , y₁ , z₁) (x₂ , y₂ , z₂) = x₁ <> x₂ , y₁ <> y₂ , z₁ <> z₂

open Instances public
