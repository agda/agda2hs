
module Haskell.Prelude.Eq where

open import Haskell.Prim
open import Haskell.Prim.Double

open import Haskell.Prelude.Bool
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Int
open import Haskell.Prelude.Word
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Either

open import Haskell.Data.Char


--------------------------------------------------------------------------------
-- Eq

record Eq {@0 ℓ} (a : Type ℓ) : Type ℓ where
  infix 4 _==_
  field
    _==_ : a → a → Bool

open Eq ⦃...⦄ public

{-# COMPILE AGDA2HS Eq existing-class #-}

_/=_ : ∀ {@0 ℓ} {a : Type ℓ} → {{Eq a}} → a → a → Bool
x /= y = not (x == y)

infix 4 _/=_

module Instances where
  instance
    iEqNat : Eq Nat
    iEqNat ._==_ = eqNat

    iEqInteger : Eq Integer
    iEqInteger ._==_ = eqInteger

    iEqInt : Eq Int
    iEqInt ._==_ = eqInt

    iEqWord : Eq Word
    iEqWord ._==_ = eqWord

    iEqDouble : Eq Double
    iEqDouble ._==_ = primFloatEquality

    iEqBool : Eq Bool
    iEqBool ._==_ False False = True
    iEqBool ._==_ True  True  = True
    iEqBool ._==_ _     _     = False

    iEqChar : Eq Char
    iEqChar ._==_ = eqChar

    iEqUnit : Eq ⊤
    iEqUnit ._==_ _ _ = True

    iEqTuple₂ : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
              → ⦃ Eq {ℓ₁} a ⦄ → ⦃ Eq {ℓ₂} b ⦄
              → Eq {ℓ₁ ⊔ ℓ₂} (_×_ {ℓ₁} {ℓ₂} a b)
    iEqTuple₂ ._==_ (x₁ , y₁) (x₂ , y₂) = x₁ == x₂ && y₁ == y₂

    iEqTuple₃ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
              → ⦃ Eq {ℓ₁} a ⦄ → ⦃ Eq {ℓ₂} b ⦄ → ⦃ Eq {ℓ₃} c ⦄
              → Eq {ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃} (_×_×_ {ℓ₁} {ℓ₂} {ℓ₃} a b c)
    iEqTuple₃ ._==_ (x₁ , y₁ , z₁) (x₂ , y₂ , z₂) = x₁ == x₂ && y₁ == y₂ && z₁ == z₂

    iEqList : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → Eq (List a)
    iEqList {a = a} ._==_ = eqList
      where
        eqList : List a → List a → Bool
        eqList [] [] = True
        eqList (x ∷ xs) (y ∷ ys) = x == y && eqList xs ys
        eqList _ _ = False


    iEqMaybe : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → Eq (Maybe a)
    iEqMaybe ._==_ Nothing  Nothing  = True
    iEqMaybe ._==_ (Just x) (Just y) = x == y
    iEqMaybe ._==_ _        _        = False

    iEqEither : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
              → ⦃ Eq {ℓ₁} a ⦄ → ⦃ Eq {ℓ₂} b ⦄
              → Eq {ℓ₁ ⊔ ℓ₂} (Either {ℓ₁} {ℓ₂} a b)
    iEqEither ._==_ (Left  x) (Left  y) = x == y
    iEqEither ._==_ (Right x) (Right y) = x == y
    iEqEither ._==_ _        _          = False

open Instances public
