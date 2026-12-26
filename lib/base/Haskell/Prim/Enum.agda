module Haskell.Prim.Enum where

open import Haskell.Prim
open import Haskell.Prim using (errorEnumBounds) public
open import Haskell.Prim.Eq hiding (_==_)
open import Haskell.Prim.Bounded
open import Haskell.Prim.Bool
open import Haskell.Prim.Int
open import Haskell.Prim.Maybe


--------------------------------------------------------------------------------
-- Int helpers used in Enum constraints

infix 4 _<=_ _==_

_<=_ : Int → Int → Bool
x <= y = ltInt x y || eqInt x y
{-# COMPILE AGDA2HS _<=_ inline #-}

_==_ : Int → Int → Bool
x == y = eqInt x y
{-# COMPILE AGDA2HS _==_ inline #-}


--------------------------------------------------------------------------------
-- Enum
--    Assumptions: unbounded enums have no constraints on their
--    operations and bounded enums should work on all values between
--    minBound and maxBound. Unbounded enums do not support enumFrom
--    and enumFromThen (since they return infinite lists).

@0 IfBoundedBelow : ∀ {@0 ℓ} {a : Type ℓ} → Maybe (BoundedBelow a) → (⦃ BoundedBelow a ⦄ → Type) → Type
IfBoundedBelow Nothing  k = ⊤
IfBoundedBelow (Just i) k = k ⦃ i ⦄

@0 IfBoundedAbove : ∀ {@0 ℓ} {a : Type ℓ} → Maybe (BoundedAbove a) → (⦃ BoundedAbove a ⦄ → Type) → Type
IfBoundedAbove Nothing  k = ⊤
IfBoundedAbove (Just i) k = k ⦃ i ⦄

record Enum {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  field
    BoundedBelowEnum : Maybe (BoundedBelow a)
    BoundedAboveEnum : Maybe (BoundedAbove a)
    fromEnum         : a → Int

  private
    @0 IsBoundedBelow : Type
    IsBoundedBelow = maybe ⊥ (λ _ → ⊤) BoundedBelowEnum

    @0 IsBoundedAbove : Type
    IsBoundedAbove = maybe ⊥ (λ _ → ⊤) BoundedAboveEnum

    @0 TrueIfLB : (⦃ BoundedBelow a ⦄ → Bool) → Type
    TrueIfLB C = IfBoundedBelow BoundedBelowEnum (IsTrue C)

    @0 TrueIfUB : (⦃ BoundedAbove a ⦄ → Bool) → Type
    TrueIfUB C = IfBoundedAbove BoundedAboveEnum (IsTrue C)

    @0 FalseIfLB : (⦃ BoundedBelow a ⦄ → Bool) → Type
    FalseIfLB C = IfBoundedBelow BoundedBelowEnum (IsFalse C)

    @0 FalseIfUB : (⦃ BoundedAbove a ⦄ → Bool) → Type
    FalseIfUB C = IfBoundedAbove BoundedAboveEnum (IsFalse C)

    minInt : ⦃ BoundedBelow a ⦄ → Int
    minInt ⦃ _ ⦄ = fromEnum minBound

    maxInt : ⦃ BoundedAbove a ⦄ → Int
    maxInt ⦃ _ ⦄ = fromEnum maxBound

  field
    toEnum : (n : Int) → @0 ⦃ TrueIfLB (minInt <= n) ⦄ → @0 ⦃ TrueIfUB (n <= maxInt) ⦄ → a
    succ   : (x : a) → @0 ⦃ FalseIfUB (fromEnum x == maxInt) ⦄ → a
    pred   : (x : a) → @0 ⦃ FalseIfLB (fromEnum x == minInt) ⦄ → a

    enumFrom       : @0 ⦃ IsBoundedAbove ⦄ → a → List a
    enumFromTo     : a → a → List a
    -- In the Prelude Enum instances `enumFromThenTo x x y` gives the
    -- infinite list of `x`s. The constraint is a little bit stronger than it needs to be,
    -- since it rules out different x and x₁ that maps to the same Int, but this saves us
    -- requiring an Eq instance for `a`, and it's not a terrible limitation to not be able to
    -- write [0, 2^64 .. 2^66].
    enumFromThenTo : (x x₁ : a) → @0 ⦃ IsFalse (fromEnum x == fromEnum x₁) ⦄ → a → List a
    enumFromThen   : @0 ⦃ IsBoundedBelow ⦄ → @0 ⦃ IsBoundedAbove ⦄ → (x x₁ : a) → @0 ⦃ IsFalse (fromEnum x == fromEnum x₁) ⦄ → List a

open Enum ⦃...⦄ public

{-# COMPILE AGDA2HS Enum existing-class #-}
