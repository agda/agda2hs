
module Haskell.Prim.Bounded where

open import Haskell.Prim

open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Int
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Word


-- Numeric constants rather than projection of 'BoundedBelow'/'BoundedAbove',
-- so they can be inlined into copied definitions without triggering the
-- record-projection export check.
minBoundInt : Int
minBoundInt = -9223372036854775808
{-# COMPILE AGDA2HS minBoundInt inline #-}

maxBoundInt : Int
maxBoundInt = 9223372036854775807
{-# COMPILE AGDA2HS maxBoundInt inline #-}

minBoundWord : Word
minBoundWord = 0
{-# COMPILE AGDA2HS minBoundWord inline #-}

maxBoundWord : Word
maxBoundWord = 18446744073709551615
{-# COMPILE AGDA2HS maxBoundWord inline #-}


--------------------------------------------------------------------------------
-- Bounded

record BoundedBelow {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    minBound : a

record BoundedAbove {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    maxBound : a

record Bounded {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    overlap ⦃ below ⦄ : BoundedBelow a
    overlap ⦃ above ⦄ : BoundedAbove a

{-# COMPILE AGDA2HS Bounded existing-class #-}

open BoundedBelow ⦃...⦄ public
open BoundedAbove ⦃...⦄ public

module Instances where
  instance
    iBounded : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ BoundedBelow a ⦄ → ⦃ BoundedAbove a ⦄ → Bounded a
    iBounded .Bounded.below = it
    iBounded .Bounded.above = it

  instance
    iBoundedBelowNat : BoundedBelow Nat
    iBoundedBelowNat .minBound = 0

    iBoundedBelowWord : BoundedBelow Word
    iBoundedBelowWord .minBound = minBoundWord
    iBoundedAboveWord : BoundedAbove Word
    iBoundedAboveWord .maxBound = maxBoundWord

    iBoundedBelowInt : BoundedBelow Int
    iBoundedBelowInt .minBound = minBoundInt
    iBoundedAboveInt : BoundedAbove Int
    iBoundedAboveInt .maxBound = maxBoundInt

    iBoundedBelowBool : BoundedBelow Bool
    iBoundedBelowBool .minBound = False
    iBoundedAboveBool : BoundedAbove Bool
    iBoundedAboveBool .maxBound = True

    iBoundedBelowChar : BoundedBelow Char
    iBoundedBelowChar .minBound = '\0'
    iBoundedAboveChar : BoundedAbove Char
    iBoundedAboveChar .maxBound = '\1114111'

    iBoundedBelowUnit : BoundedBelow ⊤
    iBoundedBelowUnit .minBound = tt

    iBoundedAboveUnit : BoundedAbove ⊤
    iBoundedAboveUnit .maxBound = tt

    iBoundedBelowTuple₂ : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                        → ⦃ BoundedBelow {ℓ₁} a ⦄ → ⦃ BoundedBelow {ℓ₂} b ⦄
                        → BoundedBelow {ℓ₁ ⊔ ℓ₂} (_×_ {ℓ₁} {ℓ₂} a b)
    iBoundedBelowTuple₂ .minBound = minBound , minBound
    iBoundedAboveTuple₂ : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                        → ⦃ BoundedAbove {ℓ₁} a ⦄ → ⦃ BoundedAbove {ℓ₂} b ⦄
                        → BoundedAbove {ℓ₁ ⊔ ℓ₂} (_×_ {ℓ₁} {ℓ₂} a b)
    iBoundedAboveTuple₂ .maxBound = maxBound , maxBound

    iBoundedBelowTuple₃ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
                        → ⦃ BoundedBelow {ℓ₁} a ⦄ → ⦃ BoundedBelow {ℓ₂} b ⦄ → ⦃ BoundedBelow {ℓ₃} c ⦄
                        → BoundedBelow {ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃} (_×_×_ {ℓ₁} {ℓ₂} {ℓ₃} a b c)
    iBoundedBelowTuple₃ .minBound = minBound , minBound , minBound
    iBoundedAboveTuple₃ : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
                        → ⦃ BoundedAbove {ℓ₁} a ⦄ → ⦃ BoundedAbove {ℓ₂} b ⦄ → ⦃ BoundedAbove {ℓ₃} c ⦄
                        → BoundedAbove {ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃} (_×_×_ {ℓ₁} {ℓ₂} {ℓ₃} a b c)
    iBoundedAboveTuple₃ .maxBound = maxBound , maxBound , maxBound

    iBoundedBelowOrdering : BoundedBelow Ordering
    iBoundedBelowOrdering .minBound = LT
    iBoundedAboveOrdering : BoundedAbove Ordering
    iBoundedAboveOrdering .maxBound = GT

open Instances public

-- Sanity checks

private
  _ : addWord maxBound 1 ≡ minBound
  _ = refl

  _ : addInt maxBound 1 ≡ minBound
  _ = refl
