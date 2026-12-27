
module Haskell.Prim.Bounded where

open import Haskell.Prim
open import Haskell.Prim.Eq
open import Haskell.Prim.Ord
open import Haskell.Prim.Int
open import Haskell.Prim.Maybe
open import Haskell.Prim.Tuple
open import Haskell.Prim.Word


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
