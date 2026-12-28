module Haskell.Prim.Semigroup where

open import Haskell.Prim
open import Haskell.Prim.List
open import Haskell.Prim.Maybe
open import Haskell.Prim.Either
open import Haskell.Prim.Tuple


--------------------------------------------------------------------------------
-- Semigroup

-- ** base
record Semigroup {@0 ℓ} (a : Type ℓ) : Type ℓ where
  infixr 6 _<>_
  field _<>_ : a → a → a

-- ** export
open Semigroup ⦃...⦄ public
{-# COMPILE AGDA2HS Semigroup existing-class #-}
