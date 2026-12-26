module Haskell.Prim.Eq where

open import Haskell.Prim
open import Haskell.Prim.Bool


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
