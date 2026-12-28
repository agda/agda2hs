{-# OPTIONS --sized-types #-}

module Haskell.Prim.Delay where

open import Agda.Builtin.Size public

open import Haskell.Prim
open import Haskell.Prim.Thunk

private variable
  x y z : a
  @0 i : Size

data Delay (a : Type) (@0 i : Size) : Type where
  now : a → Delay a i
  later : Thunk (Delay a) i → Delay a i

data HasResult (x : a) : Delay a i → Type where
  instance
    now   : HasResult x (now x)
    later : ⦃ HasResult x (y .force) ⦄ → HasResult x (later y)

runDelay : {@0 x : a} (y : Delay a ∞) → @0 HasResult x y → a
runDelay (now x) now = x
runDelay (later y) (later ⦃ p ⦄) = runDelay (y .force) p
