module PreludeHidingAsOpen where

open import Haskell.Prelude as P hiding (const)

foo : Nat → Nat
foo = id
{-# COMPILE AGDA2HS foo #-}
