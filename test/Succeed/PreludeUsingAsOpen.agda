module PreludeUsingAsOpen where

open import Haskell.Prelude as P using (id; Nat)

foo : Nat → Nat
foo = id
{-# COMPILE AGDA2HS foo #-}
