module PreludeUsingAgda where

open import Haskell.Prelude using (id; Nat)

foo : Nat → Nat
foo = id
{-# COMPILE AGDA2HS foo #-}
