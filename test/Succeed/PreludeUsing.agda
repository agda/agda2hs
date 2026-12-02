module PreludeUsing where

open import Haskell.Prelude

foo : Nat → Nat
foo = id
{-# COMPILE AGDA2HS foo #-}
