module PreludeUsingRenamed where

open import Haskell.Prelude using (myId; Nat) renaming (id to myId)

foo : Nat → Nat
foo = myId
{-# COMPILE AGDA2HS foo #-}
