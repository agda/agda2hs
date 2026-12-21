module PreludeUsingQualified where

import Haskell.Prelude using (id; Nat)

foo : Haskell.Prelude.Nat → Haskell.Prelude.Nat
foo = Haskell.Prelude.id
{-# COMPILE AGDA2HS foo #-}
