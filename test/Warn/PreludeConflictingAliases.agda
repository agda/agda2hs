module PreludeConflictingAliases where

import Haskell.Prelude as P using (id; Nat)
import Haskell.Prelude as Q using (id; Nat)

foo : P.Nat → P.Nat
foo = P.id
{-# COMPILE AGDA2HS foo #-}
