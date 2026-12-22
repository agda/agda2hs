module PreludeUsingAsImport where

import Haskell.Prelude as P using (id; Nat)

foo : P.Nat → P.Nat
foo = P.id
{-# COMPILE AGDA2HS foo #-}
