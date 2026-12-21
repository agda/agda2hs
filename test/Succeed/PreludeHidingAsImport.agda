module PreludeHidingAsImport where

import Haskell.Prelude as P hiding (const)

const : P.Nat → P.Nat → P.Nat
const x _ = x
{-# COMPILE AGDA2HS const #-}

foo : P.Nat → P.Nat
foo = P.id
{-# COMPILE AGDA2HS foo #-}
