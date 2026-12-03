module Issue356 where

open import Haskell.Prelude hiding (const)

const : Nat → Nat → Nat
const n _ = n
{-# COMPILE AGDA2HS const #-}

testConst : Nat
testConst = const 42 0
{-# COMPILE AGDA2HS testConst #-}
