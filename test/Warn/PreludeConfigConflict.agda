module PreludeConfigConflict where

open import Haskell.Prelude hiding (const)

const : Nat → Nat → Nat
const n _ = n
{-# COMPILE AGDA2HS const #-}
