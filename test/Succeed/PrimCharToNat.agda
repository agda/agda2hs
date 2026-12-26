module PrimCharToNat where

open import Haskell.Prelude
open import Haskell.Prim using (c2n)

charToNat : Char → Nat
charToNat c = c2n c
{-# COMPILE AGDA2HS charToNat #-}
