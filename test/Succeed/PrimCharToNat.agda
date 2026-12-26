module PrimCharToNat where

open import Haskell.Prim.Char using (c2n)

open import Haskell.Prelude

charToNat : Char → Nat
charToNat c = c2n c
{-# COMPILE AGDA2HS charToNat #-}
