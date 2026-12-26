module Haskell.Data.Char where

open import Haskell.Prim
open import Haskell.Prelude.Char using (c2n)
open import Haskell.Prelude.Bool

import Agda.Builtin.Char
open Agda.Builtin.Char using (Char)

eqChar : Char → Char → Bool
eqChar a b = eqNat (c2n a) (c2n b)

isSpace : Char → Bool
isSpace c =
  eqNat (c2n c) 9 || eqNat (c2n c) 10 || eqNat (c2n c) 11 ||
  eqNat (c2n c) 12 || eqNat (c2n c) 13 || eqNat (c2n c) 32 ||
  eqNat (c2n c) 160 || eqNat (c2n c) 5760 ||
  eqNat (c2n c) 8192 || eqNat (c2n c) 8193 || eqNat (c2n c) 8194 ||
  eqNat (c2n c) 8195 || eqNat (c2n c) 8196 || eqNat (c2n c) 8197 ||
  eqNat (c2n c) 8198 || eqNat (c2n c) 8199 || eqNat (c2n c) 8200 ||
  eqNat (c2n c) 8201 || eqNat (c2n c) 8202 ||
  eqNat (c2n c) 8239 || eqNat (c2n c) 8287 || eqNat (c2n c) 12288

{-# COMPILE AGDA2HS isSpace existing #-}
