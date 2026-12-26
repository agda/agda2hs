module Haskell.Prim.Char where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Int using (2⁶³; Int; int64; unsafeIntToNat)

import Agda.Builtin.Char
open Agda.Builtin.Char using (Char; primCharToNat)

-- | Trusted primitive corresponding to Haskell's 'fromEnum' on 'Char'.
-- The Agda implementation uses the builtin 'primCharToNat' together with
-- the 'Int' representation so that it reduces on closed characters.
primCharToInt : Char → Int
primCharToInt c = int64 (n2w (primCharToNat c))

postulate
  -- Character codes are bounded (they are at most 0x10FFFF, hence below 2⁶³).
  primCharToNat-bounded : ∀ c → IsTrue (ltNat (primCharToNat c) 2⁶³)

-- | Convert a 'Char' to its code point as a 'Nat'.
-- This is composed of two primitives so that each maps directly to a single
-- Haskell function: 'fromEnum' and 'fromIntegral'.
c2n : Char → Nat
c2n c = unsafeIntToNat (primCharToInt c)
{-# COMPILE AGDA2HS c2n inline #-}
