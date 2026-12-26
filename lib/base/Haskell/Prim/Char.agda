module Haskell.Prim.Char where

open import Agda.Builtin.Char using (Char; primCharToNat)

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Int using (Int; int64; IsNonNegativeInt; intToNat)

-- | Trusted primitive corresponding to Haskell's 'fromEnum' on 'Char'.
-- The Agda implementation uses the builtin 'primCharToNat' together with
-- the 'Int' representation so that it reduces on closed characters.
primCharToInt : Char → Int
primCharToInt c = int64 (n2w (primCharToNat c))

postulate
  -- Character codes are non-negative, so converting one to an 'Int' yields
  -- a non-negative 'Int'.
  primCharToInt-nonnegative : ∀ c → IsNonNegativeInt (primCharToInt c)

-- | Convert a 'Char' to its code point as a 'Nat'.
-- This is composed of two primitives so that each maps directly to a single
-- Haskell function: 'fromEnum' and 'fromIntegral'.
c2n : Char → Nat
c2n c = intToNat (primCharToInt c) ⦃ primCharToInt-nonnegative c ⦄
{-# COMPILE AGDA2HS c2n inline #-}

postulate
  -- The round-trip through 'Word64' is the identity on character codes
  -- (which are bounded by 0x10FFFF). This is used to transfer the builtin
  -- injectivity property of 'primCharToNat' to 'c2n'.
  c2n-correct : ∀ c → c2n c ≡ primCharToNat c
