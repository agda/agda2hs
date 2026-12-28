module Haskell.Prelude.Char where

open import Haskell.Prim
open import Haskell.Prim.Eq
open import Haskell.Prim.Natural

open import Haskell.Prelude.Int

open import Haskell.Prim.Char public

-- | Convert a 'Char' to its code point as a 'Nat'.
-- This is composed of two primitives so that each maps directly to a single
-- Haskell function: 'fromEnum' and 'fromIntegral'.
c2n : Char → Nat
c2n c = unsafeIntToNat (primCharToInt c)
{-# COMPILE AGDA2HS c2n inline #-}

eqChar : Char → Char → Bool
eqChar a b = eqNat (c2n a) (c2n b)

lessThanChar : Char → Char → Bool
lessThanChar x y = ltNat (c2n x) (c2n y)
