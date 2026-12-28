module Haskell.Prim.Integer where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.String

-- Trusted primitive corresponding to Haskell's 'toInteger' from 'Nat'.
integerFromNat : Nat → Integer
integerFromNat n = pos n

-- Trusted primitive corresponding to Haskell's 'negate' on 'Integer'.
integerNegate : Integer → Integer
integerNegate (pos 0)       = integerFromNat 0
integerNegate (pos (suc n)) = negsuc n
integerNegate (negsuc n)    = integerFromNat (suc n)

--------------------------------------------------
-- Constraints

@0 IsNonNegativeInteger : Integer → Type
IsNonNegativeInteger (pos _)      = ⊤
IsNonNegativeInteger n@(negsuc _) =
  UnsatisfiedConstraint (primStringAppend (primShowInteger n) (" is negative"))

-- | Convert a non-negative integer to a natural number.
-- In compiled Haskell code this is rewritten to @fromInteger@.
integerToNat : (x : Integer) → @0 ⦃ IsNonNegativeInteger x ⦄ → Nat
integerToNat (pos n) = n
integerToNat (negsuc _) ⦃ () ⦄

--------------------------------------------------
-- Decomposition helpers
-- These helpers use constructor patterns in Agda, but are not copied into
-- conformance modules; agda2hs compiles references to them specially.

integerLt : Integer → Integer → Bool
integerLt (pos    n) (pos    m) = ltNat n m
integerLt (pos    n) (negsuc _) = False
integerLt (negsuc n) (pos    _) = True
integerLt (negsuc n) (negsuc m) = ltNat m n

integerEq : Integer → Integer → Bool
integerEq (pos n)    (pos m)    = eqNat n m
integerEq (negsuc n) (negsuc m) = eqNat n m
integerEq _          _          = False

@0 absIsNonNegative : (x : Integer) → IsNonNegativeInteger (if integerLt x (integerFromNat 0) then integerNegate x else x)
absIsNonNegative (pos _)    = tt
absIsNonNegative (negsuc _) = tt

integerAbsToNat : Integer → Nat
integerAbsToNat x = integerToNat (if integerLt x (integerFromNat 0) then integerNegate x else x) ⦃ absIsNonNegative x ⦄

showInteger : Integer → String
showInteger = primStringToList ∘ primShowInteger
