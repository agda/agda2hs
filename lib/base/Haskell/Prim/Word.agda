module Haskell.Prim.Word where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Integer

import Agda.Builtin.Word

Word = Word64

--------------------------------------------------
-- Literals

2⁶⁴ : Nat
2⁶⁴ = 18446744073709551616
{-# COMPILE AGDA2HS 2⁶⁴ inline #-}

maxWordNat : Nat
maxWordNat = monusNat 2⁶⁴ 1
{-# COMPILE AGDA2HS maxWordNat inline #-}

minBoundWord : Word
minBoundWord = n2w 0
{-# COMPILE AGDA2HS minBoundWord inline #-}

maxBoundWord : Word
maxBoundWord = n2w maxWordNat
{-# COMPILE AGDA2HS maxBoundWord inline #-}

postulate
  -- `n2w` is a right inverse of `w2n` on the range of `Word64`.
  w2n-n2w : ∀ n → IsTrue (ltNat n 2⁶⁴) → w2n (n2w n) ≡ n


--------------------------------------------------
-- Arithmetic

negateWord : Word → Word
negateWord a = n2w (monusNat 2⁶⁴ (w2n a))

integerToWord : Integer → Word
integerToWord x =
  if integerLt x (integerFromNat 0)
  then negateWord (n2w (integerAbsToNat x))
  else n2w (integerAbsToNat x)

wordToInteger : Word → Integer
wordToInteger n = integerFromNat (w2n n)

instance
  iNumberWord : Number Word
  iNumberWord .Number.Constraint n = IsTrue (ltNat n 2⁶⁴)
  iNumberWord .fromNat n = n2w n


--------------------------------------------------
-- Arithmetic

addWord : Word → Word → Word
addWord a b = n2w (addNat (w2n a) (w2n b))

subWord : Word → Word → Word
subWord a b = addWord a (negateWord b)

mulWord : Word → Word → Word
mulWord a b = n2w (mulNat (w2n a) (w2n b))

eqWord : Word → Word → Bool
eqWord a b = eqNat (w2n a) (w2n b)

ltWord : Word → Word → Bool
ltWord a b = ltNat (w2n a) (w2n b)

showWord : Word → List Char
showWord a = primStringToList (primShowNat (w2n a))
