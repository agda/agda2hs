module Haskell.Prim.Word where

open import Haskell.Prim
open import Haskell.Prelude.Integer

import Agda.Builtin.Word renaming (Word64 to Word)
open Agda.Builtin.Word public using (Word)


--------------------------------------------------
-- Literals

2⁶⁴ : Nat
2⁶⁴ = 18446744073709551616
{-# COMPILE AGDA2HS 2⁶⁴ inline #-}


--------------------------------------------------
-- Arithmetic

negateWord : Word → Word
negateWord a = n2w (monusNat 2⁶⁴ (w2n a))

integerToWord : Integer → Word
integerToWord x =
  if integerLt x 0
  then negateWord (n2w (integerAbsToNat x))
  else n2w (integerAbsToNat x)

wordToInteger : Word → Integer
wordToInteger n = integerFromNat (w2n n)
