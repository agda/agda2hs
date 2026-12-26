
module Haskell.Prelude.Word where

open import Haskell.Prim

import Haskell.Prelude.Primitive
open import Haskell.Prelude.Integer

import Agda.Builtin.Word renaming (Word64 to Word)
open Agda.Builtin.Word public using (Word)


--------------------------------------------------
-- Literals

2⁶⁴ : Nat
2⁶⁴ = 18446744073709551616
{-# COMPILE AGDA2HS 2⁶⁴ inline #-}

instance
  iNumberWord : Number Word
  iNumberWord .Number.Constraint n = IsTrue (ltNat n 2⁶⁴)
  iNumberWord .fromNat n = n2w n


--------------------------------------------------
-- Arithmetic

negateWord : Word → Word
negateWord a = n2w (monusNat 2⁶⁴ (w2n a))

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

integerToWord : Integer → Word
integerToWord x =
  if integerLt x 0
  then negateWord (n2w (integerAbsToNat x))
  else n2w (integerAbsToNat x)

wordToInteger : Word → Integer
wordToInteger n = integerFromNat (w2n n)
{-# COMPILE AGDA2HS wordToInteger to Haskell.Prelude.Primitive.toInteger #-}
{-# COMPILE AGDA2HS integerToWord to Haskell.Prelude.Primitive.fromIntegral #-}
