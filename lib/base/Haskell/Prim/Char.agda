module Haskell.Prim.Char where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Int using (2⁶³; Int; wordToInt)
open import Haskell.Prim.String

open import Agda.Builtin.Char

-- | Trusted primitive corresponding to Haskell's 'fromEnum' on 'Char'.
-- The Agda implementation uses the builtin 'primCharToNat' together with
-- the 'Int' representation so that it reduces on closed characters.
primCharToInt : Char → Int
primCharToInt c = wordToInt (n2w (primCharToNat c))

postulate
  -- Character codes are bounded (they are at most 0x10FFFF, hence below 2⁶³).
  primCharToNat-bounded : ∀ c → IsTrue (ltNat (primCharToNat c) 2⁶³)

showChar : Char → String
showChar = primStringToList ∘ primShowChar
