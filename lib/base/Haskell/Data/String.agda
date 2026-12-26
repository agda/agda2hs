module Haskell.Data.String where

open import Haskell.Prim
open import Haskell.Data.Char
open import Haskell.Prelude.List
open import Haskell.Prelude.Foldable
open import Haskell.Data.Foldable

open import Haskell.Prim.String public
  using (String; iIsStringString)


cons : Char → List String → List String
cons c []       = (c ∷ []) ∷ []
cons c (s ∷ ss) = (c ∷ s) ∷ ss

-- | Split a string into words, keeping track of whether we are currently
-- inside a word. The boolean argument indicates whether the first string in
-- the result continues the current word.
wordsGo : Bool → String → List String
wordsGo inWord [] = if inWord then [] ∷ [] else []
wordsGo inWord (c ∷ s) =
  if isSpace c
  then if inWord then [] ∷ wordsGo False s else wordsGo False s
  else cons c (wordsGo True s)

lines : String → List String
lines []         = []
lines ('\n' ∷ s) = [] ∷ lines s
lines (c    ∷ s) = cons c (lines s)

words : String → List String
words = wordsGo False

unlines : List String → String
unlines = concatMap (_++ "\n")

unwords : List String → String
unwords [] = ""
unwords (w ∷ []) = w
unwords (w ∷ ws) = w ++ ' ' ∷ unwords ws
