module PreludeUsingSubtract where

open import Haskell.Prelude using (Int; _+_; _-_; fromNat; Number)
open import Haskell.Prelude

-- Synthesized `subtract` from a right section of `_-_`.
subtractTest : Int → Int
subtractTest = _- (1 + 1)
{-# COMPILE AGDA2HS subtractTest #-}
