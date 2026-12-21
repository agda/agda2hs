module Issue534MissingPragmaImportedInstance where

open import Haskell.Prelude
open import Issue534MissingPragmaImportee

test : My
test = method
{-# COMPILE AGDA2HS test #-}
