module Issue534ImportedInstance where

open import Haskell.Prelude
open import Issue534ImportedInstanceImportee

test : My
test = method
{-# COMPILE AGDA2HS test #-}
