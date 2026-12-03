module ImportRenaming where

open import Haskell.Prelude
open import Importee renaming (foo to bar)

baz : Int
baz = bar
{-# COMPILE AGDA2HS baz #-}
