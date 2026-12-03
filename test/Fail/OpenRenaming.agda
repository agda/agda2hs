module OpenRenaming where

open import Haskell.Prelude
import Importee
open Importee renaming (foo to bar)

baz : Int
baz = bar
{-# COMPILE AGDA2HS baz #-}
