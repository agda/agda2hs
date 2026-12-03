module PreludeHidingNonPrelude where

-- Hiding a name that compiles to a module other than the Haskell Prelude
-- (Nat compiles to Natural from Numeric.Natural) must not end up in the
-- Prelude hiding list.
open import Haskell.Prelude hiding (Nat)

foo : Int → Int
foo = id
{-# COMPILE AGDA2HS foo #-}
