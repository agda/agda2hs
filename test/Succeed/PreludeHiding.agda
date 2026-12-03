module PreludeHiding where

open import Haskell.Prelude hiding (Show; _<_)

foo : Nat → Nat
foo = id
{-# COMPILE AGDA2HS foo #-}
