module RewriteNoImportTarget where

open import Haskell.Prelude

foo : Int → Int
foo x = x
{-# COMPILE AGDA2HS foo #-}
