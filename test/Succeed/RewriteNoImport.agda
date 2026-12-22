module RewriteNoImport where

open import Haskell.Prelude using (Int)
open import RewriteNoImportTarget using (foo)

test : Int → Int
test x = foo x
{-# COMPILE AGDA2HS test #-}
