module Issue534 where

open import Haskell.Prelude
open import Haskell.Prim
open import Haskell.Prim.Alternative

test : Maybe Int
test = empty <|> Just 1

{-# COMPILE AGDA2HS test #-}
