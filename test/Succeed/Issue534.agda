module Issue534 where

open import Haskell.Prelude
open import Haskell.Prim
open import Haskell.Control.Applicative

test : Maybe Int
test = empty <|> Just 1

{-# COMPILE AGDA2HS test #-}
