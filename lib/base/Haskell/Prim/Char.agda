module Haskell.Prim.Char where

open import Haskell.Prim

eqChar : Char → Char → Bool
eqChar a b = eqNat (c2n a) (c2n b)
