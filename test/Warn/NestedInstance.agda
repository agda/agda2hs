module NestedInstance where

open import Haskell.Prelude

data Pair : Type where
  MkPair : Int → Int → Pair

{-# COMPILE AGDA2HS Pair #-}

module Instances where
  instance
    iEqPair : Eq Pair
    iEqPair ._==_ = eqPair
      where
        eqPair : Pair → Pair → Bool
        eqPair (MkPair x _) (MkPair y _) = x == y
open Instances public
