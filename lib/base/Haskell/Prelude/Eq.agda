module Haskell.Prelude.Eq where

open import Haskell.Prim.Eq public
open import Haskell.Prim.Eq.Instances public
open import Haskell.Prelude.Integer using (iEqInteger) public

module Instances where
  open import Haskell.Prim.Eq.Instances public
  open import Haskell.Prelude.Integer using (iEqInteger) public
