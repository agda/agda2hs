module Haskell.Prelude.Num where

open import Haskell.Prim.Num public

module Instances where
  open import Haskell.Prelude.Double using (iNumDouble) public
  open import Haskell.Prelude.Int using (iNumInt) public
  open import Haskell.Prelude.Integer using (iNumInteger) public
  open import Haskell.Prelude.Word using (iNumWord) public
open Instances public
