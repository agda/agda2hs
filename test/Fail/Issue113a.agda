{-# OPTIONS --guardedness #-}

module Issue113a where

open import Haskell.Prelude using (Type)

record Loop : Type where
  coinductive
  field force : Loop
open Loop public

{-# COMPILE AGDA2HS Loop unboxed #-}

loop : Loop
loop = λ where .force → loop
{-# COMPILE AGDA2HS loop #-}
