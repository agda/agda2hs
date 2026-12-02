module PreludeInlineUseImplicit where

open import Haskell.Prim.Int
open import PreludeInlineTarget

useId : Int → Int
useId = inlineId
{-# COMPILE AGDA2HS useId #-}
