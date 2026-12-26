module PreludeInlineUseImplicit where

open import Haskell.Prelude.Int
open import PreludeInlineTarget

useId : Int → Int
useId = inlineId
{-# COMPILE AGDA2HS useId #-}
