module PreludeInlineUseImplicit where

open import Haskell.Prelude
open import PreludeInlineTarget

useId : Int → Int
useId = inlineId
{-# COMPILE AGDA2HS useId #-}
