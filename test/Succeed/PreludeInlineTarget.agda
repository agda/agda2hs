module PreludeInlineTarget where

open import Haskell.Prim

inlineId : a → a
inlineId = id
{-# COMPILE AGDA2HS inlineId inline #-}
