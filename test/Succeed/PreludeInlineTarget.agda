module PreludeInlineTarget where

open import Haskell.Prelude

inlineId : a → a
inlineId = id
{-# COMPILE AGDA2HS inlineId inline #-}
