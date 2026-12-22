module PreludeUsingConstructors where

open import Haskell.Prelude using
  ( Bool; False; True
  ; Maybe; Just; Nothing
  ; Either; Left; Right
  ; Nat; if_then_else_
  )

isJust : Maybe Nat → Bool
isJust (Just _) = True
isJust Nothing = False
{-# COMPILE AGDA2HS isJust #-}

fromEither : Either Nat Bool → Nat
fromEither (Left n) = n
fromEither (Right b) = if b then 1 else 0
{-# COMPILE AGDA2HS fromEither #-}
