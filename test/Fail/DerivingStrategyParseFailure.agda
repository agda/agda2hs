module DerivingStrategyParseFailure where

open import Haskell.Prelude using (Type)

record Example : Type where
{-# COMPILE AGDA2HS Example deriving newtype !& #-}
