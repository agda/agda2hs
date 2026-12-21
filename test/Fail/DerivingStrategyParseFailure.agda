module DerivingStrategyParseFailure where

open import Haskell.Prim using (Type)

record Example : Type where
{-# COMPILE AGDA2HS Example deriving newtype !& #-}
