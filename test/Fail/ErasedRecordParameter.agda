-- c.f. Issue #145, this is the record variant
module ErasedRecordParameter where

open import Haskell.Prelude using (Type)

record Ok (@0 a : Type) : Type where
  no-eta-equality
  constructor Thing
  field unThing : a
open Ok public
{-# COMPILE AGDA2HS Ok #-}
