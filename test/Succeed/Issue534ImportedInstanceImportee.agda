module Issue534ImportedInstanceImportee where

open import Haskell.Prelude

data My : Type where
  MkMy : My
{-# COMPILE AGDA2HS My #-}

record C (a : Type) : Type where
  field
    method : a
open C {{...}} public
{-# COMPILE AGDA2HS C class #-}

instance
  iCMy : C My
  iCMy .method = MkMy
{-# COMPILE AGDA2HS iCMy #-}
