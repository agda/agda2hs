open import Haskell.Prelude
open import NestedInstance hiding (MkPair)

-- The target instance iEqPair lives in a nested module. The warning that
-- compares the two instances must include its local definition eqPair, which
-- requires looking up the enclosing top-level module of the nested module.
data Pair' : Type where
  MkPair : Int → Int → Pair'

{-# COMPILE AGDA2HS Pair' to Pair #-}

instance
  iEqPair' : Eq Pair'
  iEqPair' ._==_ = eqPair
    where
      eqPair : Pair' → Pair' → Bool
      eqPair _ _ = False

{-# COMPILE AGDA2HS iEqPair' to Instances.iEqPair #-}
