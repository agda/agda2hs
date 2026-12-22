module PreludeUsingDeriving where

open import Haskell.Prelude using (Type; Bool; True; False; Ord)

-- A local class must not be imported from the Prelude.
record LocalClass (a : Type) : Type where
  no-eta-equality
  field
    localField : a
open LocalClass public

{-# COMPILE AGDA2HS LocalClass class #-}

data LocalData : Type where
  MkLocalData : LocalData

{-# COMPILE AGDA2HS LocalData deriving anyclass (LocalClass) #-}

-- Prelude classes used only in a deriving clause are still imported.
data Color : Type where
  Red : Color
  Green : Color

{-# COMPILE AGDA2HS Color deriving stock (Eq, Show) #-}

-- A local via type must not be imported from the Prelude.
data Wrapper : Type where
  MkWrap : Bool → Wrapper

{-# COMPILE AGDA2HS Wrapper newtype deriving stock (Eq, Show, Ord) #-}

data ViaLocal : Type where
  MkViaLocal : Bool → ViaLocal

{-# COMPILE AGDA2HS ViaLocal newtype deriving (Eq, Show) via Wrapper #-}

-- Standalone deriving strategies are supported under `using`.
data ViaData : Type where
  MkViaData : Bool → ViaData

{-# COMPILE AGDA2HS ViaData newtype deriving stock (Eq) #-}

postulate instance iViaDataOrd : Ord ViaData

{-# COMPILE AGDA2HS iViaDataOrd derive via Bool #-}

postulate instance iViaLocalOrd : Ord ViaLocal

{-# COMPILE AGDA2HS iViaLocalOrd derive via Wrapper #-}
