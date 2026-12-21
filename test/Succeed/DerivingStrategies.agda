open import Haskell.Prelude

data Shape : Type where
  Circle : Shape
  Square : Shape

{-# COMPILE AGDA2HS Shape deriving stock (Eq, Show) #-}

record Wrapped : Type where
  no-eta-equality
  constructor MkWrapped
  field
    unwrapped : Bool

{-# COMPILE AGDA2HS Wrapped newtype deriving newtype (Eq, Show) #-}

record Clazz (a : Type) : Type where
  no-eta-equality
  field
    foo : a → Int
open Clazz public

{-# COMPILE AGDA2HS Clazz class #-}

data AnyData : Type where
  MkAnyData : AnyData

{-# COMPILE AGDA2HS AnyData deriving anyclass (Clazz) #-}

data ViaData : Type where
  MkViaData : Bool → ViaData

{-# COMPILE AGDA2HS ViaData newtype deriving (Eq, Show) via Bool #-}

record ViaRecord : Type where
  no-eta-equality
  field
    unVia : Bool
open ViaRecord public

{-# COMPILE AGDA2HS ViaRecord newtype deriving (Eq, Show) via Bool #-}

data Pair (a b : Type) : Type where
  MkPair : (a × b) → Pair a b

{-# COMPILE AGDA2HS Pair newtype deriving stock (Eq) deriving newtype (Show) #-}

postulate instance iViaOrd : Ord ViaData

{-# COMPILE AGDA2HS iViaOrd derive via Bool #-}
