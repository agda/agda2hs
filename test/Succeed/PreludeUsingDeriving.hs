{-# LANGUAGE DerivingStrategies, DeriveAnyClass, DerivingVia,
  StandaloneDeriving #-}
module PreludeUsingDeriving
  (LocalClass(..), LocalData(..), Color(..), Wrapper(..), ViaLocal(..), ViaData(..))
where

import Prelude (Bool, Eq, Ord, Show)

class LocalClass a where
    localField :: a

data LocalData = MkLocalData
                   deriving anyclass (LocalClass)

data Color = Red
           | Green
               deriving stock (Eq, Show)

newtype Wrapper = MkWrap Bool
                    deriving stock (Eq, Show, Ord)

newtype ViaLocal = MkViaLocal Bool
                     deriving (Eq, Show) via Wrapper

newtype ViaData = MkViaData Bool
                    deriving stock (Eq)

deriving via Bool instance Ord ViaData

deriving via Wrapper instance Ord ViaLocal

