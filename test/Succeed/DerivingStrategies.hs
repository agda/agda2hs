{-# LANGUAGE DerivingStrategies, GeneralizedNewtypeDeriving,
  DeriveAnyClass, DerivingVia, StandaloneDeriving #-}
module DerivingStrategies
  (Shape(..), Wrapped(MkWrapped), Clazz(..), AnyData(..), ViaData(..), ViaRecord(..), Pair(..))
where

data Shape = Circle
           | Square
               deriving stock (Eq, Show)

newtype Wrapped = MkWrapped{unwrapped :: Bool}
                    deriving newtype (Eq, Show)

class Clazz a where
    foo :: a -> Int

data AnyData = MkAnyData
                 deriving anyclass (Clazz)

newtype ViaData = MkViaData Bool
                    deriving (Eq, Show) via Bool

newtype ViaRecord = ViaRecord{unVia :: Bool}
                      deriving (Eq, Show) via Bool

newtype Pair a b = MkPair (a, b)
                     deriving stock (Eq)
                     deriving newtype (Show)

deriving via Bool instance Ord ViaData

