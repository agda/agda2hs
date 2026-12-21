module Issue534LocalInstance
  (MyType(..), test)
where

import Control.Applicative (Alternative, empty, (<|>))

data MyType a = MkMyType (Maybe a)

instance Functor MyType where
    fmap f (MkMyType p) = MkMyType $ fmap f p

instance Applicative MyType where
    pure x = MkMyType (Just x)
    MkMyType f <*> MkMyType x = MkMyType $ f <*> x

instance Alternative MyType where
    empty = MkMyType Nothing
    MkMyType a <|> MkMyType b = MkMyType $ a <|> b

test :: MyType Int
test = empty <|> MkMyType (Just 1)

