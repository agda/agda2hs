{-# OPTIONS --erasure #-}

module Issue534LocalInstance where

open import Haskell.Prelude
open import Haskell.Prim
open import Haskell.Prim.Alternative

data MyType (a : Type) : Type where
  MkMyType : Maybe a -> MyType a
{-# COMPILE AGDA2HS MyType #-}

instance
  iDefaultFunctorMyType : DefaultFunctor MyType
  iDefaultFunctorMyType .DefaultFunctor.fmap f (MkMyType p) = MkMyType $ fmap f p

  iFunctorMyType : Functor MyType
  iFunctorMyType = record{DefaultFunctor iDefaultFunctorMyType}
{-# COMPILE AGDA2HS iFunctorMyType #-}

instance
  iDefaultApplicativeMyType : ApplicativeFrom<*> MyType
  iDefaultApplicativeMyType .ApplicativeFrom<*>.pure x = MkMyType (Just x)
  iDefaultApplicativeMyType .ApplicativeFrom<*>._<*>_ (MkMyType f) (MkMyType x) = MkMyType $ f <*> x

  iApplicativeMyType : Applicative MyType
  iApplicativeMyType = record{ApplicativeFrom<*> iDefaultApplicativeMyType}
{-# COMPILE AGDA2HS iApplicativeMyType #-}

instance
  iAlternativeMyType : Alternative MyType
  iAlternativeMyType .empty = MkMyType Nothing
  iAlternativeMyType ._<|>_ (MkMyType a) (MkMyType b) = MkMyType $ a <|> b
{-# COMPILE AGDA2HS iAlternativeMyType #-}

test : MyType Int
test = empty <|> (MkMyType (Just 1))

{-# COMPILE AGDA2HS test #-}
