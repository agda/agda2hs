module Haskell.Prim.Traversable where

open import Haskell.Prim
open import Haskell.Prim.Functor hiding (module Instances)
open import Haskell.Prim.Applicative hiding (module Instances)
open import Haskell.Prim.Monad hiding (module Instances)

open import Haskell.Prelude.Foldable hiding (module Instances)
open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Either
open import Haskell.Prelude.Tuple


--------------------------------------------------------------------------------
-- Traversable

-- ** base
record Traversable (t : Type → Type) : Type₁ where
  field
    traverse : ⦃ Applicative f ⦄ → (a → f b) → t a → f (t b)
    overlap ⦃ functor ⦄ : Functor t
    overlap ⦃ foldable ⦄ : Foldable t

    sequenceA : ⦃ Applicative f ⦄ → t (f a) → f (t a)
    mapM : ⦃ Monad m ⦄ → (a → m b) → t a → m (t b)
    sequence : ⦃ Monad m ⦄ → t (m a) → m (t a)

-- ** defaults
record DefaultTraversable (t : Type → Type) : Type₁ where
  field
    traverse : ⦃ Applicative f ⦄ → (a → f b) → t a → f (t b)
    overlap ⦃ functor ⦄ : Functor t
    overlap ⦃ foldable ⦄ : Foldable t

  sequenceA : ⦃ Applicative f ⦄ → t (f a) → f (t a)
  sequenceA = traverse id

  mapM : ⦃ Monad m ⦄ → (a → m b) → t a → m (t b)
  mapM = traverse

  sequence : ⦃ Monad m ⦄ → t (m a) → m (t a)
  sequence = sequenceA

-- ** export
open Traversable ⦃...⦄ public
{-# COMPILE AGDA2HS Traversable existing-class #-}

-- ** instances
module Instances where
  instance
    open DefaultTraversable

    iDefaultTraversableList : DefaultTraversable List
    iDefaultTraversableList .DefaultTraversable.traverse = traverseList
      where
        traverseList : ⦃ Applicative f ⦄ → (a → f b) → List a → f (List b)
        traverseList f []       = pure []
        traverseList f (x ∷ xs) = ⦇ f x ∷ traverseList f xs ⦈

    iTraversableList : Traversable List
    iTraversableList = record {DefaultTraversable iDefaultTraversableList}

    iDefaultTraversableMaybe : DefaultTraversable Maybe
    iDefaultTraversableMaybe .DefaultTraversable.traverse = λ where
      f Nothing  → pure Nothing
      f (Just x) → fmap Just (f x)

    iTraversableMaybe : Traversable Maybe
    iTraversableMaybe = record {DefaultTraversable iDefaultTraversableMaybe}

    iDefaultTraversableEither : DefaultTraversable (Either a)
    iDefaultTraversableEither .DefaultTraversable.traverse = λ where
      f (Left  x) → pure (Left x)
      f (Right y) → fmap Right (f y)

    iTraversableEither : Traversable (Either a)
    iTraversableEither = record {DefaultTraversable iDefaultTraversableEither}

    iDefaultTraversablePair : DefaultTraversable (a ×_)
    iDefaultTraversablePair .DefaultTraversable.traverse = λ
      f (x , y) → fmap (x ,_) (f y)

    iTraversablePair : Traversable (a ×_)
    iTraversablePair = record {DefaultTraversable iDefaultTraversablePair}

open Instances public
