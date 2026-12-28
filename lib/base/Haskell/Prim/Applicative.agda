module Haskell.Prim.Applicative where

open import Haskell.Prim
open import Haskell.Prim.Semigroup
open import Haskell.Prim.Monoid
open import Haskell.Prim.Functor
open import Haskell.Prim.Either
open import Haskell.Prim.IO
open import Haskell.Prim.List
open import Haskell.Prim.Maybe
open import Haskell.Prim.Tuple


--------------------------------------------------------------------------------
-- Applicative

-- ** base
record Applicative (f : Type → Type) : Type₁ where
  infixl 4 _<*>_ _<*_ _*>_
  field
    pure   : a → f a
    _<*>_  : f (a → b) → f a → f b
    liftA2 : (a → b → c) → f a → f b → f c
    overlap ⦃ super ⦄ : Functor f
    _<*_ : f a → f b → f a
    _*>_ : f a → f b → f b

-- ** defaults
record ApplicativeFromLiftA2 (f : Type → Type) : Type₁ where
  constructor mk
  infixl 4 _<*>_ _<*_ _*>_
  field
    pure  : a → f a
    liftA2 : (a → b → c) → f a → f b → f c
    overlap ⦃ super ⦄ : Functor f

  _<*>_  : f (a → b) → f a → f b
  _<*>_ = liftA2 id

  _<*_ : f a → f b → f a
  _<*_ = liftA2 const

  _*>_ : f a → f b → f b
  x *> y = (id <$ x) <*> y

record ApplicativeFrom<*> (f : Type → Type) : Type₁ where
  constructor mk
  infixl 4 _<*>_ _<*_ _*>_
  field
    pure  : a → f a
    _<*>_ : f (a → b) → f a → f b
    overlap ⦃ super ⦄ : Functor f

  liftA2 : (a → b → c) → f a → f b → f c
  liftA2 f x y = fmap f x <*> y

  _<*_ : f a → f b → f a
  x <* y = fmap const x <*> y

  _*>_ : f a → f b → f b
  x *> y = fmap (const id) x <*> y

-- ** export
open Applicative ⦃...⦄ public
{-# COMPILE AGDA2HS Applicative existing-class #-}
