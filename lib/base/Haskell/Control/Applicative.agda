module Haskell.Control.Applicative where

open import Haskell.Prim
open import Haskell.Prim.IO
open import Haskell.Prim.String

open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Foldable hiding (module Instances)

open import Haskell.Prelude.Applicative public
  using (_*>_; _<*_; _<*>_; Applicative; ApplicativeFrom<*>;
         ApplicativeFromLiftA2; iApplicativeEither; iApplicativeFun;
         iApplicativeIO; iApplicativeList; iApplicativeMaybe;
         iApplicativeTuple₂; iApplicativeTuple₃; iDefaultApplicativeEither;
         iDefaultApplicativeFun; iDefaultApplicativeIO; iDefaultApplicativeList;
         iDefaultApplicativeMaybe; iDefaultApplicativeTuple₂;
         iDefaultApplicativeTuple₃; liftA2; mk; pure; module Applicative;
         module ApplicativeFrom<*>; module ApplicativeFromLiftA2)

open import Haskell.Data.Functor public using (_<$>_)


infixl 4 _<**>_
_<**>_ : ⦃ Applicative f ⦄ → f a → f (a → b) → f b
_<**>_ = liftA2 (λ a f → f a)

liftA : ⦃ Applicative f ⦄ → (a → b) → f a → f b
liftA f a = pure f <*> a

liftA3 : ⦃ Applicative f ⦄ → (a → b → c → d) → f a → f b → f c → f d
liftA3 f a b c = liftA2 f a b <*> c

--------------------------------------------------------------------------------
-- Alternative

-- ** base
record Alternative (f : Type → Type) : Type₁ where
  infixl 3 _<|>_
  field
    empty : f a
    _<|>_ : f a → f a → f a
    overlap ⦃ super ⦄ : Applicative f

-- ** export
open Alternative ⦃...⦄ public
{-# COMPILE AGDA2HS Alternative existing-class #-}

optional : ⦃ Alternative f ⦄ → f a → f (Maybe a)
optional v = Just <$> v <|> pure Nothing

asum : ⦃ Foldable t ⦄ → ⦃ Alternative f ⦄ → t (f a) → f a
asum = foldr _<|>_ empty

-- ** instances
module Instances where
  instance
    iAlternativeList : Alternative List
    iAlternativeList .empty = []
    iAlternativeList ._<|>_ = _++_

    iAlternativeMaybe : Alternative Maybe
    iAlternativeMaybe .empty = Nothing
    iAlternativeMaybe ._<|>_ (Just x) _ = Just x
    iAlternativeMaybe ._<|>_ Nothing  y = y

    iAlternativeIO : Alternative IO
    iAlternativeIO .empty = failIO "mzero"
    iAlternativeIO ._<|>_ = mplusIO

open Instances public

-- Omitted for now:
-- - 'newtype Const a (b :: k) = Const { getConst :: a }'
-- - 'newtype WrappedMonad (m :: Type -> Type) a = WrapMonad { unwrapMonad :: m a }'
-- - 'newtype WrappedArrow (a :: Type -> Type -> Type) b c = WrapArrow { unwrapArrow :: a b c }'
-- - 'newtype ZipList a = ZipList { getZipList :: [a] }'

-------------------------------------------------
-- Instance re-exports

open Haskell.Prelude.Applicative.Instances public
