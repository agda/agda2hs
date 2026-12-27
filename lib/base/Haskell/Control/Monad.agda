module Haskell.Control.Monad where

open import Haskell.Prim
open import Haskell.Prim.IO
open import Haskell.Prim.Maybe
open import Haskell.Prim.Natural

open import Haskell.Prelude.Int
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Applicative hiding (module Instances)
open import Haskell.Prelude.Foldable hiding (module Instances)
open import Haskell.Prelude.Traversable hiding (module Instances)

open import Haskell.Control.Applicative hiding (module Instances)
open import Haskell.Data.List using (unzip; zipWith)
open import Haskell.Extra.Erase

open import Haskell.Prelude.Functor public
  using (_<$_; DefaultFunctor; Functor; fmap; iDefaultFunctorEither;
         iDefaultFunctorFun; iDefaultFunctorIO; iDefaultFunctorList;
         iDefaultFunctorMaybe; iDefaultFunctorTuple₂; iDefaultFunctorTuple₃;
         iFunctorEither; iFunctorFun; iFunctorIO; iFunctorList; iFunctorMaybe;
         iFunctorTuple₂; iFunctorTuple₃; module DefaultFunctor; module Functor)
open import Haskell.Prelude.Monad public
  using (_>>_; _>>=_; DefaultMonad; Monad; iDefaultMonadEither;
         iDefaultMonadFun; iDefaultMonadIO; iDefaultMonadList;
         iDefaultMonadMaybe; iDefaultMonadTuple₂; iDefaultMonadTuple₃;
         iMonadEither; iMonadFun; iMonadIO; iMonadList; iMonadMaybe;
         iMonadTuple₂; iMonadTuple₃; return; module DefaultMonad;
         module Do; module Dont; module Monad)
open import Haskell.Prelude.MonadFail public
  using (MonadFail; MonadFailList; MonadFailMaybe; fail; iMonadFailIO;
         module MonadFail)
open import Haskell.Prelude.Traversable public using (mapM; sequence)

open import Haskell.Control.Applicative public
  using (iApplicativeEither; iApplicativeFun;
         iApplicativeIO; iApplicativeList; iApplicativeMaybe;
         iApplicativeTuple₂; iApplicativeTuple₃; iDefaultApplicativeEither;
         iDefaultApplicativeFun; iDefaultApplicativeIO; iDefaultApplicativeList;
         iDefaultApplicativeMaybe; iDefaultApplicativeTuple₂;
         iDefaultApplicativeTuple₃;
         iAlternativeList; iAlternativeMaybe; iAlternativeIO)

open import Haskell.Data.Traversable public using (forM)
open import Haskell.Data.Functor public using (void)


private variable a1 a2 a3 a4 a5 r : Type

infixr 1 _=<<_ _>=>_ _<=<_
_=<<_ : ⦃ Monad m ⦄ → (a → m b) → m a → m b
_=<<_ = flip _>>=_
{-# COMPILE AGDA2HS _=<<_ existing #-}

_>=>_ : ⦃ Monad m ⦄ → (a → m b) → (b → m c) → a → m c
f >=> g = λ x → f x >>= g
{-# COMPILE AGDA2HS _>=>_ existing #-}

_<=<_ : ⦃ Monad m ⦄ → (b → m c) → (a → m b) → a → m c
_<=<_ = flip _>=>_
{-# COMPILE AGDA2HS _<=<_ existing #-}

join : ⦃ Monad m ⦄ → m (m a) → m a
join x = x >>= id
{-# COMPILE AGDA2HS join existing #-}


--------------------------------------------------------------------------------
-- MonadPlus

-- ** base
record MonadPlus (m : Type → Type) : Type₁ where
  field
    overlap ⦃ super₁ ⦄ : Alternative m
    overlap ⦃ super₂ ⦄ : Monad m
    mzero : m a
    mplus : m a → m a → m a

-- ** default
record DefaultMonadPlus (m : Type → Type) : Type₁ where
  field
    overlap ⦃ super₁ ⦄ : Alternative m
    overlap ⦃ super₂ ⦄ : Monad m

  mzero : m a
  mzero = empty

  mplus : m a → m a → m a
  mplus = _<|>_

-- ** export
open MonadPlus ⦃...⦄ public
{-# COMPILE AGDA2HS MonadPlus existing-class #-}

mfilter : ⦃ MonadPlus m ⦄ → (a → Bool) → m a → m a
mfilter p ma = do
  a ← ma
  if p a then return a else mzero
{-# COMPILE AGDA2HS mfilter existing #-}

forM₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → t a → (a → m b) → m ⊤
forM₋ = flip mapM₋
{-# COMPILE AGDA2HS forM₋ existing #-}

filterM : ⦃ Applicative m ⦄ → (a → m Bool) → List a → m (List a)
filterM p = foldr (λ x → liftA2 (λ b → if b then (x ∷_) else id) (p x)) (pure [])
{-# COMPILE AGDA2HS filterM existing #-}

mapAndUnzipM : ⦃ Applicative m ⦄ → (a → m (b × c)) → List a → m (List b × List c)
mapAndUnzipM f xs = fmap unzip (traverse f xs)
{-# COMPILE AGDA2HS mapAndUnzipM existing #-}

zipWithM : ⦃ Applicative m ⦄ → (a → b → m c) → List a → List b → m (List c)
zipWithM f xs ys = sequenceA (zipWith f xs ys)
{-# COMPILE AGDA2HS zipWithM existing #-}

zipWithM₋ : ⦃ Applicative m ⦄ → (a → b → m c) → List a → List b → m ⊤
zipWithM₋ f xs ys = foldr (λ mx my → mx *> my) (pure tt) (zipWith f xs ys)
{-# COMPILE AGDA2HS zipWithM₋ existing #-}

msum : ⦃ Foldable t ⦄ → ⦃ MonadPlus m ⦄ → t (m a) → m a
msum = foldr _<|>_ empty
{-# COMPILE AGDA2HS msum existing #-}

foldM : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (b → a → m b) → b → t a → m b
foldM f z0 xs = foldr (λ x k z → f z x >>= k) return xs z0
{-# COMPILE AGDA2HS foldM existing #-}

foldM₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (b → a → m b) → b → t a → m ⊤
foldM₋ f a xs  = foldM f a xs >> return tt
{-# COMPILE AGDA2HS foldM₋ existing #-}

replicateMNat : ⦃ Applicative m ⦄ → Nat → m a → m (List a)
replicateMNat zero    _ = pure []
replicateMNat (suc n) f = liftA2 _∷_ f (replicateMNat n f)

replicateM : ⦃ Applicative m ⦄ → (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → m a → m (List a)
replicateM cnt f = replicateMNat (intToNat cnt) f
{-# COMPILE AGDA2HS replicateM existing #-}

replicateMNat₋ : ⦃ Applicative m ⦄ → Nat → m a → m ⊤
replicateMNat₋ zero    _ = pure tt
replicateMNat₋ (suc n) f = f *> replicateMNat₋ n f

replicateM₋ : ⦃ Applicative m ⦄ → (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → m a → m ⊤
replicateM₋ cnt f = replicateMNat₋ (intToNat cnt) f
{-# COMPILE AGDA2HS replicateM₋ existing #-}


guard : ⦃ Alternative f ⦄ → (b : Bool) → f (Erase (b ≡ True))
guard True  = pure (Erased refl)
guard False = empty
{-# COMPILE AGDA2HS guard existing #-}

when : ⦃ Applicative f ⦄ → (b : Bool) → ({@0 p : b ≡ True} → f ⊤) → f ⊤
when True  f = f {refl}
when False _ = pure tt
{-# COMPILE AGDA2HS when existing #-}

unless : ⦃ Applicative f ⦄ → (b : Bool) → ({@0 p : b ≡ False} → f ⊤) → f ⊤
unless True  _ = pure tt
unless False f = f {refl}
{-# COMPILE AGDA2HS unless existing #-}


liftM : ⦃ Monad m ⦄ → (a1 → r) → m a1 → m r
liftM f m1 = do
  x1 ← m1
  return (f x1)
{-# COMPILE AGDA2HS liftM existing #-}

liftM2 : ⦃ Monad m ⦄ → (a1 → a2 → r) → m a1 → m a2 → m r
liftM2 f m1 m2 = do
  x1 ← m1
  x2 ← m2
  return (f x1 x2)
{-# COMPILE AGDA2HS liftM2 existing #-}

liftM3 : ⦃ Monad m ⦄ → (a1 → a2 → a3 → r) → m a1 → m a2 → m a3 → m r
liftM3 f m1 m2 m3 = do
  x1 ← m1
  x2 ← m2
  x3 ← m3
  return (f x1 x2 x3)
{-# COMPILE AGDA2HS liftM3 existing #-}

liftM4 : ⦃ Monad m ⦄ → (a1 -> a2 -> a3 -> a4 -> r) → m a1 → m a2 → m a3 → m a4 → m r
liftM4 f m1 m2 m3 m4 = do
  x1 ← m1
  x2 ← m2
  x3 ← m3
  x4 ← m4
  return (f x1 x2 x3 x4)
{-# COMPILE AGDA2HS liftM4 existing #-}

liftM5 : ⦃ Monad m ⦄ → (a1 → a2 → a3 → a4 → a5 → r) → m a1 → m a2 → m a3 → m a4 → m a5 → m r
liftM5 f m1 m2 m3 m4 m5 = do
  x1 ← m1
  x2 ← m2
  x3 ← m3
  x4 ← m4
  x5 ← m5
  return (f x1 x2 x3 x4 x5)
{-# COMPILE AGDA2HS liftM5 existing #-}

ap : ⦃ Monad m ⦄ → m (a → b) → m a → m b
ap m1 m2 = do
  f ← m1
  x ← m2
  return (f x)
{-# COMPILE AGDA2HS ap existing #-}

infixl 4 _<$!>_
_<$!>_ : ⦃ Monad m ⦄ → (a → b) → m a → m b
_<$!>_ = fmap
{-# COMPILE AGDA2HS _<$!>_ existing #-}

module Instances where
  instance
    open DefaultMonadPlus

    iDefaultMonadPlusList : DefaultMonadPlus List
    iDefaultMonadPlusList = record {}

    iMonadPlusList : MonadPlus List
    iMonadPlusList = record {DefaultMonadPlus iDefaultMonadPlusList}

    iDefaultMonadPlusMaybe : DefaultMonadPlus Maybe
    iDefaultMonadPlusMaybe = record {}

    iMonadPlusMaybe : MonadPlus Maybe
    iMonadPlusMaybe = record {DefaultMonadPlus iDefaultMonadPlusMaybe}

    iDefaultMonadPlusIO : DefaultMonadPlus IO
    iDefaultMonadPlusIO = record {}

    iMonadPlusIO : MonadPlus IO
    iMonadPlusIO = record {DefaultMonadPlus iDefaultMonadPlusIO}

open Instances public



-- Omitted for now:
-- - 'forever :: Applicative f => f a -> f b'

-------------------------------------------------
-- Instance re-exports

open Haskell.Prelude.Functor.Instances     public
open Haskell.Prelude.Applicative.Instances public
open Haskell.Prelude.Monad.Instances       public
open Haskell.Prelude.MonadFail.Instances   public
