module Haskell.Data.Functor where

open import Haskell.Prim
open import Haskell.Prelude.Tuple

open import Haskell.Prelude.Functor public
  using (_<$_; DefaultFunctor; Functor; fmap; iDefaultFunctorEither;
         iDefaultFunctorFun; iDefaultFunctorIO; iDefaultFunctorList;
         iDefaultFunctorMaybe; iDefaultFunctorTuple₂; iDefaultFunctorTuple₃;
         iFunctorEither; iFunctorFun; iFunctorIO; iFunctorList; iFunctorMaybe;
         iFunctorTuple₂; iFunctorTuple₃; module DefaultFunctor; module Functor;
         module Instances)


infixl 4 _$>_
_$>_ : ⦃ Functor f ⦄ → f a → (@0 ⦃ a ⦄ → b) → f b
_$>_ = flip _<$_

infixl 4 _<$>_
_<$>_ : ⦃ Functor f ⦄ → (a → b) → f a → f b
_<$>_ = fmap

infixl 1 _<&>_
_<&>_ : ⦃ Functor f ⦄ → f a → (a → b) → f b
m <&> f = fmap f m

unzip : ⦃ Functor f ⦄ → f (a × b) -> (f a × f b)
unzip xs = fst <$> xs , snd <$> xs

void : ⦃ Functor f ⦄ → f a → f ⊤
void = tt <$_
