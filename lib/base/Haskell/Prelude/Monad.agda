module Haskell.Prelude.Monad where

open import Haskell.Prim
open import Haskell.Prim.Either
open import Haskell.Prim.IO
open import Haskell.Prim.List
open import Haskell.Prim.Maybe
open import Haskell.Prim.Monoid
open import Haskell.Prim.Semigroup
open import Haskell.Prim.Tuple

open import Haskell.Control.Arrow

open import Haskell.Prelude.Applicative hiding (module Instances)

open import Haskell.Prim.Monad public

-- ** instances
module Instances where
  instance
    open DefaultMonad

    iDefaultMonadList : DefaultMonad List
    iDefaultMonadList ._>>=_ xs f = concatMapList f xs

    iMonadList : Monad List
    iMonadList = record {DefaultMonad iDefaultMonadList}

    iDefaultMonadMaybe : DefaultMonad Maybe
    iDefaultMonadMaybe ._>>=_ = flip (maybe Nothing)

    iMonadMaybe : Monad Maybe
    iMonadMaybe = record {DefaultMonad iDefaultMonadMaybe}

    iDefaultMonadEither : DefaultMonad (Either a)
    iDefaultMonadEither ._>>=_ = flip (either Left)

    iMonadEither : Monad (Either a)
    iMonadEither = record {DefaultMonad iDefaultMonadEither}

    iDefaultMonadFun : DefaultMonad (λ b → a → b)
    iDefaultMonadFun ._>>=_ = λ f k r → k (f r) r

    iMonadFun : Monad (λ b → a → b)
    iMonadFun = record {DefaultMonad iDefaultMonadFun}

    iDefaultMonadTuple₂ : ⦃ Monoid a ⦄ → DefaultMonad (a ×_)
    iDefaultMonadTuple₂ ._>>=_ = λ (a , x) k → first (a <>_) (k x)

    iMonadTuple₂ : ⦃ Monoid a ⦄ → Monad (a ×_)
    iMonadTuple₂ = record {DefaultMonad iDefaultMonadTuple₂}

    iDefaultMonadTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → DefaultMonad (a × b ×_)
    iDefaultMonadTuple₃ ._>>=_ = λ where
      (a , b , x) k → case k x of λ where
        (a₁ , b₁ , y) → a <> a₁ , b <> b₁ , y

    iMonadTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → Monad (a × b ×_)
    iMonadTuple₃ = record {DefaultMonad iDefaultMonadTuple₃}

    iDefaultMonadIO : DefaultMonad IO
    iDefaultMonadIO ._>>=_ = bindIO

    iMonadIO : Monad IO
    iMonadIO = record {DefaultMonad iDefaultMonadIO}

open Instances public
