module Haskell.Data.Foldable where

open import Haskell.Prim
open import Haskell.Prim.Applicative
open import Haskell.Prim.Monad

open import Haskell.Prelude.Bool
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Eq
open import Haskell.Prelude.Ord
open import Haskell.Prelude.Monoid

open import Haskell.Prelude.Foldable public
  using (DefaultFoldable; Foldable; elem; fold; foldMap; foldMap'; foldl;
         foldl'; foldl1; foldr; foldr'; foldr1; mapM₋; sequence₋;
         iDefaultFoldableEither; iDefaultFoldableList; iDefaultFoldableMaybe; iDefaultFoldablePair;
         iFoldableEither; iFoldableList; iFoldableMaybe; iFoldablePair; length;
         maximum; minimum; null; product; sum; toList; module DefaultFoldable;
         module Foldable; module Instances)
open import Haskell.Control.Applicative public
  using (asum)
open import Haskell.Control.Monad public
  using (forM₋; msum)

foldrM : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (a → b → m b) → b → t a → m b
foldrM f z0 xs = foldl (λ k x z → f x z >>= k) return xs z0

foldlM : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (b → a → m b) → b → t a → m b
foldlM f z0 xs = foldr (λ x k z → f z x >>= k) return xs z0

traverse₋ : ⦃ Foldable t ⦄ → ⦃ Applicative f ⦄ → (a → f b) → t a → f ⊤
traverse₋ f = foldr (λ x m → f x *> m) (pure tt)

for₋ : ⦃ Foldable t ⦄ → ⦃ Applicative f ⦄ → t a → (a → f b) → f ⊤
for₋ = flip traverse₋

sequenceA₋ : ⦃ Foldable t ⦄ → ⦃ Applicative f ⦄ → t (f a) → f ⊤
sequenceA₋ = foldr (λ mx my → mx *> my) (pure tt)

