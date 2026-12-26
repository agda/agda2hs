module Haskell.Prelude.Monoid where

open import Haskell.Prim
open import Haskell.Prim.Semigroup hiding (module Instances)
open import Haskell.Prim.Bool
open import Haskell.Prim.Natural
open import Haskell.Prim.Maybe
open import Haskell.Prim.Tuple
open import Haskell.Prim.Num hiding (module Instances)
open import Haskell.Prim.Integer using (integerFromNat)
open import Haskell.Prim.Monoid public

-- ** instances
module Instances where
  instance
    iDefaultMonoidList : DefaultMonoid (List a)
    iDefaultMonoidList .DefaultMonoid.mempty = []

    iMonoidList : Monoid (List a)
    iMonoidList = record{DefaultMonoid iDefaultMonoidList}

    iDefaultMonoidMaybe : ⦃ Semigroup a ⦄ → DefaultMonoid (Maybe a)
    iDefaultMonoidMaybe .DefaultMonoid.mempty = Nothing

    iMonoidMaybe : ⦃ Semigroup a ⦄ → Monoid (Maybe a)
    iMonoidMaybe = record{DefaultMonoid iDefaultMonoidMaybe}

    iDefaultMonoidFun : ⦃ Monoid b ⦄ → DefaultMonoid (a → b)
    iDefaultMonoidFun .DefaultMonoid.mempty = λ _ → mempty

    iMonoidFun : ⦃ Monoid b ⦄ → Monoid (a → b)
    iMonoidFun = record{DefaultMonoid iDefaultMonoidFun}

    iDefaultMonoidUnit : DefaultMonoid ⊤
    iDefaultMonoidUnit .DefaultMonoid.mempty = tt

    iMonoidUnit : Monoid ⊤
    iMonoidUnit = record{DefaultMonoid iDefaultMonoidUnit}

    iDefaultMonoidTuple₂ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → DefaultMonoid (a × b)
    iDefaultMonoidTuple₂ .DefaultMonoid.mempty = (mempty , mempty)

    iMonoidTuple₂ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → Monoid (a × b)
    iMonoidTuple₂ = record{DefaultMonoid iDefaultMonoidTuple₂}

    iDefaultMonoidTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → ⦃ Monoid c ⦄ → DefaultMonoid (a × b × c)
    iDefaultMonoidTuple₃ .DefaultMonoid.mempty = (mempty , mempty , mempty)

    iMonoidTuple₃ : ⦃ Monoid a ⦄ → ⦃ Monoid b ⦄ → ⦃ Monoid c ⦄ →  Monoid (a × b × c)
    iMonoidTuple₃ = record{DefaultMonoid iDefaultMonoidTuple₃}

open Instances public

open DefaultMonoid

-- ** Monoid method helpers
-- These expose the methods of the Agda-specific monoid values below as
-- standalone functions so they can be tested independently.

monoidEndoMempty : a → a
monoidEndoMempty = id

monoidEndoAppend : (a → a) → (a → a) → (a → a)
monoidEndoAppend f g = f ∘ g

monoidEndoConcat : List (a → a) → a → a
monoidEndoConcat [] = id
monoidEndoConcat (f ∷ fs) = f ∘ monoidEndoConcat fs

monoidConjMempty : Bool
monoidConjMempty = True

monoidConjAppend : Bool → Bool → Bool
monoidConjAppend = _&&_

monoidConjConcat : List Bool → Bool
monoidConjConcat [] = True
monoidConjConcat (x ∷ xs) = x && monoidConjConcat xs

monoidDisjMempty : Bool
monoidDisjMempty = False

monoidDisjAppend : Bool → Bool → Bool
monoidDisjAppend = _||_

monoidDisjConcat : List Bool → Bool
monoidDisjConcat [] = False
monoidDisjConcat (x ∷ xs) = x || monoidDisjConcat xs

monoidFirstMempty : Maybe a
monoidFirstMempty = Nothing

monoidFirstAppend : Maybe a → Maybe a → Maybe a
monoidFirstAppend Nothing b = b
monoidFirstAppend (Just x) _ = Just x

monoidFirstConcat : List (Maybe a) → Maybe a
monoidFirstConcat [] = Nothing
monoidFirstConcat (x ∷ xs) = monoidFirstAppend x (monoidFirstConcat xs)

monoidLastMempty : Maybe a
monoidLastMempty = Nothing

monoidLastAppend : Maybe a → Maybe a → Maybe a
monoidLastAppend a Nothing = a
monoidLastAppend _ (Just y) = Just y

monoidLastConcat : List (Maybe a) → Maybe a
monoidLastConcat [] = Nothing
monoidLastConcat (x ∷ xs) = monoidLastAppend x (monoidLastConcat xs)

MonoidEndo : Monoid (a → a)
MonoidEndo = record {DefaultMonoid (λ where
  .mempty      → monoidEndoMempty
  .super ._<>_ → monoidEndoAppend)}

MonoidEndoᵒᵖ : Monoid (a → a)
MonoidEndoᵒᵖ = record {DefaultMonoid (λ where
  .mempty      → id
  .super ._<>_ → flip _∘_) }

MonoidConj : Monoid Bool
MonoidConj = record {DefaultMonoid (λ where
  .mempty      → monoidConjMempty
  .super ._<>_ → monoidConjAppend)}

MonoidDisj : Monoid Bool
MonoidDisj = record {DefaultMonoid (λ where
  .mempty      → monoidDisjMempty
  .super ._<>_ → monoidDisjAppend)}

MonoidFirst : Monoid (Maybe a)
MonoidFirst = record {DefaultMonoid (λ where
  .mempty      → monoidFirstMempty
  .super ._<>_ → monoidFirstAppend)}

MonoidLast : Monoid (Maybe a)
MonoidLast = record {DefaultMonoid (λ where
  .mempty      → monoidLastMempty
  .super ._<>_ → monoidLastAppend)}

-- ** MonoidSum and MonoidProduct method helpers
-- These mirror the fields of 'MonoidSum' and 'MonoidProduct' so they can be
-- tested independently of the primitive class instances.

monoidSumMempty : ⦃ Num a ⦄ → a
monoidSumMempty = fromInteger (integerFromNat 0)

monoidSumAppend : ⦃ Num a ⦄ → a → a → a
monoidSumAppend x y = x + y

monoidSumConcat : ⦃ Num a ⦄ → List a → a
monoidSumConcat [] = fromInteger (integerFromNat 0)
monoidSumConcat (x ∷ xs) = x + monoidSumConcat xs

monoidProductMempty : ⦃ Num a ⦄ → a
monoidProductMempty = fromInteger (integerFromNat 1)

monoidProductAppend : ⦃ Num a ⦄ → a → a → a
monoidProductAppend x y = x * y

monoidProductConcat : ⦃ Num a ⦄ → List a → a
monoidProductConcat [] = fromInteger (integerFromNat 1)
monoidProductConcat (x ∷ xs) = x * monoidProductConcat xs

MonoidSum : ⦃ iNum : Num a ⦄ → Monoid a
MonoidSum = record {DefaultMonoid (λ where
  .mempty      → monoidSumMempty
  .super ._<>_ → monoidSumAppend
 )}

MonoidProduct : ⦃ iNum : Num a ⦄ → Monoid a
MonoidProduct = record {DefaultMonoid (λ where
  .mempty      → monoidProductMempty
  .super ._<>_ → monoidProductAppend
 )}
