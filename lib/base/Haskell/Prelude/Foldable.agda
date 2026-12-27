module Haskell.Prelude.Foldable where

open import Haskell.Prim
open import Haskell.Prim.Bool
open import Haskell.Prim.Int
open import Haskell.Prim.Eq
open import Haskell.Prim.Ord
open import Haskell.Prim.Semigroup hiding (module Instances)
open import Haskell.Prim.Num
open import Haskell.Prim.List
open import Haskell.Prim.Maybe
open import Haskell.Prim.Either
open import Haskell.Prim.Tuple
open import Haskell.Prim.Applicative hiding (module Instances)
open import Haskell.Prim.Monad hiding (module Instances)

open import Haskell.Prelude.Int
open import Haskell.Prelude.Monoid hiding (module Instances)


-- ** base
record Foldable (t : Type → Type) : Type₁ where
  field
    fold     : ⦃ Monoid b ⦄ → t b → b
    foldMap  : ⦃ Monoid b ⦄ → (a → b) → t a → b
    foldMap' : ⦃ Monoid b ⦄ → (a → b) → t a → b
    foldr    : (a → b → b) → b → t a → b
    foldr'   : (a → b → b) → b → t a → b
    foldl    : (b → a → b) → b → t a → b
    foldl'   : (b → a → b) → b → t a → b
    toList   : t a → List a
    foldr1   : (a → a → a) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
    foldl1   : (a → a → a) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
    null     : t a → Bool
    length   : t a → Int
    elem     : ⦃ Eq a ⦄ → a → t a → Bool
    maximum  : ⦃ Ord a ⦄ → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
    minimum  : ⦃ Ord a ⦄ → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
    sum      : ⦃ Num a ⦄ → t a → a
    product  : ⦃ Num a ⦄ → t a → a

{-# COMPILE AGDA2HS Foldable existing-class #-}

-- | Default implementations of the 'Foldable' methods, exposed so they can be
-- tested independently of the primitive class instance.  Each helper takes a
-- 'foldMap' implementation already specialised to the monoid it needs.
foldDefault : ∀ {t : Type → Type} {b : Type}
            → ⦃ Monoid b ⦄
            → ((b → b) → t b → b)
            → t b → b
foldDefault fm xs = fm id xs

foldrDefault : ∀ {t : Type → Type} {a b : Type}
             → ((a → b → b) → t a → b → b)
             → (a → b → b) → b → t a → b
foldrDefault fm f z xs = fm f xs z

foldr'Default : ∀ {t : Type → Type} {a b : Type}
              → ((a → b → b) → t a → b → b)
              → (a → b → b) → b → t a → b
foldr'Default {t = t} {a = a} {b = b} fm =
  foldrDefault {t = t} {a = a} {b = b} fm

foldlDefault : ∀ {t : Type → Type} {a b : Type}
             → ((a → b → b) → t a → b → b)
             → (b → a → b) → b → t a → b
foldlDefault fm f z xs = fm (flip f) xs z

foldl'Default : ∀ {t : Type → Type} {a b : Type}
              → ((a → b → b) → t a → b → b)
              → (b → a → b) → b → t a → b
foldl'Default {t = t} {a = a} {b = b} fm =
  foldlDefault {t = t} {a = a} {b = b} fm

foldMap'Default : ∀ {t : Type → Type} {a b : Type}
                → ⦃ Monoid b ⦄
                → ((a → b → b) → t a → b → b)
                → (a → b) → t a → b
foldMap'Default {t = t} {a = a} {b = b} fm f xs =
  foldlDefault {t = t} {a = a} {b = b} fm (λ acc x → acc <> f x) mempty xs

toListDefault : ∀ {t : Type → Type} {a : Type}
              → ((a → List a → List a) → t a → List a → List a)
              → t a → List a
toListDefault {t = t} {a = a} fm =
  foldrDefault {t = t} {a = a} {b = List a} fm _∷_ []

foldr1Default : ∀ {t : Type → Type} {a : Type}
              → (toListFn : t a → List a)
              → (a → a → a) → (s : t a)
              → @0 ⦃ NonEmpty (toListFn s) ⦄ → a
foldr1Default toListFn f s = let l = toListFn s
                                 xs , x = init l , last l
                             in foldrList f x xs
  where
    foldrList : (a → b → b) → b → List a → b
    foldrList f z = λ where
      []       → z
      (x ∷ xs) → f x (foldrList f z xs)

foldl1Default : ∀ {t : Type → Type} {a : Type}
              → (toListFn : t a → List a)
              → (a → a → a) → (s : t a)
              → @0 ⦃ NonEmpty (toListFn s) ⦄ → a
foldl1Default toListFn f s =
  foldlList f (head (toListFn s)) (tail (toListFn s))
  where
    foldlList : (b → a → b) → b → List a → b
    foldlList f z = λ where
      []       → z
      (x ∷ xs) → foldlList f (f z x) xs

nullDefault : ∀ {t : Type → Type} {a : Type}
            → ((a → Bool) → t a → Bool)
            → t a → Bool
nullDefault fm = fm (const False)

lengthDefault : ∀ {t : Type → Type} {a : Type}
              → ((a → Int) → t a → Int)
              → t a → Int
lengthDefault fm = fm (const 1)

elemDefault : ∀ {t : Type → Type} {a : Type} → ⦃ Eq a ⦄
            → ((a → Bool) → t a → Bool)
            → a → t a → Bool
elemDefault fm x = fm (x ==_)

maximumDefault : ∀ {t : Type → Type} {a : Type}
               → ⦃ Ord a ⦄ → (toListFn : t a → List a)
               → (s : t a) → @0 ⦃ NonEmpty (toListFn s) ⦄ → a
maximumDefault {t = t} {a = a} toListFn =
  foldr1Default {t = t} {a = a} toListFn max

minimumDefault : ∀ {t : Type → Type} {a : Type}
               → ⦃ Ord a ⦄ → (toListFn : t a → List a)
               → (s : t a) → @0 ⦃ NonEmpty (toListFn s) ⦄ → a
minimumDefault {t = t} {a = a} toListFn =
  foldr1Default {t = t} {a = a} toListFn min

sumDefault : ∀ {t : Type → Type} {a : Type} → ⦃ Num a ⦄
           → ((a → a) → t a → a)
           → t a → a
sumDefault fm = fm id

productDefault : ∀ {t : Type → Type} {a : Type} → ⦃ Num a ⦄
               → ((a → a) → t a → a)
               → t a → a
productDefault fm = fm id

-- ** defaults
record DefaultFoldable (t : Type → Type) : Type₁ where
  field foldMap : ⦃ Monoid b ⦄ → (a → b) → t a → b

  fold : ⦃ Monoid b ⦄ → t b → b
  fold {b = b} xs = foldDefault {t = t} {b = b} foldMap xs

  foldr : (a → b → b) → b → t a → b
  foldr {a = a} {b = b} f z xs =
    foldrDefault {t = t} {a = a} {b = b} (foldMap ⦃ MonoidEndo ⦄) f z xs

  foldr' : (a → b → b) → b → t a → b
  foldr' {a = a} {b = b} f z xs =
    foldr'Default {t = t} {a = a} {b = b} (foldMap ⦃ MonoidEndo ⦄) f z xs

  foldl : (b → a → b) → b → t a → b
  foldl {b = b} {a = a} f z xs =
    foldlDefault {t = t} {a = a} {b = b} (foldMap ⦃ MonoidEndoᵒᵖ ⦄) f z xs

  foldl' : (b → a → b) → b → t a → b
  foldl' {b = b} {a = a} f z xs =
    foldl'Default {t = t} {a = a} {b = b} (foldMap ⦃ MonoidEndoᵒᵖ ⦄) f z xs

  foldMap' : ⦃ Monoid b ⦄ → (a → b) → t a → b
  foldMap' {b = b} {a = a} f xs =
    foldMap'Default {t = t} {a = a} {b = b}
      (foldMap ⦃ MonoidEndoᵒᵖ ⦄) f xs

  toList : t a → List a
  toList {a = a} xs =
    toListDefault {t = t} {a = a} (foldMap ⦃ MonoidEndo ⦄) xs

  foldr1 : (a → a → a) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
  foldr1 {a = a} f s =
    foldr1Default {t = t} {a = a} toList f s

  foldl1 : (a → a → a) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
  foldl1 {a = a} f s =
    foldl1Default {t = t} {a = a} toList f s

  null : t a → Bool
  null {a = a} xs =
    nullDefault {t = t} {a = a} (foldMap ⦃ MonoidConj ⦄) xs

  length : t a → Int
  length {a = a} xs =
    lengthDefault {t = t} {a = a} (foldMap ⦃ MonoidSum ⦄) xs

  elem : ⦃ Eq a ⦄ → a → t a → Bool
  elem {a = a} x xs =
    elemDefault {t = t} {a = a} (foldMap ⦃ MonoidDisj ⦄) x xs

  maximum : ⦃ Ord a ⦄ → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
  maximum {a = a} = maximumDefault {t = t} {a = a} toList

  minimum : ⦃ Ord a ⦄ → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
  minimum {a = a} = minimumDefault {t = t} {a = a} toList

  sum : ⦃ Num a ⦄ → t a → a
  sum {a = a} xs =
    sumDefault {t = t} {a = a} (foldMap ⦃ MonoidSum ⦄) xs

  product : ⦃ Num a ⦄ → t a → a
  product {a = a} xs =
    productDefault {t = t} {a = a} (foldMap ⦃ MonoidProduct ⦄) xs

open Foldable ⦃...⦄ public

concat : ⦃ Foldable t ⦄ → t (List a) → List a
concat = foldMap id

concatMap : ⦃ Foldable t ⦄ → (a → List b) → t a → List b
concatMap = foldMap

any : ⦃ Foldable t ⦄ → (a → Bool) → t a → Bool
any p = foldr (λ x acc → p x || acc) False

all : ⦃ Foldable t ⦄ → (a → Bool) → t a → Bool
all p = foldr (λ x acc → p x && acc) True

and : ⦃ Foldable t ⦄ → t Bool → Bool
and = all id

or : ⦃ Foldable t ⦄ → t Bool → Bool
or = any id

maximumBy : ⦃ _ : Foldable t ⦄ → (a → a → Ordering) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
maximumBy cmp = foldr1 λ x y → case cmp x y of λ where
  GT → x
  _  → y

minimumBy : ⦃ _ : Foldable t ⦄ → (a → a → Ordering) → (s : t a) → @0 ⦃ NonEmpty (toList s) ⦄ → a
minimumBy cmp = foldr1 λ x y → case cmp x y of λ where
  GT → y
  _  → x

notElem : ⦃ Foldable t ⦄ → ⦃ Eq a ⦄ → a → t a → Bool
notElem x t = not (elem x t)

find : ⦃ Foldable t ⦄ → (a → Bool) → t a → Maybe a
find p = foldr (λ x acc → if p x then Just x else acc) Nothing

mapM₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (a → m b) → t a → m ⊤
mapM₋ f = foldr (λ x m → f x >> m) (pure tt)
{-# COMPILE AGDA2HS mapM₋ existing #-}

sequence₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → t (m a) → m ⊤
sequence₋ = foldr (λ mx my → mx >> my) (pure tt)
{-# COMPILE AGDA2HS sequence₋ existing #-}

-- ** instance helpers
foldMapListWith : ∀ {a b : Type} → (b → b → b) → b → (a → b) → List a → b
foldMapListWith comb e f []       = e
foldMapListWith comb e f (x ∷ xs) = comb (f x) (foldMapListWith comb e f xs)

foldMapList : ∀ {a b : Type} → ⦃ Monoid b ⦄ → (a → b) → List a → b
foldMapList = foldMapListWith _<>_ mempty

foldMapMaybeWith : ∀ {a b : Type} → (b → b → b) → b → (a → b) → Maybe a → b
foldMapMaybeWith comb e f = λ where
  Nothing  → e
  (Just x) → f x

foldMapMaybe : ∀ {a b : Type} → ⦃ Monoid b ⦄ → (a → b) → Maybe a → b
foldMapMaybe = foldMapMaybeWith _<>_ mempty

foldMapEitherWith : ∀ {a b c : Type} → (c → c → c) → c → (b → c) → Either a b → c
foldMapEitherWith comb e f = λ where
  (Left _)  → e
  (Right x) → f x

foldMapEither : ∀ {a b c : Type} → ⦃ Monoid c ⦄ → (b → c) → Either a b → c
foldMapEither = foldMapEitherWith _<>_ mempty

foldMapPairWith : ∀ {a b c : Type} → (c → c → c) → c → (b → c) → a × b → c
foldMapPairWith comb e f (x , y) = f y

foldMapPair : ∀ {a b c : Type} → ⦃ Monoid c ⦄ → (b → c) → a × b → c
foldMapPair = foldMapPairWith _<>_ mempty

-- ** instances
module Instances where
  instance
    open DefaultFoldable

    iDefaultFoldableList : DefaultFoldable List
    iDefaultFoldableList .foldMap = foldMapList

    iFoldableList : Foldable List
    iFoldableList = record {DefaultFoldable iDefaultFoldableList}

    iDefaultFoldableMaybe : DefaultFoldable Maybe
    iDefaultFoldableMaybe .foldMap = foldMapMaybe

    iFoldableMaybe : Foldable Maybe
    iFoldableMaybe = record {DefaultFoldable iDefaultFoldableMaybe}

    iDefaultFoldableEither : DefaultFoldable (Either a)
    iDefaultFoldableEither .foldMap = foldMapEither

    iFoldableEither : Foldable (Either a)
    iFoldableEither = record {DefaultFoldable iDefaultFoldableEither}

    iDefaultFoldablePair : DefaultFoldable (a ×_)
    iDefaultFoldablePair .foldMap = foldMapPair

    iFoldablePair : Foldable (a ×_)
    iFoldablePair = record {DefaultFoldable iDefaultFoldablePair}

open Instances public
