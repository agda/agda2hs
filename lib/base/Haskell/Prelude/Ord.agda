
module Haskell.Prelude.Ord where

open import Haskell.Prim
open import Haskell.Prim.Double

open import Haskell.Prelude.Char using (c2n)
open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Semigroup hiding (module Instances)
open import Haskell.Prelude.Monoid hiding (module Instances)
open import Haskell.Prelude.Bool
open import Haskell.Prelude.Int
open import Haskell.Prelude.Word
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Either
open import Haskell.Prelude.RecNat using (recNat)


--------------------------------------------------------------------------------
-- Ordering

data Ordering : Type where
  LT EQ GT : Ordering

instance
  iEqOrdering : Eq Ordering
  iEqOrdering ._==_ LT LT = True
  iEqOrdering ._==_ EQ EQ = True
  iEqOrdering ._==_ GT GT = True
  iEqOrdering ._==_ _  _  = False

  iSemigroupOrdering : Semigroup Ordering
  iSemigroupOrdering ._<>_ LT _ = LT
  iSemigroupOrdering ._<>_ EQ o = o
  iSemigroupOrdering ._<>_ GT _ = GT

  iMonoidOrdering : Monoid Ordering
  iMonoidOrdering = record {DefaultMonoid (record {mempty = EQ})}


--------------------------------------------------------------------------------
-- Ord

record Ord {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    compare : a → a → Ordering
    _<_  : a → a → Bool
    _>_  : a → a → Bool
    _>=_ : a → a → Bool
    _<=_ : a → a → Bool
    max  : a → a → a
    min  : a → a → a
    overlap ⦃ super ⦄ : Eq a

  infix 4 _<_ _>_ _<=_ _>=_

-- ** OrdFromCompare method helpers

maxFromCompare : ∀ {@0 ℓ} {a : Type ℓ} → (a → a → Ordering) → a → a → a
maxFromCompare cmp x y = if cmp x y == LT then y else x

minFromCompare : ∀ {@0 ℓ} {a : Type ℓ} → (a → a → Ordering) → a → a → a
minFromCompare cmp x y = if cmp x y == GT then y else x

record OrdFromCompare {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    compare : a → a → Ordering
    overlap ⦃ super ⦄ : Eq a

  _<_  : a → a → Bool
  x < y = compare x y == LT

  _>_  : a → a → Bool
  x > y = compare x y == GT

  _>=_ : a → a → Bool
  x >= y = compare x y /= LT

  _<=_ : a → a → Bool
  x <= y = compare x y /= GT

  max  : a → a → a
  max x y = maxFromCompare compare x y

  min  : a → a → a
  min x y = minFromCompare compare x y

-- | Default 'max' and 'min' implementations derived from '<' and '=='.
maxFromLessThan : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → (a → a → Bool) → a → a → a
maxFromLessThan lt x y = if lt x y || x == y then y else x

minFromLessThan : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → (a → a → Bool) → a → a → a
minFromLessThan lt x y = if lt x y || x == y then x else y

-- ** OrdFromLessThan method helpers

compareFromLt : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → (a → a → Bool) → a → a → Ordering
compareFromLt lt x y = if lt x y then LT else if x == y then EQ else GT

gtFromLt : ∀ {@0 ℓ} {a : Type ℓ} → (a → a → Bool) → a → a → Bool
gtFromLt lt x y = lt y x

gteFromLt : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → (a → a → Bool) → a → a → Bool
gteFromLt lt x y = lt y x || x == y

lteFromLt : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Eq a ⦄ → (a → a → Bool) → a → a → Bool
lteFromLt lt x y = lt x y || x == y

record OrdFromLessThan {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    _<_ : a → a → Bool
    overlap ⦃ super ⦄ : Eq a

  compare : a → a → Ordering
  compare x y = compareFromLt _<_ x y

  _>_  : a → a → Bool
  x > y = gtFromLt _<_ x y

  _>=_ : a → a → Bool
  x >= y = gteFromLt _<_ x y

  _<=_ : a → a → Bool
  x <= y = lteFromLt _<_ x y

  max  : a → a → a
  max x y = maxFromLessThan _<_ x y

  min  : a → a → a
  min x y = minFromLessThan _<_ x y

open Ord ⦃...⦄ public
{-# COMPILE AGDA2HS Ord existing-class #-}

-- ** Nat ordering helpers

maxNat : Nat → Nat → Nat
maxNat = recNat (λ _ → Nat → Nat)
  (λ y → y)
  (λ m rec y → if eqNat y 0 then suc m else suc (rec (monusNat y 1)))

minNat : Nat → Nat → Nat
minNat = recNat (λ _ → Nat → Nat)
  (λ _ → zero)
  (λ _ rec y → if eqNat y 0 then zero else suc (rec (monusNat y 1)))

-- ** Ord instance method helpers
-- These definitions are exposed so they can be tested independently of the
-- primitive class instances.

compareList : ⦃ Ord a ⦄ → List a → List a → Ordering
compareList []       []       = EQ
compareList []       (_ ∷ _)  = LT
compareList (_ ∷ _)  []       = GT
compareList (x ∷ xs) (y ∷ ys) = compare x y <> compareList xs ys

compareBool : Bool → Bool → Ordering
compareBool False True  = LT
compareBool True  False = GT
compareBool _     _     = EQ

lessThanChar : Char → Char → Bool
lessThanChar x y = ltNat (c2n x) (c2n y)

compareTuple2 : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → a × b → a × b → Ordering
compareTuple2 (x1 , y1) (x2 , y2) = compare x1 x2 <> compare y1 y2

compareTuple3 : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → ⦃ Ord c ⦄ → a × b × c → a × b × c → Ordering
compareTuple3 (x1 , y1 , z1) (x2 , y2 , z2) =
  compare x1 x2 <> compare y1 y2 <> compare z1 z2

compareMaybe : ⦃ Ord a ⦄ → Maybe a → Maybe a → Ordering
compareMaybe Nothing  Nothing  = EQ
compareMaybe Nothing  (Just _) = LT
compareMaybe (Just _) Nothing  = GT
compareMaybe (Just x) (Just y) = compare x y

compareEither : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → Either a b → Either a b → Ordering
compareEither (Left  x) (Left  y) = compare x y
compareEither (Left  _) (Right _) = LT
compareEither (Right _) (Left  _) = GT
compareEither (Right x) (Right y) = compare x y

compareOrdering : Ordering → Ordering → Ordering
compareOrdering LT LT = EQ
compareOrdering LT _  = LT
compareOrdering _  LT = GT
compareOrdering EQ EQ = EQ
compareOrdering EQ GT = LT
compareOrdering GT EQ = GT
compareOrdering GT GT = EQ

module Instances where
  instance
    iOrdFromLessThanNat : OrdFromLessThan Nat
    iOrdFromLessThanNat .OrdFromLessThan._<_ = ltNat

    iOrdNat : Ord Nat
    iOrdNat = record
      { OrdFromLessThan iOrdFromLessThanNat
      ; max = maxNat
      ; min = minNat
      }

    iOrdFromLessThanInteger : OrdFromLessThan Integer
    iOrdFromLessThanInteger .OrdFromLessThan._<_ = ltInteger

    iOrdInteger : Ord Integer
    iOrdInteger = record {OrdFromLessThan iOrdFromLessThanInteger}

    iOrdFromLessThanInt : OrdFromLessThan Int
    iOrdFromLessThanInt .OrdFromLessThan._<_ = ltInt

    iOrdInt : Ord Int
    iOrdInt = record {OrdFromLessThan iOrdFromLessThanInt}

    iOrdFromLessThanWord : OrdFromLessThan Word
    iOrdFromLessThanWord .OrdFromLessThan._<_ = ltWord

    iOrdWord : Ord Word
    iOrdWord = record {OrdFromLessThan iOrdFromLessThanWord}

    iOrdFromLessThanDouble : OrdFromLessThan Double
    iOrdFromLessThanDouble .OrdFromLessThan._<_ = primFloatLess

    iOrdDouble : Ord Double
    iOrdDouble = record {OrdFromLessThan iOrdFromLessThanDouble}

    iOrdFromLessThanChar : OrdFromLessThan Char
    iOrdFromLessThanChar .OrdFromLessThan._<_ = lessThanChar

    iOrdChar : Ord Char
    iOrdChar = record {OrdFromLessThan iOrdFromLessThanChar}

    iOrdFromCompareBool : OrdFromCompare Bool
    iOrdFromCompareBool .OrdFromCompare.compare = compareBool

    iOrdBool : Ord Bool
    iOrdBool = record {OrdFromCompare iOrdFromCompareBool}

    iOrdFromCompareUnit : OrdFromCompare ⊤
    iOrdFromCompareUnit .OrdFromCompare.compare = λ _ _ → EQ

    iOrdUnit : Ord ⊤
    iOrdUnit = record {OrdFromCompare iOrdFromCompareUnit}

    iOrdFromCompareTuple₂ : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → OrdFromCompare (a × b)
    iOrdFromCompareTuple₂ .OrdFromCompare.compare = compareTuple2

    iOrdTuple₂ : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → Ord (a × b)
    iOrdTuple₂ = record {OrdFromCompare iOrdFromCompareTuple₂}

    iOrdFromCompareTuple₃ : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → ⦃ Ord c ⦄ → OrdFromCompare (a × b × c)
    iOrdFromCompareTuple₃ .OrdFromCompare.compare = compareTuple3

    iOrdTuple₃ : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → ⦃ Ord c ⦄ → Ord (a × b × c)
    iOrdTuple₃ = record {OrdFromCompare iOrdFromCompareTuple₃}

    iOrdFromCompareList : ⦃ Ord a ⦄ → OrdFromCompare (List a)
    iOrdFromCompareList .OrdFromCompare.compare = compareList

    iOrdList : ⦃ Ord a ⦄ → Ord (List a)
    iOrdList = record {OrdFromCompare iOrdFromCompareList}

    iOrdFromCompareMaybe : ⦃ Ord a ⦄ → OrdFromCompare (Maybe a)
    iOrdFromCompareMaybe .OrdFromCompare.compare = compareMaybe

    iOrdMaybe : ⦃ Ord a ⦄ → Ord (Maybe a)
    iOrdMaybe = record {OrdFromCompare iOrdFromCompareMaybe}

    iOrdFromCompareEither : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → OrdFromCompare (Either a b)
    iOrdFromCompareEither .OrdFromCompare.compare = compareEither

    iOrdEither : ⦃ Ord a ⦄ → ⦃ Ord b ⦄ → Ord (Either a b)
    iOrdEither = record {OrdFromCompare iOrdFromCompareEither}

    iOrdFromCompareOrdering : OrdFromCompare Ordering
    iOrdFromCompareOrdering .OrdFromCompare.compare = compareOrdering

    iOrdOrdering : Ord Ordering
    iOrdOrdering = record {OrdFromCompare iOrdFromCompareOrdering}

open Instances public
