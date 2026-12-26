
module Haskell.Prim.Enum where

open import Haskell.Prim
open import Haskell.Prim.Eq hiding (module Instances)
open import Haskell.Prim.Ord hiding (module Instances)
open import Haskell.Prim.Num hiding (module Instances)
open import Haskell.Prim.Bounded hiding (module Instances)
open import Haskell.Prim.Functor hiding (module Instances)
open import Haskell.Prim.Bool
open import Haskell.Prim.Either
open import Haskell.Prim.Int
open import Haskell.Prim.Integer
open import Haskell.Prim.List
open import Haskell.Prim.Maybe
open import Haskell.Prim.Tuple
open import Haskell.Prim.Word
open import Haskell.Prim.String
open import Haskell.Prim.RecNat using (recNat)


--------------------------------------------------------------------------------
-- Enum
--    Assumptions: unbounded enums have no constraints on their
--    operations and bounded enums should work on all values between
--    minBound and maxBound. Unbounded enums do not support enumFrom
--    and enumFromThen (since they return infinite lists).

@0 IfBoundedBelow : ∀ {@0 ℓ} {a : Type ℓ} → Maybe (BoundedBelow a) → (⦃ BoundedBelow a ⦄ → Type) → Type
IfBoundedBelow Nothing  k = ⊤
IfBoundedBelow (Just i) k = k ⦃ i ⦄

@0 IfBoundedAbove : ∀ {@0 ℓ} {a : Type ℓ} → Maybe (BoundedAbove a) → (⦃ BoundedAbove a ⦄ → Type) → Type
IfBoundedAbove Nothing  k = ⊤
IfBoundedAbove (Just i) k = k ⦃ i ⦄

record Enum {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  field
    BoundedBelowEnum : Maybe (BoundedBelow a)
    BoundedAboveEnum : Maybe (BoundedAbove a)
    fromEnum         : a → Int

  private
    @0 IsBoundedBelow : Type
    IsBoundedBelow = maybe ⊥ (λ _ → ⊤) BoundedBelowEnum

    @0 IsBoundedAbove : Type
    IsBoundedAbove = maybe ⊥ (λ _ → ⊤) BoundedAboveEnum

    @0 TrueIfLB : (⦃ BoundedBelow a ⦄ → Bool) → Type
    TrueIfLB C = IfBoundedBelow BoundedBelowEnum (IsTrue C)

    @0 TrueIfUB : (⦃ BoundedAbove a ⦄ → Bool) → Type
    TrueIfUB C = IfBoundedAbove BoundedAboveEnum (IsTrue C)

    @0 FalseIfLB : (⦃ BoundedBelow a ⦄ → Bool) → Type
    FalseIfLB C = IfBoundedBelow BoundedBelowEnum (IsFalse C)

    @0 FalseIfUB : (⦃ BoundedAbove a ⦄ → Bool) → Type
    FalseIfUB C = IfBoundedAbove BoundedAboveEnum (IsFalse C)

    minInt : ⦃ BoundedBelow a ⦄ → Int
    minInt ⦃ _ ⦄ = fromEnum minBound

    maxInt : ⦃ BoundedAbove a ⦄ → Int
    maxInt ⦃ _ ⦄ = fromEnum maxBound

  field
    toEnum : (n : Int) → @0 ⦃ TrueIfLB (minInt <= n) ⦄ → @0 ⦃ TrueIfUB (n <= maxInt) ⦄ → a
    succ   : (x : a) → @0 ⦃ FalseIfUB (fromEnum x == maxInt) ⦄ → a
    pred   : (x : a) → @0 ⦃ FalseIfLB (fromEnum x == minInt) ⦄ → a

    enumFrom       : @0 ⦃ IsBoundedAbove ⦄ → a → List a
    enumFromTo     : a → a → List a
    -- In the Prelude Enum instances `enumFromThenTo x x y` gives the
    -- infinite list of `x`s. The constraint is a little bit stronger than it needs to be,
    -- since it rules out different x and x₁ that maps to the same Int, but this saves us
    -- requiring an Eq instance for `a`, and it's not a terrible limitation to not be able to
    -- write [0, 2^64 .. 2^66].
    enumFromThenTo : (x x₁ : a) → @0 ⦃ IsFalse (fromEnum x == fromEnum x₁) ⦄ → a → List a
    enumFromThen   : @0 ⦃ IsBoundedBelow ⦄ → @0 ⦃ IsBoundedAbove ⦄ → (x x₁ : a) → @0 ⦃ IsFalse (fromEnum x == fromEnum x₁) ⦄ → List a

open Enum ⦃...⦄ public

{-# COMPILE AGDA2HS Enum existing-class #-}

-- ** Integer Enum helpers
-- These definitions are exposed so they can be tested independently of the
-- primitive class instance.  They avoid Nat pattern matching and the
-- primitive div-helper so that they can be copied verbatim by the
-- conformance test generator.

postulate
  errorEnumBounds : ⊥

divNat : Nat → Nat → Nat
divNat a b =
  if eqNat b 0
  then error {i = errorEnumBounds} "divide by zero"
  else case recNat (λ _ → Nat × Nat)
         (0 , monusNat b 1)
         (λ _ rec → case rec of λ where
           (k , j) → if eqNat j 0
                     then (addNat k 1 , monusNat b 1)
                     else (k , monusNat j 1))
         a of λ where
    (k , _) → k

@0 nonNegativeInteger : (x : Integer) → IsNonNegativeInteger x
nonNegativeInteger (pos _)    = tt
nonNegativeInteger (negsuc _) =
  error {i = errorEnumBounds} "negative"

unsafeIntegerToNat : Integer → Nat
unsafeIntegerToNat x = integerToNat x ⦃ nonNegativeInteger x ⦄

diff : Integer → Integer → Maybe Nat
diff a b = if a < b then Nothing else Just (unsafeIntegerToNat (a - b))

integerFromCount : Integer → Integer → Nat → List Integer
integerFromCount a step n =
  recNat (λ _ → Integer → List Integer)
    (λ _ → [])
    (λ _ rec x → x ∷ rec (x + step))
    n a

integerFromTo : Integer → Integer → List Integer
integerFromTo a b = maybe [] (integerFromCount a 1 ∘ suc) (diff b a)

integerFromThenTo : (a a₁ : Integer) → Integer → List Integer
integerFromThenTo a a₁ b =
  case compare a a₁ of λ where
    LT → maybe [] (λ d → integerFromCount a (a₁ - a) (suc (divNat d (unsafeIntegerToNat (a₁ - a))))) (diff b a)
    EQ → [] -- impossible
    GT → maybe [] (λ d → integerFromCount a (a₁ - a) (suc (divNat d (unsafeIntegerToNat (a - a₁))))) (diff a b)

-- ** Generic Enum helpers

fromTo : ∀ {a : Type} → (from : a → Integer) (to : Integer → a)
       → a → a → List a
fromTo from to x y = map to (integerFromTo (from x) (from y))

fromThenTo : ∀ {a : Type} → (from : a → Integer) (to : Integer → a)
           → (x x₁ : a) → a → List a
fromThenTo from to x x₁ y = map to (integerFromThenTo (from x) (from x₁) (from y))

-- ** Enum instance method helpers

minBoundInt : Int
minBoundInt = minBound

maxBoundInt : Int
maxBoundInt = maxBound

minBoundWord : Word
minBoundWord = minBound

maxBoundWord : Word
maxBoundWord = maxBound

fromEnumInteger : Integer → Int
fromEnumInteger = integerToInt

toEnumInteger : Int → Integer
toEnumInteger = intToInteger

succInteger : Integer → Integer
succInteger = _+ 1

predInteger : Integer → Integer
predInteger = _- 1

natToInteger : Nat → Integer
natToInteger n = fromNat n

fromEnumNat : Nat → Int
fromEnumNat n =
  if natToInteger n > 9223372036854775807
  then error {i = errorEnumBounds} "fromEnum: out of Int range"
  else integerToInt (natToInteger n)

toEnumNat : Int → Nat
toEnumNat n =
  if n < 0
  then error {i = errorEnumBounds} "toEnum: unexpected negative Int"
  else unsafeIntegerToNat (intToInteger n)

succNat : Nat → Nat
succNat n = suc n

predNatEnum : Nat → Nat
predNatEnum n = monusNat n 1

enumFromToNat : Nat → Nat → List Nat
enumFromToNat x y = fromTo natToInteger unsafeIntegerToNat x y

enumFromThenToNat : (x x₁ : Nat) → @0 ⦃ IsFalse (fromEnumNat x == fromEnumNat x₁) ⦄ → Nat → List Nat
enumFromThenToNat x x₁ y = fromThenTo natToInteger unsafeIntegerToNat x x₁ y

fromEnumInt : Int → Int
fromEnumInt x = integerToInt (intToInteger x)

toEnumInt : Int → Int
toEnumInt n = integerToInt (intToInteger n)

succInt : Int → Int
succInt x =
  if x == maxBoundInt
  then error {i = errorEnumBounds} "succ{Int}: maxBound"
  else integerToInt (intToInteger x + 1)

predInt : Int → Int
predInt x =
  if x == minBoundInt
  then error {i = errorEnumBounds} "pred{Int}: minBound"
  else integerToInt (intToInteger x - 1)

enumFromToInt : Int → Int → List Int
enumFromToInt x y = fromTo intToInteger integerToInt x y

enumFromThenToInt : (x x₁ : Int) → @0 ⦃ IsFalse (fromEnumInt x == fromEnumInt x₁) ⦄ → Int → List Int
enumFromThenToInt x x₁ y = fromThenTo intToInteger integerToInt x x₁ y

enumFromInt : Int → List Int
enumFromInt x = fromTo intToInteger integerToInt x maxBoundInt

enumFromThenInt : (x x₁ : Int) → @0 ⦃ IsFalse (fromEnumInt x == fromEnumInt x₁) ⦄ → List Int
enumFromThenInt x x₁ =
  if x < x₁ then fromThenTo intToInteger integerToInt x x₁ maxBoundInt
            else fromThenTo intToInteger integerToInt x x₁ minBoundInt

fromEnumWord : Word → Int
fromEnumWord x =
  if wordToInteger x > 9223372036854775807
  then error {i = errorEnumBounds} "fromEnum{Word}: out of Int range"
  else integerToInt (wordToInteger x)

toEnumWord : Int → Word
toEnumWord n =
  if n < 0
  then error {i = errorEnumBounds} "toEnum{Word}: negative tag"
  else integerToWord (intToInteger n)

succWord : Word → Word
succWord x =
  if x == maxBoundWord
  then error {i = errorEnumBounds} "succ{Word}: maxBound"
  else integerToWord (wordToInteger x + 1)

predWord : Word → Word
predWord x =
  if x == minBoundWord
  then error {i = errorEnumBounds} "pred{Word}: minBound"
  else integerToWord (wordToInteger x - 1)

enumFromToWord : Word → Word → List Word
enumFromToWord x y = fromTo wordToInteger integerToWord x y

enumFromThenToWord : (x x₁ : Word) → @0 ⦃ IsFalse (fromEnumWord x == fromEnumWord x₁) ⦄ → Word → List Word
enumFromThenToWord x x₁ y = fromThenTo wordToInteger integerToWord x x₁ y

enumFromWord : Word → List Word
enumFromWord x = fromTo wordToInteger integerToWord x maxBoundWord

enumFromThenWord : (x x₁ : Word) → @0 ⦃ IsFalse (fromEnumWord x == fromEnumWord x₁) ⦄ → List Word
enumFromThenWord x x₁ =
  if x < x₁ then fromThenTo wordToInteger integerToWord x x₁ maxBoundWord
            else fromThenTo wordToInteger integerToWord x x₁ minBoundWord

module Instances where
  instance
    iEnumInteger : Enum Integer
    iEnumInteger .BoundedBelowEnum  = Nothing
    iEnumInteger .BoundedAboveEnum  = Nothing
    iEnumInteger .fromEnum          = fromEnumInteger
    iEnumInteger .toEnum          n = toEnumInteger n
    iEnumInteger .succ            x = succInteger x
    iEnumInteger .pred            x = predInteger x
    iEnumInteger .enumFromTo        = integerFromTo
    iEnumInteger .enumFromThenTo x x₁ y = integerFromThenTo x x₁ y

  instance
    iEnumNat : Enum Nat
    iEnumNat .BoundedBelowEnum = Just it
    iEnumNat .BoundedAboveEnum = Nothing
    iEnumNat .fromEnum = fromEnumNat
    iEnumNat .toEnum n = toEnumNat n
    iEnumNat .succ n = succNat n
    iEnumNat .pred n = predNatEnum n
    iEnumNat .enumFromTo = enumFromToNat
    iEnumNat .enumFromThenTo = enumFromThenToNat

    iEnumInt : Enum Int
    iEnumInt .BoundedBelowEnum      = Just it
    iEnumInt .BoundedAboveEnum      = Just it
    iEnumInt .fromEnum              = fromEnumInt
    iEnumInt .toEnum         n      = toEnumInt n
    iEnumInt .succ           x      = succInt x
    iEnumInt .pred           x      = predInt x
    iEnumInt .enumFromTo     a b    = enumFromToInt a b
    iEnumInt .enumFromThenTo a a₁ b = enumFromThenToInt a a₁ b
    iEnumInt .enumFrom       a      = enumFromInt a
    iEnumInt .enumFromThen   a a₁   = enumFromThenInt a a₁

    iEnumWord : Enum Word
    iEnumWord .BoundedBelowEnum      = Just it
    iEnumWord .BoundedAboveEnum      = Just it
    iEnumWord .fromEnum              = fromEnumWord
    iEnumWord .toEnum         n      = toEnumWord n
    iEnumWord .succ           x      = succWord x
    iEnumWord .pred           x      = predWord x
    iEnumWord .enumFromTo     a b    = enumFromToWord a b
    iEnumWord .enumFromThenTo a a₁ b = enumFromThenToWord a a₁ b
    iEnumWord .enumFrom       a      = enumFromWord a
    iEnumWord .enumFromThen   a a₁   = enumFromThenWord a a₁

  private
    fromBool : Bool → Integer
    fromBool = if_then 1 else 0

    toBool : Integer → Bool
    toBool = _/= 0

  instance
    iEnumBool : Enum Bool
    iEnumBool .BoundedBelowEnum      = Just it
    iEnumBool .BoundedAboveEnum      = Just it
    iEnumBool .fromEnum              = integerToInt ∘ fromBool
    iEnumBool .toEnum         n      = toBool (intToInteger n)
    iEnumBool .succ           x      = toBool (fromBool x + 1)
    iEnumBool .pred           x      = toBool (fromBool x - 1)
    iEnumBool .enumFromTo     a b    = fromTo fromBool toBool a b
    iEnumBool .enumFromThenTo a a₁ b = fromThenTo fromBool toBool a a₁ b
    iEnumBool .enumFrom       a      = fromTo fromBool toBool a maxBound
    iEnumBool .enumFromThen   a a₁   =
      if a < a₁ then fromThenTo fromBool toBool a a₁ maxBound
                else fromThenTo fromBool toBool a a₁ minBound

  private
    fromOrdering : Ordering → Integer
    fromOrdering = λ where LT → 0; EQ → 1; GT → 2

    toOrdering : Integer → Ordering
    toOrdering = λ where (pos 0) → LT; (pos 1) → EQ; _ → GT

  instance
    iEnumOrdering : Enum Ordering
    iEnumOrdering .BoundedBelowEnum      = Just it
    iEnumOrdering .BoundedAboveEnum      = Just it
    iEnumOrdering .fromEnum              = integerToInt ∘ fromOrdering
    iEnumOrdering .toEnum         n      = toOrdering (intToInteger n)
    iEnumOrdering .succ           x      = toOrdering (fromOrdering x + 1)
    iEnumOrdering .pred           x      = toOrdering (fromOrdering x - 1)
    iEnumOrdering .enumFromTo     a b    = fromTo fromOrdering toOrdering a b
    iEnumOrdering .enumFromThenTo a a₁ b = fromThenTo fromOrdering toOrdering a a₁ b
    iEnumOrdering .enumFrom       a      = fromTo fromOrdering toOrdering a maxBound
    iEnumOrdering .enumFromThen   a a₁   =
      if a < a₁ then fromThenTo fromOrdering toOrdering a a₁ maxBound
                else fromThenTo fromOrdering toOrdering a a₁ minBound

  private
    fromUnit : ⊤ → Integer
    fromUnit _ = 0

    toUnit : Integer → ⊤
    toUnit _ = tt

  instance
    iEnumUnit : Enum ⊤
    iEnumUnit .BoundedBelowEnum      = Just it
    iEnumUnit .BoundedAboveEnum      = Just it
    iEnumUnit .fromEnum              = integerToInt ∘ fromUnit
    iEnumUnit .toEnum         n      = toUnit (intToInteger n)
    iEnumUnit .succ           x      = toUnit (fromUnit x + 1)
    iEnumUnit .pred           x      = toUnit (fromUnit x - 1)
    iEnumUnit .enumFromTo     a b    = fromTo fromUnit toUnit a b
    iEnumUnit .enumFromThenTo a a₁ b = fromThenTo fromUnit toUnit a a₁ b
    iEnumUnit .enumFrom       a      = fromTo fromUnit toUnit a maxBound
    iEnumUnit .enumFromThen   a a₁   =
      if a < a₁ then fromThenTo fromUnit toUnit a a₁ maxBound
                else fromThenTo fromUnit toUnit a a₁ minBound

  private
    fromChar : Char → Integer
    fromChar = pos ∘ c2n

    toChar : Integer → Char
    toChar = λ where (pos n) → primNatToChar n; _ → '_'

  instance
    iEnumChar : Enum Char
    iEnumChar .BoundedBelowEnum      = Just it
    iEnumChar .BoundedAboveEnum      = Just it
    iEnumChar .fromEnum              = integerToInt ∘ fromChar
    iEnumChar .toEnum         n      = toChar (intToInteger n)
    iEnumChar .succ           x      = toChar (fromChar x + 1)
    iEnumChar .pred           x      = toChar (fromChar x - 1)
    iEnumChar .enumFromTo     a b    = fromTo fromChar toChar a b
    iEnumChar .enumFromThenTo a a₁ b = fromThenTo fromChar toChar a a₁ b
    iEnumChar .enumFrom       a      = fromTo fromChar toChar a maxBound
    iEnumChar .enumFromThen   a a₁   =
      if a < a₁ then fromThenTo fromChar toChar a a₁ maxBound
                else fromThenTo fromChar toChar a a₁ minBound

    -- Missing:
    --  Enum Double  (can't go via Integer)

open Instances public
