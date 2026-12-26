module Haskell.Prelude.Natural where

open import Haskell.Prim
open import Haskell.Prim.Bounded
open import Haskell.Prim.Dec
open import Haskell.Prim.Enum
open import Haskell.Prim.EqLaw
open import Haskell.Prim.Integral
open import Haskell.Prim.Real
open import Haskell.Prim.Refinement
open import Haskell.Prim.String

open import Haskell.Prelude.Bool
open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Int
open import Haskell.Prelude.Integer
open import Haskell.Prelude.List
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Num hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Show hiding (module Instances)
open import Haskell.Prelude.Tuple

open Haskell.Prelude.Eq.Instances
open Haskell.Prelude.Num.Instances
open Haskell.Prelude.Ord.Instances


--------------------------------------------------------------------------------
-- Eq and Eq laws

instance
  iEqNat : Eq Nat
  iEqNat ._==_ = eqNat

private
  cong-suc : ∀ {x y : Nat} → x ≡ y → suc x ≡ suc y
  cong-suc refl = refl

instance
  iLawfulEqNat : IsLawfulEq Nat
  iLawfulEqNat .isEquality zero    zero    = refl
  iLawfulEqNat .isEquality zero    (suc _) = λ ()
  iLawfulEqNat .isEquality (suc _) zero    = λ ()
  iLawfulEqNat .isEquality (suc x) (suc y) = mapReflects
    cong-suc
    suc-injective
    (isEquality x y)


--------------------------------------------------------------------------------
-- Natural recursion

private
  absurd0 : {@0 A : Type} → @0 ⊥ → A
  absurd0 ()

-- | The predecessor of a nonzero natural number, together with a proof
-- that the original number is its successor.
predNat : (n : Nat) → @0 (n ≡ 0 → ⊥) → ∃ Nat λ m → n ≡ suc m
predNat (suc m) _ = m ⟨ refl ⟩
predNat zero neq  = absurd0 (neq refl)

-- | A recursor for natural numbers, as suggested in issue #385.
recNat : (a : @0 Nat → Type)
       → (z : a 0)
       → (s : (m : Nat) → a m → a (suc m))
       → (n : Nat) → a n
recNat a z s n = ifDec (n ≟ 0)
  (λ where {{refl}} → z)
  (λ {{n≠0}} →
    case predNat n n≠0 of λ where
      (m ⟨ refl ⟩) → s m (recNat a z s m))


--------------------------------------------------------------------------------
-- Num helpers and instance

numPlusNat : Nat → Nat → Nat
numPlusNat = addNat

numMinusNat : (x y : Nat) → @0 ⦃ IsFalse (ltNat x y) ⦄ → Nat
numMinusNat x y = monusNat x y

numTimesNat : Nat → Nat → Nat
numTimesNat = mulNat

numNegateNat : Nat → Nat
numNegateNat n = n

numAbsNat : Nat → Nat
numAbsNat n = n

numSignumNat : Nat → Nat
numSignumNat n = if eqNat n 0 then 0 else 1

postulate
  errorNumFromIntegerNat : ⊥

numFromIntegerNat : Integer → Nat
numFromIntegerNat n =
  if integerLt n 0
  then error {i = errorNumFromIntegerNat} "fromInteger{Nat}: negative"
  else integerAbsToNat n

instance
  iNumNat : Num Nat
  iNumNat .MinusOK n m      = IsFalse (ltNat n m)
  iNumNat .NegateOK 0       = ⊤
  iNumNat .NegateOK (suc _) = ⊥
  iNumNat .Num.FromIntegerOK (negsuc _) = ⊥
  iNumNat .Num.FromIntegerOK (pos _) = ⊤
  iNumNat ._+_ x y = numPlusNat x y
  iNumNat ._-_ x y = numMinusNat x y
  iNumNat ._*_ x y = numTimesNat x y
  iNumNat .negate x = numNegateNat x
  iNumNat .abs    x = numAbsNat x
  iNumNat .signum x = numSignumNat x
  iNumNat .fromInteger n = numFromIntegerNat n


--------------------------------------------------------------------------------
-- Ord helpers and instance

maxNat : Nat → Nat → Nat
maxNat = recNat (λ _ → Nat → Nat)
  (λ y → y)
  (λ m rec y → if eqNat y 0 then suc m else suc (rec (monusNat y 1)))

minNat : Nat → Nat → Nat
minNat = recNat (λ _ → Nat → Nat)
  (λ _ → zero)
  (λ _ rec y → if eqNat y 0 then zero else suc (rec (monusNat y 1)))

instance
  iOrdFromLessThanNat : OrdFromLessThan Nat
  iOrdFromLessThanNat .OrdFromLessThan._<_ = ltNat

  iOrdNat : Ord Nat
  iOrdNat = record
    { OrdFromLessThan iOrdFromLessThanNat
    ; max = maxNat
    ; min = minNat
    }


--------------------------------------------------------------------------------
-- Enum helpers and instance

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

fromTo : ∀ {a : Type} → (from : a → Integer) (to : Integer → a)
       → a → a → List a
fromTo from to x y = map to (integerFromTo (from x) (from y))

fromThenTo : ∀ {a : Type} → (from : a → Integer) (to : Integer → a)
           → (x x₁ : a) → a → List a
fromThenTo from to x x₁ y = map to (integerFromThenTo (from x) (from x₁) (from y))

natToInteger : Nat → Integer
natToInteger n = fromNat n

fromEnumNat : Nat → Int
fromEnumNat n =
  if natToInteger n > intToInteger maxBoundInt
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

instance
  iBoundedBelowNat : BoundedBelow Nat
  iBoundedBelowNat .minBound = 0

  iEnumNat : Enum Nat
  iEnumNat .BoundedBelowEnum = Just it
  iEnumNat .BoundedAboveEnum = Nothing
  iEnumNat .fromEnum = fromEnumNat
  iEnumNat .toEnum n = toEnumNat n
  iEnumNat .succ n = succNat n
  iEnumNat .pred n = predNatEnum n
  iEnumNat .enumFromTo = enumFromToNat
  iEnumNat .enumFromThenTo = enumFromThenToNat


--------------------------------------------------------------------------------
-- Show helpers and instances

showNat : Nat → String
showNat = primStringToList ∘ primShowNat

instance
  iShow₂Nat : Show₂ Nat
  iShow₂Nat .Show₂.show = showNat

  iShowNat : Show Nat
  iShowNat = record {Show₂ iShow₂Nat}


--------------------------------------------------------------------------------
-- Integral helpers and instance

instance
  postulate iIntegralNat : Integral Nat

@0 absNonNegative : (x : Integer) → IsNonNegativeInteger (if x < 0 then negate x else x)
absNonNegative (pos _)    = tt
absNonNegative (negsuc _) = tt

absPos : Integer → Nat
absPos x = integerToNat (if x < 0 then negate x else x) ⦃ absNonNegative x ⦄

evenNat : Nat → Bool
evenNat n = eqNat (mod n 2) 0

oddNat : Nat → Bool
oddNat n = not (evenNat n)

evenInteger : Integer → Bool
evenInteger x = evenNat (absPos x)

oddInteger : Integer → Bool
oddInteger x = oddNat (absPos x)

natToNum : ⦃ Num a ⦄ → Nat → a
natToNum = recNat (λ _ → _) (fromInteger 0) (λ _ acc → fromInteger 1 + acc)

gcdNatGo : Nat → Nat → Nat → Nat
gcdNatGo = recNat (λ _ → Nat → Nat → Nat)
  (λ x y → x)
  (λ _ rec x y → if eqNat y 0 then x else rec y (mod x y))

gcdNat : Nat → Nat → Nat
gcdNat x y = if ltNat x y then gcdNatGo (addNat x y) y x
                          else gcdNatGo (addNat x y) x y

quotNat : Nat → Nat → Nat
quotNat x y = if eqNat y 0 then 0 else div x y

lcmNat : Nat → Nat → Nat
lcmNat x y = if eqNat x 0 then 0
             else if eqNat y 0 then 0
             else quotNat (mulNat x y) (gcdNat x y)

powNat : ⦃ Num a ⦄ → a → Nat → a
powNat x = recNat (λ _ → _) (fromInteger 1) (λ _ acc → x * acc)


--------------------------------------------------------------------------------
-- Real instance

instance
  postulate iRealNat : Real Nat
