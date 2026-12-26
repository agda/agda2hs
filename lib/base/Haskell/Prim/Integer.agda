module Haskell.Prim.Integer where

open import Haskell.Prim
open import Haskell.Prim.Enum using (errorEnumBounds)
open import Haskell.Prim.String

open import Haskell.Prelude.Integer public
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Natural using (divNat; recNat)
open import Haskell.Prelude.Num hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open Haskell.Prelude.Num.Instances
open Haskell.Prelude.Ord.Instances


@0 nonNegativeInteger : (x : Integer) → IsNonNegativeInteger x
nonNegativeInteger (pos _)    = tt
nonNegativeInteger (negsuc _) =
  error {i = errorEnumBounds} "negative"

unsafeIntegerToNat : Integer → Nat
unsafeIntegerToNat x = integerToNat x ⦃ nonNegativeInteger x ⦄

natToInteger : Nat → Integer
natToInteger n = fromNat n

succInteger : Integer → Integer
succInteger = _+ 1

predInteger : Integer → Integer
predInteger = _- 1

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
