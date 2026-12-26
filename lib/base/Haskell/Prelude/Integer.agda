module Haskell.Prelude.Integer where

open import Haskell.Prim
open import Haskell.Prim.Integer public
open import Haskell.Prim.Natural
open import Haskell.Prim.Maybe
open import Haskell.Prim.String
open import Haskell.Prim.Eq
open import Haskell.Prim.Num hiding (module Instances)

{-|
The internal helpers 'negNat' and 'subNat' are defined using primitive Nat
operations so that they can be copied verbatim by the conformance test
generator.
-}
negNat : Nat → Integer
negNat n = if eqNat n 0 then integerFromNat 0 else integerNegate (integerFromNat n)

subNat : Nat → Nat → Integer
subNat n m = if ltNat n m then negNat (monusNat m n) else integerFromNat (monusNat n m)

--------------------------------------------------
-- Literals

instance
  iNumberInteger : Number Integer
  iNumberInteger .Number.Constraint _ = ⊤
  iNumberInteger .fromNat n = integerFromNat n

  iNegativeInteger : Negative Integer
  iNegativeInteger .Negative.Constraint _ = ⊤
  iNegativeInteger .fromNeg n = negNat n

--------------------------------------------------
-- Arithmetic

negateInteger : Integer → Integer
negateInteger x =
  if integerLt x 0
  then integerFromNat (integerAbsToNat x)
  else negNat (integerAbsToNat x)

addInteger : Integer → Integer → Integer
addInteger x y =
  if integerLt x 0
  then if integerLt y 0
       then integerNegate (integerFromNat (addNat (integerAbsToNat x) (integerAbsToNat y)))
       else subNat (integerAbsToNat y) (integerAbsToNat x)
  else if integerLt y 0
       then subNat (integerAbsToNat x) (integerAbsToNat y)
       else integerFromNat (addNat (integerAbsToNat x) (integerAbsToNat y))

subInteger : Integer → Integer → Integer
subInteger n m = addInteger n (negateInteger m)

mulInteger : Integer → Integer → Integer
mulInteger x y =
  if integerLt x 0
  then if integerLt y 0
       then integerFromNat (mulNat (integerAbsToNat x) (integerAbsToNat y))
       else negNat (mulNat (integerAbsToNat x) (integerAbsToNat y))
  else if integerLt y 0
       then negNat (mulNat (integerAbsToNat x) (integerAbsToNat y))
       else integerFromNat (mulNat (integerAbsToNat x) (integerAbsToNat y))

absInteger : Integer → Integer
absInteger x = integerFromNat (integerAbsToNat x)

signInteger : Integer → Integer
signInteger x =
  if integerLt x 0 then -1
  else if integerEq x 0 then 0 else 1

--------------------------------------------------
-- Comparisons

eqInteger : Integer → Integer → Bool
eqInteger x y =
  if integerLt x 0
  then if integerLt y 0
       then eqNat (integerAbsToNat x) (integerAbsToNat y)
       else False
  else if integerLt y 0
       then False
       else eqNat (integerAbsToNat x) (integerAbsToNat y)

ltInteger : Integer → Integer → Bool
ltInteger x y =
  if integerLt x 0
  then if integerLt y 0
       then ltNat (integerAbsToNat y) (integerAbsToNat x)
       else True
  else if integerLt y 0
       then False
       else ltNat (integerAbsToNat x) (integerAbsToNat y)

isNegativeInteger : Integer → Bool
isNegativeInteger x = ltInteger x 0

--------------------------------------------------
-- Show

showInteger : Integer → List Char
showInteger n = primStringToList (primShowInteger n)

------------------------------------------------------------------
-- Conversion and range helpers

@0 nonNegativeInteger : (x : Integer) → IsNonNegativeInteger x
nonNegativeInteger (pos _)    = tt
nonNegativeInteger (negsuc _) =
  error {i = errorEnumBounds} "negative"

unsafeIntegerToNat : Integer → Nat
unsafeIntegerToNat x = integerToNat x ⦃ nonNegativeInteger x ⦄

natToInteger : Nat → Integer
natToInteger = integerFromNat

succInteger : Integer → Integer
succInteger x = addInteger x (integerFromNat 1)

predInteger : Integer → Integer
predInteger x = subInteger x (integerFromNat 1)

diff : Integer → Integer → Maybe Nat
diff a b = if integerLt a b then Nothing else Just (unsafeIntegerToNat (subInteger a b))

integerFromCount : Integer → Integer → Nat → List Integer
integerFromCount a step n =
  recNat (λ _ → Integer → List Integer)
    (λ _ → [])
    (λ _ rec x → x ∷ rec (addInteger x step))
    n a

integerFromTo : Integer → Integer → List Integer
integerFromTo a b = maybe [] (integerFromCount a 1 ∘ suc) (diff b a)

integerFromThenTo : (a a₁ : Integer) → Integer → List Integer
integerFromThenTo a a₁ b =
  if integerLt a a₁ then
    maybe [] (λ d → integerFromCount a (subInteger a₁ a) (suc (divNat d (unsafeIntegerToNat (subInteger a₁ a))))) (diff b a)
  else if integerEq a a₁ then []
  else
    maybe [] (λ d → integerFromCount a (subInteger a₁ a) (suc (divNat d (unsafeIntegerToNat (subInteger a a₁))))) (diff a b)

--------------------------------------------------
-- Num helpers and instance

numPlusInteger : Integer → Integer → Integer
numPlusInteger = addInteger

numMinusInteger : Integer → Integer → Integer
numMinusInteger = subInteger

numTimesInteger : Integer → Integer → Integer
numTimesInteger = mulInteger

numNegateInteger : Integer → Integer
numNegateInteger = negateInteger

numAbsInteger : Integer → Integer
numAbsInteger = absInteger

numSignumInteger : Integer → Integer
numSignumInteger = signInteger

numFromIntegerInteger : Integer → Integer
numFromIntegerInteger n = n

instance
  iNumInteger : Num Integer
  iNumInteger .MinusOK _ _ = ⊤
  iNumInteger .NegateOK _          = ⊤
  iNumInteger .Num.FromIntegerOK _ = ⊤
  iNumInteger ._+_ x y             = numPlusInteger x y
  iNumInteger ._-_ x y             = numMinusInteger x y
  iNumInteger ._*_ x y             = numTimesInteger x y
  iNumInteger .negate x            = numNegateInteger x
  iNumInteger .abs x               = numAbsInteger x
  iNumInteger .signum x            = numSignumInteger x
  iNumInteger .fromInteger n       = numFromIntegerInteger n

instance
  iEqInteger : Eq Integer
  iEqInteger ._==_ = eqInteger
