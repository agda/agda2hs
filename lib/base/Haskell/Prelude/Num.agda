{-# OPTIONS --no-auto-inline #-}

module Haskell.Prelude.Num where

open import Haskell.Prim
open import Haskell.Prim.Double
open import Haskell.Prim.String

open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Semigroup hiding (module Instances)
open import Haskell.Prelude.Monoid hiding (module Instances)
open import Haskell.Prelude.Word
open import Haskell.Prelude.Int
open import Haskell.Prelude.Integer


--------------------------------------------------------------------------------
-- Num

record Num {@0 ℓ} (a : Type ℓ) : Type (lsuc ℓ) where
  infixl 6 _+_ _-_
  infixl 7 _*_
  field
    @0 MinusOK       : a → a → Type ℓ
    @0 NegateOK      : a → Type ℓ
    @0 FromIntegerOK : Integer → Type ℓ
    _+_           : a → a → a
    _-_           : (x y : a) → @0 ⦃ MinusOK x y ⦄ → a
    _*_           : a → a → a
    negate        : (x : a) → @0 ⦃ NegateOK x ⦄ → a
    abs           : a → a
    signum        : a → a
    fromInteger   : (n : Integer) → @0 ⦃ FromIntegerOK n ⦄ → a
    overlap ⦃ zeroOK ⦄ : FromIntegerOK (integerFromNat 0)
    overlap ⦃ oneOK ⦄  : FromIntegerOK (integerFromNat 1)

  record FromIntegerOK' (i : Integer) : Type ℓ where
    field
      @0 force : FromIntegerOK i

  numberFromNum : Number a
  numberFromNum .Number.Constraint n = FromIntegerOK' (integerFromNat n)
  numberFromNum .Number.fromNat n {{i}} = fromInteger (integerFromNat n) {{FromIntegerOK'.force i}}

open Num ⦃...⦄ public hiding (FromIntegerOK)

{-# COMPILE AGDA2HS Num existing-class #-}

-- | @subtract x y = y - x@.
subtract : ⦃ iNum : Num a ⦄ → (x y : a) → @0 ⦃ Num.MinusOK iNum y x ⦄ → a
subtract x y = y - x

-- | Double-specific implementations of the 'Num' methods, exposed so they can
-- be tested independently of the primitive class instance.
negateDouble : Double → Double
negateDouble x = primFloatNegate x

absDouble : Double → Double
absDouble x = if x < 0.0 then primFloatNegate x
              else if primFloatIsNegativeZero x then primFloatNegate x
              else x

signumDouble : Double → Double
signumDouble x = if primFloatIsNaN x then x
                 else case compare x 0.0 of λ where
                   LT → -1.0
                   EQ → x
                   GT → 1.0

-- ** Num instance method helpers
-- These definitions are exposed so they can be tested independently of the
-- primitive class instances.

-- Nat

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

-- Int

numPlusInt : Int → Int → Int
numPlusInt = addInt

numMinusInt : Int → Int → Int
numMinusInt = subInt

numTimesInt : Int → Int → Int
numTimesInt = mulInt

numNegateInt : Int → Int
numNegateInt = negateInt

numAbsInt : Int → Int
numAbsInt = absInt

numSignumInt : Int → Int
numSignumInt = signInt

numFromIntegerInt : Integer → Int
numFromIntegerInt = integerToInt

-- Integer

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

-- Word

numPlusWord : Word → Word → Word
numPlusWord = addWord

numMinusWord : Word → Word → Word
numMinusWord = subWord

numTimesWord : Word → Word → Word
numTimesWord = mulWord

numNegateWord : Word → Word
numNegateWord = negateWord

numAbsWord : Word → Word
numAbsWord x = x

numSignumWord : Word → Word
numSignumWord x = if eqWord x 0 then 0 else 1

numFromIntegerWord : Integer → Word
numFromIntegerWord = integerToWord

module Instances where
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

    iNumInt : Num Int
    iNumInt .MinusOK _ _         = ⊤
    iNumInt .NegateOK _          = ⊤
    iNumInt .Num.FromIntegerOK _ = ⊤
    iNumInt ._+_ x y             = numPlusInt x y
    iNumInt ._-_ x y             = numMinusInt x y
    iNumInt ._*_ x y             = numTimesInt x y
    iNumInt .negate x            = numNegateInt x
    iNumInt .abs x               = numAbsInt x
    iNumInt .signum x            = numSignumInt x
    iNumInt .fromInteger n       = numFromIntegerInt n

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

    iNumWord : Num Word
    iNumWord .MinusOK _ _         = ⊤
    iNumWord .NegateOK _          = ⊤
    iNumWord .Num.FromIntegerOK _ = ⊤
    iNumWord ._+_ x y             = numPlusWord x y
    iNumWord ._-_ x y             = numMinusWord x y
    iNumWord ._*_ x y             = numTimesWord x y
    iNumWord .negate x            = numNegateWord x
    iNumWord .abs x               = numAbsWord x
    iNumWord .signum x            = numSignumWord x
    iNumWord .fromInteger n       = numFromIntegerWord n

    iNumDouble : Num Double
    iNumDouble .MinusOK _ _         = ⊤
    iNumDouble .NegateOK _          = ⊤
    iNumDouble .Num.FromIntegerOK _ = ⊤
    iNumDouble ._+_ x y             = primFloatPlus x y
    iNumDouble ._-_ x y             = primFloatMinus x y
    iNumDouble ._*_ x y             = primFloatTimes x y
    iNumDouble .negate x            = negateDouble x
    iNumDouble .abs x               = absDouble x
    iNumDouble .signum x            = signumDouble x
    iNumDouble .fromInteger (pos    n) = fromNat n
    iNumDouble .fromInteger (negsuc n) = fromNeg (suc n)

open Instances public

open DefaultMonoid

-- ** MonoidSum and MonoidProduct method helpers
-- These mirror the fields of 'MonoidSum' and 'MonoidProduct' so they can be
-- tested independently of the primitive class instances.

monoidSumMempty : ⦃ Num a ⦄ → a
monoidSumMempty = fromInteger 0

monoidSumAppend : ⦃ Num a ⦄ → a → a → a
monoidSumAppend x y = x + y

monoidSumConcat : ⦃ Num a ⦄ → List a → a
monoidSumConcat [] = fromInteger 0
monoidSumConcat (x ∷ xs) = x + monoidSumConcat xs

monoidProductMempty : ⦃ Num a ⦄ → a
monoidProductMempty = fromInteger 1

monoidProductAppend : ⦃ Num a ⦄ → a → a → a
monoidProductAppend x y = x * y

monoidProductConcat : ⦃ Num a ⦄ → List a → a
monoidProductConcat [] = fromInteger 1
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
