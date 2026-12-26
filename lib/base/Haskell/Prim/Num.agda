{-# OPTIONS --no-auto-inline #-}

module Haskell.Prim.Num where

open import Haskell.Prim
open import Haskell.Prim.Eq hiding (module Instances)
open import Haskell.Prim.Ord hiding (module Instances)
open import Haskell.Prim.Semigroup hiding (module Instances)
open import Haskell.Prim.Monoid hiding (module Instances)
open import Haskell.Prim.Word
open import Haskell.Prim.Int
open import Haskell.Prim.Integer
open import Haskell.Prim.Double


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
    overlap ⦃ zeroOK ⦄ : FromIntegerOK (pos 0)
    overlap ⦃ oneOK ⦄  : FromIntegerOK (pos 1)

  record FromIntegerOK' (i : Integer) : Type ℓ where
    field
      @0 force : FromIntegerOK i

  numberFromNum : Number a
  numberFromNum .Number.Constraint n = FromIntegerOK' (pos n)
  numberFromNum .Number.fromNat n {{i}} = fromInteger (pos n) {{FromIntegerOK'.force i}}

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

module Instances where
  instance
    iNumNat : Num Nat
    iNumNat .MinusOK n m      = IsFalse (ltNat n m)
    iNumNat .NegateOK 0       = ⊤
    iNumNat .NegateOK (suc _) = ⊥
    iNumNat .Num.FromIntegerOK (negsuc _) = ⊥
    iNumNat .Num.FromIntegerOK (pos _) = ⊤
    iNumNat ._+_ n m = addNat n m
    iNumNat ._-_ n m = monusNat n m
    iNumNat ._*_ n m = mulNat n m
    iNumNat .negate n = n
    iNumNat .abs    n = n
    iNumNat .signum 0       = 0
    iNumNat .signum (suc n) = 1
    iNumNat .fromInteger (pos n) = n
    iNumNat .fromInteger (negsuc _) ⦃ () ⦄

    iNumInt : Num Int
    iNumInt .MinusOK _ _         = ⊤
    iNumInt .NegateOK _          = ⊤
    iNumInt .Num.FromIntegerOK _ = ⊤
    iNumInt ._+_ x y             = addInt x y
    iNumInt ._-_ x y             = subInt x y
    iNumInt ._*_ x y             = mulInt x y
    iNumInt .negate x            = negateInt x
    iNumInt .abs x               = absInt x
    iNumInt .signum x            = signInt x
    iNumInt .fromInteger n       = integerToInt n

    iNumInteger : Num Integer
    iNumInteger .MinusOK _ _ = ⊤
    iNumInteger .NegateOK _          = ⊤
    iNumInteger .Num.FromIntegerOK _ = ⊤
    iNumInteger ._+_ x y             = addInteger x y
    iNumInteger ._-_ x y             = subInteger x y
    iNumInteger ._*_ x y             = mulInteger x y
    iNumInteger .negate x            = negateInteger x
    iNumInteger .abs x               = absInteger x
    iNumInteger .signum x            = signInteger x
    iNumInteger .fromInteger n       = n

    iNumWord : Num Word
    iNumWord .MinusOK _ _         = ⊤
    iNumWord .NegateOK _          = ⊤
    iNumWord .Num.FromIntegerOK _ = ⊤
    iNumWord ._+_ x y             = addWord x y
    iNumWord ._-_ x y             = subWord x y
    iNumWord ._*_ x y             = mulWord x y
    iNumWord .negate x            = negateWord x
    iNumWord .abs x               = x
    iNumWord .signum x            = if x == 0 then 0 else 1
    iNumWord .fromInteger n       = integerToWord n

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

MonoidSum : ⦃ iNum : Num a ⦄ → Monoid a
MonoidSum = record {DefaultMonoid (λ where
  .mempty      → fromInteger 0
  .super ._<>_ → _+_
 )}

MonoidProduct : ⦃ iNum : Num a ⦄ → Monoid a
MonoidProduct = record {DefaultMonoid (λ where
  .mempty      → fromInteger 1
  .super ._<>_ → _*_
 )}
