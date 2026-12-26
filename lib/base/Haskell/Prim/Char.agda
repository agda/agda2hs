module Haskell.Prim.Char where

open import Haskell.Prim
open import Haskell.Prim.Natural
open import Haskell.Prim.Int using (2⁶³; Int; int64; IsNonNegativeInt; isNegativeInt; maxIntNat; unsafeIntToNat)
open import Haskell.Prim.Word using (2⁶⁴; w2n-n2w)

import Agda.Builtin.Char
open Agda.Builtin.Char using (Char; primCharToNat)

-- | Trusted primitive corresponding to Haskell's 'fromEnum' on 'Char'.
-- The Agda implementation uses the builtin 'primCharToNat' together with
-- the 'Int' representation so that it reduces on closed characters.
primCharToInt : Char → Int
primCharToInt c = int64 (n2w (primCharToNat c))

postulate
  -- Character codes are bounded (they are at most 0x10FFFF, hence below 2⁶³).
  primCharToNat-bounded : ∀ c → IsTrue (ltNat (primCharToNat c) 2⁶³)

-- | Convert a 'Char' to its code point as a 'Nat'.
-- This is composed of two primitives so that each maps directly to a single
-- Haskell function: 'fromEnum' and 'fromIntegral'.
c2n : Char → Nat
c2n c = unsafeIntToNat (primCharToInt c)
{-# COMPILE AGDA2HS c2n inline #-}

private
  eq-subst : ∀ {a : Type} (P : a → Type) {x y : a} → x ≡ y → P x → P y
  eq-subst P refl z = z

  eq-sym : ∀ {a : Type} {x y : a} → x ≡ y → y ≡ x
  eq-sym refl = refl

  ltNat-trans : ∀ {a b c : Nat}
              → IsTrue (ltNat a b) → IsTrue (ltNat b c) → IsTrue (ltNat a c)
  ltNat-trans {zero} {suc b} {suc c} _ _ = itsTrue
  ltNat-trans {zero} {zero} () _
  ltNat-trans {zero} {suc b} {zero} _ ()
  ltNat-trans {suc a} {zero} {c} () _
  ltNat-trans {suc a} {suc b} {zero} _ ()
  ltNat-trans {suc a} {suc b} {suc c} p q = ltNat-trans {a} {b} {c} p q

  ltNat-not-suc : ∀ {m n : Nat} → IsTrue (ltNat n m) → ltNat m (suc n) ≡ False
  ltNat-not-suc {zero} {n} ()
  ltNat-not-suc {suc m} {zero} _ = refl
  ltNat-not-suc {suc m} {suc n} p = ltNat-not-suc {m} {n} p

  ltNat-maxIntNat-false : ∀ n → IsTrue (ltNat n 2⁶³) → ltNat maxIntNat n ≡ False
  ltNat-maxIntNat-false zero _ = refl
  ltNat-maxIntNat-false (suc n) p = ltNat-not-suc {maxIntNat} {n} p

  primCharToNat-bounded64 : ∀ c → IsTrue (ltNat (primCharToNat c) 2⁶⁴)
  primCharToNat-bounded64 c =
    ltNat-trans {a = primCharToNat c} {b = 2⁶³} {c = 2⁶⁴}
      (primCharToNat-bounded c) itsTrue

  primCharToInt-isNegative : ∀ c → isNegativeInt (primCharToInt c) ≡ False
  primCharToInt-isNegative c =
    eq-subst (λ k → ltNat maxIntNat k ≡ False)
      (eq-sym (w2n-n2w (primCharToNat c) (primCharToNat-bounded64 c)))
      (ltNat-maxIntNat-false (primCharToNat c) (primCharToNat-bounded c))

  if-false : ∀ b {E : Type} → b ≡ False → (if b then E else ⊤)
  if-false .False refl = tt

primCharToInt-nonnegative : ∀ c → IsNonNegativeInt (primCharToInt c)
primCharToInt-nonnegative c =
  if-false (isNegativeInt (primCharToInt c)) (primCharToInt-isNegative c)

c2n-correct : ∀ c → c2n c ≡ primCharToNat c
c2n-correct c =
  w2n-n2w (primCharToNat c) (primCharToNat-bounded64 c)
