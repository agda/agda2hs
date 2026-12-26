module Haskell.Prim.Natural where

open import Agda.Builtin.Nat public renaming
  ( _==_ to eqNat
  ; _<_ to ltNat
  ; _+_ to addNat
  ; _-_ to monusNat
  ; _*_ to mulNat
  )
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.FromNat using (Number)
open import Agda.Builtin.Unit using (⊤)

open import Haskell.Prim
open import Haskell.Prim.Dec
open import Haskell.Prim.Eq
open import Haskell.Prim.EqLaw
open import Haskell.Prim.Refinement
open import Haskell.Prim.String
open import Haskell.Prim.Tuple

instance
  iNumberNat : Number Nat
  iNumberNat .Number.Constraint _ = ⊤
  iNumberNat .Number.fromNat n = n

suc-injective : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
suc-injective refl = refl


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
-- Recursion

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
-- Division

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
