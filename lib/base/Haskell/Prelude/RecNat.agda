module Haskell.Prelude.RecNat where

open import Haskell.Prim
open import Haskell.Prim.Dec
open import Haskell.Prim.Refinement
open import Haskell.Prim.EqLaw

open import Haskell.Prelude.Eq hiding (module Instances)
open Haskell.Prelude.Eq.Instances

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
