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

instance
  iNumberNat : Number Nat
  iNumberNat .Number.Constraint _ = ⊤
  iNumberNat .Number.fromNat n = n

suc-injective : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
suc-injective refl = refl
