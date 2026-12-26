
module Haskell.Prelude.Tuple where

open import Haskell.Prim

--------------------------------------------------
-- Tuples

infix 3 _×_ _×_×_

infix -1 _,_ _,_,_

record _×_ {@0 ℓ₁ ℓ₂} (a : Type ℓ₁) (b : Type ℓ₂) : Type (ℓ₁ ⊔ ℓ₂) where
  constructor _,_
  field
    fst : a
    snd : b
open _×_ public

{-# COMPILE AGDA2HS _×_ tuple #-}

record _×_×_ {@0 ℓ₁ ℓ₂ ℓ₃} (a : Type ℓ₁) (b : Type ℓ₂) (c : Type ℓ₃) : Type (ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃) where
  no-eta-equality; pattern
  constructor _,_,_
  field
    fst3 : a
    snd3 : b
    thd3 : c

{-# COMPILE AGDA2HS _×_×_ tuple #-}

uncurry : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
        → (a → b → c) → a × b → c
uncurry f (x , y) = f x y

curry : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
      → (a × b → c) → a → b → c
curry f x y = f (x , y)
