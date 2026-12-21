
module Haskell.Prim.Tuple where

open import Haskell.Prim

--------------------------------------------------
-- Tuples

infix 3 _×_ _×_×_

infix -1 _,_ _,_,_

record _×_ {@0 ℓ} (a b : Type ℓ) : Type ℓ where
  constructor _,_
  field
    fst : a
    snd : b
open _×_ public

{-# COMPILE AGDA2HS _×_ tuple #-}

record _×_×_ {@0 ℓ} (a b c : Type ℓ) : Type ℓ where
  no-eta-equality; pattern
  constructor _,_,_
  field
    fst3 : a
    snd3 : b
    thd3 : c

{-# COMPILE AGDA2HS _×_×_ tuple #-}

uncurry : ∀ {@0 ℓ₁ ℓ₂} {@0 a b : Type ℓ₁} {@0 c : Type ℓ₂}
        → (a → b → c) → a × b → c
uncurry f (x , y) = f x y

curry : ∀ {@0 ℓ₁ ℓ₂} {@0 a b : Type ℓ₁} {@0 c : Type ℓ₂}
      → (a × b → c) → a → b → c
curry f x y = f (x , y)

first : ∀ {@0 ℓ} {@0 a b c : Type ℓ} → (a → b) → a × c → b × c
first f (x , y) = f x , y

second : ∀ {@0 ℓ} {@0 a b c : Type ℓ} → (a → b) → c × a → c × b
second f (x , y) = x , f y

_***_ : ∀ {@0 ℓ} {@0 a b c d : Type ℓ} → (a → b) → (c → d) → a × c → b × d
(f *** g) (x , y) = f x , g y
