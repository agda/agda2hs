{-# OPTIONS --sized-types #-}

module Haskell.Prelude.Sized where

open import Haskell.Prim.Thunk public

open import Haskell.Prelude public

open import Haskell.Extra.Delay public

delayUntil : ∀ {@0 i} → (p : a → Bool) → (f : a → a) → (x : a) → Delay a i
delayUntil p f x = if p x then now x else later (λ where .force → delayUntil p f (f x))

-- Terminates when @p@ holds after finitely many applications of @f@.
-- The result is witnessed by an erased @HasResult@ proof of the associated
-- 'Delay' computation.
until : (p : a → Bool) → (f : a → a) → (x : a)
      → {@0 y : a} → @0 ⦃ HasResult y (delayUntil p f x) ⦄ → a
until p f x {{pr}} = runDelay (delayUntil p f x) pr
