{-# OPTIONS --erasure #-}

module Issue472 where

open import Haskell.Prelude

private variable
  @0 n : Nat

data Vec (a : Type) : @0 Nat → Type where
  []  : Vec a zero
  _∷_ : a → Vec a n → Vec a (suc n)
{-# COMPILE AGDA2HS Vec to List #-}

emptyVec : Vec a 0
emptyVec = []
{-# COMPILE AGDA2HS emptyVec #-}

data Fin : @0 Nat → Type where
  zero : Fin (suc n)
  suc  : Fin n → Fin (suc n)
{-# COMPILE AGDA2HS Fin to Nat #-}

fzero : Fin 1
fzero = zero
{-# COMPILE AGDA2HS fzero #-}
