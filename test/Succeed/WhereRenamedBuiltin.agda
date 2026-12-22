open import Haskell.Prelude
open import Agda.Builtin.Nat renaming (_-_ to monusNat; _+_ to addNat; _*_ to mulNat)

-- A renamed builtin (`monusNat` is `Agda.Builtin.Nat._-_`) used inside a
-- `where`-block used to be compiled under its concrete name instead of the
-- name of the original definition (see Issue #529).

test : Nat → Nat → Nat
test a b = asd
  where
    asd = monusNat a b

testArgs : Nat → Nat → Nat
testArgs a b = asd a b
  where
    asd : Nat → Nat → Nat
    asd x y = monusNat (addNat x y) (mulNat x y)

testNested : Nat → Nat → Nat
testNested a b = outer a b
  where
    outer : Nat → Nat → Nat
    outer x y = inner x y
      where
        inner : Nat → Nat → Nat
        inner z w = monusNat (addNat x z) (mulNat y w)

{-# COMPILE AGDA2HS test #-}
{-# COMPILE AGDA2HS testArgs #-}
{-# COMPILE AGDA2HS testNested #-}
