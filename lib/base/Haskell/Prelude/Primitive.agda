module Haskell.Prelude.Primitive where

-- These postulates are only used as targets for @COMPILE AGDA2HS ... to@
-- pragmas. The compiler resolves them to the unqualified Haskell Prelude
-- functions of the same name. Keeping them in a separate module avoids
-- import cycles with the modules defining the conversions.

open import Agda.Primitive renaming (Set to Type)

postulate
  toInteger    : ∀ {@0 ℓ} {a : Type ℓ} → a
  fromIntegral : ∀ {@0 ℓ} {a : Type ℓ} → a
  fromEnum     : ∀ {@0 ℓ} {a : Type ℓ} → a
