module Haskell.Prim.IO where

open import Haskell.Prim
open import Haskell.Prim.String

open import Haskell.Prelude.Show


postulate IO : ∀ {@0 ℓ} → Type ℓ → Type ℓ

FilePath = String

postulate
  -- Input functions
  interact       : (String → String) → IO ⊤
  getContents    : IO String
  getLine        : IO String
  getChar        : IO Char

  -- Output functions
  print          : ⦃ Show a ⦄ → a → IO ⊤
  putChar        : Char → IO ⊤
  putStr         : String → IO ⊤
  putStrLn       : String → IO ⊤

  -- Files
  readFile       : FilePath → IO String
  writeFile      : FilePath → String → IO ⊤
  appendFile     : FilePath → String → IO ⊤

  -- For instance definitions
  returnIO       : ∀ {@0 ℓ} {@0 a : Type ℓ} → a → IO a
  bindIO         : ∀ {@0 ℓ₁ ℓ₂} {@0 a : Type ℓ₁} {@0 b : Type ℓ₂}
                 → IO a → (a → IO b) → IO b
  failIO         : ∀ {@0 ℓ} {@0 a : Type ℓ} → String → IO a
  mplusIO        : ∀ {@0 ℓ} {@0 a : Type ℓ} → IO a → IO a → IO a
