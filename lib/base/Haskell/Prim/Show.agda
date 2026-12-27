
module Haskell.Prim.Show where

open import Agda.Builtin.Float

open import Haskell.Prim
open import Haskell.Prim.Eq
open import Haskell.Prim.String
open import Haskell.Prim.List
open import Haskell.Prim.Word
open import Haskell.Prim.Double
open import Haskell.Prim.Maybe
open import Haskell.Prim.Tuple
open import Haskell.Prim.Either
open import Haskell.Prim.Bool
open import Haskell.Prim.Int


--------------------------------------------------------------------------------
-- Show

ShowS : Type
ShowS = String → String

showChar : Char → ShowS
showChar = _∷_

showString : String → ShowS
showString = _++_

showParen : Bool → ShowS → ShowS
showParen False s = s
showParen True  s = showString "(" ∘ s ∘ showString ")"

defaultShowListGo : ∀ {@0 ℓ} {a : Type ℓ} → (a → ShowS) → ShowS → List a → ShowS
defaultShowListGo shows acc []       = acc
defaultShowListGo shows acc (y ∷ ys) =
  defaultShowListGo shows (acc ∘ showString "," ∘ shows y) ys

defaultShowList : ∀ {@0 ℓ} {a : Type ℓ} → (a → ShowS) → List a → ShowS
defaultShowList shows [] = showString "[]"
defaultShowList shows (x ∷ xs) =
  showString "[" ∘ defaultShowListGo shows (shows x) xs ∘ showString "]"

-- ** base
record Show {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field
    showsPrec : Int → a → ShowS
    showList  : List a → ShowS
    show      : a → String
-- ** export
record Show₁ {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field showsPrec : Int → a → ShowS

  show : a → String
  show x = showsPrec 0 x ""

  showList : List a → ShowS
  showList = defaultShowList (showsPrec 0)
record Show₂ {@0 ℓ} (a : Type ℓ) : Type ℓ where
  field show : a → String

  showsPrec : Int → a → ShowS
  showsPrec _ x s = show x ++ s

  showList : List a → ShowS
  showList = defaultShowList (showsPrec 0)
-- ** export
open Show ⦃...⦄ public

shows : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → a → ShowS
shows = showsPrec 0

{-# COMPILE AGDA2HS Show existing-class #-}

-- ** Instance method helpers
-- These definitions are exposed so they can be tested independently of the
-- primitive class instance.

showDouble : Double → String
showDouble = primStringToList ∘ primShowFloat

showBool : Bool → String
showBool False = "False"
showBool True  = "True"

showInteger : Integer → String
showInteger = primStringToList ∘ primShowInteger

showsPrecChar : Int → Char → ShowS
showsPrecChar _ = showString ∘ primStringToList ∘ primShowChar

showsPrecList : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → Int → List a → ShowS
showsPrecList _ = showList

showsPrecApp : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → Int → String → a → ShowS
showsPrecApp p tag x = showParen (ltInt 10 p) $
  showString tag ∘ showString " " ∘ showsPrec 11 x

showsPrecMaybe : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → Int → Maybe a → ShowS
showsPrecMaybe p Nothing  = showString "Nothing"
showsPrecMaybe p (Just x) = showsPrecApp p "Just" x

showsPrecEither : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                → ⦃ Show a ⦄ → ⦃ Show b ⦄ → Int → Either a b → ShowS
showsPrecEither p (Left  x) = showsPrecApp p "Left"  x
showsPrecEither p (Right y) = showsPrecApp p "Right" y

showsPrecTuple2 : ∀ {@0 ℓ₁ ℓ₂} {a : Type ℓ₁} {b : Type ℓ₂}
                → ⦃ Show a ⦄ → ⦃ Show b ⦄ → Int → a × b → ShowS
showsPrecTuple2 _ (x , y) =
  showString "(" ∘ shows x ∘ showString "," ∘ shows y ∘ showString ")"

showsPrecTuple3 : ∀ {@0 ℓ₁ ℓ₂ ℓ₃} {a : Type ℓ₁} {b : Type ℓ₂} {c : Type ℓ₃}
                → ⦃ Show a ⦄ → ⦃ Show b ⦄ → ⦃ Show c ⦄ → Int → a × b × c → ShowS
showsPrecTuple3 _ (x , y , z) =
  showString "(" ∘ shows x ∘ showString "," ∘ shows y ∘ showString "," ∘ shows z ∘ showString ")"
