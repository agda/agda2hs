
module Haskell.Prelude.Show where

open import Haskell.Prim
open import Haskell.Prelude.Eq hiding (module Instances)
open import Haskell.Prelude.Ord hiding (module Instances)
open import Haskell.Prelude.Foldable hiding (module Instances)
open import Haskell.Prim.String
open import Haskell.Prelude.List
open import Haskell.Prelude.Word
open import Haskell.Prim.Double
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Either
open import Haskell.Prelude.Integer
open import Haskell.Prelude.Bool
open import Haskell.Prelude.Int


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

showNat : Nat → String
showNat = primStringToList ∘ primShowNat

showDouble : Double → String
showDouble = primStringToList ∘ primShowFloat

showBool : Bool → String
showBool False = "False"
showBool True  = "True"

showsPrecChar : Int → Char → ShowS
showsPrecChar _ = showString ∘ primStringToList ∘ primShowChar

showsPrecList : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → Int → List a → ShowS
showsPrecList _ = showList

showsPrecApp : ∀ {@0 ℓ} {a : Type ℓ} → ⦃ Show a ⦄ → Int → String → a → ShowS
showsPrecApp p tag x = showParen (p > 10) $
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

-- ** instances
module Instances where
  instance
    iShow₂Nat : Show₂ Nat
    iShow₂Nat .Show₂.show = showNat

    iShowNat : Show Nat
    iShowNat = record {Show₂ iShow₂Nat}

    iShow₂Integer : Show₂ Integer
    iShow₂Integer .Show₂.show = showInteger

    iShowInteger : Show Integer
    iShowInteger = record {Show₂ iShow₂Integer}

    iShow₂Int : Show₂ Int
    iShow₂Int .Show₂.show = showInt

    iShowInt : Show Int
    iShowInt = record{Show₂ iShow₂Int}

    iShow₂Word : Show₂ Word
    iShow₂Word .Show₂.show = showWord

    iShowWord : Show Word
    iShowWord = record{Show₂ iShow₂Word}

    iShow₂Double : Show₂ Double
    iShow₂Double .Show₂.show = showDouble

    iShowDouble : Show Double
    iShowDouble = record{Show₂ iShow₂Double}

    iShow₂Bool : Show₂ Bool
    iShow₂Bool .Show₂.show = showBool

    iShowBool : Show Bool
    iShowBool = record{Show₂ iShow₂Bool}

    iShow₁Char : Show₁ Char
    iShow₁Char .Show₁.showsPrec = showsPrecChar

    iShowChar : Show Char
    iShowChar = record{Show₁ iShow₁Char}

    iShow₁List : ⦃ Show a ⦄ → Show₁ (List a)
    iShow₁List .Show₁.showsPrec = showsPrecList

    iShowList : ⦃ Show a ⦄ → Show (List a)
    iShowList = record{Show₁ iShow₁List}

  instance
    iShow₁Maybe : ⦃ Show a ⦄ → Show₁ (Maybe a)
    iShow₁Maybe .Show₁.showsPrec = showsPrecMaybe

    iShowMaybe : ⦃ Show a ⦄ → Show (Maybe a)
    iShowMaybe = record{Show₁ iShow₁Maybe}

    iShow₁Either : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show₁ (Either a b)
    iShow₁Either .Show₁.showsPrec = showsPrecEither

    iShowEither : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show (Either a b)
    iShowEither = record{Show₁ iShow₁Either}

  instance
    iShow₁Tuple₂ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show₁ (a × b)
    iShow₁Tuple₂ .Show₁.showsPrec = showsPrecTuple2

    iShowTuple₂ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show (a × b)
    iShowTuple₂ = record{Show₁ iShow₁Tuple₂}

    iShow₁Tuple₃ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → ⦃ Show c ⦄ → Show₁ (a × b × c)
    iShow₁Tuple₃ .Show₁.showsPrec = showsPrecTuple3

    iShowTuple₃ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → ⦃ Show c ⦄ → Show (a × b × c)
    iShowTuple₃ = record{Show₁ iShow₁Tuple₃}

open Instances public
