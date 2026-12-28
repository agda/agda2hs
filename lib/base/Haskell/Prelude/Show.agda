module Haskell.Prelude.Show where

open import Haskell.Prim
open import Haskell.Prim.Double
open import Haskell.Prim.Either
open import Haskell.Prim.Int
open import Haskell.Prim.Integer
open import Haskell.Prim.Maybe
open import Haskell.Prim.String
open import Haskell.Prim.Tuple
open import Haskell.Prim.Word

open import Haskell.Prelude.Int

open import Haskell.Prim.Show public

-- ** Instance method helpers

showBool : Bool → String
showBool False = "False"
showBool True  = "True"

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


-- ** instances
module Instances where
  instance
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
    iShow₁Char .Show₁.showsPrec _ = showChar

    iShowChar : Show Char
    iShowChar = record{Show₁ iShow₁Char}

    iShow₁List : ⦃ Show a ⦄ → Show₁ (List a)
    iShow₁List .Show₁.showsPrec _ = showList

    iShowList : ⦃ Show a ⦄ → Show (List a)
    iShowList = record{Show₁ iShow₁List}

    iShow₁Maybe : ⦃ Show a ⦄ → Show₁ (Maybe a)
    iShow₁Maybe .Show₁.showsPrec = showsPrecMaybe

    iShowMaybe : ⦃ Show a ⦄ → Show (Maybe a)
    iShowMaybe = record{Show₁ iShow₁Maybe}

    iShow₁Either : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show₁ (Either a b)
    iShow₁Either .Show₁.showsPrec = showsPrecEither

    iShowEither : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show (Either a b)
    iShowEither = record{Show₁ iShow₁Either}

    iShow₁Tuple₂ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show₁ (a × b)
    iShow₁Tuple₂ .Show₁.showsPrec = showsPrecTuple2

    iShowTuple₂ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → Show (a × b)
    iShowTuple₂ = record{Show₁ iShow₁Tuple₂}

    iShow₁Tuple₃ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → ⦃ Show c ⦄ → Show₁ (a × b × c)
    iShow₁Tuple₃ .Show₁.showsPrec = showsPrecTuple3

    iShowTuple₃ : ⦃ Show a ⦄ → ⦃ Show b ⦄ → ⦃ Show c ⦄ → Show (a × b × c)
    iShowTuple₃ = record{Show₁ iShow₁Tuple₃}

open Instances public
