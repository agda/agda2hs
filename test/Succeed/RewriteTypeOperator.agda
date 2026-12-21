module RewriteTypeOperator where

open import Haskell.Prelude

postulate
  _⊕_ : Type → Type → Type
infix 4 _⊕_

testFun : Bool ⊕ Bool → Bool ⊕ Bool
testFun x = x
{-# COMPILE AGDA2HS testFun #-}
