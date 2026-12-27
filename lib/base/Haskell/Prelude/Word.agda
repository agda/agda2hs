module Haskell.Prelude.Word where

open import Haskell.Prim
open import Haskell.Prim.Num

open import Haskell.Prim.Word public

instance
  iNumWord : Num Word
  iNumWord .MinusOK _ _         = ⊤
  iNumWord .NegateOK _          = ⊤
  iNumWord .Num.FromIntegerOK _ = ⊤
  iNumWord ._+_ x y             = addWord x y
  iNumWord ._-_ x y             = subWord x y
  iNumWord ._*_ x y             = mulWord x y
  iNumWord .negate x            = negateWord x
  iNumWord .abs x               = x
  iNumWord .signum x            = if eqWord x 0 then 0 else 1
  iNumWord .fromInteger n       = integerToWord n
