module Haskell.Prelude.Double where

open import Haskell.Prim
open import Haskell.Prim.Num

open import Haskell.Prim.Double public

instance
  iNumDouble : Num Double
  iNumDouble .MinusOK _ _         = ⊤
  iNumDouble .NegateOK _          = ⊤
  iNumDouble .Num.FromIntegerOK _ = ⊤
  iNumDouble ._+_ x y             = plusDouble x y
  iNumDouble ._-_ x y             = minusDouble x y
  iNumDouble ._*_ x y             = timesDouble x y
  iNumDouble .negate x            = negateDouble x
  iNumDouble .abs x               = absDouble x
  iNumDouble .signum x            = signumDouble x
  iNumDouble .fromInteger x       = doubleFromInteger x
