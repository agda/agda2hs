module Until where

open import Haskell.Prelude.Sized

countUp : Int
countUp = until (_>= 10) (_+ 1) 0
{-# COMPILE AGDA2HS countUp #-}

untilFrom : (p : Int → Bool) (f : Int → Int) (x : Int)
          → {@0 y : Int} → @0 ⦃ HasResult y (delayUntil p f x) ⦄ → Int
untilFrom p f x = until p f x
{-# COMPILE AGDA2HS untilFrom #-}
