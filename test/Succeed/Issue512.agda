module Issue512 where

open import Haskell.Prelude

-- subtract

mySubtract : Int → Int → Int
mySubtract x y = subtract x y
{-# COMPILE AGDA2HS mySubtract #-}

polySubtract : ⦃ iNum : Num a ⦄ → (x y : a) → @0 ⦃ Num.MinusOK iNum y x ⦄ → a
polySubtract x y = subtract x y
{-# COMPILE AGDA2HS polySubtract #-}

-- even and odd

isEven : Integer → Bool
isEven = even
{-# COMPILE AGDA2HS isEven #-}

isOdd : Integer → Bool
isOdd = odd
{-# COMPILE AGDA2HS isOdd #-}

polyEven : ⦃ Integral a ⦄ → a → Bool
polyEven = even
{-# COMPILE AGDA2HS polyEven #-}

polyOdd : ⦃ Integral a ⦄ → a → Bool
polyOdd = odd
{-# COMPILE AGDA2HS polyOdd #-}

-- gcd and lcm

myGcd : Int → Int → Int
myGcd = gcd
{-# COMPILE AGDA2HS myGcd #-}

myLcm : Int → Int → Int
myLcm = lcm
{-# COMPILE AGDA2HS myLcm #-}

polyGcd : ⦃ Integral a ⦄ → a → a → a
polyGcd = gcd
{-# COMPILE AGDA2HS polyGcd #-}

polyLcm : ⦃ Integral a ⦄ → a → a → a
polyLcm = lcm
{-# COMPILE AGDA2HS polyLcm #-}

-- (^) and (^^)

myPow : Integer → Int → Integer
myPow = _^_
{-# COMPILE AGDA2HS myPow #-}

myPowFrac : Double → Int → Double
myPowFrac = _^^_
{-# COMPILE AGDA2HS myPowFrac #-}

polyPow : ⦃ Num a ⦄ → ⦃ Integral b ⦄ → a → b → a
polyPow = _^_
{-# COMPILE AGDA2HS polyPow #-}

polyPowFrac : ⦃ Fractional a ⦄ → ⦃ Integral b ⦄ → a → b → a
polyPowFrac = _^^_
{-# COMPILE AGDA2HS polyPowFrac #-}

-- fixity check: (^) is infixr 8, (^) binds tighter than (*) (infixl 7)
toInt : Nat → Int
{-# COMPILE AGDA2HS toInt inline #-}
toInt x = fromIntegral x

fixityPow : Int
fixityPow = toInt 2 ^ toInt 3 * toInt 4 ^ toInt 2
{-# COMPILE AGDA2HS fixityPow #-}

-- fromIntegral and realToFrac

myFromIntegral : Int → Double
myFromIntegral x = fromIntegral x
{-# COMPILE AGDA2HS myFromIntegral #-}

myRealToFrac : Int → Double
myRealToFrac = realToFrac
{-# COMPILE AGDA2HS myRealToFrac #-}

polyFromIntegral : ⦃ i : Integral a ⦄ → ⦃ n : Num b ⦄ → (x : a)
                 → @0 ⦃ n .Num.FromIntegerOK (toInteger x) ⦄ → b
polyFromIntegral x = fromIntegral x
{-# COMPILE AGDA2HS polyFromIntegral #-}

polyRealToFrac : ⦃ Real a ⦄ → ⦃ Fractional b ⦄ → a → b
polyRealToFrac = realToFrac
{-# COMPILE AGDA2HS polyRealToFrac #-}
