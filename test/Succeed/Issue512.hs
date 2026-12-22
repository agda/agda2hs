module Issue512
  (mySubtract, polySubtract, isEven, isOdd, polyEven, polyOdd, myGcd, myLcm, polyGcd, polyLcm, myPow, myPowFrac, polyPow, polyPowFrac, fixityPow, myFromIntegral, myRealToFrac, polyFromIntegral, polyRealToFrac)
where

mySubtract :: Int -> Int -> Int
mySubtract x y = subtract x y

polySubtract :: Num a => a -> a -> a
polySubtract x y = subtract x y

isEven :: Integer -> Bool
isEven = even

isOdd :: Integer -> Bool
isOdd = odd

polyEven :: Integral a => a -> Bool
polyEven = even

polyOdd :: Integral a => a -> Bool
polyOdd = odd

myGcd :: Int -> Int -> Int
myGcd = gcd

myLcm :: Int -> Int -> Int
myLcm = lcm

polyGcd :: Integral a => a -> a -> a
polyGcd = gcd

polyLcm :: Integral a => a -> a -> a
polyLcm = lcm

myPow :: Integer -> Int -> Integer
myPow = (^)

myPowFrac :: Double -> Int -> Double
myPowFrac = (^^)

polyPow :: (Num a, Integral b) => a -> b -> a
polyPow = (^)

polyPowFrac :: (Fractional a, Integral b) => a -> b -> a
polyPowFrac = (^^)

fixityPow :: Int
fixityPow
  = fromIntegral 2 ^ fromIntegral 3 * fromIntegral 4 ^ fromIntegral 2

myFromIntegral :: Int -> Double
myFromIntegral x = fromIntegral x

myRealToFrac :: Int -> Double
myRealToFrac = realToFrac

polyFromIntegral :: (Integral a, Num b) => a -> b
polyFromIntegral x = fromIntegral x

polyRealToFrac :: (Real a, Fractional b) => a -> b
polyRealToFrac = realToFrac

