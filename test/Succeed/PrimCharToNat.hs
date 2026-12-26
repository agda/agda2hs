module PrimCharToNat
  (charToNat)
where

import Numeric.Natural (Natural)

charToNat :: Char -> Natural
charToNat c = fromIntegral (fromEnum c)

