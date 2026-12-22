module PreludeUsingSubtract
  (subtractTest)
where

import Prelude (Int, subtract, (+))

subtractTest :: Int -> Int
subtractTest = ((1 + 1) `subtract`)

