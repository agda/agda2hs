module Issue356
  (const, testConst)
where

import Prelude hiding (const)
import Numeric.Natural (Natural)

const :: Natural -> Natural -> Natural
const n _ = n

testConst :: Natural
testConst = const 42 0

