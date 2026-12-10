module WhereRenamedBuiltin
  (test, testArgs, testNested)
where

import Numeric.Natural (Natural)

test :: Natural -> Natural -> Natural
test a b = asd
  where
    asd :: Natural
    asd = a - b

testArgs :: Natural -> Natural -> Natural
testArgs a b = asd a b
  where
    asd :: Natural -> Natural -> Natural
    asd x y = x + y - x * y

testNested :: Natural -> Natural -> Natural
testNested a b = outer a b
  where
    outer :: Natural -> Natural -> Natural
    outer x y = inner x y
      where
        inner :: Natural -> Natural -> Natural
        inner z w = x + z - y * w

