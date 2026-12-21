module PreludeUsingAsOpen
  (foo)
where

import Prelude as P (id)
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = id

