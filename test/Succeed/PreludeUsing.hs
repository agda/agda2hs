module PreludeUsing
  (foo)
where

import Prelude (id)
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = id

