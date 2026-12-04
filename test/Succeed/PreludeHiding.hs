module PreludeHiding
  (foo)
where

import Prelude hiding (Show, (<))
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = id

