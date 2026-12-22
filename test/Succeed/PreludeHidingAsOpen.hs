module PreludeHidingAsOpen
  (foo)
where

import Prelude as P hiding (const)
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = id

