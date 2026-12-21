module PreludeUsingQualified
  (foo)
where

import qualified Prelude (id)
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = Prelude.id

