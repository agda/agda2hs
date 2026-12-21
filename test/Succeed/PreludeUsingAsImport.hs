module PreludeUsingAsImport
  (foo)
where

import qualified Prelude as P (id)
import Numeric.Natural (Natural)

foo :: Natural -> Natural
foo = P.id

