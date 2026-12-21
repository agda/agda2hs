module PreludeHidingAsImport
  (const, foo)
where

import qualified Prelude as P hiding (const)
import Numeric.Natural (Natural)

const :: Natural -> Natural -> Natural
const x _ = x

foo :: Natural -> Natural
foo = P.id

