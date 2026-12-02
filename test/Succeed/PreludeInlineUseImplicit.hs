module PreludeInlineUseImplicit
  (useId)
where

import Prelude hiding ()

useId :: Int -> Int
useId = id

