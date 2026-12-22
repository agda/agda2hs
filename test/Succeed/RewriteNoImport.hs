module RewriteNoImport
  (test)
where

import Prelude (Int)
import RewriteNoImportTarget (bar)

test :: Int -> Int
test x = bar x

