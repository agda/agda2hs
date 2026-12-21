module Issue534ImportedInstance
  (test)
where

import Issue534ImportedInstanceImportee (C(method), My)

test :: My
test = method

