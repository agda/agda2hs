module Issue534HaskellInstance
  (test)
where

import Data.ByteString (ByteString)

test :: ByteString -> ByteString -> Bool
test x y = x == y

