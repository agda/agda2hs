module Issue534
  (test)
where

import Control.Applicative (empty, (<|>))

test :: Maybe Int
test = empty <|> Just 1

