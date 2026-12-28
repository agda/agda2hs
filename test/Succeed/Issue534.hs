module Issue534
  (test)
where

import Control.Applicative (Alternative(empty, (<|>)))

test :: Maybe Int
test = empty <|> Just 1

