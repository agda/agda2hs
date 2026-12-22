module PreludeUsingConstructors
  (isJust, fromEither)
where

import Prelude (Bool(False, True), Either(Left, Right), Maybe(Just, Nothing))
import Numeric.Natural (Natural)

isJust :: Maybe Natural -> Bool
isJust (Just _) = True
isJust Nothing = False

fromEither :: Either Natural Bool -> Natural
fromEither (Left n) = n
fromEither (Right b) = if b then 1 else 0

