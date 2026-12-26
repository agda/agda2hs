{-# LANGUAGE LambdaCase #-}
module MultiArgLambda
  (mapMaybeB)
where

mapMaybeB :: (a -> b) -> Maybe a -> Maybe b
mapMaybeB
  = \cases
        f Nothing -> Nothing
        f (Just x) -> Just (f x)

