{-# LANGUAGE LambdaCase #-}
module MultiArgumentPatternLambda
  (tooManyPats)
where

tooManyPats :: Bool -> Bool -> Bool
tooManyPats
  = \cases
        False False -> False
        True True -> False
        _ _ -> True

