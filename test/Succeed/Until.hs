module Until
  (countUp, untilFrom)
where

countUp :: Int
countUp = until (>= 10) (+ 1) 0

untilFrom :: (Int -> Bool) -> (Int -> Int) -> Int -> Int
untilFrom p f x = until p f x

