module PreludeUsingSynthesized
  (oops, Box(..), testBoxId, predNat', boom, okay, bindTest, seqTest, runTest, pairTest, toPos, toNeg, toString, enumPartial, enumFromPartial, enumFromThenTest, enumFromThenToTest)
where

import Prelude (Bool, IO, Int, Integer, String, enumFrom, enumFromTo, error, fromIntegral, fst, id, negate, pred, return, seq, snd, (+), (.))
import Control.Exception (AssertionFailed, throw)
import Data.String (fromString)
import Numeric.Natural (Natural)

oops :: AssertionFailed
oops = error "postulate: AssertionFailed"

data Box = MkBox

testBoxId :: Box -> Box
testBoxId = id

predNat' :: Natural -> Natural
predNat' n = pred n

boom :: Natural
boom = throw oops

okay :: Natural
okay = 1

bindTest :: Natural -> Natural
bindTest m = seq m (id m)

seqTest :: Natural -> Natural
seqTest m = seq boom m

runTest :: IO Natural
runTest = return boom

pairTest :: (Int, Int) -> Int
pairTest p = (Prelude.+) (fst p) (snd p)

toPos :: Natural -> Integer
toPos n = fromIntegral n

toNeg :: Natural -> Integer
toNeg n = (negate . fromIntegral) n

toString :: String -> String
toString s = fromString s

enumPartial :: Int -> [Int]
enumPartial = enumFromTo 1

enumFromPartial :: Bool -> [Bool]
enumFromPartial = enumFrom

enumFromThenTest :: [Int]
enumFromThenTest = [1, 2 ..]

enumFromThenToTest :: [Int]
enumFromThenToTest = [1, 2 .. 10]

