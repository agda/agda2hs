module Issue434
  (needsTrue, needsFalse, whenProof, unlessProof, empty, testAlternative, testMonadPlus, testAlternativeClass, testMonadPlusClass, testJoin, testFilterM, testMapAndUnzipM, testZipWithM, testZipWithM_, testFoldM, testFoldM_, testReplicateM, testReplicateM_, testGuard, testMfilter, testMsum, testForM, testForM_, testLiftM, testAp, testBangMap, testKleisli, testKleisli')
where

import Control.Applicative (Alternative, (<|>))
import Control.Monad (MonadPlus, ap, filterM, foldM, foldM_, guard, join, liftM, mapAndUnzipM, mfilter, mplus, mzero, replicateM, replicateM_, unless, when, zipWithM, zipWithM_, (<$!>), (<=<), (>=>))
import Data.Foldable (forM_, msum)
import Data.Traversable (forM)

needsTrue :: Bool -> Maybe ()
needsTrue _ = Just ()

needsFalse :: Bool -> Maybe ()
needsFalse _ = Just ()

whenProof :: Bool -> Maybe ()
whenProof b = when b (needsTrue b)

unlessProof :: Bool -> Maybe ()
unlessProof b = unless b (needsFalse b)

empty :: Maybe Int
empty = Nothing

testAlternative :: Maybe Int
testAlternative = empty <|> Just 1

testMonadPlus :: Maybe Int
testMonadPlus = mplus mzero (Just 1)

testAlternativeClass :: Alternative f => f Int -> f Int
testAlternativeClass x = x

testMonadPlusClass :: MonadPlus m => m Int -> m Int
testMonadPlusClass x = x

testJoin :: Maybe (Maybe Int) -> Maybe Int
testJoin = join

testFilterM :: (Int -> Maybe Bool) -> [Int] -> Maybe [Int]
testFilterM = filterM

testMapAndUnzipM ::
                 (Int -> Maybe (Int, Bool)) -> [Int] -> Maybe ([Int], [Bool])
testMapAndUnzipM = mapAndUnzipM

testZipWithM ::
             (Int -> Int -> Maybe Int) -> [Int] -> [Int] -> Maybe [Int]
testZipWithM = zipWithM

testZipWithM_ ::
              (Int -> Int -> Maybe Int) -> [Int] -> [Int] -> Maybe ()
testZipWithM_ = zipWithM_

testFoldM :: (Int -> Int -> Maybe Int) -> Int -> [Int] -> Maybe Int
testFoldM = foldM

testFoldM_ :: (Int -> Int -> Maybe Int) -> Int -> [Int] -> Maybe ()
testFoldM_ = foldM_

testReplicateM :: Maybe [Int]
testReplicateM = replicateM 3 (Just 1)

testReplicateM_ :: Maybe ()
testReplicateM_ = replicateM_ 3 (Just ())

testGuard :: Maybe ()
testGuard
  = do guard True
       pure ()

testMfilter :: Maybe Int -> Maybe Int
testMfilter = mfilter (\ x -> x > 0)

testMsum :: [Maybe Int] -> Maybe Int
testMsum = msum

testForM :: [Int] -> (Int -> Maybe Int) -> Maybe [Int]
testForM = forM

testForM_ :: [Int] -> (Int -> Maybe Int) -> Maybe ()
testForM_ = forM_

testLiftM :: Maybe Int -> Maybe Int
testLiftM = liftM (+ 1)

testAp :: Maybe (Int -> Int) -> Maybe Int -> Maybe Int
testAp = ap

testBangMap :: (Int -> Int) -> Maybe Int -> Maybe Int
testBangMap = (<$!>)

testKleisli ::
            (Int -> Maybe Int) -> (Int -> Maybe Int) -> Int -> Maybe Int
testKleisli = (>=>)

testKleisli' ::
             (Int -> Maybe Int) -> (Int -> Maybe Int) -> Int -> Maybe Int
testKleisli' = (<=<)

