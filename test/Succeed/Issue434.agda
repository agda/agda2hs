module Issue434 where

open import Haskell.Prelude
open import Haskell.Control.Monad
open import Haskell.Control.Applicative hiding (empty)

needsTrue : (b : Bool) → {@0 p : b ≡ True} → Maybe ⊤
needsTrue _ {p} = Just tt
{-# COMPILE AGDA2HS needsTrue #-}

needsFalse : (b : Bool) → {@0 p : b ≡ False} → Maybe ⊤
needsFalse _ {p} = Just tt
{-# COMPILE AGDA2HS needsFalse #-}

whenProof : Bool → Maybe ⊤
whenProof b = when b (λ {p} → needsTrue b {p})
{-# COMPILE AGDA2HS whenProof #-}

unlessProof : Bool → Maybe ⊤
unlessProof b = unless b (λ {p} → needsFalse b {p})
{-# COMPILE AGDA2HS unlessProof #-}

empty : Maybe Int
empty = Nothing
{-# COMPILE AGDA2HS empty #-}

testAlternative : Maybe Int
testAlternative = empty <|> Just 1
{-# COMPILE AGDA2HS testAlternative #-}

testMonadPlus : Maybe Int
testMonadPlus = mplus mzero (Just 1)
{-# COMPILE AGDA2HS testMonadPlus #-}

testAlternativeClass : ⦃ Alternative f ⦄ → f Int → f Int
testAlternativeClass x = x
{-# COMPILE AGDA2HS testAlternativeClass #-}

testMonadPlusClass : ⦃ MonadPlus m ⦄ → m Int → m Int
testMonadPlusClass x = x
{-# COMPILE AGDA2HS testMonadPlusClass #-}

testJoin : Maybe (Maybe Int) → Maybe Int
testJoin = join
{-# COMPILE AGDA2HS testJoin #-}

testFilterM : (Int → Maybe Bool) → List Int → Maybe (List Int)
testFilterM = filterM
{-# COMPILE AGDA2HS testFilterM #-}

testMapAndUnzipM : (Int → Maybe (Int × Bool)) → List Int → Maybe (List Int × List Bool)
testMapAndUnzipM = mapAndUnzipM
{-# COMPILE AGDA2HS testMapAndUnzipM #-}

testZipWithM : (Int → Int → Maybe Int) → List Int → List Int → Maybe (List Int)
testZipWithM = zipWithM
{-# COMPILE AGDA2HS testZipWithM #-}

testZipWithM₋ : (Int → Int → Maybe Int) → List Int → List Int → Maybe ⊤
testZipWithM₋ = zipWithM₋
{-# COMPILE AGDA2HS testZipWithM₋ #-}

testFoldM : (Int → Int → Maybe Int) → Int → List Int → Maybe Int
testFoldM = foldM
{-# COMPILE AGDA2HS testFoldM #-}

testFoldM₋ : (Int → Int → Maybe Int) → Int → List Int → Maybe ⊤
testFoldM₋ = foldM₋
{-# COMPILE AGDA2HS testFoldM₋ #-}

testReplicateM : Maybe (List Int)
testReplicateM = replicateM 3 (Just 1)
{-# COMPILE AGDA2HS testReplicateM #-}

testReplicateM₋ : Maybe ⊤
testReplicateM₋ = replicateM₋ 3 (Just tt)
{-# COMPILE AGDA2HS testReplicateM₋ #-}

testGuard : Maybe ⊤
testGuard = do
  guard True
  pure tt
{-# COMPILE AGDA2HS testGuard #-}

testMfilter : Maybe Int → Maybe Int
testMfilter = mfilter (λ (x : Int) → x > 0)
{-# COMPILE AGDA2HS testMfilter #-}

testMsum : List (Maybe Int) → Maybe Int
testMsum = msum
{-# COMPILE AGDA2HS testMsum #-}

testForM : List Int → (Int → Maybe Int) → Maybe (List Int)
testForM = forM
{-# COMPILE AGDA2HS testForM #-}

testForM₋ : List Int → (Int → Maybe Int) → Maybe ⊤
testForM₋ = forM₋
{-# COMPILE AGDA2HS testForM₋ #-}

testLiftM : Maybe Int → Maybe Int
testLiftM = liftM (_+ 1)
{-# COMPILE AGDA2HS testLiftM #-}

testAp : Maybe (Int → Int) → Maybe Int → Maybe Int
testAp = ap
{-# COMPILE AGDA2HS testAp #-}

testBangMap : (Int → Int) → Maybe Int → Maybe Int
testBangMap = _<$!>_
{-# COMPILE AGDA2HS testBangMap #-}

testKleisli : (Int → Maybe Int) → (Int → Maybe Int) → Int → Maybe Int
testKleisli = _>=>_
{-# COMPILE AGDA2HS testKleisli #-}

testKleisli' : (Int → Maybe Int) → (Int → Maybe Int) → Int → Maybe Int
testKleisli' = _<=<_
{-# COMPILE AGDA2HS testKleisli' #-}
