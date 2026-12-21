module Issue534HaskellInstance where

open import Haskell.Prelude
open import Haskell.Data.ByteString using (ByteString)

-- The Eq ByteString instance is postulated without a COMPILE pragma in the
-- existing Haskell module Haskell.Data.ByteString, so it is trusted.
test : ByteString → ByteString → Bool
test x y = x == y
{-# COMPILE AGDA2HS test #-}
