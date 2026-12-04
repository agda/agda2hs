module Haskell.Law.Monad where

open import Haskell.Law.Monad.Def public
  using (IsLawfulMonad; PreLawfulMonad; applicative; associativity; cong-monad;
         def-<*>->>=; def->>->>=; def-fmap->>=; def-pure-return;
         iLawfulMonadFun; iLawfulMonadTuple₂; iLawfulMonadTuple₃; leftIdentity;
         monad; rightIdentity; module IsLawfulMonad; module PreLawfulMonad)
open import Haskell.Law.Monad.Either public
  using (iIsLawfulMonadEither; iPreLawfulMonadEither)
open import Haskell.Law.Monad.IO public
  using (iIsLawfulMonadIO; iPreLawfulMonadIO)
open import Haskell.Law.Monad.List public
  using (iIsLawfulMonadList; iPreLawfulMonadList)
open import Haskell.Law.Monad.Maybe public
  using (iIsLawfulMonadMaybe; iPreLawfulMonadMaybe)
