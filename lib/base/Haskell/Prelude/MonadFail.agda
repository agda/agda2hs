module Haskell.Prelude.MonadFail where

open import Haskell.Prim
open import Haskell.Prim.String
open import Haskell.Prim.Maybe
open import Haskell.Prim.IO

open import Haskell.Prelude.Monad hiding (module Instances)

--------------------------------------------------------------------------------
-- MonadFail

record MonadFail (m : Type → Type) : Type₁ where
  field
    fail : String → m a
    overlap ⦃ super ⦄ : Monad m

open MonadFail ⦃...⦄ public
{-# COMPILE AGDA2HS MonadFail existing-class #-}

module Instances where
  instance
    MonadFailList : MonadFail List
    MonadFailList .fail _ = []

    MonadFailMaybe : MonadFail Maybe
    MonadFailMaybe .fail _ = Nothing

    iMonadFailIO : MonadFail IO
    iMonadFailIO .fail = failIO

open Instances public
