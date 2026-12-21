module PreludeUsingSynthesized where

open import Haskell.Prelude using
  ( Type; Bool; False; True; Nat; Int; Integer; String; List
  ; _+_; _-_; _×_; _,_; fst; snd
  ; fromNat; fromNeg; fromString
  ; return; _>>=_; _>>_
  ; enumFrom; enumFromTo; enumFromThen; enumFromThenTo
  ; IO
  ; _≡_; ⊥; refl
  )

open import Agda.Builtin.String renaming (String to AgdaString)
open import Haskell.Extra.Nat using (predNat)
open import Haskell.Extra.Refinement using (∃; value)
open import Haskell.Control.Exception using (AssertionFailed; MayThrow; throw; runMayThrow)

-- Synthesized `error` from a postulate.
postulate
  oops : AssertionFailed
{-# COMPILE AGDA2HS oops #-}

-- Synthesized `id` from a transparent function applied to no arguments.
data Box : Type where
  MkBox : Box
{-# COMPILE AGDA2HS Box #-}

boxId : Box → Box
boxId x = x
{-# COMPILE AGDA2HS boxId transparent #-}

testBoxId : Box → Box
testBoxId = boxId
{-# COMPILE AGDA2HS testBoxId #-}

-- Synthesized `pred` from `predNat`.
predNat' : (n : Nat) → @0 (n ≡ 0 → ⊥) → Nat
predNat' n neq = predNat n neq .value
{-# COMPILE AGDA2HS predNat' #-}

-- Synthesized `return`, `seq`, and monad notation helpers.
boom : MayThrow AssertionFailed Nat
boom = throw oops
{-# COMPILE AGDA2HS boom #-}

okay : MayThrow AssertionFailed Nat
okay = return 1
{-# COMPILE AGDA2HS okay #-}

bindTest : MayThrow AssertionFailed Nat → MayThrow AssertionFailed Nat
bindTest m = m >>= λ x → return x
{-# COMPILE AGDA2HS bindTest #-}

seqTest : MayThrow AssertionFailed Nat → MayThrow AssertionFailed Nat
seqTest m = boom >> m
{-# COMPILE AGDA2HS seqTest #-}

runTest : IO Nat
runTest = runMayThrow boom
{-# COMPILE AGDA2HS runTest #-}

-- Synthesized tuple projections `fst` / `snd`.
pairTest : Int × Int → Int
pairTest p = fst p + snd p
{-# COMPILE AGDA2HS pairTest #-}

-- Synthesized numeric helpers `fromIntegral`, `negate`, and `(.)`.
toPos : Nat → Integer
toPos n = fromNat n
{-# COMPILE AGDA2HS toPos #-}

toNeg : Nat → Integer
toNeg n = fromNeg n
{-# COMPILE AGDA2HS toNeg #-}

-- Synthesized `fromString`.
toString : AgdaString → String
toString s = fromString s
{-# COMPILE AGDA2HS toString #-}

-- Synthesized enum helpers when partially applied.
enumPartial : Int → List Int
enumPartial = enumFromTo 1
{-# COMPILE AGDA2HS enumPartial #-}

enumFromPartial : Bool → List Bool
enumFromPartial = enumFrom
{-# COMPILE AGDA2HS enumFromPartial #-}


-- Fully applied enum helpers must not be imported as variables.
enumFromThenTest : List Int
enumFromThenTest = enumFromThen 1 2
{-# COMPILE AGDA2HS enumFromThenTest #-}

enumFromThenToTest : List Int
enumFromThenToTest = enumFromThenTo 1 2 10
{-# COMPILE AGDA2HS enumFromThenToTest #-}
