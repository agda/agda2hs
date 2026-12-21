{-# OPTIONS --no-auto-inline #-}

module Haskell.Prelude where

open import Haskell.Prim                public
  using (Type;
         Bool; True; False; Char; Integer;
         List; []; _∷_; Nat; zero; suc; ⊤; tt;
         UnsatisfiedConstraint; ⊥; iNumberNat;
         IsTrue; IsFalse; NonEmpty;
         All; allNil; allCons;
         Any; anyHere; anyThere;
         id; _∘_; _$_; flip; const;
         if_then_else_; case_of_;
         Number; fromNat; Negative; fromNeg;
         IsString; fromString;
         _≡_; refl;
         a; b; c; d; e; f; m; s; t)
open import Haskell.Prim.Absurd         public
open import Haskell.Prim.Bool           public
open import Haskell.Prim.Bounded        public hiding (module Instances)
open import Haskell.Prim.Char           public
open import Haskell.Prim.Double         public
open import Haskell.Prim.Either         public
open import Haskell.Prim.Enum           public hiding (module Instances)
open import Haskell.Prim.Int            public
open import Haskell.Prim.Integer        public
open import Haskell.Prim.IO             public hiding (returnIO; bindIO; failIO; mplusIO)
open import Haskell.Prim.Maybe          public
open import Haskell.Prim.Tuple          public hiding (first; second; _***_)
open import Haskell.Prim.Word           public
open import Haskell.Prim.Eq             public hiding (module Instances)
open import Haskell.Prim.Ord            public hiding (module Instances)
open import Haskell.Prim.Num            public hiding (module Instances)
open import Haskell.Prim.Show           public hiding (module Instances)
open import Haskell.Prim.Semigroup      public hiding (module Instances)
open import Haskell.Prim.Monoid         public hiding (module Instances)

open import Haskell.Prim.Floating       public
open import Haskell.Prim.Fractional     public
open import Haskell.Prim.Integral       public
open import Haskell.Prim.Rational       public
open import Haskell.Prim.Real           public
open import Haskell.Prim.RealFloat      public
open import Haskell.Prim.RealFrac       public


import Haskell.Data.Functor
import Haskell.Control.Monad
import Haskell.Data.Foldable

-- Functor, DefaultFunctor and their instances live in Haskell.Prim.Functor.
open import Haskell.Prim.Functor public  hiding (module Instances)

infixl 4 _<$>_
_<$>_ : ⦃ Functor f ⦄ → (a → b) → f a → f b
_<$>_ = Haskell.Data.Functor._<$>_

-------------------------------------------------

open import Haskell.Prim.Applicative public  hiding (module Instances)

-------------------------------------------------

open import Haskell.Prim.Monad public  hiding (module Instances)
open import Haskell.Prim.MonadFail public  hiding (module Instances)

infixr 1 _=<<_
_=<<_ : ⦃ Monad m ⦄ → (a → m b) → m a → m b
_=<<_ = Haskell.Control.Monad._=<<_

-------------------------------------------------

open import Haskell.Prim.Foldable public
  hiding (fold; foldMap'; foldr'; toList; null; length)
  hiding (module Instances)

mapM₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (a → m b) → t a → m ⊤
mapM₋ = Haskell.Data.Foldable.mapM₋

sequence₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → t (m a) → m ⊤
sequence₋ = Haskell.Data.Foldable.sequence₋

-------------------------------------------------

open import Haskell.Prim.Traversable public  hiding (module Instances)

-------------------------------------------------

-- Explicitly reexport definitions from Haskell.Data.String (update these
-- to use Agda's builtin reexport mechanism as soon as issue #126 is fixed):
import Haskell.Data.String

String : Type
String = Haskell.Data.String.String

instance iIsStringString : IsString String
iIsStringString = Haskell.Data.String.iIsStringString

lines : String → List String
lines = Haskell.Data.String.lines

words : String → List String
words = Haskell.Data.String.words

unlines : List String → String
unlines = Haskell.Data.String.unlines

unwords : List String → String
unwords = Haskell.Data.String.unwords

-------------------------------------------------

-- Explicitly reexport definitions from Haskell.Data.List (update these
-- to use Agda's builtin reexport mechanism as soon as issue #126 is fixed):
import Haskell.Data.List

-- The list constructors and core functions are defined in Haskell.Prim.List;
-- re-export them from there so that their names are shared with that module.
open import Haskell.Prim.List public
  using (_++_; map; lengthNat; head; last; tail; init)

reverse : List a → List a
reverse = Haskell.Data.List.reverse

length : ⦃ Foldable t ⦄ → t a → Int
length = Haskell.Data.List.length

infixl 9 _!!ᴺ_
_!!ᴺ_ : (xs : List a) (n : Nat) → @0 ⦃ IsTrue (n < lengthNat xs) ⦄ → a
_!!ᴺ_ = Haskell.Data.List._!!ᴺ_

infixl 9 _!!_
_!!_ : (xs : List a) (n : Int)
     → ⦃ @0 _ : IsNonNegativeInt n ⦄
     → ⦃ @0 _  : IsTrue (intToNat n < lengthNat xs) ⦄ → a
_!!_ = Haskell.Data.List._!!_

splitAtNat : (n : Nat) → List a → List a × List a
splitAtNat = Haskell.Data.List.splitAtNat

splitAt : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a × List a
splitAt = Haskell.Data.List.splitAt

lookup : ⦃ Eq a ⦄ → a → List (a × b) → Maybe b
lookup = Haskell.Data.List.lookup

null : ⦃ Foldable t ⦄ → t a → Bool
null = Haskell.Data.List.null

scanl : (b → a → b) → b → List a → List b
scanl = Haskell.Data.List.scanl

scanl1 : (a → a → a) → List a → List a
scanl1 = Haskell.Data.List.scanl1

scanr : (a → b → b) → b → List a → List b
scanr = Haskell.Data.List.scanr

scanr1 : (a → a → a) → List a → List a
scanr1 = Haskell.Data.List.scanr1

replicateNat : Nat → a → List a
replicateNat = Haskell.Data.List.replicateNat

replicate : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → a → List a
replicate = Haskell.Data.List.replicate

takeNat : Nat → List a → List a
takeNat = Haskell.Data.List.takeNat

take : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a
take = Haskell.Data.List.take

dropNat : Nat → List a → List a
dropNat = Haskell.Data.List.dropNat

drop : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a
drop = Haskell.Data.List.drop

takeWhile : (a → Bool) → List a → List a
takeWhile = Haskell.Data.List.takeWhile

dropWhile : (a → Bool) → List a → List a
dropWhile = Haskell.Data.List.dropWhile

filter : (a → Bool) → List a → List a
filter = Haskell.Data.List.filter

span : (a → Bool) → List a → List a × List a
span = Haskell.Data.List.span

break : (a → Bool) → List a → List a × List a
break = Haskell.Data.List.break

zip : List a → List b → List (a × b)
zip = Haskell.Data.List.zip

zip3 : List a → List b → List c → List (a × b × c)
zip3 = Haskell.Data.List.zip3

zipWith : (a → b → c) → List a → List b → List c
zipWith = Haskell.Data.List.zipWith

zipWith3 : (a → b → c → d) → List a → List b → List c → List d
zipWith3 = Haskell.Data.List.zipWith3

unzip : List (a × b) → List a × List b
unzip = Haskell.Data.List.unzip

unzip3 : List (a × b × c) → List a × List b × List c
unzip3 = Haskell.Data.List.unzip3

and : ⦃ Foldable t ⦄ → t Bool → Bool
and = Haskell.Data.List.and

or : ⦃ Foldable t ⦄ → t Bool → Bool
or = Haskell.Data.List.or

any : ⦃ Foldable t ⦄ → (a → Bool) → t a → Bool
any = Haskell.Data.List.any

all : ⦃ Foldable t ⦄ → (a → Bool) → t a → Bool
all = Haskell.Data.List.all

concat : ⦃ Foldable t ⦄ → t (List a) → List a
concat = Haskell.Data.List.concat

concatMap : ⦃ Foldable t ⦄ → (a → List b) → t a → List b
concatMap = Haskell.Data.List.concatMap

notElem : ⦃ Foldable t ⦄ → ⦃ Eq a ⦄ → a → t a → Bool
notElem = Haskell.Data.List.notElem

-------------------------------------------------
-- Exception handling in the I/O monad

-- Explicitly reexport definitions from Haskell.Control.Exception (update these
-- to use Agda's builtin reexport mechanism as soon as issue #126 is fixed):
import Haskell.Control.Exception renaming (IOException to IOError; throwIO to ioError)

IOError = Haskell.Control.Exception.IOError

ioError : IOError → IO a
ioError = Haskell.Control.Exception.ioError

postulate
  userError : String → IOError

-------------------------------------------------

infixr 0 _$!_
_$!_ : (a → b) → a → b
_$!_ = _$_

seq : a → b → b
seq = const id

asTypeOf : a → a → a
asTypeOf x _ = x

-- Terminates when @p@ holds after finitely many applications of @f@.
-- The proof is indexed by @p x@ so that concrete calls can be solved by
-- instance search.
data Until {a : Type} (p : a → Bool) (f : a → a) : Bool → a → Type where
  instance
    untilNow   : ∀ {x} → Until p f True x
    untilLater : ∀ {x} → ⦃ Until p f (p (f x)) (f x) ⦄ → Until p f False x

private
  -- Agda cannot see termination through the erased proof.
  {-# TERMINATING #-}
  untilGo : (p : a → Bool) → (f : a → a) → (x : a) → a
  untilGo p f x = if p x then x else untilGo p f (f x)

until : (p : a → Bool) → (f : a → a) → (x : a) → @0 ⦃ Until p f (p x) x ⦄ → a
until p f x = untilGo p f x

undefined : {@0 @(tactic absurd) i : ⊥} → a
undefined {i = ()}

error : {@0 @(tactic absurd) i : ⊥} → String → a
error {i = ()} err

errorWithoutStackTrace : {@0 @(tactic absurd) i : ⊥} → String → a
errorWithoutStackTrace {i = ()} err

-------------------------------------------------
-- Unsafe functions

coerce : @0 a ≡ b → a → b
coerce refl x = x

IsJust : Maybe a → Type
IsJust Nothing  = ⊥
IsJust (Just _) = ⊤

-------------------------------------------------
-- Instance re-exports

open Haskell.Prim.Bounded.Instances     public
open Haskell.Prim.Enum.Instances        public
open Haskell.Prim.Eq.Instances          public
open Haskell.Prim.Ord.Instances         public
open Haskell.Prim.Num.Instances         public
open Haskell.Prim.Show.Instances        public
open Haskell.Prim.Semigroup.Instances   public
open Haskell.Prim.Monoid.Instances      public
open Haskell.Prim.Functor.Instances     public
open Haskell.Prim.Applicative.Instances public
open Haskell.Prim.Monad.Instances       public
open Haskell.Prim.MonadFail.Instances   public
open Haskell.Prim.Foldable.Instances    public
open Haskell.Prim.Traversable.Instances public

-------------------------------------------------

-- Problematic features:
--  - [Partial]:  Could pass implicit/instance arguments to prove totality.
--  - [Float]:    Or Float (Agda floats are Doubles)
--  - [Infinite]: Define colists and map to Haskell lists?

-- Missing from the Haskell Prelude:
--
--     Float        [Float] (#30)
--
--     subtract, even, odd, gcd, lcm, (^), (^^),
--     fromIntegral, realToFrac (#512)
--
--     iterate, repeat, cycle          [Infinite] (#510)
--
--     ReadS, Read(readsPrec, readList),
--     reads, readParen, read, lex,
--     readIO, readLn (#511)
