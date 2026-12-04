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
open import Haskell.Prim.Absurd public
  using (absurd)
open import Haskell.Prim.Bool public
  using (_&&_; _||_; not; otherwise)
open import Haskell.Prim.Bounded public
  using (Bounded; BoundedAbove; BoundedBelow; iBounded; iBoundedAboveBool;
         iBoundedAboveChar; iBoundedAboveInt; iBoundedAboveOrdering;
         iBoundedAboveTuple₂; iBoundedAboveTuple₃; iBoundedAboveUnit;
         iBoundedAboveWord; iBoundedBelowBool; iBoundedBelowChar;
         iBoundedBelowInt; iBoundedBelowNat; iBoundedBelowOrdering;
         iBoundedBelowTuple₂; iBoundedBelowTuple₃; iBoundedBelowUnit;
         iBoundedBelowWord; maxBound; minBound; module Bounded;
         module BoundedAbove; module BoundedBelow)
open import Haskell.Prim.Char public
  using (eqChar)
open import Haskell.Prim.Double public
  using (Double; iNegativeDouble; iNumberDouble; primACos; primASin; primATan;
         primATan2; primCeiling; primCos; primExp; primFloatACos;
         primFloatACosh; primFloatASin; primFloatASinh; primFloatATan;
         primFloatATan2; primFloatATanh; primFloatCeiling; primFloatCos;
         primFloatCosh; primFloatDecode; primFloatDiv; primFloatEncode;
         primFloatEquality; primFloatExp; primFloatFloor; primFloatInequality;
         primFloatIsInfinite; primFloatIsNaN; primFloatIsNegativeZero;
         primFloatIsSafeInteger; primFloatLess; primFloatLog; primFloatMinus;
         primFloatNegate; primFloatNumericalEquality; primFloatNumericalLess;
         primFloatPlus; primFloatPow; primFloatRound; primFloatSin;
         primFloatSinh; primFloatSqrt; primFloatTan; primFloatTanh;
         primFloatTimes; primFloatToRatio; primFloatToWord64; primFloor;
         primIntToFloat; primLog; primNatToFloat; primRatioToFloat; primRound;
         primShowFloat; primSin; primTan)
open import Haskell.Prim.Either public
  using (Either; Left; Right; either; testBool; module Either)
open import Haskell.Prim.Enum public
  using (BoundedAboveEnum; BoundedBelowEnum; Enum; IfBoundedAbove;
         IfBoundedBelow; enumFrom; enumFromThen; enumFromThenTo; enumFromTo;
         fromEnum; iEnumBool; iEnumChar; iEnumInt; iEnumInteger; iEnumNat;
         iEnumOrdering; iEnumUnit; iEnumWord; pred; succ; toEnum; module Enum)
open import Haskell.Prim.Int public
  using (Int; IsNonNegativeInt; absInt; addInt; eqInt; iNegativeInt; iNumberInt;
         int64; intToInteger; intToNat; intToWord; integerToInt; isNegativeInt;
         ltInt; mulInt; negateInt; showInt; signInt; subInt; unsafeIntToNat;
         module Int)
open import Haskell.Prim.Integer public
  using (IsNonNegativeInteger; absInteger; addInteger; eqInteger;
         iNegativeInteger; iNumberInteger; isNegativeInteger; ltInteger;
         mulInteger; negateInteger; showInteger; signInteger; subInteger;
         module Internal)
open import Haskell.Prim.IO public
  using (FilePath; IO; appendFile; getChar; getContents; getLine; interact;
         print; putChar; putStr; putStrLn; readFile; writeFile)
open import Haskell.Prim.Maybe public
  using (Just; Maybe; Nothing; maybe; module Maybe)
open import Haskell.Prim.Tuple public
  using (_,_; _,_,_; _×_; _×_×_; curry; fst; snd; uncurry; module _×_;
         module _×_×_)
open import Haskell.Prim.Word public
  using (Word; addWord; eqWord; iNumberWord; integerToWord; ltWord; mulWord;
         negateWord; showWord; subWord; wordToInteger; module WordInternal)
open import Haskell.Prim.Eq public
  using (_/=_; _==_; Eq; iEqBool; iEqChar; iEqDouble; iEqEither; iEqInt;
         iEqInteger; iEqList; iEqMaybe; iEqNat; iEqTuple₂; iEqTuple₃; iEqUnit;
         iEqWord; module Eq)
open import Haskell.Prim.Ord public
  using (_<_; _<=_; _>_; _>=_; EQ; GT; LT; Ord; OrdFromCompare; OrdFromLessThan;
         Ordering; compare; iEqOrdering; iMonoidOrdering; iOrdBool; iOrdChar;
         iOrdDouble; iOrdEither; iOrdFromCompareBool; iOrdFromCompareEither;
         iOrdFromCompareList; iOrdFromCompareMaybe; iOrdFromCompareOrdering;
         iOrdFromCompareTuple₂; iOrdFromCompareTuple₃; iOrdFromCompareUnit;
         iOrdFromLessThanChar; iOrdFromLessThanDouble; iOrdFromLessThanInt;
         iOrdFromLessThanInteger; iOrdFromLessThanNat; iOrdFromLessThanWord;
         iOrdInt; iOrdInteger; iOrdList; iOrdMaybe; iOrdNat; iOrdOrdering;
         iOrdTuple₂; iOrdTuple₃; iOrdUnit; iOrdWord; iSemigroupOrdering; max;
         min; super; module Ord; module OrdFromCompare; module OrdFromLessThan;
         module Ordering)
open import Haskell.Prim.Num public
  using (_*_; _+_; _-_; FromIntegerOK'; MinusOK; MonoidProduct; MonoidSum;
         NegateOK; Num; abs; fromInteger; iNumDouble; iNumInt; iNumInteger;
         iNumNat; iNumWord; negate; numberFromNum; oneOK; signum; zeroOK;
         module FromIntegerOK'; module Num)
open import Haskell.Prim.Show public
  using (Show; ShowS; Show₁; Show₂; defaultShowList; iShowBool; iShowChar;
         iShowDouble; iShowEither; iShowInt; iShowInteger; iShowList;
         iShowMaybe; iShowNat; iShowTuple₂; iShowTuple₃; iShowWord; iShow₁Char;
         iShow₁Either; iShow₁List; iShow₁Maybe; iShow₁Tuple₂; iShow₁Tuple₃;
         iShow₂Bool; iShow₂Double; iShow₂Int; iShow₂Integer; iShow₂Nat;
         iShow₂Word; show; showChar; showList; showParen; showString; shows;
         showsPrec; module Show; module Show₁; module Show₂)
open import Haskell.Prim.Semigroup public
  using (_<>_; Semigroup; iSemigroupEither; iSemigroupFun; iSemigroupList;
         iSemigroupMaybe; iSemigroupTuple₂; iSemigroupTuple₃; iSemigroupUnit;
         module Semigroup)
open import Haskell.Prim.Monoid public
  using (DefaultMonoid; Monoid; MonoidConj; MonoidDisj; MonoidEndo;
         MonoidEndoᵒᵖ; MonoidFirst; MonoidLast; iDefaultMonoidFun;
         iDefaultMonoidList; iDefaultMonoidMaybe; iDefaultMonoidTuple₂;
         iDefaultMonoidTuple₃; iDefaultMonoidUnit; iMonoidFun; iMonoidList;
         iMonoidMaybe; iMonoidTuple₂; iMonoidTuple₃; iMonoidUnit; mappend;
         mconcat; mempty; super; module DefaultMonoid; module Monoid)

open import Haskell.Prim.Floating public
  using (_**_; Floating; acos; acosh; asin; asinh; atan; atanh; cos; cosh; exp;
         iFloatingDouble; log; logBase; pi; sin; sinh; sqrt; tan; tanh;
         module Floating)
open import Haskell.Prim.Fractional public
  using (_/_; Fractional; fromRational; iFractionalDouble; iFractionalRational;
         recip; module Fractional)
open import Haskell.Prim.Integral public
  using (Integral; div; divMod; iIntegralInt; iIntegralInteger; iIntegralNat;
         iIntegralWord; mod; quot; quotRem; rem; toInteger; module Integral)
open import Haskell.Prim.Rational public
  using (_:%_; Ratio; Rational; denominator; numerator; module Ratio)
open import Haskell.Prim.Real public
  using (Real; iRealDouble; iRealInt; iRealInteger; iRealNat; iRealRational;
         iRealWord; toRational; module Real)
open import Haskell.Prim.RealFloat public
  using (RealFloat; atan2; decodeFloat; encodeFloat; exponent; floatDigits;
         floatRadix; floatRange; iRealFloatDouble; isDenormalized; isIEEE;
         isInfinite; isNaN; isNegativeZero; scaleFloat; significand;
         module RealFloat)
open import Haskell.Prim.RealFrac public
  using (RealFrac; ceiling; floor; iRealFracDouble; iRealFracRational;
         properFraction; round; truncate; module RealFrac)


import Haskell.Data.Functor
import Haskell.Control.Monad
import Haskell.Data.Foldable

-- Functor, DefaultFunctor and their instances live in Haskell.Prim.Functor.
open import Haskell.Prim.Functor public
  using (_<$_; DefaultFunctor; Functor; fmap; iDefaultFunctorEither;
         iDefaultFunctorFun; iDefaultFunctorIO; iDefaultFunctorList;
         iDefaultFunctorMaybe; iDefaultFunctorTuple₂; iDefaultFunctorTuple₃;
         iFunctorEither; iFunctorFun; iFunctorIO; iFunctorList; iFunctorMaybe;
         iFunctorTuple₂; iFunctorTuple₃; module DefaultFunctor; module Functor)

infixl 4 _<$>_
_<$>_ : ⦃ Functor f ⦄ → (a → b) → f a → f b
_<$>_ = Haskell.Data.Functor._<$>_

-------------------------------------------------

open import Haskell.Prim.Applicative public
  using (_*>_; _<*_; _<*>_; Applicative; ApplicativeFrom<*>;
         ApplicativeFromLiftA2; iApplicativeEither; iApplicativeFun;
         iApplicativeIO; iApplicativeList; iApplicativeMaybe;
         iApplicativeTuple₂; iApplicativeTuple₃; iDefaultApplicativeEither;
         iDefaultApplicativeFun; iDefaultApplicativeIO; iDefaultApplicativeList;
         iDefaultApplicativeMaybe; iDefaultApplicativeTuple₂;
         iDefaultApplicativeTuple₃; liftA2; mk; pure; super; module Applicative;
         module ApplicativeFrom<*>; module ApplicativeFromLiftA2)

-------------------------------------------------

open import Haskell.Prim.Monad public
  using (_>>_; _>>=_; DefaultMonad; Monad; iDefaultMonadEither;
         iDefaultMonadFun; iDefaultMonadIO; iDefaultMonadList;
         iDefaultMonadMaybe; iDefaultMonadTuple₂; iDefaultMonadTuple₃;
         iMonadEither; iMonadFun; iMonadIO; iMonadList; iMonadMaybe;
         iMonadTuple₂; iMonadTuple₃; return; super; module DefaultMonad;
         module Do; module Dont; module Monad)
open import Haskell.Prim.MonadFail public
  using (MonadFail; MonadFailList; MonadFailMaybe; fail; iMonadFailIO; super;
         module MonadFail)

infixr 1 _=<<_
_=<<_ : ⦃ Monad m ⦄ → (a → m b) → m a → m b
_=<<_ = Haskell.Control.Monad._=<<_

-------------------------------------------------

open import Haskell.Prim.Foldable public
  using (DefaultFoldable; Foldable; elem; foldMap; foldl; foldl'; foldl1; foldr;
         foldr1; iDefaultFoldableEither; iDefaultFoldableList;
         iDefaultFoldableMaybe; iDefaultFoldablePair; iFoldableEither;
         iFoldableList; iFoldableMaybe; iFoldablePair; maximum; minimum;
         product; sum; module DefaultFoldable; module Foldable)

mapM₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → (a → m b) → t a → m ⊤
mapM₋ = Haskell.Data.Foldable.mapM₋

sequence₋ : ⦃ Foldable t ⦄ → ⦃ Monad m ⦄ → t (m a) → m ⊤
sequence₋ = Haskell.Data.Foldable.sequence₋

-------------------------------------------------

open import Haskell.Prim.Traversable public
  using (DefaultTraversable; Traversable; foldable; functor;
         iDefaultTraversableEither; iDefaultTraversableList;
         iDefaultTraversableMaybe; iDefaultTraversablePair; iTraversableEither;
         iTraversableList; iTraversableMaybe; iTraversablePair; mapM; sequence;
         sequenceA; traverse; module DefaultTraversable; module Traversable)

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
--     until [Partial] (#515)
--
--     iterate, repeat, cycle          [Infinite] (#510)
--
--     ReadS, Read(readsPrec, readList),
--     reads, readParen, read, lex,
--     readIO, readLn (#511)
