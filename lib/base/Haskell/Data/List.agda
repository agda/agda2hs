module Haskell.Data.List where

open import Haskell.Prim
open import Haskell.Prim.Natural

open import Haskell.Prelude.Bool
open import Haskell.Prelude.Tuple
open import Haskell.Prelude.Int
open import Haskell.Prelude.Maybe
open import Haskell.Prelude.Eq
open import Haskell.Prelude.Ord
open import Haskell.Prelude.Num
open import Haskell.Prelude.Natural using (recNat)

open import Haskell.Control.Arrow

open import Haskell.Prelude.List public
  using (_++_; head; init; last; lengthNat; map; tail)
open import Haskell.Prelude.Foldable public
  using (null; length; foldl; foldl'; foldl1; foldr; foldr1; sum; product; maximum; minimum; elem)
open import Haskell.Data.Foldable public
  using (concat; concatMap; and; or; any; all; maximumBy; minimumBy; notElem; find)
open import Haskell.Data.Traversable public using (mapAccumL; mapAccumR)
open import Haskell.Data.String public using (lines; words; unlines; unwords)


variable i : Type

uncons : List a → Maybe (a × List a)
uncons []       = Nothing
uncons (x ∷ xs) = Just (x , xs)

unsnoc : List a → Maybe (List a × a)
unsnoc = foldr (λ x → Just ∘ maybe ([] , x) (λ (a , b) → x ∷ a , b)) Nothing

singleton : a → List a
singleton = _∷ []

compareLength : List a → Int → Ordering
compareLength xs n =
  if n < 0 then GT
  else go xs n
  where
    go : List a → Int → Ordering
    go = foldr (λ _ f m → if m > 0 then f (m - 1) else GT) (λ m → if m > 0 then LT else EQ)

foldl1' : (a → a → a) → (xs : List a) → @0 ⦃ NonEmpty xs ⦄ → a
foldl1' f (x ∷ xs) = foldl f x xs

scanl : (b → a → b) → b → List a → List b
scanl f z []       = z ∷ []
scanl f z (x ∷ xs) = z ∷ scanl f (f z x) xs

scanl' : (b → a → b) → b → List a → List b
scanl' = scanl

scanl1 : (a → a → a) → List a → List a
scanl1 f []       = []
scanl1 f (x ∷ xs) = scanl f x xs

scanr : (a → b → b) → b → List a → List b
scanr f z [] = z ∷ []
scanr f z (x ∷ xs) = case scanr f z xs of λ where
  []          → [] -- impossible
  (q ∷ qs)    → f x q ∷ q ∷ qs

scanr1 : (a → a → a) → List a → List a
scanr1 f []       = []
scanr1 f (x ∷ xs) = case scanr1 f xs of λ where
  []       → x ∷ []
  (q ∷ qs) → f x q ∷ q ∷ qs

replicateNat : Nat → a → List a
replicateNat = recNat (λ _ → _)
  (λ _ → [])
  (λ _ rec x → x ∷ rec x)

replicate : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → a → List a
replicate n = replicateNat (intToNat n)

takeNat : Nat → List a → List a
takeNat = recNat (λ _ → _)
  (λ _ → [])
  (λ _ rec xs → case xs of λ where
    [] → []
    (x ∷ xs') → x ∷ rec xs')

take : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a
take n xs = takeNat (intToNat n) xs

dropNat : Nat → List a → List a
dropNat = recNat (λ _ → _)
  (λ xs → xs)
  (λ _ rec xs → case xs of λ where
    [] → []
    (_ ∷ xs') → rec xs')

drop : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a
drop n xs = dropNat (intToNat n) xs

splitAtNat : (n : Nat) → List a → List a × List a
splitAtNat = recNat (λ _ → _)
  (λ xs → [] , xs)
  (λ _ rec xs → case xs of λ where
    [] → [] , []
    (x ∷ xs') → case rec xs' of λ where
      (ys , zs) → x ∷ ys , zs)

splitAt : (n : Int) → @0 ⦃ IsNonNegativeInt n ⦄ → List a → List a × List a
splitAt n xs = splitAtNat (intToNat n) xs

takeWhile : (a → Bool) → List a → List a
takeWhile p [] = []
takeWhile p (x ∷ xs) = if p x then x ∷ takeWhile p xs else []

dropWhile : (a → Bool) → List a → List a
dropWhile p [] = []
dropWhile p (x ∷ xs) = if p x then dropWhile p xs else x ∷ xs

dropWhileEnd : (a → Bool) → List a → List a
dropWhileEnd p = foldr (λ x xs → if p x && null xs then [] else x ∷ xs) []

span : (a → Bool) → List a → List a × List a
span p [] = [] , []
span p (x ∷ xs) = if p x then first (x ∷_) (span p xs)
                         else ([] , x ∷ xs)

break : (a → Bool) → List a → List a × List a
break p = span (not ∘ p)

stripPrefix : ⦃ Eq a ⦄ → List a → List a → Maybe (List a)
stripPrefix []       ys       = Just ys
stripPrefix _        []       = Nothing
stripPrefix (x ∷ xs) (y ∷ ys) = if x == y then stripPrefix xs ys else Nothing

reverse : List a → List a
reverse = foldl (flip _∷_) []

inits : List a → List (List a)
inits = map reverse ∘ scanl (flip _∷_) []

tails : List a → List (List a)
tails []          = singleton []
tails (x ∷ xs')   = (x ∷ xs') ∷ tails xs'

isPrefixOf : ⦃ Eq a ⦄ → List a → List a → Bool
isPrefixOf []       _        = True
isPrefixOf _        []       = False
isPrefixOf (x ∷ xs) (y ∷ ys) = x == y && isPrefixOf xs ys

isSuffixOf : ⦃ Eq a ⦄ → List a → List a → Bool
isSuffixOf xs ys = isPrefixOf (reverse xs) (reverse ys)

isInfixOf : ⦃ Eq a ⦄ → List a → List a → Bool
isInfixOf xs ys = any (isPrefixOf xs) (tails ys)

isSubsequenceOf : ⦃ Eq a ⦄ → List a → List a → Bool
isSubsequenceOf []           _        = True
isSubsequenceOf _            []       = False
isSubsequenceOf (x ∷ xs') (y ∷ ys) = if x == y then isSubsequenceOf xs' ys
                                     else isSubsequenceOf (x ∷ xs') ys

lookup : ⦃ Eq a ⦄ → a → List (a × b) → Maybe b
lookup _ []              = Nothing
lookup k ((x , y) ∷ xys) = if k == x then Just y else lookup k xys

filter : (a → Bool) → List a → List a
filter p []       = []
filter p (x ∷ xs) = if p x then x ∷ filter p xs else filter p xs

partition : (a → Bool) → List a → (List a × List a)
partition p xs = (filter p xs , filter (not ∘ p) xs)
{-# COMPILE AGDA2HS partition existing #-}

infixl 9 _!?_
_!?_ : List a → Int → Maybe a
[]       !? _ = Nothing
(x ∷ xs) !? n = case compare n 0 of λ where
  LT → Nothing
  EQ → Just x
  GT → xs !? (n - 1)

indexNat : ∀ {a : Type} → (xs : List a) (n : Nat) → @0 ⦃ IsTrue (n < lengthNat xs) ⦄ → a
indexNat {a = a} xs n ⦃ p ⦄ = go n xs ⦃ p ⦄
  where
    z : (ys : List a) → @0 ⦃ IsTrue (0 < lengthNat ys) ⦄ → a
    z (x ∷ _) = x
    z [] ⦃ () ⦄

    step : (k : Nat) → ((ys : List a) → @0 ⦃ IsTrue (k < lengthNat ys) ⦄ → a)
         → (ys : List a) → @0 ⦃ IsTrue (suc k < lengthNat ys) ⦄ → a
    step k rec (x ∷ xs) ⦃ q ⦄ = rec xs ⦃ q ⦄
    step k rec [] ⦃ () ⦄

    go : (k : Nat) → (ys : List a) → @0 ⦃ IsTrue (k < lengthNat ys) ⦄ → a
    go = recNat (λ _ → _) z step

infixl 9 _!!ᴺ_
_!!ᴺ_ : ∀ {a : Type} → (xs : List a) (n : Nat) → @0 ⦃ IsTrue (n < lengthNat xs) ⦄ → a
_!!ᴺ_ = indexNat

infixl 9 _!!_
_!!_ : (xs : List a) (n : Int)
     → ⦃ @0 _ : IsNonNegativeInt n ⦄
     → ⦃ @0 _  : IsTrue (intToNat n < lengthNat xs) ⦄ → a
_!!_ xs n = indexNat xs (intToNat n)

findIndices : (a → Bool) → List a → List Int
findIndices p xs = let go x r k = if p x then k ∷ r (k + 1) else r (k + 1)
                   in foldr go (const []) xs 0

findIndex : (a → Bool) → List a → Maybe Int
findIndex p xs = case findIndices p xs of λ where
  []      → Nothing
  (x ∷ _) → Just x

elemIndices : ⦃ Eq a ⦄ → a → List a → List Int
elemIndices x = findIndices (x ==_)

elemIndex : ⦃ Eq a ⦄ → a → List a → Maybe Int
elemIndex x = findIndex (x ==_)

zipWith : (a → b → c) → List a → List b → List c
zipWith f []       _        = []
zipWith f _        []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

zipWith3 : (a → b → c → d) → List a → List b → List c → List d
zipWith3 f []       _        _        = []
zipWith3 f _        []       _        = []
zipWith3 f _        _        []       = []
zipWith3 f (x ∷ xs) (y ∷ ys) (z ∷ zs) = f x y z ∷ zipWith3 f xs ys zs

zip : List a → List b → List (a × b)
zip []       _        = []
zip _        []       = []
zip (x ∷ xs) (y ∷ ys) = (x , y) ∷ zip xs ys

zip3 : List a → List b → List c → List (a × b × c)
zip3 = zipWith3 _,_,_

unzip : List (a × b) → List a × List b
unzip []              = [] , []
unzip ((x , y) ∷ xys) = (x ∷_) *** (y ∷_) $ unzip xys

unzip3 : List (a × b × c) → List a × List b × List c
unzip3 []                   = [] , [] , []
unzip3 ((x , y , z) ∷ xyzs) = case unzip3 xyzs of λ where
  (xs , ys , zs) → x ∷ xs , y ∷ ys , z ∷ zs

intersperse : a → List a → List a
intersperse _   []       = []
intersperse sep (x ∷ xs) = x ∷ prependToAll sep xs
  where
    prependToAll : a → List a → List a
    prependToAll _   []       = []
    prependToAll sep (x ∷ xs) = sep ∷ x ∷ prependToAll sep xs

intercalate : List a → List (List a) → List a
intercalate xs xss = concat (intersperse xs xss)

subsequences : List a → List (List a)
subsequences xs = [] ∷ nonEmptySubsequences xs
  where
    nonEmptySubsequences : List a → List (List a)
    nonEmptySubsequences []       = []
    nonEmptySubsequences (x ∷ xs) = let f ys r = ys ∷ (x ∷ ys) ∷ r
                                    in singleton x ∷ foldr f [] (nonEmptySubsequences xs)

nubBy : (a → a → Bool) → List a → List a
nubBy eq [] = []
nubBy eq (x ∷ xs) = x ∷ filter (not ∘ eq x) (nubBy eq xs)

nub : ⦃ Eq a ⦄ → List a → List a
nub = nubBy _==_
{-# COMPILE AGDA2HS nub existing #-}

deleteBy : (a → a → Bool) → a → List a → List a
deleteBy _  _ []       = []
deleteBy eq x (x' ∷ xs) = if eq x x' then xs else x' ∷ deleteBy eq x xs

delete : ⦃ Eq a ⦄ → a → List a → List a
delete = deleteBy _==_

deleteFirstsBy : (a → a → Bool) → List a → List a → List a
deleteFirstsBy eq = foldl (flip (deleteBy eq))

infix 5 _\\_
_\\_ : ⦃ Eq a ⦄ → List a → List a → List a
_\\_ = deleteFirstsBy _==_

unionBy : (a → a → Bool) → List a → List a → List a
unionBy eq xs ys = xs ++ deleteFirstsBy eq (nubBy eq ys) xs

union : ⦃ Eq a ⦄ → List a → List a → List a
union = unionBy _==_

intersectBy : (a → a → Bool) → List a → List a → List a
intersectBy eq xs ys = filter (λ x → any (eq x) ys) xs

intersect : ⦃ Eq a ⦄ → List a → List a → List a
intersect = intersectBy _==_

insertBy : (a → a → Ordering) → a → List a → List a
insertBy _   x []           = singleton x
insertBy cmp x (y ∷ ys') = case cmp x y of λ where
  GT → y ∷ insertBy cmp x ys'
  _  → x ∷ y ∷ ys'

insert : ⦃ Ord a ⦄ → a → List a → List a
insert = insertBy compare

sortBy : (a → a → Ordering) → List a → List a
sortBy cmp = foldr (insertBy cmp) []
{-# COMPILE AGDA2HS sortBy existing #-}

sort : ⦃ Ord a ⦄ → List a → List a
sort = sortBy compare
{-# COMPILE AGDA2HS sort existing #-}

sortOn : ⦃ Ord b ⦄ → (a → b) → List a → List a
sortOn f =
    map snd
    ∘ sortBy (λ p p' → compare (fst p) (fst p'))
    ∘ map (λ x → (f x , x))
{-# COMPILE AGDA2HS sortOn existing #-}

-- Omitted for now:
-- [obviously non-terminating]
-- - 'iterate :: (a -> a) -> a -> [a]'
-- - 'repeat :: a -> [a]'
-- - 'cycle :: [a] -> [a]'
-- - 'unfoldr :: (b -> Maybe (a, b)) -> b -> [a]'

-- [hard to prove termination]
-- - 'groupBy :: (a -> a -> Bool) -> [a] -> [[a]]'
-- - 'group :: Eq a => [a] -> [[a]]'
-- - 'transpose :: [[a]] -> [[a]]'
-- - 'permutations :: [a] -> [[a]]'

-- [type signature includes currently not supported (?) `NonEmpty` type]
-- - 'inits1 :: [a] -> [NonEmpty a]'
-- - 'tails1 :: [a] -> [NonEmpty a]'

-- - 'zipWith4', 'zipWith5', 'zipWith6', 'zipWith7'
-- - 'zip4', 'zip5', 'zip6', 'zip7'
-- - 'unzip4', 'unzip5', 'unzip6', 'unzip7'

-- - 'genericLength :: Num i => [a] -> i'
-- - 'genericTake :: Integral i => i -> [a] -> [a]'
-- - 'genericDrop :: Integral i => i -> [a] -> [a]'
-- - 'genericSplitAt :: Integral i => i -> [a] -> ([a], [a])'
-- - 'genericIndex :: Integral i => [a] -> i -> a'
-- - 'genericReplicate :: Integral i => i -> a -> [a]'
