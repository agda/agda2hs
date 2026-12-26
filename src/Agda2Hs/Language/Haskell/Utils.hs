
module Agda2Hs.Language.Haskell.Utils where

import Prelude hiding ( foldl' )

import Control.Monad ( guard )

import Data.Char ( isSpace )
import Data.Data ( Data, cast, toConstr )
import Data.Generics
  ( everything
  , everythingWithContext
  , everywhere
  , extQ
  , extT
  , listify
  , mkQ
  , mkT
  )
import Data.Generics.Twins ( gzipWithQ )
import Data.List ( find, foldl', intercalate, isInfixOf, isPrefixOf )
import Data.Map ( Map )

import qualified Data.Map as Map

import Language.Haskell.Exts hiding ( Lazy, Strict )

import Agda.Syntax.Position

import Agda.Utils.FileName ( mkAbsolute )
import Agda.Utils.List ( initLast )
import Agda.Utils.Maybe ( boolToMaybe )
import Agda.Utils.Maybe.Strict ( toStrict )
import System.FilePath ( isAbsolute )

-- Names ------------------------------------------------------------------


validVarId :: String -> Bool
validVarId s = case lexTokenStream s of
  ParseOk [Loc _ VarId{}] -> True
  _ -> False

validConId :: String -> Bool
validConId s = case lexTokenStream s of
  ParseOk [Loc _ ConId{}] -> True
  _ -> False

validModuleName :: ModuleName () -> Bool
validModuleName (ModuleName _ name) = all validConId $ splitOnDot name
  where
    splitOnDot s =
      let (part, rest) = break (== '.') s
      in part : case rest of
        []      -> []
        _:parts -> splitOnDot parts

validVarSym :: String -> Bool
validVarSym s = case lexTokenStream s of
  ParseOk [Loc _ VarSym{}] -> True
  _ -> False

validConSym :: String -> Bool
validConSym s = case lexTokenStream s of
  ParseOk [Loc _ ConSym{}] -> True
  _ -> False

validVarName :: Name () -> Bool
validVarName (Ident _ s)  = validVarId s
validVarName (Symbol _ s) = validVarSym s

validTypeName :: Name () -> Bool
validTypeName (Ident _ s) = validConId s
validTypeName (Symbol _ s) = validVarSym s || validConSym s -- type operators need not start with a colon

validConName :: Name () -> Bool
validConName (Ident _ s)  = validConId s
validConName (Symbol _ s) = validConSym s

isInfix :: String -> Maybe String
isInfix ('_' : f) = do
  (op, '_') <- initLast f
  guard $ not $ '_' `elem` op
  return op
isInfix _ = Nothing

hsName :: String -> Name ()
hsName x
  | Just op <- isInfix x = Symbol () op
  | otherwise            = Ident () (map underscore x)
  where
    -- Agda uses underscores for operators, which means that you can't have both mapM and mapM_
    -- without getting ambiguities. To work around this we translate subscript '-' to underscore.
    underscore '₋' = '_'
    underscore c   = c

extToName :: KnownExtension -> Name ()
extToName = Ident () . show

hsModuleName :: String -> ModuleName ()
hsModuleName = ModuleName ()

isOpName :: Name () -> Bool
isOpName (Symbol {}) = True
isOpName _ = False

isOp :: QName () -> Bool
isOp (UnQual _ Symbol{}) = True
isOp (Special _ Cons{})  = True
isOp _                   = False

isSpecial :: QName () -> Bool
isSpecial (Special _ _)  = True
isSpecial _              = False

unQual :: QName () -> Name ()
unQual (UnQual _ n) = n
unQual (Qual _ _ n) = n
unQual (Special _ _)  = error "Unexpected special con"

definedName :: Match l -> Name l
definedName (Match _ f _ _ _) = f
definedName (InfixMatch _ _ f _ _ _) = f

-- | The name declared by a declaration head.
declHeadName :: DeclHead l -> Name l
declHeadName = \case
  DHead _ n     -> n
  DHInfix _ _ n -> n
  DHParen _ dh  -> declHeadName dh
  DHApp _ dh _  -> declHeadName dh

-- | The top-level names declared by a declaration. Type signatures, fixity
--   declarations, and instances do not declare a new entity and are ignored.
declaredNames :: Decl l -> [Name l]
declaredNames = \case
  TypeDecl _ dh _          -> [declHeadName dh]
  DataDecl _ _ _ dh _ _    -> [declHeadName dh]
  GDataDecl _ _ _ dh _ _ _ -> [declHeadName dh]
  ClassDecl _ _ dh _ _     -> [declHeadName dh]
  FunBind _ ms             -> take 1 (map definedName ms)
  PatBind _ p _ _          -> [n | PVar _ n <- [p]]
  _                        -> []

-- Alpha-equivalence --------------------------------------------------------

-- | Renamings for locally bound term and type variables.
--
-- Term and type variables live in separate namespaces in Haskell, so they are
-- kept apart to avoid confusing, for example, a pattern variable with a type
-- variable of the same name.
data AlphaRenaming = AlphaRenaming
  { termRenaming :: [(Name (), Name ())]
  , typeRenaming :: [(Name (), Name ())]
  }

emptyAlphaRenaming :: AlphaRenaming
emptyAlphaRenaming = AlphaRenaming [] []

-- | Add binders, ordered innermost first, to a renaming.
addTermBinders :: [(Name (), Name ())] -> AlphaRenaming -> AlphaRenaming
addTermBinders binders ren = ren { termRenaming = binders ++ termRenaming ren }

addTypeBinders :: [(Name (), Name ())] -> AlphaRenaming -> AlphaRenaming
addTypeBinders binders ren = ren { typeRenaming = binders ++ typeRenaming ren }

-- | Compare two Haskell terms up to alpha-equivalence of locally bound names.
--
-- Local variables (pattern variables, type variables, lambda and @let@ bound
-- variables, and names bound in a @do@ block) and the names of auxiliary
-- definitions from a @where@ block may differ between the two terms.
alphaEq :: Data a => a -> a -> Bool
alphaEq = eqAlpha emptyAlphaRenaming

-- | Like 'alphaEq', starting with an existing term and type renaming.
alphaEqWith :: Data a => AlphaRenaming -> a -> a -> Bool
alphaEqWith = eqAlpha

-- | Like 'alphaEq', but starting with a renaming of type variables. This is
-- needed when comparing Haskell code in which the names in question are bound
-- by, for example, a datatype's type parameters.
alphaEqWithTypeRenaming :: Data a => [(Name (), Name ())] -> a -> a -> Bool
alphaEqWithTypeRenaming tyRen =
  alphaEqWith emptyAlphaRenaming { typeRenaming = tyRen }

-- | Compare two types up to alpha-equivalence and return the renaming pairing
-- their type variables (both explicitly and implicitly quantified ones). The
-- result is 'Nothing' if the types are not alpha-equivalent.
matchType :: Type () -> Type () -> Maybe AlphaRenaming
matchType t1 t2
  | eqType ren t1 t2 = Just ren
  | otherwise = Nothing
  where
    explicit = case (unParen t1, unParen t2) of
      (TyForall _ mvs _ _, TyForall _ mvs2 _ _) ->
        zip (tyVarBinders mvs) (tyVarBinders mvs2)
      _ -> []
    free = zip (freeVars [] t1) (freeVars [] t2)
    ren = emptyAlphaRenaming { typeRenaming = explicit ++ free }

    unParen (TyParen _ t) = unParen t
    unParen t = t

eqAlpha :: forall d e. (Data d, Data e) => AlphaRenaming -> d -> e -> Bool
eqAlpha ren x y
  | Just (x' :: Match ())    <- cast x, Just (y' :: Match ())    <- cast y = eqMatch ren x' y'
  | Just (x' :: Alt ())      <- cast x, Just (y' :: Alt ())      <- cast y = eqAlt ren x' y'
  | Just (x' :: Exp ())      <- cast x, Just (y' :: Exp ())      <- cast y = eqExp ren x' y'
  | Just (x' :: Type ())     <- cast x, Just (y' :: Type ())     <- cast y = eqType ren x' y'
  | Just (x' :: Decl ())     <- cast x, Just (y' :: Decl ())     <- cast y = eqDecl ren x' y'
  | Just (x' :: InstRule ()) <- cast x, Just (y' :: InstRule ()) <- cast y = eqInstRule ren x' y'
  | Just (x' :: InstHead ()) <- cast x, Just (y' :: InstHead ()) <- cast y = eqInstHead ren x' y'
  | Just (x' :: TyVarBind ()) <- cast x, Just (y' :: TyVarBind ()) <- cast y = eqTyVarBind ren x' y'
  | Just (x' :: QName ())    <- cast x, Just (y' :: QName ())    <- cast y = eqQName ren x' y'
  | Just (x' :: Name ())     <- cast x, Just (y' :: Name ())     <- cast y = eqTermName ren x' y'
  | otherwise = eqStruct ren x y

-- | Compare two values structurally, assuming they have the same constructor.
eqStruct :: forall d e. (Data d, Data e) => AlphaRenaming -> d -> e -> Bool
eqStruct ren x y = toConstr x == toConstr y && and (gzipWithQ (eqAlpha ren) x y)

-- | Compare two names under the given renaming. The renaming is ordered from
-- innermost to outermost binding. The first entry that mentions either name
-- determines which binder each of them refers to; if they refer to different
-- binders (or one is free and the other bound) the names are not equal.
eqNameWith :: [(Name (), Name ())] -> Name () -> Name () -> Bool
eqNameWith ren x y = case find (\(x', y') -> x' == x || y' == y) ren of
  Just (x', y') -> x' == x && y' == y
  Nothing -> x == y

eqTermName :: AlphaRenaming -> Name () -> Name () -> Bool
eqTermName ren = eqNameWith (termRenaming ren)

eqTypeName :: AlphaRenaming -> Name () -> Name () -> Bool
eqTypeName ren = eqNameWith (typeRenaming ren)

eqQName :: AlphaRenaming -> QName () -> QName () -> Bool
eqQName ren (UnQual _ x) (UnQual _ y) = eqTermName ren x y
eqQName _ x y = x == y

eqTyVarBind :: AlphaRenaming -> TyVarBind () -> TyVarBind () -> Bool
eqTyVarBind ren (KindedVar _ x k) (KindedVar _ y k2) =
  eqTypeName ren x y && eqType ren k k2
eqTyVarBind ren (UnkindedVar _ x) (UnkindedVar _ y) = eqTypeName ren x y
eqTyVarBind _ _ _ = False

eqInstHead :: AlphaRenaming -> InstHead () -> InstHead () -> Bool
eqInstHead _ (IHCon _ x) (IHCon _ y) = x == y
eqInstHead ren (IHInfix _ a x) (IHInfix _ b y) = eqType ren a b && x == y
eqInstHead ren (IHParen _ x) (IHParen _ y) = eqInstHead ren x y
eqInstHead ren (IHApp _ f a) (IHApp _ g b) = eqInstHead ren f g && eqType ren a b
eqInstHead _ _ _ = False

-- Clauses

eqMatch :: AlphaRenaming -> Match () -> Match () -> Bool
eqMatch ren (Match _ f ps rhs bnds) (Match _ g qs rhs2 bnds2) =
      eqAlpha ren f g
   && eqAlpha ren' ps qs
   && eqAlpha ren' rhs rhs2
   && eqAlpha ren' bnds bnds2
  where ren' = addTermBinders (localBinders ps bnds qs bnds2) ren
eqMatch ren (InfixMatch _ p f ps rhs bnds) (InfixMatch _ q g qs rhs2 bnds2) =
      eqAlpha ren f g
   && eqAlpha ren' (p : ps) (q : qs)
   && eqAlpha ren' rhs rhs2
   && eqAlpha ren' bnds bnds2
  where ren' = addTermBinders (localBinders (p : ps) bnds (q : qs) bnds2) ren
eqMatch _ _ _ = False

eqAlt :: AlphaRenaming -> Alt () -> Alt () -> Bool
eqAlt ren (Alt _ p rhs bnds) (Alt _ q rhs2 bnds2) =
      eqAlpha ren' p q
   && eqAlpha ren' rhs rhs2
   && eqAlpha ren' bnds bnds2
  where ren' = addTermBinders (localBinders [p] bnds [q] bnds2) ren

-- | Extend a renaming with the pattern variables of some patterns and the
-- names declared by a @where@ block.
localBinders :: [Pat ()] -> Maybe (Binds ()) -> [Pat ()] -> Maybe (Binds ()) -> [(Name (), Name ())]
localBinders ps bnds qs bnds2 =
  zip (patBinders ps) (patBinders qs) ++ zip (bindsBinders bnds) (bindsBinders bnds2)

-- Expressions

eqExp :: AlphaRenaming -> Exp () -> Exp () -> Bool
eqExp ren (Lambda _ ps e) (Lambda _ qs f) =
      eqAlpha ren' ps qs && eqAlpha ren' e f
  where ren' = addTermBinders (zip (patBinders ps) (patBinders qs)) ren
eqExp ren (Let _ bnds e) (Let _ bnds2 f) =
      eqAlpha ren' bnds bnds2 && eqAlpha ren' e f
  where ren' = addTermBinders (zip (bindsBinders (Just bnds)) (bindsBinders (Just bnds2))) ren
eqExp ren (Do _ ss) (Do _ ts) = eqDo ren ss ts
eqExp ren (MDo _ ss) (MDo _ ts) = eqDo ren ss ts
eqExp ren x y = eqStruct ren x y

eqDo :: AlphaRenaming -> [Stmt ()] -> [Stmt ()] -> Bool
eqDo ren (s : ss) (t : ts) = eqStmt ren s t && eqDo (stmtBinders s t ren) ss ts
eqDo _ [] [] = True
eqDo _ _ _ = False

eqStmt :: AlphaRenaming -> Stmt () -> Stmt () -> Bool
eqStmt ren (Generator _ p e) (Generator _ q f) =
      eqAlpha ren' p q && eqAlpha ren e f
  where ren' = addTermBinders (zip (patBinders p) (patBinders q)) ren
eqStmt ren (Qualifier _ e) (Qualifier _ f) = eqAlpha ren e f
eqStmt ren (LetStmt _ bnds) (LetStmt _ bnds2) =
      eqAlpha ren' bnds bnds2
  where ren' = addTermBinders (zip (bindsBinders (Just bnds)) (bindsBinders (Just bnds2))) ren
eqStmt _ _ _ = False

-- | Extend a renaming with the names bound by a statement, for the statements
-- that follow it.
stmtBinders :: Stmt () -> Stmt () -> AlphaRenaming -> AlphaRenaming
stmtBinders (Generator _ p _) (Generator _ q _) ren =
  addTermBinders (zip (patBinders p) (patBinders q)) ren
stmtBinders (LetStmt _ bnds) (LetStmt _ bnds2) ren =
  addTermBinders (zip (bindsBinders (Just bnds)) (bindsBinders (Just bnds2))) ren
stmtBinders _ _ ren = ren

-- Types

-- Type variables are compared using the type renaming only; term binders
-- never affect types.
eqType :: AlphaRenaming -> Type () -> Type () -> Bool
eqType ren0 = go (ren0 { termRenaming = [] })
  where
    go ren (TyVar _ x) (TyVar _ y) = eqTypeName ren x y
    go ren (TyForall _ mvs mctx t) (TyForall _ mvs2 mctx2 t2) =
          eqAlpha ren' mvs mvs2
       && eqAlpha ren' mctx mctx2
       && eqAlpha ren' t t2
      where
        x = TyForall () mvs mctx t
        y = TyForall () mvs2 mctx2 t2
        ren' = addTypeBinders (zip (tyVarBinders mvs) (tyVarBinders mvs2))
                 (freeTyVars ren x y)
    go ren x y = eqStruct (freeTyVars ren x y) x y

-- | Extend a renaming with the free type variables of two terms, which are
-- implicitly universally quantified.
freeTyVars :: (Data a, Data b) => AlphaRenaming -> a -> b -> AlphaRenaming
freeTyVars ren x y =
  addTypeBinders
    (zip (freeVars (map fst (typeRenaming ren)) x)
         (freeVars (map snd (typeRenaming ren)) y))
    ren

-- | The type variables of a term that are not in the given set of bound names,
-- in order of first occurrence. Explicitly quantified variables are excluded.
freeVars :: Data a => [Name ()] -> a -> [Name ()]
freeVars bound0 = everythingWithContext bound0 (++) collect
  where
    collect :: forall a. Data a => a -> [Name ()] -> ([Name ()], [Name ()])
    collect = mkQ (\bound -> ([], bound)) collectType `extQ` collectInst

    collectType :: Type () -> [Name ()] -> ([Name ()], [Name ()])
    collectType = \case
      TyForall _ mvs _ _ -> \bound -> ([], tyVarBinders mvs ++ bound)
      TyVar _ n          -> \bound -> ([n | n `notElem` bound], bound)
      _                  -> \bound -> ([], bound)

    collectInst :: InstRule () -> [Name ()] -> ([Name ()], [Name ()])
    collectInst = \case
      IRule _ mvs _ _ -> \bound -> ([], tyVarBinders mvs ++ bound)
      _               -> \bound -> ([], bound)

-- Declarations

eqDecl :: AlphaRenaming -> Decl () -> Decl () -> Bool
eqDecl ren (PatBind _ p rhs bnds) (PatBind _ q rhs2 bnds2) =
      eqAlpha ren' p q
   && eqAlpha ren' rhs rhs2
   && eqAlpha ren' bnds bnds2
  where ren' = addTermBinders (localBinders [p] bnds [q] bnds2) ren
eqDecl ren (InstDecl _ ov ir mds) (InstDecl _ ov2 ir2 mds2) =
      eqAlpha ren' ov ov2
   && eqAlpha ren' ir ir2
   && eqAlpha ren' mds mds2
  where
    -- Include the implicitly quantified type variables of the instance rule
    -- so that the method bindings (including local type signatures) are
    -- compared under the same renaming as the context and the head.
    instRen = zip (instRuleBinders ir) (instRuleBinders ir2)
           ++ zip (freeVars [] ir) (freeVars [] ir2)
    ren' = addTypeBinders instRen ren
eqDecl ren x y = eqStruct ren x y

-- Instances

eqInstRule :: AlphaRenaming -> InstRule () -> InstRule () -> Bool
eqInstRule ren0 ir ir2 = go (ren0 { termRenaming = [] }) ir ir2
  where
    go ren (IRule _ mvs mctx ih) (IRule _ mvs2 mctx2 ih2) =
          eqAlpha ren' mvs mvs2
       && eqAlpha ren' mctx mctx2
       && eqAlpha ren' ih ih2
      where
        x = IRule () mvs mctx ih
        y = IRule () mvs2 mctx2 ih2
        ren' = addTypeBinders (zip (tyVarBinders mvs) (tyVarBinders mvs2))
                 (freeTyVars ren x y)
    go ren (IParen _ ir') (IParen _ ir2') = go ren ir' ir2'
    go _ _ _ = False

instRuleBinders :: InstRule () -> [Name ()]
instRuleBinders (IRule _ mvs _ _) = tyVarBinders mvs
instRuleBinders (IParen _ ir) = instRuleBinders ir

-- Binders

patBinders :: Data a => a -> [Name ()]
patBinders = everything (++) (mkQ [] go)
  where
    go :: Pat () -> [Name ()]
    go (PVar _ n) = [n]
    go (PAsPat _ n _) = [n]
    go _ = []

tyVarBinders :: Maybe [TyVarBind ()] -> [Name ()]
tyVarBinders Nothing = []
tyVarBinders (Just vs) = concatMap go vs
  where
    go (KindedVar _ n _) = [n]
    go (UnkindedVar _ n) = [n]

bindsBinders :: Maybe (Binds ()) -> [Name ()]
bindsBinders Nothing = []
bindsBinders (Just (BDecls _ ds)) = concatMap declBinders ds
bindsBinders (Just (IPBinds _ _)) = []

declBinders :: Decl () -> [Name ()]
declBinders (PatBind _ p _ _) = patBinders p
declBinders d = declaredNames d

replaceName :: Data a => Name () -> Name () -> a -> a
replaceName pre post = everywhere (mkT go `extT` go')
  where
    go :: QName () -> QName ()
    go n | isSpecial n = n
         | unQual n == pre = UnQual () post
         | otherwise = n

    go' :: Match () -> Match ()
    go' m = case m of
      (Match () n ps rhs bs) -> Match () (f n) ps rhs bs
      (InfixMatch () p n ps rhs bs) -> InfixMatch () p (f n) ps rhs bs
      where f n | n == pre  = post
                | otherwise = n

dropPatterns :: Data a => Int -> a -> a
dropPatterns n = everywhere (mkT go)
  where
    go :: Match () -> Match ()
    go (Match () f ps rhs bs) = Match () f (drop n ps) rhs bs
    go m = m


-- Utilities for building Haskell constructs

-- | Marker used internally to encode multi-way lambda case expressions.
--
-- @haskell-src-exts@ does not support the @\cases@ syntax introduced in GHC
-- 9.4, so we encode a multi-way lambda case as a normal @\case@ whose
-- alternatives start with this marker pattern. 'pp' translates it back to the
-- @\cases@ syntax when pretty printing. The marker is not a valid Haskell
-- identifier, so it cannot clash with user-written code.
lcasesMarker :: String
lcasesMarker = "\\AGDA2HS_LCASES\\"

pp :: Pretty a => a -> String
pp = fixMultiWayLambdaCases . prettyPrintWithMode defaultMode{ spacing = False
                                                            , classIndent = 4
                                                            , whereIndent = 2
                                                            }

-- | Translate the internal encoding of multi-way lambda cases to @\cases@.
fixMultiWayLambdaCases :: String -> String
fixMultiWayLambdaCases =
    replace lcasesMarker ""
  . replace (lcasesMarker ++ " ") ""
  . intercalate "\n"
  . markCases
  . lines
  where
    markCases [] = []
    markCases (l : ls) =
      let l' = case ls of
            (next : _)
              | "\\case" `isInfixOf` l
              , lcasesMarker `isPrefixOf` dropWhile isSpace next
              -> replace "\\case" "\\cases" l
            _ -> l
      in l' : markCases ls

    replace :: String -> String -> String -> String
    replace needle replacement = go
      where
        go [] = []
        go s@(c : cs)
          | needle `isPrefixOf` s = replacement ++ go (drop (length needle) s)
          | otherwise            = c : go cs


-- exactPrint really looks at the line numbers (and we're using the locations from the agda source
-- to report Haskell parse errors at the right location), so shift everything to start at line 1.
moveToTop :: Annotated ast => (ast SrcSpanInfo, [Comment]) -> (ast SrcSpanInfo, [Comment])
moveToTop (x, cs) = (subtractLine l <$> x, [ Comment b (sub l r) str | Comment b r str <- cs ])
  where l = startLine (ann x) - 1
        subtractLine :: Int -> SrcSpanInfo -> SrcSpanInfo
        subtractLine l (SrcSpanInfo s ss) = SrcSpanInfo (sub l s) (map (sub l) ss)

        sub :: Int -> SrcSpan -> SrcSpan
        sub l (SrcSpan f l0 c0 l1 c1) = SrcSpan f (l0 - l) c0 (l1 - l) c1

getList :: Exp () -> Maybe [Exp ()]
getList (Con _ (Special _ ListCon{})) = Just []
getList (List _ es)                   = Just es
getList _                             = Nothing

getListP :: Pat () -> Maybe [Pat ()]
getListP (PApp _ (Special _ ListCon{}) []) = Just []
getListP (PList _ es)                      = Just es
getListP _                                 = Nothing

pApp :: QName () -> [Pat ()] -> Pat ()
pApp c@(UnQual () (Symbol () _)) [p, q]                = PInfixApp () p c q
pApp (Special _ Cons{}) [p, q] | Just ps <- getListP q = PList () (p : ps)
pApp c@(Special () Cons{}) [p, q]                      = PInfixApp () p c q
pApp c ps                                              = PApp () c ps

getOp :: Exp () -> Maybe (QOp ())
getOp (Var _ x) | isOp x = Just $ QVarOp () x
getOp (Con _ c) | isOp c = Just $ QConOp () c
getOp _                  = Nothing

eApp :: Exp () -> [Exp ()] -> Exp ()
eApp f [a, b] | Just (QConOp () (Special _ Cons{})) <- getOp f,
                Just as <- getList b = List () (a : as)
eApp f (a : b : as) | Just op <- getOp f = foldl (App ()) (InfixApp () a op b) as
eApp f [a]          | Just op <- getOp f = LeftSection () a op
eApp f es = foldl (App ()) f es

tApp :: Type () -> [Type ()] -> Type ()
tApp (TyCon () (Special () ListCon{})) [a] = TyList () a
tApp (TyCon () op) (a : b : ts) | isOp op =
  foldl (TyApp ()) (TyInfix () a (UnpromotedName () op) b) ts
tApp t vs = foldl (TyApp ()) t vs

hsLambda :: String -> Exp () -> Exp ()
hsLambda x e =
  case e of
    Lambda l ps b -> Lambda l (p : ps) b
    _             -> Lambda () [p] e
  where
    p = PVar () $ hsName x

hsUnqualName :: String -> QName ()
hsUnqualName = UnQual () . hsName

hsVar :: String -> Exp ()
hsVar = Var () . hsUnqualName

hsUndefined :: Exp ()
hsUndefined = hsVar "undefined"

hsError :: String -> Exp ()
hsError s = hsVar "error" `eApp` [strE s]

cname :: CName l -> Name l
cname (VarName _ n) = n
cname (ConName _ n) = n

cloc :: CName l -> l
cloc (VarName l _) = l
cloc (ConName l _) = l

srcSpanToRange :: SrcSpan -> Range
srcSpanToRange (SrcSpan file l1 c1 l2 c2) =
  intervalToRange (toStrict $ boolToMaybe (isAbsolute file) $ mkRangeFile (mkAbsolute file) Nothing) $ Interval () (pos l1 c1) (pos l2 c2)
  where pos l c = Pn () 0 (fromIntegral l) (fromIntegral c)

srcLocToRange :: SrcLoc -> Range
srcLocToRange (SrcLoc file l c) = srcSpanToRange (SrcSpan file l c l c)

srcSpanInfoToRange :: SrcSpanInfo -> Range
srcSpanInfoToRange = srcSpanToRange . srcInfoSpan

allUsedTypes :: Data a => a -> [Type ()]
allUsedTypes = listify (const True)

usedTypesOf :: Data a => String -> a -> [Type ()]
usedTypesOf s = listify $ (== s) . pp

uses :: Data a => String -> a -> Bool
uses ty = not . null . usedTypesOf ty

-- Fixities

-- Ideally, our pretty-printing library should insert parenthesis where needed.
-- However, hs-src-exts does not insert adequate parenthesis for infix
-- operators so we need to insert some by hand
-- (see issues #54 and #273 and #317 and #460).

-- | Properly parenthesize an expression with regards to the default fixities.
insertParens :: Data a => a -> a
insertParens = everywhere (mkT (insertPars fixs) `extT` insertParensType)
  where
    fixityMap fxs = Map.fromList [ (q, fx) | fx@(Fixity _ _ q) <- fxs ]
    fixs = fixityMap baseFixities

-- | Given fixities of operators, properly parenthesize an expression.
insertPars :: Map (QName ()) Fixity -> Exp () -> Exp ()
insertPars fixs = \case
  (InfixApp l e1 op e2) -> InfixApp l (parL op e1) op (parR op e2)
  (LeftSection l e1 op) -> LeftSection l (parL op e1) op
  (RightSection l op e2) -> RightSection l op (parR op e2)
  e -> e
  where
    getFix op = Map.lookup (qopName op) fixs

    qopName (QVarOp _ x) = x
    qopName (QConOp _ x) = x

    needParen same (Just (Fixity atop top _)) (Just (Fixity achild child _))
      | top > child    = True
      | top < child    = False
      | atop /= achild = True
      | otherwise      = same atop
    needParen _ Nothing _ = True  -- If we don't know, add parens
    needParen _ _ Nothing = True

    needParenExpr (InfixApp _ _ _ e2) = needParenExpr e2
    needParenExpr Lambda{} = True
    needParenExpr LCase{} = True
    needParenExpr If{} = True
    needParenExpr _ = False

    parL topOp e =
      if needParenExpr e
      then mkParen e
      else par topOp (needParen (AssocLeft () /=)) e
    parR topOp = par topOp (needParen (AssocRight () /=))

    par topOp need e@(InfixApp _ _ op _)
      | need (getFix topOp) (getFix op) = mkParen e
    par _ _ e = e

-- | Parenthesize type expressions where @haskell-src-exts@ does not insert
-- parentheses for infix type operators.
insertParensType :: Type () -> Type ()
insertParensType = \case
  TyInfix l a op b -> TyInfix l (parInfix a) op (parInfix b)
  TyApp l a b -> TyApp l (parAppFun a) (parAppArg b)
  t -> t
  where
    parInfix t = case t of
      TyFun{}    -> mkTyParen t
      TyForall{} -> mkTyParen t
      TyInfix{}  -> mkTyParen t
      TyEquals{} -> mkTyParen t
      _          -> t

    parAppFun t = case t of
      TyFun{}    -> mkTyParen t
      TyForall{} -> mkTyParen t
      TyInfix{}  -> mkTyParen t
      TyEquals{} -> mkTyParen t
      _          -> t

    -- @haskell-src-exts@ already parenthesizes most types in argument
    -- position, but not infix type operators.
    parAppArg t@TyInfix{} = mkTyParen t
    parAppArg t = t

mkTyParen :: Type () -> Type ()
mkTyParen t@TyParen{} = t
mkTyParen t = TyParen () t

mkParen :: Exp () -> Exp ()
mkParen e@Paren{} = e
mkParen e = Paren () e


-- Patterns
patToExp :: Pat l -> Maybe (Exp l)
patToExp = \case
  PVar l x            -> Just $ Var l (UnQual l x)
  PLit l s v          -> Just $ Lit l v
  PInfixApp l p f q   -> InfixApp l <$> patToExp p <*> pure (QConOp l f) <*> patToExp q
  PApp l x ps         -> foldl' (App l) (Con l x) <$> traverse patToExp ps
  PTuple l b ps       -> Tuple l b <$> traverse patToExp ps
  PUnboxedSum l i j p -> UnboxedSum l i j <$> patToExp p
  PList l ps          -> List l <$> traverse patToExp ps
  PParen l p          -> Paren l <$> patToExp p
  PAsPat _ _ p        -> patToExp p
  PIrrPat _ p         -> patToExp p
  PatTypeSig _ p _    -> patToExp p
  PBangPat _ p        -> patToExp p
  _                   -> Nothing


-- | Add a class constraint to a Haskell type.
constrainType
  :: Asst () -- ^ The class assertion.
  -> Type () -- ^ The type to constrain.
  -> Type ()
constrainType c = \case
  TyForall _ as (Just (CxTuple _  cs)) t -> TyForall () as      (Just (CxTuple  () (c:cs))) t
  TyForall _ as (Just (CxSingle _ c')) t -> TyForall () as      (Just (CxTuple  () [c,c'])) t
  TyForall _ as Nothing                t -> TyForall () as      (Just (CxSingle () c     )) t
  t                                      -> TyForall () Nothing (Just (CxSingle () c     )) t


-- | Add explicit quantification over a variable to a Haskell type.
qualifyType
  :: TyVarBind ()  -- ^ Name of the variable.
  -> Type () -- ^ Type to quantify.
  -> Type ()
qualifyType a = \case
    TyForall _ (Just as) cs t -> TyForall () (Just (a:as)) cs      t
    TyForall _ Nothing   cs t -> TyForall () (Just [a]   ) cs      t
    t                         -> TyForall () (Just [a]   ) Nothing t

isQuantifiedAsst :: Asst () -> Bool
isQuantifiedAsst (TypeA _ TyForall{}) = True
isQuantifiedAsst (IParam _ _ TyForall{}) = True
isQuantifiedAsst _ = False
