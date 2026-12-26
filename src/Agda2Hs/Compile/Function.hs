module Agda2Hs.Compile.Function where

import Control.Arrow ( (***) )
import Control.Monad.Reader ( asks )

import Agda.Compiler.Backend hiding ( Args, Strictness )
import Agda.Compiler.Common

import Agda.Syntax.Common
import Agda.Syntax.Common.Pretty ( prettyShow )
import Agda.Syntax.Internal
import Agda.Syntax.Internal.Pattern ( patternToTerm )
import Agda.Syntax.Literal

import Agda.TypeChecking.Datatypes ( getConType )
import Agda.TypeChecking.Pretty
import Agda.TypeChecking.Records ( getDefType )
import Agda.TypeChecking.Reduce ( reduce )
import Agda.TypeChecking.Substitute
import Agda.TypeChecking.Telescope ( mustBePi, piApplyM )
import Agda.TypeChecking.Warnings ( warning )

import Agda.Utils.Impossible ( __IMPOSSIBLE__ )
import Agda.Utils.Maybe
import Agda.Utils.Monad
import Agda.Utils.Size ( Sized (size) )

import Agda2Hs.AgdaUtils
import Agda2Hs.Compile.Name ( compileQName )
import Agda2Hs.Compile.Ports ( tellDefinitionExport )
import Agda2Hs.Compile.Postulate ( compilePostulate )
import Agda2Hs.Compile.Term ( compileTerm, dependentDom )
import Agda2Hs.Compile.Type ( compileDom, compileDomType, compileType )
import Agda2Hs.Compile.TypeDefinition ( compileTypeDef )
import Agda2Hs.Compile.Types
import Agda2Hs.Compile.Utils
import Agda2Hs.Compile.Var ( compileDBVar )
import AgdaInternals ( inWhereBlockOf )

import qualified Agda2Hs.Language.Haskell as Hs
import Agda2Hs.Language.Haskell.Utils
  ( alphaEqWith
  , constrainType
  , hsName
  , matchType
  , pApp
  , patToExp
  , pp
  , qualifyType
  )
import Agda2Hs.Pragma

-- | Compilation rules for specific constructors in patterns.
isSpecialCon :: QName -> Maybe (Type -> NAPs -> C (Hs.Pat ()))
isSpecialCon qn = case prettyShow qn of
  s | s `elem` badConstructors     -> Just itsBad
  "Agda.Builtin.Int.Int.pos"       -> Just posIntPat
  "Agda.Builtin.Int.Int.negsuc"    -> Just negSucIntPat
  _                                -> Nothing
  where
    badConstructors =
      [ "Agda.Builtin.Nat.Nat.zero"
      , "Agda.Builtin.Nat.Nat.suc"
      , "Haskell.Extra.Delay.Delay.now"
      , "Haskell.Extra.Delay.Delay.later"
      , "Haskell.Control.Exception.MayThrow.ok"
      , "Haskell.Control.Exception.MayThrow.throw"
      ]

    itsBad :: Type -> NAPs -> C (Hs.Pat ())
    itsBad _ _ = agda2hsErrorM $ "constructor `" <> prettyTCM qn <> "` not supported in patterns"

-- | Translate Int.pos pattern.
posIntPat :: Type -> NAPs -> C (Hs.Pat ())
posIntPat ty [p] = do
  n <- compileLitNatPat (namedArg p)
  return $ Hs.PLit () (Hs.Signless ()) (Hs.Int () n (show n))
posIntPat _ _ = __IMPOSSIBLE__


-- | Translate Int.negsuc pattern.
negSucIntPat :: Type -> NAPs -> C (Hs.Pat ())
negSucIntPat ty [p] = do
  n <- (1+) <$> compileLitNatPat (namedArg p)
  return $ Hs.PLit () (Hs.Negative ()) (Hs.Int () n (show (negate n)))
negSucIntPat _ _ = __IMPOSSIBLE__

-- Agda2Hs does not support natural number patterns directly (since
-- they don't exist in Haskell), however they occur as part of
-- patterns of type Integer, so we need to compile literal natural
-- number patterns.
compileLitNatPat :: DeBruijnPattern -> C Integer
compileLitNatPat = \case
  ConP ch _ ps
    | prettyShow (conName ch) == "Agda.Builtin.Nat.Nat.zero" -> return 0
    | prettyShow (conName ch) == "Agda.Builtin.Nat.Nat.suc"
    , [p] <- ps -> (1+) <$> compileLitNatPat (namedArg p)
  p -> agda2hsErrorM $ "not a literal natural number pattern:" <?> prettyTCM p


compileFun, compileFun'
  :: Definition -> C [Hs.Decl ()]

compileFun def@Defn{..} =
  setCurrentRangeQ defName
    $ maybePrependFixity defName (defName ^. lensFixity)
    -- initialize locals when first stepping into a function
    $ withFunctionLocals defName
    $ compileFun' def

-- inherit existing (instantiated) locals
compileFun' def@Defn{..} = inTopContext $ withCurrentModule m $ do
  reportSDoc "agda2hs.compile" 6 $ "Compiling function: " <+> prettyTCM defName

  withSig <- shouldGenerateSignature

  whenM ((withSig &&) <$> inRecordMod defName) $
    agda2hsError "not supported: functions inside a record module"

  x <- Hs.unQual <$> compileQName defName

  ifM (endsInSort defType)
    -- if the function type ends in Sort, it's a type alias!
    (ensureNoLocals err >> compileTypeDef x def)
    -- otherwise, we have to compile clauses.
    $ do
    tellDefinitionExport def

    tel <- lookupSection m

    -- If this is a top-level function, we compile the module parameters so
    -- we can add them to the type signature and patterns.
    (paramTy , paramPats) <- ifM (asks compilingLocal) (return (id, [])) $ compileModuleParams tel

    addContext tel $ do

      -- Jesper: we need to set the checkpoint for the current module so that
      -- the canonicity check for typeclass instances picks up the
      -- module parameters (see #305).
      liftTCM $ setModuleCheckpointForInstanceChecking m

      -- We apply the function clause to the module parameters from the context.
      -- In case of a projection-like function, the clause is already
      -- (partially or fully) applied so we should not apply again
      -- (see #359)
      let droppedPars = case funProjection of
            Left{} -> 0
            Right proj -> size $ getProjLams $ projLams proj
      pars <- drop droppedPars <$> getContextArgs
      reportSDoc "agda2hs.compile.type" 8 $ "Function module parameters: " <+> prettyTCM pars

      reportSDoc "agda2hs.compile.type" 8 $ "Function type (before instantiation): " <+> inTopContext (prettyTCM defType)
      typ <- piApplyM defType pars
      reportSDoc "agda2hs.compile.type" 8 $ "Function type (after instantiation): " <+> prettyTCM typ

      sig <- if not withSig then return [] else do
        checkValidFunName x
        ty <- paramTy <$> compileType (unEl typ)
        reportSDoc "agda2hs.compile.type" 8 $ "Compiled function type: " <+> text (Hs.prettyPrint ty)
        return [Hs.TypeSig () [x] ty]

      cs  <- map (addPats paramPats) <$>
        mapMaybeM (compileClause m pars (Just defName) x defType) funClauses

      when (null cs) $ agda2hsErrorM $
            text "Functions defined with absurd patterns exclusively are not supported."
        <+> text "Use function `error` from the Haskell.Prelude instead."

      return $ sig ++ [Hs.FunBind () cs]
  where
    Function{..} = theDef
    m = qnameModule defName
    n = qnameName defName
    err = "Not supported: type definition with `where` clauses"

    addPats :: [Hs.Pat ()] -> Hs.Match () -> Hs.Match ()
    addPats [] cl = cl
    addPats ps (Hs.Match l f qs rhs bs) = Hs.Match l f (ps++qs) rhs bs
    addPats (p:ps) (Hs.InfixMatch l q f qs rhs bs) = Hs.InfixMatch l p f (ps++q:qs) rhs bs

compileModuleParams :: Telescope -> C (Hs.Type () -> Hs.Type () , [Hs.Pat ()])
compileModuleParams EmptyTel = return (id, [])
compileModuleParams (ExtendTel a tel) = do
  (f , p) <- compileDomType (absName tel) a >>= \case
    DomDropped -> return (id, [])
    DomConstraint c -> return (constrainType c, [])
    DomForall Nothing -> return (id, [])
    DomForall (Just a) -> return (qualifyType a, [])
    DomType s a -> do
      let n = hsName $ absName tel
      checkValidVarName n
      return (Hs.TyFun () a, [Hs.PVar () n])
  ((f .) *** (p++)) <$> underAbstraction a tel compileModuleParams

compileClause :: ModuleName -> Args -> Maybe QName -> Hs.Name () -> Type -> Clause -> C (Maybe (Hs.Match ()))
compileClause curModule pars mproj x t c = withClauseLocals c $ do
  compileClause' curModule pars mproj x t c

compileClause' :: ModuleName -> Args -> Maybe QName -> Hs.Name () -> Type -> Clause -> C (Maybe (Hs.Match ()))
compileClause' curModule pars projName x ty c = do
  -- Check whether any parameters (including module parameters) are forced.
  -- See #306 and #494.
  checkForcedPatterns ty (namedClausePats c)
  ty' <- piApplyM ty pars
  compileClause'' curModule projName x ty' (c `apply` pars)

compileClause'' :: ModuleName -> Maybe QName -> Hs.Name () -> Type -> Clause -> C (Maybe (Hs.Match ()))
compileClause'' curModule projName x ty c@Clause{..} = do
  reportSDoc "agda2hs.compile" 7  $ "compiling clause: " <+> prettyTCM c

  ifNotM (keepClause c) (pure Nothing) $ addContext (KeepNames clauseTel) $ do
    reportSDoc "agda2hs.compile" 17 $ "Old context: "      <+> (inTopContext . prettyTCM =<< getContext)
    reportSDoc "agda2hs.compile" 17 $ "Clause telescope: " <+> inTopContext (prettyTCM clauseTel)
    reportSDoc "agda2hs.compile" 17 $ "Clause type:      " <+> prettyTCM clauseType
    reportSDoc "agda2hs.compile" 17 $ "Function type:    " <+> prettyTCM ty
    reportSDoc "agda2hs.compile" 17 $ "Clause patterns:  " <+> text (prettyShow namedClausePats)
    reportSDoc "agda2hs.compile" 18 $ "Clause module:" <+> prettyTCM curModule
    ls <- asks locals
    reportSDoc "agda2hs.compile" 18 $ "Clause locals:" <+> prettyTCM ls

    toDrop <- case projName of
      Nothing -> pure 0
      Just q  -> maybe 0 (pred . projIndex) <$> isProjection q

    reportSDoc "agda2hs.compile" 17 $ "Args to drop (proj-like): " <+> prettyTCM toDrop

    -- NOTE(flupe: for projection-like definitions, we drop the first parameters)
    let ntel = size clauseTel
    ty <- ty `piApplyM` [Var (ntel - k - 1) [] | k <- [0.. (toDrop - 1)]]

    reportSDoc "agda2hs.compile" 17 $ "Corrected type: " <+> prettyTCM ty

    ps <- compilePats ty namedClausePats

    -- Only consider this clause's where-block, and ignore any pattern-lambdas.
    let isWhereDecl q = not (isExtendedLambdaName q)
                     && Just (qnameModule q) == clauseWhereModule
    children <- filter isWhereDecl <$> asks locals
    let withWhereModule = maybe id addWhereModule clauseWhereModule
    whereDecls <- withWhereModule $ compileLocal $ mapM compileWhereDef children

    let Just body            = clauseBody
        Just (unArg -> typ)  = clauseType

    hsBody <- withWhereModule $ compileTerm typ body

    let rhs = Hs.UnGuardedRhs () hsBody
        whereBinds | null whereDecls = Nothing
                   | otherwise       = Just $ Hs.BDecls () (concat whereDecls)
        match = case (x, ps) of
          (Hs.Symbol{}, p : q : ps) -> Hs.InfixMatch () p x (q : ps) rhs whereBinds
          _                         -> Hs.Match () x ps rhs whereBinds
    return $ Just match
  where
    compileWhereDef f = do
      def <- getConstInfo f
      when (isJust $ defInstance def) $ agda2hsErrorM $
        "Instances defined in a `where` block are not supported. Move the instance"
          <+> "to the top level and add a COMPILE pragma."
      case theDef def of
        Function{} -> compileFun' def
        Axiom{}    -> compilePostulate def
        _ -> agda2hsErrorM $
          "Cannot compile" <+> prettyTCM f <+> "in a `where` block"

keepClause :: Clause -> C Bool
keepClause c@Clause{..} = case (clauseBody, clauseType) of
  (Nothing, _) -> pure False
  (_, Nothing) -> pure False
  (Just body, Just cty) -> compileDom (domFromArg cty) <&> \case
    DODropped  -> False
    DOInstance -> True
    DOType     -> __IMPOSSIBLE__
    DOTerm     -> True

-- | Check that a clause does not use forced (dot) patterns in non-erased
-- positions to fake an equality between arbitrary types.
--
-- See #142 and #306. A constructor pattern in an erased position is not
-- available at runtime, so it can be used to refine the type of another,
-- non-erased argument, introducing a forced pattern there. Following the
-- proposal in #494, we only reject forced patterns in non-erased positions if
-- the clause also matches a constructor in an erased position. This is an
-- over-approximation: a clause is also rejected when it merely contains an
-- unrelated erased constructor pattern, even if the dot pattern was introduced
-- by a non-erased match (such as a match on an equality constraint). The user
-- can work around this by introducing a helper function for the erased match.
checkForcedPatterns :: Type -> NAPs -> C ()
checkForcedPatterns ty ps = do
  annPats <- annPats ty ps
  erasedMatch <- or <$> mapM (uncurry hasErasedMatch) annPats
  when erasedMatch $ mapM_ (uncurry checkIllegalForced) annPats

-- | Check whether a pattern matches a constructor in an erased position,
-- either directly or nested as an argument of another constructor.
hasErasedMatch :: Dom Type -> DeBruijnPattern -> C Bool
hasErasedMatch a pat = case pat of
  ConP ch _ ps -> compileDom a >>= \case
    DODropped -> pure True
    _ -> do
      annPats <- annConPats (unDom a) ch ps
      or <$> mapM (uncurry hasErasedMatch) annPats
  -- Only constructor patterns can match a constructor.
  _ -> pure False

-- | Annotate the arguments of a constructor pattern with the types of the
-- constructor's arguments. Returns the empty list if the constructor type
-- cannot be determined.
annConPats :: Type -> ConHead -> NAPs -> C [(Dom Type, DeBruijnPattern)]
annConPats ty ch ps = do
  reduce ty >>= getConType ch >>= \case
    Just ((_, _, _), cty) -> annPats cty ps
    Nothing               -> pure []

checkIllegalForced :: Dom Type -> DeBruijnPattern -> C ()
checkIllegalForced a pat = do
  dep <- dependentDom a
  when (dep && isForcedPat pat) $ agda2hsError
    "not supported: forced (dot) patterns in non-erased positions"
  case pat of
    -- Check the arguments of a constructor pattern as well. A nested forced
    -- pattern can only occur at a type-valued argument, which agda2hs currently
    -- drops since existential and indexed datatypes are not supported, so this
    -- is mainly defensive; it will matter once those are supported.
    ConP ch _ ps -> do
      annPats <- annConPats (unDom a) ch ps
      mapM_ (uncurry checkIllegalForced) annPats
    _ -> pure ()

annPats :: Type -> NAPs -> C [(Dom Type, DeBruijnPattern)]
annPats ty []       = pure []
annPats ty (p : ps) = do
  (a, b) <- recTy (namedArg p)
  ps'    <- annPats b ps
  pure $ (a, namedArg p) : ps'
  where recTy (ProjP po pn) = do
          ty' <- fromMaybe __IMPOSSIBLE__ <$> getDefType pn ty
          (a, b) <- mustBePi ty'
          pure (a, absBody b)
        recTy pat = do
          (a, b) <- mustBePi ty
          pure (a, absApp b (patternToTerm pat))

-- TODO(flupe): projection-like definitions are missing the first (variable) patterns
--             (that are however present in the type)
--             so we should drop the first parameters in the input type (using funProjection.projLams)
compilePats :: Type -> NAPs -> C [Hs.Pat ()]
compilePats _ [] = pure []
compilePats ty ((namedArg -> ProjP po pn):ps) = do
  reportSDoc "agda2hs.compile" 10 $ "compiling copattern: " <+> text (prettyShow pn)
  unlessM (asks copatternsEnabled `or2M` (isJust <$> isUnboxProjection pn)) $
    agda2hsError "not supported in Haskell: copatterns"

  ty     <- fromMaybe __IMPOSSIBLE__ <$> getDefType pn ty
  (a, b) <- mustBePi ty

  compilePats (absBody b) ps

compilePats ty ((namedArg -> pat):ps) = do
  (a, b) <- mustBePi ty
  reportSDoc "agda2hs.compile.pattern" 10 $ text "Compiling pattern:" <+> prettyTCM pat
  let rest = compilePats (absApp b (patternToTerm pat)) ps
  compileDom a >>= \case
    DOInstance -> rest
    DODropped  -> rest
    DOType     -> rest
    DOTerm     -> do
      checkNoAsPatterns pat
      (:) <$> compilePat (unDom a) pat <*> rest


compilePat :: Type -> DeBruijnPattern -> C (Hs.Pat ())

-- variable pattern
compilePat ty p@(VarP o x)
  | PatOWild <- patOrigin o = return $ Hs.PWildCard ()
  | otherwise = do
      n <- hsName <$> compileDBVar (dbPatVarIndex x)
      checkValidVarName n
      return $ Hs.PVar () n

-- special constructor pattern
compilePat ty (ConP ch i ps) = do
  Just ((_, _, _), ty) <- getConType ch =<< reduce ty
  let c = conName ch

  ifJust (isSpecialCon c) (\semantics -> setCurrentRange ch $ semantics ty ps) $ do
  ifJustM (isUnboxConstructor c) (\s -> compileErasedConP ty s ps) $ do
  ifJustM (isTupleConstructor c) (\b -> compileTupleConP ty b ps) $ do
    ps <- compilePats ty ps
    c <- compileQName (conName ch)
    return $ pApp c ps

-- literal patterns
compilePat ty (LitP _ l) = compileLitPat l

-- "Inferred" dot patterns that the programmer has explicitly named are
-- compiled to variable patterns using that given name, wildcards otherwise
compilePat _ (DotP (PatternInfo (PatOVar n) _) _) = do
  let n' = hsName $ prettyShow n
  checkValidVarName n'
  return $ Hs.PVar () n'
compilePat _ (DotP (PatternInfo PatODot _) _) =
  return $ Hs.PWildCard ()

-- nothing else is supported
compilePat _ p = agda2hsErrorM $ "bad pattern:" <?> prettyTCM p


compileErasedConP :: Type -> UnboxMode -> NAPs -> C (Hs.Pat ())
compileErasedConP ty s ps = compilePats ty ps >>= \case
  [p] -> addPatBang s p
  _   -> __IMPOSSIBLE__

compileLitPat :: Literal -> C (Hs.Pat ())
compileLitPat = \case
  LitChar c -> return $ Hs.charP c
  l -> agda2hsErrorM $ "bad literal pattern:" <?> prettyTCM l

compileTupleConP :: Type -> Hs.Boxed -> NAPs -> C (Hs.Pat ())
compileTupleConP ty b ps = do
  ps <- compilePats ty ps
  return $ Hs.PTuple () b ps

-- ** Local where-declarations

-- | Run a computation with all the local declarations in the state.
withFunctionLocals :: QName -> C a -> C a
withFunctionLocals q k = do
  def <- getConstInfo q
  ls <- map fst
      . filter ((`inWhereBlockOf` def) . fst)
      -- Agda 2.9 includes module-application copies in curDefs. They are
      -- references to existing definitions, not local declarations to compile.
      . filter (not . defCopy . snd)
      . filter (usableModality . getModality . snd)
      . sortDefs <$> liftTCM curDefs
  reportSDoc "agda2hs.compile.locals" 17 $ "Function locals: "<+> prettyTCM ls
  withLocals ls k

-- | Before checking a clause, restrict the local declarations to its where-blocks.
withClauseLocals :: Clause -> C a -> C a
withClauseLocals Clause{..} k = do
  ls <- asks locals
  let ls' = case clauseWhereModule of
              Nothing -> []
              Just m  -> filter ((`isLeChildModuleOf` m) . qnameModule) ls
  reportSDoc "agda2hs.compile.locals" 18 $ "Clause locals: "<+> prettyTCM ls'
  withLocals ls' k

-- | Ensure a definition can be defined as transparent.
checkTransparentPragma :: Definition -> C ()
checkTransparentPragma def = withoutSignature (compileFun def) >>= \case
    [Hs.FunBind _ cls] ->
      mapM_ checkTransparentClause cls
    [Hs.TypeDecl _ hd b] ->
      checkTransparentTypeDef hd b
    _ -> __IMPOSSIBLE__
  where
    checkTransparentClause :: Hs.Match () -> C ()
    checkTransparentClause = \case
      Hs.Match _ _ [p] (Hs.UnGuardedRhs _ e) _ | patToExp p == Just e -> return ()
      _ -> errNotTransparent

    checkTransparentTypeDef :: Hs.DeclHead () -> Hs.Type () -> C ()
    checkTransparentTypeDef (Hs.DHApp _ _ (Hs.UnkindedVar _ x)) (Hs.TyVar _ y) | x == y = return ()
    checkTransparentTypeDef _ _ = errNotTransparent

    errNotTransparent = agda2hsErrorM $
      "Cannot make function" <+> prettyTCM (defName def) <+> "transparent." <+>
      "A transparent function must have exactly one non-erased argument and return it unchanged."

-- | Record the names that should be inlined for a definition with an @inline@ pragma.
recordInlineSymbols :: Definition -> C ()
recordInlineSymbols def@(Defn { defName = q , theDef = df }) = do
  let qs = fromMaybe [] $ getMutual_ df
  addInlineSymbols $ q : qs

checkCompileToFunctionPragma :: Definition -> String -> C ()
checkCompileToFunctionPragma def s = noCheckNames $ noWriteExports $ do
  r <- resolveStringName s
  let ppd = prettyTCM (defName def)
      ppr = prettyTCM r
  let fail reason = agda2hsErrorM $
        "Cannot compile function" <+> liftTCM ppd <+>
        "to" <+> liftTCM ppr <+> "because" <+> reason
      -- The clauses of a compile-to function are not generated, so a mismatch
      -- only means that the generated code has different semantics, not that it
      -- fails to compile. Emit a warning instead of an error in that case.
      header =
        [ "The function" <+> liftTCM ppd <+> "is annotated with a `to` pragma"
            <+> "targeting" <+> (liftTCM ppr <> text ",") ]
      warn docs = warning =<< (CustomBackendWarning "agda2hs" <$> vcat (header ++ docs))
  -- Start by adding the compile-to rule because it makes the check
  -- for matching clauses easier
  addCompileToName (defName def) r
  -- Check that target is a function
  reportSDoc "agda2hs.compileto" 20 $ "Checking that" <+> ppr <+> "is a function"
  rdef <- getConstInfo r
  case theDef rdef of
    FunctionDefn{} -> return ()
    _ -> fail "it is not a function"
  -- Check that types match
  -- TODO: support compile-to for type aliases
  reportSDoc "agda2hs.compileto" 20 $ "Checking that type of" <+> ppd <+> "matches that of" <+> ppr
  dtype <- compileType $ unEl $ defType def
  rtype <- compileType $ unEl $ defType rdef
  typeRen <- case matchType dtype rtype of
    Just ren -> pure ren
    Nothing -> fail $
      "the type" <+> text (Hs.pp dtype) <+> "of" <+> prettyTCM (defName def) <+>
      "does not match the type" <+> text (Hs.pp rtype) <+> "of" <+> prettyTCM r
  -- Check that clauses match. Use the type-variable renaming from the
  -- top-level signature so that local signatures in the clauses are compared
  -- consistently with it.
  reportSDoc "agda2hs.compileto" 20 $ "Checking that clauses of" <+> ppd <+> "matches those of" <+> ppr
  [d@(Hs.FunBind _ dcls)] <- withoutSignature $ compileFun def
  [rd@(Hs.FunBind _ rcls)] <- withoutSignature
    $ withModuleOf r $ noWriteImports $ compileFun rdef
  let sameClauses = length dcls == length rcls
                  && and (zipWith (alphaEqWith typeRen) dcls rcls)
  unless sameClauses $ warn $
    [ nest 2 "but the two functions do not compile to the same Haskell declaration:" ] ++
    concat
      [ ((text "compiled function" <+> prettyTCM q) <> text ":") :
        map (nest 2 . text) (lines $ pp x)
      | (q, x) <- [(defName def, d), (r, rd)]
      ]
