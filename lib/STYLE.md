# Library style guide

This is a stub.

Conventions for the primitive library under `lib/base`, copyable
definitions, proofs, and conformance tests.

## Primitive definitions

- Prefer trusted Agda definitions that correspond directly to existing
  Haskell functions, and give those definitions special compiler treatment
  through rewrite rules in `Agda2Hs.Compile.Name`.
- Do not add compiler support for matching on `Integer`/`Int` constructors.
  Rewrite the functions instead so copied definitions avoid those patterns.
- Do not introduce artificial helper classes or records just to trigger
  class-method compilation. If an operation is primitive, make the primitive
  explicit and document it as trusted.

### Numeric representations and types

- Construct `Integer` values using trusted primitives (`integerFromNat`,
  `integerNegate`) rather than `pos`/`negsuc` constructor terms.
- Keep trusted pattern-matching helpers (`predNat`, `integerToNat`,
  `integerFromNat`, `integerNegate`, `integerLt`, `integerEq`, `intToWord`)
  out of conformance copy lists; they are imported and compiled through
  rewrite rules.
- Use explicit annotations such as `the Word64` only where polymorphic
  rewrite targets (notably `fromIntegral`) would otherwise leave the
  intermediate type ambiguous. Prefer a typed helper (`unsafeIntToNat`) over
  repeating annotations, and omit annotations where surrounding signatures
  already determine the type.

### Simplification

- Simplify redundant branches and algebraic expressions when possible, and
  add small local lemmas in the proof module when this changes definitional
  normal forms.

## Copyable definitions

Definitions copied by the conformance generator must compile cleanly in the
generated Agda module and in the generated Haskell code.

### Helpers and naming

- Expose factored instance methods, default-method implementations
  (including `Foldable` and its `foldMap`), conversion helpers, and helper
  constants as public top-level definitions so the copy generator can
  extract them.
- Keep helper names distinct from existing fields and Prelude/`RecNat`
  names (e.g. `maxIntNat`, `predNatEnum` instead of `predNat`).
- Have instance declarations and record defaults call the factored helpers.
  Record defaults should pass existing monoid instances directly
  (`foldMap ⦃ MonoidEndo ⦄`, etc.) rather than constructing a `Monoid` record
  from operations. Design the helpers to take a `foldMap` implementation
  already specialised to the required monoid, so conformance drivers can
  supply `foldMapListWith op empty` (or the copied `foldMapList` for
  standard monoids).
- Helper constants referenced by copied definitions (such as `2⁶³`,
  `maxIntNat`, and `2⁶⁴`) should use
  `{-# COMPILE AGDA2HS ... inline #-}` so that references are expanded
  during compilation instead of requiring the constants to be copied.
- Record projections such as `minBound`/`maxBound` may fail the
  public-export check in generated conformance modules. Define top-level
  helper constants with numeric literals and `{-# COMPILE AGDA2HS ... inline #-}`
  rather than mapping them to `minBound`/`maxBound` via rewrite rules.

### Dependencies and copy lists

- Ensure every non-erased dependency of a copied definition is either copied
  into the generated module or maps to a Haskell Prelude name through a
  rewrite rule/`COMPILE AGDA2HS` pragma. Erased proof helpers can stay in
  the library as public definitions and remain uncopied.
- Order names in `.copy` files so dependencies appear before definitions
  that use them; the generated module does not accept forward references.
  Include `Haskell.Prim.RecNat: recNat` whenever copied definitions use
  `recNat`.

### Supported syntax

- Avoid explicit non-instance dictionary arguments in copied definitions
  (for example `foldMap ⦃ MonoidDisj ⦄`). `agda2hs` rejects these as
  `illegal instance`, and custom Agda `Monoid` values do not correspond to
  Haskell instances. Rewrite the definition using operations available in
  Haskell's `Prelude` (e.g. `foldr` with `||`/`&&`) or expose a helper that
  takes the specialised operation as a parameter.
- Avoid `with` clauses and local type signatures in definitions that will be
  copied. The copy generator stops a block at a top-level `...` with-clause
  line, and a local signature can introduce fresh type variables in the
  generated Haskell signature that do not unify with the outer definition.
  Rewrite with `case ... of λ where` or an inline lambda instead.

### Generated modules

- Copied definitions may mention names that `Haskell.Prelude` does not
  export because they are absent from Haskell's `Prelude` (e.g. `toList`,
  `fold`, `Alternative`, `MonadPlus`, and many `Data.Foldable` functions).
  Add the needed imports to the generated conformance module and avoid
  relying on them being re-exported by `Haskell.Prelude`.
- Keep the name translation in `ConformanceCopy.toHsName` in sync with
  `agda2hs`'s Haskell name translation, including translating subscript minus
  `₋` to `_` (so `traverse₋`/`for₋` become `traverse_`/`for_`); otherwise
  the generated `import Prelude hiding (...)` fails to parse or hides the
  wrong name.

## Proof style

- Combine consecutive `cong` calls into a single call using a composed
  function or lambda.
- Prefer equational reasoning (`begin ... ∎`) over `trans`.
- Do not wrap a `begin ... ∎` block in `sym`; write the equational proof in
  the reverse direction instead.
- Keep helper lemmas close to the proofs that use them.

## Conformance tests

- Add conformance tests for both primitive operations and their `Num`/monoid
  instance implementations.
- Update `DEVELOPER.md` when the conformance generator or the set of trusted
  primitives changes.
- After adding rewrite rules or changing shared `Prim` definitions, rerun
  `make conformance` and `make succeed` to catch typecheck and golden-test
  regressions.

### Writing conformance properties

- Do not make a property partial by returning `True` for boundary or error
  inputs. If the Haskell function throws, update the Agda implementation to
  throw in the same cases, then compare both outcomes with `monadic` plus
  `try`/`evaluate` (`sameResult` treats matching exceptions as equal).
- Add explicit `testCase`s for boundary errors that SmallCheck will not
  generate, such as `Int`/`Word` `minBound`/`maxBound` or out-of-range
  `fromEnum`/`toEnum` inputs.
- Check the actual Haskell error behavior before writing the copy: e.g.
  division by zero throws, `fromInteger` to `Natural` throws on negative
  inputs, Natural subtraction underflows, `succ`/`pred` throw at bounds,
  `toEnum` on `Natural`/`Word` throws for negative tags, and `fromEnum` on
  `Natural`/`Word` throws outside `Int` range.
- For a function with a genuine domain constraint but no error behavior (for
  example `enumFromThenTo` with equal first two arguments returns an infinite
  Haskell list), generate only valid inputs with a custom SmallCheck `Series`
  such as `unequalPairs` and `over`, instead of adding vacuous `True` branches.
  Annotate the series type (e.g. `Series IO (Integer, Integer)`) to avoid
  ambiguous `Serial`/`Show` instances.
- For bounded enumerations, keep generated lists small by choosing inputs near
  `minBound`/`maxBound` (for example `maxBound - fromIntegral k` with a small
  `Natural` offset), so `enumFrom`/`enumFromThen` can be compared without
  constructing huge lists.
- For functions with a non-emptiness precondition (such as `foldr1`,
  `foldl1`, `maximum`, `minimum`, `maximumBy`, `minimumBy`), generate
  non-empty inputs directly in the property (for example `Int -> [Int] ->
  Bool` applied to `x : xs`) instead of guarding the empty case.
- Exercise polymorphic type-class functions with suitable concrete types:
  test `foldrM`/`foldlM` and `traverse₋`/`for₋` with `Maybe`, and test
  `asum`/`msum` with both `List` and `Maybe`. Compare against qualified
  `Data.Foldable` where the Haskell function is not exported by `Prelude`.
- When testing default instances that use Agda-specific `Monoid` values
  (`MonoidConj`, `MonoidDisj`, `MonoidSum`, `MonoidProduct`, `MonoidEndo`,
  `MonoidEndoᵒᵖ`), use explicit-operation helpers such as `foldMapListWith`
  with ordinary Haskell operators (`&&`, `||`, `+`, `*`, `(.)`, `flip (.)`)
  in the driver. Haskell has no `Monoid Bool` instance, and its function
  `Monoid` instance is pointwise rather than `Endo` composition, so passing
  the class-constrained Agda helper directly is not enough for these monoids.

### Test drivers

- Keep shared driver helpers (`sameResult`, `tryAny`, `sameIO`,
  `unequalPairs`) small and local to the driver.
