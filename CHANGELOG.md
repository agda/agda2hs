Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

- `Haskell.Prelude.Sized` is mapped to the Haskell Prelude like
  `Haskell.Prelude`, so generated Haskell code drops imports and reexports of
  the sized module and uses the corresponding Prelude names unqualified.
- Added support for deriving strategies in `COMPILE AGDA2HS` deriving clauses
  (and `via` in standalone `derive` pragmas), with the required Haskell
  language extensions enabled automatically (see issue #231).
- The check performed for a `to` pragma now compares the translated Haskell code
  up to alpha-equivalence, so the names of local variables (pattern variables,
  type variables, and lambda, `let`, and `do` bound variables) and of auxiliary
  definitions from a `where` block may differ between the source and the target
  (see issue #479).
- Pattern-matching lambdas (`λ where`) with more than one argument are now
  supported. They are compiled to multi-way lambda expressions (`\cases`) (see
  issue #335).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------

- Added the numeric Prelude functions `subtract` (to `Haskell.Prim.Num`) and
  `even`, `odd`, `gcd`, `lcm`, `(^)`, `(^^)`, `fromIntegral`, and
  `realToFrac` (to `Haskell.Prim.Integral`), re-exported from
  `Haskell.Prelude` (see issue #512).
- Functions from `Haskell.Control.Monad`, `Haskell.Data.Foldable`, and
  `Haskell.Data.Traversable` (including the proof-carrying `when` and
  `unless`) are now marked `existing`, so they can be used in compiled code
  when imported from their proper modules. `Haskell.Prelude` only re-exports
  names that are also in Haskell's `Prelude`; import `Haskell.Control.Monad`
  for `Control.Monad` functions and `Haskell.Control.Applicative` or
  `Haskell.Control.Monad` for the `Alternative` and `MonadPlus` classes and
  instances (see issue #434).
- Added `until` to the new module `Haskell.Prelude.Sized`, implemented using
  `Haskell.Extra.Delay`. The associated `delayUntil` computation terminates
  when the predicate eventually holds, witnessed by an erased `HasResult`
  proof. Concrete calls can find this proof by instance search (see issue
  #515). Modules importing `Haskell.Prelude.Sized` need the `--sized-types`
  flag; `Haskell.Prelude` itself remains usable without it.
- The `HasResult` constructors in `Haskell.Extra.Delay` are now instances, so
  termination proofs for concrete `Delay` computations can be found by instance
  search.

Changes to the agda2hs Prelude
------------------------------

- Public re-exports in `Haskell.Prelude`, `Haskell.Control.*`,
  `Haskell.Data.*`, and `Haskell.System.*` now use explicit `using` lists
  aligned with the corresponding Haskell modules. Definitions that are not
  compiled to Haskell (or have no Haskell counterpart) remain exported for Agda
  reasoning and instance definitions.

- Made the polymorphic primitive definitions in `Haskell.Prim` and
  `Haskell.Prim.*` universe-polymorphic where possible. This includes the
  basic functions, `Maybe`, `Either`, tuples, `Strict`, `Ratio`, `IO`, and
  the type classes for element types. Multi-parameter types and functions
  such as `Either` and tuples use an independent universe level for each
  type parameter. Tuple compilation also now ignores erased universe
  arguments (see issue #221).

Fixed issues
------------

- Fixed `agda2hs locate` when using the Nix-wrapped executable (see issue #384).
- User-defined instances used in compiled code now require a `COMPILE AGDA2HS`
  pragma; previously an instance without a pragma could silently generate
  invalid Haskell code. Instances defined in a `where` block are now rejected
  with a clear error (see issue #534).
- The `Alternative` class is now also imported from `Control.Applicative` when
  it is used in a generated instance declaration (see issue #534).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
