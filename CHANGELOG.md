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

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------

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

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
