Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

- Added support for deriving strategies in `COMPILE AGDA2HS` deriving clauses
  (and `via` in standalone `derive` pragmas), with the required Haskell
  language extensions enabled automatically (see issue #231).
- The `using` and `hiding` directives of `open import Haskell.Prelude` are now
  reflected in the generated Haskell import. For example,
  `open import Haskell.Prelude hiding (const)` compiles to
  `import Prelude hiding (const)`, which prevents GHC from reporting an
  ambiguous occurrence when the module defines its own `const`. A `using`
  directive results in an explicit import list of the Prelude names that the
  generated code actually uses, so names that only exist on the Agda side (such
  as type variables or builtin equality) are not imported. The `prelude`
  section of the configuration file takes precedence over these directives
  (see issue #356).
  Names synthesized by the compiler (such as `id`, `seq`, `error`, tuple
  projections, and numeric or enum helpers) are recorded as well, constructors
  are grouped under their parent type in `using` lists, and the qualifier or
  alias of a single aliased Prelude import is preserved. Nested module imports,
  multiple imports with different aliases, individual `renaming` directives, and
  imports in foreign Haskell blocks are not analyzed further.

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------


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
