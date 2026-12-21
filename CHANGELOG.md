Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

- Added support for deriving strategies in `COMPILE AGDA2HS` deriving clauses
  (and `via` in standalone `derive` pragmas), with the required Haskell
  language extensions enabled automatically (see issue #231).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- Direct imports of `Haskell.Prim` modules in user code are now an error.
  Import `Haskell.Prelude` instead (see issue #523).
- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------

- Reexported `the`, `magic`, `Level`, `ℓ`, `ℓ′`, `_⊔_`, `itsTrue`, `itsFalse`,
  `itsNonEmpty`, and `Strict` from `Haskell.Prelude`.
- Reexported `Thunk` from `Haskell.Extra.Delay`.


Fixed issues
------------

- Fixed `agda2hs locate` when using the Nix-wrapped executable (see issue #384).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
