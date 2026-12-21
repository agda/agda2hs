Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- Direct imports of `Haskell.Prim` modules in user code are now an error.
  Import `Haskell.Prelude` instead (see issue #523).

Additions to the agda2hs Prelude
--------------------------------

- Reexported `the`, `magic`, `Level`, `ℓ`, `ℓ′`, `_⊔_`, `itsTrue`, `itsFalse`,
  `itsNonEmpty`, and `Strict` from `Haskell.Prelude`.
- Reexported `Thunk` from `Haskell.Extra.Delay`.


Fixed issues
------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
