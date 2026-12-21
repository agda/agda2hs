Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

- Added support for deriving strategies in `COMPILE AGDA2HS` deriving clauses
  (and `via` in standalone `derive` pragmas), with the required Haskell
  language extensions enabled automatically (see issue #231).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------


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
