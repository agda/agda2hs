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

- Functions from `Haskell.Control.Monad`, `Haskell.Data.Foldable`, and
  `Haskell.Data.Traversable` (including the proof-carrying `when` and
  `unless`) are now marked `existing`, so they can be used in compiled code
  when imported from their proper modules. `Haskell.Prelude` only re-exports
  names that are also in Haskell's `Prelude`; import `Haskell.Control.Monad`
  for `Control.Monad` functions and `Haskell.Control.Applicative` or
  `Haskell.Control.Monad` for the `Alternative` and `MonadPlus` classes and
  instances (see issue #434).

Fixed issues
------------

- Fixed `agda2hs locate` when using the Nix-wrapped executable (see issue #384).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
