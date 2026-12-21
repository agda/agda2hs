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

- Added the proof-carrying `when` and `unless` from `Haskell.Control.Monad`,
  together with other commonly used `Control.Monad` functions (`join`,
  `filterM`, `mapAndUnzipM`, `zipWithM`, `foldM`, `replicateM`, `guard`,
  etc.), to `Haskell.Prelude`. Also exposed the `Alternative` and
  `MonadPlus` class names and their instances from the Prelude, without
  re-exporting their methods (so names such as `empty` remain available).

Fixed issues
------------

- Fixed `agda2hs locate` when using the Nix-wrapped executable (see issue #384).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
