Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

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

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
