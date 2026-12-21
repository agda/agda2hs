Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

- `Haskell.Prelude` now re-exports `Haskell.Extra.Delay`, so projects importing
  the Prelude must enable the `--sized-types` flag of Agda.

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

Additions to the agda2hs Prelude
--------------------------------

- Added `until` to `Haskell.Prelude`, implemented using `Haskell.Extra.Delay`.
  The associated `delayUntil` computation terminates when the predicate
  eventually holds, witnessed by an erased `HasResult` proof. Concrete calls
  can find this proof by instance search (see issue #515).

Fixed issues
------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
