Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

- **Breaking change (minor):** the equality reasoning syntax `≡˘⟨_⟩` in
  `Haskell.Law.Equality` is replaced by `≡⟨_⟨`, matching the Agda standard
  library (see issue #334).

Additions to the agda2hs Prelude
--------------------------------


Fixed issues
------------

- Fixed `agda2hs locate` when using the Nix-wrapped executable (see issue #384).

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
