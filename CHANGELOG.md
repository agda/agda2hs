Release notes for agda2hs v1.6
==============================

Changes to agda2hs
------------------

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Apr for the full list of changes.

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

See https://github.com/agda/agda2hs/issues?q=milestone%3A1.6+is%3Aissue for the full list of fixed issues.
