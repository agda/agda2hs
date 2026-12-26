# Library style guide

This guide describes the principles for the Agda library under `lib/base` and
for proofs that support it. The library serves two purposes: it provides an
Agda interface to Haskell's standard library, and it provides verified
definitions that can be translated back to Haskell. Code should therefore be
written with both Agda's type checker and the external translation in mind.

## Overall design

- Mirror Haskell's module structure for the public API. A definition should
  live in the module corresponding to its Haskell counterpart, while
  implementation-only modules stay clearly marked as internal.
- Keep the trusted core small, explicit, and documented. Definitions that
  rely on compiler support or on assumed properties belong in the primitive
  layer; ordinary library code should be built from them.
- Prefer ordinary Agda definitions over ad-hoc compiler rules. When a
  compiler-recognized primitive is unavoidable, expose it as a named,
  documented trusted definition and keep its interface narrow.
- Align observable behaviour with Haskell, including argument order, edge
  cases, and failure behaviour. Differences in representation should not leak
  into the interface of public definitions.
- Make dependencies explicit. Avoid relying on accidental re-exports, and
  keep the import graph acyclic with the primitive layer at the bottom.

## Definitions and instances

- Write definitions in a direct, structural style. Prefer explicit pattern
  matching to deeply nested local helpers when the latter obscure the
  correspondence with the Haskell definition.
- Factor reusable computations into public top-level helpers. Instance
  declarations and default methods should delegate to those helpers instead of
  duplicating their logic.
- Keep helpers meaningful on their own: avoid functions whose only purpose is
  to trigger a particular compiler path. Prefer existing type classes and
  default methods from Haskell's Prelude to artificial helper classes or
  records.
- When an operation is genuinely primitive, make that explicit in its name and
  documentation. Distinguish trusted primitives from ordinary derived
  definitions.
- Use descriptive names and avoid collisions with existing fields, class
  methods, and Prelude names. Keep implementation constants and helpers
  internal unless they are part of the intended API.
- Annotate types and intermediate values only where they aid understanding or
  are needed to resolve elaboration. Prefer a typed helper over repeating
  annotations in several definitions.
- For code that must be translated to Haskell, favour constructs that have a
  direct counterpart in the target language. Isolate representation-specific
  tricks in the trusted layer rather than spreading them through derived
  definitions.

## Proofs and laws

- Keep definitions in a form that makes proofs straightforward: avoid
  unnecessary intermediate reductions and redundant branches when a simpler
  definition has the same behaviour.
- State helper lemmas close to the proofs that use them. Prefer equational
  reasoning with clear chains over long chains of rewriting combinators, and
  combine congruence steps when possible.
- Keep law interfaces stable and reusable. Distinguish properties that are
  proved from those that are trusted or postulated, and document any trusted
  assumptions near their declarations.
- Erase proofs and proof-only arguments where possible so that they do not
  affect generated code or the runtime representation of data.
- When proofs depend on primitive operations, expose the minimum property
  needed by the library and keep that dependency isolated.

## Compiler-facing conventions

- Prefer the generic translation mechanism over adding special cases to the
  compiler. If a definition needs guidance, use a local declaration pragma
  whose meaning follows directly from its definition (for example, that it
  should be inlined, left transparent, or bound to an existing Haskell
  entity).
- Keep special compiler knowledge synchronized with the library layout, but
  avoid making ordinary definitions depend on compiler-specific details.
- Separate public bindings from internal primitives so that changes to the
  trusted layer do not force changes throughout user code.
- Do not rely on compiler-specific behaviour in definitions that are meant to
  be portable Agda; document any such requirement explicitly.

## Testing and conformance

- Tests should check observable behaviour against the corresponding Haskell
  implementation, including boundary cases and failure behaviour where those
  are part of the contract. Do not weaken a property by returning trivially
  true for invalid or failing inputs.
- For functions with preconditions or constrained domains, generate valid
  inputs deliberately and add explicit tests for boundaries and exceptional
  cases. Keep generated data small enough for tests to remain fast and
  deterministic.
- Test reusable helpers as well as the public operations and class instances
  built from them. Properties should be total, focused, and easy to read;
  keep shared test helpers small and local to their test module.
- Keep the test harness decoupled from implementation details of the library.
  Any name or syntax translation used by tests should mirror the compiler's
  general translation rules rather than accumulating one-off cases.
- Update documentation and golden values whenever definitions or their
  observable behaviour change intentionally.
