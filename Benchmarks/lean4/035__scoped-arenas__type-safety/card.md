# 035 — Scoped arenas type safety

Show that a well-typed scoped-arena program is a value or can step from any store satisfying the stated compatibility conditions, preserving the required invariants.

Prove in `Task.lean`: `type_safety`.

**Allowed axioms:** `propext`, `Scoped.functionalExtensionality` (propositional and dependent functional extensionality; the source also permits equality-transport identity, derivable in Lean).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
