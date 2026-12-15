# 039 — Typing Strictness: missing strict variable

Show that a missing strict variable causes the specified evaluations to fail under the given environment conditions.

Prove in `Task.lean`: `strict_explosion`.

**Allowed axioms:** `Strictness.functionalExtensionality`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
