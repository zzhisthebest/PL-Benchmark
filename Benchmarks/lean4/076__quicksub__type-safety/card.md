# 076 — QuickSub: type safety

Show that reduction preserves typing and that a closed well-typed term in the QuickSub calculus is a value or can step.

Prove in `Task.lean`: `preservation`, `progress`.

Keep the target theorems in their original order in `Task.lean`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** None. The source permission for JMeq_eq needs no axiom in Lean.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
