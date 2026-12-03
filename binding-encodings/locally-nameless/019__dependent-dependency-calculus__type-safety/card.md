# 019 — Dependent Dependency Calculus: type safety

Show that reduction preserves typing and that a closed well-typed term can step or is a value in the dependent dependency calculus.

Prove in `Task.v`: `Typing_preservation`, `Typing_progress`.

Keep the target theorems in their original order in `Task.v`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** `Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
