# 055 — Duotyping subtyping correspondence

Show that the syntax-directed and declarative union/intersection relations agree in both subtyping and supertyping modes.

Prove in `Task.v`: `sound`, `complete`.

Keep the target theorems in their original order in `Task.v`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** None.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
