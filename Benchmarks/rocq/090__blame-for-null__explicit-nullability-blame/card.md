# 090 — Blame for Null: explicit nullability and blame

Show that desugaring explicitly and implicitly typed terms is safe for the designated labels when the source term does not use the reserved labels.

Prove in `Task.v`: `explicit_cant_be_blamed`.

**Allowed axioms:** None.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
