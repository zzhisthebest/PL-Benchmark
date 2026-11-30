# 001 — Uniform intersection typability

Show that each simply typed term has a typing in the supplied uniform intersection type system, with a corresponding type and context.

Prove in `Task.v`: `nitlc_type_inference`.

**Allowed axioms:** None.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
