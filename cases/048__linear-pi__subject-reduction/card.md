# 048 — Linear π-calculus: subject reduction

Show that a labelled transition from a well-typed linear π-calculus process preserves typing under the stated premises.

Prove in `Task.v`: `sr`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
