# 077 — Intersection subtyping: cut admissibility

Show cut admissibility for the supplied intersection-subtyping logic, producing a derivation below the stated weight bound under the given side condition.

Prove in `Task.lean`: `lprove_trans_weight`.

**Allowed axioms:** None.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
