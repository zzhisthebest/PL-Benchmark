# 085 — Higher-rank inference with intersections and unions: decidability

Show that it is decidable whether a well-formed algorithmic worklist can reduce to the empty worklist.

Prove in `Task.lean`: `a_wf_wl_red_decidable_thm`.

**Allowed axioms:** None beyond Lean's kernel (the original `eq_rect_eq` follows from proof irrelevance).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
