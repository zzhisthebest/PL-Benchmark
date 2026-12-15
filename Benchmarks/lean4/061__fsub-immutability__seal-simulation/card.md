# 061 — System F<: with reference immutability: seal simulation

Show that adding or removing seals preserves successful multi-step evaluation in the two directions and under the respective stated hypotheses.

Prove in `Task.lean`: `safety_value_multistep`, `safety_value_multistep'`.

Keep the target theorems in their original order in `Task.lean`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** None beyond Lean's kernel (the original `eq_rect_eq` follows from proof irrelevance).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
