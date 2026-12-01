# 053 — System F<: with reference immutability: type safety

Show preservation and progress for System F<: with reference immutability, covering expressions and record components as well as the store-typing conditions.

Prove in `Task.lean`: `preservation`, `preservation_record`, `progress`, `progress_record_comp`.

Keep the target theorems in their original order in `Task.lean`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** None beyond Lean's kernel (the original `eq_rect_eq` follows from proof irrelevance).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
