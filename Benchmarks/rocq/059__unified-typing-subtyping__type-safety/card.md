# 059 — Unified typing and subtyping: type safety

Show that weak-head reduction preserves the unified typing judgment and that a closed well-typed term is a value or can take a weak-head step.

Prove in `Task.v`: `subject_reduction_wh`, `progress_empty_wh`.

Keep the target theorems in their original order in `Task.v`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** `LibAxioms.func_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
