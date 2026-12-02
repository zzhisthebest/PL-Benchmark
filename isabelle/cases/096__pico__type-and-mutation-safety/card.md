# 096 — PICO: type preservation and mutation safety

Show that successful evaluation of a well-typed PICO statement preserves runtime well-formedness, and that a well-typed statement cannot produce a mutation exception.

Prove in `Task.thy`: `preservation_pico`, `well_typed_no_mutation_exp`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
