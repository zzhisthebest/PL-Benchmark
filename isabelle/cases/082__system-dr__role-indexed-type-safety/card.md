# 082 — System DR: role-indexed type safety

Prove confluence of role-indexed parallel reduction, show that a reduction step preserves typing and establishes definitional equality at its reduction role, and prove progress under the stated irrelevance condition.

Prove in `Task.thy`: `confluence`, `reduction_preservation`, `progress`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
