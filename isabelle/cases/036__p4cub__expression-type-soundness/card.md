# 036 — P4Cub: expression type soundness

Show that big-step expression evaluation in P4Cub produces a value of the assigned type, and that evaluation exists in a matching value environment.

Prove in `Task.thy`: `exp_big_step_preservation`, `exp_big_step_progress`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and targets unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
