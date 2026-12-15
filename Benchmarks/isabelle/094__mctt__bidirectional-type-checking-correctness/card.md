# 094 — McTT: bidirectional type-checking correctness

Show that algorithmic type checking implies declarative typing under the stated well-formedness hypotheses, and that declaratively typed user expressions can be checked algorithmically.

Prove in `Task.thy`: `alg_type_check_sound`, `alg_type_check_complete`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
