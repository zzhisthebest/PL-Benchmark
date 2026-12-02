# 057 — NeColus subtyping algorithm correctness

Prove soundness and completeness of the list-based subtyping algorithm relative to declarative subtyping, with the supplied coercion judgments.

Prove in `Task.thy`: `ASub2sub`, `sub2ASub`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
