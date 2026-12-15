# 032 — Disjoint switches: distributive subtyping

Show that the declarative and algorithmic subtyping judgments agree and that the algorithmic judgment is decidable.

For decidability, justify the alternatives from the subtyping rules; applying excluded middle to the judgment does not establish a decision method.

Prove in `Task.thy`: `dsub2asub`, `decidability`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
