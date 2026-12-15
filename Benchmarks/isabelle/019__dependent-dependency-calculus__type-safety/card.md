# 019 — Dependent Dependency Calculus: type safety

Show that reduction preserves typing and that a closed well-typed term can step or is a value in the dependent dependency calculus.

Prove in `Task.thy`: `Typing_preservation`, `Typing_progress`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
