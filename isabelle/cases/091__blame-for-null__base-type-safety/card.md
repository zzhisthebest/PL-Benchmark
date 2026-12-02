# 091 — Blame for Null: base-calculus type safety

Show that a reduction of a well-typed term produces either blame or a term of the same type, and that a closed well-typed term is a value or can step.

Prove in `Task.thy`: `preservation`, `progress`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
