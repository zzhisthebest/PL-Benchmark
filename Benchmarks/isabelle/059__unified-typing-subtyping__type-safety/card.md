# 059 — Unified typing and subtyping: type safety

Show that weak-head reduction preserves the unified typing judgment and that a closed well-typed term is a value or can take a weak-head step.

Prove in `Task.thy`: `subject_reduction_wh`, `progress_empty_wh`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
