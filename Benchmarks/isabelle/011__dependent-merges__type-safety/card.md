# 011 — Dependent merges type safety

Show that evaluation of a typed expression in a matching value environment cannot reach a non-value that cannot step.

Prove in `Task.thy`: `gen_type_safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
