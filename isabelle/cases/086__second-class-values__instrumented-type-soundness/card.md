# 086 — Second-class values: instrumented type soundness

Show that the instrumented evaluator returns a well-typed result whenever it does not time out on a well-typed term in a compatible environment.

Prove in `Task.thy`: `full_safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
