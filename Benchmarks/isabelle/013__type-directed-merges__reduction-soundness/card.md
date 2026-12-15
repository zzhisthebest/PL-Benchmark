# 013 — Type-directed merges reduction soundness

Show that one step of the supplied type-directed reduction is simulated by zero or more steps after erasing annotations.

Prove in `Task.thy`: `reduction_soundness`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
