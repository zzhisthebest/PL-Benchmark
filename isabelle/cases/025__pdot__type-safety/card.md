# 025 — pDOT type safety

Show that a closed well-typed pDOT term either diverges or reaches a normal form with the stated typing and heap invariants.

Prove in `Task.thy`: `safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
