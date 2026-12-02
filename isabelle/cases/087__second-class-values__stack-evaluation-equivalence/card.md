# 087 — Second-class values: stack evaluation equivalence

Show that the environment-based evaluator and the delayed-popping stack evaluator return related results under the stated environment and stack invariants.

Prove in `Task.thy`: `teval_equiv`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
