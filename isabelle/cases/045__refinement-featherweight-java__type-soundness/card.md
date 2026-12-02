# 045 — Refinement Featherweight Java type soundness

Show that an expression reachable from a closed, well-typed Refinement Featherweight Java expression is a value or can step.

Prove in `Task.thy`: `type_soundness`.

**Allowed additional axioms:** None (equality-proof uniqueness requires no additional axiom in HOL). The supplied class-table assumptions may be used as stated.

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
