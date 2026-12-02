# 012 — Compositional calculus type safety

Show that every state reachable from a well-typed closed term in the compositional calculus is a value or can step.

Prove in `Task.thy`: `type_safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
