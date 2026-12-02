# 099 — Typed tree calculus: type preservation

Show that a one-step reduct of a tree-calculus program has the same type under the same context.

Prove in `Task.thy`: `reduction_preserves_typing`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions, rules, target statements and target order unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
