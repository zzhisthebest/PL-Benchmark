# 100 — Typed tree calculus: principal types

Show that the canonical type of a tree-calculus program is derivable and is a subtype of every type assignable to it.

Prove in `Task.thy`: `programs_have_types`, `programs_have_principal_types`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions, rules, target statements and target order unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
