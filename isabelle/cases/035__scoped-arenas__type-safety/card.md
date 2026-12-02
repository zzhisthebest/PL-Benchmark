# 035 — Scoped arenas type safety

Show that a well-typed scoped-arena program is a value or can step from any store satisfying the stated compatibility conditions, preserving the required invariants.

Prove in `Task.thy`: `type_safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
