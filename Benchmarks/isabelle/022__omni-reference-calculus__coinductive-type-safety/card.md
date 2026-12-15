# 022 — Omni reference calculus: coinductive type safety

Show that a well-typed closed program in a well-typed store satisfies the coinductive omni-big-step judgment with a type-preserving postcondition.

Prove in `Task.thy`: `coomnibig_soundness_result`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
