# 017 — Catala default calculus: compilation correctness

Show that, for any source reduction step, compiling its source and destination terms yields programs that reduce to a common term.

Prove in `Task.thy`: `correction_small_steps`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
