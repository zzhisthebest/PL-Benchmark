# 033 — TypeDis: disentanglement soundness

Show that every state reached from a well-typed TypeDis program with no initial locations is safe and disentangled.

Prove in `Task.thy`: `soundness`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
