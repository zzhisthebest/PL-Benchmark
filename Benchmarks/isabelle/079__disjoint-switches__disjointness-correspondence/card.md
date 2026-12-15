# 079 — Disjoint switches: disjointness correspondence

Show that algorithmic and declarative disjointness agree for the union calculus with disjoint switches.

Prove in `Task.thy`: `Disj_soundness`, `Disj_completeness`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
