# 073 — Internalizing indistinguishability: noninterference

Show that two indistinguishable well-typed Boolean programs that reduce to values yield the same value.

Prove in `Task.thy`: `non_interference`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
