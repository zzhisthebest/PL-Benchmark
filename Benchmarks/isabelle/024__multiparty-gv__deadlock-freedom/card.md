# 024 — Multiparty GV deadlock freedom and full reachability

Show that every state reachable from a closed well-typed initial Multiparty GV program is deadlock-free and fully reachable.

Prove in `Task.thy`: `deadlock_freedom_and_full_reachability`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
