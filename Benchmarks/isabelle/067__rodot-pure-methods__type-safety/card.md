# 067 — roDOT with pure methods: type safety

Show that a closed, well-typed roDOT term starts in a configuration that either runs to an answer or admits executions of arbitrarily many steps.

Prove in `Task.thy`: `soundness_initial`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
