# 085 — Higher-rank inference with intersections and unions: decidability

Show that it is decidable whether a well-formed algorithmic worklist can reduce to the empty worklist.

Justify the alternatives from the worklist rules; applying excluded middle directly to worklist reducibility does not establish a decision method.

Prove in `Task.thy`: `a_wf_wl_red_decidable_thm`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
