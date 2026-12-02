# 046 — Refinement Featherweight Java logical soundness

Show that the refinement predicates of a well-typed, terminating expression are entailed after substituting the expression into them.

Prove in `Task.thy`: `logical_soundness`.

**Allowed additional axioms:** None (equality-proof uniqueness requires no additional axiom in HOL). The supplied class-table assumptions may be used as stated.

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
