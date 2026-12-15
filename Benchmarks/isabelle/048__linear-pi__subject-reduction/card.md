# 048 — Linear π-calculus: subject reduction

Show that a labelled transition from a well-typed linear π-calculus process preserves typing under the stated premises.

Prove in `Task.thy`: `sr`.

**Allowed additional axioms:** None (the original allowances for classical logic and equality-proof uniqueness require no extra axiom in HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
