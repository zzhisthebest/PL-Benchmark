# 058 — Strong kernel D<: stare-at correspondence

Show that stare-at subtyping agrees with declarative strong kernel D<: subtyping under the stated environment, local-closure and freshness conditions.

Prove in `Task.thy`: `subtysk_equiv_stareat`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
