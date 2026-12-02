# 092 — Blame for Null: type preservation of desugaring

Show that desugaring explicitly and implicitly typed terms preserves typing after translating their contexts and types.

Prove in `Task.thy`: `desugar_typing`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
