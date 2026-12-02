# 090 — Blame for Null: explicit nullability and blame

Show that desugaring explicitly and implicitly typed terms is safe for the designated labels when the source term does not use the reserved labels.

Prove in `Task.thy`: `explicit_cant_be_blamed`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
