# 065 — Type-outference: type safety

Show that a closed expression checked in a consistent type space is a value or can step, and that each one-step result checks at the same type.

Prove in `Task.thy`: `safety`.

**Allowed additional axioms:** None (beyond Isabelle/HOL). The supplied scheme and hierarchy may be used as stated.

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
