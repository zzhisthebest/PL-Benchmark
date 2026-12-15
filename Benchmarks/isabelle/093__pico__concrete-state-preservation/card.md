# 093 — Concrete-state preservation

Show that successful evaluation of a statement typed in concrete-state mode preserves the specified field of an object reachable through the abstract state of an immutable root.

Prove in `Task.thy`: `concrete_state_preservation`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
