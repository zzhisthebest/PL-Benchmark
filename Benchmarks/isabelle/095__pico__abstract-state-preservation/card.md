# 095 — PICO: abstract-state preservation

Show that successful evaluation of a well-typed statement preserves the designated protected field of an object reachable through the abstract state of an immutable root.

Prove in `Task.thy`: `abstract_state_preservation`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
