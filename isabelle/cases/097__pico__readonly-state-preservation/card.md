# 097 — PICO: readonly and transitive state preservation

Show that a well-typed method call preserves the specified fields of reachable objects in readonly scope and all the stated reachable fields in transitive scope.

Prove in `Task.thy`: `readonly_state_preservation`, `transitive_state_preservation`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
