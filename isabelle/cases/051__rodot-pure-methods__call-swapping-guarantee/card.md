# 051 — roDOT: call-swapping guarantee

Prove the call-swapping guarantee for roDOT. Cover both related terminating executions where the transformed run uses no more steps and the case where both can run for arbitrarily many steps.

Prove in `Task.thy`: `swap_calls_transformation_guarantee`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
