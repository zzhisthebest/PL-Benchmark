# 061 — System F<: with reference immutability: seal simulation

Show that adding or removing seals preserves successful multi-step evaluation in the two directions and under the respective stated hypotheses.

Prove in `Task.thy`: `safety_value_multistep`, `safety_value_multistep'`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
