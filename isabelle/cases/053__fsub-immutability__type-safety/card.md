# 053 — System F<: with reference immutability: type safety

Show preservation and progress for System F<: with reference immutability, covering expressions and record components as well as the store-typing conditions.

Prove in `Task.thy`: `preservation`, `preservation_record`, `progress`, `progress_record_comp`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
