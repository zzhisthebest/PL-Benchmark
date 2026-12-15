# 006 — QuickSub subtyping correspondence

Show that QuickSub's syntactic relation implies Amber subtyping after dropping the mode annotations, and that closed Amber subtyping admits a positive QuickSub derivation.

Prove in `Task.thy`: `pos_esa_sound`, `pos_esa_complete_final`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Do not change supplied definitions, rules, target statements or their order. Helpers and local Sledgehammer are allowed. No new assumptions, proof holes, kernel bypasses, existing target proofs or remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
