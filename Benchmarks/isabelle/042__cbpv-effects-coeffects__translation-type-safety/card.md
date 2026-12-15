# 042 — CBN/CBV translations to CBPV with effects and coeffects

Show that the supplied call-by-name and call-by-value translations take well-typed source terms to well-typed CBPV computations.

Prove in `Task.thy`: `cbn_translation_correct`, `cbv_translation_correct`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
