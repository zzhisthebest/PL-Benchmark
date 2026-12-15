# 069 — Typing Strictness: CBN-to-CBPV translation

Show that the call-by-name translation preserves typing for terms whose types translate to returner types, using the same attributes on the computation judgment.

Prove in `Task.thy`: `translation_correct_returner`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
