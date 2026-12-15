# 068 — roDOT with pure methods: side-effect freedom

Show that a well-typed roDOT call satisfying the side-effect-free premises leaves pre-existing heap objects unchanged while the call is still executing.

Prove in `Task.thy`: `SefG_I`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
