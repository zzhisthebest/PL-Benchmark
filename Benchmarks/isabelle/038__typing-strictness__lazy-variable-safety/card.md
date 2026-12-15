# 038 — Typing Strictness: lazy variable safety

Show that a variable marked lazy can be absent without preventing evaluation of a well-typed value or computation.

Prove in `Task.thy`: `lazy_soundness`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
