# 037 — Typing Strictness: procedure soundness

Show that a well-typed procedure evaluates to a closure that can be invoked on every argument satisfying the parameter interpretation.

Prove in `Task.thy`: `function_soundness`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
