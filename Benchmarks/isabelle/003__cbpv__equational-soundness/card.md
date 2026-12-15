# 003 — CBPV: soundness of equational reasoning

Prove `equiv_soundness_CBPV` in `Task.thy`: equationally related well-typed computations are observationally equivalent.

**Allowed additional axioms:** None (the source permits function extensionality, which already holds in Isabelle/HOL).

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions, rules and theorem statement unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
