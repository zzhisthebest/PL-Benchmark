# 077 — Intersection subtyping: cut admissibility

Prove `lprove_trans_weight` in `Task.thy`: the composed sequent has a derivation below the stated weight bound, under the given side condition.

Construct the output derivation from the two input derivations and prove its weight bound. Selecting a derivation by classical choice alone does not meet the construction requirement.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Implement `cut_transform` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions (apart from the marked slots), rules and theorem statement unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
