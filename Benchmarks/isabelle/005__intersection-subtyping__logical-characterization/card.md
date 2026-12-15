# 005 — Intersection subtyping: logical characterization

Prove `is_bcd_equiv` in `Task.thy`: give both directions between BCD subtyping derivations and empty-list sequent derivations for the same two forms.

Construct the two derivation transformations. Merely selecting an output derivation by classical choice from the assertion that one exists does not supply the transformation.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Implement `to_sequent` and `to_bcd` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions (apart from the marked slots), rules and theorem statement unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
