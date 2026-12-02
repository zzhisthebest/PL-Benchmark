# 010 — Recursive kernel F-sub subtyping decidability

Prove `decidability` in `Task.thy`: for every pair of types and environment, the two-valued result correctly distinguishes whether subtyping holds.

Define the decision procedure and prove it correct. Using the subtyping proposition itself as the Boolean test is not a decision procedure.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Implement `decide_sub` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Helpers are allowed; keep supplied definitions (apart from the marked slots), rules and target unchanged. Do not add assumptions, use proof holes, bypass kernel checks, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
