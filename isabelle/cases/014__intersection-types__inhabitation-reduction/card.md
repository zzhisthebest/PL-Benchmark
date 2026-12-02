# 014 — Intersection types: reduction to inhabitation

Prove a many-one reduction from simple semi-Thue system 01 rewriting to Coppo–Dezani intersection type inhabitation.

Give an effective transformation of input instances. Branching on whether the source instance is solvable is not a reduction algorithm.

Prove `reduction` in `Task.thy`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Implement `map_instance` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Helpers are allowed; keep the supplied definitions (apart from the marked slots), rules and theorem statement unchanged. Do not add assumptions, leave proof holes, bypass kernel checking, or import an existing solution. Local Sledgehammer is allowed; remote provers are not. The final proof must build offline with `isabelle build -D .` without `sorry`.
