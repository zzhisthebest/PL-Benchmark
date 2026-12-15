# 089 — Dependent Haskell: closed-term type-checking decidability

Produce either a type with an annotated typing derivation in the empty context or a proof that no such type exists.

Define the type checker and use it as the witness. Classical choice of a type satisfying the typing judgment is not a type checker.

Prove in `Task.thy`: `FC_typechecker`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Implement `infer_type` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Keep the supplied definitions (apart from the marked slots), rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
