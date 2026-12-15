# 031 — Local contextual type inference decidability

Construct a decider for each supplied judgment: local contextual subtyping, including its output, and typing, including its inferred type.

Supply the two decision procedures and prove them correct. Classical choice of an output satisfying the judgment is not a procedure.

Prove in `Task.thy`: `dec_sub`, `dec_ty`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (equality-proof uniqueness requires no extra axiom in HOL).

Implement `decide_sub` and `infer_type` in the marked implementation slots; the dummy bodies may be replaced. Keep the signatures, correctness targets and SML code-generation check unchanged. Do not use aborts, oracles, unchecked code equations or target-language overrides to pass the check.

Edit only `Task.thy`. Keep the supplied definitions (apart from the marked slots), rules and targets unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
