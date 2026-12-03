# 064 — Type-outference: validity decidability

Construct a decider for program validity using the supplied finiteness hypotheses on interfaces, interface parameters and method inputs.

Submit both an executable implementation of `outference_test` and a proof that it decides program validity. The implementation must pass the supplied SML code-generation check. A proof that a program is either valid or invalid is not enough on its own; no particular algorithm or proof strategy is required.

For every input satisfying the theorem's premises, the implementation must return an answer at some finite fuel. An accepting run must have a valid model: choose its carrier by replacing the dummy `positive_carrier` type synonym (helper types are allowed). There is no countability requirement. A rejecting run must rule out a valid model on any carrier. Keep the supplied signatures, theorem statement and SML check; do not bypass code generation with aborts, unchecked equations or target-language overrides.

Prove in `Task.thy`: `programv_decider`.

**Allowed additional axioms:** None (beyond Isabelle/HOL). The supplied scheme and hierarchy may be used as stated.

Edit only `Task.thy`. Keep the supplied definitions (apart from the marked slots), rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
