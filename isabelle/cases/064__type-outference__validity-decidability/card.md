# 064 — Type-outference: validity decidability

Construct a decider for program validity using the supplied finiteness hypotheses on interfaces, interface parameters and method inputs.

Implement the `outference_test` slot using the supplied computational interfaces. Each valid input must yield an answer at some finite fuel. An accepting run must have a valid model: choose your own witness type by replacing the dummy `positive_carrier` type synonym (helper types are allowed). There is no countability requirement. A rejecting run must exclude a valid model on any carrier. Keep both signatures, the theorem and the SML export check; do not bypass code generation with aborts, unchecked equations or target-language overrides.

Prove in `Task.thy`: `programv_decider`.

**Allowed additional axioms:** None (beyond Isabelle/HOL). The supplied scheme and hierarchy may be used as stated.

Edit only `Task.thy`. Keep the supplied definitions (apart from the marked slots), rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
