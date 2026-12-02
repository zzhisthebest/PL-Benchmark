# 034 — Integrated subtyping decidability

Show that integrated subtyping is sound, complete and decidable, and that the extended subtyping judgment is decidable.

Implement the two test slots in Task.thy, keeping their signatures and the SML export check. A fuelled call may return None, but each valid input must eventually return an answer and every returned answer must be correct. Do not bypass code generation with aborts, unchecked equations or target-language overrides.

Give decision procedures relative to the supplied effective interfaces. Do not use the propositions being decided as Boolean tests.

Prove in `Task.thy`: `IntegratedSoundness`, `IntegratedDecidability`, `IntegratedCompleteness`, `DecidabilityOfExtendedSubtyping`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions (apart from the marked slots), rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
