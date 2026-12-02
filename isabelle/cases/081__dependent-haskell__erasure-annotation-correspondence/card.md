# 081 — Dependent Haskell: erasure and annotation

Prove that erasure preserves the annotated judgments and that implicit derivations admit annotations, for all judgments covered by the two mutual statements.

Prove in `Task.thy`: `erase_mutual`, `annotation_mutual`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
