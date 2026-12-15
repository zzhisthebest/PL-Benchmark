# 060 — Unified typing and subtyping: bidirectional correspondence

Show that the unified and bidirectional systems correspond in both directions using the given erasure of annotations.

Prove in `Task.thy`: `sub_to_bidir`, `bidir_to_sub`.

Keep the target theorems in their original order in `Task.thy`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
