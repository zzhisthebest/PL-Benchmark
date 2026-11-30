# 042 — CBN/CBV translations to CBPV with effects and coeffects

Show that the supplied call-by-name and call-by-value translations take well-typed source terms to well-typed CBPV computations.

Prove in `Task.v`: `cbn_translation_correct`, `cbv_translation_correct`.

Keep the target theorems in their original order in `Task.v`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
