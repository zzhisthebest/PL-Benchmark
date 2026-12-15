# 069 — Typing Strictness: CBN-to-CBPV translation

Show that the call-by-name translation preserves typing for terms whose types translate to returner types, using the same attributes on the computation judgment.

Prove in `Task.v`: `translation_correct_returner`.

**Allowed axioms:** `Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq`, `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
