# 056 — NeColus contextual elaboration coherence

Show that elaborating the same NeColus source expression at the same type gives indistinguishable results in the supplied closing observation contexts.

Prove in `Task.v`: `coherence_thm`.

**Allowed axioms:** `Coq.Logic.JMeq.JMeq_eq`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
