# 023 — Higher-order locks full reachability

Show that every state reachable from a closed well-typed initial thread is fully reachable in the sense defined by the higher-order locks calculus.

Prove in `Task.v`: `typed_full_reachability`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
