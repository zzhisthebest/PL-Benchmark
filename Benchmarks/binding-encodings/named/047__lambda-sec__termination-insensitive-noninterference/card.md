# 047 — Lambda-sec: termination-insensitive noninterference

Show that two terminating Lambda-sec runs with the given low-observable Boolean result agree even when their high-security Boolean arguments differ.

Prove in `Task.v`: `soundness_tini`.

**Allowed axioms:** `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
