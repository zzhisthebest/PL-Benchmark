# 002 — CBPV: confluence of strong reduction

Prove confluence of strong reduction, both for computations and for values.

Prove in `Task.lean`: `confluence`.

**Allowed axioms:** `CBPV.functionalExtensionality` (dependent function extensionality).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
