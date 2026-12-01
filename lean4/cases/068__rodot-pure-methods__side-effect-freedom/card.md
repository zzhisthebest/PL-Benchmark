# 068 — roDOT with pure methods: side-effect freedom

Show that a well-typed roDOT call satisfying the side-effect-free premises leaves pre-existing heap objects unchanged while the call is still executing.

Prove in `Task.lean`: `SefG_I`.

**Allowed axioms:** `propext`, `Classical.choice`, `RoDOT.functionalExtensionality`, `RoDOT.excludedMiddle`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
