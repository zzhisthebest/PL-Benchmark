# 078 — Self-dual session calculus: global progress

Show that every configuration reachable from the initial thread of a well-typed closed session program satisfies global progress.

Prove in `Task.lean`: `typed_global_progress`.

**Allowed axioms:** `LambdaBar.excludedMiddle`, `LambdaBar.functionalExtensionality` (excluded middle and dependent function extensionality).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
