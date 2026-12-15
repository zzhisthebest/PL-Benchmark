# 028 — McTT NbE soundness

Show that normalization by evaluation produces a normal form definitionally equal to the input well-typed McTT term.

Prove in `Task.lean`: `soundness`.

**Allowed axioms:** `McTT.functionalExtensionality` (dependent function extensionality).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
