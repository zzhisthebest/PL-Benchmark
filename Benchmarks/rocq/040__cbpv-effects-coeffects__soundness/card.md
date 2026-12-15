# 040 — CBPV effects and coeffects soundness

Show that closed well-typed values and computations evaluate, and that the effects produced by computation evaluation satisfy the stated bound.

Prove in `Task.v`: `soundness`.

**Allowed axioms:** `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
