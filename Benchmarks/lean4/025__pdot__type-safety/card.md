# 025 — pDOT type safety

Show that a closed well-typed pDOT term either diverges or reaches a normal form with the stated typing and heap invariants.

Prove in `Task.lean`: `safety`.

**Allowed axioms:** `Classical.choice`, `propext`, `Quot.sound` (classical logic and indefinite description; propositional and dependent functional extensionality. The source also permits heterogeneous equality elimination, derivable in Lean).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
