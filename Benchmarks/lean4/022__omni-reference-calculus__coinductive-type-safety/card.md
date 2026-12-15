# 022 — Omni reference calculus: coinductive type safety

Show that a well-typed closed program in a well-typed store satisfies the coinductive omni-big-step judgment with a type-preserving postcondition.

Prove in `Task.lean`: `coomnibig_soundness_result`.

**Allowed axioms:** `Quot.sound`, `Classical.choice`, `propext` (Lean counterparts of dependent function extensionality, indefinite description and propositional extensionality).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
