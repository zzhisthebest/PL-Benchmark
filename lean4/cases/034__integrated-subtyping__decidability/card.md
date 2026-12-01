# 034 — Integrated subtyping decidability

Show that integrated subtyping is sound, complete and decidable, and that the extended subtyping judgment is decidable.

Prove in `Task.lean`: `IntegratedSoundness`, `IntegratedDecidability`, `IntegratedCompleteness`, `DecidabilityOfExtendedSubtyping`.

Keep the target theorems in their original order in `Task.lean`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** None.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
