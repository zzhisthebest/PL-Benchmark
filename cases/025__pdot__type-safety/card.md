# 025 — pDOT type safety

Show that a closed well-typed pDOT term either diverges or reaches a normal form with the stated typing and heap invariants.

Prove in `Task.v`: `safety`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `Coq.Logic.JMeq.JMeq_eq`, `LibAxioms.fun_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom. The supplied language parameters and interface laws may be used as stated.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
