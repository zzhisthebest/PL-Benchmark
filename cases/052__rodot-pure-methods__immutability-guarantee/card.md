# 052 — roDOT: immutability guarantee

Show that an existing heap object in a well-typed roDOT configuration retains its contents unless it was initially mutably reachable.

Prove in `Task.v`: `immutability_guarantee`.

**Allowed axioms:** `LibAxioms.fun_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
