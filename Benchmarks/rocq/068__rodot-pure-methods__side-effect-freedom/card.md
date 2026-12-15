# 068 — roDOT with pure methods: side-effect freedom

Show that a well-typed roDOT call satisfying the side-effect-free premises leaves pre-existing heap objects unchanged while the call is still executing.

Prove in `Task.v`: `SefG_I`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `LibAxioms.fun_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
