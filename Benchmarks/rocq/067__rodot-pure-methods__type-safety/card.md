# 067 — roDOT with pure methods: type safety

Show that a closed, well-typed roDOT term starts in a configuration that either runs to an answer or admits executions of arbitrarily many steps.

Prove in `Task.v`: `soundness_initial`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `LibAxioms.fun_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
