# 083 — Disjoint switches: type safety

Show that a step preserves typing in the union calculus and that a term well-typed in the empty term context is a value or can step.

Prove in `Task.v`: `preservation`, `progress`.

Keep the target theorems in their original order in `Task.v`. You may insert helper lemmas between them; reordering the targets fails evaluation even if the file compiles.

**Allowed axioms:** `Coq.Logic.JMeq.JMeq_eq`, `LibAxioms.fun_ext_dep`, `LibAxioms.indefinite_description`, `LibAxioms.prop_ext`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
