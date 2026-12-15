# 048 — Linear π-calculus: subject reduction

Show that a labelled transition from a well-typed linear π-calculus process preserves typing under the stated premises.

Prove in `Task.lean`: `sr`.

**Allowed axioms:** `LinearPi.excludedMiddle` (excluded middle; the source equality axiom is derivable in Lean).

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
