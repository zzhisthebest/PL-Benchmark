# 037 — Typing Strictness: procedure soundness

Show that a well-typed procedure evaluates to a closure that can be invoked on every argument satisfying the parameter interpretation.

Prove in `Task.lean`: `function_soundness`.

**Allowed axioms:** `Strictness.functionalExtensionality`.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
