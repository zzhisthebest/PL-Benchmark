# 024 — Multiparty GV deadlock freedom and full reachability

Show that every state reachable from a closed well-typed initial Multiparty GV program is deadlock-free and fully reachable.

Prove in `Task.lean`: `deadlock_freedom_and_full_reachability`.

**Allowed axioms:** `GV.classic`, `GV.functionalExtensionality`, `GV.session_type_extensionality`.
The listed session-type extensionality axiom is not supplied in this project; do not redeclare it.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.lean`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`sorry`, `admit`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `lake build`; all listed targets must be proved.
