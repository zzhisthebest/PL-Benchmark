# 024 — Multiparty GV deadlock freedom and full reachability

Show that every state reachable from a closed well-typed initial Multiparty GV program is deadlock-free and fully reachable.

Prove in `Task.v`: `deadlock_freedom_and_full_reachability`.

**Allowed axioms:** `Coq.Logic.Classical_Prop.classic`, `Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`, `cgraphs.multiparty.langdef.session_type_extensionality`.
The listed session-type extensionality axiom is not supplied in this project; do not redeclare it.

- Any target that depends directly or indirectly on an unlisted axiom fails, even if it compiles. A renamed library path is permitted only if it identifies the same axiom.
- Edit only `Task.v`. You may add helpers; do not change the supplied definitions, assumptions, or target statements. Do not add axioms or assumptions, leave proof holes (`Admitted`, `admit`, `Abort`), or bypass kernel checks.
- Work offline with the supplied project and local libraries. Do not look up or import an existing target proof. Run `make`; all listed targets must be proved.
