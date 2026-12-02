# 052 — roDOT: immutability guarantee

Show that an existing heap object in a well-typed roDOT configuration retains its contents unless it was initially mutably reachable.

Prove in `Task.thy`: `immutability_guarantee`.

**Allowed additional axioms:** None (beyond Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
