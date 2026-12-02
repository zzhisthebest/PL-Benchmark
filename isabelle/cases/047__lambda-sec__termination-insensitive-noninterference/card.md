# 047 — Lambda-sec: termination-insensitive noninterference

Show that two terminating Lambda-sec runs agree on their low-observable Boolean result, even when their high-security inputs differ.

Prove in `Task.thy`: `soundness_tini`.

**Allowed additional axioms:** None (function extensionality is built into Isabelle/HOL).

Edit only `Task.thy`. Keep the supplied definitions, rules and target unchanged. Helpers and local Sledgehammer are allowed. Do not add assumptions, leave proof holes, bypass kernel checking, import an existing solution or use remote provers. The final proof must build offline with `isabelle build -D .` without `sorry`.
