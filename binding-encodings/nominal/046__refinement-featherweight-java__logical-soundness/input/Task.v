Require Import Definitions.Syntax Definitions.Semantics Definitions.Typing
  Definitions.CTSanity Definitions.SubDenotation.

Theorem logical_soundness: forall (e e':expr) (t:type) g b result ps,
  Hastype g e (TRefn b result ps) -> WFEnv g -> Terminating g e -> LEntails g (instantiate_result result e ps).
