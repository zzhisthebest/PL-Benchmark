Require Import NominalSystem NominalReadback.

Theorem soundness : forall {Γ M A},
  wf_exp Γ A M ->
  exists W, nbe Γ M A W /\ wf_exp_eq Γ A M (nf_to_exp W).
