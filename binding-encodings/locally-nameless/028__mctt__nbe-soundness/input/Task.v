Require Import LNSystem LNNbE.

Theorem soundness : forall {Γ M A},
  wf_exp (root Γ) A M ->
  exists W, nbe Γ M A W /\ wf_exp_eq (root Γ) A M (nf_to_exp W).
