Require Import LNSystem LNNbE.

Theorem completeness : forall {Γ M M' A},
  wf_exp_eq (root Γ) A M M' ->
  exists W, nbe Γ M A W /\ nbe Γ M' A W.
