Require Import NamedReadback NamedSystem.
From Stdlib Require Import List.
Import ListNotations.

Example common_nf_with_explicit_substitution :
  let M := explicit (succ zero) identity in
  let M' := succ zero in
  wf_exp_eq [] nat_type M M' /\
  exists W, nbe [] M nat_type W /\ nbe [] M' nat_type W.
Proof.
  simpl. split.
  - apply we_id, wt_succ, wt_zero, wc_nil.
  - exists (nf_succ nf_zero). split.
    + eapply nbe_run; [apply ie_nil|apply ee_nat|
      eapply ee_sub; [apply es_id|apply ee_succ, ee_zero]|apply rn_succ, rn_zero].
    + eapply nbe_run; [apply ie_nil|apply ee_nat|apply ee_succ, ee_zero|apply rn_succ, rn_zero].
Qed.
Print Assumptions common_nf_with_explicit_substitution.

(* Match the official reflexivity constructor, including formation of A. *)
Example refl_rule_keeps_type_formation : forall G A M i,
  wf_exp G (typ i) A -> wf_exp G A M -> wf_exp G (eq_ty A M M) (refl_tm A M).
Proof. exact wt_refl. Qed.
Print Assumptions refl_rule_keeps_type_formation.

(* Wk leaves the subject in the outer scope even after a same-spelled
   name is added by the explicit extension. *)
Example explicit_weakening_restores_shadow :
  eval_exp (explicit (var 4) (compose weaken (extend identity 4 (succ zero))))
    [(4,d_zero)] d_zero.
Proof. eapply ee_sub; [eapply es_comp; [apply es_ext; [apply es_id|apply ee_succ, ee_zero]|apply es_wk]|
  apply ee_var; reflexivity]. Qed.

Example natrec_induction_result_not_pred :
  eval_exp (natrec 9 nat_type (succ zero) 3 4 (var 4) (succ zero)) [] (d_succ d_zero).
Proof. eapply ee_natrec; [apply ee_succ, ee_zero|eapply en_succ;
  [apply en_zero, ee_succ, ee_zero|apply ee_var; reflexivity]]. Qed.
Print Assumptions explicit_weakening_restores_shadow.
Print Assumptions natrec_induction_result_not_pred.

(* The neutral motive receives the left endpoint, right endpoint and
   equality witness in distinct slots. Its two endpoints must not swap. *)
Definition independent_motive := eq_ty nat_type (var 11) (var 12).
Example eqrec_separates_endpoints :
  eval_eqrec d_nat 11 12 13 independent_motive 14 zero d_zero (d_succ d_zero)
    (d_neut d_nat (d_var 0)) []
    (d_neut (d_eq d_nat d_zero (d_succ d_zero))
      (d_eqrec [] d_nat 11 12 13 independent_motive 14 zero d_zero (d_succ d_zero) (d_var 0))).
Proof.
  apply eqr_neut. apply ee_eq.
  - apply ee_nat.
  - apply ee_var. reflexivity.
  - apply ee_var. reflexivity.
Qed.
Print Assumptions eqrec_separates_endpoints.
