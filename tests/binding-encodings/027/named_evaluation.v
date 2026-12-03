Require Import NamedEvaluation.
From Stdlib Require Import List.
Import ListNotations.

Example two_closures_keep_outer :
  eval_exp (NamedSurface.app (NamedSurface.app (fn nat_type 1 (fn nat_type 2 (var 1))) zero)
                             (succ zero)) [] d_zero.
Proof. eapply ee_app; [eapply ee_app; [apply ee_fn|apply ee_zero|apply ea_fn, ee_fn]|
  apply ee_succ, ee_zero|apply ea_fn, ee_var; reflexivity]. Qed.

Example explicit_weakening_restores_shadow :
  eval_exp (explicit (var 4) (compose weaken (extend identity 4 (succ zero))))
    [(4,d_zero)] d_zero.
Proof. eapply ee_sub; [eapply es_comp; [apply es_ext; [apply es_id|apply ee_succ, ee_zero]|apply es_wk]|
  apply ee_var; reflexivity]. Qed.

Example natrec_induction_result_not_pred :
  eval_exp (natrec 9 nat_type (succ zero) 3 4 (var 4) (succ zero)) [] (d_succ d_zero).
Proof. eapply ee_natrec; [apply ee_succ, ee_zero|eapply en_succ;
  [apply en_zero, ee_succ, ee_zero|apply ee_var; reflexivity]]. Qed.
