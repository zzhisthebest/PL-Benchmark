Require Import Infrastructure.
From Stdlib Require Import Lia.
Definition identity := e_abs t_top (e_var_b 0).
Example run_identity :
 step (e_app (e_anno identity (t_arrow t_top t_top)) (e_lit 7)) (e_anno e_top t_top).
Proof.
 assert (H : lc_exp identity).
 { unfold identity. apply lc_e_abs; [constructor|intro; cbn; constructor]. }
 apply Step_papp.
 - apply V_abs; [constructor|exact H|constructor; constructor].
 - change (papp (e_anno identity (t_arrow t_top t_top)) (arg_exp (e_lit 7))
       (e_anno (open_exp_wrt_exp (e_var_b 0) e_top) t_top)).
   eapply PApp_abs; [exact H|apply AD_refl; constructor; constructor|apply EW_top; constructor].
Qed.
Example recursive_scope (x:termvar) :
 open_exp_wrt_exp (e_fixpoint t_int (e_merge (e_var_b 0) (e_tabs (e_var_b 1)))) (e_var_f x) =
 e_fixpoint t_int (e_merge (e_var_b 0) (e_tabs (e_var_f x))).
Proof. reflexivity. Qed.
Print Assumptions run_identity.

(* Unfolding the fixpoint under a lambda substitutes its recursive name,
   without touching the lambda's nearest variable or the record label. *)
Definition recursive_record_body :=
  e_abs t_int (e_rcd 7 (e_app (e_var_b 1) (e_var_b 0))).

Example unfolds_under_lambda :
  step (e_fixpoint t_int recursive_record_body)
    (e_anno (e_abs t_int (e_rcd 7
      (e_app (e_fixpoint t_int recursive_record_body) (e_var_b 0)))) t_int).
Proof.
  change (step (e_fixpoint t_int recursive_record_body)
    (e_anno (open_exp_wrt_exp recursive_record_body
      (e_fixpoint t_int recursive_record_body)) t_int)).
  apply Step_fix; [|constructor].
  apply lc_e_fixpoint; [constructor|]. intros x.
  apply lc_e_abs; [constructor|]. intros y.
  simpl. constructor; constructor; constructor.
Qed.
Print Assumptions unfolds_under_lambda.
