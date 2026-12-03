Require Import Infrastructure.
From Stdlib Require Import Lia.
Definition identity := e_abs t_top (e_index 0).
Example run_identity :
 step 0 (e_app (e_anno identity (t_arrow t_top t_top)) (e_lit 7)) (e_anno e_top t_top).
Proof.
 assert (H : lc_exp 0 identity).
 { unfold identity. apply lc_e_abs; [constructor|apply lc_e_index; lia]. }
 apply Step_papp.
 - apply V_abs; [constructor|exact H|constructor; constructor].
 - change (papp 0 (e_anno identity (t_arrow t_top t_top)) (arg_exp (e_lit 7))
       (e_anno (open_exp_wrt_exp (e_index 0) e_top) t_top)).
   eapply PApp_abs; [exact H|apply AD_refl; constructor; constructor|apply EW_top; constructor].
Qed.
Example recursive_scope  :
 open_exp_wrt_exp (e_fixpoint t_int (e_merge (e_index 0) (e_tabs (e_index 1)))) (e_index 0) =
 e_fixpoint t_int (e_merge (e_index 0) (e_tabs (e_index 1))).
Proof. reflexivity. Qed.
Print Assumptions run_identity.

Definition recursive_record_body :=
  e_abs t_int (e_rcd 7 (e_app (e_index 1) (e_index 0))).

Example unfolds_under_lambda :
  step 0 (e_fixpoint t_int recursive_record_body)
    (e_anno (e_abs t_int (e_rcd 7
      (e_app (e_fixpoint t_int recursive_record_body) (e_index 0)))) t_int).
Proof.
  change (step 0 (e_fixpoint t_int recursive_record_body)
    (e_anno (open_exp_wrt_exp recursive_record_body
      (e_fixpoint t_int recursive_record_body)) t_int)).
  apply Step_fix; [|constructor].
  apply lc_e_fixpoint; [constructor|].
  apply lc_e_abs; [constructor|]. constructor; constructor;
    apply lc_e_index; lia.
Qed.
Print Assumptions unfolds_under_lambda.
