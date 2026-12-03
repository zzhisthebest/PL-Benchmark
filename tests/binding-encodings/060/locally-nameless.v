From TLC Require Import LibLN.
Require Import Main_ott Main_Infra Task.

Example annotated_witness (G:Main_ott.env) (i:var) e :
 dwf G -> binds i (bind_sub e trm_star) G ->
 exists w, dtyping inf G w trm_star /\ remove_anno w = (trm_var_f i).
Proof.
 intros W H. exists (trm_anno (trm_var_f i) trm_star). split; [|reflexivity].
 apply dtyping_anno; apply dtyping_chk.
 - eapply dtyping_var; eauto.
 - apply dtyping_star; exact W.
Qed.
Example dependent_instantiation (y:var) :
 remove_anno (open_trm_wrt_trm
   (trm_prod (trm_anno (trm_var_b 0) trm_star) (trm_var_b 0)
      (trm_anno (trm_app (trm_var_b 1) (trm_var_b 0)) trm_star))
   (trm_var_f y)) =
 trm_prod (trm_var_f y) (trm_var_f y) (trm_app (trm_var_f y) (trm_var_b 0)).
Proof. cbn [open_trm_wrt_trm open_trm_wrt_trm_rec remove_anno]. repeat case_if; auto; try congruence. Qed.
Print Assumptions annotated_witness.

Example erasure_preserves_cast_redex x :
  reduct 
    (remove_anno (trm_castdn (trm_castup (trm_anno trm_star trm_top)
        (trm_anno (trm_var_f x) trm_star))))
    (trm_var_f x).
Proof.
 
 apply reduct_castelim; repeat constructor.
Qed.
