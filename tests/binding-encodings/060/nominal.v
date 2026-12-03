From Stdlib Require Import List.
Require Import Main_ott Main_Infra Task.

Example annotated_witness (G:env) (i:var) e :
 dwf G -> binds i (bind_sub e trm_star) G ->
 exists w, dtyping inf G w trm_star /\ alpha (remove_anno w) (trm_var_f i).
Proof.
 intros W H. exists (trm_anno (trm_var_f i) trm_star). split; [|reflexivity].
 apply dtyping_anno; apply dtyping_chk.
 - eapply dtyping_var; eauto.
 - apply dtyping_star; exact W.
Qed.

Definition dependent_body :=
 trm_prod 1 (trm_anno (trm_var_f 0) trm_star) (trm_var_f 0)
   (trm_anno (trm_app (trm_var_f 0) (trm_var_f 1)) trm_star).
Definition expected :=
 trm_prod 7 (trm_var_f 1) (trm_var_f 1) (trm_app (trm_var_f 1) (trm_var_f 7)).
Example dependent_instantiation :
 alpha (remove_anno (instantiate 0 dependent_body (trm_var_f 1))) expected.
Proof. repeat split. Qed.
Example capture_is_not_alpha :
 ~ alpha (remove_anno (instantiate 0 dependent_body (trm_var_f 1)))
     (trm_prod 1 (trm_var_f 1) (trm_var_f 1) (trm_app (trm_var_f 1) (trm_var_f 1))).
Proof. cbn. intuition. Qed.

Example actual_beta :
 reduct (trm_app (trm_abs 0 trm_top trm_star dependent_body) (trm_var_f 1))
        (instantiate 0 dependent_body (trm_var_f 1)).
Proof. apply reduct_beta; repeat split. Qed.
Example shadow_without_capturing_annotation :
 alpha (instantiate 0 (trm_abs 0 (trm_var_f 0) trm_star (trm_var_f 0)) trm_top)
   (trm_abs 4 trm_top trm_star (trm_var_f 4)).
Proof. repeat split. Qed.

Print Assumptions annotated_witness.
Print Assumptions actual_beta.
Print Assumptions dependent_instantiation.
Example atom_exchange_acts_on_binders :
 act (swap 0 1) (trm_abs 0 (trm_var_f 1) trm_star (trm_var_f 0)) =
 trm_abs 1 (trm_var_f 0) trm_star (trm_var_f 1).
Proof. reflexivity. Qed.

Example erasure_preserves_cast_redex x :
  reduct 
    (remove_anno (trm_castdn (trm_castup (trm_anno trm_star trm_top)
        (trm_anno (trm_var_f x) trm_star))))
    (trm_var_f x).
Proof.
 
 apply reduct_castelim; repeat constructor.
Qed.
