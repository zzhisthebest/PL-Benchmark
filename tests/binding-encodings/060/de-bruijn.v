From TLC Require Import LibLN.
Require Import Main_ott Main_Infra Task.

Example annotated_witness (n:nat) (G:Main_ott.env) (i:nat) e :
 dwf n G -> binding_at G i = Some (bind_sub e trm_star) ->
 exists w, dtyping n inf G w trm_star /\ remove_anno w = (trm_ix i).
Proof.
 intros W H. exists (trm_anno (trm_ix i) trm_star). split; [|reflexivity].
 apply dtyping_anno; apply dtyping_chk.
 - eapply dtyping_var; eauto.
 - apply dtyping_star; exact W.
Qed.
Example dependent_instantiation  :
 remove_anno (open_trm_wrt_trm
   (trm_prod (trm_anno (trm_ix 0) trm_star) (trm_ix 0)
      (trm_anno (trm_app (trm_ix 1) (trm_ix 0)) trm_star))
   (trm_ix 0)) =
 trm_prod (trm_ix 0) (trm_ix 0) (trm_app (trm_ix 1) (trm_ix 0)).
Proof. reflexivity. Qed.

Example erasure_preserves_cast_redex :
  reduct 1 
    (remove_anno (trm_castdn (trm_castup (trm_anno trm_star trm_top)
        (trm_anno (trm_ix 0) trm_star))))
    (trm_ix 0).
Proof.
 
 apply reduct_castelim; repeat constructor.
Qed.
Print Assumptions annotated_witness.
Example unregistered_but_scoped : dsub 1 nil (trm_ix 0) trm_top.
Proof. apply dsub_top, lc_trm_ix; constructor. Qed.
Example dependent_entry_shift :
 binding_at (cons (bind_sub (trm_ix 0) (trm_ix 0))
                  (cons (bind_sub trm_star trm_star) nil)) 0 =
 Some (bind_sub (trm_ix 1) (trm_ix 1)).
Proof. reflexivity. Qed.
