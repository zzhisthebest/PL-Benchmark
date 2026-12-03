From Fsub Require Import Fm_Definitions.
From Stdlib Require Import Lia.

Example field_under_lambda (field : atom) :
 open_ee (exp_abs typ_top (exp_record (rec_exp field (exp_var 1) rec_empty))) (exp_var 0) =
 exp_abs typ_top (exp_record (rec_exp field (exp_var 1) rec_empty)).
Proof. reflexivity. Qed.

Example let_has_two_scopes :
 open_ee (exp_let (exp_var 1) (exp_var 0)) (exp_var 2) =
 exp_let (exp_var 0) (exp_var 0).
Proof. reflexivity. Qed.

Example beta_outer (s : store) (v : exp) :
 well_formed_store 1 s -> value 1 v ->
 red 1 (exp_app (exp_abs typ_top (exp_var 1)) v) s (exp_var 0) s.
Proof.
 intros W V. change (red 1 (exp_app (exp_abs typ_top (exp_var 1)) v) s (open_ee (exp_var 1) v) s).
 apply red_abs; auto. apply expr_abs; [constructor | apply expr_var; constructor].
Qed.

Example dangling_not_scoped : ~ expr 0 (exp_var 0).
Proof. intro H. inversion H; subst. lia. Qed.
Print Assumptions beta_outer.

Example untyped_comparison :
 sealcomp (exp_abs typ_top (exp_var 6)) (exp_abs typ_top (exp_seal (exp_var 6))).
Proof. apply sealcomp_abs, sealcomp_multiple_seal, sealcomp_bvar. Qed.
Print Assumptions untyped_comparison.

(* This is the positional counterpart of reverse_keeps_external in the
   original: under the lambda, slot 1 is the free variable. *)
Example reverse_keeps_external (s : store) (W : well_formed_store 1 s) :
 let v := exp_abs typ_top (exp_var 1) in
 sealcomp v (exp_seal v) /\ redm 1 (exp_seal v) s v s /\ value 1 v.
Proof.
 cbv zeta.
 assert (E : expr 1 (exp_abs typ_top (exp_var 1))).
 { apply expr_abs; [constructor|apply expr_var; lia]. }
 split.
 - apply sealcomp_multiple_seal, sealcomp_abs, sealcomp_bvar.
 - split; [eapply redm_step|apply value_abs; exact E].
   + apply red_seal_abs; assumption.
   + apply redm_eq; reflexivity.
Qed.
Print Assumptions reverse_keeps_external.

Example reading_through_a_seal_preserves_the_open_value (s:store) (l:label) 
    (W : well_formed_store 1 s) :
  let old := exp_abs typ_top (exp_var 1) in
  LabelMapImpl.MapsTo l old s ->
  red 1 (exp_unbox (exp_seal (exp_ref l))) s (exp_seal old) s.
Proof. cbv zeta. intro H. apply red_unbox_sealed_ref; [exact W|eapply W; exact H|exact H]. Qed.
Print Assumptions reading_through_a_seal_preserves_the_open_value.
