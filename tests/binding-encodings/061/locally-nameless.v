From Fsub Require Import Fm_Definitions.

(* Index 1 refers past the inner lambda to the slot being opened.
   The record-field name x is a label, not a substitutable occurrence. *)
Example open_field x u :
 open_ee (exp_abs typ_top (exp_record (rec_exp x (exp_bvar 1) rec_empty))) u =
 exp_abs typ_top (exp_record (rec_exp x u rec_empty)).
Proof. reflexivity. Qed.

Example beta_open_value (s:store) (x:atom) (v:exp) :
 well_formed_store s -> value v ->
 red (exp_app (exp_abs typ_top (exp_fvar x)) v) s (exp_fvar x) s.
Proof. intros W V. change (red (exp_app (exp_abs typ_top (exp_fvar x)) v) s
                             (open_ee (exp_fvar x) v) s).
 apply red_abs; auto. apply expr_abs with (L:={}); [constructor|intros; constructor]. Qed.

(* The reverse simulation accepts locally closed programs independently of
   typing. The location is not required to exist in a store. *)
Example seal_in_body (l:label) :
 sealcomp (exp_abs typ_top (exp_app (exp_ref l) (exp_bvar 0)))
          (exp_abs typ_top (exp_app (exp_ref l) (exp_seal (exp_bvar 0)))).
Proof. apply sealcomp_abs,sealcomp_app; [apply sealcomp_ref|apply sealcomp_multiple_seal,sealcomp_bvar]. Qed.

(* An untyped reverse-simulation input can return a function containing a
   free variable. Removing the seal does not close or rename that function. *)
Example reverse_keeps_external (s : store) (x : atom) (W : well_formed_store s) :
 let v := exp_abs typ_top (exp_fvar x) in
 sealcomp v (exp_seal v) /\ redm (exp_seal v) s v s /\ value v.
Proof.
 cbv zeta.
 assert (E : expr (exp_abs typ_top (exp_fvar x))).
 { apply expr_abs with (L:={}); [constructor|intros; constructor]. }
 split.
 - apply sealcomp_multiple_seal, sealcomp_abs, sealcomp_fvar.
 - split; [eapply redm_step|apply value_abs; exact E].
   + apply red_seal_abs; assumption.
   + apply redm_eq; reflexivity.
Qed.
Print Assumptions reverse_keeps_external.

Example reading_through_a_seal_preserves_the_open_value (s:store) (l:label) (x:atom)
    (W : well_formed_store s) :
  let old := exp_abs typ_top (exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_unbox (exp_seal (exp_ref l))) s (exp_seal old) s.
Proof. cbv zeta. intro H. apply red_unbox_sealed_ref; [exact W|eapply W; exact H|exact H]. Qed.
Print Assumptions reading_through_a_seal_preserves_the_open_value.
