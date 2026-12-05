From Fsub Require Import Fm_Definitions.
Fail Check Syntax.raw.
Fail Check Syntax.open_ee_rec.
Print Assumptions pack_view.
Print Assumptions body_template.
Print Assumptions fresh_eta.

(* A runtime argument must be inserted unchanged below a lambda. *)
Example nested_seal_argument (x y:atom) (l:label) (T:typ) :
  x <> y ->
  from_atom x (exp_abs T (from_atom y (exp_fvar x))) (exp_seal (exp_ref l)) =
    exp_abs T (from_atom y (exp_seal (exp_ref l))).
Proof.
  intro D. rewrite from_atom_abs.
  - rewrite from_atom_fvar. destruct (x == x); congruence.
  - exact D.
  - rewrite scoped_view, view_exp_fvar. exact I.
  - rewrite free_names_seal, free_names_ref. fsetdec.
Qed.
Print Assumptions nested_seal_argument.

(* The field x is a label, whereas the field's payload is the bound
   variable. Substituting a reference changes only the payload. *)
Example record_body (x:atom) (l:label) :
 let body := fun u=>exp_record (rec_exp x u rec_empty) in
 exists g,view (exp_abs typ_top body)=v_exp_abs typ_top g /\
   g (exp_ref l)=exp_record (rec_exp x (exp_ref l) rec_empty).
Proof.
 cbv zeta; destruct (view_exp_abs typ_top (fun u=>exp_record (rec_exp x u rec_empty))) as [g [H K]].
 - apply context_exp_record,context_rec_exp; [apply body_id|apply context_rec_empty].
 - exists g; split; [exact H|apply K].
Qed.

Example beta_open_value (s:store) (x:atom) (v:exp) :
 well_formed_store s -> value v ->
 red (exp_app (exp_abs typ_top (fun _=>exp_fvar x)) v) s (exp_fvar x) s.
Proof. intros W V. apply (red_abs typ_top (fun _=>exp_fvar x) s v);
  try apply context_exp_fvar; auto.
 apply expr_abs with (L:={}); [apply context_exp_fvar|constructor|intros; constructor].
Qed.

(* A type opening under the term binder changes its annotation, not the
   term variable bound by it. *)
Example open_annotation :
 exists f, Body f /\ open_te (exp_abs (typ_bvar 0) (fun u=>u)) typ_top =
 exp_abs typ_top f /\ forall x,f (exp_fvar x)=exp_fvar x.
Proof.
 destruct (tyopen_exp_abs 0 typ_top (typ_bvar 0) (fun u:exp=>u) body_id) as [f [B [H K]]].
 exists f; split; [exact B|]. split; [exact H|].
 intro x; rewrite K; apply tyopen_exp_fvar.
Qed.

Definition inspect_term (u:exp) :=
 match view u with v_exp_record _=>exp_box u | _=>exp_record rec_empty end.
Example rejects_non_syntax : ~ Body inspect_term.
Proof.
 intro H. destruct (body_uniform inspect_term H) as [I|K].
 - specialize (I (exp_record rec_empty)). unfold inspect_term in I. rewrite view_exp_record in I.
   apply (f_equal view) in I. rewrite view_exp_box,view_exp_record in I. discriminate.
 - specialize (K (exp_record rec_empty) (exp_box (exp_record rec_empty))).
   unfold inspect_term in K. rewrite view_exp_record,view_exp_box in K.
   cbn in K; try rewrite view_exp_record in K; try rewrite view_exp_box in K; discriminate.
Qed.
Example seal_in_body (l:label) :
 sealcomp (exp_abs typ_top (fun u=>exp_app (exp_ref l) u))
          (exp_abs typ_top (fun u=>exp_app (exp_ref l) (exp_seal u))).
Proof.
 apply sealcomp_abs with (L:={}).
 - apply context_exp_app; [apply context_exp_ref|apply body_id].
 - apply context_exp_app; [apply context_exp_ref|apply context_exp_seal,body_id].
 - intros; apply sealcomp_app; [apply sealcomp_ref|apply sealcomp_multiple_seal,sealcomp_fvar].
Qed.
Example compare_untyped_slots : sealcomp (exp_bvar 7) (exp_seal (exp_bvar 7)).
Proof. apply sealcomp_multiple_seal,sealcomp_bvar. Qed.

Example reading_through_a_seal_preserves_the_open_value (s:store) (l:label) (x:atom)
    (W : well_formed_store s) :
  let old := exp_abs typ_top (fun _=>exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_unbox (exp_seal (exp_ref l))) s (exp_seal old) s.
Proof. cbv zeta. intro H. apply red_unbox_sealed_ref; [exact W|eapply W; exact H|exact H]. Qed.
Print Assumptions reading_through_a_seal_preserves_the_open_value.
