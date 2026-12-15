From Fsub Require Import Fm_Definitions.
Fail Check Syntax.raw.
Fail Check Syntax.open_ee_rec.
Print Assumptions pack_view.
Print Assumptions body_template.
Print Assumptions fresh_eta.

(* Exercise both higher-order constructors from outside the sealed module:
   substitute under an arbitrary binder, not just a preselected template. *)
Example subst_under_public_binders a T b : Body b -> exists L, forall y,
  y `notin` L -> forall x v, x <> y -> y `notin` free_names v ->
  scoped 0 (b (exp_fvar y)) ->
  let newbody := from_atom y (from_atom x (b (exp_fvar y)) v) in
  from_atom x (exp_abs T b) v = exp_abs T newbody /\
  from_atom x (exp_let a b) v = exp_let (from_atom x a v) newbody.
Proof.
  intro B; destruct (instantiate_fresh b B) as [L I]; exists L.
  intros y Fy x v Ne Fv Sc; cbv zeta.
  pose proof (exp_abs_ext T _ _ (I y Fy)) as A.
  pose proof (exp_let_ext a _ _ (I y Fy)) as E.
  split; [rewrite A; now apply from_atom_abs | rewrite E; now apply from_atom_let].
Qed.
Print Assumptions subst_under_public_binders.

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

(* Allocating a lambda must preserve its open body in the store and must
   choose the same fresh label as an allocation in the original language. *)
Example allocate_open_closure (s:store) (x y:atom) (D:x<>y) :
  let v := exp_abs typ_top (fun _=>exp_fvar x) in
  let l := fresh_label_for_store s in
  well_formed_store s ->
  red (exp_box v) s (exp_ref l) (LabelMapImpl.add l v s).
Proof.
  cbv zeta; intro W.
  apply red_box_ref; [exact W | | reflexivity].
  apply value_abs; [apply context_exp_fvar |].
  apply expr_abs with (L:={}); [apply context_exp_fvar | constructor | intros; constructor].
Qed.
Print Assumptions allocate_open_closure.

Example updating_a_cell_returns_its_old_open_closure (s:store) (l:label) (x:atom)
    (W : well_formed_store s) :
  let old := exp_abs typ_top (fun _=>exp_fvar x) in
  LabelMapImpl.MapsTo l old s ->
  red (exp_set_box (exp_ref l) (exp_ref l)) s old
    (LabelMapImpl.add l (exp_ref l) s).
Proof. cbv zeta. intro H. apply red_set_box_ref; [exact W|eapply W; exact H|constructor|exact H]. Qed.
Print Assumptions updating_a_cell_returns_its_old_open_closure.

(* In the old countermodel, the same lambda returned a singleton record
   on every name but unboxed the empty record on this value. *)
Section RecordLabel.
Let empty_e := exp_record rec_empty.
Let field x := exp_record (rec_exp x empty_e rec_empty).
Local Lemma field_subst x y u : from_atom x (field y) u = field y.
Proof. unfold field, empty_e; now rewrite subst_record, subst_field, subst_record, !subst_empty. Qed.
Example name_cannot_turn_a_field_into_an_unbox f :
  Body f ->
  (forall x, f (exp_fvar x) = exp_abs typ_top (fun _ => field x)) ->
  exists x, f empty_e = exp_abs typ_top (fun _ => field x).
Proof.
  intros B N. destruct (instantiate_fresh f B) as [L HL].
  destruct (atom_fresh L) as [x Hx]. exists x. rewrite (HL x Hx), N.
  destruct (atom_fresh ({{x}} `union` free_names empty_e)) as [y Hy].
  assert (E : exp_abs typ_top (fun _ => field x) =
              exp_abs typ_top (from_atom y (field x))).
  { apply exp_abs_ext. intro u; symmetry; apply field_subst. }
  rewrite E, from_atom_abs, field_subst.
  - reflexivity.
  - fsetdec.
  - unfold field, empty_e. rewrite scoped_view, view_exp_record, scoped_rview, view_rec_exp.
    rewrite scoped_view, view_exp_record, scoped_rview, view_rec_empty. tauto.
  - fsetdec.
Qed.
End RecordLabel.
