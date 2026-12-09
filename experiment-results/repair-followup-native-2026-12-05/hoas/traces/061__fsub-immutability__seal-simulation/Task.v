From Fsub Require Import Fm_Definitions.

Local Hint Constructors expr record_comp value value_record_comp
  sealcomp sealcomp_rec_comp : seal.

Local Ltac invert_shape E :=
  first [apply (f_equal view) in E | apply (f_equal rview) in E];
  rewrite ?view_exp_bvar, ?view_exp_fvar, ?view_exp_app, ?view_exp_tabs,
    ?view_exp_tapp, ?view_exp_box, ?view_exp_unbox, ?view_exp_set_box,
    ?view_exp_ref, ?view_exp_seal, ?view_exp_record, ?view_exp_record_read,
    ?view_exp_record_write, ?view_rec_empty, ?view_rec_exp, ?view_rec_ref in E;
  repeat match type of E with
  | context [view (exp_abs ?T ?f)] =>
      let B := match goal with H : Body f |- _ => H end in
      let V := fresh "V" in let G := fresh "G" in
      destruct (view_exp_abs T f B) as [? [V G]]; rewrite V in E; clear V
  | context [view (exp_let ?a ?f)] =>
      let B := match goal with H : Body f |- _ => H end in
      let V := fresh "V" in let G := fresh "G" in
      destruct (view_exp_let a f B) as [? [V G]]; rewrite V in E; clear V
  end;
  inversion E; clear E; subst.

Scheme sealcomp_exp_induction := Induction for sealcomp Sort Prop
  with sealcomp_rec_induction := Induction for sealcomp_rec_comp Sort Prop.
Combined Scheme sealcomp_induction
  from sealcomp_exp_induction, sealcomp_rec_induction.

Local Lemma sealcomp_open_type :
  (forall e f, sealcomp e f -> forall k U,
      sealcomp (open_te_rec k U e) (open_te_rec k U f)) /\
  (forall r q, sealcomp_rec_comp r q -> forall k U,
      sealcomp_rec_comp (open_te_record_rec k U r) (open_te_record_rec k U q)).
Proof.
  apply (sealcomp_induction
    (fun e f _ => forall k U, sealcomp (open_te_rec k U e) (open_te_rec k U f))
    (fun r q _ => forall k U,
      sealcomp_rec_comp (open_te_record_rec k U r) (open_te_record_rec k U q)));
    intros;
    rewrite ?tyopen_exp_fvar, ?tyopen_exp_bvar, ?tyopen_exp_app,
      ?tyopen_exp_tabs, ?tyopen_exp_tapp, ?tyopen_exp_box, ?tyopen_exp_unbox,
      ?tyopen_exp_set_box, ?tyopen_exp_ref, ?tyopen_exp_seal, ?tyopen_exp_record,
      ?tyopen_exp_record_read, ?tyopen_exp_record_write, ?tyopen_rec_empty,
      ?tyopen_rec_exp, ?tyopen_rec_ref;
    try solve [eauto with seal].
  - destruct (tyopen_exp_abs k U T e1 b) as [g [Bg [-> G]]].
    destruct (tyopen_exp_abs k U T e2 b0) as [h [Bh [-> J]]].
    apply sealcomp_abs with L; auto. intros; rewrite G, J; auto.
  - destruct (tyopen_exp_let k U e1 e2 b) as [g [Bg [-> G]]].
    destruct (tyopen_exp_let k U f1 f2 b0) as [h [Bh [-> J]]].
    apply sealcomp_let with L; auto. intros; rewrite G, J; auto.
Qed.

Scheme expr_exp_induction := Induction for expr Sort Prop
  with expr_rec_induction := Induction for record_comp Sort Prop.
Combined Scheme expr_induction from expr_exp_induction, expr_rec_induction.

Local Ltac invert_sealcomp H :=
  inversion H; subst; clear H;
  repeat match goal with
  | E : @eq exp _ _ |- _ => invert_shape E
  | E : @eq rec_comp _ _ |- _ => invert_shape E
  end.

Local Lemma sealcomp_expr_backward :
  (forall f, expr f -> forall e, sealcomp e f -> expr e) /\
  (forall q, record_comp q -> forall r, sealcomp_rec_comp r q -> record_comp r).
Proof.
  apply (expr_induction
    (fun f _ => forall e, sealcomp e f -> expr e)
    (fun q _ => forall r, sealcomp_rec_comp r q -> record_comp r));
    intros; match goal with
    | H : sealcomp _ _ |- _ => invert_sealcomp H
    | H : sealcomp_rec_comp _ _ |- _ => invert_sealcomp H
    end; try solve [eauto with seal].
  - apply expr_abs with (L `union` L0); auto.
    intros x Fresh. apply (H x); [fsetdec|].
    rewrite <- G0, G. apply H5. fsetdec.
  - apply expr_tabs with L; auto.
    intros x Fresh. apply (H x); auto.
    apply (proj1 sealcomp_open_type); auto.
  - apply expr_let with (L `union` L0); auto.
    intros x Fresh. apply (H0 x); [fsetdec|].
    rewrite <- G0, G. apply H7. fsetdec.
Qed.

Scheme value_exp_induction := Induction for value Sort Prop
  with value_rec_induction := Induction for value_record_comp Sort Prop.
Combined Scheme value_induction from value_exp_induction, value_rec_induction.

Local Lemma sealcomp_value_backward :
  (forall f, value f -> forall e, sealcomp e f -> value e) /\
  (forall q, value_record_comp q -> forall r, sealcomp_rec_comp r q -> value_record_comp r).
Proof.
  apply (value_induction
    (fun f _ => forall e, sealcomp e f -> value e)
    (fun q _ => forall r, sealcomp_rec_comp r q -> value_record_comp r));
    intros;
    do 2 try match goal with
    | H : sealcomp _ (exp_abs _ _) |- _ => invert_sealcomp H
    | H : sealcomp _ (exp_tabs _ _) |- _ => invert_sealcomp H
    | H : sealcomp _ (exp_ref _) |- _ => invert_sealcomp H
    | H : sealcomp _ (exp_seal _) |- _ => invert_sealcomp H
    | H : sealcomp _ (exp_record _) |- _ => invert_sealcomp H
    | H : sealcomp_rec_comp _ _ |- _ => invert_sealcomp H
    end; try solve [eauto with seal].
  - apply value_abs; auto.
    eapply (proj1 sealcomp_expr_backward); [exact e|].
    apply sealcomp_abs with L; auto.
    intros x Fresh. rewrite <- G0, G. auto.
  - apply value_tabs.
    eapply (proj1 sealcomp_expr_backward); [exact e|].
    now constructor.
Qed.

Local Lemma store_lookup_unique (s : store) l v w :
  LabelMapImpl.MapsTo l v s -> LabelMapImpl.MapsTo l w s -> v = w.
Proof.
  intros First Second. apply LabelMapImpl.find_1 in First, Second.
  congruence.
Qed.

Local Lemma sealcomp_store_add s ns l v nv :
  sealcomp_store s ns ->
  sealcomp v nv ->
  sealcomp_store (LabelMapImpl.add l v s) (LabelMapImpl.add l nv ns).
Proof.
  intros [Forward Backward] Related. split; intros k w Lookup;
    destruct (Label.eq_dec l k) as [-> | Different].
  - assert (w = v) by
      (eapply store_lookup_unique; [exact Lookup|now apply LabelMapImpl.add_1]).
    subst. exists nv. split; [now apply LabelMapImpl.add_1|assumption].
  - apply LabelMapImpl.add_3 in Lookup; auto.
    destruct (Forward _ _ Lookup) as [w' [Found Related']].
    exists w'. split; [now apply LabelMapImpl.add_2|assumption].
  - assert (w = nv) by
      (eapply store_lookup_unique; [exact Lookup|now apply LabelMapImpl.add_1]).
    subst. exists v. split; [now apply LabelMapImpl.add_1|assumption].
  - apply LabelMapImpl.add_3 in Lookup; auto.
    destruct (Backward _ _ Lookup) as [w' [Found Related']].
    exists w'. split; [now apply LabelMapImpl.add_2|assumption].
Qed.

Local Lemma store_elements_keys (s : store) l :
  In l (List.map fst (LabelMapImpl.elements s)) <->
  exists v, LabelMapImpl.MapsTo l v s.
Proof.
  rewrite List.in_map_iff. split.
  - intros [[k v] [Same Member]]. cbn in Same. subst k.
    exists v. apply LabelMapImpl.elements_2, InA_alt.
    exists (l, v). split; [split; reflexivity|exact Member].
  - intros [v Lookup]. apply LabelMapImpl.elements_1, InA_alt in Lookup.
    destruct Lookup as [[k w] [[Key Val] Member]].
    exists (k, w). split; [symmetry; exact Key|exact Member].
Qed.

Local Lemma sealcomp_store_fresh s ns :
  sealcomp_store s ns -> fresh_label_for_store s = fresh_label_for_store ns.
Proof.
  intros [Forward Backward]. unfold fresh_label_for_store.
  apply Label.fresh_permute. intro l. rewrite !store_elements_keys.
  split; intros [v Lookup]; [apply Forward in Lookup|apply Backward in Lookup];
    destruct Lookup as [v' [Found _]]; now exists v'.
Qed.

Local Lemma sealcomp_store_value_backward s ns :
  sealcomp_store s ns -> well_formed_store ns -> well_formed_store s.
Proof.
  intros [Forward _] WellFormed l v Lookup.
  destruct (Forward l v Lookup) as [v' [Found Related]].
  apply (proj1 sealcomp_value_backward v' (WellFormed _ _ Found) v Related).
Qed.

Local Fixpoint writable_type (T : typ) : Prop :=
  match T with
  | typ_box _ | typ_record _ _ => True
  | typ_int T1 T2 => writable_type T1 \/ writable_type T2
  | _ => False
  end.

Local Lemma readonly_type_not_writable T :
  ~ writable_type (merge_mutability T mut_readonly).
Proof.
  induction T; simpl; tauto.
Qed.

Local Lemma writable_normal_form T :
  writable_type (normal_form_typing T) <-> writable_type T.
Proof.
  induction T; simpl; try tauto.
  destruct m. split; [apply readonly_type_not_writable|contradiction].
Qed.

Local Lemma writable_sub_closed S T :
  sub empty S T -> writable_type T -> writable_type S.
Proof.
  intro H. remember empty as E eqn:Environment.
  induction H; simpl; intros Writable; try tauto;
    try solve [eauto].
  - subst. inversion H.
  - apply writable_normal_form. apply IHsub; auto.
    now apply writable_normal_form.
Qed.

Local Lemma sealed_term_not_writable R e T :
  typing empty R (exp_seal e) T -> ~ writable_type T.
Proof.
  intro Typed. remember empty as E eqn:Environment.
  remember (exp_seal e) as f eqn:Sealed.
  induction Typed; intros Writable; try solve [invert_shape Sealed].
  - subst E. apply IHTyped; auto.
    eapply writable_sub_closed; eassumption.
  - inversion Writable.
Qed.

Theorem safety_value_multistep : forall e s e' s' f ns R T,
  sealcomp_store s ns ->
  sealcomp e f ->
  redm e s e' s' ->
  value e' ->
  typing_store empty R ns ->
  typing empty R f T ->
  exists f' ns', sealcomp e' f' /\ sealcomp_store s' ns' /\ value f' /\ redm f ns f' ns'.

Theorem safety_value_multistep' : forall e s f ns f' ns',
  expr f ->
  expr e ->
  well_formed_store s ->
  sealcomp_store s ns ->
  sealcomp e f ->
  redm f ns f' ns' ->
  value f' ->
  (exists e' s', redm e s e' s' /\ sealcomp_store s' ns' /\ sealcomp e' f' /\ value e').
