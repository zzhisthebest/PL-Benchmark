From Stdlib Require Import List.

From Stdlib Require String.

Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability ConcreteState.

Lemma CollectFields_det : forall CT C fs1,
  CollectFields CT C fs1 -> forall fs2, CollectFields CT C fs2 -> fs1 = fs2.
Proof.
  intros CT C fs1 H. induction H; intros fs2 H2; inversion H2; subst;
    try (match goal with
         | [ H1 : find_class ?CT ?C = _, H2 : find_class ?CT ?C = _ |- _ ] =>
             rewrite H1 in H2; inversion H2; subst
         end); try congruence.
  match goal with
  | [ H1 : super _ = Some _, H2 : super _ = Some _ |- _ ] =>
      rewrite H1 in H2; inversion H2; subst
  end.
  f_equal. eauto.
Qed.

Lemma FieldLookup_det : forall CT C f fd1 fd2,
  FieldLookup CT C f fd1 -> FieldLookup CT C f fd2 -> fd1 = fd2.
Proof.
  intros CT C f fd1 fd2 H1 H2. inversion H1; subst. inversion H2; subst.
  assert (fields0 = fields) by (eapply CollectFields_det; eauto). subst.
  unfold gget in *. congruence.
Qed.

Lemma Forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2,
  Forall2 R l1 l2 -> forall k a b,
  nth_error l1 k = Some a -> nth_error l2 k = Some b -> R a b.
Proof.
  intros A B R l1 l2 H. induction H; intros k a b Ha Hb.
  - destruct k; discriminate.
  - destruct k; simpl in *.
    + congruence.
    + eauto.
Qed.

Lemma nth_error_update_neq : forall {X} (l : list X) i j (v : X),
  i <> j -> nth_error (update i v l) j = nth_error l j.
Proof.
  induction l; intros i j v Hne; simpl.
  - destruct i; reflexivity.
  - destruct i, j; simpl; try congruence.
    apply IHl. congruence.
Qed.

Lemma nth_error_update_eq : forall {X} (l : list X) i (v x : X),
  nth_error l i = Some x -> nth_error (update i v l) i = Some v.
Proof.
  induction l; intros i v x H; simpl.
  - destruct i; discriminate.
  - destruct i; simpl in *; [reflexivity|]. eauto.
Qed.

Lemma reach_imm : forall CT h, wf_heap CT h ->
  forall l0 l1, reachable_abs CT h l0 l1 ->
  (exists C vals, runtime_getObj h l0 = Some (mkObj (mkruntime_type Imm_r C) vals)) ->
  (exists C vals, runtime_getObj h l1 = Some (mkObj (mkruntime_type Imm_r C) vals)).
Proof.
  intros CT h Hwfh l0 l1 Hr. induction Hr; intros Himm.
  - exact Himm.
  - destruct Himm as [C0 [vals0 H0]].
    rewrite Hobj in H0. injection H0 as H1 H2 H3; subst.
    assert (Hlt : l0 < length h).
    { apply nth_error_Some. unfold runtime_getObj in Hobj. rewrite Hobj. discriminate. }
    pose proof (Hwfh l0 Hlt) as Hw.
    unfold wf_obj in Hw. rewrite Hobj in Hw. simpl in Hw.
    destruct Hw as [_ [fds [Hcf [Hlen Hf2]]]].
    assert (Hfd : exists fdef, nth_error fds k = Some fdef /\
              (mutability (ftype fdef) = RDM_f \/ mutability (ftype fdef) = Imm_f)).
    { destruct Hmut_abs as [[fdef [HFL Hm]] | [fdef [HFL Hm]]];
        inversion HFL; subst;
        (assert (fields = fds) by (eapply CollectFields_det; eauto); subst);
        exists fdef; (split; [exact Hget | auto]). }
    destruct Hfd as [fdef [Hnth Hm]].
    pose proof (Forall2_nth _ _ _ Hf2 k _ _ Hfield Hnth) as Hk.
    simpl in Hk.
    destruct (runtime_getObj h l1) as [o1|] eqn:Hl1; [|contradiction].
    destruct Hk as [rqt [Hrt [_ Hq]]].
    unfold r_type in Hrt. rewrite Hl1 in Hrt. injection Hrt as <-.
    destruct o1 as [[qq cc] vv]. simpl in *.
    destruct qq; [exfalso | exists cc, vv; reflexivity].
    destruct Hm as [Hm | Hm]; rewrite Hm in Hq; simpl in Hq; contradiction.
  - apply IHHr2. apply IHHr1. exact Himm.
Qed.

Lemma eval_preserves_protected : forall CT rΓ h s res rΓ' h',
  eval_stmt CT rΓ h s res rΓ' h' ->
  forall l f C vals,
  res = OK ->
  runtime_getObj h l = Some (mkObj (mkruntime_type Imm_r C) vals) ->
  (sf_assignability_rel CT C f Final \/ sf_assignability_rel CT C f RDA) ->
  exists vals', runtime_getObj h' l = Some (mkObj (mkruntime_type Imm_r C) vals') /\
                nth_error vals f = nth_error vals' f.
Proof.
  intros CT rΓ h s res rΓ' h' Heval.
  induction Heval; intros l f0 C0 vals0 Hres Hobj0 Hprot; try discriminate;
    try (exists vals0; split; [assumption | reflexivity]).
  - (* FldWrite *)
    subst h'. unfold update_field.
    destruct (Nat.eq_dec loc_x l) as [<- | Hneq].
    + rewrite Hobj in Hobj0. injection Hobj0 as Eo. subst o. simpl in *.
      assert (Hfeq : f <> f0).
      { intros <-.
        assert (Ha : a = Final \/ a = RDA).
        { destruct Hassign as [fd1 [HL1 Ha1]].
          destruct Hprot as [[fd2 [HL2 Ha2]] | [fd2 [HL2 Ha2]]];
            pose proof (FieldLookup_det _ _ _ _ _ HL1 HL2) as <-; subst; tauto. }
        destruct Ha as [-> | ->]; simpl in Hruntime_assignable; discriminate. }
      rewrite Hobj. simpl.
      exists (update f val_y vals0). split.
      * unfold runtime_getObj in *.
        eapply nth_error_update_eq. exact Hobj.
      * symmetry. apply nth_error_update_neq. exact Hfeq.
    + exists vals0. split; [|reflexivity].
      destruct (runtime_getObj h loc_x) as [ox|] eqn:Hx; [|exact Hobj0].
      unfold runtime_getObj in *. rewrite nth_error_update_neq; auto.
  - (* New *)
    subst h'. exists vals0. split; [|reflexivity].
    unfold runtime_getObj in *. rewrite nth_error_app1; auto.
    apply nth_error_Some. rewrite Hobj0. discriminate.
  - (* Call *)
    eapply IHHeval; eauto.
  - (* Seq *)
    destruct (IHHeval1 l f0 C0 vals0 eq_refl Hobj0 Hprot) as [v1 [H1 E1]].
    destruct (IHHeval2 l f0 C0 v1 eq_refl H1 Hprot) as [v2 [H2 E2]].
    exists v2. split; [exact H2 | congruence].
Qed.

Theorem abstract_state_preservation :
  forall CT sΓ mt rΓ h stmt rΓ' h' sΓ' root C0 vals0 l C qr vals f
    (Himm_root : runtime_getObj h root = Some (mkObj (mkruntime_type Imm_r C0) vals0))
    (Hreach : reachable_abs CT h root l)
    (Hwf : wf_r_config CT sΓ rΓ h)
    (Htyping : stmt_typing CT sΓ mt stmt sΓ')
    (Heval : eval_stmt CT rΓ h stmt OK rΓ' h')
    (Hobj : runtime_getObj h l = Some (mkObj (mkruntime_type qr C) vals))
    (Hprotected : sf_assignability_rel CT C f Final \/
                  sf_assignability_rel CT C f RDA),
    exists vals',
      runtime_getObj h' l = Some (mkObj (mkruntime_type qr C) vals') /\
      nth_error vals f = nth_error vals' f.

Proof.
  intros.
  destruct Hwf as [_ [Hwfh _]].
  destruct (reach_imm CT h Hwfh root l Hreach) as [C1 [vals1 H1]]; [eauto|].
  rewrite Hobj in H1. injection H1 as E1 E2 E3; subst.
  exact (eval_preserves_protected _ _ _ _ _ _ _ Heval l f _ _ eq_refl Hobj Hprotected).
Qed.
