From Stdlib Require Import List.

From Stdlib Require String.

Import ListNotations.

Require Import Syntax Notations Helpers Typing Subtyping Bigstep ViewpointAdaptation Reachability ConcreteState.

From Stdlib Require Import Lia.

Lemma asp_CollectFields_det : forall CT C fs1 fs2,
  CollectFields CT C fs1 -> CollectFields CT C fs2 -> fs1 = fs2.
Proof.
  intros CT C fs1 fs2 H1. revert fs2.
  induction H1; intros fs2 H2; inversion H2; subst; try reflexivity;
    try congruence;
    match goal with
    | Hf1 : find_class ?CT ?C = Some _, Hf2 : find_class ?CT ?C = Some _ |- _ =>
        rewrite Hf1 in Hf2; inversion Hf2; subst; try congruence
    end.
  match goal with
  | Hs1 : super _ = Some _, Hs2 : super _ = Some _ |- _ =>
      rewrite Hs1 in Hs2; inversion Hs2; subst
  end.
  f_equal. apply IHCollectFields. assumption.
Qed.

Lemma asp_FieldLookup_det : forall CT C f d1 d2,
  FieldLookup CT C f d1 -> FieldLookup CT C f d2 -> d1 = d2.
Proof.
  intros CT C f d1 d2 H1 H2. inversion H1; subst. inversion H2; subst.
  pose proof (asp_CollectFields_det _ _ _ _ Hcf Hcf0); subst.
  unfold gget in *. congruence.
Qed.

Lemma asp_assign_det : forall CT C f a1 a2,
  sf_assignability_rel CT C f a1 -> sf_assignability_rel CT C f a2 -> a1 = a2.
Proof.
  intros CT C f a1 a2 [d1 [H1 E1]] [d2 [H2 E2]].
  pose proof (asp_FieldLookup_det _ _ _ _ _ H1 H2); subst. reflexivity.
Qed.

Lemma asp_Forall2_nth : forall {A B} (P : A -> B -> Prop) l1 l2 k x y,
  Forall2 P l1 l2 -> nth_error l1 k = Some x -> nth_error l2 k = Some y -> P x y.
Proof.
  intros A B P l1 l2 k x y HF. revert k.
  induction HF; intros k H1 H2; destruct k; simpl in *; try discriminate.
  - inversion H1; inversion H2; subst; assumption.
  - eapply IHHF; eassumption.
Qed.

Lemma asp_reach_imm : forall CT h l0 l1,
  wf_heap CT h ->
  reachable_abs CT h l0 l1 ->
  r_muttype h l0 = Some Imm_r ->
  r_muttype h l1 = Some Imm_r.
Proof.
  intros CT h l0 l1 Hwf Hr. induction Hr; intros Himm.
  - assumption.
  - unfold r_muttype in Himm. rewrite Hobj in Himm. simpl in Himm.
    inversion Himm; subst any.
    assert (Hlt : l0 < length h).
    { apply nth_error_Some. unfold runtime_getObj in Hobj. rewrite Hobj. discriminate. }
    pose proof (Hwf l0 Hlt) as Hwo. unfold wf_obj in Hwo. rewrite Hobj in Hwo. simpl in Hwo.
    destruct Hwo as [_ [fds [Hcf [_ HF]]]].
    assert (Hfd : exists fdef, FieldLookup CT C k fdef /\
              (mutability (ftype fdef) = RDM_f \/ mutability (ftype fdef) = Imm_f)).
    { destruct Hmut_abs as [[fd [Hl Hm]] | [fd [Hl Hm]]]; exists fd; auto. }
    destruct Hfd as [fd [Hl Hm]].
    inversion Hl; subst.
    pose proof (asp_CollectFields_det _ _ _ _ Hcf0 Hcf); subst fields.
    pose proof (asp_Forall2_nth _ _ _ _ _ _ HF Hfield Hget) as HP. simpl in HP.
    unfold r_muttype.
    destruct (runtime_getObj h l1) as [o1|] eqn:Ho1; [|contradiction].
    destruct HP as [rqt [Hrt [_ Hq]]].
    unfold r_type in Hrt. rewrite Ho1 in Hrt. inversion Hrt; subst rqt.
    destruct Hm as [Hm | Hm]; rewrite Hm in Hq; simpl in Hq;
      destruct (rqtype (rt_type o1)); simpl in Hq; try contradiction; reflexivity.
  - auto.
Qed.

Lemma asp_update_same : forall {X} n (v : X) l, n < length l -> nth_error (update n v l) n = Some v.
Proof.
  intros X n v l. revert n. induction l; intros n Hn; destruct n; simpl in *; try lia; auto.
  apply IHl. lia.
Qed.

Lemma asp_update_other : forall {X} n m (v : X) l, n <> m -> nth_error (update n v l) m = nth_error l m.
Proof.
  intros X n m v l. revert n m. induction l; intros n m Hnm; destruct n, m; simpl; auto; try congruence.
Qed.

Lemma asp_eval_preserve : forall CT rΓ h s r rΓ' h',
  eval_stmt CT rΓ h s r rΓ' h' ->
  forall l C f v,
  (sf_assignability_rel CT C f Final \/ sf_assignability_rel CT C f RDA) ->
  (exists vals, runtime_getObj h l = Some (mkObj (mkruntime_type Imm_r C) vals) /\
                nth_error vals f = v) ->
  (exists vals, runtime_getObj h' l = Some (mkObj (mkruntime_type Imm_r C) vals) /\
                nth_error vals f = v).
Proof.
  intros CT rΓ h s r rΓ' h' Hev.
  induction Hev; intros l C f0 v0 Hprot Hinv; eauto.
  - (* field write *)
    subst h'. destruct Hinv as [vals [Hl Hv]].
    unfold update_field. rewrite Hobj.
    destruct (Nat.eq_dec loc_x l) as [<- | Hne].
    + rewrite Hl in Hobj. inversion Hobj; subst o. simpl in *.
      destruct (Nat.eq_dec f f0) as [<- | Hf].
      * exfalso. destruct Hprot as [Hp | Hp]; pose proof (asp_assign_det _ _ _ _ _ Hassign Hp) as Ea; subst; simpl in Hruntime_assignable; discriminate.
      * exists (update f val_y vals). split.
        -- unfold runtime_getObj. apply asp_update_same.
           apply nth_error_Some. unfold runtime_getObj in Hl. rewrite Hl. discriminate.
        -- rewrite asp_update_other; auto.
    + exists vals. split; auto.
      unfold runtime_getObj. rewrite asp_update_other; auto.
  - (* new *)
    subst. destruct Hinv as [vals0 [Hl Hv]]. exists vals0. split; auto.
    unfold runtime_getObj in *. rewrite nth_error_app1; auto.
    apply nth_error_Some. rewrite Hl. discriminate.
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
  assert (Hm : r_muttype h l = Some Imm_r).
  { eapply asp_reach_imm; try eassumption. unfold r_muttype. rewrite Himm_root. reflexivity. }
  unfold r_muttype in Hm. rewrite Hobj in Hm. simpl in Hm. inversion Hm; subst qr.
  destruct (asp_eval_preserve _ _ _ _ _ _ _ Heval l C f (nth_error vals f) Hprotected)
    as [vals' [H1 H2]].
  - exists vals. auto.
  - exists vals'. auto.
Qed.
