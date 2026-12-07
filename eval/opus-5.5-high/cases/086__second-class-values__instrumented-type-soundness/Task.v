Require Export Arith.EqNat.

From Stdlib Require Export PeanoNat.

Require Export stlc1.

Inductive wf_env : venv -> tenv -> Prop :=
| wfe_nil : forall n, wf_env (@Def vl nil nil n) (@Def ty nil nil n)
| wfe_cons : forall v t vs ts n,
    val_type (expand_env vs v n) v t ->
    wf_env vs ts ->
    get_inv_idx vs = get_inv_idx ts ->
    wf_env (expand_env vs v n) (expand_env ts t n)

with val_type : venv -> vl -> ty -> Prop :=
| v_bool: forall venv b,
    val_type venv (vbool b) TBool
| v_abs: forall env venv tenv y T1 T2 m retcl,
    wf_env venv tenv ->
    has_type (expand_env (expand_env tenv (TFun T1 m T2 retcl) Second) T1 m) y retcl T2 ->
    val_type env (vabs venv m y retcl) (TFun T1 m T2 retcl).

Inductive res_type: venv -> option vl -> ty -> Prop :=
| not_stuck: forall venv v T,
      val_type venv v T ->
      res_type venv (Some v) T.


Lemma val_type_any : forall e v T, val_type e v T -> forall e', val_type e' v T.
Proof. intros e v T H e'. inversion H; subst; econstructor; eauto. Qed.

Definition lens {X : Type} (e : @env X) :=
  match e with Def a b m => (length a, length b, m) end.

Lemma wf_lens : forall v t, wf_env v t -> lens v = lens t.
Proof.
  intros v t H. induction H; simpl; auto.
  destruct vs as [vf vss m], ts as [tf tss m'], n; simpl in *;
    inversion IHwf_env; subst; auto.
Qed.

Lemma wf_lookup : forall venv tenv, wf_env venv tenv ->
  forall x T, lookup x tenv = Some T -> exists v, lookup x venv = Some v /\ forall e, val_type e v T.
Proof.
  intros venv tenv H. induction H; intros x T HL.
  - destruct x as [[] i]; simpl in HL; [discriminate|].
    destruct (n <=? i); discriminate.
  - pose proof (wf_lens _ _ H0) as HLen.
    destruct vs as [vf vss m], ts as [tf tss m'], n; simpl in HLen; inversion HLen; subst;
    destruct x as [[] i]; simpl in HL |- *.
    + rewrite H3. destruct (i =? length tf).
      * inversion HL; subst. eexists; split; [reflexivity|]. intros; eapply val_type_any; eauto.
      * apply (IHwf_env (V First i)). simpl; auto.
    + apply (IHwf_env (V Second i)). simpl; auto.
    + apply (IHwf_env (V First i)). simpl; auto.
    + destruct (m' <=? i) eqn:E; [|discriminate].
      rewrite H4. destruct (i =? length tss).
      * inversion HL; subst. eexists; split; [reflexivity|]. intros; eapply val_type_any; eauto.
      * specialize (IHwf_env (V Second i)). simpl in IHwf_env.
        rewrite E in IHwf_env. apply IHwf_env; auto.
Qed.

Lemma wf_sanitize : forall v t, wf_env v t -> forall k, wf_env (sanitize_any v k) (sanitize_any t k).
Proof.
  intros v t H. induction H; intros k; simpl.
  - constructor.
  - destruct vs as [vf vss m], ts as [tf tss m'], n; simpl in *.
    + apply (wfe_cons v t (Def vf vss k) (Def tf tss k) First); auto.
      eapply val_type_any; eauto.
    + apply (wfe_cons v t (Def vf vss k) (Def tf tss k) Second); auto.
      eapply val_type_any; eauto.
Qed.

Lemma wf_sanitize_env : forall v t n, wf_env v t -> wf_env (sanitize_env n v) (sanitize_env n t).
Proof.
  intros v t n H. destruct n; simpl; auto.
  pose proof (wf_lens _ _ H) as HL.
  destruct v as [vf vss m], t as [tf tss m']; simpl in HL; inversion HL; subst.
  rewrite H2. apply wf_sanitize; auto.
Qed.

Lemma wf_idx : forall v t, wf_env v t -> get_inv_idx v = get_inv_idx t.
Proof.
  intros v t H. pose proof (wf_lens _ _ H).
  destruct v, t; simpl in *; inversion H0; auto.
Qed.

Lemma get_inv_idx_expand : forall X (e : @env X) x c, get_inv_idx (expand_env e x c) = get_inv_idx e.
Proof. intros. destruct e, c; reflexivity. Qed.

Theorem full_safety : forall k e n tenv venv res T,
  teval k venv e n = Some res -> has_type tenv e n T -> wf_env venv tenv ->
  res_type venv res T.
Proof.
  induction k; intros e n tenv venv res T HE HT HW; simpl in HE; [discriminate|].
  destruct e.
  - inversion HE; inversion HT; subst. repeat constructor.
  - inversion HE; inversion HT; subst. repeat constructor.
  - injection HE as HE; subst res.
    inversion HT as [| | n0 x0 env0 T0 Hlk | |]; subst.
    destruct (wf_lookup _ _ (wf_sanitize_env _ _ n HW) _ _ Hlk) as [vv [HL HV]].
    rewrite HL. constructor. auto.
  - inversion HT as [| | | m0 rc0 q0 env0 f0 x0 T1 T2 Hf Hx Hsub |]; subst.
    destruct (teval k venv e1 Second) as [[[b|env2 m' ey rc]|]|] eqn:E1; try discriminate.
    + specialize (IHk _ _ _ _ _ _ E1 Hf HW). inversion IHk as [? ? ? Hv]; subst. inversion Hv.
    + pose proof (IHk _ _ _ _ _ _ E1 Hf HW) as IH1.
      inversion IH1 as [? ? ? Hv]; subst.
      inversion Hv as [| ? ? tenv2 ? ? ? ? ? Hwf2 Hbody]; subst.
      assert (HX: forall vx res', teval k (expand_env (expand_env env2 (vabs env2 m0 ey rc0) Second) vx m0) ey rc0 = Some res' ->
                  res_type venv (Some vx) T1 -> res_type venv res' T).
      { intros vx res' HE' HR. inversion HR as [? ? ? HvX]; subst.
        assert (HW2: wf_env (expand_env (expand_env env2 (vabs env2 m0 ey rc0) Second) vx m0)
                            (expand_env (expand_env tenv2 (TFun T1 m0 T rc0) Second) T1 m0)).
        { constructor.
          - eapply val_type_any; eauto.
          - constructor.
            + eapply val_type_any; eauto.
            + auto.
            + apply wf_idx; auto.
          - rewrite !get_inv_idx_expand. apply wf_idx; auto. }
        specialize (IHk _ _ _ _ _ _ HE' Hbody HW2).
        inversion IHk as [? ? ? HvR]; subst. constructor. eapply val_type_any; eauto. }
      assert (HY: forall res', teval k venv e2 m0 = Some res' -> res_type venv res' T1).
      { intros res' HE'. eapply IHk; eauto. }
      destruct rc0, n; simpl in Hsub; try discriminate;
        destruct (teval k venv e2 m0) as [[vx|]|] eqn:E2; try discriminate;
        try (pose proof (HY _ eq_refl) as HR; inversion HR; fail);
        eapply HX; eauto.
    + specialize (IHk _ _ _ _ _ _ E1 Hf HW). inversion IHk.
  - injection HE as HE; subst res.
    inversion HT; subst. constructor.
    econstructor; eauto. apply wf_sanitize_env; auto.
Qed.
