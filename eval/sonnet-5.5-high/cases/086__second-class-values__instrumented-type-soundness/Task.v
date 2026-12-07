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

Lemma val_type_any : forall e v t, val_type e v t -> forall e', val_type e' v t.
Proof. intros e v t H e'. destruct H; [apply v_bool | eapply v_abs; eauto]. Qed.

Definition P0 (v : vl) (t : ty) := val_type (Def nil nil 0) v t.

Lemma wf_info : forall vs ts, wf_env vs ts ->
  exists l1 l2 t1 t2 m, vs = Def l1 l2 m /\ ts = Def t1 t2 m /\
    Forall2 P0 l1 t1 /\ Forall2 P0 l2 t2.
Proof.
  intros vs ts H. induction H.
  - exists nil, nil, nil, nil, n. repeat split; constructor.
  - destruct IHwf_env as (l1 & l2 & t1 & t2 & m & -> & -> & F1 & F2).
    pose proof (val_type_any _ _ _ H (Def nil nil 0)) as HP.
    destruct n; simpl.
    + exists (v :: l1), l2, (t :: t1), t2, m. repeat split; auto; constructor; auto.
    + exists l1, (v :: l2), t1, (t :: t2), m. repeat split; auto; constructor; auto.
Qed.

Lemma index_wf : forall l1 t1, Forall2 P0 l1 t1 -> forall i T, index i t1 = Some T ->
  exists v, index i l1 = Some v /\ P0 v T.
Proof.
  intros l1 t1 F. induction F; intros i T HH; simpl in *.
  - discriminate.
  - apply Forall2_length in F. rewrite F.
    destruct (Nat.eqb i (length l')).
    + inversion HH; subst. eauto.
    + eauto.
Qed.

Lemma lookup_wf : forall vs ts, wf_env vs ts -> forall x T, lookup x ts = Some T ->
  exists v, lookup x vs = Some v /\ val_type (Def nil nil 0) v T.
Proof.
  intros vs ts H x T HL. apply wf_info in H.
  destruct H as (l1 & l2 & t1 & t2 & m & -> & -> & F1 & F2).
  destruct x as [c idx]. destruct c; simpl in *.
  - eapply index_wf in HL; eauto.
  - destruct (m <=? idx); [|discriminate]. eapply index_wf in HL; eauto.
Qed.

Lemma wf_resan : forall vs ts, wf_env vs ts -> forall m',
  wf_env (sanitize_any vs m') (sanitize_any ts m').
Proof.
  intros vs ts H. induction H; intros m'.
  - constructor.
  - assert (E1 : forall (X:Type) (e : @env X) x c, sanitize_any (expand_env e x c) m' = expand_env (sanitize_any e m') x c)
      by (intros X e x c; destruct e, c; reflexivity).
    rewrite !E1. constructor.
    + eapply val_type_any; eauto.
    + apply IHwf_env.
    + destruct vs, ts; reflexivity.
Qed.

Lemma wf_san : forall c vs ts, wf_env vs ts ->
  wf_env (sanitize_env c vs) (sanitize_env c ts).
Proof.
  intros c vs ts H. destruct c; [|exact H].
  pose proof (wf_info _ _ H) as (l1 & l2 & t1 & t2 & m & -> & -> & F1 & F2).
  simpl. apply Forall2_length in F2. rewrite <- F2.
  apply (wf_resan _ _ H).
Qed.

Lemma wf_expand : forall vs ts v T c, wf_env vs ts -> val_type (Def nil nil 0) v T ->
  wf_env (expand_env vs v c) (expand_env ts T c).
Proof.
  intros vs ts v T c H HV.
  pose proof (wf_info _ _ H) as (l1 & l2 & t1 & t2 & m & E1 & E2 & F1 & F2).
  constructor; auto.
  - eapply val_type_any; eauto.
  - subst. reflexivity.
Qed.

Lemma res_type_any : forall e r t, res_type e r t -> forall e', res_type e' r t.
Proof. intros e r t H e'. inversion H; subst. constructor. eapply val_type_any; eauto. Qed.

Theorem full_safety : forall k e n tenv venv res T,
  teval k venv e n = Some res -> has_type tenv e n T -> wf_env venv tenv ->
  res_type venv res T.
Proof.
  induction k; intros e n tenv venv res T HE HT HW; [discriminate|].
  simpl in HE. destruct e.
  - inversion HE; subst. inversion HT; subst. constructor. constructor.
  - inversion HE; subst. inversion HT; subst. constructor. constructor.
  - inversion HE; subst. inversion HT; subst.
    pose proof (wf_san n _ _ HW) as HS.
    destruct (lookup_wf _ _ HS _ _ ltac:(eassumption)) as (vv & Hv & Hvt).
    rewrite Hv. constructor. eapply val_type_any; eauto.
  - inversion HT; subst.
    rename H1 into HTf. rename H3 into HTx. rename H6 into Hsub.
    destruct (teval k venv e1 Second) as [r|] eqn:E1; [|discriminate].
    pose proof (IHk _ _ _ _ _ _ E1 HTf HW) as R1.
    inversion R1; subst. rename H into Hvt.
    destruct v as [b|env2 m' ey rc]; [inversion Hvt|].
    inversion Hvt; subst.
    rename H2 into Hw2. rename H9 into Hbody. clear Hvt R1.
    destruct retcl, n.
    all: try (simpl in Hsub; discriminate).
    all: simpl in HE.
    all: destruct (teval k venv e2 m) as [r2|] eqn:E2; [|discriminate].
    all: pose proof (IHk _ _ _ _ _ _ E2 HTx HW) as R2.
    all: inversion R2; subst.
    all: eapply res_type_any; eapply IHk; [exact HE | exact Hbody |].
    all: apply wf_expand; [apply wf_expand; [exact Hw2|] | eapply val_type_any; exact H].
    all: eapply val_type_any with (e := env2); econstructor; eauto.
  - inversion HE; subst. inversion HT; subst. constructor.
    econstructor; [apply wf_san; exact HW|]. assumption.
Qed.
