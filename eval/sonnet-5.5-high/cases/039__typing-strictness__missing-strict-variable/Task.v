From strictness.cbpv Require Import strict_semtyping.
From Stdlib Require Import Psatz.
From Stdlib Require Import FunctionalExtensionality.

Fixpoint toN (n : nat) : fin n -> nat :=
  match n return fin n -> nat with
  | 0 => fun i => False_rec nat i
  | S m => fun i : option (fin m) => match i with None => 0 | Some j => S (toN m j) end
  end.

Lemma toN_inj : forall n (i j : fin n), toN n i = toN n j -> i = j.
Proof.
  induction n; intros i j H.
  - destruct i.
  - destruct i as [i|], j as [j|]; simpl in H; try discriminate; auto.
    f_equal. apply IHn. congruence.
Qed.

Lemma toN_shift : forall p s (i : fin s), toN (p + s) (shift_p p i) = p + toN s i.
Proof.
  induction p; intros; simpl; auto.
Qed.

Lemma toN_cast : forall a b (e : a = b) (i : fin a), toN b (eq_rect a fin i b e) = toN a i.
Proof. intros. destruct e. reflexivity. Qed.

Lemma toN_up : forall s b (H : s <= b) (i : fin s), toN b (up_fin_until b H i) = (b - s) + toN s i.
Proof.
  intros s b H i.
  unfold up_fin_until.
  cbv zeta.
  generalize (le_minus_plus s b H) as E.
  intros E.
  assert (G : forall c (E : b = c) (j : fin c), toN b (eq_rec_r (fun n0 => fin n0) j E) = toN c j).
  { intros c E0 j. destruct E0. reflexivity. }
  rewrite G. apply toN_shift.
Qed.

Lemma down_spec : forall {A} {n} (γ : fin n -> A) m (H : m <= n) (i : fin m),
  down_env_until γ m H i = γ (up_fin_until n H i).
Proof.
  intros A n γ m H i.
  unfold down_env_until, down_env_until', ren_env, up_fin_until.
  cbv zeta.
  generalize (le_minus_plus m n H) as E.
  intros E.
  assert (G : forall c (E : n = c) (γ : fin n -> A) (j : fin c),
    eq_rect_r (fun n0 => fin n0 -> A) γ (eq_sym E) j = γ (eq_rec_r (fun n0 => fin n0) j E)).
  { intros c E0 g j. destruct E0. reflexivity. }
  apply G.
Qed.

(* embedding lemmas *)
Lemma emb_eq : forall s b (H H' : s <= b) (i j : fin s), toN s i = toN s j -> up_fin_until b H i = up_fin_until b H' j.
Proof.
  intros. apply toN_inj. rewrite !toN_up. f_equal. auto.
Qed.

Lemma emb_id : forall n (H : n <= n) (i : fin n), up_fin_until n H i = i.
Proof.
  intros. apply toN_inj. rewrite toN_up. lia.
Qed.

Lemma emb_comp : forall a b n (Ha : a <= b) (Hb : b <= n) (Hab : a <= n) (i : fin a),
  up_fin_until n Hb (up_fin_until b Ha i) = up_fin_until n Hab i.
Proof.
  intros. apply toN_inj. rewrite !toN_up. lia.
Qed.

Lemma emb_S : forall a n (H : a <= n) (H' : a <= S n) (i : fin a),
  up_fin_until (S n) H' i = Some (up_fin_until n H i).
Proof.
  intros. apply toN_inj. rewrite toN_up. cbn [toN]. rewrite toN_up. lia.
Qed.

Lemma down_irrel : forall {A n} (γ : fin n -> A) m (H H' : m <= n), down_env_until γ m H = down_env_until γ m H'.
Proof.
  intros. apply functional_extensionality. intros i. rewrite !down_spec. f_equal.
  apply emb_eq. auto.
Qed.

Lemma down_id : forall {A n} (γ : fin n -> A) (H : n <= n), down_env_until γ n H = γ.
Proof.
  intros. apply functional_extensionality. intros i. rewrite down_spec, emb_id. auto.
Qed.

Lemma down_down : forall {A n} (γ : fin n -> A) b a (Hb : b <= n) (Ha : a <= b) (Hab : a <= n),
  down_env_until (down_env_until γ b Hb) a Ha = down_env_until γ a Hab.
Proof.
  intros. apply functional_extensionality. intros i. rewrite !down_spec.
  f_equal. apply emb_comp.
Qed.

Lemma down_cons : forall {A n} (q : A) (γ : fin n -> A) m (H : m <= n) (H' : m <= S n),
  down_env_until (q .: γ) m H' = down_env_until γ m H.
Proof.
  intros. apply functional_extensionality. intros i. rewrite !down_spec. rewrite emb_S with (H := H). reflexivity.
Qed.

Lemma fin_eqb_SS n (i j : fin n) : @fin_eqb (S n) (Some i) (Some j) = fin_eqb i j.
Proof. destruct (fin_eqb i j) eqn:E; unfold fin_eqb in *; simpl in *; rewrite E; reflexivity. Qed.
Lemma fin_eqb_SN n (j : fin n) : @fin_eqb (S n) (Some j) None = false.
Proof. reflexivity. Qed.
Lemma fin_eqb_NS n (j : fin n) : @fin_eqb (S n) None (Some j) = false.
Proof. reflexivity. Qed.
Lemma fin_eqb_NN n : @fin_eqb (S n) None None = true.
Proof. reflexivity. Qed.

Lemma fin_eqb_spec : forall n (i j : fin n), fin_eqb i j = true <-> i = j.
Proof.
  induction n; intros i j.
  - destruct i.
  - destruct i as [i|], j as [j|].
    + rewrite fin_eqb_SS. rewrite IHn. split; intros H.
      * f_equal. exact H.
      * inversion H. reflexivity.
    + rewrite fin_eqb_SN. split; intros H; [discriminate | inversion H].
    + rewrite fin_eqb_NS. split; intros H; [discriminate | inversion H].
    + rewrite fin_eqb_NN. split; intros; reflexivity.
Qed.

Lemma down_down' : forall {A n} (γ : fin n -> A) b a (Hb : b <= n) (Ha : a <= b),
  down_env_until (down_env_until γ b Hb) a Ha = down_env_until γ a (Nat.le_trans _ _ _ Ha Hb).
Proof. intros. apply down_down. Qed.

Lemma down_cast : forall {A n} (γ : fin n -> A) m m' (H : m <= n) (H' : m' <= n) (e : m = m') (i : fin m),
  down_env_until γ m H i = down_env_until γ m' H' (eq_rect m fin i m' e).
Proof.
  intros. destruct e. simpl. rewrite (down_irrel γ m H H'). reflexivity.
Qed.

Lemma Thunk_eq : forall a b mI (e : a = b) (g1 : attrs a) (g2 : attrs b) ρ M,
  (forall i, g1 i = g2 (eq_rect a fin i b e)) -> Thunk a mI g1 ρ M = Thunk b mI g2 ρ M.
Proof.
  intros. subst. simpl in H. f_equal. apply functional_extensionality. auto.
Qed.

Lemma Closure_eq : forall a b mI (e : a = b) (g1 : attrs a) (g2 : attrs b) ρ M,
  (forall i, g1 i = g2 (eq_rect a fin i b e)) -> Closure a mI g1 ρ M = Closure b mI g2 ρ M.
Proof.
  intros. subst. simpl in H. f_equal. apply functional_extensionality. auto.
Qed.

Lemma down_clos_down : forall k (C : Clos k) a b, down_clos a (down_clos b C) = down_clos (min a b) C.
Proof.
  intros k C. induction C as [ | | mO mI γ ρ M IHρ | W1 IH1 W2 IH2 | W IH | W IH | W IH | mO mI γ ρ M IHρ ]; intros a b; simpl; auto.
  - apply Thunk_eq with (e := ltac:(lia) : min (min mO b) a = min mO (min a b)).
    intros i. rewrite down_down'.
    apply down_cast.
  - rewrite IH1, IH2. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - apply Closure_eq with (e := ltac:(lia) : min (min mO b) a = min mO (min a b)).
    intros i. rewrite down_down'.
    apply down_cast.
Qed.

Lemma eq_down_clos : forall k (C C' : Clos k), eq_up_to_attrs C C' -> forall s, eq_up_to_attrs (down_clos s C) (down_clos s C').
Proof.
  intros k C C' H. induction H; intros s; simpl; try constructor; auto.
Qed.

Lemma eq_env_cons : forall n (W W' : ClosValue) (ρ ρ' : env n),
  eq_up_to_attrs W W' -> eq_env_up_to_attrs ρ ρ' -> eq_env_up_to_attrs (W .: ρ) (W' .: ρ').
Proof.
  intros n W W' ρ ρ' H1 H2 [i|]; simpl; auto.
Qed.

Lemma detV : forall n (γ : attrs n) (ρ : env n) V W, EvalVal γ ρ V W ->
  forall γ' ρ' W', EvalVal γ' ρ' V W' -> eq_env_up_to_attrs ρ ρ' -> eq_up_to_attrs W W'.
Proof.
  intros n γ ρ V W H. induction H; intros γ'' ρ' W' H' E; inversion H'; subst.
  - apply E.
  - constructor.
  - constructor. intros i. apply E.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
Qed.
Ltac inj_nat :=
  repeat match goal with
    | H : existT _ _ _ = existT _ _ _ |- _ =>
      apply Eqdep_dec.inj_pair2_eq_dec in H; [ | apply Nat.eq_dec ]
    end; subst.

Ltac inv H := inversion H; subst; inj_nat.

Lemma detC : forall n (γ : attrs n) (ρ : env n) M T, EvalComp γ ρ M T ->
  forall γ' ρ' T', EvalComp γ' ρ' M T' -> eq_env_up_to_attrs ρ ρ' -> eq_up_to_attrs T T'.
Proof.
  intros n γ ρ M T H.
  induction H; intros γ'' ρ'' T'' H' E; inversion H'; subst.
  - constructor. intros i. apply E.
  - pose proof (IHEvalComp1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
    pose proof (detV _ _ _ _ _ H1 _ ρ'' _ ltac:(eassumption) E) as HW.
    apply eq_down_clos. eapply IHEvalComp2; [eassumption |].
    apply eq_env_cons; [apply eq_down_clos; exact HW | assumption].
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
    apply eq_down_clos. eapply IHEvalComp; [eassumption |].
    apply eq_env_cons; [assumption | apply eq_env_cons; assumption].
  - constructor. eapply detV; eauto.
  - pose proof (IHEvalComp1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
    apply eq_down_clos. eapply IHEvalComp2; [eassumption |].
    apply eq_env_cons; assumption.
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
    apply eq_down_clos. eapply IHEvalComp; [eassumption | assumption].
  - eapply IHEvalComp; [eassumption | assumption].
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
    apply eq_down_clos. eapply IHEvalComp; [eassumption |].
    apply eq_env_cons; assumption.
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
  - pose proof (detV _ _ _ _ _ H _ ρ'' _ ltac:(eassumption) E) as HW. inv HW.
    apply eq_down_clos. eapply IHEvalComp; [eassumption |].
    apply eq_env_cons; assumption.
  - eapply IHEvalComp; eauto.
Qed.

Definition view_pred n : forall k, Ty n k -> Prop :=
  fun k => match k as k0 return Ty n k0 -> Prop with
  | CompFlag => fun B => (exists q A B', B = CAbs q A B') \/ (exists A, B = CF A)
  | ValFlag => fun _ => True end.

Lemma comp_view n (B : CompTy n) : (exists q A B', B = CAbs q A B') \/ (exists A, B = CF A).
Proof.
  change (view_pred n CompFlag B).
  refine (match B as B0 in Ty _ k0 return view_pred n k0 B0 with
    | VUnit => I | VThunk _ _ => I | VProd _ _ => I | VSum _ _ => I
    | CAbs q A B => or_introl (ex_intro _ q (ex_intro _ A (ex_intro _ B eq_refl)))
    | CF A => or_intror (ex_intro _ A eq_refl) end).
Qed.

Lemma nf_down : forall n (B : CompTy n) m (H : m <= n), non_func (down_ty_until B m H) <-> non_func B.
Proof.
  intros n B m H. destruct (comp_view n B) as [(q0&A&B1&->)|(A&->)]; unfold non_func; simpl; split; intros G q' A' B' E; try discriminate E.
  - eapply G. reflexivity.
  - eapply G. reflexivity.
Qed.

Lemma nf_up : forall n q (B : CompTy n), non_func (up_Ty q B) <-> non_func B.
Proof.
  intros n q B. destruct (comp_view n B) as [(q0&A&B1&->)|(A&->)]; unfold non_func; simpl; split; intros G q' A' B' E; try discriminate E.
  - eapply G. reflexivity.
  - eapply G. reflexivity.
Qed.

Lemma down_up : forall n k q (A : Ty n k) (H : n <= S n), down_ty_until (up_Ty q A) n H = A.
Proof.
  intros n k q A. induction A; intros H; simpl; auto.
  - rewrite (down_cons q γ n (Nat.le_refl n) H), down_id, IHA. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Lemma down_ty_id : forall n k (A : Ty n k) (H : n <= n), down_ty_until A n H = A.
Proof.
  intros n k A. induction A; intros H; simpl; auto.
  - rewrite down_id, IHA. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Lemma down_ty_comp : forall n k (A : Ty n k) b a (Hb : b <= n) (Ha : a <= b),
  down_ty_until (down_ty_until A b Hb) a Ha = down_ty_until A a (Nat.le_trans _ _ _ Ha Hb).
Proof.
  intros n k A. induction A; intros b a Hb Ha; simpl; auto.
  - rewrite down_down', IHA. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Lemma Thunk_scope : forall mO n mI (γS : attrs mO) ρ M, mO <= n ->
  down_clos n (Thunk mO mI γS ρ M) = Thunk mO mI γS ρ M.
Proof.
  intros. simpl. apply Thunk_eq with (e := Nat.min_l _ _ H).
  intros i. rewrite down_cast with (m' := mO) (H' := Nat.le_refl mO) (e := Nat.min_l _ _ H). rewrite down_id. reflexivity.
Qed.

Lemma Closure_scope : forall mO n mI (γS : attrs mO) ρ M, mO <= n ->
  down_clos n (Closure mO mI γS ρ M) = Closure mO mI γS ρ M.
Proof.
  intros. simpl. apply Closure_eq with (e := Nat.min_l _ _ H).
  intros i. rewrite down_cast with (m' := mO) (H' := Nat.le_refl mO) (e := Nat.min_l _ _ H). rewrite down_id. reflexivity.
Qed.

Section LR.
Variable m0 : nat.
Variable x : fin m0.

Lemma LR_bound : forall n k (A : Ty n k),
  (forall C, LR_maybe A C m0 x -> down_clos n C = C) /\ (forall C, LR_no A C m0 x -> down_clos n C = C).
Proof.
  intros n k A. induction A.
  - split; intros C H; simpl in H; subst; auto. contradiction.
  - destruct IHA as [IH1 IH2]. split; intros C H; simpl in H; [|contradiction].
    destruct H as (mO&mI&γS&γI&ρ&M&HI&Hn&HL&Hnl&E1&E2&E3&HR). subst. apply Thunk_scope. exact Hn.
  - destruct IHA1 as [IH1 IH1'], IHA2 as [IH2 IH2']. split; intros C H; simpl in H; [|contradiction].
    destruct H as (W1&W2&->&H1&H2). simpl. rewrite IH1, IH2; auto.
  - destruct IHA1 as [IH1 IH1'], IHA2 as [IH2 IH2']. split; intros C H; simpl in H; [|contradiction].
    destruct H as (W&[(->&H1)|(->&H1)]); simpl; [rewrite IH1 | rewrite IH2]; auto.
  - destruct IHA1 as [IH1 IH1'], IHA2 as [IH2 IH2']. split; intros C H; simpl in H.
    + destruct H as (mO&mI&γS&γI&ρ&M&Hn&HI&HL&Hnl&E1&E2&HR). subst. apply Closure_scope. exact Hn.
    + destruct H as (mO&mI&γS&γI&ρ&M&Hn&HI&HL&Hnl&E1&E2&HR). subst. apply Closure_scope. exact Hn.
  - destruct IHA as [IH1 IH2]. split; intros C H; simpl in H; [|contradiction].
    destruct H as (W&->&H1). simpl. rewrite IH1; auto.
Qed.

Lemma dd_le : forall k (C : Clos k) a b, a <= b -> down_clos a (down_clos b C) = down_clos a C.
Proof. intros. rewrite down_clos_down. rewrite Nat.min_l; auto. Qed.

Lemma dd_swap : forall k (C : Clos k) a b, down_clos a (down_clos b C) = down_clos (min b a) C.
Proof. intros. rewrite down_clos_down. rewrite Nat.min_comm. reflexivity. Qed.

Lemma nf_dec : forall n (B : CompTy n), non_func B \/ ~ non_func B.
Proof.
  intros n B. destruct (comp_view n B) as [(q0&A&B1&->)|(A&->)].
  - right. intros G. eapply G. reflexivity.
  - left. intros q A0 B0 E. discriminate E.
Qed.

Lemma LR_no_maybe : forall n k (A : Ty n k) C, LR_no A C m0 x -> LR_maybe A C m0 x.
Proof.
  intros n k A. induction A; intros C H; simpl in H; try contradiction.
  simpl. destruct H as (mO&mI&γS&γI&ρ&M&Hn&HI&HL&Hnl&E1&E2&HR).
  exists mO, mI, γS, γI, ρ, M, Hn, HI, HL, Hnl. repeat split; auto.
  intros W HW. specialize (HR W HW) as [HR1 HR2].
  destruct (nf_dec _ A2) as [Hf|Hf].
  - left. apply HR1. auto.
  - destruct (HR2 Hf) as [H1|(T&H1&H2)]; [left; auto | right; exists T; split; auto].
Qed.

End LR.
Section LR2.
Variable m0 : nat.
Variable x : fin m0.

Lemma TDRD : forall n k (A : Ty n k) m (H : m <= n), m0 <= m ->
  (forall C, LR_maybe A C m0 x -> LR_maybe (down_ty_until A m H) (down_clos m C) m0 x) /\
  (forall C, LR_no A C m0 x -> LR_no (down_ty_until A m H) (down_clos m C) m0 x) /\
  (forall C, LR_maybe (down_ty_until A m H) C m0 x -> LR_maybe A C m0 x) /\
  (forall C, LR_no (down_ty_until A m H) C m0 x -> LR_no A C m0 x).
Proof.
  intros n k A. induction A; intros m H HL.
  - repeat split; intros C HC; simpl in *; try contradiction; subst; auto.
  - destruct (IHA m H HL) as (TDm&TDn&RDm&RDn).
    repeat split.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&HI&Hn&HL'&Hnl&E1&E2&E3&HR). subst C.
      exists (min mO m), mI, (down_env_until γS (min mO m) (min_le mO m)), γI, ρ, M,
        (Nat.le_trans _ _ _ (min_le mO m) HI), (Nat.le_min_r mO m), (proj2 (Nat.min_glb_iff mO m m0) (conj HL' HL)), Hnl.
      refine (conj _ (conj _ (conj eq_refl _))).
      * rewrite <- E1, !down_down'. apply down_irrel.
      * rewrite <- E2, down_down'. apply down_irrel.
      * unfold LRM in HR |- *. destruct HR as [HRs HRn]. split.
        -- intros Hst. destruct (HRs Hst) as [HR1 HR2]. split.
           ++ intros Hnf. apply HR1. exact (proj1 (nf_down _ A m H) Hnf).
           ++ intros Hnf. assert (HN : ~ non_func A) by (intro G; apply Hnf; apply (proj2 (nf_down _ A m H)); exact G).
              destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
              unfold down_comp in *. apply TDn in HT. rewrite dd_swap in HT. exact HT.
        -- intros Hns. destruct (HRn Hns) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
           unfold down_comp in *. apply TDm in HT. rewrite dd_swap in HT. exact HT.
    + intros C HC. simpl in HC. contradiction.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&HI&Hn&HL'&Hnl&E1&E2&E3&HR). subst C.
      exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hn H), HL', Hnl.
      refine (conj _ (conj E2 (conj eq_refl _))).
      * rewrite <- E1, down_down'. apply down_irrel.
      * unfold LRM in HR |- *. destruct HR as [HRs HRn]. split.
        -- intros Hst. destruct (HRs Hst) as [HR1 HR2]. split.
           ++ intros Hnf. apply HR1. exact (proj2 (nf_down _ A m H) Hnf).
           ++ intros Hnf. assert (HN : ~ non_func (down_ty_until A m H)) by (intro G; apply Hnf; apply (proj1 (nf_down _ A m H)); exact G).
              destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
              apply RDn in HT. exact HT.
        -- intros Hns. destruct (HRn Hns) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
           apply RDm in HT. exact HT.
    + intros C HC. simpl in HC. contradiction.
  - destruct (IHA1 m H HL) as (TD1&_&RD1&_). destruct (IHA2 m H HL) as (TD2&_&RD2&_).
    repeat split; intros C HC; simpl in HC |- *; try contradiction.
    + destruct HC as (W1&W2&->&H1&H2). exists (down_clos m W1), (down_clos m W2). auto.
    + destruct HC as (W1&W2&->&H1&H2). exists W1, W2. auto.
  - destruct (IHA1 m H HL) as (TD1&_&RD1&_). destruct (IHA2 m H HL) as (TD2&_&RD2&_).
    repeat split; intros C HC; simpl in HC |- *; try contradiction.
    + destruct HC as (W&[(->&H1)|(->&H1)]); [exists (down_clos m W); left | exists (down_clos m W); right]; auto.
    + destruct HC as (W&[(->&H1)|(->&H1)]); [exists W; left | exists W; right]; auto.
  - destruct (IHA1 m H HL) as (TDA&_&RDA&_). destruct (IHA2 m H HL) as (TDB&TDBn&RDB&RDBn).
    repeat split.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR). subst C.
      exists (min mO m), mI, (down_env_until γS (min mO m) (min_le mO m)), γI, ρ, M,
        (Nat.le_min_r mO m), (Nat.le_trans _ _ _ (min_le mO m) HI), (proj2 (Nat.min_glb_iff mO m m0) (conj HL' HL)), Hnl.
      refine (conj _ (conj eq_refl _)).
      * rewrite <- E1, down_down'. apply down_irrel.
      * intros W' HW'. unfold down_value, down_comp in *.
        assert (HA : LR_maybe A1 W' m0 x) by (apply RDA; exact HW').
        assert (Hb : down_clos m W' = W') by exact (proj1 (LR_bound m0 x m _ (down_ty_until A1 m H)) W' HW').
        assert (Henv : down_clos mO W' = down_clos (min mO m) W').
        { transitivity (down_clos mO (down_clos m W')); [rewrite Hb; reflexivity|]. rewrite dd_swap, Nat.min_comm. reflexivity. }
        specialize (HR W' HA). rewrite Henv in HR.
        destruct HR as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
        apply TDB in HT. rewrite dd_swap in HT. exact HT.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR). subst C.
      exists (min mO m), mI, (down_env_until γS (min mO m) (min_le mO m)), γI, ρ, M,
        (Nat.le_min_r mO m), (Nat.le_trans _ _ _ (min_le mO m) HI), (proj2 (Nat.min_glb_iff mO m m0) (conj HL' HL)), Hnl.
      refine (conj _ (conj eq_refl _)).
      * rewrite <- E1, down_down'. apply down_irrel.
      * intros W' HW'. unfold down_value, down_comp in *.
        assert (HA : LR_maybe A1 W' m0 x) by (apply RDA; exact HW').
        assert (Hb : down_clos m W' = W') by exact (proj1 (LR_bound m0 x m _ (down_ty_until A1 m H)) W' HW').
        assert (Henv : down_clos mO W' = down_clos (min mO m) W').
        { transitivity (down_clos mO (down_clos m W')); [rewrite Hb; reflexivity|]. rewrite dd_swap, Nat.min_comm. reflexivity. }
        specialize (HR W' HA). rewrite Henv in HR. destruct HR as [HR1 HR2]. split.
        -- intros Hnf. apply HR1. exact (proj1 (nf_down _ A2 m H) Hnf).
        -- intros Hnf. assert (HN : ~ non_func A2) by (intro G; apply Hnf; apply (proj2 (nf_down _ A2 m H)); exact G).
           destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
           apply TDBn in HT. rewrite dd_swap in HT. exact HT.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR).
      exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI, HL', Hnl.
      refine (conj _ (conj E2 _)).
      * exact E1.
      * intros W HW. unfold down_value, down_comp in *.
        pose proof (TDA W HW) as HW'.
        specialize (HR _ HW'). rewrite dd_le in HR by exact Hn.
        destruct HR as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
        apply RDB in HT. exact HT.
    + intros C HC. simpl in HC |- *.
      destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR).
      exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI, HL', Hnl.
      refine (conj _ (conj E2 _)).
      * exact E1.
      * intros W HW. unfold down_value, down_comp in *.
        pose proof (TDA W HW) as HW'.
        specialize (HR _ HW'). rewrite dd_le in HR by exact Hn. destruct HR as [HR1 HR2]. split.
        -- intros Hnf. apply HR1. exact (proj2 (nf_down _ A2 m H) Hnf).
        -- intros Hnf. assert (HN : ~ non_func (down_ty_until A2 m H)) by (intro G; apply Hnf; apply (proj1 (nf_down _ A2 m H)); exact G).
           destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
           apply RDBn in HT. exact HT.
  - destruct (IHA m H HL) as (TD1&_&RD1&_).
    repeat split; intros C HC; simpl in HC |- *; try contradiction.
    + destruct HC as (W&->&H1). exists (down_clos m W). auto.
    + destruct HC as (W&->&H1). exists W. auto.
Qed.

Lemma up_thunk : forall n q (γ : attrs n) (B : CompTy n), up_Ty q (VThunk γ B) = VThunk (q .: γ) (up_Ty q B).
Proof. reflexivity. Qed.
Lemma up_unit : forall n q, up_Ty q (@VUnit n) = VUnit.
Proof. reflexivity. Qed.
Lemma up_prod : forall n q (A1 A2 : ValTy n), up_Ty q (VProd A1 A2) = VProd (up_Ty q A1) (up_Ty q A2).
Proof. reflexivity. Qed.
Lemma up_sum : forall n q (A1 A2 : ValTy n), up_Ty q (VSum A1 A2) = VSum (up_Ty q A1) (up_Ty q A2).
Proof. reflexivity. Qed.
Lemma up_abs : forall n q q' (A1 : ValTy n) (A2 : CompTy n), up_Ty q (CAbs q' A1 A2) = CAbs q' (up_Ty q A1) (up_Ty q A2).
Proof. reflexivity. Qed.
Lemma up_cf : forall n q (A : ValTy n), up_Ty q (CF A) = CF (up_Ty q A).
Proof. reflexivity. Qed.

Lemma LR_up : forall n k (A : Ty n k) q, m0 <= n ->
  (forall C, LR_maybe A C m0 x -> LR_maybe (up_Ty q A) C m0 x) /\
  (forall C, LR_no A C m0 x -> LR_no (up_Ty q A) C m0 x).
Proof.
  intros n k A q HL. induction A.
  - rewrite up_unit. split; intros C HC; simpl in *; auto.
  - destruct IHA as [IHm IHn]. rewrite up_thunk. split; intros C HC; simpl in HC |- *; try contradiction.
    destruct HC as (mO&mI&γS&γI&ρ&M&HI&Hn&HL'&Hnl&E1&E2&E3&HR).
    exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hn (Nat.le_succ_diag_r n)), HL', Hnl.
    refine (conj _ (conj E2 (conj E3 _))).
    + rewrite <- E1. apply down_cons.
    + unfold LRM in HR |- *. destruct HR as [HRs HRn]. split.
      * intros Hst. destruct (HRs Hst) as [HR1 HR2]. split.
        -- intros Hnf. apply HR1. exact (proj1 (nf_up _ q A) Hnf).
        -- intros Hnf. assert (HN : ~ non_func A) by (intro G; apply Hnf; apply (proj2 (nf_up _ q A)); exact G).
           destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
           apply IHn. exact HT.
      * intros Hns. destruct (HRn Hns) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
        apply IHm. exact HT.
  - destruct IHA1 as [IH1 _], IHA2 as [IH2 _]. rewrite up_prod. split; intros C HC; simpl in HC |- *; try contradiction.
    destruct HC as (W1&W2&->&H1&H2). exists W1, W2. auto.
  - destruct IHA1 as [IH1 _], IHA2 as [IH2 _]. rewrite up_sum. split; intros C HC; simpl in HC |- *; try contradiction.
    destruct HC as (W&[(->&H1)|(->&H1)]); [exists W; left | exists W; right]; auto.
  - destruct IHA2 as [IHm IHn]. rewrite up_abs.
    assert (Hdn : forall W, LR_maybe (up_Ty q A1) W m0 x -> LR_maybe A1 (down_clos n W) m0 x).
    { intros W HW. destruct (TDRD _ _ (up_Ty q A1) n (Nat.le_succ_diag_r n) HL) as (TD&_).
      apply TD in HW. rewrite down_up in HW. exact HW. }
    split; intros C HC; simpl in HC |- *.
    + destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR).
      exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn (Nat.le_succ_diag_r n)), HI, HL', Hnl.
      refine (conj E1 (conj E2 _)).
      intros W HW. unfold down_value, down_comp in *.
      specialize (HR _ (Hdn W HW)). rewrite dd_le in HR by exact Hn.
      destruct HR as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
      apply IHm. exact HT.
    + destruct HC as (mO&mI&γS&γI&ρ&M&Hn&HI&HL'&Hnl&E1&E2&HR).
      exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn (Nat.le_succ_diag_r n)), HI, HL', Hnl.
      refine (conj E1 (conj E2 _)).
      intros W HW. unfold down_value, down_comp in *.
      specialize (HR _ (Hdn W HW)). rewrite dd_le in HR by exact Hn. destruct HR as [HR1 HR2]. split.
      * intros Hnf. apply HR1. exact (proj1 (nf_up _ q A2) Hnf).
      * intros Hnf. assert (HN : ~ non_func A2) by (intro G; apply Hnf; apply (proj2 (nf_up _ q A2)); exact G).
        destruct (HR2 HN) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
        apply IHn. exact HT.
  - destruct IHA as [IH1 _]. rewrite up_cf. split; intros C HC; simpl in HC |- *; try contradiction.
    destruct HC as (W&->&H1). exists W. auto.
Qed.

End LR2.
Section Fails.
Context {n : nat}.

Lemma FailRet : forall (ρ : env n) V, EvalValFail ρ V -> EvalCompFail ρ (cRet V).
Proof. intros ρ V F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailPair1 : forall (ρ : env n) V1 V2, EvalValFail ρ V1 -> EvalValFail ρ (vPair V1 V2).
Proof. intros ρ V1 V2 F γ W ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailPair2 : forall (ρ : env n) V1 V2, EvalValFail ρ V2 -> EvalValFail ρ (vPair V1 V2).
Proof. intros ρ V1 V2 F γ W ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailInl : forall (ρ : env n) V, EvalValFail ρ V -> EvalValFail ρ (vInl V).
Proof. intros ρ V F γ W ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailInr : forall (ρ : env n) V, EvalValFail ρ V -> EvalValFail ρ (vInr V).
Proof. intros ρ V F γ W ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailLet1 : forall (ρ : env n) M N, EvalCompFail ρ M -> EvalCompFail ρ (cLet M N).
Proof. intros ρ M N F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailLet2 : forall (ρ : env n) γ1 M N W0, EvalComp γ1 ρ M (Return W0) -> EvalCompFail (W0 .: ρ) N -> EvalCompFail ρ (cLet M N).
Proof.
  intros ρ γ1 M N W0 H1 F γ T ρ' E H. inv H.
  pose proof (detC _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
  eapply F; [|eassumption]. apply eq_env_cons; assumption.
Qed.

Lemma FailForce1 : forall (ρ : env n) V, EvalValFail ρ V -> EvalCompFail ρ (cForce V).
Proof. intros ρ V F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailForce2 : forall (ρ : env n) γ1 V mO mI γS (ρ0 : env mI) M0,
  EvalVal γ1 ρ V (Thunk mO mI γS ρ0 M0) -> EvalCompFail ρ0 M0 -> EvalCompFail ρ (cForce V).
Proof.
  intros ρ γ1 V mO mI γS ρ0 M0 H1 F γ T ρ' E H. inv H.
  pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
  eapply F; [|eassumption]. assumption.
Qed.

Lemma FailSeq1 : forall (ρ : env n) V M, EvalValFail ρ V -> EvalCompFail ρ (cSeq V M).
Proof. intros ρ V M F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailSeq2 : forall (ρ : env n) V M, EvalCompFail ρ M -> EvalCompFail ρ (cSeq V M).
Proof. intros ρ V M F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailSplit1 : forall (ρ : env n) V N, EvalValFail ρ V -> EvalCompFail ρ (cSplit V N).
Proof. intros ρ V N F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailSplit2 : forall (ρ : env n) γ1 V N W1 W2, EvalVal γ1 ρ V (Pair W1 W2) ->
  EvalCompFail (W1 .: (W2 .: ρ)) N -> EvalCompFail ρ (cSplit V N).
Proof.
  intros ρ γ1 V N W1 W2 H1 F γ T ρ' E H. inv H.
  pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
  eapply F; [|eassumption]. apply eq_env_cons; [assumption | apply eq_env_cons; assumption].
Qed.

Lemma FailCase1 : forall (ρ : env n) V M1 M2, EvalValFail ρ V -> EvalCompFail ρ (cCase V M1 M2).
Proof. intros ρ V M1 M2 F γ T ρ' E H. inv H; eapply F; eauto. Qed.

Lemma FailCasel : forall (ρ : env n) γ1 V M1 M2 W, EvalVal γ1 ρ V (Inl W) ->
  EvalCompFail (W .: ρ) M1 -> EvalCompFail ρ (cCase V M1 M2).
Proof.
  intros ρ γ1 V M1 M2 W H1 F γ T ρ' E H. inv H.
  - pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
    eapply F; [|eassumption]. apply eq_env_cons; assumption.
  - pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
Qed.

Lemma FailCaser : forall (ρ : env n) γ1 V M1 M2 W, EvalVal γ1 ρ V (Inr W) ->
  EvalCompFail (W .: ρ) M2 -> EvalCompFail ρ (cCase V M1 M2).
Proof.
  intros ρ γ1 V M1 M2 W H1 F γ T ρ' E H. inv H.
  - pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
  - pose proof (detV _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
    eapply F; [|eassumption]. apply eq_env_cons; assumption.
Qed.

Lemma FailApp1 : forall (ρ : env n) M V, EvalCompFail ρ M -> EvalCompFail ρ (cApp M V).
Proof. intros ρ M V F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailApp2 : forall (ρ : env n) M V, EvalValFail ρ V -> EvalCompFail ρ (cApp M V).
Proof. intros ρ M V F γ T ρ' E H. inv H. eapply F; eauto. Qed.

Lemma FailApp3 : forall (ρ : env n) γ1 γ2 M V mO mI γS (ρ0 : env mI) M0 W,
  EvalComp γ1 ρ M (Closure mO mI γS ρ0 M0) -> EvalVal γ2 ρ V W ->
  EvalCompFail ((down_value mO W) .: ρ0) M0 -> EvalCompFail ρ (cApp M V).
Proof.
  intros ρ γ1 γ2 M V mO mI γS ρ0 M0 W H1 H2 F γ T ρ' E H. inv H.
  pose proof (detC _ _ _ _ _ H1 _ _ _ ltac:(eassumption) E) as HE. inv HE.
  pose proof (detV _ _ _ _ _ H2 _ _ _ ltac:(eassumption) E) as HW.
  eapply F; [|eassumption]. apply eq_env_cons; [apply eq_down_clos; exact HW | assumption].
Qed.

Lemma FailSub : forall (ρ : env n) M, EvalCompFail ρ M -> EvalCompFail ρ (cSub M).
Proof. intros ρ M F γ T ρ' E H. inv H. eapply F; eauto. Qed.

End Fails.
Lemma add_strict : forall a b, a C+ b = Strict <-> a = Strict \/ b = Strict.
Proof.
  intros a b. destruct a, b; simpl; split; intros H; try discriminate; try (destruct H; discriminate); auto.
Qed.

Definition isAbsent {k} (C : Clos k) : Prop := match C with Absent => True | _ => False end.

Lemma LR_nonabsent : forall n k (A : Ty n k) m0 (x : fin m0) C, LR_maybe A C m0 x -> ~ isAbsent C.
Proof.
  intros n k A m0 x. induction A; intros C H; simpl in H; try contradiction.
  - subst. simpl. auto.
  - destruct H as (mO&mI&γS&γI&ρ&M&HI&Hn&HL&Hnl&E1&E2&->&HR). simpl. auto.
  - destruct H as (W1&W2&->&_). simpl. auto.
  - destruct H as (W&[(->&_)|(->&_)]); simpl; auto.
  - destruct H as (mO&mI&γS&γI&ρ&M&Hn&HI&HL&Hnl&E1&->&HR). simpl. auto.
  - destruct H as (W&->&_). simpl. auto.
Qed.

Lemma LR_val_nonabsent : forall n (A : ValTy n) m0 (x : fin m0) C, LR_maybe A C m0 x -> C <> Absent.
Proof.
  intros n A m0 x C H E. subst. exact (LR_nonabsent _ _ A m0 x Absent H I).
Qed.

Section FT.
Variable m0 : nat.
Variable x : fin m0.

Definition Str {n} (Hn : m0 <= n) (γ : attrs n) : Prop := down_env_until γ m0 Hn x = Strict.

Definition SV {n} (Hn : m0 <= n) (γ : attrs n) (ρ : env n) (V : Val n) (A : ValTy n) : Prop :=
  (Str Hn γ -> EvalValFail ρ V) /\
  (~ Str Hn γ -> EvalValFail ρ V \/ exists W, EvalVal γ ρ V W /\ LR_maybe A W m0 x).

Definition SC {n} (Hn : m0 <= n) (γ : attrs n) (ρ : env n) (M : Comp n) (B : CompTy n) : Prop :=
  (Str Hn γ -> (non_func B -> EvalCompFail ρ M) /\
     (~ non_func B -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_no B T m0 x)) /\
  (~ Str Hn γ -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_maybe B T m0 x).

Definition Inv {n} (Hn : m0 <= n) (ρ : env n) (Γ : context n) : Prop :=
  ρ (up_fin_until n Hn x) = Absent /\
  forall j, j <> up_fin_until n Hn x -> LR_maybe (Γ j) (ρ j) m0 x.

Lemma Str_add : forall n (Hn : m0 <= n) (γ1 γ2 : attrs n), Str Hn (γ1 γ+ γ2) <-> Str Hn γ1 \/ Str Hn γ2.
Proof.
  intros. unfold Str, attr_vector_add. rewrite !down_spec. apply add_strict.
Qed.

Lemma Str_lazy : forall n (Hn : m0 <= n), ~ Str Hn (@lazyvector n).
Proof.
  intros. unfold Str. rewrite down_spec. unfold lazyvector. discriminate.
Qed.

Lemma Str_cons : forall n (Hn : m0 <= n) (Hn' : m0 <= S n) q (γ : attrs n), Str Hn' (q .: γ) <-> Str Hn γ.
Proof.
  intros. unfold Str. rewrite down_cons with (H := Hn). tauto.
Qed.

Lemma Str_var : forall n (Hn : m0 <= n) (j : fin n), Str Hn (lazyvector <- Strict @ j) <-> j = up_fin_until n Hn x.
Proof.
  intros. unfold Str. rewrite down_spec. unfold env_set.
  destruct (fin_eqb j (up_fin_until n Hn x)) eqn:E.
  - apply fin_eqb_spec in E. split; auto.
  - split; [intros; discriminate | intros E'; apply fin_eqb_spec in E'; congruence].
Qed.

Lemma Str_sub : forall n (Hn : m0 <= n) (γ γ' : attrs n), γ γ<= γ' -> Str Hn γ -> Str Hn γ'.
Proof.
  intros n Hn γ γ' Hle Hs. unfold Str in *. rewrite down_spec in *. specialize (Hle (up_fin_until n Hn x)).
  rewrite Hs in Hle. destruct (γ' (up_fin_until n Hn x)); simpl in Hle; auto; contradiction.
Qed.

Lemma Inv_ext : forall n (Hn : m0 <= n) (Hn' : m0 <= S n) (ρ : env n) Γ A W,
  Inv Hn ρ Γ -> LR_maybe A W m0 x -> Inv Hn' (W .: ρ) (ctx_insert A Γ).
Proof.
  intros n Hn Hn' ρ Γ A W [H1 H2] HW. unfold Inv. rewrite emb_S with (H := Hn). split.
  - simpl. exact H1.
  - intros [j|] Hj; simpl.
    + apply (proj1 (LR_up m0 x n _ (Γ j) Lazy Hn)). apply H2. intros E. apply Hj. rewrite E. reflexivity.
    + apply (proj1 (LR_up m0 x n _ A Lazy Hn)). exact HW.
Qed.

Lemma SC_to_LRM : forall n (Hn : m0 <= n) (γ : attrs n) (ρ : env n) M (B : CompTy n),
  SC Hn γ ρ M B -> LRM B LR_maybe LR_no n γ n m0 x Hn ρ M.
Proof.
  intros n Hn γ ρ M B [S1 S2]. unfold LRM. unfold Str in *. split.
  - intros Hs. destruct (S1 Hs) as [A1 A2]. split; [exact A1|].
    intros Hnf. destruct (A2 Hnf) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
    unfold down_comp. rewrite (proj2 (LR_bound m0 x n _ B) T HT). exact HT.
  - intros Hns. destruct (S2 Hns) as [F|(T&Ev&HT)]; [left; exact F | right; exists T; split; [exact Ev|]].
    unfold down_comp. rewrite (proj1 (LR_bound m0 x n _ B) T HT). exact HT.
Qed.

Lemma case_var : forall n (γ : attrs n) (Γ : context n) i A, A = Γ i -> γ = (lazyvector <- Strict @ i) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ (vVar i) A.
Proof.
  intros n γ Γ i A e e0 Hn ρ [Habs Hok]. subst A γ. unfold SV. split.
  - intros HS. apply Str_var in HS. subst i. intros γ0 W ρ' E H. inv H.
    pose proof (E (up_fin_until n Hn x)) as E1. rewrite Habs in E1. inversion E1.
    apply Eqdep_dec.inj_pair2_eq_dec in H0; [|decide equality]. apply H3. symmetry. exact H0.
  - intros HS. right. assert (Hj : i <> up_fin_until n Hn x) by (intros E; apply HS; apply Str_var; exact E).
    exists (ρ i). split; [|apply Hok; exact Hj].
    apply E_Var; [reflexivity | reflexivity | exact (LR_val_nonabsent _ _ m0 x _ (Hok i Hj))].
Qed.

Lemma case_unit : forall n (γ : attrs n) Γ, γ = lazyvector -> forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ vUnit VUnit.
Proof.
  intros n γ Γ e Hn ρ HI. subst γ. split.
  - intros HS. exfalso. exact (Str_lazy _ Hn HS).
  - intros _. right. exists Unit. split; [apply E_Unit; reflexivity | simpl; reflexivity].
Qed.

Lemma case_thunk : forall n (γ γ' : attrs n) Γ M B,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ' ρ M B) -> γ = lazyvector ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ (vThunk M) (VThunk γ' B).
Proof.
  intros n γ γ' Γ M B IH e Hn ρ HI. subst γ. split.
  - intros HS. exfalso. exact (Str_lazy _ Hn HS).
  - intros _. right. exists (Thunk n n γ' ρ M). split; [apply E_Thunk; reflexivity |].
    simpl. exists n, n, γ', γ', ρ, M, (Nat.le_refl n), (Nat.le_refl n), Hn, Hn.
    refine (conj (down_id _ _) (conj (down_id _ _) (conj eq_refl _))).
    exact (SC_to_LRM _ _ _ _ _ _ (IH Hn ρ HI)).
Qed.

Lemma case_pair : forall n (γ γ1 γ2 : attrs n) Γ V1 V2 A1 A2,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ1 ρ V1 A1) ->
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ2 ρ V2 A2) -> γ = γ1 γ+ γ2 ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ (vPair V1 V2) (VProd A1 A2).
Proof.
  intros n γ γ1 γ2 Γ V1 V2 A1 A2 IH1 IH2 e Hn ρ HI. subst γ. split.
  - intros HS. apply Str_add in HS. destruct HS as [HS|HS].
    + apply FailPair1. exact (proj1 (IH1 Hn ρ HI) HS).
    + apply FailPair2. exact (proj1 (IH2 Hn ρ HI) HS).
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F1|(W1&E1&L1)]; [left; apply FailPair1; exact F1|].
    destruct (proj2 (IH2 Hn ρ HI) N2) as [F2|(W2&E2&L2)]; [left; apply FailPair2; exact F2|].
    right. exists (Pair W1 W2). split; [eapply E_VPair; [exact E1 | exact E2 | reflexivity] | simpl; exists W1, W2; auto].
Qed.

Lemma case_inl : forall n (γ : attrs n) Γ V A1 A2,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ V A1) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ (vInl V) (VSum A1 A2).
Proof.
  intros n γ Γ V A1 A2 IH Hn ρ HI. split.
  - intros HS. apply FailInl. exact (proj1 (IH Hn ρ HI) HS).
  - intros HNS. destruct (proj2 (IH Hn ρ HI) HNS) as [F|(W&E1&L1)]; [left; apply FailInl; exact F|].
    right. exists (Inl W). split; [apply E_Inl; exact E1 | simpl; exists W; left; auto].
Qed.

Lemma case_inr : forall n (γ : attrs n) Γ V A1 A2,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ V A2) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ (vInr V) (VSum A1 A2).
Proof.
  intros n γ Γ V A1 A2 IH Hn ρ HI. split.
  - intros HS. apply FailInr. exact (proj1 (IH Hn ρ HI) HS).
  - intros HNS. destruct (proj2 (IH Hn ρ HI) HNS) as [F|(W&E1&L1)]; [left; apply FailInr; exact F|].
    right. exists (Inr W). split; [apply E_Inr; exact E1 | simpl; exists W; right; auto].
Qed.

Lemma fsp : forall n (γ : attrs n) ρ M (B : CompTy n), EvalCompFail ρ M ->
  (non_func B -> EvalCompFail ρ M) /\
  (~ non_func B -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_no B T m0 x).
Proof. intros. split; intros; auto. Qed.

Lemma Str_dec : forall n (Hn : m0 <= n) (γ : attrs n), Str Hn γ \/ ~ Str Hn γ.
Proof.
  intros. unfold Str. destruct (down_env_until γ m0 Hn x); [right | left | right]; auto; discriminate.
Qed.

Lemma nf_CF : forall n (A : ValTy n), non_func (CF A).
Proof. intros n A q A0 B0 E. discriminate E. Qed.

Lemma nf_abs : forall n q (A : ValTy n) (B : CompTy n), ~ non_func (CAbs q A B).
Proof. intros n q A B G. exact (G q A B eq_refl). Qed.

Lemma case_ret : forall n (γ : attrs n) Γ V A,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ ρ V A) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cRet V) (CF A).
Proof.
  intros n γ Γ V A IH Hn ρ HI. split.
  - intros HS. split.
    + intros _. apply FailRet. exact (proj1 (IH Hn ρ HI) HS).
    + intros Hnf. exfalso. exact (Hnf (nf_CF _ A)).
  - intros HNS. destruct (proj2 (IH Hn ρ HI) HNS) as [F|(W&E&L)]; [left; apply FailRet; exact F|].
    right. exists (Return W). split; [apply E_Ret; exact E | simpl; exists W; auto].
Qed.

Lemma case_let : forall n (γ γ1 γ2 : attrs n) Γ q M M' A B B',
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ1 ρ M (CF A)) ->
  (forall (Hn' : m0 <= S n) ρ', Inv Hn' ρ' (ctx_insert A Γ) -> SC Hn' (q .: γ2) ρ' M' B') ->
  γ = γ1 γ+ γ2 -> B = down_compTy_until B' n (Nat.le_succ_diag_r n) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cLet M M') B.
Proof.
  intros n γ γ1 γ2 Γ q M M' A B B' IH1 IH2 e e0 Hn ρ HI. subst γ B.
  set (Hn' := Nat.le_trans _ _ _ Hn (Nat.le_succ_diag_r n)).
  destruct (TDRD m0 x _ _ B' n (Nat.le_succ_diag_r n) Hn) as (TDm&TDn&_&_).
  unfold down_compTy_until.
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ1) as [s1|s1].
    + pose proof (proj1 (proj1 (IH1 Hn ρ HI) s1) (nf_CF _ A)) as F.
      apply fsp; apply FailLet1; exact F.
    + assert (s2 : Str Hn γ2) by tauto.
      destruct (proj2 (IH1 Hn ρ HI) s1) as [F|(T1&E1&L1)]; [apply fsp; apply FailLet1; exact F|].
      simpl in L1. destruct L1 as (W0&->&LW0).
      pose proof (IH2 Hn' (W0 .: ρ) (Inv_ext _ Hn Hn' ρ Γ A W0 HI LW0)) as S2.
      destruct (proj1 S2 (proj2 (Str_cons _ Hn Hn' q γ2) s2)) as [N1 N2].
      split.
      * intros Hnf. eapply FailLet2; [exact E1|]. apply N1. exact (proj1 (nf_down _ B' n _) Hnf).
      * intros Hnf. assert (HN : ~ non_func B') by (intro G; apply Hnf; apply (proj2 (nf_down _ B' n _)); exact G).
        destruct (N2 HN) as [F|(T'&E2&L2)]; [left; eapply FailLet2; [exact E1| exact F]|].
        right. exists (down_comp n T'). split.
        -- eapply E_LetRet; [exact E1 | exact E2 | reflexivity | reflexivity].
        -- apply TDn. exact L2.
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F|(T1&E1&L1)]; [left; apply FailLet1; exact F|].
    simpl in L1. destruct L1 as (W0&->&LW0).
    pose proof (IH2 Hn' (W0 .: ρ) (Inv_ext _ Hn Hn' ρ Γ A W0 HI LW0)) as S2.
    destruct (proj2 S2 (fun h => N2 (proj1 (Str_cons _ Hn Hn' q γ2) h))) as [F|(T'&E2&L2)];
      [left; eapply FailLet2; [exact E1| exact F]|].
    right. exists (down_comp n T'). split.
    + eapply E_LetRet; [exact E1 | exact E2 | reflexivity | reflexivity].
    + apply TDm. exact L2.
Qed.

Lemma case_force : forall n (γ γ1 γ2 : attrs n) Γ V B,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ1 ρ V (VThunk γ2 B)) ->
  γ = γ1 γ+ γ2 ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cForce V) B.
Proof.
  intros n γ γ1 γ2 Γ V B IH e Hn ρ HI. subst γ.
  assert (Htr : forall mO mI (γS : attrs mO) (γI : attrs mI) (Hn0 : mO <= n) (HI0 : mO <= mI) (HL0 : m0 <= mO) (Hnl : m0 <= mI),
    down_env_until γ2 mO Hn0 = γS -> down_env_until γI mO HI0 = γS ->
    down_env_until γI m0 Hnl x = down_env_until γ2 m0 Hn x).
  { intros mO mI γS γI Hn0 HI0 HL0 Hnl E1 E2.
    rewrite (down_irrel γI m0 Hnl (Nat.le_trans _ _ _ HL0 HI0)).
    rewrite (down_irrel γ2 m0 Hn (Nat.le_trans _ _ _ HL0 Hn0)).
    rewrite <- (down_down' γI mO m0 HI0 HL0), <- (down_down' γ2 mO m0 Hn0 HL0), E1, E2. reflexivity. }
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ1) as [s1|s1].
    + pose proof (proj1 (IH Hn ρ HI) s1) as F. apply fsp; apply FailForce1; exact F.
    + assert (s2 : Str Hn γ2) by tauto.
      destruct (proj2 (IH Hn ρ HI) s1) as [F|(C&EV&LC)]; [apply fsp; apply FailForce1; exact F|].
      simpl in LC. destruct LC as (mO&mI&γS&γI&ρ0&M0&HI0&Hn0&HL0&Hnl&E1&E2&->&HR).
      unfold LRM in HR. destruct HR as [HRs HRn].
      assert (Hs : down_env_until γI m0 Hnl x = Strict) by (rewrite (Htr _ _ _ _ Hn0 HI0 HL0 Hnl E1 E2); exact s2).
      destruct (HRs Hs) as [HR1 HR2]. split.
      * intros Hnf. eapply FailForce2; [exact EV|]. apply HR1. exact Hnf.
      * intros Hnf. destruct (HR2 Hnf) as [F|(T'&ET&LT)]; [left; eapply FailForce2; [exact EV | exact F]|].
        right. exists (down_comp mO T'). split; [|exact LT].
        eapply E_Force with (γ2'' := γ2) (γ2' := γI) (Hn := Hn0) (HInner := HI0); [exact EV | exact ET | exact E2 | exact E1 | reflexivity | reflexivity].
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH Hn ρ HI) N1) as [F|(C&EV&LC)]; [left; apply FailForce1; exact F|].
    simpl in LC. destruct LC as (mO&mI&γS&γI&ρ0&M0&HI0&Hn0&HL0&Hnl&E1&E2&->&HR).
    unfold LRM in HR. destruct HR as [HRs HRn].
    assert (Hs : down_env_until γI m0 Hnl x <> Strict) by (rewrite (Htr _ _ _ _ Hn0 HI0 HL0 Hnl E1 E2); exact N2).
    destruct (HRn Hs) as [F|(T'&ET&LT)]; [left; eapply FailForce2; [exact EV | exact F]|].
    right. exists (down_comp mO T'). split; [|exact LT].
    eapply E_Force with (γ2'' := γ2) (γ2' := γI) (Hn := Hn0) (HInner := HI0); [exact EV | exact ET | exact E2 | exact E1 | reflexivity | reflexivity].
Qed.

Lemma case_seq : forall n (γ γ1 γ2 : attrs n) Γ V M B,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ1 ρ V VUnit) ->
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ2 ρ M B) ->
  γ = γ1 γ+ γ2 ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cSeq V M) B.
Proof.
  intros n γ γ1 γ2 Γ V M B IH1 IH2 e Hn ρ HI. subst γ.
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ1) as [s1|s1].
    + pose proof (proj1 (IH1 Hn ρ HI) s1) as F. apply fsp; apply FailSeq1; exact F.
    + assert (s2 : Str Hn γ2) by tauto.
      destruct (proj2 (IH1 Hn ρ HI) s1) as [F|(W&EV&LW)]; [apply fsp; apply FailSeq1; exact F|].
      simpl in LW. subst W.
      destruct (proj1 (IH2 Hn ρ HI) s2) as [N1 N2]. split.
      * intros Hnf. apply FailSeq2. exact (N1 Hnf).
      * intros Hnf. destruct (N2 Hnf) as [F|(T&ET&LT)]; [left; apply FailSeq2; exact F|].
        right. exists T. split; [|exact LT]. eapply E_Seq; [exact EV | exact ET | reflexivity].
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F|(W&EV&LW)]; [left; apply FailSeq1; exact F|].
    simpl in LW. subst W.
    destruct (proj2 (IH2 Hn ρ HI) N2) as [F|(T&ET&LT)]; [left; apply FailSeq2; exact F|].
    right. exists T. split; [|exact LT]. eapply E_Seq; [exact EV | exact ET | reflexivity].
Qed.

Lemma case_split : forall n (γ γ1 γ2 : attrs n) Γ q1 q2 V M A1 A2 B B',
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ1 ρ V (VProd A1 A2)) ->
  (forall (Hn' : m0 <= S (S n)) ρ', Inv Hn' ρ' (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ)) -> SC Hn' (q1 .: (q2 .: γ2)) ρ' M B') ->
  γ = γ1 γ+ γ2 -> B = down_compTy_until B' n (le_succ_succ_diag_r n) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cSplit V M) B.
Proof.
  intros n γ γ1 γ2 Γ q1 q2 V M A1 A2 B B' IH1 IH2 e e0 Hn ρ HI. subst γ B.
  assert (Hn1 : m0 <= S n) by (apply Nat.le_trans with n; [exact Hn | apply Nat.le_succ_diag_r]).
  assert (Hn2 : m0 <= S (S n)) by (apply Nat.le_trans with (S n); [exact Hn1 | apply Nat.le_succ_diag_r]).
  destruct (TDRD m0 x _ _ B' n (le_succ_succ_diag_r n) Hn) as (TDm&TDn&_&_).
  assert (Hext : forall W1 W2, LR_maybe A1 W1 m0 x -> LR_maybe A2 W2 m0 x ->
    Inv Hn2 (W1 .: (W2 .: ρ)) (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ))).
  { intros W1 W2 L1 L2. apply Inv_ext with (Hn := Hn1).
    - apply Inv_ext with (Hn := Hn); auto.
    - exact (proj1 (LR_up m0 x n _ A1 Lazy Hn) _ L1). }
  assert (Hs : forall γ0, Str Hn2 (q1 .: (q2 .: γ0)) <-> Str Hn γ0).
  { intros γ0. rewrite (Str_cons _ Hn1 Hn2 q1 (q2 .: γ0)). apply Str_cons. }
  unfold down_compTy_until.
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ1) as [s1|s1].
    + pose proof (proj1 (IH1 Hn ρ HI) s1) as F. apply fsp; apply FailSplit1; exact F.
    + assert (s2 : Str Hn γ2) by tauto.
      destruct (proj2 (IH1 Hn ρ HI) s1) as [F|(C&EV&LC)]; [apply fsp; apply FailSplit1; exact F|].
      simpl in LC. destruct LC as (W1&W2&->&L1&L2).
      pose proof (IH2 Hn2 (W1 .: (W2 .: ρ)) (Hext W1 W2 L1 L2)) as S2.
      destruct (proj1 S2 (proj2 (Hs γ2) s2)) as [N1 N2].
      split.
      * intros Hnf. eapply FailSplit2; [exact EV|]. apply N1. exact (proj1 (nf_down _ B' n _) Hnf).
      * intros Hnf. assert (HN : ~ non_func B') by (intro G; apply Hnf; apply (proj2 (nf_down _ B' n _)); exact G).
        destruct (N2 HN) as [F|(T'&E2&L2')]; [left; eapply FailSplit2; [exact EV| exact F]|].
        right. exists (down_comp n T'). split.
        -- eapply E_Split; [exact EV | exact E2 | reflexivity | reflexivity].
        -- apply TDn. exact L2'.
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F|(C&EV&LC)]; [left; apply FailSplit1; exact F|].
    simpl in LC. destruct LC as (W1&W2&->&L1&L2).
    pose proof (IH2 Hn2 (W1 .: (W2 .: ρ)) (Hext W1 W2 L1 L2)) as S2.
    destruct (proj2 S2 (fun h => N2 (proj1 (Hs γ2) h))) as [F|(T'&E2&L2')];
      [left; eapply FailSplit2; [exact EV| exact F]|].
    right. exists (down_comp n T'). split.
    + eapply E_Split; [exact EV | exact E2 | reflexivity | reflexivity].
    + apply TDm. exact L2'.
Qed.

Lemma case_case : forall n (γ γ1 γ2 : attrs n) Γ q1 q2 V M1 M2 A1 A2 B B1 B2,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ1 ρ V (VSum A1 A2)) ->
  (forall (Hn' : m0 <= S n) ρ', Inv Hn' ρ' (ctx_insert A1 Γ) -> SC Hn' (q1 .: γ2) ρ' M1 B1) ->
  (forall (Hn' : m0 <= S n) ρ', Inv Hn' ρ' (ctx_insert A2 Γ) -> SC Hn' (q2 .: γ2) ρ' M2 B2) ->
  γ = γ1 γ+ γ2 -> B = down_compTy_until B1 n (Nat.le_succ_diag_r n) ->
  B = down_compTy_until B2 n (Nat.le_succ_diag_r n) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cCase V M1 M2) B.
Proof.
  intros n γ γ1 γ2 Γ q1 q2 V M1 M2 A1 A2 B B1 B2 IH1 IH2 IH3 e e0 e1 Hn ρ HI. subst γ.
  assert (Hn1 : m0 <= S n) by (apply Nat.le_trans with n; [exact Hn | apply Nat.le_succ_diag_r]).
  destruct (TDRD m0 x _ _ B1 n (Nat.le_succ_diag_r n) Hn) as (TD1m&TD1n&_&_).
  destruct (TDRD m0 x _ _ B2 n (Nat.le_succ_diag_r n) Hn) as (TD2m&TD2n&_&_).
  unfold down_compTy_until in *.
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ1) as [s1|s1].
    + pose proof (proj1 (IH1 Hn ρ HI) s1) as F. apply fsp; apply FailCase1; exact F.
    + assert (s2 : Str Hn γ2) by tauto.
      destruct (proj2 (IH1 Hn ρ HI) s1) as [F|(C&EV&LC)]; [apply fsp; apply FailCase1; exact F|].
      simpl in LC. destruct LC as (W&[(->&LW)|(->&LW)]).
      * pose proof (IH2 Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A1 W HI LW)) as S2.
        destruct (proj1 S2 (proj2 (Str_cons _ Hn Hn1 q1 γ2) s2)) as [N1 N2].
        subst B. split.
        -- intros Hnf. eapply FailCasel; [exact EV|]. apply N1. exact (proj1 (nf_down _ B1 n _) Hnf).
        -- intros Hnf. assert (HN : ~ non_func B1) by (intro G; apply Hnf; apply (proj2 (nf_down _ B1 n _)); exact G).
           destruct (N2 HN) as [F|(T'&E2&L2')]; [left; eapply FailCasel; [exact EV| exact F]|].
           right. exists (down_comp n T'). split.
           ++ eapply E_Casel; [exact EV | exact E2 | reflexivity | reflexivity].
           ++ apply TD1n. exact L2'.
      * pose proof (IH3 Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A2 W HI LW)) as S2.
        destruct (proj1 S2 (proj2 (Str_cons _ Hn Hn1 q2 γ2) s2)) as [N1 N2].
        rewrite e1 in *. split.
        -- intros Hnf. eapply FailCaser; [exact EV|]. apply N1. exact (proj1 (nf_down _ B2 n _) Hnf).
        -- intros Hnf. assert (HN : ~ non_func B2) by (intro G; apply Hnf; apply (proj2 (nf_down _ B2 n _)); exact G).
           destruct (N2 HN) as [F|(T'&E2&L2')]; [left; eapply FailCaser; [exact EV| exact F]|].
           right. exists (down_comp n T'). split.
           ++ eapply E_Caser; [exact EV | exact E2 | reflexivity | reflexivity].
           ++ apply TD2n. exact L2'.
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F|(C&EV&LC)]; [left; apply FailCase1; exact F|].
    simpl in LC. destruct LC as (W&[(->&LW)|(->&LW)]).
    + pose proof (IH2 Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A1 W HI LW)) as S2.
      destruct (proj2 S2 (fun h => N2 (proj1 (Str_cons _ Hn Hn1 q1 γ2) h))) as [F|(T'&E2&L2')];
        [left; eapply FailCasel; [exact EV| exact F]|].
      right. exists (down_comp n T'). split.
      * eapply E_Casel; [exact EV | exact E2 | reflexivity | reflexivity].
      * subst B. apply TD1m. exact L2'.
    + pose proof (IH3 Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A2 W HI LW)) as S2.
      destruct (proj2 S2 (fun h => N2 (proj1 (Str_cons _ Hn Hn1 q2 γ2) h))) as [F|(T'&E2&L2')];
        [left; eapply FailCaser; [exact EV| exact F]|].
      right. exists (down_comp n T'). split.
      * eapply E_Caser; [exact EV | exact E2 | reflexivity | reflexivity].
      * rewrite e1. apply TD2m. exact L2'.
Qed.

Lemma case_abs : forall n (γ : attrs n) Γ q M A B B',
  (forall (Hn' : m0 <= S n) ρ', Inv Hn' ρ' (ctx_insert A Γ) -> SC Hn' (q .: γ) ρ' M B') ->
  B = down_compTy_until B' n (Nat.le_succ_diag_r n) ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cAbs M) (CAbs q A B).
Proof.
  intros n γ Γ q M A B B' IH e0 Hn ρ HI. subst B.
  assert (Hn1 : m0 <= S n) by (apply Nat.le_trans with n; [exact Hn | apply Nat.le_succ_diag_r]).
  destruct (TDRD m0 x _ _ B' n (Nat.le_succ_diag_r n) Hn) as (TDm&TDn&_&_).
  unfold down_compTy_until in *.
  split.
  - intros HS. split.
    + intros Hnf. exfalso. exact (nf_abs _ _ _ _ Hnf).
    + intros _. right. exists (Closure n n γ ρ M). split; [apply E_Abs|].
      simpl. exists n, n, γ, γ, ρ, M, (Nat.le_refl n), (Nat.le_refl n), Hn, Hn.
      refine (conj (down_id _ _) (conj eq_refl _)).
      intros W HW. unfold down_value, down_comp.
      rewrite (proj1 (LR_bound m0 x n _ A) W HW).
      destruct (proj1 (IH Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A W HI HW)) (proj2 (Str_cons _ Hn Hn1 q γ) HS)) as [N1 N2].
      split.
      * intros Hnf. apply N1. exact (proj1 (nf_down _ B' n _) Hnf).
      * intros Hnf. assert (HN : ~ non_func B') by (intro G; apply Hnf; apply (proj2 (nf_down _ B' n _)); exact G).
        destruct (N2 HN) as [F|(T'&E2&L2')]; [left; exact F|].
        right. exists T'. split; [exact E2|]. apply TDn. exact L2'.
  - intros HNS. right. exists (Closure n n γ ρ M). split; [apply E_Abs|].
    simpl. exists n, n, γ, γ, ρ, M, (Nat.le_refl n), (Nat.le_refl n), Hn, Hn.
    refine (conj (down_id _ _) (conj eq_refl _)).
    intros W HW. unfold down_value, down_comp.
    rewrite (proj1 (LR_bound m0 x n _ A) W HW).
    destruct (proj2 (IH Hn1 (W .: ρ) (Inv_ext _ Hn Hn1 ρ Γ A W HI HW)) (fun h => HNS (proj1 (Str_cons _ Hn Hn1 q γ) h))) as [F|(T'&E2&L2')];
      [left; exact F|].
    right. exists T'. split; [exact E2|]. apply TDm. exact L2'.
Qed.

Lemma case_app : forall n (γ γ1 γ2 : attrs n) Γ M q V A B,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ1 ρ M (CAbs q A B)) ->
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SV Hn γ2 ρ V A) ->
  γ = γ1 γ+ γ2 ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cApp M V) B.
Proof.
  intros n γ γ1 γ2 Γ M q V A B IH1 IH2 e Hn ρ HI. subst γ.
  split.
  - intros HS. apply Str_add in HS. destruct (Str_dec _ Hn γ2) as [s2|s2].
    + pose proof (proj1 (IH2 Hn ρ HI) s2) as F. apply fsp; apply FailApp2; exact F.
    + assert (s1 : Str Hn γ1) by tauto.
      destruct (proj1 (IH1 Hn ρ HI) s1) as [N1 N2].
      destruct (N2 (nf_abs _ _ _ _)) as [F|(T&EM&LT)]; [apply fsp; apply FailApp1; exact F|].
      simpl in LT. destruct LT as (mO&mI&γS&γI&ρ0&M0&Hn0&HI0&HL0&Hnl&E1&->&HR).
      destruct (proj2 (IH2 Hn ρ HI) s2) as [F|(W&EV&LW)]; [apply fsp; apply FailApp2; exact F|].
      destruct (HR W LW) as [HR1 HR2]. split.
      * intros Hnf. eapply FailApp3; [exact EM | exact EV | exact (HR1 Hnf)].
      * intros Hnf. destruct (HR2 Hnf) as [F|(T'&ET&LT')]; [left; eapply FailApp3; [exact EM | exact EV | exact F]|].
        right. exists (down_comp mO T'). split; [|exact LT'].
        eapply E_AppAbs; [exact EM | exact EV | symmetry; exact E1 | exact ET | reflexivity | reflexivity].
  - intros HNS. assert (N1 : ~ Str Hn γ1) by (intros h; apply HNS; apply Str_add; left; exact h).
    assert (N2 : ~ Str Hn γ2) by (intros h; apply HNS; apply Str_add; right; exact h).
    destruct (proj2 (IH1 Hn ρ HI) N1) as [F|(T&EM&LT)]; [left; apply FailApp1; exact F|].
    simpl in LT. destruct LT as (mO&mI&γS&γI&ρ0&M0&Hn0&HI0&HL0&Hnl&E1&->&HR).
    destruct (proj2 (IH2 Hn ρ HI) N2) as [F|(W&EV&LW)]; [left; apply FailApp2; exact F|].
    destruct (HR W LW) as [F|(T'&ET&LT')]; [left; eapply FailApp3; [exact EM | exact EV | exact F]|].
    right. exists (down_comp mO T'). split; [|exact LT'].
    eapply E_AppAbs; [exact EM | exact EV | symmetry; exact E1 | exact ET | reflexivity | reflexivity].
Qed.

Lemma case_sub : forall n (γ γ' : attrs n) Γ M B,
  (forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ' ρ M B) -> γ γ<= γ' ->
  forall (Hn : m0 <= n) ρ, Inv Hn ρ Γ -> SC Hn γ ρ (cSub M) B.
Proof.
  intros n γ γ' Γ M B IH a Hn ρ HI. split.
  - intros HS. destruct (proj1 (IH Hn ρ HI) (Str_sub _ Hn γ γ' a HS)) as [N1 N2]. split.
    + intros Hnf. apply FailSub. exact (N1 Hnf).
    + intros Hnf. destruct (N2 Hnf) as [F|(T&ET&LT)]; [left; apply FailSub; exact F|].
      right. exists T. split; [eapply E_CSub; [exact ET | exact a] | exact LT].
  - intros HNS. destruct (Str_dec _ Hn γ') as [s'|s'].
    + destruct (proj1 (IH Hn ρ HI) s') as [N1 N2]. destruct (nf_dec _ B) as [Hf|Hf].
      * left. apply FailSub. exact (N1 Hf).
      * destruct (N2 Hf) as [F|(T&ET&LT)]; [left; apply FailSub; exact F|].
        right. exists T. split; [eapply E_CSub; [exact ET | exact a] | exact (LR_no_maybe m0 x _ _ B T LT)].
    + destruct (proj2 (IH Hn ρ HI) s') as [F|(T&ET&LT)]; [left; apply FailSub; exact F|].
      right. exists T. split; [eapply E_CSub; [exact ET | exact a] | exact LT].
Qed.

End FT.
Scheme VWt_mut := Induction for VWt Sort Prop
with CWt_mut := Induction for CWt Sort Prop.
Combined Scheme VCWt_mutc from VWt_mut, CWt_mut.

Lemma FTLR : forall m0 (x : fin m0) n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A -> forall (Hn : m0 <= n) ρ, Inv m0 x Hn ρ Γ -> SV m0 x Hn γ ρ V A) /\
  (forall M B, CWt γ Γ M B -> forall (Hn : m0 <= n) ρ, Inv m0 x Hn ρ Γ -> SC m0 x Hn γ ρ M B).
Proof.
  intros m0 x.
  refine (VCWt_mutc
    (fun n γ Γ V A _ => forall (Hn : m0 <= n) ρ, Inv m0 x Hn ρ Γ -> SV m0 x Hn γ ρ V A)
    (fun n γ Γ M B _ => forall (Hn : m0 <= n) ρ, Inv m0 x Hn ρ Γ -> SC m0 x Hn γ ρ M B)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros n γ Γ i A e e0. exact (case_var m0 x n γ Γ i A e e0).
  - intros n γ Γ e. exact (case_unit m0 x n γ Γ e).
  - intros n γ Γ γ' M B c IH e. exact (case_thunk m0 x n γ γ' Γ M B IH e).
  - intros n γ Γ γ1 γ2 V1 V2 A1 A2 v IH1 v0 IH2 e. exact (case_pair m0 x n γ γ1 γ2 Γ V1 V2 A1 A2 IH1 IH2 e).
  - intros n γ Γ V1 A1 A2 v IH. exact (case_inl m0 x n γ Γ V1 A1 A2 IH).
  - intros n γ Γ V2 A1 A2 v IH. exact (case_inr m0 x n γ Γ V2 A1 A2 IH).
  - intros n γ Γ V A v IH. exact (case_ret m0 x n γ Γ V A IH).
  - intros n γ Γ q M M' A B B' γ1 γ2 c IH1 c0 IH2 e e0. exact (case_let m0 x n γ γ1 γ2 Γ q M M' A B B' IH1 IH2 e e0).
  - intros n γ Γ V B γ1 γ2 v IH e. exact (case_force m0 x n γ γ1 γ2 Γ V B IH e).
  - intros n γ Γ V M B γ1 γ2 v IH1 c IH2 e. exact (case_seq m0 x n γ γ1 γ2 Γ V M B IH1 IH2 e).
  - intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IH1 c IH2 e e0. exact (case_split m0 x n γ γ1 γ2 Γ q1 q2 V M A1 A2 B B' IH1 IH2 e e0).
  - intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IH1 c IH2 c0 IH3 e e0 e1.
    exact (case_case m0 x n γ γ1 γ2 Γ q1 q2 V M1 M2 A1 A2 B B1 B2 IH1 IH2 IH3 e e0 e1).
  - intros n γ Γ q M A B B' c IH e. exact (case_abs m0 x n γ Γ q M A B B' IH e).
  - intros n γ Γ M q V γ1 γ2 A B c IH1 v IH2 e. exact (case_app m0 x n γ γ1 γ2 Γ M q V A B IH1 IH2 e).
  - intros n γ Γ M γ' B c IH a. exact (case_sub m0 x n γ γ' Γ M B IH a).
Qed.

Lemma explosion_gen : forall n (γ : attrs n) (Γ : context n) (ρ : env n) i (Hn : n <= n),
  ρ_not_ok γ ρ Γ n i Hn ->
  (forall V A, VWt γ Γ V A -> EvalValFail ρ V) /\
  (forall M A, CWt γ Γ M (CF A) -> EvalCompFail ρ M).
Proof.
  intros n γ Γ ρ i Hn (Hs & Habs & Hok).
  rewrite down_spec in Habs.
  assert (HI : Inv n i Hn ρ Γ) by exact (conj Habs Hok).
  destruct (FTLR n i n γ Γ) as [FV FC]. split.
  - intros V A H. exact (proj1 (FV V A H Hn ρ HI) Hs).
  - intros M A H. destruct (proj1 (FC M (CF A) H Hn ρ HI) Hs) as [N1 _]. exact (N1 (nf_CF _ A)).
Qed.

Theorem strict_explosion : forall n (γ : attrs n) (Γ : context n) (ρ : env n) i,
  ρ_not_ok γ ρ Γ n i ltac:(auto) ->
  (forall V A, VWt γ Γ V A -> EvalValFail ρ V) /\
  (forall M A, CWt γ Γ M (CF A) -> EvalCompFail ρ M).
Proof.
  intros n γ Γ ρ i H. exact (explosion_gen n γ Γ ρ i _ H).
Qed.
