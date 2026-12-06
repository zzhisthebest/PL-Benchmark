From strictness.cbpv Require Import semtyping.
From Stdlib Require Import Arith Psatz Eqdep_dec.

Section DownEnv.
Context {A : Type}.

Lemma down_gen : forall n (γ : fin n -> A) m (H : m <= n) p (e : p + m = n),
  down_env_until γ m H = down_env_until' p (eq_rect_r (fun k => fin k -> A) γ e).
Proof.
  intros. unfold down_env_until.
  assert (p = n - m) by lia. subst p.
  f_equal. f_equal. apply UIP_dec. exact Nat.eq_dec.
Qed.

Lemma down_PI : forall n (γ : fin n -> A) m (H1 H2 : m <= n),
  down_env_until γ m H1 = down_env_until γ m H2.
Proof. intros. assert (H1 = H2) by apply Peano_dec.le_unique. subst. reflexivity. Qed.

Lemma down_id : forall n (γ : fin n -> A) (H : n <= n), down_env_until γ n H = γ.
Proof. intros. rewrite (down_gen _ γ _ H 0 eq_refl). reflexivity. Qed.

Lemma down_S : forall n (γ : fin (S n) -> A) m (H : m <= S n) (H' : m <= n),
  down_env_until γ m H = down_env_until (fun i => γ (Some i)) m H'.
Proof.
  intros. destruct (Nat.le_exists_sub m n H') as [p [Hp _]]. subst n.
  rewrite (down_gen _ γ _ H (S p) eq_refl).
  rewrite (down_gen _ (fun i => γ (Some i)) _ H' p eq_refl). reflexivity.
Qed.

Lemma down_comp_env : forall n (γ : fin n -> A) a b (Ha : a <= n) (Hb : b <= a),
  down_env_until (down_env_until γ a Ha) b Hb = down_env_until γ b (Nat.le_trans _ _ _ Hb Ha).
Proof.
  induction n; intros.
  - assert (a = 0) by lia. subst a. rewrite down_id. apply down_PI.
  - destruct (Nat.eq_dec a (S n)).
    + subst a. rewrite down_id. apply down_PI.
    + assert (Ha' : a <= n) by lia.
      rewrite (down_S _ γ _ Ha Ha'), IHn.
      symmetry. apply down_S.
Qed.

Lemma down_cons : forall n (q : A) (γ : fin n -> A) m (H : m <= S n) (H' : m <= n),
  down_env_until (q .: γ) m H = down_env_until γ m H'.
Proof. intros. apply down_S. Qed.
End DownEnv.

Lemma thunk_down_eq : forall n (γ : attrs n) a b (Ha : a <= n) (Hb : b <= n) mI ρ M,
  a = b -> Thunk a mI (down_env_until γ a Ha) ρ M = Thunk b mI (down_env_until γ b Hb) ρ M.
Proof. intros. subst. rewrite (down_PI _ γ _ Ha Hb). reflexivity. Qed.

Lemma closure_down_eq : forall n (γ : attrs n) a b (Ha : a <= n) (Hb : b <= n) mI ρ M,
  a = b -> Closure a mI (down_env_until γ a Ha) ρ M = Closure b mI (down_env_until γ b Hb) ρ M.
Proof. intros. subst. rewrite (down_PI _ γ _ Ha Hb). reflexivity. Qed.

Lemma down_clos_compose : forall k (C : Clos k) s t,
  down_clos s (down_clos t C) = down_clos (min s t) C.
Proof.
  induction C; intros; simpl; try reflexivity;
    try (rewrite ?IHC, ?IHC1, ?IHC2; reflexivity).
  - rewrite down_comp_env. apply thunk_down_eq. lia.
  - rewrite down_comp_env. apply closure_down_eq. lia.
Qed.

Lemma down_clos_thunk_bound : forall s mO mI (γ : attrs mO) ρ M,
  mO <= s -> down_clos s (Thunk mO mI γ ρ M) = Thunk mO mI γ ρ M.
Proof.
  intros. simpl. rewrite (thunk_down_eq _ γ _ mO _ (le_n mO)) by lia.
  rewrite down_id. reflexivity.
Qed.

Lemma down_clos_closure_bound : forall s mO mI (γ : attrs mO) ρ M,
  mO <= s -> down_clos s (Closure mO mI γ ρ M) = Closure mO mI γ ρ M.
Proof.
  intros. simpl. rewrite (closure_down_eq _ γ _ mO _ (le_n mO)) by lia.
  rewrite down_id. reflexivity.
Qed.

Lemma LR_bound : forall n k (A : Ty n k) C s, LR A C -> n <= s -> down_clos s C = C.
Proof.
  induction A; simpl; intros C s HC Hs.
  - subst. reflexivity.
  - destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & _ & _ & -> & _).
    apply down_clos_thunk_bound. lia.
  - destruct HC as (W1 & W2 & -> & H1 & H2). simpl.
    rewrite (IHA1 _ s H1 Hs), (IHA2 _ s H2 Hs). reflexivity.
  - destruct HC as (W & [[-> H1] | [-> H2]]); simpl; f_equal; eauto.
  - destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & _ & -> & _).
    apply down_clos_closure_bound. lia.
  - destruct HC as (W & -> & H1). simpl. f_equal; eauto.
Qed.

Lemma LR_down : forall n k (A : Ty n k) m (H : m <= n),
  (forall C, LR A C -> LR (down_ty_until A m H) (down_clos m C)) /\
  (forall C, LR (down_ty_until A m H) C -> LR A C).
Proof.
  induction A; intros m H; split; simpl; intros C HC.
  - subst. reflexivity.
  - exact HC.
  - destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & e1 & e2 & -> & T & ev & HT).
    subst γS. simpl.
    exists (min mO m), mI, (down_env_until (down_env_until γ mO Hn) (min mO m) (min_le mO m)), γI, ρ, M.
    assert (HI2 : min mO m <= mI) by lia. assert (Hn2 : min mO m <= m) by lia. exists HI2, Hn2.
    split; [|split; [|split; [reflexivity|]]].
    + rewrite !down_comp_env. apply down_PI.
    + rewrite <- e2, !down_comp_env. apply down_PI.
    + exists T. split; [exact ev|].
      unfold down_comp in *. rewrite <- (Nat.min_comm m mO), <- down_clos_compose.
      apply (proj1 (IHA m H)). exact HT.
  - destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & e1 & e2 & -> & T & ev & HT).
    exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hn H).
    split; [|split; [exact e2|split; [reflexivity|]]].
    + rewrite <- e1, down_comp_env. apply down_PI.
    + exists T. split; [exact ev|]. apply (proj2 (IHA m H)). exact HT.
  - destruct HC as (W1 & W2 & -> & H1 & H2). simpl.
    exists (down_clos m W1), (down_clos m W2). split; [reflexivity|].
    split; [apply (proj1 (IHA1 m H)) | apply (proj1 (IHA2 m H))]; assumption.
  - destruct HC as (W1 & W2 & -> & H1 & H2).
    exists W1, W2. split; [reflexivity|].
    split; [apply (proj2 (IHA1 m H)) | apply (proj2 (IHA2 m H))]; assumption.
  - destruct HC as (W & [[-> H1] | [-> H2]]); simpl; exists (down_clos m W).
    + left. split; [reflexivity|]. apply (proj1 (IHA1 m H)). exact H1.
    + right. split; [reflexivity|]. apply (proj1 (IHA2 m H)). exact H2.
  - destruct HC as (W & [[-> H1] | [-> H2]]); exists W.
    + left. split; [reflexivity|]. apply (proj2 (IHA1 m H)). exact H1.
    + right. split; [reflexivity|]. apply (proj2 (IHA2 m H)). exact H2.
  - destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & e & -> & F).
    subst γS. simpl.
    exists (min mO m), mI, (down_env_until (down_env_until γI mO HI) (min mO m) (min_le mO m)), γI, ρ, M.
    assert (HI2 : min mO m <= mI) by lia. assert (Hn2 : min mO m <= m) by lia. exists Hn2, HI2.
    split; [|split; [reflexivity|]].
    + rewrite !down_comp_env. apply down_PI.
    + intros W HW.
      pose proof (LR_bound _ _ _ _ m HW (le_n m)) as Hb.
      destruct (F W (proj2 (IHA1 m H) W HW)) as (T & ev & HT).
      exists T. split.
      * unfold down_value in *. rewrite <- down_clos_compose, Hb. exact ev.
      * unfold down_comp in *. rewrite <- (Nat.min_comm m mO), <- down_clos_compose.
        apply (proj1 (IHA2 m H)). exact HT.
  - destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & e & -> & F).
    exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI.
    split; [exact e|split; [reflexivity|]].
    intros W HW.
    destruct (F (down_clos m W) (proj1 (IHA1 m H) W HW)) as (T & ev & HT).
    exists T. split.
    + unfold down_value in *. rewrite down_clos_compose, (Nat.min_l _ _ Hn) in ev. exact ev.
    + apply (proj2 (IHA2 m H)). exact HT.
  - destruct HC as (W & -> & H1). simpl. exists (down_clos m W).
    split; [reflexivity|]. apply (proj1 (IHA m H)). exact H1.
  - destruct HC as (W & -> & H1). exists W.
    split; [reflexivity|]. apply (proj2 (IHA m H)). exact H1.
Qed.

Lemma down_up : forall n k (A : Ty n k) q (H : n <= S n),
  down_ty_until (up_Ty q A) n H = A.
Proof.
  induction A; intros; unfold up_Ty in *; simpl; f_equal; auto.
  rewrite (down_cons _ q γ _ H (le_n n)). apply down_id.
Qed.

Lemma LR_up : forall n k (A : Ty n k) q C, LR A C -> LR (up_Ty q A) C.
Proof.
  intros. apply (proj2 (LR_down _ _ (up_Ty q A) n (Nat.le_succ_diag_r n))).
  rewrite down_up. assumption.
Qed.

Lemma LR_not_absent : forall n k (A : Ty n k) C, LR A C ->
  match k return Clos k -> Prop with ValFlag => fun C => C <> Absent | CompFlag => fun _ => True end C.
Proof.
  destruct A; simpl; intros C HC; try exact I.
  - subst; discriminate.
  - destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & _ & _ & -> & _). discriminate.
  - destruct HC as (W1 & W2 & -> & _). discriminate.
  - destruct HC as (W & [[-> _] | [-> _]]); discriminate.
Qed.

Lemma ρ_ok_insert : forall n (ρ : env n) Γ A W,
  ρ_ok ρ Γ -> LR A W -> ρ_ok (W .: ρ) (ctx_insert A Γ).
Proof.
  intros n ρ Γ A W Hρ HW i. destruct i as [i|]; simpl.
  - apply LR_up. apply Hρ.
  - apply LR_up. exact HW.
Qed.

Scheme VWt_ind' := Induction for VWt Sort Prop
  with CWt_ind' := Induction for CWt Sort Prop.
Combined Scheme Wt_mutind from VWt_ind', CWt_ind'.

Lemma fundamental : forall n γ Γ,
  (forall V A, @VWt n γ Γ V A -> forall ρ, ρ_ok ρ Γ ->
     exists W, EvalVal γ ρ V W /\ LR A W) /\
  (forall M B, @CWt n γ Γ M B -> forall ρ, ρ_ok ρ Γ ->
     exists T, EvalComp γ ρ M T /\ LR B T).
Proof.
  apply (Wt_mutind
    (fun n γ Γ V A _ => forall ρ, ρ_ok ρ Γ -> exists W, EvalVal γ ρ V W /\ LR A W)
    (fun n γ Γ M B _ => forall ρ, ρ_ok ρ Γ -> exists T, EvalComp γ ρ M T /\ LR B T)).
  - (* Var *)
    intros n γ Γ i A e e0 ρ Hρ. subst.
    exists (ρ i). split; [|apply Hρ].
    econstructor; eauto. apply (LR_not_absent _ _ _ _ (Hρ i)).
  - (* Unit *)
    intros n γ Γ e ρ Hρ. subst.
    exists Unit. split; [constructor; reflexivity|reflexivity].
  - (* Thunk *)
    intros n γ Γ γ' M B c IH e ρ Hρ. subst.
    destruct (IH ρ Hρ) as (T & ev & HT).
    exists (Thunk n n γ' ρ M). split; [constructor; reflexivity|]. simpl.
    exists n, n, γ', γ', ρ, M, (le_n n), (le_n n).
    split; [apply down_id|split; [apply down_id|split; [reflexivity|]]].
    exists T. split; [exact ev|].
    unfold down_comp. rewrite (LR_bound _ _ _ _ n HT (le_n n)). exact HT.
  - (* Pair *)
    intros n γ Γ γ1 γ2 V1 V2 A1 A2 v1 IH1 v2 IH2 e ρ Hρ. subst.
    destruct (IH1 ρ Hρ) as (W1 & ev1 & HW1).
    destruct (IH2 ρ Hρ) as (W2 & ev2 & HW2).
    exists (Pair W1 W2). split; [econstructor; eauto|]. simpl. eauto.
  - (* Inl *)
    intros n γ Γ V1 A1 A2 v IH ρ Hρ.
    destruct (IH ρ Hρ) as (W & ev & HW).
    exists (Inl W). split; [constructor; exact ev|]. simpl. eauto.
  - (* Inr *)
    intros n γ Γ V2 A1 A2 v IH ρ Hρ.
    destruct (IH ρ Hρ) as (W & ev & HW).
    exists (Inr W). split; [constructor; exact ev|]. simpl. eauto.
  - (* Ret *)
    intros n γ Γ V A v IH ρ Hρ.
    destruct (IH ρ Hρ) as (W & ev & HW).
    exists (Return W). split; [constructor; exact ev|]. simpl. eauto.
  - (* Let *)
    intros n γ Γ q M M' A B B' γ1 γ2 c IH c0 IH0 e e0 ρ Hρ. subst.
    destruct (IH ρ Hρ) as (T1 & ev1 & HT1). simpl in HT1.
    destruct HT1 as (W & -> & HW).
    destruct (IH0 (W .: ρ) (ρ_ok_insert _ _ _ _ _ Hρ HW)) as (T & ev & HT).
    exists (down_comp n T). split; [eapply E_LetRet; eauto|].
    apply (proj1 (LR_down _ _ B' n _)). exact HT.
  - (* Force *)
    intros n γ Γ V B γ1 γ2 v IH e ρ Hρ. subst.
    destruct (IH ρ Hρ) as (W & ev & HW). simpl in HW.
    destruct HW as (mO & mI & γS & γI & ρ' & M & HI & Hn & e1 & e2 & -> & T & evT & HT).
    exists (down_comp mO T). split; [|exact HT].
    eapply E_Force with (HInner := HI) (Hn := Hn) (γ2'' := γ2) (γ2' := γI); eauto.
  - (* Seq *)
    intros n γ Γ V M B γ1 γ2 v IHv c IHc e ρ Hρ. subst.
    destruct (IHv ρ Hρ) as (W & evW & HW). simpl in HW. subst W.
    destruct (IHc ρ Hρ) as (T & ev & HT).
    exists T. split; [econstructor; eauto|exact HT].
  - (* Split *)
    intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IHv c IHc e e0 ρ Hρ. subst.
    destruct (IHv ρ Hρ) as (W & evW & HW). simpl in HW.
    destruct HW as (W1 & W2 & -> & HW1 & HW2).
    assert (Hρ' : ρ_ok (W1 .: (W2 .: ρ)) (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ))).
    { apply ρ_ok_insert; [apply ρ_ok_insert; assumption|]. apply LR_up. exact HW1. }
    destruct (IHc _ Hρ') as (T & ev & HT).
    exists (down_comp n T). split; [eapply E_Split; eauto|].
    apply (proj1 (LR_down _ _ B' n _)). exact HT.
  - (* Case *)
    intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IHv c1 IH1 c2 IH2 e e0 e1 ρ Hρ. subst γ.
    destruct (IHv ρ Hρ) as (W & evW & HW). simpl in HW.
    destruct HW as (W' & [[-> HW'] | [-> HW']]).
    + destruct (IH1 (W' .: ρ) (ρ_ok_insert _ _ _ _ _ Hρ HW')) as (T & ev & HT).
      exists (down_comp n T). split; [eapply E_Casel; eauto|].
      rewrite e0. apply (proj1 (LR_down _ _ B1 n _)). exact HT.
    + destruct (IH2 (W' .: ρ) (ρ_ok_insert _ _ _ _ _ Hρ HW')) as (T & ev & HT).
      exists (down_comp n T). split; [eapply E_Caser; eauto|].
      rewrite e1. apply (proj1 (LR_down _ _ B2 n _)). exact HT.
  - (* Abs *)
    intros n γ Γ q M A B B' c IH e ρ Hρ. subst B.
    exists (Closure n n γ ρ M). split; [constructor|]. simpl.
    exists n, n, γ, γ, ρ, M, (le_n n), (le_n n).
    split; [apply down_id|split; [reflexivity|]].
    intros W HW.
    assert (HW' : LR A (down_value n W)).
    { unfold down_value. rewrite (LR_bound _ _ _ _ n HW (le_n n)). exact HW. }
    destruct (IH _ (ρ_ok_insert _ _ _ _ _ Hρ HW')) as (T & ev & HT).
    exists T. split; [exact ev|].
    apply (proj1 (LR_down _ _ B' n _)). exact HT.
  - (* App *)
    intros n γ Γ M q V γ1 γ2 A B c IHc v IHv e ρ Hρ. subst.
    destruct (IHc ρ Hρ) as (C & evC & HC). simpl in HC.
    destruct HC as (mO & mI & γS & γI & ρ' & M' & Hn & HI & e1 & -> & F). subst γS.
    destruct (IHv ρ Hρ) as (W & evW & HW).
    destruct (F W HW) as (T & evT & HT).
    exists (down_comp mO T). split; [|exact HT].
    eapply E_AppAbs with (H := HI) (γUp := γI); eauto.
  - (* CSub *)
    intros n γ Γ M γ' B c IH a ρ Hρ.
    destruct (IH ρ Hρ) as (T & ev & HT).
    exists T. split; [econstructor; eauto|exact HT].
Qed.

Theorem function_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n) M A B q,
  semtyping.ρ_ok ρ Γ ->
  CWt γ Γ M (CAbs q A B) ->
  exists mOuter mInner γInner ρ' M' HInner,
  EvalComp γ ρ M (Closure mOuter mInner (down_env_until γInner mOuter HInner) ρ' M') /\
  forall W, semtyping.LR A W ->
  exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ') M' T.
Proof.
  intros n γ Γ ρ M A B q Hρ Hwt.
  destruct (proj2 (fundamental n γ Γ) M _ Hwt ρ Hρ) as (C & ev & HC).
  simpl in HC.
  destruct HC as (mO & mI & γS & γI & ρ' & M' & Hn & HI & e & -> & F). subst γS.
  exists mO, mI, γI, ρ', M', HI. split; [exact ev|].
  intros W HW. destruct (F W HW) as (T & evT & _). eauto.
Qed.
