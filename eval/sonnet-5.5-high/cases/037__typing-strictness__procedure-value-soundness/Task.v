From strictness.cbpv Require Import semtyping.

Scheme VWt_ind' := Induction for VWt Sort Prop
with CWt_ind' := Induction for CWt Sort Prop.
Require Import Coq.Arith.Peano_dec.
From Coq Require Import FunctionalExtensionality.
From Coq Require Import Psatz.

Lemma cast_Some : forall a b (x : fin a) (E : S a = S b) (E' : a = b),
  eq_rect (S a) fin (Some x) (S b) E = Some (eq_rect a fin x b E').
Proof. intros. subst. rewrite (UIP_nat _ _ E eq_refl). reflexivity. Qed.

Lemma down_char : forall {A} k m n (e : k + m = n) (γ : fin n -> A) i,
  down_env_until' k (eq_rect_r (fun n0 => fin n0 -> A) γ e) i = γ (eq_rect _ fin (shift_p k i) _ e).
Proof. intros. destruct e. reflexivity. Qed.

Lemma down_def : forall {A n} (γ : fin n -> A) m (H : m <= n) i,
  down_env_until γ m H i = γ (eq_rect _ fin (shift_p (n - m) i) _ (eq_sym (le_minus_plus m n H))).
Proof.
  intros. unfold down_env_until. rewrite down_char. reflexivity.
Qed.

Lemma down_self : forall {A n} (γ : fin n -> A) (H : n <= n), down_env_until γ n H = γ.
Proof.
  intros. extensionality i. rewrite down_def.
  assert (Hz : n - n = 0) by lia.
  generalize (eq_sym (le_minus_plus n n H)).
  intros E.
  revert E. rewrite Hz. intros E. simpl.
  rewrite (UIP_nat _ _ E eq_refl). reflexivity.
Qed.

Lemma shift_assoc : forall p q b (i : fin b) a n (E1 : q + b = a) (E2 : p + a = n) (E3 : p + q + b = n),
  eq_rect _ fin (shift_p p (eq_rect _ fin (shift_p q i) _ E1)) _ E2 = eq_rect _ fin (shift_p (p+q) i) _ E3.
Proof.
  intros p q b i a n E1 E2. subst a. subst n.
  induction p; intros E3.
  - simpl in *. rewrite (UIP_nat _ _ E3 eq_refl). reflexivity.
  - simpl in E3. 
    assert (E3' : p + q + b = p + (q + b)) by exact (eq_add_S _ _ E3).
    simpl shift_p. 
    rewrite (cast_Some _ _ _ _ (eq_refl : p + (q + b) = p + (q + b))).
    rewrite (cast_Some _ _ _ _ E3').
    f_equal. apply IHp.
Qed.

Lemma shift_assoc' : forall p q r b (i : fin b) a n (E1 : q + b = a) (E2 : p + a = n) (E3 : r + b = n),
  r = p + q ->
  eq_rect _ fin (shift_p p (eq_rect _ fin (shift_p q i) _ E1)) _ E2 = eq_rect _ fin (shift_p r i) _ E3.
Proof.
  intros. subst r. apply shift_assoc.
Qed.

Lemma denv_comp : forall {A n} (γ : fin n -> A) a b (Ha : a <= n) (Hb : b <= a) (Hc : b <= n),
  down_env_until (down_env_until γ a Ha) b Hb = down_env_until γ b Hc.
Proof.
  intros. extensionality i. rewrite !down_def. f_equal.
  apply shift_assoc'. lia.
Qed.

Lemma down_up : forall {A n} (q : A) (γ : fin n -> A) m (H : m <= S n) (H' : m <= n),
  down_env_until (q .: γ) m H = down_env_until γ m H'.
Proof.
  intros. extensionality i. rewrite !down_def.
  assert (Hr : S n - m = S (n - m)) by lia.
  generalize (eq_sym (le_minus_plus m (S n) H)). 
  generalize (eq_sym (le_minus_plus m n H')). 
  intros E E'.
  revert E'. rewrite Hr. intros E'. simpl shift_p.
  rewrite (cast_Some _ _ _ _ E).
  reflexivity.
Qed.

Lemma down_pi : forall {A n} (γ : fin n -> A) m (H H' : m <= n),
  down_env_until γ m H = down_env_until γ m H'.
Proof. intros. f_equal. apply Peano_dec.le_unique. Qed.

Lemma thunk_down_eq : forall mO mI (γ : attrs mO) (ρ : env mI) M x y (Hx : x <= mO) (Hy : y <= mO),
  x = y -> Thunk x mI (down_env_until γ x Hx) ρ M = Thunk y mI (down_env_until γ y Hy) ρ M.
Proof. intros. subst. rewrite (down_pi γ y Hx Hy). reflexivity. Qed.

Lemma closure_down_eq : forall mO mI (γ : attrs mO) (ρ : env mI) M x y (Hx : x <= mO) (Hy : y <= mO),
  x = y -> Closure x mI (down_env_until γ x Hx) ρ M = Closure y mI (down_env_until γ y Hy) ρ M.
Proof. intros. subst. rewrite (down_pi γ y Hx Hy). reflexivity. Qed.

Lemma down_clos_down : forall {k} (C : Clos k) s s',
  down_clos s (down_clos s' C) = down_clos (Nat.min s' s) C.
Proof.
  induction C; intros s s'; simpl; try reflexivity.
  - rewrite (denv_comp γ' _ _ (min_le mOuter s') (min_le _ s) (Nat.le_trans _ _ _ (min_le _ s) (min_le mOuter s'))).
    apply thunk_down_eq. symmetry; apply Nat.min_assoc.
  - rewrite IHC1, IHC2. reflexivity.
  - rewrite IHC. reflexivity.
  - rewrite IHC. reflexivity.
  - rewrite IHC. reflexivity.
  - rewrite (denv_comp γ' _ _ (min_le mOuter s') (min_le _ s) (Nat.le_trans _ _ _ (min_le _ s) (min_le mOuter s'))).
    apply closure_down_eq. symmetry; apply Nat.min_assoc.
Qed.

Lemma thunk_down_id : forall mO mI (γ : attrs mO) (ρ : env mI) M n (H : Nat.min mO n <= mO),
  mO <= n -> Thunk (Nat.min mO n) mI (down_env_until γ (Nat.min mO n) H) ρ M = Thunk mO mI γ ρ M.
Proof.
  intros. revert H. rewrite (Nat.min_l _ _ H0). intros H. rewrite down_self. reflexivity.
Qed.

Lemma closure_down_id : forall mO mI (γ : attrs mO) (ρ : env mI) M n (H : Nat.min mO n <= mO),
  mO <= n -> Closure (Nat.min mO n) mI (down_env_until γ (Nat.min mO n) H) ρ M = Closure mO mI γ ρ M.
Proof.
  intros. revert H. rewrite (Nat.min_l _ _ H0). intros H. rewrite down_self. reflexivity.
Qed.

Lemma down_id : forall {n k} (τ : Ty n k) (C : Clos k), LR τ C -> down_clos n C = C.
Proof.
  induction τ; intros C HC; simpl in HC.
  - subst. reflexivity.
  - destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & H1 & H2 & H3 & T & HT).
    subst C. simpl. apply thunk_down_id. exact Hn.
  - destruct HC as (W1 & W2 & -> & H1 & H2). simpl. rewrite (IHτ1 _ H1), (IHτ2 _ H2). reflexivity.
  - destruct HC as (W & [(-> & H) | (-> & H)]); simpl; rewrite (IHτ1 _ H) || rewrite (IHτ2 _ H); reflexivity.
  - destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & H1 & H2 & H3).
    subst C. simpl. apply closure_down_id. exact Hn.
  - destruct HC as (W & -> & H). simpl. rewrite (IHτ _ H). reflexivity.
Qed.

Lemma down_down_eq : forall {A n} (γ : fin n -> A) a1 a2 b (Ha1 : a1 <= n) (Ha2 : a2 <= n) (Hb1 : b <= a1) (Hb2 : b <= a2),
  down_env_until (down_env_until γ a1 Ha1) b Hb1 = down_env_until (down_env_until γ a2 Ha2) b Hb2.
Proof.
  intros. rewrite (denv_comp γ a1 b Ha1 Hb1 (Nat.le_trans _ _ _ Hb1 Ha1)),
    (denv_comp γ a2 b Ha2 Hb2 (Nat.le_trans _ _ _ Hb2 Ha2)). apply down_pi.
Qed.

Lemma down_min : forall {k} (W : Clos k) m s, down_clos m W = W -> down_clos (Nat.min s m) W = down_clos s W.
Proof.
  intros. rewrite Nat.min_comm. 
  assert (down_clos s W = down_clos s (down_clos m W)) by (rewrite H; reflexivity).
  rewrite H0. rewrite down_clos_down. reflexivity.
Qed.

Lemma down_lr : forall n k (τ : Ty n k),
  (forall m (H : m <= n) C, LR τ C -> LR (down_ty_until τ m H) (down_clos m C)) /\
  (forall m (H : m <= n) C, LR (down_ty_until τ m H) C -> LR τ C).
Proof.
  intros n k τ. induction τ.
  - split; intros m H C HC; simpl in *; [subst; reflexivity | exact HC].
  - destruct IHτ as [IH1 IH2]. split; intros m H C HC.
    + simpl in HC. destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & H1 & H2 & H3 & T & HT & HLR).
      subst C. simpl.
      exists (Nat.min mO m), mI, (down_env_until γS (Nat.min mO m) (min_le mO m)), γI, ρ, M,
        (Nat.le_trans _ _ _ (min_le mO m) HI), (Nat.le_min_r mO m).
      repeat split.
      * rewrite <- H1. apply down_down_eq.
      * rewrite <- H2. 
        rewrite (denv_comp γI mO _ HI (min_le mO m) (Nat.le_trans _ _ _ (min_le mO m) HI)).
        apply down_pi.
      * exists T. split; [exact HT |].
        pose proof (IH1 m H _ HLR) as X. unfold down_comp in *. rewrite down_clos_down in X. exact X.
    + simpl in HC. destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & H1 & H2 & H3 & T & HT & HLR).
      simpl.
      exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hn H).
      repeat split; try assumption.
      * rewrite <- H1. symmetry. apply denv_comp.
      * exists T. split; [exact HT |]. exact (IH2 m H _ HLR).
  - destruct IHτ1 as [IH11 IH12], IHτ2 as [IH21 IH22]. split; intros m H C HC.
    + simpl in HC. destruct HC as (W1 & W2 & -> & H1 & H2). simpl.
      exists (down_clos m W1), (down_clos m W2). repeat split; eauto.
    + simpl in HC. destruct HC as (W1 & W2 & -> & H1 & H2). simpl.
      exists W1, W2. repeat split; eauto.
  - destruct IHτ1 as [IH11 IH12], IHτ2 as [IH21 IH22]. split; intros m H C HC.
    + simpl in HC. destruct HC as (W & [(-> & H1) | (-> & H1)]); simpl.
      * exists (down_clos m W). left. eauto.
      * exists (down_clos m W). right. eauto.
    + simpl in HC. destruct HC as (W & [(-> & H1) | (-> & H1)]); simpl.
      * exists W. left. eauto.
      * exists W. right. eauto.
  - destruct IHτ1 as [IHA1 IHA2], IHτ2 as [IHB1 IHB2]. split; intros m H C HC.
    + simpl in HC. destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & H1 & H2 & HAll).
      subst C. simpl.
      exists (Nat.min mO m), mI, (down_env_until γS (Nat.min mO m) (min_le mO m)), γI, ρ, M,
        (Nat.le_min_r mO m), (Nat.le_trans _ _ _ (min_le mO m) HI).
      repeat split.
      * rewrite <- H1.
        rewrite (denv_comp γI mO _ HI (min_le mO m) (Nat.le_trans _ _ _ (min_le mO m) HI)).
        apply down_pi.
      * intros W HW.
        pose proof (down_id _ W HW) as Hid.
        pose proof (IHA2 m H W HW) as HWA.
        destruct (HAll W HWA) as (T & HE & HLR).
        exists T. split.
        -- unfold down_value in *. rewrite (down_min W m _ Hid). exact HE.
        -- pose proof (IHB1 m H _ HLR) as X. unfold down_comp in *. rewrite down_clos_down in X. exact X.
    + simpl in HC. destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & H1 & H2 & HAll).
      simpl.
      exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI.
      repeat split; try assumption.
      intros W HW.
      destruct (HAll (down_clos m W) (IHA1 m H W HW)) as (T & HE & HLR).
      exists T. split.
      * unfold down_value in *. rewrite down_clos_down in HE. rewrite (Nat.min_r _ _ Hn) in HE. exact HE.
      * exact (IHB2 m H _ HLR).
  - destruct IHτ as [IH1 IH2]. split; intros m H C HC.
    + simpl in HC. destruct HC as (W & -> & H1). simpl. exists (down_clos m W). split; eauto.
    + simpl in HC. destruct HC as (W & -> & H1). simpl. exists W. split; eauto.
Qed.

Lemma down_ty_up : forall n k (A : Ty n k) q0 (H : n <= S n),
  down_ty_until (up_Ty q0 A) n H = A.
Proof.
  induction A; intros q0 H; unfold up_Ty in *; simpl; try reflexivity.
  - rewrite (down_up q0 γ n H (Nat.le_refl n)), down_self, IHA. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA1, IHA2. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Lemma lr_up : forall n k (A : Ty n k) q C, LR A C -> LR (up_Ty q A) C.
Proof.
  intros n k A q C HC.
  pose proof (proj2 (down_lr (S n) k (up_Ty q A)) n (Nat.le_succ_diag_r n) C) as X.
  rewrite down_ty_up in X. exact (X HC).
Qed.

Lemma ρ_ok_ext : forall n (ρ : env n) (Γ : context n) A W,
  ρ_ok ρ Γ -> LR A W -> ρ_ok (W .: ρ) (ctx_insert A Γ).
Proof.
  intros n ρ Γ A W Hρ HW i. destruct i as [i |]; unfold ctx_insert; simpl.
  - apply lr_up. apply Hρ.
  - apply lr_up. exact HW.
Qed.

Definition not_absent {k} (C : Clos k) : Prop :=
  match C with Absent => False | _ => True end.

Lemma lr_not_absent : forall n k (A : Ty n k) C, LR A C -> not_absent C.
Proof.
  induction A; intros C HC; simpl in HC.
  - subst. exact I.
  - destruct HC as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & _). exact I.
  - destruct HC as (? & ? & -> & _). exact I.
  - destruct HC as (? & [(-> & _) | (-> & _)]); exact I.
  - destruct HC as (? & ? & ? & ? & ? & ? & ? & ? & ? & -> & _). exact I.
  - destruct HC as (? & -> & _). exact I.
Qed.

Combined Scheme typing_ind from VWt_ind', CWt_ind'.

Lemma fundamental : forall n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A ->
     forall ρ : env n, ρ_ok ρ Γ -> exists W, EvalVal γ ρ V W /\ LR A W) /\
  (forall M B, CWt γ Γ M B ->
     forall ρ : env n, ρ_ok ρ Γ -> exists T, EvalComp γ ρ M T /\ LR B T).
Proof.
  apply (typing_ind
    (fun n γ Γ V A (_ : VWt γ Γ V A) => forall ρ : env n, ρ_ok ρ Γ -> exists W, EvalVal γ ρ V W /\ LR A W)
    (fun n γ Γ M B (_ : CWt γ Γ M B) => forall ρ : env n, ρ_ok ρ Γ -> exists T, EvalComp γ ρ M T /\ LR B T)).
  - (* Var *)
    intros n γ Γ i A e e0 ρ Hρ. subst A.
    exists (ρ i). split; [| apply Hρ].
    apply E_Var; [reflexivity | exact e0 |].
    intro Hab. pose proof (lr_not_absent _ _ _ _ (Hρ i)) as X. rewrite Hab in X. exact X.
  - (* Unit *)
    intros n γ Γ e ρ Hρ. exists Unit. split; [apply E_Unit; exact e | reflexivity].
  - (* Thunk *)
    intros n γ Γ γ' M B c IH e ρ Hρ.
    destruct (IH ρ Hρ) as (T & HE & HL).
    exists (Thunk n n γ' ρ M). split; [apply E_Thunk; exact e |].
    simpl. exists n, n, γ', γ', ρ, M, (Nat.le_refl n), (Nat.le_refl n).
    repeat split; [apply down_self | apply down_self |].
    exists T. split; [exact HE |].
    unfold down_comp. rewrite (down_id _ _ HL). exact HL.
  - (* Pair *)
    intros n γ Γ γ1 γ2 V1 V2 A1 A2 v1 IH1 v2 IH2 e ρ Hρ.
    destruct (IH1 ρ Hρ) as (W1 & HE1 & HL1). destruct (IH2 ρ Hρ) as (W2 & HE2 & HL2).
    exists (Pair W1 W2). split.
    + eapply E_VPair; eauto.
    + simpl. exists W1, W2. eauto.
  - (* Inl *)
    intros n γ Γ V1 A1 A2 v IH ρ Hρ. destruct (IH ρ Hρ) as (W & HE & HL).
    exists (Inl W). split; [apply E_Inl; exact HE |].
    simpl. exists W. left. eauto.
  - (* Inr *)
    intros n γ Γ V2 A1 A2 v IH ρ Hρ. destruct (IH ρ Hρ) as (W & HE & HL).
    exists (Inr W). split; [apply E_Inr; exact HE |].
    simpl. exists W. right. eauto.
  - (* Ret *)
    intros n γ Γ V A v IH ρ Hρ. destruct (IH ρ Hρ) as (W & HE & HL).
    exists (Return W). split; [apply E_Ret; exact HE |].
    simpl. exists W. eauto.
  - (* Let *)
    intros n γ Γ q M M' A B B' γ1 γ2 c IH1 c0 IH2 e e0 ρ Hρ.
    destruct (IH1 ρ Hρ) as (T & HE & HL). simpl in HL. destruct HL as (W & -> & HW).
    destruct (IH2 (W .: ρ) (ρ_ok_ext _ _ _ _ _ Hρ HW)) as (T' & HE' & HL').
    exists (down_comp n T'). split.
    + eapply E_LetRet; [exact HE | exact HE' | exact e | reflexivity].
    + subst B. exact (proj1 (down_lr (S n) CompFlag B') n (Nat.le_succ_diag_r n) T' HL').
  - (* Force *)
    intros n γ Γ V B γ1 γ2 c IH e ρ Hρ.
    destruct (IH ρ Hρ) as (W & HE & HL). simpl in HL.
    destruct HL as (mO & mI & γS & γI & ρ' & M & HI & Hn & H1 & H2 & -> & T & HT & HLR).
    exists (down_comp mO T). split; [| exact HLR].
    eapply (E_Force γ ρ mI mO γ2 γ1 γS γI V M (down_comp mO T) T ρ' Hn HI); eauto.
  - (* Seq *)
    intros n γ Γ V M B γ1 γ2 v IH1 c IH2 e ρ Hρ.
    destruct (IH1 ρ Hρ) as (W & HE1 & HL1). simpl in HL1. subst W.
    destruct (IH2 ρ Hρ) as (T & HE2 & HL2).
    exists T. split; [| exact HL2].
    eapply E_Seq; eauto.
  - (* Split *)
    intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IH1 c IH2 e e0 ρ Hρ.
    destruct (IH1 ρ Hρ) as (W & HE1 & HL1). simpl in HL1. destruct HL1 as (W1 & W2 & -> & HW1 & HW2).
    destruct (IH2 (W1 .: (W2 .: ρ))
      (ρ_ok_ext _ _ _ _ _ (ρ_ok_ext _ _ _ _ _ Hρ HW2) (lr_up _ _ _ _ _ HW1))) as (T' & HE' & HL').
    exists (down_comp n T'). split.
    + eapply E_Split; [exact HE1 | exact HE' | exact e | reflexivity].
    + subst B. exact (proj1 (down_lr (S (S n)) CompFlag B') n (le_succ_succ_diag_r n) T' HL').
  - (* Case *)
    intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IH c1 IH1 c2 IH2 e e0 e1 ρ Hρ.
    destruct (IH ρ Hρ) as (W & HE & HL). simpl in HL. destruct HL as (W' & [(-> & HW) | (-> & HW)]).
    + destruct (IH1 (W' .: ρ) (ρ_ok_ext _ _ _ _ _ Hρ HW)) as (T' & HE' & HL').
      exists (down_comp n T'). split.
      * eapply E_Casel; [exact HE | exact HE' | exact e | reflexivity].
      * subst B. exact (proj1 (down_lr (S n) CompFlag B1) n (Nat.le_succ_diag_r n) T' HL').
    + destruct (IH2 (W' .: ρ) (ρ_ok_ext _ _ _ _ _ Hρ HW)) as (T' & HE' & HL').
      exists (down_comp n T'). split.
      * eapply E_Caser; [exact HE | exact HE' | exact e | reflexivity].
      * rewrite e1. exact (proj1 (down_lr (S n) CompFlag B2) n (Nat.le_succ_diag_r n) T' HL').
  - (* Abs *)
    intros n γ Γ q M A B B' c IH e ρ Hρ.
    exists (Closure n n γ ρ M). split; [apply E_Abs |].
    simpl. exists n, n, γ, γ, ρ, M, (Nat.le_refl n), (Nat.le_refl n).
    repeat split; [apply down_self |].
    intros W HW.
    destruct (IH (W .: ρ) (ρ_ok_ext _ _ _ _ _ Hρ HW)) as (T' & HE' & HL').
    exists T'. split.
    + unfold down_value. rewrite (down_id _ _ HW). exact HE'.
    + subst B. exact (proj1 (down_lr (S n) CompFlag B') n (Nat.le_succ_diag_r n) T' HL').
  - (* App *)
    intros n γ Γ M q V γ1 γ2 A B c IH1 v IH2 e ρ Hρ.
    destruct (IH1 ρ Hρ) as (T & HE1 & HL1). simpl in HL1.
    destruct HL1 as (mO & mI & γS & γI & ρ' & M' & Hn & HI & H1 & -> & HAll).
    destruct (IH2 ρ Hρ) as (W & HE2 & HW).
    destruct (HAll W HW) as (T' & HE' & HLR).
    exists (down_comp mO T'). split; [| exact HLR].
    eapply (E_AppAbs γ ρ mO mI q γ1 γ2 γS γI HI M M' V _ T' W ρ'); eauto.
  - (* CSub *)
    intros n γ Γ M γ' B c IH a ρ Hρ.
    destruct (IH ρ Hρ) as (T & HE & HL). exists T. split; [| exact HL].
    eapply E_CSub; eauto.
Qed.

Theorem function_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n) M A B q,
  semtyping.ρ_ok ρ Γ ->
  CWt γ Γ M (CAbs q A B) ->
  exists mOuter mInner γInner ρ' M' HInner,
  EvalComp γ ρ M (Closure mOuter mInner (down_env_until γInner mOuter HInner) ρ' M') /\
  forall W, semtyping.LR A W ->
  exists T, EvalComp (q .: γInner) ((mOuter W↓ W) .: ρ') M' T.
Proof.
  intros n γ Γ ρ M A B q Hρ HT.
  destruct (proj2 (fundamental n γ Γ) _ _ HT ρ Hρ) as (T & HE & HL).
  simpl in HL. destruct HL as (mO & mI & γS & γI & ρ' & M' & Hn & HI & H1 & -> & HAll).
  exists mO, mI, γI, ρ', M', HI. rewrite H1. split; [exact HE |].
  intros W HW. destruct (HAll W HW) as (T' & HE' & _). exists T'. exact HE'.
Qed.

