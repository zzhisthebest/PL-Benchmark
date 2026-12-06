From strictness.cbpv Require Import lazy_semtyping.

Require Import Coq.Logic.Eqdep_dec Coq.Arith.Peano_dec Psatz.
From Coq Require Import FunctionalExtensionality.

Definition dren {n} m (H : m <= n) : fin m -> fin n := down_env_until (fun y : fin n => y) m H.

Lemma down_dren : forall {A} n (γ : fin n -> A) m H,
  down_env_until γ m H = fun x => γ (dren m H x).
Proof.
  intros. unfold dren, down_env_until.
  generalize (eq_sym (le_minus_plus m n H)). generalize (n - m). intros k e.
  subst n. reflexivity.
Qed.

Lemma down_pi : forall {A} n (γ : fin n -> A) m H H',
  down_env_until γ m H = down_env_until γ m H'.
Proof. intros. rewrite (le_unique _ _ H H'). reflexivity. Qed.

Lemma dren_refl : forall n H (x : fin n), dren n H x = x.
Proof.
  intros. unfold dren, down_env_until.
  generalize (eq_sym (le_minus_plus n n H)). intro e.
  assert (Hk : n - n = 0) by lia. revert e. rewrite Hk. intro e.
  rewrite (UIP_refl_nat _ e). reflexivity.
Qed.

Lemma dren_S : forall n m (H : m <= S n) (H' : m <= n) x,
  dren m H x = Some (dren m H' x).
Proof.
  intros. unfold dren, down_env_until.
  generalize (eq_sym (le_minus_plus m (S n) H)).
  generalize (eq_sym (le_minus_plus m n H')).
  assert (Hk : S n - m = S (n - m)) by lia. rewrite Hk.
  generalize (n - m). intros k e1 e2. subst n.
  rewrite (UIP_refl_nat _ e2). reflexivity.
Qed.

Lemma dren_comp : forall n a b (Hab : a <= b) (Hb : b <= n) (Ha : a <= n) x,
  dren b Hb (dren a Hab x) = dren a Ha x.
Proof.
  induction n; intros.
  - destruct a; [destruct x | lia].
  - destruct (Nat.eq_dec b (S n)).
    + subst b. rewrite dren_refl. rewrite (le_unique _ _ Hab Ha). reflexivity.
    + assert (Hb' : b <= n) by lia. assert (Ha' : a <= n) by lia.
      rewrite (dren_S _ _ Hb Hb'), (dren_S _ _ Ha Ha'). f_equal. apply IHn.
Qed.

Lemma denv_refl : forall {A} n (γ : fin n -> A) H, down_env_until γ n H = γ.
Proof.
  intros. rewrite down_dren. extensionality x. rewrite dren_refl. reflexivity.
Qed.

Lemma denv_cons : forall {A} n (γ : fin n -> A) c m (H : m <= S n) (H' : m <= n),
  down_env_until (c .: γ) m H = down_env_until γ m H'.
Proof.
  intros. rewrite !down_dren. extensionality x. rewrite (dren_S _ _ H H'). reflexivity.
Qed.

Lemma denv_comp : forall {A} n (γ : fin n -> A) a b (Hab : a <= b) (Hb : b <= n) (Ha : a <= n),
  down_env_until (down_env_until γ b Hb) a Hab = down_env_until γ a Ha.
Proof.
  intros. rewrite !down_dren. extensionality x. rewrite (dren_comp _ _ _ Hab Hb Ha). reflexivity.
Qed.

Lemma ty_down_refl : forall n k (τ : Ty n k) H, down_ty_until τ n H = τ.
Proof.
  induction τ; intros; simpl; f_equal; auto. apply denv_refl.
Qed.

Lemma ty_down_up : forall n k (τ : Ty n k) q (H : n <= S n), down_ty_until (up_Ty q τ) n H = τ.
Proof.
  induction τ; intros; unfold up_Ty in *; simpl; f_equal; auto.
  rewrite (denv_cons _ _ _ _ _ (le_n n)). apply denv_refl.
Qed.

Lemma thunk_eq : forall n a b (Ha : a <= n) (Hb : b <= n) (γ : attrs n) m ρ M,
  a = b -> Thunk a m (down_env_until γ a Ha) ρ M = Thunk b m (down_env_until γ b Hb) ρ M.
Proof. intros. subst. rewrite (le_unique _ _ Ha Hb). reflexivity. Qed.

Lemma closure_eq : forall n a b (Ha : a <= n) (Hb : b <= n) (γ : attrs n) m ρ M,
  a = b -> Closure a m (down_env_until γ a Ha) ρ M = Closure b m (down_env_until γ b Hb) ρ M.
Proof. intros. subst. rewrite (le_unique _ _ Ha Hb). reflexivity. Qed.

Lemma clos_comp : forall k (C : Clos k) a b, down_clos a (down_clos b C) = down_clos (Nat.min b a) C.
Proof.
  induction C; intros; simpl; try (f_equal; auto; fail).
  - rewrite (denv_comp _ _ _ _ _ _ (Nat.le_trans _ _ _ (min_le _ _) (min_le _ _))).
    apply thunk_eq. lia.
  - rewrite (denv_comp _ _ _ _ _ _ (Nat.le_trans _ _ _ (min_le _ _) (min_le _ _))).
    apply closure_eq. lia.
Qed.

Definition is_absent {k} (C : Clos k) : bool := match C with Absent => true | _ => false end.

Lemma LR_not_absent : forall n k (τ : Ty n k) C mL γ, LR τ C mL γ -> is_absent C = false.
Proof.
  destruct τ; simpl; intros C mL γc HL.
  - subst; reflexivity.
  - destruct HL as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & ?). reflexivity.
  - destruct HL as (? & ? & -> & ?). reflexivity.
  - destruct HL as (? & [[-> ?]|[-> ?]]); reflexivity.
  - destruct HL as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & ?). reflexivity.
  - destruct HL as (? & -> & ?). reflexivity.
Qed.

Lemma denv_comp' : forall {A} n (γ : fin n -> A) a b (Hab : a <= b) (Hb : b <= n),
  down_env_until (down_env_until γ b Hb) a Hab = down_env_until γ a (Nat.le_trans _ _ _ Hab Hb).
Proof. intros. apply denv_comp. Qed.

Lemma LR_down : forall n k (τ : Ty n k) mL m (H : m <= n), mL <= m -> forall γc,
  (forall C, LR τ C mL γc -> LR (down_ty_until τ m H) (down_clos m C) mL (down_env_until γc m H)) /\
  (forall C, LR (down_ty_until τ m H) C mL (down_env_until γc m H) -> LR τ C mL γc).
Proof.
  intros n k τ mL. induction τ; intros m H HL γc; split; intros C HC; simpl in *.
  - subst. reflexivity.
  - exact HC.
  - (* thunk a *)
    destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & HLow & E1 & E2 & -> & Hev).
    simpl. subst γS.
    exists (Nat.min mO m), mI, (down_env_until (down_env_until γ mO Hn) (Nat.min mO m) (min_le mO m)), γI, ρ, M.
    assert (HI' : Nat.min mO m <= mI) by lia.
    assert (Hn' : Nat.min mO m <= m) by lia.
    assert (HLow' : mL <= Nat.min mO m) by lia.
    exists HI', Hn', HLow'.
    split; [|split; [|split; [reflexivity|]]].
    + rewrite !denv_comp'. apply down_pi.
    + rewrite <- E2, !denv_comp'. apply down_pi.
    + intros Hnl Hc. rewrite !denv_comp' in Hc.
      destruct (Hev _ Hc) as (T & HT & HLT). exists T. split; [exact HT|].
      destruct (IHτ m H HL γc) as [IHa _].
      specialize (IHa _ HLT). unfold down_comp in *. rewrite clos_comp in IHa. exact IHa.
  - (* thunk b *)
    destruct HC as (mO & mI & γS & γI & ρ & M & HI & Hn & HLow & E1 & E2 & -> & Hev).
    exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hn H), HLow.
    split; [|split; [exact E2|split; [reflexivity|]]].
    + rewrite <- E1, denv_comp'. apply down_pi.
    + intros Hnl Hc.
      specialize (Hev HL). rewrite !denv_comp' in Hev.
      rewrite (le_unique _ _ (Nat.le_trans _ _ _ HL H) Hnl) in Hev.
      destruct (Hev Hc) as (T & HT & HLT). exists T. split; [exact HT|].
      destruct (IHτ m H HL γc) as [_ IHb]. apply IHb. exact HLT.
  - destruct HC as (W1 & W2 & -> & H1 & H2). simpl. exists (down_clos m W1), (down_clos m W2).
    split; [reflexivity|]. split; [apply (IHτ1 m H HL γc)|apply (IHτ2 m H HL γc)]; assumption.
  - destruct HC as (W1 & W2 & -> & H1 & H2). exists W1, W2.
    split; [reflexivity|]. split; [apply (IHτ1 m H HL γc)|apply (IHτ2 m H HL γc)]; assumption.
  - destruct HC as (W & [[-> H1]|[-> H1]]); simpl; exists (down_clos m W); [left|right];
      split; try reflexivity; [apply (IHτ1 m H HL γc)|apply (IHτ2 m H HL γc)]; assumption.
  - destruct HC as (W & [[-> H1]|[-> H1]]); exists W; [left|right];
      split; try reflexivity; [apply (IHτ1 m H HL γc)|apply (IHτ2 m H HL γc)]; assumption.
  - (* abs a *)
    destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & HLow & E2 & -> & Hev).
    simpl. subst γS.
    assert (HI' : Nat.min mO m <= mI) by lia.
    assert (Hn' : Nat.min mO m <= m) by lia.
    assert (Hn'' : Nat.min mO m <= n) by lia.
    assert (HLow' : mL <= Nat.min mO m) by lia.
    exists (Nat.min mO m), mI, (down_env_until (down_env_until γI mO HI) (Nat.min mO m) (min_le mO m)), γI, ρ, M.
    exists Hn', HI', HLow'.
    split; [|split; [reflexivity|]].
    + rewrite !denv_comp'. apply down_pi.
    + intros W HW.
      apply (IHτ1 m H HL γc) in HW.
      assert (HW' := proj1 (IHτ1 (Nat.min mO m) Hn'' HLow' γc) _ HW).
      apply (IHτ1 (Nat.min mO m) Hn'' HLow' γc) in HW'.
      destruct (Hev _ HW') as (T & HT & HLT). exists T.
      unfold down_value, down_comp in *. rewrite clos_comp in HT.
      rewrite (Nat.min_l (Nat.min mO m) mO) in HT by lia.
      split; [exact HT|].
      destruct (IHτ2 m H HL γc) as [IHa _].
      specialize (IHa _ HLT). rewrite clos_comp in IHa. exact IHa.
  - (* abs b *)
    destruct HC as (mO & mI & γS & γI & ρ & M & Hn & HI & HLow & E2 & -> & Hev).
    exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI, HLow.
    split; [exact E2|split; [reflexivity|]].
    intros W HW.
    apply (IHτ1 m H HL γc) in HW.
    destruct (Hev _ HW) as (T & HT & HLT). exists T.
    unfold down_value, down_comp in *. rewrite clos_comp in HT.
    rewrite (Nat.min_r m mO) in HT by lia.
    split; [exact HT|].
    apply (IHτ2 m H HL γc). exact HLT.
  - destruct HC as (W & -> & H1). simpl. exists (down_clos m W). split; [reflexivity|].
    apply (IHτ m H HL γc). assumption.
  - destruct HC as (W & -> & H1). exists W. split; [reflexivity|].
    apply (IHτ m H HL γc). assumption.
Qed.

Lemma LR_weaken : forall m k (τ : Ty m k) C mL γc c q, mL <= m ->
  LR τ C mL γc -> LR (up_Ty q τ) C mL (c .: γc).
Proof.
  intros m k τ C mL γc c q HL HC.
  apply (proj2 (LR_down (S m) k (up_Ty q τ) mL m (le_S _ _ (le_n m)) HL (c .: γc))).
  rewrite ty_down_up, (denv_cons _ _ _ _ _ (le_n m)), denv_refl. exact HC.
Qed.

Lemma LR_self_down : forall m k (τ : Ty m k) C mL γc, mL <= m ->
  LR τ C mL γc -> LR τ (down_clos m C) mL γc.
Proof.
  intros m k τ C mL γc HL HC.
  pose proof (proj1 (LR_down m k τ mL m (le_n m) HL γc) C HC) as H.
  rewrite ty_down_refl, denv_refl in H. exact H.
Qed.

Lemma LR_down_cons : forall m k (τ : Ty (S m) k) C mL γc c H, mL <= m ->
  LR τ C mL (c .: γc) -> LR (down_ty_until τ m H) (down_clos m C) mL γc.
Proof.
  intros m k τ C mL γc c H HL HC.
  pose proof (proj1 (LR_down (S m) k τ mL m H HL (c .: γc)) C HC) as H'.
  rewrite (denv_cons _ _ _ _ _ (le_n m)), denv_refl in H'. exact H'.
Qed.

Lemma LR_down_cons2 : forall m k (τ : Ty (S (S m)) k) C mL γc c1 c2 H, mL <= m ->
  LR τ C mL (c1 .: (c2 .: γc)) -> LR (down_ty_until τ m H) (down_clos m C) mL γc.
Proof.
  intros m k τ C mL γc c1 c2 H HL HC.
  pose proof (proj1 (LR_down (S (S m)) k τ mL m H HL (c1 .: (c2 .: γc))) C HC) as H'.
  rewrite (denv_cons _ _ _ _ _ (le_S _ _ (le_n m))), (denv_cons _ _ _ _ _ (le_n m)), denv_refl in H'.
  exact H'.
Qed.

Lemma stricter_iff : forall c1 c2, c1 S<= c2 <-> (c1 = Lazy -> c2 = Lazy).
Proof. destruct c1, c2; simpl; intuition discriminate. Qed.

Lemma add_lazy_l : forall n (γ1 γ2 : attrs n) j, (γ1 γ+ γ2) j = Lazy -> γ1 j = Lazy.
Proof. unfold attr_vector_add. intros. destruct (γ1 j), (γ2 j); simpl in *; congruence. Qed.

Lemma add_lazy_r : forall n (γ1 γ2 : attrs n) j, (γ1 γ+ γ2) j = Lazy -> γ2 j = Lazy.
Proof. unfold attr_vector_add. intros. destruct (γ1 j), (γ2 j); simpl in *; congruence. Qed.

Definition Inv n0 {m} (Hm : n0 <= m) (γc γ : attrs m) (ρ : env m) (Γ : context m) :=
  ρ_ok γc ρ Γ n0 γc /\ γc γS<= γ /\ (forall j, γc j = Lazy -> exists x, j = dren n0 Hm x).

Lemma Inv_sub : forall n0 m (Hm : n0 <= m) γc γ γ' ρ Γ,
  Inv n0 Hm γc γ ρ Γ -> (forall j, γ j = Lazy -> γ' j = Lazy) -> Inv n0 Hm γc γ' ρ Γ.
Proof.
  intros n0 m Hm γc γ γ' ρ Γ (H1 & H2 & H3) Hs. split; [|split]; auto.
  intro j. apply stricter_iff. intro Hj. apply Hs. apply (proj1 (stricter_iff _ _) (H2 j)). exact Hj.
Qed.

Lemma Inv_ext : forall n0 m (Hm : n0 <= m) (Hm' : n0 <= S m) γc γ γ2 ρ Γ A W q,
  Inv n0 Hm γc γ ρ Γ -> (forall j, γ j = Lazy -> γ2 j = Lazy) -> LR A W n0 γc ->
  Inv n0 Hm' (Strict .: γc) (q .: γ2) (W .: ρ) (ctx_insert A Γ).
Proof.
  intros n0 m Hm Hm' γc γ γ2 ρ Γ A W q (H1 & H2 & H3) Hs HW. split; [|split].
  - intros [j|] Hj; simpl in *; unfold ctx_insert; simpl.
    + apply LR_weaken; [exact Hm|]. apply H1. exact Hj.
    + apply LR_weaken; [exact Hm|]. exact HW.
  - intros [j|]; simpl; [|exact I].
    apply stricter_iff. intro Hj. apply Hs. apply (proj1 (stricter_iff _ _) (H2 j)). exact Hj.
  - intros [j|] Hj; simpl in *; [|discriminate].
    destruct (H3 j Hj) as [x ->]. exists x. symmetry. apply dren_S.
Qed.

Lemma Inv_dist : forall n0 m (Hm : n0 <= m) γc γ ρ Γ,
  Inv n0 Hm γc γ ρ Γ -> forall Hnl, down_env_until γc n0 Hnl γS<= down_env_until γ n0 Hnl.
Proof.
  intros n0 m Hm γc γ ρ Γ (H1 & H2 & H3) Hnl x. rewrite !down_dren. apply H2.
Qed.

Scheme VWt_mut := Induction for VWt Sort Prop
  with CWt_mut := Induction for CWt Sort Prop.

Combined Scheme wt_mut from VWt_mut, CWt_mut.
Lemma fin_eqb_iff : forall n (a b : fin n), fin_eqb a b = true <-> a = b.
Proof.
  induction n; intros a b; [destruct a|].
  destruct a as [a|], b as [b|]; simpl; split; intro H; try discriminate; try reflexivity.
  - destruct (fin_eqb a b) eqn:E; try discriminate. apply IHn in E. subst. reflexivity.
  - injection H as ->. assert (fin_eqb b b = true) by (apply IHn; reflexivity). rewrite H. reflexivity.
Qed.


Definition PV n0 m (γ : attrs m) (Γ : context m) (V : Val m) (A : ValTy m) :=
  forall (Hm : n0 <= m) γc ρ, Inv n0 Hm γc γ ρ Γ -> exists W, EvalVal γ ρ V W /\ LR A W n0 γc.

Definition PC n0 m (γ : attrs m) (Γ : context m) (M : Comp m) (B : CompTy m) :=
  forall (Hm : n0 <= m) γc ρ, Inv n0 Hm γc γ ρ Γ -> exists T, EvalComp γ ρ M T /\ LR B T n0 γc.

Lemma fundamental : forall n0 m γ Γ,
  (forall V A, @VWt m γ Γ V A -> PV n0 m γ Γ V A) /\
  (forall M B, @CWt m γ Γ M B -> PC n0 m γ Γ M B).
Proof.
  intros n0 m0 γ0 Γ0. revert m0 γ0 Γ0.
  apply (wt_mut (fun m γ Γ V A _ => PV n0 m γ Γ V A) (fun m γ Γ M B _ => PC n0 m γ Γ M B));
    unfold PV, PC.
  - (* Var *)
    intros m γ Γ i A e e0 Hm γc ρ HI. subst.
    assert (Hstr : (lazyvector <- Strict @ i) i = Strict).
    { unfold env_set. rewrite (proj2 (fin_eqb_iff _ i i) eq_refl). reflexivity. }
    destruct HI as (H1 & H2 & H3).
    assert (Hc : γc i <> Lazy).
    { intro Hl. pose proof (proj1 (stricter_iff _ _) (H2 i) Hl) as Hx. rewrite Hstr in Hx. discriminate. }
    pose proof (H1 i Hc) as HL.
    exists (ρ i). split; [|exact HL].
    apply E_Var; [reflexivity|reflexivity|].
    intro Habs. pose proof (LR_not_absent _ _ _ _ _ _ HL) as Hn. rewrite Habs in Hn. discriminate.
  - (* Unit *)
    intros m γ Γ e Hm γc ρ HI. exists Unit. split; [apply E_Unit; exact e|reflexivity].
  - (* Thunk *)
    intros m γ Γ γ' M B c IH e Hm γc ρ HI. subst γ.
    exists (Thunk m m (down_env_until γ' m (le_n m)) ρ M). split; [apply E_Thunk; reflexivity|].
    simpl. exists m, m, (down_env_until γ' m (le_n m)), γ', ρ, M, (le_n m), (le_n m), Hm.
    split; [reflexivity|]. split; [apply down_pi|]. split; [reflexivity|].
    intros Hnl Hc.
    assert (HI' : Inv n0 Hm γc γ' ρ Γ).
    { destruct HI as (H1 & H2 & H3). split; [exact H1|split; [|exact H3]].
      intro j. apply stricter_iff. intro Hj. destruct (H3 j Hj) as [x ->].
      specialize (Hc x). rewrite !down_dren in Hc. cbv beta in Hc.
      rewrite (le_unique _ _ Hnl Hm) in Hc. apply (proj1 (stricter_iff _ _) Hc). exact Hj. }
    destruct (IH Hm γc ρ HI') as (T & HT & HLT). exists T. split; [exact HT|].
    apply LR_self_down; [exact Hm|exact HLT].
  - (* Pair *)
    intros m γ Γ γ1 γ2 V1 V2 A1 A2 v IH1 v0 IH2 e Hm γc ρ HI. subst γ.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (W1 & HW1 & HL1).
    destruct (IH2 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_r _ _ _))) as (W2 & HW2 & HL2).
    exists (Pair W1 W2). split; [eapply E_VPair; [exact HW1|exact HW2|reflexivity]|].
    simpl. exists W1, W2. auto.
  - (* Inl *)
    intros m γ Γ V1 A1 A2 v IH Hm γc ρ HI.
    destruct (IH Hm γc ρ HI) as (W & HW & HL).
    exists (Inl W). split; [apply E_Inl; exact HW|]. simpl. exists W. left. auto.
  - (* Inr *)
    intros m γ Γ V2 A1 A2 v IH Hm γc ρ HI.
    destruct (IH Hm γc ρ HI) as (W & HW & HL).
    exists (Inr W). split; [apply E_Inr; exact HW|]. simpl. exists W. right. auto.
  - (* Ret *)
    intros m γ Γ V A v IH Hm γc ρ HI.
    destruct (IH Hm γc ρ HI) as (W & HW & HL).
    exists (Return W). split; [apply E_Ret; exact HW|]. simpl. exists W. auto.
  - (* Let *)
    intros m γ Γ q M M' A B B' γ1 γ2 c IH1 c0 IH2 e e0 Hm γc ρ HI. subst γ B.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (T1 & HT1 & HL1).
    simpl in HL1. destruct HL1 as (W & -> & HW).
    destruct (IH2 (le_S _ _ Hm) (Strict .: γc) (W .: ρ)
      (Inv_ext n0 m Hm (le_S _ _ Hm) γc _ γ2 ρ Γ A W q HI (add_lazy_r _ _ _) HW)) as (T' & HT' & HL').
    exists (down_clos m T'). split.
    + eapply E_LetRet; [exact HT1|exact HT'|reflexivity|reflexivity].
    + unfold down_compTy_until. eapply LR_down_cons; [exact Hm|exact HL'].
  - (* Force *)
    intros m γ Γ V B γ1 γ2 v IH e Hm γc ρ HI. subst γ.
    destruct (IH Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (W & HW & HLW).
    simpl in HLW.
    destruct HLW as (mO & mI & γS & γI & ρ' & M & HInn & Hn & HLow & E1 & E2 & -> & Hev).
    destruct (Hev Hm) as (T & HT & HLT).
    { apply (Inv_dist _ _ Hm _ _ _ _ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_r _ _ _))). }
    exists (down_clos mO T). split; [|exact HLT].
    eapply E_Force with (γ2'' := γ2); [exact HW|exact HT|exact E2|exact E1|reflexivity|reflexivity].
  - (* Seq *)
    intros m γ Γ V M B γ1 γ2 v IH1 c IH2 e Hm γc ρ HI. subst γ.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (W & HW & HLW).
    simpl in HLW. subst W.
    destruct (IH2 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_r _ _ _))) as (T & HT & HLT).
    exists T. split; [|exact HLT]. eapply E_Seq; [exact HW|exact HT|reflexivity].
  - (* Split *)
    intros m γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IH1 c IH2 e e0 Hm γc ρ HI. subst γ B.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (W & HW & HLW).
    simpl in HLW. destruct HLW as (W1 & W2 & -> & HL1 & HL2).
    pose proof (Inv_ext n0 m Hm (le_S _ _ Hm) γc _ γ2 ρ Γ A2 W2 q2 HI (add_lazy_r _ _ _) HL2) as HI2.
    pose proof (Inv_ext n0 (S m) (le_S _ _ Hm) (le_S _ _ (le_S _ _ Hm)) (Strict .: γc) _ (q2 .: γ2)
                  (W2 .: ρ) (ctx_insert A2 Γ) (Lazy A↑ A1) W1 q1 HI2 (fun j h => h)
                  (LR_weaken _ _ _ _ _ _ Strict Lazy Hm HL1)) as HI1.
    destruct (IH2 _ _ _ HI1) as (T' & HT' & HL').
    exists (down_clos m T'). split.
    + eapply E_Split; [exact HW|exact HT'|reflexivity|reflexivity].
    + unfold down_compTy_until. eapply LR_down_cons2; [exact Hm|exact HL'].
  - (* Case *)
    intros m γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IH1 c IH2 c0 IH3 e e0 e1 Hm γc ρ HI. subst γ.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (W & HW & HLW).
    simpl in HLW. destruct HLW as (W' & [[-> HL]|[-> HL]]).
    + destruct (IH2 (le_S _ _ Hm) (Strict .: γc) (W' .: ρ)
        (Inv_ext n0 m Hm (le_S _ _ Hm) γc _ γ2 ρ Γ A1 W' q1 HI (add_lazy_r _ _ _) HL)) as (T' & HT' & HL').
      exists (down_clos m T'). split.
      * eapply E_Casel; [exact HW|exact HT'|reflexivity|reflexivity].
      * rewrite e0. unfold down_compTy_until. eapply LR_down_cons; [exact Hm|exact HL'].
    + destruct (IH3 (le_S _ _ Hm) (Strict .: γc) (W' .: ρ)
        (Inv_ext n0 m Hm (le_S _ _ Hm) γc _ γ2 ρ Γ A2 W' q2 HI (add_lazy_r _ _ _) HL)) as (T' & HT' & HL').
      exists (down_clos m T'). split.
      * eapply E_Caser; [exact HW|exact HT'|reflexivity|reflexivity].
      * rewrite e1. unfold down_compTy_until. eapply LR_down_cons; [exact Hm|exact HL'].
  - (* Abs *)
    intros m γ Γ q M A B B' c IH e Hm γc ρ HI. subst B.
    exists (Closure m m γ ρ M). split; [apply E_Abs|].
    simpl. exists m, m, γ, γ, ρ, M, (le_n m), (le_n m), Hm.
    split; [apply denv_refl|split; [reflexivity|]].
    intros W HW.
    pose proof (LR_self_down _ _ _ _ _ _ Hm HW) as HW'.
    destruct (IH (le_S _ _ Hm) (Strict .: γc) (down_clos m W .: ρ)
      (Inv_ext n0 m Hm (le_S _ _ Hm) γc γ γ ρ Γ A _ q HI (fun j h => h) HW')) as (T & HT & HLT).
    exists T. split; [exact HT|].
    unfold down_compTy_until. eapply LR_down_cons; [exact Hm|exact HLT].
  - (* App *)
    intros m γ Γ M q V γ1 γ2 A B c IH1 v IH2 e Hm γc ρ HI. subst γ.
    destruct (IH1 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_l _ _ _))) as (T1 & HT1 & HL1).
    simpl in HL1.
    destruct HL1 as (mO & mI & γS & γI & ρ' & M' & Hn & HInn & HLow & E2 & -> & Hev).
    destruct (IH2 Hm γc ρ (Inv_sub _ _ _ _ _ _ _ _ HI (add_lazy_r _ _ _))) as (W & HW & HLW).
    destruct (Hev W HLW) as (T' & HT' & HLT').
    exists (down_clos mO T'). split; [|exact HLT'].
    eapply E_AppAbs; [exact HT1|exact HW|symmetry; exact E2|exact HT'|reflexivity|reflexivity].
  - (* CSub *)
    intros m γ Γ M γ' B c IH a Hm γc ρ HI.
    assert (HI' : Inv n0 Hm γc γ' ρ Γ).
    { apply (Inv_sub _ _ _ _ _ _ _ _ HI). intros j h. specialize (a j). rewrite h in a.
      destruct (γ' j); simpl in a; [reflexivity|contradiction|contradiction]. }
    destruct (IH Hm γc ρ HI') as (T & HT & HLT).
    exists T. split; [|exact HLT]. eapply E_CSub; [exact HT|exact a].
Qed.

Theorem lazy_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n),
  ρ_ok γ ρ Γ n γ ->
  forall i, γ i = Lazy ->
  (forall V A, VWt γ Γ V A ->
    exists W, EvalVal γ (ρ <- Absent @ i) V W) /\
  (forall M B, CWt γ Γ M B ->
    exists T, EvalComp γ (ρ <- Absent @ i) M T).
Proof.
  intros n γ Γ ρ Hok i Hi.
  assert (HI : forall γ', γ γS<= γ' -> Inv n (le_n n) γ γ' (ρ <- Absent @ i) Γ).
  { intros γ' Hs. split; [|split; [exact Hs|]].
    - intros j Hj. unfold env_set.
      destruct (fin_eqb i j) eqn:E.
      + apply fin_eqb_iff in E. subst j. contradiction.
      + apply Hok. exact Hj.
    - intros j _. exists j. symmetry. apply dren_refl. }
  assert (Hrefl : γ γS<= γ) by (intro j; apply stricter_iff; auto).
  destruct (fundamental n n γ Γ) as [FV FC]. split.
  - intros V A HV. destruct (FV _ _ HV (le_n n) γ _ (HI γ Hrefl)) as (W & HW & _). eauto.
  - intros M B HM. destruct (FC _ _ HM (le_n n) γ _ (HI γ Hrefl)) as (T & HT & _). eauto.
Qed.

