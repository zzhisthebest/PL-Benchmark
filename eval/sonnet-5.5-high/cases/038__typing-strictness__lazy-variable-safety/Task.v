From strictness.cbpv Require Import lazy_semtyping.
Require Import Psatz.
From Stdlib Require Import FunctionalExtensionality.

(** ---------- position of an index and embeddings between scopes ---------- *)

Fixpoint toNat {n} : fin n -> nat :=
  match n return fin n -> nat with
  | 0 => fun _ => 0
  | S m => fun i => match i with None => 0 | Some i' => S (toNat i') end
  end.

Lemma toNat_inj : forall n (i j : fin n), toNat i = toNat j -> i = j.
Proof.
  induction n; intros i j H.
  - destruct i.
  - destruct i as [i|], j as [j|]; simpl in H; try discriminate; auto.
    f_equal. apply IHn. congruence.
Qed.

Lemma shift_p_toNat : forall k n (j : fin n), toNat (shift_p k j) = k + toNat j.
Proof.
  induction k; intros; simpl; auto.
Qed.

Lemma eq_rect_toNat : forall a b (e : a = b) (x : fin a), toNat (eq_rect a fin x b e) = toNat x.
Proof. intros. destruct e. reflexivity. Qed.

Lemma eq_rect_r_fin : forall B (a b : nat) (e : a = b) (f : fin b -> B) (x : fin a),
  eq_rect_r (fun n0 => fin n0 -> B) f e x = f (eq_rect a fin x b e).
Proof. intros. destruct e. reflexivity. Qed.

Definition emb {n m} (H : m <= n) : fin m -> fin n := down_env_until (fun i : fin n => i) m H.

Lemma down_emb : forall A n m (H : m <= n) (γ : fin n -> A) j,
  down_env_until γ m H j = γ (emb H j).
Proof.
  intros. unfold emb, down_env_until, down_env_until', ren_env.
  rewrite !eq_rect_r_fin. reflexivity.
Qed.

Lemma emb_toNat : forall n m (H : m <= n) j, toNat (emb H j) = (n - m) + toNat j.
Proof.
  intros. unfold emb, down_env_until, down_env_until', ren_env.
  rewrite eq_rect_r_fin. rewrite eq_rect_toNat. apply shift_p_toNat.
Qed.

Lemma emb_id : forall n (H : n <= n) j, emb H j = j.
Proof.
  intros. apply toNat_inj. rewrite emb_toNat. lia.
Qed.

Lemma emb_trans : forall n m l (H1 : m <= n) (H2 : l <= m) (H3 : l <= n) j,
  emb H1 (emb H2 j) = emb H3 j.
Proof.
  intros. apply toNat_inj. rewrite !emb_toNat. lia.
Qed.

Lemma emb_S : forall n m (H : m <= n) (H' : m <= S n) j, emb H' j = Some (emb H j).
Proof.
  intros. apply toNat_inj. rewrite emb_toNat. cbn [toNat]. rewrite emb_toNat. lia.
Qed.

Lemma emb_irrel : forall n m (H H' : m <= n) j, emb H j = emb H' j.
Proof. intros. apply toNat_inj. rewrite !emb_toNat. lia. Qed.

Lemma down_id : forall A n (γ : fin n -> A) (H : n <= n), down_env_until γ n H = γ.
Proof. intros. extensionality j. rewrite down_emb, emb_id. reflexivity. Qed.

Lemma down_irrel : forall A n m (γ : fin n -> A) (H H' : m <= n),
  down_env_until γ m H = down_env_until γ m H'.
Proof. intros. extensionality j. rewrite !down_emb, (emb_irrel _ _ H H'). reflexivity. Qed.

Lemma down_down : forall A n m l (γ : fin n -> A) (H1 : m <= n) (H2 : l <= m) (H3 : l <= n),
  down_env_until (down_env_until γ m H1) l H2 = down_env_until γ l H3.
Proof.
  intros. extensionality j. rewrite !down_emb. rewrite (emb_trans _ _ _ H1 H2 H3). reflexivity.
Qed.

Lemma down_cons : forall A n m (q : A) (γ : fin n -> A) (H : m <= n) (H' : m <= S n),
  down_env_until (q .: γ) m H' = down_env_until γ m H.
Proof.
  intros. extensionality j. rewrite !down_emb. rewrite (emb_S _ _ H H'). reflexivity.
Qed.

(** ---------- closures and scoping ---------- *)

Lemma Thunk_eq : forall a b (e : a = b) mi N (X : attrs N) (Pa : a <= N) (Pb : b <= N) ρ M,
  Thunk a mi (down_env_until X a Pa) ρ M = Thunk b mi (down_env_until X b Pb) ρ M.
Proof. intros. subst b. rewrite (down_irrel _ _ _ X Pa Pb). reflexivity. Qed.

Lemma Closure_eq : forall a b (e : a = b) mi N (X : attrs N) (Pa : a <= N) (Pb : b <= N) ρ M,
  Closure a mi (down_env_until X a Pa) ρ M = Closure b mi (down_env_until X b Pb) ρ M.
Proof. intros. subst b. rewrite (down_irrel _ _ _ X Pa Pb). reflexivity. Qed.

Lemma down_clos_down : forall k (C : Clos k) a b,
  down_clos a (down_clos b C) = down_clos (min b a) C.
Proof.
  induction C; intros a b; try reflexivity.
  - simpl. rewrite (down_down _ _ _ _ γ' _ _ (ltac:(lia) : min (min mOuter b) a <= mOuter)).
    apply Thunk_eq. lia.
  - simpl. rewrite IHC1, IHC2. reflexivity.
  - simpl. rewrite IHC. reflexivity.
  - simpl. rewrite IHC. reflexivity.
  - simpl. rewrite IHC. reflexivity.
  - simpl. rewrite (down_down _ _ _ _ γ' _ _ (ltac:(lia) : min (min mOuter b) a <= mOuter)).
    apply Closure_eq. lia.
Qed.

Lemma LR_scoped : forall n k (τ : Ty n k) C m γC, LR τ C m γC ->
  forall a, down_clos a C = down_clos (min a n) C.
Proof.
  induction τ; intros C m γC H a; cbn [LR] in H.
  - subst. reflexivity.
  - destruct H as (mO & mI & gS & gI & ρ & M & HI & Hn & HL & e1 & e2 & -> & cond).
    simpl. apply Thunk_eq. lia.
  - destruct H as (W1 & W2 & -> & H1 & H2). simpl.
    erewrite (IHτ1 _ _ _ H1), (IHτ2 _ _ _ H2). reflexivity.
  - destruct H as (W & [(-> & H) | (-> & H)]); simpl.
    + erewrite (IHτ1 _ _ _ H). reflexivity.
    + erewrite (IHτ2 _ _ _ H). reflexivity.
  - destruct H as (mO & mI & gS & gI & ρ & M & Hn & HI & HL & e2 & -> & body).
    simpl. apply Closure_eq. lia.
  - destruct H as (W & -> & H). simpl. erewrite (IHτ _ _ _ H). reflexivity.
Qed.

Lemma down_down_ : forall A n m l (γ : fin n -> A) (H1 : m <= n) (H2 : l <= m),
  down_env_until (down_env_until γ m H1) l H2 = down_env_until γ l (Nat.le_trans _ _ _ H2 H1).
Proof. intros. apply down_down. Qed.

Definition SS {n} (γC γ : attrs n) m (H : m <= n) :=
  down_env_until γC m H γS<= down_env_until γ m H.

Lemma SS_irrel : forall n (γC γ : attrs n) m (H H' : m <= n), SS γC γ m H -> SS γC γ m H'.
Proof.
  intros. unfold SS in *. rewrite (down_irrel _ _ _ γC H' H), (down_irrel _ _ _ γ H' H). exact H0.
Qed.

Lemma SS_down : forall n (γC γ : attrs n) n' (H : n' <= n) m (Hm : m <= n'),
  SS (down_env_until γC n' H) (down_env_until γ n' H) m Hm <-> SS γC γ m (Nat.le_trans _ _ _ Hm H).
Proof.
  intros. unfold SS. rewrite !down_down_. tauto.
Qed.

Lemma ty_down_id : forall n k (τ : Ty n k) (H : n <= n), down_ty_until τ n H = τ.
Proof.
  induction τ; intros H; simpl; try reflexivity.
  - rewrite down_id, IHτ. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ. reflexivity.
Qed.

Lemma ty_down_up : forall n k (τ : Ty n k) qq (H : n <= S n),
  down_ty_until (map_Ty (fun γ => qq .: γ) τ) n H = τ.
Proof.
  induction τ; intros qq H; simpl; try reflexivity.
  - rewrite (down_cons _ _ _ qq γ (Nat.le_refl n) H), down_id, IHτ. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ1, IHτ2. reflexivity.
  - rewrite IHτ. reflexivity.
Qed.

Lemma LR_down : forall n k (τ : Ty n k) (n' : nat) (H : n' <= n),
  (forall C m γC (Hm : m <= n'), LR τ C m γC ->
     LR (down_ty_until τ n' H) (down_clos n' C) m (down_env_until γC n' H)) /\
  (forall C m γC (Hm : m <= n'), LR (down_ty_until τ n' H) C m (down_env_until γC n' H) ->
     LR τ C m γC).
Proof.
  induction τ; intros n' H; split; intros C m γC Hm HLR;
    cbn [LR down_ty_until] in *.
  - subst. reflexivity.
  - exact HLR.
  - destruct HLR as (mO & mI & gS & gI & ρ & M & HI & Hn & HL & e1 & e2 & -> & cond).
    subst gS.
    assert (P1 : min mO n' <= mI) by lia.
    assert (P2 : min mO n' <= n') by lia.
    assert (P3 : m <= min mO n') by lia.
    destruct (IHτ n' H) as [IHa IHb].
    exists (min mO n'), mI, (down_env_until (down_env_until γ mO Hn) (min mO n') (min_le mO n')),
      gI, ρ, M, P1, P2, P3.
    refine (conj _ (conj _ (conj eq_refl _))).
    + rewrite !down_down_. apply down_irrel.
    + rewrite <- e2, !down_down_. apply down_irrel.
    + intros Hnl prem.
      destruct (cond (Nat.le_trans _ _ _ Hm H)
        (proj1 (SS_down _ _ _ _ H _ Hm) (SS_irrel _ _ _ _ _ _ prem))) as (T & HT & HLT).
      exists T. split; [exact HT |].
      generalize (IHa _ _ _ Hm HLT). unfold down_comp. rewrite down_clos_down. exact (fun x => x).
  - destruct HLR as (mO & mI & gS & gI & ρ & M & HI & Hn & HL & e1 & e2 & -> & cond).
    destruct (IHτ n' H) as [IHa IHb].
    exists mO, mI, gS, gI, ρ, M, HI, (Nat.le_trans _ _ _ Hn H), HL.
    refine (conj _ (conj _ (conj eq_refl _))).
    + rewrite <- e1, down_down_. apply down_irrel.
    + exact e2.
    + intros Hnl prem.
      destruct (cond Hm (proj2 (SS_down _ _ _ _ H _ Hm) (SS_irrel _ _ _ _ _ _ prem))) as (T & HT & HLT).
      exists T. split; [exact HT |]. exact (IHb _ _ _ Hm HLT).
  - destruct HLR as (W1 & W2 & -> & h1 & h2).
    exists (down_clos n' W1), (down_clos n' W2). refine (conj eq_refl (conj _ _)).
    + exact (proj1 (IHτ1 n' H) _ _ _ Hm h1).
    + exact (proj1 (IHτ2 n' H) _ _ _ Hm h2).
  - destruct HLR as (W1 & W2 & -> & h1 & h2).
    exists W1, W2. refine (conj eq_refl (conj _ _)).
    + exact (proj2 (IHτ1 n' H) _ _ _ Hm h1).
    + exact (proj2 (IHτ2 n' H) _ _ _ Hm h2).
  - destruct HLR as (W & [(-> & h) | (-> & h)]).
    + exists (down_clos n' W). left. exact (conj eq_refl (proj1 (IHτ1 n' H) _ _ _ Hm h)).
    + exists (down_clos n' W). right. exact (conj eq_refl (proj1 (IHτ2 n' H) _ _ _ Hm h)).
  - destruct HLR as (W & [(-> & h) | (-> & h)]).
    + exists W. left. exact (conj eq_refl (proj2 (IHτ1 n' H) _ _ _ Hm h)).
    + exists W. right. exact (conj eq_refl (proj2 (IHτ2 n' H) _ _ _ Hm h)).
  - destruct HLR as (mO & mI & gS & gI & ρ & M & Hn & HI & HL & e2 & -> & body).
    subst gS.
    assert (P1 : min mO n' <= mI) by lia.
    assert (P2 : min mO n' <= n') by lia.
    assert (P3 : m <= min mO n') by lia.
    destruct (IHτ1 n' H) as [IHa1 IHb1], (IHτ2 n' H) as [IHa2 IHb2].
    exists (min mO n'), mI, (down_env_until (down_env_until gI mO HI) (min mO n') (min_le mO n')),
      gI, ρ, M, P2, P1, P3.
    refine (conj _ (conj eq_refl _)).
    + rewrite !down_down_. apply down_irrel.
    + intros W' hW'.
      destruct (body W' (IHb1 _ _ _ Hm hW')) as (T & HT & HLT).
      exists T. split.
      * unfold down_value in *.
        rewrite <- (LR_scoped _ _ _ _ _ _ hW' mO). exact HT.
      * generalize (IHa2 _ _ _ Hm HLT). unfold down_comp. rewrite down_clos_down. exact (fun x => x).
  - destruct HLR as (mO & mI & gS & gI & ρ & M & Hn & HI & HL & e2 & -> & body).
    destruct (IHτ1 n' H) as [IHa1 IHb1], (IHτ2 n' H) as [IHa2 IHb2].
    exists mO, mI, gS, gI, ρ, M, (Nat.le_trans _ _ _ Hn H), HI, HL.
    refine (conj e2 (conj eq_refl _)).
    intros W hW.
    destruct (body _ (IHa1 _ _ _ Hm hW)) as (T & HT & HLT).
    exists T. split.
    + unfold down_value in *. rewrite down_clos_down, (Nat.min_r _ _ Hn) in HT. exact HT.
    + exact (IHb2 _ _ _ Hm HLT).
  - destruct HLR as (W & -> & h).
    exists (down_clos n' W). exact (conj eq_refl (proj1 (IHτ n' H) _ _ _ Hm h)).
  - destruct HLR as (W & -> & h).
    exists W. exact (conj eq_refl (proj2 (IHτ n' H) _ _ _ Hm h)).
Qed.

Lemma SS_cons : forall n x qq (γC γ : attrs n) m (H : m <= n) (H' : m <= S n),
  SS (x .: γC) (qq .: γ) m H' <-> SS γC γ m H.
Proof.
  intros. unfold SS. rewrite (down_cons _ _ _ x γC H H'), (down_cons _ _ _ qq γ H H'). tauto.
Qed.

Definition isAbs {k} (C : Clos k) : Prop := match C with Absent => True | _ => False end.

Lemma LR_not_isAbs : forall n k (A : Ty n k) C m γC, LR A C m γC -> ~ isAbs C.
Proof.
  intros n k A. destruct A; intros C m γC H; cbn [LR] in H.
  - subst. intro h. exact h.
  - destruct H as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & ?). intro h. exact h.
  - destruct H as (? & ? & -> & ?). intro h. exact h.
  - destruct H as (? & [(-> & ?) | (-> & ?)]); intro h; exact h.
  - destruct H as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & ?). intro h. exact h.
  - destruct H as (? & -> & ?). intro h. exact h.
Qed.

Lemma LR_not_absent : forall n (A : ValTy n) C m γC, LR A C m γC -> C <> Absent.
Proof.
  intros n A C m γC H e. apply (LR_not_isAbs _ _ _ _ _ _ H). rewrite e. exact I.
Qed.

Lemma LR_self_down : forall n k (τ : Ty n k) C m γC, m <= n -> LR τ C m γC ->
  LR τ (down_clos n C) m γC.
Proof.
  intros. generalize (proj1 (LR_down n k τ n (Nat.le_refl n)) C m γC H H0).
  rewrite ty_down_id, down_id. exact (fun x => x).
Qed.

Lemma LR_down_up : forall n k (τ : Ty n k) qq x W m γC, m <= n ->
  LR (map_Ty (fun γ => qq .: γ) τ) W m (x .: γC) -> LR τ (down_clos n W) m γC.
Proof.
  intros. generalize (proj1 (LR_down (S n) k (map_Ty (fun γ => qq .: γ) τ) n (Nat.le_succ_diag_r n)) W m (x .: γC) H H0).
  rewrite ty_down_up, (down_cons _ _ _ x γC (Nat.le_refl n) (Nat.le_succ_diag_r n)), down_id.
  exact (fun x => x).
Qed.

Lemma LR_up : forall n k (τ : Ty n k) qq x C m γC, m <= n -> LR τ C m γC ->
  LR (map_Ty (fun γ => qq .: γ) τ) C m (x .: γC).
Proof.
  induction τ; intros qq x C m γC Hm HLR; cbn [LR map_Ty] in *.
  - exact HLR.
  - destruct HLR as (mO & mI & gS & gI & ρ & M & HI & Hn & HL & e1 & e2 & -> & cond).
    exists mO, mI, gS, gI, ρ, M, HI, (le_S _ _ Hn), HL.
    refine (conj _ (conj e2 (conj eq_refl _))).
    + rewrite <- e1. exact (down_cons _ _ _ qq γ Hn _).
    + intros Hnl prem.
      destruct (cond (Nat.le_trans _ _ _ HL Hn) (proj1 (SS_cons _ _ _ _ _ _ (Nat.le_trans _ _ _ HL Hn) Hnl) prem))
        as (T & HT & HLT).
      exists T. split; [exact HT |]. exact (IHτ qq x _ _ _ Hm HLT).
  - destruct HLR as (W1 & W2 & -> & h1 & h2).
    exists W1, W2. exact (conj eq_refl (conj (IHτ1 qq x _ _ _ Hm h1) (IHτ2 qq x _ _ _ Hm h2))).
  - destruct HLR as (W & [(-> & h) | (-> & h)]).
    + exists W. left. exact (conj eq_refl (IHτ1 qq x _ _ _ Hm h)).
    + exists W. right. exact (conj eq_refl (IHτ2 qq x _ _ _ Hm h)).
  - destruct HLR as (mO & mI & gS & gI & ρ & M & Hn & HI & HL & e2 & -> & body).
    exists mO, mI, gS, gI, ρ, M, (le_S _ _ Hn), HI, HL.
    refine (conj e2 (conj eq_refl _)).
    intros W hW.
    generalize (LR_down_up _ _ _ _ _ _ _ _ Hm hW). intros hW'.
    destruct (body _ hW') as (T & HT & HLT).
    exists T. split.
    + unfold down_value in *. rewrite down_clos_down, (Nat.min_r _ _ Hn) in HT. exact HT.
    + exact (IHτ2 qq x _ _ _ Hm HLT).
  - destruct HLR as (W & -> & h).
    exists W. exact (conj eq_refl (IHτ qq x _ _ _ Hm h)).
Qed.

(** ---------- attributes ---------- *)

Lemma attr_S_refl : forall a, a S<= a.
Proof. intros []; exact I. Qed.

Lemma attr_S_trans : forall a b c, a S<= b -> b S<= c -> a S<= c.
Proof. intros [] [] []; cbn; tauto. Qed.

Lemma attr_S_le : forall a b c, a S<= b -> b C<= c -> a S<= c.
Proof. intros [] [] []; cbn; tauto. Qed.

Lemma attr_add_S1 : forall a b, (a C+ b) S<= a.
Proof. intros [] []; cbn; exact I. Qed.

Lemma attr_add_S2 : forall a b, (a C+ b) S<= b.
Proof. intros [] []; cbn; exact I. Qed.

Lemma attr_add_Lazy : forall a b, (a C+ b) = Lazy -> a = Lazy /\ b = Lazy.
Proof. intros [] []; cbn; try discriminate; auto. Qed.

Lemma SS_refl : forall n (γ : attrs n) m (H : m <= n), SS γ γ m H.
Proof. intros. unfold SS, attr_vector_stricter. intros j. apply attr_S_refl. Qed.

Lemma SS_full : forall n (γC γ γ' : attrs n) m (H : m <= n),
  SS γC γ m H -> (forall i, γ i S<= γ' i) -> SS γC γ' m H.
Proof.
  intros. unfold SS, attr_vector_stricter in *. intros j. specialize (H0 j). rewrite !down_emb in *.
  eapply attr_S_trans; [exact H0 | apply H1].
Qed.

Lemma SS_csub : forall n (γC γ γ' : attrs n) m (H : m <= n),
  SS γC γ m H -> γ γ<= γ' -> SS γC γ' m H.
Proof.
  intros. unfold SS, attr_vector_stricter in *. intros j. specialize (H0 j). rewrite !down_emb in *.
  eapply attr_S_le; [exact H0 | apply H1].
Qed.

Definition inimg {n m} (H : m <= n) (i : fin n) := exists j, emb H j = i.

Lemma SS_pres : forall n (γC γ : attrs n) m (H : m <= n) i,
  SS γC γ m H -> γ i <> Lazy -> ~ (inimg H i /\ γC i = Lazy).
Proof.
  intros n γC γ m H i hs hi [[j hj] hl]. subst i.
  unfold SS, attr_vector_stricter in hs. specialize (hs j). rewrite !down_emb in hs.
  rewrite hl in hs. destruct (γ (emb H j)); cbn in hs; [apply hi; reflexivity | contradiction | contradiction].
Qed.

Lemma fin_eqb_SS : forall n (i j : fin n), fin_eqb (n:=S n) (Some i) (Some j) = fin_eqb i j.
Proof.
  intros.
  assert (L : forall x : bool, (if x as b0 return (x = b0 -> bool) then fun _ => true else fun _ => false) eq_refl = x)
    by (intros []; reflexivity).
  exact (L (fin_eqb i j)).
Qed.

Lemma fin_eqb_refl : forall n (i : fin n), fin_eqb i i = true.
Proof.
  induction n; intros i.
  - destruct i.
  - destruct i as [i|]; [ | reflexivity ].
    rewrite fin_eqb_SS. apply IHn.
Qed.

Lemma fin_eqb_true : forall n (i j : fin n), fin_eqb i j = true -> i = j.
Proof.
  induction n; intros i j H.
  - destruct i.
  - destruct i as [i|], j as [j|]; try discriminate; [ | reflexivity ].
    rewrite fin_eqb_SS in H. f_equal. apply IHn. exact H.
Qed.
Lemma env_set_same : forall {n} {A : Type} (ϕ : fin n -> A) i a, (ϕ <- a @ i) i = a.
Proof. intros. unfold env_set. rewrite fin_eqb_refl. reflexivity. Qed.

Lemma env_set_other : forall {n} {A : Type} (ϕ : fin n -> A) i j a, i <> j -> (ϕ <- a @ i) j = ϕ j.
Proof.
  intros. unfold env_set. destruct (fin_eqb i j) eqn:E; [exfalso; apply H, fin_eqb_true, E | reflexivity].
Qed.

(** ---------- semantic environments ---------- *)

Definition RO {n} (γC : attrs n) (ρ : env n) (Γ : context n) m (H : m <= n) :=
  forall i, ~ (inimg H i /\ γC i = Lazy) -> LR (Γ i) (ρ i) m γC.

Lemma RO_ext : forall n (γC : attrs n) ρ Γ m (H : m <= n) x W (A : ValTy n),
  RO γC ρ Γ m H -> LR A W m γC ->
  RO (x .: γC) (W .: ρ) (ctx_insert A Γ) m (le_S _ _ H).
Proof.
  intros n γC ρ Γ m H x W A hro hW i hi.
  destruct i as [i|].
  - cbn. apply LR_up; [exact H |]. apply hro.
    intros [[j hj] hl]. apply hi. split; [ | exact hl].
    exists j. rewrite (emb_S _ _ H (le_S _ _ H)), hj. reflexivity.
  - cbn. apply LR_up; assumption.
Qed.

(** ---------- the fundamental theorem ---------- *)

Lemma LR_down1 : forall n k (τ : Ty (S n) k) x C m γC, m <= n ->
  LR τ C m (x .: γC) ->
  LR (down_ty_until τ n (Nat.le_succ_diag_r n)) (down_clos n C) m γC.
Proof.
  intros. generalize (proj1 (LR_down (S n) k τ n (Nat.le_succ_diag_r n)) C m (x .: γC) H H0).
  rewrite (down_cons _ _ _ x γC (Nat.le_refl n) (Nat.le_succ_diag_r n)), down_id.
  exact (fun x => x).
Qed.

Lemma LR_down2 : forall n k (τ : Ty (S (S n)) k) x1 x2 C m γC, m <= n ->
  LR τ C m (x1 .: (x2 .: γC)) ->
  LR (down_ty_until τ n (le_succ_succ_diag_r n)) (down_clos n C) m γC.
Proof.
  intros. generalize (proj1 (LR_down (S (S n)) k τ n (le_succ_succ_diag_r n)) C m (x1 .: (x2 .: γC)) H H0).
  rewrite <- (down_down _ _ (S n) n (x1 .: (x2 .: γC)) (Nat.le_succ_diag_r (S n)) (Nat.le_succ_diag_r n)
    (le_succ_succ_diag_r n)).
  rewrite (down_cons _ _ _ x1 (x2 .: γC) (Nat.le_refl (S n)) (Nat.le_succ_diag_r (S n))), down_id.
  rewrite (down_cons _ _ _ x2 γC (Nat.le_refl n) (Nat.le_succ_diag_r n)), down_id.
  exact (fun x => x).
Qed.

Definition PV n (γ : attrs n) (Γ : context n) (V : Val n) (A : ValTy n) (_ : VWt γ Γ V A) : Prop :=
  forall (ρ : env n) m (Hm : m <= n) γC, SS γC γ m Hm -> RO γC ρ Γ m Hm ->
    exists W, EvalVal γ ρ V W /\ LR A W m γC.

Definition PC n (γ : attrs n) (Γ : context n) (M : Comp n) (B : CompTy n) (_ : CWt γ Γ M B) : Prop :=
  forall (ρ : env n) m (Hm : m <= n) γC, SS γC γ m Hm -> RO γC ρ Γ m Hm ->
    exists T, EvalComp γ ρ M T /\ LR B T m γC.

Scheme VWt_mut := Induction for VWt Sort Prop with CWt_mut := Induction for CWt Sort Prop.
Combined Scheme Wt_ind from VWt_mut, CWt_mut.

Lemma FT : forall n (γ : attrs n) (Γ : context n),
  (forall V A (h : VWt γ Γ V A), PV n γ Γ V A h) /\
  (forall M B (h : CWt γ Γ M B), PC n γ Γ M B h).
Proof.
  apply (Wt_ind PV PC); unfold PV, PC.
  - (* T_Var *)
    intros n γ Γ i A e e0 ρ m Hm γC hss hro. subst A γ.
    assert (hγi : (lazyvector <- Strict @ i) i = Strict) by apply env_set_same.
    assert (hl : LR (Γ i) (ρ i) m γC).
    { apply hro. apply (SS_pres _ _ _ _ _ i hss). rewrite hγi. discriminate. }
    exists (ρ i). split.
    + eapply E_Var; [reflexivity | reflexivity | exact (LR_not_absent _ _ _ _ _ hl)].
    + exact hl.
  - (* T_Unit *)
    intros n γ Γ e ρ m Hm γC hss hro.
    exists Unit. split; [eapply E_Unit; exact e | reflexivity].
  - (* T_Thunk *)
    intros n γ Γ γ' M B c IH e ρ m Hm γC hss hro.
    exists (Thunk n n (down_env_until γ' n (Nat.le_refl n)) ρ M). split.
    + eapply E_Thunk; exact e.
    + cbn [LR].
      exists n, n, (down_env_until γ' n (Nat.le_refl n)), γ', ρ, M, (Nat.le_refl n), (Nat.le_refl n), Hm.
      refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
      intros Hnl prem.
      destruct (IH ρ m Hm γC (SS_irrel _ _ _ _ _ _ prem) hro) as (T & HT & HLT).
      exists T. split; [exact HT | exact (LR_self_down _ _ _ _ _ _ Hm HLT)].
  - (* T_Pair *)
    intros n γ Γ γ1 γ2 V1 V2 A1 A2 v1 IH1 v2 IH2 e ρ m Hm γC hss hro. subst γ.
    destruct (IH1 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))) hro)
      as (W1 & E1 & L1).
    destruct (IH2 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))) hro)
      as (W2 & E2 & L2).
    exists (Pair W1 W2). split.
    + eapply E_VPair; [exact E1 | exact E2 | reflexivity].
    + exists W1, W2. exact (conj eq_refl (conj L1 L2)).
  - (* T_Inl *)
    intros n γ Γ V1 A1 A2 v IH ρ m Hm γC hss hro.
    destruct (IH ρ m Hm γC hss hro) as (W & E & L).
    exists (Inl W). split; [eapply E_Inl; exact E |].
    exists W. left. exact (conj eq_refl L).
  - (* T_Inr *)
    intros n γ Γ V2 A1 A2 v IH ρ m Hm γC hss hro.
    destruct (IH ρ m Hm γC hss hro) as (W & E & L).
    exists (Inr W). split; [eapply E_Inr; exact E |].
    exists W. right. exact (conj eq_refl L).
  - (* T_Ret *)
    intros n γ Γ V A v IH ρ m Hm γC hss hro.
    destruct (IH ρ m Hm γC hss hro) as (W & E & L).
    exists (Return W). split; [eapply E_Ret; exact E |].
    exists W. exact (conj eq_refl L).
  - (* T_Let *)
    intros n γ Γ q M M' A B B' γ1 γ2 c IH1 c0 IH2 e e0 ρ m Hm γC hss hro. subst γ B.
    destruct (IH1 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))) hro)
      as (T1 & E1 & L1).
    cbn [LR] in L1. destruct L1 as (W & -> & LA).
    destruct (IH2 (W .: ρ) m (le_S _ _ Hm) (Lazy .: γC)
      (proj2 (SS_cons _ _ _ _ _ _ Hm _)
        (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))))
      (RO_ext _ _ _ _ _ Hm Lazy W A hro LA)) as (T' & E2 & L2).
    exists (down_clos n T'). split.
    + eapply E_LetRet; [exact E1 | exact E2 | reflexivity | reflexivity].
    + exact (LR_down1 _ _ _ _ _ _ _ Hm L2).
  - (* T_Force *)
    intros n γ Γ V B γ1 γ2 v IH e ρ m Hm γC hss hro. subst γ.
    destruct (IH ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))) hro)
      as (W & E1 & L1).
    cbn [LR] in L1.
    destruct L1 as (mO & mI & gS & gI & ρ' & M0 & HI & Hn & HL & e1 & e2 & -> & cond).
    destruct (cond (Nat.le_trans _ _ _ HL Hn)
      (SS_irrel _ _ _ _ _ _ (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i)))))
      as (T0 & ET & LT).
    exists (down_comp mO T0). split.
    + eapply E_Force; [exact E1 | exact ET | exact e2 | exact e1 | reflexivity | reflexivity].
    + exact LT.
  - (* T_Seq *)
    intros n γ Γ V M B γ1 γ2 v IH1 c IH2 e ρ m Hm γC hss hro. subst γ.
    destruct (IH1 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))) hro)
      as (W & E1 & L1).
    cbn [LR] in L1. subst W.
    destruct (IH2 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))) hro)
      as (T & E2 & L2).
    exists T. split; [| exact L2].
    eapply E_Seq; [exact E1 | exact E2 | reflexivity].
  - (* T_Split *)
    intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IH1 c IH2 e e0 ρ m Hm γC hss hro. subst γ B.
    assert (hss1 := SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))).
    assert (hss2 := SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))).
    destruct (IH1 ρ m Hm γC hss1 hro) as (W & E1 & L1).
    cbn [LR] in L1. destruct L1 as (W1 & W2 & -> & LA1 & LA2).
    assert (hro1 := RO_ext _ _ _ _ _ Hm Lazy W2 A2 hro LA2).
    assert (hro2 := RO_ext _ _ _ _ _ (le_S _ _ Hm) Lazy W1 (Lazy A↑ A1) hro1
      (LR_up _ _ A1 Lazy Lazy W1 m γC Hm LA1)).
    destruct (IH2 (W1 .: (W2 .: ρ)) m (le_S _ _ (le_S _ _ Hm)) (Lazy .: (Lazy .: γC))
      (proj2 (SS_cons _ _ _ _ _ _ (le_S _ _ Hm) _)
        (proj2 (SS_cons _ _ _ _ _ _ Hm _) hss2)) hro2) as (T' & E2 & L2).
    exists (down_clos n T'). split.
    + eapply E_Split; [exact E1 | exact E2 | reflexivity | reflexivity].
    + exact (LR_down2 _ _ _ _ _ _ _ _ Hm L2).
  - (* T_Case *)
    intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IH c IH1 c0 IH2 e e0 e1 ρ m Hm γC hss hro. subst γ B.
    assert (hss1 := SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))).
    assert (hss2 := SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))).
    destruct (IH ρ m Hm γC hss1 hro) as (W & E1 & L1).
    cbn [LR] in L1. destruct L1 as (W' & [(-> & LA) | (-> & LA)]).
    + destruct (IH1 (W' .: ρ) m (le_S _ _ Hm) (Lazy .: γC)
        (proj2 (SS_cons _ _ _ _ _ _ Hm _) hss2) (RO_ext _ _ _ _ _ Hm Lazy W' A1 hro LA))
        as (T' & E2 & L2).
      exists (down_clos n T'). split.
      * eapply E_Casel; [exact E1 | exact E2 | reflexivity | reflexivity].
      * exact (LR_down1 _ _ _ _ _ _ _ Hm L2).
    + destruct (IH2 (W' .: ρ) m (le_S _ _ Hm) (Lazy .: γC)
        (proj2 (SS_cons _ _ _ _ _ _ Hm _) hss2) (RO_ext _ _ _ _ _ Hm Lazy W' A2 hro LA))
        as (T' & E2 & L2).
      exists (down_clos n T'). split.
      * eapply E_Caser; [exact E1 | exact E2 | reflexivity | reflexivity].
      * rewrite e1. exact (LR_down1 _ _ _ _ _ _ _ Hm L2).
  - (* T_Abs *)
    intros n γ Γ q M A B B' c IH e ρ m Hm γC hss hro. subst B.
    exists (Closure n n γ ρ M). split; [apply E_Abs |].
    cbn [LR].
    exists n, n, γ, γ, ρ, M, (Nat.le_refl n), (Nat.le_refl n), Hm.
    refine (conj _ (conj eq_refl _)).
    + apply down_id.
    + intros W hW.
      assert (hW' := LR_self_down _ _ _ _ _ _ Hm hW).
      destruct (IH (down_clos n W .: ρ) m (le_S _ _ Hm) (Lazy .: γC)
        (proj2 (SS_cons _ _ _ _ _ _ Hm _) hss) (RO_ext _ _ _ _ _ Hm Lazy _ A hro hW'))
        as (T & E2 & L2).
      exists T. split; [exact E2 | exact (LR_down1 _ _ _ _ _ _ _ Hm L2)].
  - (* T_App *)
    intros n γ Γ M q V γ1 γ2 A B c IH1 v IH2 e ρ m Hm γC hss hro. subst γ.
    destruct (IH1 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S1 (γ1 i) (γ2 i))) hro)
      as (T1 & E1 & L1).
    destruct (IH2 ρ m Hm γC (SS_full _ _ _ _ _ _ hss (fun i => attr_add_S2 (γ1 i) (γ2 i))) hro)
      as (W & E2 & L2).
    cbn [LR] in L1.
    destruct L1 as (mO & mI & gS & gI & ρ' & M' & Hn & HI & HL & e2 & -> & body).
    destruct (body W L2) as (T0 & ET & LT).
    exists (down_comp mO T0). split.
    + eapply E_AppAbs; [exact E1 | exact E2 | exact (eq_sym e2) | exact ET | reflexivity | reflexivity].
    + exact LT.
  - (* T_CSub *)
    intros n γ Γ M γ' B c IH a ρ m Hm γC hss hro.
    destruct (IH ρ m Hm γC (SS_csub _ _ _ _ _ _ hss a) hro) as (T & E & L).
    exists T. split; [eapply E_CSub; [exact E | exact a] | exact L].
Qed.

Theorem lazy_soundness : forall n (γ : attrs n) (Γ : context n) (ρ : env n),
  ρ_ok γ ρ Γ n γ ->
  forall i, γ i = Lazy ->
  (forall V A, VWt γ Γ V A ->
    exists W, EvalVal γ (ρ <- Absent @ i) V W) /\
  (forall M B, CWt γ Γ M B ->
    exists T, EvalComp γ (ρ <- Absent @ i) M T).
Proof.
  intros n γ Γ ρ hρ i hi.
  assert (hro : RO γ (ρ <- Absent @ i) Γ n (Nat.le_refl n)).
  { intros j hj.
    assert (hj' : γ j <> Lazy).
    { intro e. apply hj. split; [exists j; apply emb_id | exact e]. }
    assert (hne : i <> j).
    { intro e. apply hj'. rewrite <- e. exact hi. }
    rewrite (env_set_other _ _ _ _ hne). apply hρ. exact hj'. }
  destruct (FT n γ Γ) as [hV hC]. split.
  - intros V A hv.
    destruct (hV V A hv (ρ <- Absent @ i) n (Nat.le_refl n) γ (SS_refl _ _ _ _) hro) as (W & E & _).
    exists W. exact E.
  - intros M B hc.
    destruct (hC M B hc (ρ <- Absent @ i) n (Nat.le_refl n) γ (SS_refl _ _ _ _) hro) as (T & E & _).
    exists T. exact E.
Qed.

