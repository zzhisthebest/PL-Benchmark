From strictness.cbpv Require Import strict_semtyping.
From Coq Require Import Psatz FunctionalExtensionality Eqdep Peano_dec.

(** * Finite-index arithmetic *)

Fixpoint fnat {n} : fin n -> nat :=
  match n with
  | 0 => fun f => match f with end
  | S m => fun f => match f with None => 0 | Some g => S (@fnat m g) end
  end.

Lemma fnat_inj : forall n (a b : fin n), fnat a = fnat b -> a = b.
Proof.
  induction n; intros a b H; [destruct a|].
  destruct a, b; simpl in *; try discriminate; auto.
  f_equal; apply IHn; congruence.
Qed.

Lemma fnat_lt : forall n (a : fin n), fnat a < n.
Proof.
  induction n; intros a; [destruct a|]. destruct a; simpl; [specialize (IHn f)|]; lia.
Qed.

Lemma fnat_shift : forall p n (y : fin n), fnat (shift_p p y) = p + fnat y.
Proof. induction p; intros; simpl; auto. Qed.

Lemma fnat_cast : forall a b (e : a = b) (y : fin b),
  fnat (eq_rec_r (fun n0 => fin n0) y e) = fnat y.
Proof. intros. destruct e. reflexivity. Qed.

Lemma fnat_up : forall m n (H : m <= n) (y : fin m),
  fnat (up_fin_until n H y) = (n - m) + fnat y.
Proof.
  intros. unfold up_fin_until. simpl. rewrite fnat_cast, fnat_shift. reflexivity.
Qed.

Lemma down_env_up : forall A m n (H : m <= n) (γ : fin n -> A) y,
  down_env_until γ m H y = γ (up_fin_until n H y).
Proof.
  intros. unfold down_env_until, up_fin_until, down_env_until', ren_env. simpl.
  generalize (shift_p (n - m) y). generalize (le_minus_plus m n H).
  generalize (n - m + m). intros k e z. destruct e. reflexivity.
Qed.

Lemma up_up : forall l m k (H1 : l <= m) (H2 : m <= k) (H3 : l <= k) (y : fin l),
  up_fin_until k H2 (up_fin_until m H1 y) = up_fin_until k H3 y.
Proof.
  intros. apply fnat_inj. rewrite !fnat_up. lia.
Qed.

Lemma up_id : forall n (H : n <= n) (y : fin n), up_fin_until n H y = y.
Proof. intros. apply fnat_inj. rewrite fnat_up. lia. Qed.

Lemma fnat_Some : forall n (y : fin n), @fnat (S n) (Some y) = S (fnat y).
Proof. reflexivity. Qed.

Lemma up_S : forall m n (H : m <= S n) (H' : m <= n) (y : fin m),
  up_fin_until (S n) H y = Some (up_fin_until n H' y).
Proof.
  intros. apply fnat_inj. rewrite fnat_Some, !fnat_up. lia.
Qed.

Lemma up_irr : forall m n (H H' : m <= n) (y : fin m),
  up_fin_until n H y = up_fin_until n H' y.
Proof. intros. apply fnat_inj. rewrite !fnat_up. lia. Qed.

Lemma down_down : forall A l m n (H1 : m <= n) (H2 : l <= m) (H3 : l <= n) (γ : fin n -> A),
  down_env_until (down_env_until γ m H1) l H2 = down_env_until γ l H3.
Proof.
  intros. extensionality y. rewrite !down_env_up. f_equal. apply up_up.
Qed.

Lemma down_id : forall A n (H : n <= n) (γ : fin n -> A), down_env_until γ n H = γ.
Proof. intros. extensionality y. rewrite down_env_up, up_id. reflexivity. Qed.

Lemma fin_eqb_spec : forall n (a b : fin n), fin_eqb a b = true <-> a = b.
Proof.
  induction n; intros a b; [destruct a|].
  destruct a, b; simpl; split; intros; try discriminate; auto.
  - destruct (fin_eqb f f0) eqn:E; try discriminate. f_equal. apply IHn; auto.
  - inversion H; subst. assert (fin_eqb f0 f0 = true) by (apply IHn; auto).
    rewrite H0. auto.
Qed.

Lemma set_at : forall n (i j : fin n) (a : attr),
  (lazyvector <- a @ i) j = if fin_eqb i j then a else Lazy.
Proof. reflexivity. Qed.

Lemma add_strict : forall a b, a C+ b = Strict -> a = Strict \/ b = Strict.
Proof. destruct a, b; simpl; auto. Qed.

Lemma add_nstrict : forall a b, a C+ b <> Strict -> a <> Strict /\ b <> Strict.
Proof. destruct a, b; simpl; intuition congruence. Qed.

Lemma attr_dec : forall a b : attr, {a = b} + {a <> b}.
Proof. decide equality. Qed.

(** * Closures *)

Ltac inj_all :=
  repeat match goal with
  | H : existT _ _ _ = existT _ _ _ |- _ => apply inj_pair2 in H
  end; subst.

Lemma clos_eq_refl : forall k (C : Clos k), eq_up_to_attrs C C.
Proof. induction C; constructor; auto. Qed.

Lemma env_eq_refl : forall n (ρ : env n), eq_env_up_to_attrs ρ ρ.
Proof. intros n ρ i. apply clos_eq_refl. Qed.

Lemma down_eq : forall k (C1 C2 : Clos k), eq_up_to_attrs C1 C2 ->
  forall s, eq_up_to_attrs (down_clos s C1) (down_clos s C2).
Proof. induction 1; intros; simpl; constructor; auto. Qed.

Lemma eq_absent : forall C, eq_up_to_attrs Absent C -> C = Absent.
Proof. intros C H. inversion H; inj_all; auto. Qed.

Lemma eq_unit : forall C, eq_up_to_attrs Unit C -> C = Unit.
Proof. intros C H. inversion H; inj_all; auto. Qed.

Lemma eq_thunk : forall n m γ ρ M C, eq_up_to_attrs (Thunk n m γ ρ M) C ->
  exists γ' ρ', C = Thunk n m γ' ρ' M /\ eq_env_up_to_attrs ρ ρ'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma eq_closure : forall n m γ ρ M C, eq_up_to_attrs (Closure n m γ ρ M) C ->
  exists γ' ρ', C = Closure n m γ' ρ' M /\ eq_env_up_to_attrs ρ ρ'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma eq_pair : forall W1 W2 C, eq_up_to_attrs (Pair W1 W2) C ->
  exists W1' W2', C = Pair W1' W2' /\ eq_up_to_attrs W1 W1' /\ eq_up_to_attrs W2 W2'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma eq_inl : forall W C, eq_up_to_attrs (Inl W) C ->
  exists W', C = Inl W' /\ eq_up_to_attrs W W'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma eq_inr : forall W C, eq_up_to_attrs (Inr W) C ->
  exists W', C = Inr W' /\ eq_up_to_attrs W W'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma eq_return : forall W C, eq_up_to_attrs (Return W) C ->
  exists W', C = Return W' /\ eq_up_to_attrs W W'.
Proof. intros. inversion H; inj_all. eauto. Qed.

Lemma env_eq_cons : forall n (ρ ρ' : env n) W W',
  eq_up_to_attrs W W' -> eq_env_up_to_attrs ρ ρ' ->
  eq_env_up_to_attrs (W .: ρ) (W' .: ρ').
Proof. intros n ρ ρ' W W' H1 H2 [i|]; simpl; auto. Qed.

Lemma thunk_idx : forall n m (γ : attrs n) ρ M k1 k2 (H1 : k1 <= n) (H2 : k2 <= n),
  k1 = k2 ->
  Thunk k1 m (down_env_until γ k1 H1) ρ M = Thunk k2 m (down_env_until γ k2 H2) ρ M.
Proof. intros. subst. rewrite (le_unique _ _ H1 H2). reflexivity. Qed.

Lemma closure_idx : forall n m (γ : attrs n) ρ M k1 k2 (H1 : k1 <= n) (H2 : k2 <= n),
  k1 = k2 ->
  Closure k1 m (down_env_until γ k1 H1) ρ M = Closure k2 m (down_env_until γ k2 H2) ρ M.
Proof. intros. subst. rewrite (le_unique _ _ H1 H2). reflexivity. Qed.

Lemma down_clos_comp : forall k (C : Clos k) a b,
  down_clos a (down_clos b C) = down_clos (Nat.min b a) C.
Proof.
  induction C; intros; simpl; try (f_equal; auto; fail).
  - assert (Hl : Nat.min (Nat.min mOuter b) a <= mOuter) by lia.
    rewrite (down_down _ _ _ _ _ _ Hl). apply thunk_idx. lia.
  - assert (Hl : Nat.min (Nat.min mOuter b) a <= mOuter) by lia.
    rewrite (down_down _ _ _ _ _ _ Hl). apply closure_idx. lia.
Qed.

Lemma down_idem : forall k (C : Clos k) a, down_clos a (down_clos a C) = down_clos a C.
Proof. intros. rewrite down_clos_comp, Nat.min_id. reflexivity. Qed.

Fixpoint bnd {k} K (C : Clos k) : Prop :=
  match C with
  | Absent => True
  | Unit => True
  | Thunk n _ _ _ _ => n <= K
  | Pair W1 W2 => bnd K W1 /\ bnd K W2
  | Inl W => bnd K W
  | Inr W => bnd K W
  | Return W => bnd K W
  | Closure n _ _ _ _ => n <= K
  end.

Lemma bnd_down : forall k (C : Clos k) s, bnd s (down_clos s C).
Proof. induction C; intros; simpl; auto; lia. Qed.

Lemma bnd_mono : forall k (C : Clos k) K K', bnd K C -> K <= K' -> bnd K' C.
Proof. induction C; intros; simpl in *; intuition eauto; lia. Qed.

(** * Determinism up to attributes *)

Lemma eval_val_det : forall n γ (ρ : env n) V W, EvalVal γ ρ V W ->
  forall γ' ρ' W', eq_env_up_to_attrs ρ ρ' -> EvalVal γ' ρ' V W' -> eq_up_to_attrs W W'.
Proof.
  induction 1; intros γ0 ρ0 W0 Hρ Hev; inversion Hev; subst; try constructor; eauto.
Qed.

Lemma eval_comp_det : forall n γ (ρ : env n) M T, EvalComp γ ρ M T ->
  forall γ' ρ' T', eq_env_up_to_attrs ρ ρ' -> EvalComp γ' ρ' M T' -> eq_up_to_attrs T T'.
Proof.
  induction 1; intros γ0 ρ0 T0 Hρ Hev; inversion Hev; subst.
  - constructor. exact Hρ.
  - match goal with Hm : EvalComp _ ρ0 M _ |- _ => pose proof (IHEvalComp1 _ _ _ Hρ Hm) as E end.
    apply eq_closure in E. destruct E as (? & ? & E & ?).
    inversion E; subst. inj_all.
    match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as Ev end.
    apply down_eq. eapply IHEvalComp2; [|eassumption].
    apply env_eq_cons; auto. apply down_eq. exact Ev.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_pair in E. destruct E as (? & ? & E & ? & ?). inversion E; subst.
    apply down_eq. eapply IHEvalComp; [|eassumption].
    repeat apply env_eq_cons; auto.
  - constructor. eapply eval_val_det; eassumption.
  - match goal with Hm : EvalComp _ ρ0 M _ |- _ => pose proof (IHEvalComp1 _ _ _ Hρ Hm) as E end.
    apply eq_return in E. destruct E as (? & E & ?).
    inversion E; subst.
    apply down_eq. eapply IHEvalComp2; [|eassumption]. apply env_eq_cons; auto.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_thunk in E. destruct E as (? & ? & E & ?).
    inversion E; subst. inj_all.
    apply down_eq. eapply IHEvalComp; eassumption.
  - eapply IHEvalComp; eassumption.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_inl in E. destruct E as (? & E & ?). inversion E; subst.
    apply down_eq. eapply IHEvalComp; [|eassumption]. apply env_eq_cons; auto.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_inl in E. destruct E as (? & E & ?). discriminate.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_inr in E. destruct E as (? & E & ?). discriminate.
  - match goal with Hv1 : EvalVal _ ρ V _, Hv : EvalVal _ ρ0 V _ |- _ => pose proof (eval_val_det _ _ _ _ _ Hv1 _ _ _ Hρ Hv) as E end.
    apply eq_inr in E. destruct E as (? & E & ?). inversion E; subst.
    apply down_eq. eapply IHEvalComp; [|eassumption]. apply env_eq_cons; auto.
  - eapply IHEvalComp; eassumption.
Qed.

Lemma down_min : forall k (C : Clos k) a b, b <= a ->
  down_clos b (down_clos a C) = down_clos b C.
Proof. intros. rewrite down_clos_comp. f_equal. lia. Qed.

Lemma down_min' : forall k (C : Clos k) a b, b <= a ->
  down_clos a (down_clos b C) = down_clos b C.
Proof. intros. rewrite down_clos_comp. f_equal. lia. Qed.

(** * Logical relation facts *)

Definition is_abs {n k} (T : Ty n k) : bool :=
  match T with CAbs _ _ _ => true | _ => false end.

Lemma non_func_iff : forall n (B : Ty n CompFlag), non_func B <-> is_abs B = false.
Proof.
  intros n B. unfold non_func.
  refine (match B as B0 in Ty _ k return
            (match k return Ty n k -> Prop with
             | CompFlag => fun B0 => (forall q A B', B0 <> CAbs q A B') <-> is_abs B0 = false
             | ValFlag => fun _ => True end) B0 with
          | CAbs q A B' => _ | CF A => _ | _ => I end); simpl.
  - split; intros H; [exfalso; eapply H; reflexivity | discriminate].
  - split; intros; [reflexivity | discriminate].
Qed.

Lemma non_func_dec : forall n (B : Ty n CompFlag), non_func B \/ ~ non_func B.
Proof.
  intros. rewrite non_func_iff. destruct (is_abs B); [right; discriminate | left; reflexivity].
Qed.

Definition is_absent {k} (C : Clos k) : bool :=
  match C with Absent => true | _ => false end.

Lemma LR_not_absent : forall n k (A : Ty n k) C mL x,
  LR_maybe A C mL x -> is_absent C = false.
Proof.
  induction A; intros C mL x H; simpl in H;
    repeat match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : _ \/ _ |- _ => destruct H
    end; subst; reflexivity.
Qed.

Lemma LR_bnd : forall N k (A : Ty N k) C mL x,
  (LR_maybe A C mL x -> bnd N C) /\ (LR_no A C mL x -> bnd N C).
Proof.
  induction A; intros C mL x; split; intros H; simpl in H; try contradiction;
    repeat match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : _ \/ _ |- _ => destruct H
    end; subst; simpl; auto.
  all: try split; solve [eapply (proj1 (IHA1 _ _ _)); eassumption | eapply (proj1 (IHA2 _ _ _)); eassumption | eapply (proj1 (IHA _ _ _)); eassumption].
Qed.

Lemma LR_no_maybe : forall N k (A : Ty N k) C mL x,
  LR_no A C mL x -> LR_maybe A C mL x.
Proof.
  induction A; intros C mL x H; simpl in *; try contradiction.
  destruct H as (mO & mI & γS & γI & ρ & M & Hn & HI & HL & Hnl & E1 & E2 & HW).
  exists mO, mI, γS, γI, ρ, M, Hn, HI, HL, Hnl. split; [auto|]. split; [auto|].
  intros W HWa. destruct (HW W HWa) as [H1 H2].
  destruct (non_func_dec _ A2) as [Hnf|Hnf]; [left; auto|].
  destruct (H2 Hnf) as [?|(T & ? & ?)]; [left; auto|right; eauto].
Qed.

Lemma LRM_mono : forall n (B : Ty n CompFlag) mI γI a b mL x H ρ M,
  (forall T, LR_maybe B (down_clos a T) mL x -> LR_maybe B (down_clos b T) mL x) ->
  (forall T, LR_no B (down_clos a T) mL x -> LR_no B (down_clos b T) mL x) ->
  LRM B LR_maybe LR_no mI γI a mL x H ρ M -> LRM B LR_maybe LR_no mI γI b mL x H ρ M.
Proof.
  unfold LRM, down_comp. intros n B mI γI a b mL x H ρ M H1 H2 [Hs Hns]. split; intros Hx.
  - destruct (Hs Hx) as [Ha Hb]. split; [auto|]. intros Hn.
    destruct (Hb Hn) as [?|(T & ? & ?)]; [left; auto | right; eauto].
  - destruct (Hns Hx) as [?|(T & ? & ?)]; [left; auto | right; eauto].
Qed.

Lemma LR_down : forall N k (A : Ty N k) mL x,
  (forall C s, mL <= s -> LR_maybe A C mL x -> LR_maybe A (down_clos s C) mL x) /\
  (forall C s, mL <= s -> LR_no A C mL x -> LR_no A (down_clos s C) mL x).
Proof.
  induction A as [|γ B IHB|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|q A IHA B IHB|A IHA];
    intros mL x; split; intros C s Hs H; simpl in H |- *; unfold down_value, down_comp in *;
    try contradiction.
  - subst; reflexivity.
  - destruct H as (mO & mI & γS & γI & ρ & M & HI & Hn & HL & Hnl & E1 & E2 & -> & HM).
    simpl. assert (HI' : Nat.min mO s <= mI) by lia.
    assert (Hn' : Nat.min mO s <= N) by lia. assert (HL' : mL <= Nat.min mO s) by lia.
    exists (Nat.min mO s), mI, (down_env_until γS (Nat.min mO s) (min_le mO s)), γI, ρ, M,
      HI', Hn', HL', Hnl.
    split; [subst; symmetry; apply down_down|].
    split; [subst; rewrite <- E2; symmetry; apply down_down|]. split; [reflexivity|].
    eapply LRM_mono; [| |exact HM]; intros T HT;
      (rewrite <- (down_min _ T mO (Nat.min mO s)) by lia; apply IHB; [lia | exact HT]).
  - destruct H as (W1 & W2 & -> & H1 & H2). simpl. exists (down_clos s W1), (down_clos s W2).
    split; [reflexivity|]. split; [apply IHA1 | apply IHA2]; auto.
  - destruct H as (W & [(-> & H) | (-> & H)]); simpl; exists (down_clos s W);
      [left | right]; split; auto; [apply IHA1 | apply IHA2]; auto.
  - destruct H as (mO & mI & γS & γI & ρ & M & Hn & HI & HL & Hnl & E1 & -> & HW).
    simpl. assert (HI' : Nat.min mO s <= mI) by lia.
    assert (Hn' : Nat.min mO s <= N) by lia. assert (HL' : mL <= Nat.min mO s) by lia.
    exists (Nat.min mO s), mI, (down_env_until γS (Nat.min mO s) (min_le mO s)), γI, ρ, M,
      Hn', HI', HL', Hnl.
    split; [subst; symmetry; apply down_down|]. split; [reflexivity|].
    intros W HWa.
    pose proof (proj1 (IHA mL x) W (Nat.min mO s) HL' HWa) as HW0.
    destruct (HW _ HW0) as [Hf | (T & HT1 & HT2)];
      rewrite (down_min' _ W mO (Nat.min mO s)) in * by lia; [left; exact Hf | right].
    exists T. split; [exact HT1|].
    rewrite <- (down_min _ T mO (Nat.min mO s)) by lia. apply IHB; [lia | exact HT2].
  - destruct H as (mO & mI & γS & γI & ρ & M & Hn & HI & HL & Hnl & E1 & -> & HW).
    simpl. assert (HI' : Nat.min mO s <= mI) by lia.
    assert (Hn' : Nat.min mO s <= N) by lia. assert (HL' : mL <= Nat.min mO s) by lia.
    exists (Nat.min mO s), mI, (down_env_until γS (Nat.min mO s) (min_le mO s)), γI, ρ, M,
      Hn', HI', HL', Hnl.
    split; [subst; symmetry; apply down_down|]. split; [reflexivity|].
    intros W HWa.
    pose proof (proj1 (IHA mL x) W (Nat.min mO s) HL' HWa) as HW0.
    destruct (HW _ HW0) as [Hf1 Hf2].
    rewrite (down_min' _ W mO (Nat.min mO s)) in * by lia.
    split; [exact Hf1|]. intros Hnf.
    destruct (Hf2 Hnf) as [Hf | (T & HT1 & HT2)]; [left; exact Hf | right].
    exists T. split; [exact HT1|].
    rewrite <- (down_min _ T mO (Nat.min mO s)) by lia. apply IHB; [lia | exact HT2].
  - destruct H as (W & -> & H). simpl. exists (down_clos s W). split; auto. apply IHA; auto.
Qed.

Lemma is_abs_map : forall n m k (f : attrs n -> attrs m) (B : Ty n k),
  is_abs (map_Ty f B) = is_abs B.
Proof. intros. destruct B; reflexivity. Qed.

Lemma non_func_map : forall n m (f : attrs n -> attrs m) (B : Ty n CompFlag),
  non_func (map_Ty f B) <-> non_func B.
Proof. intros. rewrite !non_func_iff, is_abs_map. reflexivity. Qed.

Lemma LRM_imp : forall n1 n2 (B1 : Ty n1 CompFlag) (B2 : Ty n2 CompFlag) mI γI a mL x H ρ M,
  (non_func B1 <-> non_func B2) ->
  (forall T, LR_maybe B1 (down_clos a T) mL x -> LR_maybe B2 (down_clos a T) mL x) ->
  (forall T, LR_no B1 (down_clos a T) mL x -> LR_no B2 (down_clos a T) mL x) ->
  LRM B1 LR_maybe LR_no mI γI a mL x H ρ M -> LRM B2 LR_maybe LR_no mI γI a mL x H ρ M.
Proof.
  unfold LRM, down_comp. intros n1 n2 B1 B2 mI γI a mL x H ρ M Hnf H1 H2 [Hs Hns].
  split; intros Hx.
  - destruct (Hs Hx) as [Ha Hb]. split; [intros; apply Ha; apply Hnf; auto|]. intros Hn.
    assert (Hn' : ~ non_func B1) by (rewrite Hnf; auto).
    destruct (Hb Hn') as [?|(T & ? & ?)]; [left; auto | right; eauto].
  - destruct (Hns Hx) as [?|(T & ? & ?)]; [left; auto | right; eauto].
Qed.

Lemma down_f : forall N1 N2 K (HK1 : K <= N1) (HK2 : K <= N2) (f : attrs N1 -> attrs N2),
  (forall γ y, f γ (up_fin_until N2 HK2 y) = γ (up_fin_until N1 HK1 y)) ->
  forall γ m (Hm : m <= K) (H1 : m <= N1) (H2 : m <= N2),
  down_env_until (f γ) m H2 = down_env_until γ m H1.
Proof.
  intros N1 N2 K HK1 HK2 f Hf. intros. extensionality y. rewrite !down_env_up.
  rewrite <- (up_up _ _ _ Hm HK2 H2 y), Hf. f_equal. apply up_up.
Qed.

Lemma LR_map : forall N1 N2 K (HK1 : K <= N1) (HK2 : K <= N2) (f : attrs N1 -> attrs N2),
  (forall γ y, f γ (up_fin_until N2 HK2 y) = γ (up_fin_until N1 HK1 y)) ->
  forall k (A : Ty N1 k) mL x, mL <= K ->
  (forall C, bnd K C -> (LR_maybe (map_Ty f A) C mL x <-> LR_maybe A C mL x)) /\
  (forall C, bnd K C -> (LR_no (map_Ty f A) C mL x <-> LR_no A C mL x)).
Proof.
  intros N1 N2 K HK1 HK2 f Hf. pose proof (down_f N1 N2 K HK1 HK2 f Hf) as Df.
  induction A as [|γ B IHB|A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|q A IHA B IHB|A IHA];
    intros mL x HmL; split; intros C Hb; simpl in Hb |- *; unfold down_value, down_comp;
    try tauto.
  - (* thunk *)
    destruct (IHB mL x HmL) as [IB1 IB2].
    split; intros (mO & mI & γS & γI & ρ & M & HI & Hn & HL & Hnl & E1 & E2 & -> & HM);
      simpl in Hb.
    + exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hb HK1), HL, Hnl.
      split; [rewrite <- E1; symmetry; apply Df; auto|]. split; [auto|]. split; [auto|].
      revert HM; apply LRM_imp; [apply non_func_map | |]; intros T HT;
        first [apply (proj1 (IB1 _ (bnd_mono _ _ _ _ (bnd_down _ T mO) Hb))) | apply (proj1 (IB2 _ (bnd_mono _ _ _ _ (bnd_down _ T mO) Hb)))]; exact HT.
    + exists mO, mI, γS, γI, ρ, M, HI, (Nat.le_trans _ _ _ Hb HK2), HL, Hnl.
      split; [rewrite <- E1; apply Df; auto|]. split; [auto|]. split; [auto|].
      revert HM; apply LRM_imp; [symmetry; apply non_func_map | |]; intros T HT;
        first [apply (proj2 (IB1 _ (bnd_mono _ _ _ _ (bnd_down _ T mO) Hb))) | apply (proj2 (IB2 _ (bnd_mono _ _ _ _ (bnd_down _ T mO) Hb)))]; exact HT.
  - destruct (IHA1 mL x HmL) as [I1 _]. destruct (IHA2 mL x HmL) as [I2 _].
    split; intros (W1 & W2 & -> & H1 & H2); simpl in Hb; exists W1, W2;
      (split; [reflexivity|]); split; first [apply I1 | apply I2]; tauto.
  - destruct (IHA1 mL x HmL) as [I1 _]. destruct (IHA2 mL x HmL) as [I2 _].
    split; intros (W & [(-> & H) | (-> & H)]); simpl in Hb; exists W;
      [left | right | left | right]; (split; [reflexivity|]);
      first [apply I1 | apply I2]; tauto.
  - (* abs, maybe *)
    destruct (IHA mL x HmL) as [IA _]. destruct (IHB mL x HmL) as [IB _].
    split; intros (mO & mI & γS & γI & ρ & M & Hn & HI & HL & Hnl & E1 & -> & HW);
      simpl in Hb.
    + exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hb HK1), HI, HL, Hnl.
      split; [auto|]. split; [auto|]. intros W HWa.
      assert (HW0 : LR_maybe (map_Ty f A) (down_clos mO W) mL x).
      { apply IA; [eapply bnd_mono; [apply bnd_down | auto]|].
        apply LR_down; auto. }
      destruct (HW _ HW0) as [Hf' | (T & HT1 & HT2)];
        unfold down_value, down_comp in *; rewrite down_idem in *; [left; auto | right].
      exists T. split; [auto|]. apply IB; [eapply bnd_mono; [apply bnd_down | auto] | auto].
    + exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hb HK2), HI, HL, Hnl.
      split; [auto|]. split; [auto|]. intros W HWa.
      assert (HW0 : LR_maybe A (down_clos mO W) mL x).
      { apply IA; [eapply bnd_mono; [apply bnd_down | auto]|].
        apply LR_down; auto. }
      destruct (HW _ HW0) as [Hf' | (T & HT1 & HT2)];
        unfold down_value, down_comp in *; rewrite down_idem in *; [left; auto | right].
      exists T. split; [auto|]. apply IB; [eapply bnd_mono; [apply bnd_down | auto] | auto].
  - (* abs, no *)
    destruct (IHA mL x HmL) as [IA _]. destruct (IHB mL x HmL) as [_ IB].
    split; intros (mO & mI & γS & γI & ρ & M & Hn & HI & HL & Hnl & E1 & -> & HW);
      simpl in Hb.
    + exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hb HK1), HI, HL, Hnl.
      split; [auto|]. split; [auto|]. intros W HWa.
      assert (HW0 : LR_maybe (map_Ty f A) (down_clos mO W) mL x).
      { apply IA; [eapply bnd_mono; [apply bnd_down | auto]|].
        apply LR_down; auto. }
      destruct (HW _ HW0) as [Hf1 Hf2].
      unfold down_value, down_comp in *; rewrite down_idem in *.
      split; [intros; apply Hf1; apply non_func_map; auto|]. intros Hnf.
      assert (Hnf' : ~ non_func (map_Ty f B)) by (rewrite non_func_map; auto).
      destruct (Hf2 Hnf') as [? | (T & HT1 & HT2)]; [left; auto | right].
      exists T. split; [auto|]. apply IB; [eapply bnd_mono; [apply bnd_down | auto] | auto].
    + exists mO, mI, γS, γI, ρ, M, (Nat.le_trans _ _ _ Hb HK2), HI, HL, Hnl.
      split; [auto|]. split; [auto|]. intros W HWa.
      assert (HW0 : LR_maybe A (down_clos mO W) mL x).
      { apply IA; [eapply bnd_mono; [apply bnd_down | auto]|].
        apply LR_down; auto. }
      destruct (HW _ HW0) as [Hf1 Hf2].
      unfold down_value, down_comp in *; rewrite down_idem in *.
      split; [intros; apply Hf1; apply (proj1 (non_func_map _ _ f B)); auto|]. intros Hnf.
      assert (Hnf' : ~ non_func B) by (rewrite <- non_func_map; eauto).
      destruct (Hf2 Hnf') as [? | (T & HT1 & HT2)]; [left; auto | right].
      exists T. split; [auto|]. apply IB; [eapply bnd_mono; [apply bnd_down | auto] | auto].
  - destruct (IHA mL x HmL) as [IA _].
    split; intros (W & -> & H); simpl in Hb; exists W; split; auto; apply IA; auto.
Qed.


Lemma LR_lift : forall N q k (A : Ty N k) mL x C, mL <= N -> bnd N C ->
  (LR_maybe (up_Ty q A) C mL x <-> LR_maybe A C mL x) /\
  (LR_no (up_Ty q A) C mL x <-> LR_no A C mL x).
Proof.
  intros N q k A mL x C HmL Hb. unfold up_Ty.
  destruct (LR_map N (S N) N (le_n N) (le_S _ _ (le_n N)) (fun γ => q .: γ)) with (A := A) (mL := mL) (x := x)
    as [H1 H2]; auto.
  intros γ y. rewrite (up_S _ _ _ (le_n N)). reflexivity.
Qed.

Lemma LR_up : forall N q (A : Ty N ValFlag) mL x C, mL <= N ->
  LR_maybe A C mL x -> LR_maybe (up_Ty q A) C mL x.
Proof.
  intros. apply LR_lift; auto. eapply (proj1 (LR_bnd _ _ _ _ _ _)). eauto.
Qed.

Lemma down_ty_map : forall n k (A : Ty n k) m (H : m <= n),
  down_ty_until A m H = map_Ty (fun γ => down_env_until γ m H) A.
Proof. induction A; intros; simpl; f_equal; auto. Qed.

Lemma non_func_down : forall n (B : Ty n CompFlag) m (H : m <= n),
  non_func (down_ty_until B m H) <-> non_func B.
Proof. intros. rewrite down_ty_map. apply non_func_map. Qed.

Lemma LR_downty : forall N k (A : Ty N k) m (H : m <= N) mL x C, mL <= m ->
  (LR_maybe A C mL x -> LR_maybe (down_ty_until A m H) (down_clos m C) mL x) /\
  (LR_no A C mL x -> LR_no (down_ty_until A m H) (down_clos m C) mL x).
Proof.
  intros N k A m H mL x C HmL. rewrite down_ty_map.
  destruct (LR_map N m m H (le_n m) (fun γ => down_env_until γ m H)) with (A := A) (mL := mL) (x := x)
    as [H1 H2]; auto.
  - intros γ y. rewrite up_id, down_env_up. reflexivity.
  - split; intros HA; [apply H1 | apply H2]; try apply bnd_down; apply LR_down; auto.
Qed.

(** * Environments *)

Definition Good {N} (Γ : context N) (ρ : env N) mL (x : fin mL) (HL : mL <= N) :=
  ρ (up_fin_until N HL x) = Absent /\
  forall j, j <> up_fin_until N HL x -> LR_maybe (Γ j) (ρ j) mL x.

Lemma Good_ext : forall N (Γ : context N) ρ mL x HL (A : ValTy N) W,
  Good Γ ρ mL x HL -> LR_maybe A W mL x ->
  Good (ctx_insert A Γ) (W .: ρ) mL x (le_S _ _ HL).
Proof.
  intros N Γ ρ mL x HL A W [Ha Hj] HW. unfold Good.
  rewrite (up_S _ _ _ HL). split; [exact Ha|].
  intros [j|] Hne; simpl.
  - apply LR_up; auto. apply Hj. intro; subst; auto.
  - apply LR_up; auto.
Qed.

Lemma ext_strict : forall N (γ : attrs N) q mL (x : fin mL) (HL : mL <= N),
  (q .: γ) (up_fin_until (S N) (le_S _ _ HL) x) = γ (up_fin_until N HL x).
Proof. intros. rewrite (up_S _ _ _ HL). reflexivity. Qed.

Lemma strict_transfer : forall mL mO mI N (x : fin mL) (γI : attrs mI) (γ2 : attrs N)
  (HI : mO <= mI) (Hn : mO <= N) (HLo : mL <= mO) (Hnl : mL <= mI) (HL : mL <= N),
  down_env_until γI mO HI = down_env_until γ2 mO Hn ->
  down_env_until γI mL Hnl x = γ2 (up_fin_until N HL x).
Proof.
  intros. rewrite down_env_up. rewrite <- (up_up _ _ _ HLo HI Hnl x).
  rewrite <- down_env_up, H, down_env_up. f_equal. apply up_up.
Qed.


Ltac det_v HV Hρ E :=
  match type of HV with EvalVal _ _ ?V _ =>
    match goal with H' : EvalVal _ _ V _ |- _ =>
      tryif constr_eq H' HV then fail
      else pose proof (eval_val_det _ _ _ _ _ HV _ _ _ Hρ H') as E
    end
  end.

Ltac det_c HM Hρ E :=
  match type of HM with EvalComp _ _ ?M _ =>
    match goal with H' : EvalComp _ _ M _ |- _ =>
      tryif constr_eq H' HM then fail
      else pose proof (eval_comp_det _ _ _ _ _ HM _ _ _ Hρ H') as E
    end
  end.
(** * Failure propagation *)

Lemma fail_strict : forall n (ρ : env n) M (P R Q : Prop),
  EvalCompFail ρ M -> (P -> EvalCompFail ρ M) /\ (R -> EvalCompFail ρ M \/ Q).
Proof. auto. Qed.

Lemma fail_ret : forall n (ρ : env n) V, EvalValFail ρ V -> EvalCompFail ρ (cRet V).
Proof. intros n ρ V H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_let1 : forall n (ρ : env n) M M', EvalCompFail ρ M -> EvalCompFail ρ (cLet M M').
Proof. intros n ρ M M' H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_let2 : forall n (ρ : env n) γ1 M M' W,
  EvalComp γ1 ρ M (Return W) -> EvalCompFail (W .: ρ) M' -> EvalCompFail ρ (cLet M M').
Proof.
  intros n ρ γ1 M M' W HM H γ T ρ' Hρ Hev. inversion Hev; subst.
  det_c HM Hρ E.
  apply eq_return in E. destruct E as (W' & E & HW). inversion E; subst.
  eapply H; [|eassumption]. apply env_eq_cons; auto.
Qed.

Lemma fail_force1 : forall n (ρ : env n) V, EvalValFail ρ V -> EvalCompFail ρ (cForce V).
Proof. intros n ρ V H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_force2 : forall n (ρ : env n) γ1 V mO mI γS ρ0 M0,
  EvalVal γ1 ρ V (Thunk mO mI γS ρ0 M0) -> EvalCompFail ρ0 M0 -> EvalCompFail ρ (cForce V).
Proof.
  intros n ρ γ1 V mO mI γS ρ0 M0 HV H γ T ρ' Hρ Hev. inversion Hev; subst.
  det_v HV Hρ E.
  apply eq_thunk in E. destruct E as (? & ρ0' & E & Hρ0). inversion E; subst. inj_all.
  eapply H; eauto.
Qed.

Lemma fail_seq1 : forall n (ρ : env n) V M, EvalValFail ρ V -> EvalCompFail ρ (cSeq V M).
Proof. intros n ρ V M H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_seq2 : forall n (ρ : env n) V M, EvalCompFail ρ M -> EvalCompFail ρ (cSeq V M).
Proof. intros n ρ V M H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_split1 : forall n (ρ : env n) V M, EvalValFail ρ V -> EvalCompFail ρ (cSplit V M).
Proof. intros n ρ V M H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_split2 : forall n (ρ : env n) γ1 V M W1 W2,
  EvalVal γ1 ρ V (Pair W1 W2) -> EvalCompFail (W1 .: (W2 .: ρ)) M ->
  EvalCompFail ρ (cSplit V M).
Proof.
  intros n ρ γ1 V M W1 W2 HV H γ T ρ' Hρ Hev. inversion Hev; subst.
  det_v HV Hρ E.
  apply eq_pair in E. destruct E as (? & ? & E & ? & ?). inversion E; subst.
  eapply H; [|eassumption]. repeat apply env_eq_cons; auto.
Qed.

Lemma fail_case1 : forall n (ρ : env n) V M1 M2, EvalValFail ρ V -> EvalCompFail ρ (cCase V M1 M2).
Proof. intros n ρ V M1 M2 H γ T ρ' Hρ Hev. inversion Hev; subst; eapply H; eauto. Qed.

Lemma fail_case_l : forall n (ρ : env n) γ1 V M1 M2 W,
  EvalVal γ1 ρ V (Inl W) -> EvalCompFail (W .: ρ) M1 -> EvalCompFail ρ (cCase V M1 M2).
Proof.
  intros n ρ γ1 V M1 M2 W HV H γ T ρ' Hρ Hev. inversion Hev; subst;
    det_v HV Hρ E.
  - apply eq_inl in E. destruct E as (? & E & ?). inversion E; subst.
    eapply H; [|eassumption]. apply env_eq_cons; auto.
  - apply eq_inl in E. destruct E as (? & E & ?). discriminate.
Qed.

Lemma fail_case_r : forall n (ρ : env n) γ1 V M1 M2 W,
  EvalVal γ1 ρ V (Inr W) -> EvalCompFail (W .: ρ) M2 -> EvalCompFail ρ (cCase V M1 M2).
Proof.
  intros n ρ γ1 V M1 M2 W HV H γ T ρ' Hρ Hev. inversion Hev; subst;
    det_v HV Hρ E.
  - apply eq_inr in E. destruct E as (? & E & ?). discriminate.
  - apply eq_inr in E. destruct E as (? & E & ?). inversion E; subst.
    eapply H; [|eassumption]. apply env_eq_cons; auto.
Qed.

Lemma fail_app1 : forall n (ρ : env n) M V, EvalCompFail ρ M -> EvalCompFail ρ (cApp M V).
Proof. intros n ρ M V H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_app2 : forall n (ρ : env n) M V, EvalValFail ρ V -> EvalCompFail ρ (cApp M V).
Proof. intros n ρ M V H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma fail_app3 : forall n (ρ : env n) γ1 γ2 M V mO mI γS ρ0 M0 W,
  EvalComp γ1 ρ M (Closure mO mI γS ρ0 M0) -> EvalVal γ2 ρ V W ->
  EvalCompFail ((mO W↓ W) .: ρ0) M0 -> EvalCompFail ρ (cApp M V).
Proof.
  intros n ρ γ1 γ2 M V mO mI γS ρ0 M0 W HM HV H γ T ρ' Hρ Hev. inversion Hev; subst.
  det_c HM Hρ E.
  apply eq_closure in E. destruct E as (? & ρ0' & E & Hρ0). inversion E; subst. inj_all.
  det_v HV Hρ EW.
  eapply H; [|eassumption]. apply env_eq_cons; auto. apply down_eq; auto.
Qed.

Lemma fail_sub : forall n (ρ : env n) M, EvalCompFail ρ M -> EvalCompFail ρ (cSub M).
Proof. intros n ρ M H γ T ρ' Hρ Hev. inversion Hev; subst. eapply H; eauto. Qed.

Lemma add_strict' : forall n (γ1 γ2 : attrs n) y,
  (γ1 γ+ γ2) y = Strict -> γ1 y = Strict \/ γ2 y = Strict.
Proof. intros. apply add_strict. exact H. Qed.

Lemma add_nstrict' : forall n (γ1 γ2 : attrs n) y,
  (γ1 γ+ γ2) y <> Strict -> γ1 y <> Strict /\ γ2 y <> Strict.
Proof. intros. apply add_nstrict. exact H. Qed.

Lemma LR_down_maybe : forall N k (A : Ty N k) mL x C s,
  mL <= s -> LR_maybe A C mL x -> LR_maybe A (down_clos s C) mL x.
Proof. intros. apply LR_down; auto. Qed.

Lemma LR_down_no : forall N k (A : Ty N k) mL x C s,
  mL <= s -> LR_no A C mL x -> LR_no A (down_clos s C) mL x.
Proof. intros. apply LR_down; auto. Qed.

Lemma LR_downty_maybe : forall N k (A : Ty N k) m (H : m <= N) mL x C, mL <= m ->
  LR_maybe A C mL x -> LR_maybe (down_ty_until A m H) (down_clos m C) mL x.
Proof. intros. apply LR_downty; auto. Qed.

Lemma LR_downty_no : forall N k (A : Ty N k) m (H : m <= N) mL x C, mL <= m ->
  LR_no A C mL x -> LR_no (down_ty_until A m H) (down_clos m C) mL x.
Proof. intros. apply LR_downty; auto. Qed.

Lemma nf_down : forall n (B : Ty (S n) CompFlag) H,
  non_func (down_compTy_until B n H) -> non_func B.
Proof. intros. exact (proj1 (non_func_down _ B n H) H0). Qed.

Lemma nnf_down : forall n (B : Ty (S n) CompFlag) H,
  ~ non_func (down_compTy_until B n H) -> ~ non_func B.
Proof. intros n B H Hn Hc. apply Hn. exact (proj2 (non_func_down _ B n H) Hc). Qed.

Lemma nf_down2 : forall n (B : Ty (S (S n)) CompFlag) H,
  non_func (down_compTy_until B n H) -> non_func B.
Proof. intros. exact (proj1 (non_func_down _ B n H) H0). Qed.

Lemma nnf_down2 : forall n (B : Ty (S (S n)) CompFlag) H,
  ~ non_func (down_compTy_until B n H) -> ~ non_func B.
Proof. intros n B H Hn Hc. apply Hn. exact (proj2 (non_func_down _ B n H) Hc). Qed.

(** * Fundamental lemma *)

Scheme VWt_mut := Induction for VWt Sort Prop
  with CWt_mut := Induction for CWt Sort Prop.
Combined Scheme Wt_mut from VWt_mut, CWt_mut.

Definition PV n (γ : attrs n) (Γ : context n) (V : Val n) (A : ValTy n) :=
  forall mL (x : fin mL) (HL : mL <= n) ρ, Good Γ ρ mL x HL ->
  (γ (up_fin_until n HL x) = Strict -> EvalValFail ρ V) /\
  (γ (up_fin_until n HL x) <> Strict -> exists W, EvalVal γ ρ V W /\ LR_maybe A W mL x).

Definition PC n (γ : attrs n) (Γ : context n) (M : Comp n) (B : CompTy n) :=
  forall mL (x : fin mL) (HL : mL <= n) ρ, Good Γ ρ mL x HL ->
  (γ (up_fin_until n HL x) = Strict ->
     (non_func B -> EvalCompFail ρ M) /\
     (~ non_func B -> EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_no B T mL x)) /\
  (γ (up_fin_until n HL x) <> Strict ->
     EvalCompFail ρ M \/ exists T, EvalComp γ ρ M T /\ LR_maybe B T mL x).

Lemma fundamental : forall n γ Γ,
  (forall V A, VWt γ Γ V A -> PV n γ Γ V A) /\
  (forall M B, CWt γ Γ M B -> PC n γ Γ M B).
Proof.
  apply (Wt_mut (fun n γ Γ V A _ => PV n γ Γ V A) (fun n γ Γ M B _ => PC n γ Γ M B));
    unfold PV, PC.
  - (* Var *)
    intros n γ Γ i A -> -> mL x HL ρ [Ha Hj]. rewrite set_at.
    destruct (fin_eqb i (up_fin_until n HL x)) eqn:E.
    + apply fin_eqb_spec in E. subst i. split; [|intros C; congruence].
      intros _ γ' W ρ' Hρ Hev. inversion Hev; subst.
      match goal with H : _ <> Absent |- _ => apply H end.
      apply eq_absent. rewrite <- Ha. apply Hρ.
    + split; [intros C; discriminate C|]. intros _.
      assert (Hne : i <> up_fin_until n HL x).
      { intro Hc. subst. rewrite (proj2 (fin_eqb_spec _ _ _) eq_refl) in E. discriminate. }
      exists (ρ i). split; [|apply Hj; auto].
      econstructor; [reflexivity | reflexivity |].
      pose proof (LR_not_absent _ _ _ _ _ _ (Hj i Hne)) as Hn.
      intro Hc. rewrite Hc in Hn. discriminate.
  - (* Unit *)
    intros n γ Γ -> mL x HL ρ HG. split; [intros C; discriminate C|]. intros _.
    exists Unit. split; [constructor; reflexivity | reflexivity].
  - (* Thunk *)
    intros n γ Γ γ' M B HM IHM -> mL x HL ρ HG. split; [intros C; discriminate C|]. intros _.
    exists (Thunk n n γ' ρ M). split; [constructor; reflexivity|].
    simpl. exists n, n, γ', γ', ρ, M, (le_n n), (le_n n), HL, HL.
    split; [apply down_id|]. split; [apply down_id|]. split; [reflexivity|].
    unfold LRM. rewrite down_env_up. destruct (IHM mL x HL ρ HG) as [Hs Hns].
    split; intros Hx.
    + destruct (Hs Hx) as [H1 H2]. split; [auto|]. intros Hnf.
      destruct (H2 Hnf) as [?|(T & HT1 & HT2)]; [left; auto|right; exists T; split; [auto|]].
      apply LR_down_no; auto.
    + destruct (Hns Hx) as [?|(T & HT1 & HT2)]; [left; auto|right; exists T; split; [auto|]].
      apply LR_down_maybe; auto.
  - (* Pair *)
    intros n γ Γ γ1 γ2 V1 V2 A1 A2 HV1 IH1 HV2 IH2 -> mL x HL ρ HG.
    destruct (IH1 mL x HL ρ HG) as [S1 N1]. destruct (IH2 mL x HL ρ HG) as [S2 N2]. split.
    + intros Hs. apply add_strict' in Hs. intros γ' W ρ' Hρ Hev. inversion Hev; subst.
      destruct Hs as [Hs|Hs]; [eapply S1 | eapply S2]; eauto.
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as (W1 & E1 & L1). destruct (N2 Hs2) as (W2 & E2 & L2).
      exists (Pair W1 W2). split; [econstructor; eauto|]. simpl. exists W1, W2. auto.
  - (* Inl *)
    intros n γ Γ V1 A1 A2 HV IH mL x HL ρ HG. destruct (IH mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs γ' W ρ' Hρ Hev. inversion Hev; subst. eapply S1; eauto.
    + intros Hs. destruct (N1 Hs) as (W & E & L). exists (Inl W).
      split; [constructor; auto|]. simpl. exists W. left. auto.
  - (* Inr *)
    intros n γ Γ V1 A1 A2 HV IH mL x HL ρ HG. destruct (IH mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs γ' W ρ' Hρ Hev. inversion Hev; subst. eapply S1; eauto.
    + intros Hs. destruct (N1 Hs) as (W & E & L). exists (Inr W).
      split; [constructor; auto|]. simpl. exists W. right. auto.
  - (* Ret *)
    intros n γ Γ V A HV IH mL x HL ρ HG. destruct (IH mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs. apply fail_strict. apply fail_ret. auto.
    + intros Hs. right. destruct (N1 Hs) as (W & E & L). exists (Return W).
      split; [constructor; auto|]. simpl. eauto.
  - (* Let *)
    intros n γ Γ q M M' A B B' γ1 γ2 HM IHM HM' IHM' -> -> mL x HL ρ HG.
    destruct (IHM mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ1 (up_fin_until n HL x)) Strict) as [Hs1|Hs1].
      * apply fail_strict. apply fail_let1. apply (proj1 (S1 Hs1)). intros ? ? ? C; discriminate C.
      * assert (Hs2 : γ2 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (N1 Hs1) as [Hf | (T & HT & HL1)]; [apply fail_strict; apply fail_let1; auto|].
        simpl in HL1. destruct HL1 as (W & -> & HW).
        destruct (IHM' mL x (le_S _ _ HL) (W .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW)) as [S2 _].
        rewrite ext_strict in S2. destruct (S2 Hs2) as [F1 F2]. split.
        -- intros Hnf. eapply fail_let2; [eassumption|]. apply F1. eapply nf_down; eauto.
        -- intros Hnf. destruct (F2 (nnf_down _ _ _ Hnf)) as [?| (T' & HT' & HL')].
           ++ left; eapply fail_let2; eauto.
           ++ right. exists (n T↓ T'). split; [econstructor; eauto|].
              apply LR_downty_no; auto.
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as [Hf | (T & HT & HL1)]; [left; apply fail_let1; auto|].
      simpl in HL1. destruct HL1 as (W & -> & HW).
      destruct (IHM' mL x (le_S _ _ HL) (W .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW)) as [_ N2].
      rewrite ext_strict in N2. destruct (N2 Hs2) as [?| (T' & HT' & HL')].
      * left; eapply fail_let2; eauto.
      * right. exists (n T↓ T'). split; [econstructor; eauto|].
        apply LR_downty_maybe; auto.
  - (* Force *)
    intros n γ Γ V B γ1 γ2 HV IHV -> mL x HL ρ HG.
    destruct (IHV mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ1 (up_fin_until n HL x)) Strict) as [Hs1|Hs1].
      * apply fail_strict, fail_force1, S1, Hs1.
      * assert (Hs2 : γ2 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
        destruct HL1 as (mO & mI & γS & γI & ρ0 & M0 & HI & Hn & HLo & Hnl & E1 & E2 & -> & HM).
        destruct HM as [HMs _].
        rewrite (strict_transfer _ _ _ _ x γI γ2 HI Hn HLo Hnl HL) in HMs by congruence.
        destruct (HMs Hs2) as [F1 F2]. split.
        -- intros Hnf. eapply fail_force2; eauto.
        -- intros Hnf. destruct (F2 Hnf) as [?|(T' & HT' & HL')];
             [left; eapply fail_force2; eauto|].
           right. exists (mO T↓ T'). split; [|exact HL'].
           eapply E_Force; [exact HW | exact HT' | exact E2 | exact E1 | reflexivity | reflexivity].
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
      destruct HL1 as (mO & mI & γS & γI & ρ0 & M0 & HI & Hn & HLo & Hnl & E1 & E2 & -> & HM).
      destruct HM as [_ HMn].
      rewrite (strict_transfer _ _ _ _ x γI γ2 HI Hn HLo Hnl HL) in HMn by congruence.
      destruct (HMn Hs2) as [?|(T' & HT' & HL')]; [left; eapply fail_force2; eauto|].
      right. exists (mO T↓ T'). split; [|exact HL'].
      eapply E_Force; [exact HW | exact HT' | exact E2 | exact E1 | reflexivity | reflexivity].
  - (* Seq *)
    intros n γ Γ V M B γ1 γ2 HV IHV HM IHM -> mL x HL ρ HG.
    destruct (IHV mL x HL ρ HG) as [S1 N1]. destruct (IHM mL x HL ρ HG) as [S2 N2]. split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ1 (up_fin_until n HL x)) Strict) as [Hs1|Hs1].
      * apply fail_strict, fail_seq1, S1, Hs1.
      * assert (Hs2 : γ2 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (S2 Hs2) as [F1 F2]. destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1. subst W.
        split; [intros Hnf; apply fail_seq2; auto|]. intros Hnf.
        destruct (F2 Hnf) as [?|(T & HT & HLT)]; [left; apply fail_seq2; auto|].
        right. exists T. split; [econstructor; eauto|auto].
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1. subst W.
      destruct (N2 Hs2) as [?|(T & HT & HLT)]; [left; apply fail_seq2; auto|].
      right. exists T. split; [econstructor; eauto|auto].
  - (* Split *)
    intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' HV IHV HM IHM -> -> mL x HL ρ HG.
    destruct (IHV mL x HL ρ HG) as [S1 N1].
    assert (HG2 : forall W1 W2, LR_maybe A1 W1 mL x -> LR_maybe A2 W2 mL x ->
      Good (ctx_insert (Lazy A↑ A1) (ctx_insert A2 Γ)) (W1 .: (W2 .: ρ)) mL x
        (le_S _ _ (le_S _ _ HL))).
    { intros W1 W2 H1 H2. apply Good_ext; [apply Good_ext; auto|]. apply LR_up; auto. }
    split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ1 (up_fin_until n HL x)) Strict) as [Hs1|Hs1].
      * apply fail_strict, fail_split1, S1, Hs1.
      * assert (Hs2 : γ2 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
        destruct HL1 as (W1 & W2 & -> & H1 & H2).
        destruct (IHM mL x _ _ (HG2 W1 W2 H1 H2)) as [S2 _].
        rewrite !ext_strict in S2. destruct (S2 Hs2) as [F1 F2]. split.
        -- intros Hnf. eapply fail_split2; [eassumption|]. apply F1. eapply nf_down2; eauto.
        -- intros Hnf. destruct (F2 (nnf_down2 _ _ _ Hnf)) as [?| (T' & HT' & HL')].
           ++ left; eapply fail_split2; eauto.
           ++ right. exists (n T↓ T'). split; [econstructor; eauto|].
              apply LR_downty_no; auto.
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
      destruct HL1 as (W1 & W2 & -> & H1 & H2).
      destruct (IHM mL x _ _ (HG2 W1 W2 H1 H2)) as [_ N2].
      rewrite !ext_strict in N2. destruct (N2 Hs2) as [?| (T' & HT' & HL')].
      * left; eapply fail_split2; eauto.
      * right. exists (n T↓ T'). split; [econstructor; eauto|].
        apply LR_downty_maybe; auto.
  - (* Case *)
    intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 HV IHV HM1 IHM1 HM2 IHM2 -> -> e1
      mL x HL ρ HG.
    destruct (IHV mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ1 (up_fin_until n HL x)) Strict) as [Hs1|Hs1].
      * apply fail_strict, fail_case1, S1, Hs1.
      * assert (Hs2 : γ2 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
        destruct HL1 as (W' & [(-> & HW') | (-> & HW')]).
        -- destruct (IHM1 mL x (le_S _ _ HL) (W' .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW'))
             as [S2 _].
           rewrite ext_strict in S2. destruct (S2 Hs2) as [F1 F2]. split.
           ++ intros Hnf. eapply fail_case_l; [eassumption|]. apply F1. eapply nf_down; eauto.
           ++ intros Hnf. destruct (F2 (nnf_down _ _ _ Hnf)) as [?| (T' & HT' & HL')].
              ** left; eapply fail_case_l; eauto.
              ** right. exists (n T↓ T'). split; [eapply E_Casel; eauto|].
                 apply LR_downty_no; auto.
        -- destruct (IHM2 mL x (le_S _ _ HL) (W' .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW'))
             as [S2 _].
           rewrite ext_strict in S2. destruct (S2 Hs2) as [F1 F2]. split.
           ++ intros Hnf. eapply fail_case_r; [eassumption|]. apply F1.
              rewrite e1 in Hnf. eapply nf_down; eauto.
           ++ intros Hnf. rewrite e1 in Hnf.
              destruct (F2 (nnf_down _ _ _ Hnf)) as [?| (T' & HT' & HL')].
              ** left; eapply fail_case_r; eauto.
              ** right. exists (n T↓ T'). split; [eapply E_Caser; eauto|].
                 rewrite e1. apply LR_downty_no; auto.
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N1 Hs1) as (W & HW & HL1). simpl in HL1.
      destruct HL1 as (W' & [(-> & HW') | (-> & HW')]).
      * destruct (IHM1 mL x (le_S _ _ HL) (W' .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW'))
          as [_ N2].
        rewrite ext_strict in N2. destruct (N2 Hs2) as [?| (T' & HT' & HL')].
        -- left; eapply fail_case_l; eauto.
        -- right. exists (n T↓ T'). split; [eapply E_Casel; eauto|].
           apply LR_downty_maybe; auto.
      * destruct (IHM2 mL x (le_S _ _ HL) (W' .: ρ) (Good_ext _ _ _ _ _ _ _ _ HG HW'))
          as [_ N2].
        rewrite ext_strict in N2. destruct (N2 Hs2) as [?| (T' & HT' & HL')].
        -- left; eapply fail_case_r; eauto.
        -- right. exists (n T↓ T'). split; [eapply E_Caser; eauto|].
           rewrite e1. apply LR_downty_maybe; auto.
  - (* Abs *)
    intros n γ Γ q M A B B' HM IHM -> mL x HL ρ HG.
    assert (HGW : forall W, LR_maybe A W mL x ->
      Good (ctx_insert A Γ) ((n W↓ W) .: ρ) mL x (le_S _ _ HL)).
    { intros W HW. apply Good_ext; auto. apply LR_down_maybe; auto. }
    split.
    + intros Hs. split; [intros Hnf; exfalso; eapply Hnf; reflexivity|]. intros _. right.
      exists (Closure n n γ ρ M). split; [constructor|]. simpl.
      exists n, n, γ, γ, ρ, M, (le_n n), (le_n n), HL, HL.
      split; [apply down_id|]. split; [reflexivity|].
      intros W HW. destruct (IHM mL x _ _ (HGW W HW)) as [S2 _].
      rewrite ext_strict in S2. destruct (S2 Hs) as [F1 F2]. split.
      * intros Hnf. apply F1. eapply nf_down; eauto.
      * intros Hnf. destruct (F2 (nnf_down _ _ _ Hnf)) as [?|(T & HT & HLT)]; [left; auto|].
        right. exists T. split; [auto|]. apply LR_downty_no; auto.
    + intros Hs. right.
      exists (Closure n n γ ρ M). split; [constructor|]. simpl.
      exists n, n, γ, γ, ρ, M, (le_n n), (le_n n), HL, HL.
      split; [apply down_id|]. split; [reflexivity|].
      intros W HW. destruct (IHM mL x _ _ (HGW W HW)) as [_ N2].
      rewrite ext_strict in N2. destruct (N2 Hs) as [?|(T & HT & HLT)]; [left; auto|].
      right. exists T. split; [auto|]. apply LR_downty_maybe; auto.
  - (* App *)
    intros n γ Γ M q V γ1 γ2 A B HM IHM HV IHV -> mL x HL ρ HG.
    destruct (IHM mL x HL ρ HG) as [S1 N1]. destruct (IHV mL x HL ρ HG) as [S2 N2]. split.
    + intros Hs. apply add_strict' in Hs.
      destruct (attr_dec (γ2 (up_fin_until n HL x)) Strict) as [Hs2|Hs2].
      * apply fail_strict, fail_app2, S2, Hs2.
      * assert (Hs1 : γ1 (up_fin_until n HL x) = Strict) by (destruct Hs; congruence).
        destruct (N2 Hs2) as (W & HW & HLW).
        destruct (S1 Hs1) as [_ F].
        destruct (F (fun H => H q A B eq_refl)) as [?|(T & HT & HLT)];
          [apply fail_strict, fail_app1; auto|].
        simpl in HLT.
        destruct HLT as (mO & mI & γS & γI & ρ0 & M0 & Hn & HI & HLo & Hnl & E1 & -> & HC).
        destruct (HC W HLW) as [G1 G2]. split.
        -- intros Hnf. eapply fail_app3; eauto.
        -- intros Hnf. destruct (G2 Hnf) as [?|(T' & HT' & HLT')];
             [left; eapply fail_app3; eauto|].
           right. exists (mO T↓ T'). split; [|exact HLT'].
           eapply E_AppAbs; [exact HT | exact HW | symmetry; exact E1 | exact HT'
                            | reflexivity | reflexivity].
    + intros Hs. apply add_nstrict' in Hs. destruct Hs as [Hs1 Hs2].
      destruct (N2 Hs2) as (W & HW & HLW).
      destruct (N1 Hs1) as [?|(T & HT & HLT)]; [left; apply fail_app1; auto|].
      simpl in HLT.
      destruct HLT as (mO & mI & γS & γI & ρ0 & M0 & Hn & HI & HLo & Hnl & E1 & -> & HC).
      destruct (HC W HLW) as [?|(T' & HT' & HLT')]; [left; eapply fail_app3; eauto|].
      right. exists (mO T↓ T'). split; [|exact HLT'].
      eapply E_AppAbs; [exact HT | exact HW | symmetry; exact E1 | exact HT'
                       | reflexivity | reflexivity].
  - (* Sub *)
    intros n γ Γ M γ' B HM IHM Hle mL x HL ρ HG.
    destruct (IHM mL x HL ρ HG) as [S1 N1]. split.
    + intros Hs.
      assert (Hs' : γ' (up_fin_until n HL x) = Strict).
      { specialize (Hle (up_fin_until n HL x)). rewrite Hs in Hle.
        destruct (γ' (up_fin_until n HL x)); simpl in Hle; tauto. }
      destruct (S1 Hs') as [F1 F2]. split; [intros; apply fail_sub; auto|]. intros Hnf.
      destruct (F2 Hnf) as [?|(T & HT & HLT)]; [left; apply fail_sub; auto|].
      right. exists T. split; [econstructor; eauto|auto].
    + intros Hs. destruct (attr_dec (γ' (up_fin_until n HL x)) Strict) as [Hs'|Hs'].
      * destruct (S1 Hs') as [F1 F2].
        destruct (non_func_dec _ B) as [Hnf|Hnf]; [left; apply fail_sub; auto|].
        destruct (F2 Hnf) as [?|(T & HT & HLT)]; [left; apply fail_sub; auto|].
        right. exists T. split; [econstructor; eauto|]. apply LR_no_maybe; auto.
      * destruct (N1 Hs') as [?|(T & HT & HLT)]; [left; apply fail_sub; auto|].
        right. exists T. split; [econstructor; eauto|auto].
Qed.

(** * Main result *)

Theorem strict_explosion : forall n (γ : attrs n) (Γ : context n) (ρ : env n) i,
  ρ_not_ok γ ρ Γ n i ltac:(auto) ->
  (forall V A, VWt γ Γ V A -> EvalValFail ρ V) /\
  (forall M A, CWt γ Γ M (CF A) -> EvalCompFail ρ M).
Proof.
  intros n γ Γ ρ i (Hs & Ha & Hj).
  rewrite down_env_up in Hs, Ha.
  assert (HG : Good Γ ρ n i _) by (split; [exact Ha | exact Hj]).
  destruct (fundamental n γ Γ) as [FV FC]. split.
  - intros V A HV. exact (proj1 (FV V A HV n i _ ρ HG) Hs).
  - intros M A HM. apply (proj1 (proj1 (FC M (CF A) HM n i _ ρ HG) Hs)).
    intros ? ? ? C. discriminate C.
Qed.
