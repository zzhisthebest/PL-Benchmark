Require Import strictness.cbpv.typing.

Require Export strictness.cbn.typing.

Fixpoint translateType {n} (T : CbnTy n) : CompTy n * attrs n :=
    match T with
    | TUnit => (CF VUnit, lazyvector)
    | TSum γ1' T1 γ2' T2 =>
        let '(A1, γ1) := translateType T1 in
        let '(A2, γ2) := translateType T2 in
        (CF (VSum (VThunk (γ1' γ+ γ1) A1) (VThunk (γ2' γ+ γ2) A2)), lazyvector)
    | TProd γ1 T1 γ2 T2 =>
        let '(A1, γ1') := translateType T1 in
        let '(A2, γ2') := translateType T2 in
        (CF (VProd (VThunk (γ1 γ+ γ1') A1) (VThunk (γ2 γ+ γ2') A2)), lazyvector)
    | TArrow γInput q γ T1 T2 =>
        let '(A, γ1') := translateType T1 in
        let '(B, γ2') := translateType T2 in
        (CAbs (q C+ γ2' None) (VThunk (γInput γ+ γ1') A) (down_ty B), γ γ+ (γ↓ γ2'))
    end.

Definition translateContext {n} (Γ : cbnContext n) : context n :=
    fun (i : fin n) =>
        let '(τ, γ) := (Γ i) in
        let '(B, γ') := translateType τ in
        VThunk (γ γ+ γ') B.

Fixpoint translateTerm {n} (e : Term n) : Comp n :=
    match e with
    | tVar i => cForce (vVar i)
    | tAbs e => cAbs (translateTerm e)
    | tApp e1 e2 =>
        cApp (translateTerm e1) (vThunk (translateTerm e2))
    | tLet t1 t2 =>
        cLet (cRet (vThunk (translateTerm t1))) (translateTerm t2)
    | tUnit => cRet vUnit
    | tSeq e1 e2 =>
        cLet
            (translateTerm e1)
            (cSeq (vVar var_zero) ((ren_Comp shift) (translateTerm e2)))
    | tPair e1 e2 =>
        cRet (vPair (vThunk (translateTerm e1)) (vThunk (translateTerm e2)))
    | tInl e => cRet (vInl (vThunk (translateTerm e)))
    | tInr e => cRet (vInr (vThunk (translateTerm e)))
    | tSplit e1 e2 =>
        cLet
            (translateTerm e1)
            (cSplit
                (vVar var_zero)
                ((ren_Comp up2_ren') (translateTerm e2)))
    | tCase e e1 e2 =>
        cLet (translateTerm e)
            (cCase (vVar var_zero)
                ((ren_Comp up_ren') (translateTerm e1))
                ((ren_Comp up_ren') (translateTerm e2)))
    | tSub e => cSub (translateTerm e)
    end.

From Stdlib Require Import FunctionalExtensionality Eqdep_dec Lia.

(* ---------- attribute algebra ---------- *)
Lemma attr_add_comm a b : a C+ b = b C+ a. Proof. destruct a, b; reflexivity. Qed.
Lemma attr_add_assoc a b c : (a C+ b) C+ c = a C+ (b C+ c). Proof. destruct a, b, c; reflexivity. Qed.
Lemma attr_add_lazy_l a : Lazy C+ a = a. Proof. destruct a; reflexivity. Qed.
Lemma attr_add_lazy_r a : a C+ Lazy = a. Proof. destruct a; reflexivity. Qed.
Lemma attr_add_strict_l a : Strict C+ a = Strict. Proof. destruct a; reflexivity. Qed.
Lemma attr_add_strict_r a : a C+ Strict = Strict. Proof. destruct a; reflexivity. Qed.

Lemma vadd_assoc {n} (a b c : attrs n) : ((a γ+ b) γ+ c) = (a γ+ (b γ+ c)).
Proof. extensionality i; unfold attr_vector_add; apply attr_add_assoc. Qed.
Lemma vadd_comm {n} (a b : attrs n) : (a γ+ b) = (b γ+ a).
Proof. extensionality i; unfold attr_vector_add; apply attr_add_comm. Qed.
Lemma vadd_lazy_l {n} (a : attrs n) : (lazyvector γ+ a) = a.
Proof. extensionality i; unfold attr_vector_add, lazyvector; apply attr_add_lazy_l. Qed.
Lemma vadd_lazy_r {n} (a : attrs n) : (a γ+ lazyvector) = a.
Proof. extensionality i; unfold attr_vector_add, lazyvector; apply attr_add_lazy_r. Qed.

Lemma attr_add_mono a a' b b' : a C<= a' -> b C<= b' -> (a C+ b) C<= (a' C+ b').
Proof. destruct a, a', b, b'; simpl; auto. Qed.

Lemma vadd_mono {n} (a a' b b' : attrs n) : a γ<= a' -> b γ<= b' -> (a γ+ b) γ<= (a' γ+ b').
Proof. intros H1 H2 i; unfold attr_vector_add; apply attr_add_mono; auto. Qed.

(* ---------- homomorphic attribute maps ---------- *)
Definition hom {n m} (ξ : attrs n -> attrs m) : Prop :=
  (forall g d, ξ (g γ+ d) = (ξ g γ+ ξ d)) /\ ξ lazyvector = lazyvector.

Lemma hom_up {n m} (ξ : attrs n -> attrs m) : hom ξ -> hom (up_map ξ).
Proof.
  intros [H1 H2]; split.
  - intros g d. extensionality fn. destruct fn as [f|]; [|reflexivity].
    unfold up_map. change (ren_env (g γ+ d) shift) with (ren_env g shift γ+ ren_env d shift).
    rewrite H1. reflexivity.
  - extensionality fn. destruct fn as [f|]; [|reflexivity].
    unfold up_map. change (ren_env lazyvector shift) with (@lazyvector n). rewrite H2. reflexivity.
Qed.

Lemma hom_lazy_cons {n} : hom (fun g : attrs n => Lazy .: g).
Proof.
  split.
  - intros g d. extensionality fn. destruct fn as [f|]; reflexivity.
  - extensionality fn. destruct fn as [f|]; reflexivity.
Qed.

(* ---------- map_Ty lemmas ---------- *)
Lemma map_Ty_ext {n m k} (f g : attrs n -> attrs m) (A : Ty n k) :
  (forall γ, f γ = g γ) -> map_Ty f A = map_Ty g A.
Proof. intros H. induction A; simpl; try rewrite H; congruence. Qed.

Lemma map_Ty_comp {n m p k} (f : attrs n -> attrs m) (g : attrs m -> attrs p) (A : Ty n k) :
  map_Ty g (map_Ty f A) = map_Ty (fun x => g (f x)) A.
Proof. induction A; simpl; rewrite ?IHA, ?IHA1, ?IHA2; reflexivity. Qed.

Lemma ren_ty_ren_ty {n m p k} (ξ : fin m -> fin n) (ζ : fin p -> fin m) (A : Ty n k) :
  ren_ty ζ (ren_ty ξ A) = ren_ty (fun i => ξ (ζ i)) A.
Proof. induction A; simpl; rewrite ?IHA, ?IHA1, ?IHA2; reflexivity. Qed.

Lemma ren_ty_ext {n m k} (ξ ζ : fin m -> fin n) (A : Ty n k) :
  (forall i, ξ i = ζ i) -> ren_ty ξ A = ren_ty ζ A.
Proof.
  intros H. assert (ξ = ζ) by (extensionality i; apply H). subst. reflexivity.
Qed.

Lemma ren_shift_map_up {n m k} (ext : attrs n -> attrs m) (A : Ty (S n) k) :
  ren_ty shift (map_Ty (up_map ext) A) = map_Ty ext (ren_ty shift A).
Proof. induction A; simpl; rewrite ?IHA, ?IHA1, ?IHA2; reflexivity. Qed.

Lemma ren_shift_map_cons {n k} (q : attr) (A : Ty n k) :
  ren_ty shift (map_Ty (fun g => q .: g) A) = A.
Proof.
  induction A; simpl; try congruence.
  f_equal; congruence.
Qed.

(* down_ty_until *)
Lemma eq_rect_shift_p n p (E : p + n = S n) (i : fin n) :
  p = 1 -> eq_rect _ fin (shift_p p i) _ E = Some i.
Proof.
  intros ->. assert (E = eq_refl) by apply UIP_dec, Nat.eq_dec. rewrite H. reflexivity.
Qed.

Lemma up_fin_until_1 n (H : n <= S n) (i : fin n) : up_fin_until (S n) H i = Some i.
Proof.
  unfold up_fin_until. apply eq_rect_shift_p. lia.
Qed.

Lemma eq_rect_shift_p2 n p (E : p + n = S (S n)) (i : fin n) :
  p = 2 -> eq_rect _ fin (shift_p p i) _ E = Some (Some i).
Proof.
  intros ->. assert (E = eq_refl) by apply UIP_dec, Nat.eq_dec. rewrite H. reflexivity.
Qed.

Lemma up_fin_until_2 n (H : n <= S (S n)) (i : fin n) : up_fin_until (S (S n)) H i = Some (Some i).
Proof.
  unfold up_fin_until. apply eq_rect_shift_p2. lia.
Qed.

Lemma down_ty_until_ren {n k} (A : Ty n k) m (H : m <= n) :
  down_ty_until A m H = ren_ty (up_fin_until n H) A.
Proof. induction A; simpl; rewrite ?IHA, ?IHA1, ?IHA2; reflexivity. Qed.

Lemma down_until_1 {n k} (A : Ty (S n) k) (H : n <= S n) : down_ty_until A n H = down_ty A.
Proof.
  rewrite down_ty_until_ren. apply ren_ty_ext. intros i. apply up_fin_until_1.
Qed.

Lemma down_until_2 {n k} (A : Ty (S (S n)) k) (H : n <= S (S n)) :
  down_ty_until A n H = down_ty (down_ty A).
Proof.
  rewrite down_ty_until_ren. unfold down_ty. rewrite ren_ty_ren_ty. apply ren_ty_ext.
  intros i. apply up_fin_until_2.
Qed.

(* ---------- translateType lemmas ---------- *)
Lemma translateType_ren {n} (T : CbnTy n) : forall m (ξ : fin m -> fin n),
  translateType (ren_cbnTy ξ T) =
    (ren_ty ξ (fst (translateType T)), ren_env (snd (translateType T)) ξ).
Proof.
  induction T; intros m ξ; simpl.
  - reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ); specialize (IHT2 m ξ);
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ); specialize (IHT2 m ξ);
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ); specialize (IHT2 (S m) (up_ren ξ));
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. simpl.
    unfold down_ty. rewrite !ren_ty_ren_ty. reflexivity.
Qed.

Lemma translateType_map {n} (T : CbnTy n) : forall m (ξ : attrs n -> attrs m), hom ξ ->
  translateType (map_cbnTy ξ T) =
    (map_Ty ξ (fst (translateType T)), ξ (snd (translateType T))).
Proof.
  induction T; intros m ξ Hξ; simpl.
  - simpl. destruct Hξ as [_ H2]. rewrite H2. reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ Hξ); specialize (IHT2 m ξ Hξ);
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. simpl.
    destruct Hξ as [H1 H2]. rewrite H2, !H1. reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ Hξ); specialize (IHT2 m ξ Hξ);
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. simpl.
    destruct Hξ as [H1 H2]. rewrite H2, !H1. reflexivity.
  - destruct (translateType T1) as [A1 g1] eqn:E1; destruct (translateType T2) as [A2 g2] eqn:E2.
    specialize (IHT1 m ξ Hξ); specialize (IHT2 (S m) (up_map ξ) (hom_up ξ Hξ));
      simpl in IHT1, IHT2; rewrite IHT1, IHT2. simpl.
    destruct Hξ as [H1 H2]. unfold down_ty. rewrite ren_shift_map_up.
    change (fun fn => γ fn C+ (γ↓ g2) fn) with (γ γ+ (γ↓ g2)).
    change (fun fn => γInput fn C+ g1 fn) with (γInput γ+ g1).
    rewrite (H1 γInput g1).
    rewrite (H1 γ (γ↓ g2)). reflexivity.
Qed.

(* ---------- renaming for CBPV typing ---------- *)
Record ren_ok {m n} (ξ : fin m -> fin n) (ext : attrs m -> attrs n) : Prop := {
  ro_add : forall g d, ext (g γ+ d) = (ext g γ+ ext d);
  ro_lazy : ext lazyvector = lazyvector;
  ro_var : forall i, ext (lazyvector <- Strict @ i) = (lazyvector <- Strict @ ξ i);
  ro_mono : forall g d, g γ<= d -> ext g γ<= ext d
}.

Definition ctx_rel {m n} (ξ : fin m -> fin n) (ext : attrs m -> attrs n) (Γ : context m) (Δ : context n) : Prop :=
  forall i, Δ (ξ i) = map_Ty ext (Γ i).

Lemma down_env_set_some {n} (i : fin n) :
  ren_env (lazyvector <- Strict @ (shift i)) shift = (lazyvector <- Strict @ i).
Proof. reflexivity. Qed.

Lemma down_env_set_none {n} :
  ren_env (lazyvector <- Strict @ (@var_zero n)) shift = lazyvector.
Proof. reflexivity. Qed.

Lemma ren_ok_up {m n} (ξ : fin m -> fin n) ext : ren_ok ξ ext -> ren_ok (up_ren ξ) (up_map ext).
Proof.
  intros Hok. destruct (hom_up ext (conj (ro_add _ _ Hok) (ro_lazy _ _ Hok))) as [H1 H2].
  constructor.
  - exact H1.
  - exact H2.
  - intros i. extensionality fn.
    destruct i as [i|]; destruct fn as [f|]; unfold up_map.
    + pose proof (equal_f (ro_var _ _ Hok i) f) as E. exact E.
    + reflexivity.
    + rewrite down_env_set_none. simpl. rewrite (ro_lazy _ _ Hok). reflexivity.
    + reflexivity.
  - intros g d Hgd [f|]; simpl.
    + apply (ro_mono _ _ Hok). intros j; apply Hgd.
    + apply Hgd.
Qed.

Lemma map_up_lazy {n m k} (ext : attrs n -> attrs m) (A : Ty n k) :
  map_Ty (up_map ext) (map_Ty (fun g => Lazy .: g) A) = map_Ty (fun g => Lazy .: g) (map_Ty ext A).
Proof.
  rewrite !map_Ty_comp. apply map_Ty_ext. intros g. reflexivity.
Qed.

Lemma ctx_rel_up {m n} (ξ : fin m -> fin n) ext (Γ : context m) (Δ : context n) A :
  ctx_rel ξ ext Γ Δ -> ctx_rel (up_ren ξ) (up_map ext) (ctx_insert A Γ) (ctx_insert (map_Ty ext A) Δ).
Proof.
  intros H [i|]; unfold ctx_insert; simpl.
  - unfold up_valTy, up_Ty. rewrite H, map_up_lazy. reflexivity.
  - unfold up_valTy, up_Ty. rewrite map_up_lazy. reflexivity.
Qed.

Scheme VWt_ind' := Induction for VWt Sort Prop
  with CWt_ind' := Induction for CWt Sort Prop.
Combined Scheme VCWt_ind from VWt_ind', CWt_ind'.

Theorem ren_typing : forall n (γ : attrs n) (Γ : context n),
  (forall V A, VWt γ Γ V A ->
    forall m (ξ : fin n -> fin m) ext Δ, ren_ok ξ ext -> ctx_rel ξ ext Γ Δ ->
    VWt (ext γ) Δ (ren_Val ξ V) (map_Ty ext A)) /\
  (forall M B, CWt γ Γ M B ->
    forall m (ξ : fin n -> fin m) ext Δ, ren_ok ξ ext -> ctx_rel ξ ext Γ Δ ->
    CWt (ext γ) Δ (ren_Comp ξ M) (map_Ty ext B)).
Proof.
  apply VCWt_ind.
  - (* Var *)
    intros n γ Γ i A e e0 m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_var _ _ Hok). apply T_Var; [symmetry; apply Hc | reflexivity].
  - (* Unit *)
    intros n γ Γ e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_lazy _ _ Hok). apply T_Unit; reflexivity.
  - (* Thunk *)
    intros n γ Γ γ' M B c IH e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_lazy _ _ Hok). apply T_Thunk; [eauto | reflexivity].
  - (* Pair *)
    intros n γ Γ γ1 γ2 V1 V2 A1 A2 v1 IH1 v2 IH2 e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok). eapply T_Pair; eauto.
  - (* Inl *)
    intros n γ Γ V1 A1 A2 v IH m ξ ext Δ Hok Hc; simpl. apply T_Inl; eauto.
  - (* Inr *)
    intros n γ Γ V2 A1 A2 v IH m ξ ext Δ Hok Hc; simpl. apply T_Inr; eauto.
  - (* Ret *)
    intros n γ Γ V A v IH m ξ ext Δ Hok Hc; simpl. apply T_Ret; eauto.
  - (* Let *)
    intros n γ Γ q M M' A B B' γ1 γ2 c IH c0 IH0 e e0 m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok).
    pose proof (IH0 _ _ _ _ (ren_ok_up _ _ Hok) (ctx_rel_up _ _ _ _ A Hc)) as H0.
    eapply T_Let; [eapply IH; eauto | exact H0 | reflexivity | ].
    unfold down_compTy_until; rewrite !down_until_1. unfold down_ty. rewrite ren_shift_map_up. reflexivity.
  - (* Force *)
    intros n γ Γ V B γ1 γ2 v IH e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok). eapply T_Force; [eapply IH; eauto | reflexivity].
  - (* Seq *)
    intros n γ Γ V M B γ1 γ2 v IH c IH0 e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok). eapply T_Seq; [eapply IH; eauto | eapply IH0; eauto | reflexivity].
  - (* Split *)
    intros n γ Γ q1 q2 V M γ1 γ2 A1 A2 B B' v IH c IH0 e e0 m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok).
    pose proof (ctx_rel_up _ _ _ _ A2 Hc) as Hc1.
    pose proof (ctx_rel_up _ _ _ _ (Lazy A↑ A1) Hc1) as Hc2.
    pose proof (IH0 _ _ _ _ (ren_ok_up _ _ (ren_ok_up _ _ Hok)) Hc2) as H0.
    unfold up_valTy, up_Ty in H0. rewrite map_up_lazy in H0.
    eapply T_Split; [eapply IH; eauto | exact H0 | reflexivity | ].
    unfold down_compTy_until; rewrite !down_until_2. unfold down_ty. rewrite ren_shift_map_up, ren_shift_map_up. reflexivity.
  - (* Case *)
    intros n γ Γ q1 q2 V M1 M2 γ1 γ2 A1 A2 B B1 B2 v IH c1 IH1 c2 IH2 e e1 e2 m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok).
    pose proof (IH1 _ _ _ _ (ren_ok_up _ _ Hok) (ctx_rel_up _ _ _ _ A1 Hc)) as H1.
    pose proof (IH2 _ _ _ _ (ren_ok_up _ _ Hok) (ctx_rel_up _ _ _ _ A2 Hc)) as H2.
    unfold down_compTy_until in e2; rewrite !down_until_1 in e2; unfold down_ty in e2.
    eapply T_Case; [eapply IH; eauto | exact H1 | exact H2 | reflexivity | | ].
    + unfold down_compTy_until; rewrite !down_until_1. unfold down_ty. rewrite ren_shift_map_up. reflexivity.
    + unfold down_compTy_until; rewrite !down_until_1. unfold down_ty. rewrite ren_shift_map_up, <- e2. reflexivity.
  - (* Abs *)
    intros n γ Γ q M A B B' c IH e m ξ ext Δ Hok Hc; subst; simpl.
    pose proof (IH _ _ _ _ (ren_ok_up _ _ Hok) (ctx_rel_up _ _ _ _ A Hc)) as H1.
    eapply T_Abs; [exact H1 | ].
    unfold down_compTy_until; rewrite !down_until_1. unfold down_ty. rewrite ren_shift_map_up. reflexivity.
  - (* App *)
    intros n γ Γ M q V γ1 γ2 A B c IH v IH0 e m ξ ext Δ Hok Hc; subst; simpl.
    rewrite (ro_add _ _ Hok). eapply T_App; [eapply IH; eauto | eapply IH0; eauto | reflexivity].
  - (* CSub *)
    intros n γ Γ M γ' B c IH l m ξ ext Δ Hok Hc; simpl.
    eapply T_CSub; [eapply IH; eauto | apply (ro_mono _ _ Hok); auto].
Qed.

(* ---------- instances ---------- *)
Definition lz {n} : attrs n -> attrs (S n) := fun g => Lazy .: g.

Lemma ren_ok_shift n : ren_ok (@shift n) lz.
Proof.
  constructor.
  - intros g d. extensionality fn. destruct fn as [f|]; reflexivity.
  - extensionality fn. destruct fn as [f|]; reflexivity.
  - intros i. extensionality fn. destruct fn as [f|]; reflexivity.
  - intros g d H [f|]; simpl; [apply H | exact I].
Qed.

Lemma ctx_rel_shift {n} (Γ : context n) A : ctx_rel shift lz Γ (ctx_insert A Γ).
Proof. intros i. reflexivity. Qed.

Lemma weaken_comp {n} (γ : attrs n) (Γ : context n) M B A :
  CWt γ Γ M B -> CWt (lz γ) (ctx_insert A Γ) (ren_Comp shift M) (map_Ty lz B).
Proof.
  intros H. destruct (ren_typing n γ Γ) as [_ H2].
  exact (H2 M B H _ shift lz _ (ren_ok_shift n) (ctx_rel_shift Γ A)).
Qed.

Lemma weaken_comp2 {n} (γ : attrs (S (S n))) (Γ : context (S (S n))) M B Δ :
  forall (ξ : fin (S (S n)) -> fin (S (S (S n)))) ext,
  CWt γ Γ M B -> ren_ok ξ ext -> ctx_rel ξ ext Γ Δ ->
  CWt (ext γ) Δ (ren_Comp ξ M) (map_Ty ext B).
Proof.
  intros ξ ext H Hok Hc. destruct (ren_typing _ γ Γ) as [_ H2].
  exact (H2 M B H _ ξ ext Δ Hok Hc).
Qed.

(* ---------- context translation ---------- *)
Lemma translateContext_insert {n} (T : CbnTy n) (γ : attrs n) (Γ : cbnContext n) :
  translateContext (cbnContext_insert T γ Γ) =
  ctx_insert (VThunk (γ γ+ snd (translateType T)) (fst (translateType T))) (translateContext Γ).
Proof.
  extensionality i. destruct i as [i|].
  - unfold translateContext, cbnContext_insert, ctx_insert; simpl.
    destruct (Γ i) as [τ γ0] eqn:E.
    pose proof (translateType_map τ _ (fun g => Lazy .: g) hom_lazy_cons) as H.
    unfold up_cbnTy. 
    destruct (translateType τ) as [Bτ gτ] eqn:E2. simpl in H. rewrite H.
    unfold up_valTy, up_Ty. simpl. f_equal. extensionality j. destruct j; reflexivity.
  - unfold translateContext, cbnContext_insert, ctx_insert; simpl.
    pose proof (translateType_map T _ (fun g => Lazy .: g) hom_lazy_cons) as H.
    unfold up_cbnTy.
    destruct (translateType T) as [Bτ gτ] eqn:E2. simpl in H. rewrite H.
    unfold up_valTy, up_Ty. simpl. f_equal. extensionality j. destruct j; reflexivity.
Qed.

Lemma down_until_cbn {n} (A : CompTy (S n)) :
  down_compTy_until A n (Nat.le_succ_diag_r n) = down_ty A.
Proof. unfold down_compTy_until; apply down_until_1. Qed.

Theorem translation_main :
  forall n (γ : attrs n) (Γ : cbnContext n) e T, cbnWt γ Γ e T ->
  forall B g, translateType T = (B, g) ->
  CWt (γ γ+ g) (translateContext Γ) (translateTerm e) B.
Proof.
  intros n γ Γ e T Hwt. induction Hwt; intros B g HT.
  - (* Var *)
    subst. simpl.
    eapply T_Force.
    + apply T_Var; [|reflexivity].
      unfold translateContext. rewrite <- H. rewrite HT. reflexivity.
    + extensionality j. unfold attr_vector_add, env_set.
      destruct (fin_eqb i j); [rewrite !attr_add_strict_l; reflexivity|rewrite attr_add_lazy_l; reflexivity].
  - (* Unit *)
    subst. simpl in HT. injection HT as <- <-. simpl.
    rewrite vadd_lazy_l. apply T_Ret. apply T_Unit. reflexivity.
  - (* Let *)
    subst. unfold down_cbnTy in HT. rewrite translateType_ren in HT.
    destruct (translateType T2) as [B2 g2] eqn:E2. simpl in HT. injection HT as <- <-.
    destruct (translateType T1) as [B1 g1] eqn:E1.
    pose proof (IHHwt1 B1 g1 eq_refl) as H1.
    pose proof (IHHwt2 B2 g2 eq_refl) as H2.
    rewrite translateContext_insert in H2. rewrite E1 in H2. simpl in H2.
    assert (Eq : ((q .: γ) γ+ g2) = ((q C+ g2 None) .: (γ γ+ ren_env g2 shift))).
    { extensionality j. destruct j as [j|]; reflexivity. }
    rewrite Eq in H2.
    simpl. eapply T_Let.
    + apply T_Ret. apply T_Thunk; [exact H1 | reflexivity].
    + exact H2.
    + rewrite vadd_lazy_l. reflexivity.
    + symmetry. apply down_until_cbn.
  - (* Pair *)
    subst. simpl in HT.
    destruct (translateType T1) as [B1 g1] eqn:E1; destruct (translateType T2) as [B2 g2] eqn:E2.
    injection HT as <- <-.
    pose proof (IHHwt1 B1 g1 eq_refl) as H1. pose proof (IHHwt2 B2 g2 eq_refl) as H2.
    simpl. rewrite vadd_lazy_l. apply T_Ret. eapply T_Pair.
    + apply T_Thunk; [exact H1 | reflexivity].
    + apply T_Thunk; [exact H2 | reflexivity].
    + symmetry. apply vadd_lazy_l.
  - (* Inl *)
    subst. simpl in HT.
    destruct (translateType T1) as [B1 g1] eqn:E1; destruct (translateType T2) as [B2 g2] eqn:E2.
    injection HT as <- <-.
    pose proof (IHHwt B1 g1 eq_refl) as H1.
    simpl. rewrite vadd_lazy_l. apply T_Ret. apply T_Inl.
    apply T_Thunk; [exact H1 | reflexivity].
  - (* Inr *)
    subst. simpl in HT.
    destruct (translateType T1) as [B1 g1] eqn:E1; destruct (translateType T2) as [B2 g2] eqn:E2.
    injection HT as <- <-.
    pose proof (IHHwt B2 g2 eq_refl) as H1.
    simpl. rewrite vadd_lazy_l. apply T_Ret. apply T_Inr.
    apply T_Thunk; [exact H1 | reflexivity].
  - (* Seq *)
    subst.
    pose proof (IHHwt1 (CF VUnit) lazyvector eq_refl) as H1.
    pose proof (IHHwt2 B g HT) as H2.
    pose proof (weaken_comp (γ2 γ+ g) _ _ _ VUnit H2) as W.
    simpl. eapply T_Let with (q := Strict) (γ1 := γ1 γ+ lazyvector) (γ2 := γ2 γ+ g) (B' := map_Ty lz B).
    + exact H1.
    + eapply T_Seq with (γ1 := lazyvector <- Strict @ var_zero) (γ2 := lz (γ2 γ+ g)).
      * apply T_Var; reflexivity.
      * exact W.
      * extensionality j. destruct j as [j|]; reflexivity.
    + rewrite vadd_lazy_r, vadd_assoc. reflexivity.
    + symmetry. rewrite down_until_cbn. exact (ren_shift_map_cons Lazy B).
  - (* Split *)
    subst γ T. unfold down_cbnTy in HT. rewrite translateType_ren in HT. rewrite translateType_ren in HT.
    destruct (translateType T') as [BT gT] eqn:ET. simpl in HT. injection HT as <- <-.
    destruct (translateType T1) as [A1 a1] eqn:E1; destruct (translateType T2) as [A2 a2] eqn:E2.
    set (X1 := VThunk (γ1' γ+ a1) A1). set (X2 := VThunk (γ2' γ+ a2) A2).
    set (Aprod := VProd X1 X2).
    pose proof (IHHwt1 (CF Aprod) lazyvector ltac:(simpl; rewrite E1, E2; reflexivity)) as Hs.
    pose proof (IHHwt2 BT gT eq_refl) as Hb.
    rewrite translateContext_insert in Hb. rewrite translateContext_insert in Hb.
    unfold up_cbnTy in Hb.
    rewrite (translateType_map T1 _ (fun g => Lazy .: g) hom_lazy_cons) in Hb.
    rewrite E1, E2 in Hb. simpl in Hb.
    assert (Y_eq : VThunk ((Lazy .: γ1') γ+ (Lazy .: a1)) (map_Ty (fun g : attrs n => Lazy .: g) A1) = map_Ty lz X1).
    { simpl. f_equal. extensionality j. destruct j as [j|]; reflexivity. }
    rewrite Y_eq in Hb.
    assert (c0 := ctx_rel_shift (translateContext Γ) Aprod).
    assert (c1 := ctx_rel_up _ _ _ _ X2 c0).
    assert (c2 := ctx_rel_up _ _ _ _ (map_Ty lz X1) c1).
    pose proof (proj2 (ren_typing _ _ _) _ _ Hb _ _ _ _ (ren_ok_up _ _ (ren_ok_up _ _ (ren_ok_shift n))) c2) as Hb'.
    assert (Eqd : map_Ty (up_map lz) (map_Ty lz X1) = map_Ty lz (map_Ty lz X1)) by apply map_up_lazy.
    rewrite Eqd in Hb'.
    assert (Eqa : up_map (up_map lz) ((q1 .: (q2 .: γ2)) γ+ gT)
      = ((q1 C+ gT None) .: ((q2 C+ gT (Some None)) .: lz (γ2 γ+ ren_env (ren_env gT shift) shift)))).
    { extensionality j. destruct j as [[[j|]|]|]; reflexivity. }
    rewrite Eqa in Hb'.
    assert (Eup : @up2_ren' n = up_ren (up_ren shift)).
    { extensionality j. destruct j as [[j|]|]; reflexivity. }
    simpl. rewrite Eup.
    eapply T_Let with (q := Strict) (A := Aprod) (γ1 := γ1 γ+ lazyvector)
      (γ2 := γ2 γ+ ren_env (ren_env gT shift) shift)
      (B' := map_Ty lz (ren_ty shift (ren_ty shift BT))).
    + exact Hs.
    + eapply T_Split with (A1 := map_Ty lz X1) (A2 := map_Ty lz X2)
        (γ1 := lazyvector <- Strict @ var_zero) (γ2 := lz (γ2 γ+ ren_env (ren_env gT shift) shift))
        (B' := map_Ty (up_map (up_map lz)) BT).
      * apply T_Var; reflexivity.
      * exact Hb'.
      * extensionality j. destruct j as [j|]; reflexivity.
      * unfold down_compTy_until. rewrite down_until_2. unfold down_ty.
        rewrite !ren_shift_map_up. reflexivity.
    + rewrite vadd_lazy_r, vadd_assoc. reflexivity.
    + symmetry. rewrite down_until_cbn. exact (ren_shift_map_cons Lazy _).
  - (* Case *)
    subst γ.
    destruct (translateType T2) as [B2 g2] eqn:E2. destruct (translateType T3) as [B3 g3] eqn:E3.
    destruct (translateType TL1) as [AL aL] eqn:EL. destruct (translateType TR1) as [AR aR] eqn:ER.
    assert (Hd2 : translateType T = (ren_ty shift B2, ren_env g2 shift))
      by (rewrite H0; unfold down_cbnTy; rewrite translateType_ren, E2; reflexivity).
    assert (Hd3 : translateType T = (ren_ty shift B3, ren_env g3 shift))
      by (rewrite H1; unfold down_cbnTy; rewrite translateType_ren, E3; reflexivity).
    rewrite Hd2 in HT. injection HT as <- <-.
    rewrite Hd2 in Hd3. injection Hd3 as HB23 Hg23.
    pose proof (IHHwt1 (CF (VSum (VThunk (γ1' γ+ aL) AL) (VThunk (γ2' γ+ aR) AR))) lazyvector
      ltac:(simpl; rewrite EL, ER; reflexivity)) as Hs.
    pose proof (IHHwt2 B2 g2 eq_refl) as Hb2.
    pose proof (IHHwt3 B3 g3 eq_refl) as Hb3.
    rewrite translateContext_insert, EL in Hb2. rewrite translateContext_insert, ER in Hb3.
    simpl in Hb2, Hb3.
    set (Asum := VSum (VThunk (γ1' γ+ aL) AL) (VThunk (γ2' γ+ aR) AR)).
    pose proof (proj2 (ren_typing _ _ _) _ _ Hb2 _ _ _ _ (ren_ok_up _ _ (ren_ok_shift n))
      (ctx_rel_up _ _ _ _ (VThunk (γ1' γ+ aL) AL) (ctx_rel_shift (translateContext Γ) Asum))) as Hb2'.
    pose proof (proj2 (ren_typing _ _ _) _ _ Hb3 _ _ _ _ (ren_ok_up _ _ (ren_ok_shift n))
      (ctx_rel_up _ _ _ _ (VThunk (γ2' γ+ aR) AR) (ctx_rel_shift (translateContext Γ) Asum))) as Hb3'.
    assert (Eq2 : up_map lz ((q1 .: γ2) γ+ g2) = ((q1 C+ g2 None) .: lz (γ2 γ+ ren_env g2 shift))).
    { extensionality j. destruct j as [[j|]|]; reflexivity. }
    assert (Eq3 : up_map lz ((q2 .: γ2) γ+ g3) = ((q2 C+ g3 None) .: lz (γ2 γ+ ren_env g2 shift))).
    { extensionality j. destruct j as [[j|]|]; try reflexivity.
      pose proof (equal_f Hg23 j) as E. cbn in E. cbn. unfold lz. cbn. unfold attr_vector_add. cbn. rewrite E. reflexivity. }
    rewrite Eq2 in Hb2'. rewrite Eq3 in Hb3'.
    simpl. eapply T_Let with (q := Strict) (A := Asum) (γ1 := γ1 γ+ lazyvector)
      (γ2 := γ2 γ+ ren_env g2 shift) (B' := map_Ty lz (ren_ty shift B2)).
    + exact Hs.
    + eapply T_Case with (A1 := map_Ty lz (VThunk (γ1' γ+ aL) AL)) (A2 := map_Ty lz (VThunk (γ2' γ+ aR) AR))
        (γ1 := lazyvector <- Strict @ var_zero) (γ2 := lz (γ2 γ+ ren_env g2 shift)).
      * apply T_Var; reflexivity.
      * exact Hb2'.
      * exact Hb3'.
      * extensionality j. destruct j as [j|]; reflexivity.
      * rewrite down_until_cbn. unfold down_ty. rewrite ren_shift_map_up. reflexivity.
      * rewrite down_until_cbn. unfold down_ty. rewrite ren_shift_map_up. rewrite HB23. reflexivity.
    + rewrite vadd_lazy_r, vadd_assoc. reflexivity.
    + symmetry. rewrite down_until_cbn. exact (ren_shift_map_cons Lazy _).
  - (* Abs *)
    subst γ. simpl in HT.
    destruct (translateType T1) as [A1 a1] eqn:E1; destruct (translateType T2) as [B2 g2] eqn:E2.
    injection HT as <- <-.
    pose proof (IHHwt B2 g2 eq_refl) as H2.
    rewrite translateContext_insert, E1 in H2. simpl in H2.
    assert (Eq : ((q .: γ') γ+ g2) = ((q C+ g2 None) .: (γ' γ+ (γ↓ g2)))).
    { extensionality j. destruct j as [j|]; reflexivity. }
    rewrite Eq in H2.
    simpl. rewrite vadd_lazy_l.
    eapply T_Abs; [exact H2 | symmetry; apply down_until_cbn].
  - (* App *)
    subst γ. subst T2. unfold down_cbnTy in HT. rewrite translateType_ren in HT.
    destruct (translateType T2') as [B2 g2] eqn:E2. simpl in HT. injection HT as <- <-.
    destruct (translateType T1) as [A1 a1] eqn:E1.
    pose proof (IHHwt1 (CAbs (q C+ g2 None) (VThunk (γInput γ+ a1) A1) (down_ty B2)) (γ3 γ+ (γ↓ g2))
      ltac:(simpl; rewrite E1, E2; reflexivity)) as H1.
    pose proof (IHHwt2 A1 a1 eq_refl) as H2.
    simpl. eapply T_App with (γ1 := γ1 γ+ (γ3 γ+ (γ↓ g2))) (γ2 := lazyvector).
    + exact H1.
    + apply T_Thunk; [exact H2 | reflexivity].
    + rewrite vadd_lazy_r, vadd_assoc. reflexivity.
  - (* Sub *)
    simpl. eapply T_CSub; [eapply IHHwt; eauto | ].
    apply vadd_mono; [assumption | intros j; destruct (g j); exact I].
Qed.

Theorem translation_correct_returner :
    forall n (γ : attrs n) (Γ : cbnContext n) e T A γ',
    cbnWt γ Γ e T ->
    (CF A, γ') = translateType T ->
    CWt γ (translateContext Γ) (translateTerm e) (CF A).
Proof.
  intros n γ Γ e T A γ' H HT.
  pose proof (translation_main n γ Γ e T H (CF A) γ' (eq_sym HT)) as H1.
  assert (Hg : γ' = lazyvector).
  { destruct T; simpl in HT.
    - injection HT as _ E. exact E.
    - destruct (translateType T1), (translateType T2). injection HT as _ E. exact E.
    - destruct (translateType T1), (translateType T2). injection HT as _ E. exact E.
    - destruct (translateType T1), (translateType T2). discriminate HT. }
  subst γ'. rewrite vadd_lazy_r in H1. exact H1.
Qed.

