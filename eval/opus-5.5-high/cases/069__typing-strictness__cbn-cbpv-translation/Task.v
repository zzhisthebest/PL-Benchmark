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

From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import Arith.Peano_dec.
From Stdlib Require Import Lia.

(* attribute algebra *)
Lemma attr_add_assoc : forall a b c, a C+ (b C+ c) = (a C+ b) C+ c.
Proof. destruct a, b, c; reflexivity. Qed.
Lemma attr_add_comm : forall a b, a C+ b = b C+ a.
Proof. destruct a, b; reflexivity. Qed.

Ltac fext := apply functional_extensionality; intro.

Lemma vadd_assoc : forall n (a b c : attrs n), a γ+ (b γ+ c) = (a γ+ b) γ+ c.
Proof. intros; fext; apply attr_add_assoc. Qed.
Lemma vadd_comm : forall n (a b : attrs n), a γ+ b = b γ+ a.
Proof. intros; fext; apply attr_add_comm. Qed.
Lemma vadd_lazy_r : forall n (a : attrs n), a γ+ lazyvector = a.
Proof. intros; fext; unfold attr_vector_add, lazyvector; destruct (a x); reflexivity. Qed.
Lemma vadd_lazy_l : forall n (a : attrs n), lazyvector γ+ a = a.
Proof. intros; fext; unfold attr_vector_add, lazyvector; destruct (a x); reflexivity. Qed.
Lemma vadd_scons : forall n p q (a b : attrs n), (p .: a) γ+ (q .: b) = (p C+ q) .: (a γ+ b).
Proof. intros; fext; destruct x; reflexivity. Qed.
Lemma vadd_split : forall n (a : attrs (S n)), a = a None .: ren_env a shift.
Proof. intros; fext; destruct x; reflexivity. Qed.

(* map lemmas *)
Lemma map_Ty_map : forall n k (T : Ty n k) m p (f : attrs n -> attrs m) (g : attrs m -> attrs p),
  map_Ty g (map_Ty f T) = map_Ty (fun γ => g (f γ)) T.
Proof. induction T; intros; simpl; f_equal; auto. Qed.

Lemma ren_ty_map : forall n k (T : Ty n k) m (ξ : fin m -> fin n),
  ren_ty ξ T = map_Ty (fun γ => ren_env γ ξ) T.
Proof. induction T; intros; simpl; f_equal; auto. Qed.

Lemma ren_cbnTy_map : forall n (T : CbnTy n) m (ξ : ren m n),
  ren_cbnTy ξ T = map_cbnTy (fun γ => ren_env γ ξ) T.
Proof.
  induction T; intros; simpl; f_equal; auto.
  rewrite IHT2. f_equal. fext. fext. destruct x0; reflexivity.
Qed.

Lemma up_fin_until_1 : forall m k (e : k + m = S m) (i : fin m),
  eq_rect _ fin (shift_p k i) _ e = Some i.
Proof.
  intros. assert (k = 1) by lia. subst k.
  rewrite (UIP_nat _ _ e (eq_refl : 1 + m = S m)). reflexivity.
Qed.

Lemma up_fin_until_2 : forall m k (e : k + m = S (S m)) (i : fin m),
  eq_rect _ fin (shift_p k i) _ e = Some (Some i).
Proof.
  intros. assert (k = 2) by lia. subst k.
  rewrite (UIP_nat _ _ e (eq_refl : 2 + m = S (S m))). reflexivity.
Qed.

Lemma down_ty_until_map : forall n k (T : Ty n k) m H,
  down_ty_until T m H = map_Ty (fun γ => down_env_until γ m H) T.
Proof. induction T; intros; simpl; f_equal; auto. Qed.

Lemma down_until_1 : forall n k (T : Ty (S n) k) H,
  down_ty_until T n H = map_Ty (fun γ => ren_env γ shift) T.
Proof.
  intros. rewrite down_ty_until_map. f_equal. fext. fext.
  unfold down_env_until, up_fin_until, ren_env. rewrite up_fin_until_1. reflexivity.
Qed.

Lemma down_until_2 : forall n k (T : Ty (S (S n)) k) H,
  down_ty_until T n H = map_Ty (fun γ : attrs (S (S n)) => ren_env γ (fun i : fin n => Some (Some i) : fin (S (S n)))) T.
Proof.
  intros. rewrite down_ty_until_map. f_equal. fext. fext.
  unfold down_env_until, up_fin_until, ren_env. rewrite up_fin_until_2. reflexivity.
Qed.

(* translateType equations *)
Notation tT := translateType.

Lemma tT_arrow : forall n γI q γ (T1 : CbnTy n) T2,
  tT (TArrow γI q γ T1 T2) =
  (CAbs (q C+ snd (tT T2) None) (VThunk (γI γ+ snd (tT T1)) (fst (tT T1))) (down_ty (fst (tT T2))),
   γ γ+ (down_attrs (snd (tT T2)))).
Proof. intros; simpl; destruct (tT T1), (tT T2); reflexivity. Qed.
Lemma tT_prod : forall n γ1 γ2 (T1 T2 : CbnTy n),
  tT (TProd γ1 T1 γ2 T2) =
  (CF (VProd (VThunk (γ1 γ+ snd (tT T1)) (fst (tT T1))) (VThunk (γ2 γ+ snd (tT T2)) (fst (tT T2)))), lazyvector).
Proof. intros; simpl; destruct (tT T1), (tT T2); reflexivity. Qed.
Lemma tT_sum : forall n γ1 γ2 (T1 T2 : CbnTy n),
  tT (TSum γ1 T1 γ2 T2) =
  (CF (VSum (VThunk (γ1 γ+ snd (tT T1)) (fst (tT T1))) (VThunk (γ2 γ+ snd (tT T2)) (fst (tT T2)))), lazyvector).
Proof. intros; simpl; destruct (tT T1), (tT T2); reflexivity. Qed.

Definition hom {n m} (ξ : attrs n -> attrs m) :=
  (forall a b, ξ (a γ+ b) = ξ a γ+ ξ b) /\ ξ lazyvector = lazyvector.

Lemma hom_up : forall n m (ξ : attrs n -> attrs m), hom ξ -> hom (up_map ξ).
Proof.
  intros n m ξ [H1 H2]; split; intros; fext; destruct x; simpl; try reflexivity.
  - change (ren_env (a γ+ b) shift) with (ren_env a shift γ+ ren_env b shift).
    rewrite H1. reflexivity.
  - change (ren_env (@lazyvector (S n)) shift) with (@lazyvector n). rewrite H2. reflexivity.
Qed.

Lemma tT_map : forall n (T : CbnTy n) m (ξ : attrs n -> attrs m), hom ξ ->
  tT (map_cbnTy ξ T) = (map_Ty ξ (fst (tT T)), ξ (snd (tT T))).
Proof.
  induction T; intros m ξ Hξ; pose proof Hξ as [H1 H2].
  - simpl. rewrite H2. reflexivity.
  - simpl map_cbnTy. rewrite !tT_prod, IHT1, IHT2 by auto. simpl. rewrite H2, !H1. reflexivity.
  - simpl map_cbnTy. rewrite !tT_sum, IHT1, IHT2 by auto. simpl. rewrite H2, !H1. reflexivity.
  - simpl map_cbnTy. rewrite !tT_arrow, IHT1, IHT2 by (auto using hom_up). simpl.
    rewrite !H1. unfold down_ty. rewrite !ren_ty_map, !map_Ty_map. reflexivity.
Qed.

Lemma hom_ren : forall n m (ξ : ren m n), hom (fun γ => ren_env γ ξ).
Proof. split; reflexivity. Qed.
Lemma hom_lazy : forall n, hom (fun γ : attrs n => Lazy .: γ).
Proof. split; intros; fext; destruct x; reflexivity. Qed.

Lemma tT_down : forall n (T : CbnTy (S n)),
  tT (down_cbnTy T) = (down_ty (fst (tT T)), down_attrs (snd (tT T))).
Proof.
  intros. unfold down_cbnTy. rewrite ren_cbnTy_map, tT_map by apply hom_ren.
  unfold down_ty. rewrite ren_ty_map. reflexivity.
Qed.


(* weakening *)
Definition good {n m} (ξ : ren n m) (ζ : attrs n -> attrs m) :=
  hom ζ /\ (forall a b, a γ<= b -> ζ a γ<= ζ b) /\
  (forall i, ζ (lazyvector <- Strict @ i) = (lazyvector <- Strict @ ξ i)).

Lemma good_up : forall n m ξ (ζ : attrs n -> attrs m), good ξ ζ -> good (up_ren ξ) (up_map ζ).
Proof.
  intros n m ξ ζ [Hh [Hm Hv]]. split; [apply hom_up; auto|split].
  - intros a b Hab x. destruct x; simpl.
    + apply Hm. intro y. apply Hab.
    + apply Hab.
  - intros i. fext. destruct i, x; simpl; try reflexivity.
    + exact (f_equal (fun g => g f0) (Hv f)).
    + destruct Hh as [_ Hl]. exact (f_equal (fun g => g f) Hl).
Qed.

Lemma good_shift : forall n, good (@shift n) (fun γ => Lazy .: γ).
Proof.
  intros n. split; [apply hom_lazy|split].
  - intros a b Hab x. destruct x; simpl; auto; exact I.
  - intros i. fext. destruct x; reflexivity.
Qed.

Lemma up_map_scons : forall n m (ζ : attrs n -> attrs m) q γ, up_map ζ (q .: γ) = q .: ζ γ.
Proof. intros. fext. destruct x; reflexivity. Qed.

Lemma map_up_lazy : forall n m k (ζ : attrs n -> attrs m) (A : Ty n k),
  map_Ty (up_map ζ) (map_Ty (fun γ => Lazy .: γ) A) = map_Ty (fun γ => Lazy .: γ) (map_Ty ζ A).
Proof. intros. rewrite !map_Ty_map. reflexivity. Qed.

Lemma ctx_up : forall n m (ξ : ren n m) ζ (Γ : context n) Δ A,
  (forall i, Δ (ξ i) = map_Ty ζ (Γ i)) ->
  forall i, ctx_insert (map_Ty ζ A) Δ (up_ren ξ i) = map_Ty (up_map ζ) (ctx_insert A Γ i).
Proof.
  intros. destruct i; simpl; unfold up_valTy, up_Ty; rewrite ?H, map_up_lazy; reflexivity.
Qed.

Lemma down1_up : forall n m k (ζ : attrs n -> attrs m) (B : Ty (S n) k) H1 H2,
  map_Ty ζ (down_ty_until B n H1) = down_ty_until (map_Ty (up_map ζ) B) m H2.
Proof. intros. rewrite !down_until_1, !map_Ty_map. reflexivity. Qed.

Lemma down2_up : forall n m k (ζ : attrs n -> attrs m) (B : Ty (S (S n)) k) H1 H2,
  map_Ty ζ (down_ty_until B n H1) = down_ty_until (map_Ty (up_map (up_map ζ)) B) m H2.
Proof. intros. rewrite !down_until_2, !map_Ty_map. reflexivity. Qed.

Scheme VWt_mut := Induction for VWt Sort Prop with CWt_mut := Induction for CWt Sort Prop.

Lemma CWt_conv : forall n γ γ' (Γ : context n) M B B',
  CWt γ Γ M B -> γ = γ' -> B = B' -> CWt γ' Γ M B'.
Proof. intros; subst; auto. Qed.

Ltac ih_up := match goal with IH : context[ren_Comp _ ?M] |- CWt _ _ (ren_Comp _ ?M) _ => apply IH end;
  [repeat apply good_up; auto | repeat (apply ctx_up; intros); auto].

Lemma weaken_C : forall n γ (Γ : context n) M B, CWt γ Γ M B ->
  forall m (ξ : ren n m) ζ Δ, good ξ ζ -> (forall i, Δ (ξ i) = map_Ty ζ (Γ i)) ->
  CWt (ζ γ) Δ (ren_Comp ξ M) (map_Ty ζ B).
Proof.
  apply (CWt_mut
    (fun n γ Γ V A _ => forall m (ξ : ren n m) ζ Δ, good ξ ζ -> (forall i, Δ (ξ i) = map_Ty ζ (Γ i)) ->
      VWt (ζ γ) Δ (ren_Val ξ V) (map_Ty ζ A))
    (fun n γ Γ M B _ => forall m (ξ : ren n m) ζ Δ, good ξ ζ -> (forall i, Δ (ξ i) = map_Ty ζ (Γ i)) ->
      CWt (ζ γ) Δ (ren_Comp ξ M) (map_Ty ζ B)));
  intros; match goal with Hg : good _ _ |- _ => pose proof Hg as Hg2 end;
  destruct Hg2 as [[Hh Hl] [Hm Hv]]; subst; simpl.
  - econstructor; [symmetry; auto | auto].
  - rewrite Hl. constructor. reflexivity.
  - rewrite Hl. econstructor; [eauto | reflexivity].
  - rewrite Hh. econstructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - eapply T_Let with (q := q) (γ1 := ζ γ1) (γ2 := ζ γ2) (A := map_Ty ζ A)
      (B' := map_Ty (up_map ζ) B'); [eauto | | apply Hh | apply down1_up].
    rewrite <- up_map_scons. ih_up.
  - rewrite Hh. econstructor; [eauto | reflexivity].
  - rewrite Hh. econstructor; [eauto | eauto | reflexivity].
  - eapply T_Split with (q1 := q1) (q2 := q2) (γ1 := ζ γ1) (γ2 := ζ γ2)
      (A1 := map_Ty ζ A1) (A2 := map_Ty ζ A2)
      (B' := map_Ty (up_map (up_map ζ)) B'); [eauto | | apply Hh | apply down2_up].
    rewrite <- (up_map_scons _ _ ζ q2 γ2), <- (up_map_scons _ _ (up_map ζ) q1).
    unfold up_valTy, up_Ty. rewrite <- map_up_lazy.
    ih_up.
  - eapply T_Case with (q1 := q1) (q2 := q2) (γ1 := ζ γ1) (γ2 := ζ γ2)
      (A1 := map_Ty ζ A1) (A2 := map_Ty ζ A2)
      (B1 := map_Ty (up_map ζ) B1) (B2 := map_Ty (up_map ζ) B2);
      [eauto | | | apply Hh | apply down1_up | rewrite e1; apply down1_up].
    + rewrite <- up_map_scons. ih_up.
    + rewrite <- up_map_scons. ih_up.
  - econstructor; [| apply down1_up].
    rewrite <- up_map_scons. ih_up.
  - rewrite Hh. econstructor; [eauto | eauto | reflexivity].
  - econstructor; eauto.
Qed.

Lemma map_Ty_id : forall n k (T : Ty n k) (f : attrs n -> attrs n),
  (forall γ, f γ = γ) -> map_Ty f T = T.
Proof. induction T; intros; simpl; f_equal; auto. Qed.

Lemma tT_up : forall n (T : CbnTy n),
  tT (Lazy T↑ T) = (map_Ty (fun γ => Lazy .: γ) (fst (tT T)), Lazy .: snd (tT T)).
Proof. intros. unfold up_cbnTy. apply tT_map, hom_lazy. Qed.

Lemma tC_insert : forall n (T : CbnTy n) γ Γ,
  translateContext (cbnContext_insert T γ Γ) =
  ctx_insert (VThunk (γ γ+ snd (tT T)) (fst (tT T))) (translateContext Γ).
Proof.
  intros. fext. destruct x as [i|]; unfold translateContext, cbnContext_insert, ctx_insert; simpl.
  - destruct (Γ i) as [τ γ'] eqn:E. simpl. rewrite tT_up. destruct (tT τ) as [B s]. simpl.
    rewrite vadd_scons. reflexivity.
  - rewrite tT_up. destruct (tT T) as [B s]. simpl. rewrite vadd_scons. reflexivity.
Qed.

Lemma vadd_scons_l : forall n q (a : attrs n) s, (q .: a) γ+ s = (q C+ s None) .: (a γ+ down_attrs s).
Proof. intros. fext. destruct x; reflexivity. Qed.

Lemma up2_eq : forall n, @up2_ren' n = up_ren (up_ren shift).
Proof. intros. fext. destruct x as [[x|]|]; reflexivity. Qed.

Lemma strict_zero : forall n, (@lazyvector (S n) <- Strict @ var_zero) = Strict .: lazyvector.
Proof. intros. fext. destruct x; reflexivity. Qed.

Lemma strict_add : forall n (a : attrs n), Strict .: a = (Strict .: lazyvector) γ+ (Lazy .: a).
Proof. intros. fext. destruct x; [destruct (a f)|]; reflexivity. Qed.

Lemma tr_correct : forall n γ Γ e T, @cbnWt n γ Γ e T ->
  CWt (γ γ+ snd (tT T)) (translateContext Γ) (translateTerm e) (fst (tT T)).
Proof.
  induction 1 as
    [ n γ Γ i A γ' HΓ Hγ
    | n γ Γ Hγ
    | n γ Γ q γ1 t1 t2 T1 T2 T H1 IH1 H2 IH2 HT
    | n γ Γ γ1 γ2 t1 t2 T1 T2 H1 IH1 H2 IH2 Hγ
    | n γ Γ γ' γ'' t1 T1 T2 H1 IH1 Hγ
    | n γ Γ γ' γ'' t2 T1 T2 H1 IH1 Hγ
    | n γ Γ t1 t2 T γ1 γ2 H1 IH1 H2 IH2 Hγ
    | n γ Γ t1 t2 q1 q2 γ1 γ2 γ1' γ2' T1 T2 T T' H1 IH1 H2 IH2 Hγ HT
    | n γ Γ t1 t2 t3 q1 q2 γ1 γ2 γ1' γ2' TL1 TR1 T T2 T3 H1 IH1 H2 IH2 H3 IH3 Hγ HT2 HT3
    | n γ Γ q γInput γ' t T1 T2 H IH Hγ
    | n γ Γ t1 t2 q γ1 γInput γ3 T1 T2 T2' H1 IH1 H2 IH2 Hγ HT
    | n γ Γ γ' t T H IH Hle ]; simpl translateTerm.
  - (* Var *)
    subst γ. eapply T_Force with (γ1 := lazyvector <- Strict @ i) (γ2 := γ' γ+ snd (tT A)).
    + constructor; [|reflexivity].
      unfold translateContext. rewrite <- HΓ. destruct (tT A); reflexivity.
    + fext. unfold attr_vector_add, env_set, lazyvector.
      destruct (fin_eqb i x), (γ' x), (snd (tT A) x); reflexivity.
  - (* Unit *)
    subst γ. simpl. rewrite vadd_lazy_r. constructor. constructor. reflexivity.
  - (* Let *)
    subst T. rewrite tT_down. simpl.
    rewrite tC_insert in IH2.
    eapply T_Let with (γ1 := lazyvector) (γ2 := γ γ+ down_attrs (snd (tT T2)))
      (q := q C+ snd (tT T2) None) (B' := fst (tT T2)).
    + constructor. econstructor; [exact IH1 | reflexivity].
    + eapply CWt_conv; [exact IH2 | apply vadd_scons_l | reflexivity].
    + symmetry. apply vadd_lazy_l.
    + unfold down_compTy_until. rewrite down_until_1. unfold down_ty. apply ren_ty_map.
  - (* Pair *)
    subst γ. rewrite tT_prod. simpl. rewrite vadd_lazy_r.
    constructor. econstructor.
    + econstructor; [exact IH1 | reflexivity].
    + econstructor; [exact IH2 | reflexivity].
    + symmetry. apply vadd_lazy_l.
  - (* Inl *)
    subst γ. rewrite tT_sum. simpl. rewrite vadd_lazy_r.
    constructor. constructor. econstructor; [exact IH1 | reflexivity].
  - (* Inr *)
    subst γ. rewrite tT_sum. simpl. rewrite vadd_lazy_r.
    constructor. constructor. econstructor; [exact IH1 | reflexivity].
  - (* Seq *)
    subst γ. simpl in IH1. rewrite vadd_lazy_r in IH1.
    eapply T_Let with (γ1 := γ1) (γ2 := γ2 γ+ snd (tT T)) (q := Strict) (A := VUnit)
      (B' := map_Ty (fun γ => Lazy .: γ) (fst (tT T))).
    + exact IH1.
    + eapply T_Seq with (γ1 := Strict .: lazyvector) (γ2 := Lazy .: (γ2 γ+ snd (tT T))).
      * constructor; [reflexivity | symmetry; apply strict_zero].
      * apply (weaken_C _ _ _ _ _ IH2 _ shift (fun γ => Lazy .: γ)).
        -- apply good_shift.
        -- intros; reflexivity.
      * apply strict_add.
    + symmetry. apply vadd_assoc.
    + unfold down_compTy_until. rewrite down_until_1, map_Ty_map. symmetry. apply map_Ty_id. reflexivity.
  - (* Split *)
    subst γ T. rewrite !tT_down. simpl.
    rewrite tT_prod in IH1. simpl in IH1. rewrite vadd_lazy_r in IH1.
    rewrite !tC_insert, tT_up in IH2. simpl in IH2.
    rewrite (vadd_scons n Lazy Lazy γ1' (snd (tT T1))) in IH2.
    set (X1 := VThunk (γ1' γ+ snd (tT T1)) (fst (tT T1))) in *.
    set (X2 := VThunk (γ2' γ+ snd (tT T2)) (fst (tT T2))) in *.
    set (s := snd (tT T')) in *. set (B := fst (tT T')) in *.
    eapply T_Let with (γ1 := γ1) (γ2 := γ2 γ+ down_attrs (down_attrs s)) (q := Strict)
      (A := VProd X1 X2) (B' := map_Ty (fun γ => Lazy .: γ) (down_ty (down_ty B))).
    + exact IH1.
    + eapply T_Split with (q1 := q1 C+ s None) (q2 := q2 C+ s (Some None))
        (γ1 := Strict .: lazyvector) (γ2 := Lazy .: (γ2 γ+ down_attrs (down_attrs s)))
        (A1 := Lazy A↑ X1) (A2 := Lazy A↑ X2)
        (B' := map_Ty (up_map (up_map (fun γ => Lazy .: γ))) B).
      * constructor; [reflexivity | symmetry; apply strict_zero].
      * rewrite up2_eq. eapply CWt_conv.
        -- eapply weaken_C; [exact IH2 | apply good_up, good_up, good_shift |].
           intros [[i|]|]; unfold ctx_insert, up_valTy, up_Ty; simpl;
             rewrite ?map_Ty_map; reflexivity.
        -- fext. destruct x as [[[x|]|]|]; reflexivity.
        -- reflexivity.
      * apply strict_add.
      * unfold down_compTy_until. rewrite down_until_2. unfold down_ty. rewrite !ren_ty_map, !map_Ty_map. reflexivity.
    + symmetry. apply vadd_assoc.
    + unfold down_compTy_until. rewrite down_until_1, map_Ty_map. symmetry. apply map_Ty_id. reflexivity.
  - (* Case *)
    subst γ T. pose proof (f_equal tT HT3) as E. rewrite !tT_down in E.
    injection E as Ed Es.
    rewrite !tT_down. simpl.
    rewrite tT_sum in IH1. simpl in IH1. rewrite vadd_lazy_r in IH1.
    rewrite tC_insert in IH2, IH3.
    set (X1 := VThunk (γ1' γ+ snd (tT TL1)) (fst (tT TL1))) in *.
    set (X2 := VThunk (γ2' γ+ snd (tT TR1)) (fst (tT TR1))) in *.
    set (s2 := snd (tT T2)) in *. set (B2 := fst (tT T2)) in *.
    set (s3 := snd (tT T3)) in *. set (B3 := fst (tT T3)) in *.
    eapply T_Let with (γ1 := γ1) (γ2 := γ2 γ+ down_attrs s2) (q := Strict)
      (A := VSum X1 X2) (B' := map_Ty (fun γ => Lazy .: γ) (down_ty B2)).
    + exact IH1.
    + eapply T_Case with (q1 := q1 C+ s2 None) (q2 := q2 C+ s3 None)
        (γ1 := Strict .: lazyvector) (γ2 := Lazy .: (γ2 γ+ down_attrs s2))
        (A1 := Lazy A↑ X1) (A2 := Lazy A↑ X2)
        (B1 := map_Ty (up_map (fun γ => Lazy .: γ)) B2)
        (B2 := map_Ty (up_map (fun γ => Lazy .: γ)) B3).
      * constructor; [reflexivity | symmetry; apply strict_zero].
      * eapply CWt_conv.
        -- eapply weaken_C; [exact IH2 | apply good_up, good_shift |].
           apply ctx_up. intros; reflexivity.
        -- fext. destruct x as [[x|]|]; reflexivity.
        -- reflexivity.
      * eapply CWt_conv.
        -- eapply weaken_C; [exact IH3 | apply good_up, good_shift |].
           apply ctx_up. intros; reflexivity.
        -- rewrite Es. fext. destruct x as [[x|]|]; reflexivity.
        -- reflexivity.
      * apply strict_add.
      * unfold down_compTy_until. rewrite down_until_1. unfold down_ty. rewrite !ren_ty_map, !map_Ty_map. reflexivity.
      * rewrite Ed. unfold down_compTy_until. rewrite down_until_1. unfold down_ty. rewrite !ren_ty_map, !map_Ty_map. reflexivity.
    + symmetry. apply vadd_assoc.
    + unfold down_compTy_until. rewrite down_until_1, map_Ty_map. symmetry. apply map_Ty_id. reflexivity.
  - (* Abs *)
    subst γ. rewrite tT_arrow. simpl. rewrite vadd_lazy_l.
    rewrite tC_insert in IH.
    econstructor.
    + eapply CWt_conv; [exact IH | apply vadd_scons_l | reflexivity].
    + unfold down_compTy_until. rewrite down_until_1. unfold down_ty. apply ren_ty_map.
  - (* App *)
    subst γ T2. rewrite tT_down. simpl.
    rewrite tT_arrow in IH1. simpl in IH1.
    eapply T_App with (γ1 := γ1 γ+ (γ3 γ+ down_attrs (snd (tT T2')))) (γ2 := lazyvector).
    + exact IH1.
    + econstructor; [exact IH2 | reflexivity].
    + rewrite vadd_lazy_r. symmetry. apply vadd_assoc.
  - (* Sub *)
    econstructor; [exact IH |].
    intros x. specialize (Hle x). unfold attr_vector_add.
    destruct (γ x), (γ' x), (snd (tT T) x); simpl in *; tauto.
Qed.

Theorem translation_correct_returner :
    forall n (γ : attrs n) (Γ : cbnContext n) e T A γ',
    cbnWt γ Γ e T ->
    (CF A, γ') = translateType T ->
    CWt γ (translateContext Γ) (translateTerm e) (CF A).
Proof.
  intros n γ Γ e T A γ' Hwt HT.
  assert (Hs : snd (tT T) = lazyvector).
  { destruct T.
    - reflexivity.
    - rewrite tT_prod. reflexivity.
    - rewrite tT_sum. reflexivity.
    - rewrite tT_arrow in HT. discriminate. }
  pose proof (tr_correct _ _ _ _ _ Hwt) as Hc.
  rewrite Hs, vadd_lazy_r, <- HT in Hc. exact Hc.
Qed.
