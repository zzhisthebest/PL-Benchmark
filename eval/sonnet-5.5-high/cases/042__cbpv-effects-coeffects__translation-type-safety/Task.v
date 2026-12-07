Require full.CBN.translation full.CBV.translation.

Require Import Coq.Logic.FunctionalExtensionality.
Require Import full.CBPV.typing full.CBPV.renaming.

(* ---------- arithmetic on grades ---------- *)

Lemma Qadd_l : forall a, Qadd Qzero a = a.
Proof. intro a; apply (add_lident Q_POSR). Qed.
Lemma Qadd_r : forall a, Qadd a Qzero = a.
Proof. intro a; apply (add_rident Q_POSR). Qed.
Lemma Qmult_l : forall a, Qmult Qone a = a.
Proof. intro a; apply (mult_lident Q_POSR). Qed.
Lemma Qmult_r : forall a, Qmult a Qone = a.
Proof. intro a; apply (mult_rident Q_POSR). Qed.
Lemma Qmult_z_r : forall a, Qmult a Qzero = Qzero.
Proof. intro a; apply (zero_rannihilates Q_POSR). Qed.
Lemma Qmult_z_l : forall a, Qmult Qzero a = Qzero.
Proof. intro a; apply (zero_lannihilates Q_POSR). Qed.

Create HintDb Q.
Global Hint Rewrite Qadd_l Qadd_r Qmult_l Qmult_r Qmult_z_r Qmult_z_l : Q.

Ltac gv_destruct :=
  repeat match goal with
         | i : fin (S _) |- _ => destruct i as [i|]
         end.

Ltac gv :=
  apply functional_extensionality; intro;
  gv_destruct;
  cbv [scons gradeVecAdd gradeVecScale gradeVecZero];
  autorewrite with Q;
  try reflexivity.

Lemma q_or_1_one : q_or_1 Qone = Qone.
Proof.
  unfold q_or_1. destruct (Qeqb Qone Qzero) eqn:H.
  - apply eqb_eq in H. destruct (Qnontrivial H).
  - reflexivity.
Qed.

Lemma q_or_1_nz : forall q, q <> Qzero -> q_or_1 q = q.
Proof.
  intros q Hq. unfold q_or_1. destruct (Qeqb q Qzero) eqn:H.
  - apply eqb_eq in H. destruct (Hq H).
  - reflexivity.
Qed.

Lemma q_or_1_le_one : forall q, Qle q Qone -> q_or_1 q = q.
Proof.
  intros q Hle. apply q_or_1_nz. intro Hq. subst q.
  assert (Qle Qzero (Qadd Qone Qzero)) by (rewrite Qadd_r; exact Hle).
  destruct (Qsumzero _ _ H) as [H1 _]. exact (Qnontrivial H1).
Qed.

Lemma q_or_1_idem : forall q, q_or_1 (q_or_1 q) = q_or_1 q.
Proof.
  intro q. destruct (Qeqb q Qzero) eqn:H.
  - assert (q_or_1 q = Qone) by (unfold q_or_1; rewrite H; reflexivity).
    rewrite H0. apply q_or_1_one.
  - assert (q_or_1 q = q) by (unfold q_or_1; rewrite H; reflexivity).
    rewrite H0. exact H0.
Qed.

Lemma eff_id : ϵ E+ ϵ = ϵ.
Proof. apply eff_idL. Qed.

(* ---------- renaming for CBPV typing ---------- *)

Definition RenOK {m n} (ξ : fin m -> fin n) (P : gradeVec m -> gradeVec n) : Prop :=
  (forall γ i, P γ (ξ i) = γ i) /\
  (forall γ j, (forall i, ξ i <> j) -> P γ j = Qzero) /\
  (forall j, (exists i, ξ i = j) \/ (forall i, ξ i <> j)) /\
  (forall γ1 γ2, P (γ1 Q+ γ2) = P γ1 Q+ P γ2) /\
  (forall q γ, P (q Q* γ) = q Q* P γ) /\
  (forall γ γ', γ Q<= γ' -> P γ Q<= P γ') /\
  (P (0s) = 0s).

Definition upP {m n} (P : gradeVec m -> gradeVec n) : gradeVec (S m) -> gradeVec (S n) :=
  fun γ => (γ var_zero) .: P (fun i => γ (shift i)).

Lemma RenOK_up : forall m n (ξ : fin m -> fin n) P,
  RenOK ξ P -> RenOK (up_ren ξ) (upP P).
Proof.
  intros m n ξ P (R1 & R2 & R3 & R4 & R5 & R6 & R7).
  repeat split.
  - intros γ i. destruct i as [i|].
    + exact (R1 (fun i => γ (Some i)) i).
    + reflexivity.
  - intros γ j Hj. destruct j as [j|].
    + exact (R2 (fun i => γ (Some i)) j
        (fun i Hi => Hj (Some i) (f_equal Some Hi))).
    + exfalso. exact (Hj None eq_refl).
  - intro j. destruct j as [j|].
    + destruct (R3 j) as [[i Hi]|Hn].
      * left. exists (Some i). cbv [up_ren scons funcomp shift]. rewrite Hi. reflexivity.
      * right. intros i. destruct i as [i|].
        -- intro H. apply (Hn i). cbv [up_ren scons funcomp shift] in H.
           congruence.
        -- cbv [up_ren scons]. discriminate.
    + left. exists None. reflexivity.
  - intros γ1 γ2. apply functional_extensionality. intro j. destruct j as [j|].
    + exact (equal_f (R4 (fun i => γ1 (Some i)) (fun i => γ2 (Some i))) j).
    + reflexivity.
  - intros q γ. apply functional_extensionality. intro j. destruct j as [j|].
    + exact (equal_f (R5 q (fun i => γ (Some i))) j).
    + reflexivity.
  - intros γ γ' H j. destruct j as [j|].
    + exact (R6 (fun i => γ (Some i)) (fun i => γ' (Some i))
               (fun i => H (Some i)) j).
    + exact (H None).
  - apply functional_extensionality. intro j. destruct j as [j|].
    + exact (equal_f R7 j).
    + reflexivity.
Qed.

Lemma ctx_up : forall m n (ξ : fin m -> fin n) (Γ : context m) (Γ' : context n) A,
  (forall i, Γ' (ξ i) = Γ i) ->
  forall i, (A .: Γ') (up_ren ξ i) = (A .: Γ) i.
Proof.
  intros m n ξ Γ Γ' A H i. destruct i as [i|].
  - exact (H i).
  - reflexivity.
Qed.

Scheme VWt_mind := Induction for VWt Sort Prop
  with CWt_mind := Induction for CWt Sort Prop.
Combined Scheme VCWt_mind from VWt_mind, CWt_mind.

Theorem ren_typing_aux : forall n (γ : gradeVec n) (Γ : context n),
  (forall V A, VWt γ Γ V A ->
    forall n' (ξ : fin n -> fin n') P (Γ' : context n'), RenOK ξ P ->
    (forall i, Γ' (ξ i) = Γ i) -> VWt (P γ) Γ' (ren_Val ξ V) A) /\
  (forall M B ϕ, CWt γ Γ M B ϕ ->
    forall n' (ξ : fin n -> fin n') P (Γ' : context n'), RenOK ξ P ->
    (forall i, Γ' (ξ i) = Γ i) -> CWt (P γ) Γ' (ren_Comp ξ M) B ϕ).
Proof.
  apply (VCWt_mind
    (fun n γ Γ V A _ => forall n' (ξ : fin n -> fin n') P (Γ' : context n'), RenOK ξ P ->
      (forall i, Γ' (ξ i) = Γ i) -> VWt (P γ) Γ' (ren_Val ξ V) A)
    (fun n γ Γ M B ϕ _ => forall n' (ξ : fin n -> fin n') P (Γ' : context n'), RenOK ξ P ->
      (forall i, Γ' (ξ i) = Γ i) -> CWt (P γ) Γ' (ren_Comp ξ M) B ϕ)).
  - (* T_Var *)
    intros n γ Γ i e e0 n' ξ P Γ' HR HG.
    destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    rewrite <- (HG i). simpl. apply T_Var.
    + rewrite R1. exact e.
    + intros j Hj. destruct (R3 j) as [[i' Hi']|Hn].
      * subst j. rewrite R1. apply e0. intro Heq. apply Hj. rewrite Heq. reflexivity.
      * apply R2. exact Hn.
  - intros n γ Γ M B ϕ c IH n' ξ P Γ' HR HG. simpl. apply T_Thunk. eapply IH; eauto.
  - intros n γ Γ e n' ξ P Γ' HR HG. subst γ. simpl. apply T_Unit. apply HR.
  - intros n γ Γ V1 V2 A1 A2 γ1 γ2 v1 IH1 v2 IH2 e n' ξ P Γ' HR HG.
    subst γ. simpl. eapply T_VPair; [eapply IH1; eauto | eapply IH2; eauto | apply HR].
  - intros n γ Γ V A1 A2 v IH n' ξ P Γ' HR HG. simpl. apply T_Inl. eapply IH; eauto.
  - intros n γ Γ V A1 A2 v IH n' ξ P Γ' HR HG. simpl. apply T_Inr. eapply IH; eauto.
  - intros n γ Γ V A γ' v IH g n' ξ P Γ' HR HG. eapply T_VSub; [eapply IH; eauto | apply HR; exact g].
  - (* T_Abs *)
    intros n γ Γ q q' M A B ϕ c IH l n' ξ P Γ' HR HG. simpl.
    eapply T_Abs; [|exact l].
    exact (IH (S n') (up_ren ξ) (upP P) (A .: Γ') (RenOK_up _ _ _ _ HR) (ctx_up _ _ _ _ _ _ HG)).
  - intros n γ Γ q M V A B γ1 γ2 ϕ c IH1 v IH2 e n' ξ P Γ' HR HG.
    subst γ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_App; [eapply IH1; eauto | eapply IH2; eauto | rewrite R4, R5; reflexivity].
  - intros n γ Γ V B ϕ v IH n' ξ P Γ' HR HG. simpl. apply T_Force. eapply IH; eauto.
  - (* T_Split *)
    intros n γ Γ q V N A1 A2 B γ1 γ2 ϕ v IH1 c IH2 e n' ξ P Γ' HR HG.
    subst γ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_Split.
    + eapply IH1; eauto.
    + exact (IH2 (S (S n')) (up_ren (up_ren ξ)) (upP (upP P)) (A1 .: (A2 .: Γ'))
        (RenOK_up _ _ _ _ (RenOK_up _ _ _ _ HRe))
        (ctx_up _ _ _ _ _ _ (ctx_up _ _ _ _ _ _ HG))).
    + rewrite R4, R5. reflexivity.
  - intros n γ Γ q V A γ1 ϕ v IH e e0 n' ξ P Γ' HR HG.
    subst γ ϕ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_Ret; [eapply IH; eauto | rewrite R5; reflexivity | reflexivity].
  - (* T_Let *)
    intros n γ Γ q1 q2 q' M N A B γ1 γ2 ϕ1 ϕ2 ϕ e c IH1 c0 IH2 e0 e1 n' ξ P Γ' HR HG.
    subst γ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_Let; [exact e | eapply IH1; eauto | | rewrite R4, R5; reflexivity | exact e1].
    exact (IH2 (S n') (up_ren ξ) (upP P) (A .: Γ')
        (RenOK_up _ _ _ _ HRe) (ctx_up _ _ _ _ _ _ HG)).
  - intros n γ Γ M1 M2 B1 B2 ϕ c1 IH1 c2 IH2 n' ξ P Γ' HR HG. simpl.
    apply T_CPair; [eapply IH1; eauto | eapply IH2; eauto].
  - intros n γ Γ M B1 B2 ϕ c IH n' ξ P Γ' HR HG. simpl. eapply T_Fst; eapply IH; eauto.
  - intros n γ Γ M B1 B2 ϕ c IH n' ξ P Γ' HR HG. simpl. eapply T_Snd; eapply IH; eauto.
  - intros n γ Γ V N B γ1 γ2 ϕ v IH1 c IH2 e n' ξ P Γ' HR HG.
    subst γ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_Seq; [eapply IH1; eauto | eapply IH2; eauto | apply R4].
  - (* T_Case *)
    intros n γ Γ q V M1 M2 A1 A2 B γ1 γ2 ϕ v IH1 c1 IH2 c2 IH3 e l n' ξ P Γ' HR HG.
    subst γ. simpl. pose proof HR as HRe; destruct HR as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
    eapply T_Case.
    + eapply IH1; eauto.
    + exact (IH2 (S n') (up_ren ξ) (upP P) (A1 .: Γ')
        (RenOK_up _ _ _ _ HRe) (ctx_up _ _ _ _ _ _ HG)).
    + exact (IH3 (S n') (up_ren ξ) (upP P) (A2 .: Γ')
        (RenOK_up _ _ _ _ HRe) (ctx_up _ _ _ _ _ _ HG)).
    + rewrite R4, R5. reflexivity.
    + exact l.
  - intros n γ Γ ϕ e e0 n' ξ P Γ' HR HG. subst γ ϕ. simpl. apply T_Tick; [apply HR | reflexivity].
  - intros n γ Γ M B γ' ϕ c IH g n' ξ P Γ' HR HG.
    eapply T_CSub; [eapply IH; eauto | apply HR; exact g].
  - intros n γ Γ M B ϕ ϕ' c IH s n' ξ P Γ' HR HG.
    eapply T_SubEff; [eapply IH; eauto | exact s].
  - (* T_LetZero *)
    intros n γ Γ q1 M N A B γ1 γ2 ϕ2 ϕ c IH1 c0 IH2 e e0 n' ξ P Γ' HR HG.
    subst γ ϕ. simpl.
    eapply T_LetZero; [eapply IH1; eauto | | reflexivity | reflexivity].
    exact (IH2 (S n') (up_ren ξ) (upP P) (A .: Γ')
        (RenOK_up _ _ _ _ HR) (ctx_up _ _ _ _ _ _ HG)).
Qed.

Lemma RenOK_shift : forall n, RenOK (@shift n) (fun γ => Qzero .: γ).
Proof.
  intro n. repeat split.
  - intros γ j Hj. destruct j as [j|].
    + exfalso. exact (Hj j eq_refl).
    + reflexivity.
  - intro j. destruct j as [j|].
    + left. exists j. reflexivity.
    + right. intro i. discriminate.
  - intros γ1 γ2. gv.
  - intros q γ. gv.
  - intros γ γ' H j. destruct j as [j|].
    + exact (H j).
    + apply (le_refl Q_POSR).
  - gv.
Qed.

Lemma ren_typing_comp : forall n (γ : gradeVec n) (Γ : context n) M B ϕ,
  CWt γ Γ M B ϕ ->
  forall n' (ξ : fin n -> fin n') P (Γ' : context n'), RenOK ξ P ->
  (forall i, Γ' (ξ i) = Γ i) -> CWt (P γ) Γ' (ren_Comp ξ M) B ϕ.
Proof. intros n γ Γ. exact (proj2 (ren_typing_aux n γ Γ)). Qed.

Lemma weaken0 : forall n (γ : gradeVec n) (Γ : context n) M B ϕ A,
  CWt γ Γ M B ϕ -> CWt (Qzero .: γ) (A .: Γ) (ren_Comp shift M) B ϕ.
Proof.
  intros n γ Γ M B ϕ A H.
  exact (ren_typing_comp n γ Γ M B ϕ H (S n) shift _ (A .: Γ) (RenOK_shift n) (fun i => eq_refl)).
Qed.

Lemma weaken1 : forall n (γ : gradeVec n) (Γ : context n) M B ϕ q A A',
  CWt (q .: γ) (A .: Γ) M B ϕ ->
  CWt (q .: (Qzero .: γ)) (A .: (A' .: Γ)) (ren_Comp up_ren' M) B ϕ.
Proof.
  intros n γ Γ M B ϕ q A A' H.
  exact (ren_typing_comp (S n) (q .: γ) (A .: Γ) M B ϕ H (S (S n)) up_ren' _ (A .: (A' .: Γ))
    (RenOK_up _ _ _ _ (RenOK_shift n))
    (ctx_up n (S n) shift Γ (A' .: Γ) A (fun i => eq_refl))).
Qed.

Lemma weaken2 : forall n (γ : gradeVec n) (Γ : context n) M B ϕ q1 q2 A1 A2 A,
  CWt (q1 .: (q2 .: γ)) (A1 .: (A2 .: Γ)) M B ϕ ->
  CWt (q1 .: (q2 .: (Qzero .: γ))) (A1 .: (A2 .: (A .: Γ))) (ren_Comp up2_ren' M) B ϕ.
Proof.
  intros n γ Γ M B ϕ q1 q2 A1 A2 A H.
  exact (ren_typing_comp (S (S n)) (q1 .: (q2 .: γ)) (A1 .: (A2 .: Γ)) M B ϕ H
    (S (S (S n))) up2_ren' _ (A1 .: (A2 .: (A .: Γ)))
    (RenOK_up _ _ _ _ (RenOK_up _ _ _ _ (RenOK_shift n)))
    (ctx_up (S n) (S (S n)) up_ren' (A2 .: Γ) (A2 .: (A .: Γ)) A1 (ctx_up n (S n) shift Γ (A .: Γ) A2 (fun i => eq_refl)))).
Qed.

(* ---------- small typing helpers ---------- *)

Lemma var0_typing : forall n (Γ : context n) A,
  VWt (Qone .: 0s) (A .: Γ) (var_Val var_zero) A.
Proof.
  intros n Γ A. apply (T_Var (Qone .: 0s) (A .: Γ) None).
  - reflexivity.
  - intros j Hj. destruct j as [j|]; [reflexivity | destruct (Hj eq_refl)].
Qed.

Lemma var1_typing : forall n (Γ : context n) A B,
  VWt (Qzero .: (Qone .: 0s)) (A .: (B .: Γ)) (var_Val (shift var_zero)) B.
Proof.
  intros n Γ A B. apply (T_Var (Qzero .: (Qone .: 0s)) (A .: (B .: Γ)) (Some None)).
  - reflexivity.
  - intros j Hj. destruct j as [j|]; [destruct j as [j|] | ].
    + reflexivity.
    + destruct (Hj eq_refl).
    + reflexivity.
Qed.

(* let x = M in force x *)
Lemma let_force : forall n (γ : gradeVec n) (Γ : context n) M ϕ B,
  CWt γ Γ M (CF Qone (VThunk ϕ B)) ϵ ->
  CWt γ Γ (cLet Qone M (cForce (var_Val var_zero))) B ϕ.
Proof.
  intros n γ Γ M ϕ B H.
  eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s) (ϕ1 := ϵ) (ϕ2 := ϕ).
  - symmetry. apply q_or_1_one.
  - exact H.
  - rewrite Qmult_l. apply T_Force. apply var0_typing.
  - gv.
  - symmetry. apply eff_idL.
Qed.

Lemma let_force_sub : forall n (γ : gradeVec n) (Γ : context n) M ϕ ϕ' B,
  CWt γ Γ M (CF Qone (VThunk ϕ B)) ϵ -> ϕ E<= ϕ' ->
  CWt γ Γ (cLet Qone M (cForce (var_Val var_zero))) B ϕ'.
Proof.
  intros. eapply T_SubEff; [apply let_force; eassumption | assumption].
Qed.

Module CBN.

Import full.CBN.translation.

Lemma tctx_cons : forall n (Γ : contextL n) T,
  translateContext (T .: Γ) = VThunk ϵ (translateType T) .: translateContext Γ.
Proof.
  intros n Γ T. apply functional_extensionality. intro i. destruct i; reflexivity.
Qed.

Theorem cbn_translation_correct :
    forall n (γ : gradeVec n) (Γ : contextL n) e T,
    Wt γ Γ e T ->
    CWt γ (translateContext Γ)
        (translateTerm e) (translateType T) ϵ.
Proof.
  intros n γ Γ e T H.
  induction H as
    [ n γ Γ i Hi Hj
    | n γ Γ q q' e T1 T2 H IH Hle
    | n γ Γ q e1 e2 T1 T2 γ1 γ2 H1 IH1 H2 IH2 Hγ
    | n γ Γ Hγ
    | n γ Γ e1 e2 T γ1 γ2 H1 IH1 H2 IH2 Hγ
    | n γ Γ e T1 T2 H IH
    | n γ Γ e T1 T2 H IH
    | n γ Γ e1 e2 T1 T2 H1 IH1 H2 IH2
    | n γ Γ e T1 T2 H IH
    | n γ Γ e T1 T2 H IH
    | n γ Γ q e e1 e2 T1 T2 T γ1 γ2 H IH H1 IH1 H2 IH2 Hγ Hq
    | n γ Γ q e T γ1 H IH Hγ
    | n γ Γ q1 q2 q2' e1 e2 T1 T2 γ1 γ2 Hq H1 IH1 H2 IH2 Hγ
    | n γ Γ e T γ' H IH Hle
    | n γ Γ e T H IH
    | n γ Γ q' q e1 e2 T1 T2 γ1 γ2 ϕ1 ϕ2 ϕ Hq H1 IH1 H2 IH2 Hγ Hϕ
    | n γ Γ e T ϕ ϕ' H IH Hϕ
    | n γ Γ Hγ ].
  - (* var *)
    simpl. apply T_Force. exact (T_Var γ (translateContext Γ) i Hi Hj).
  - (* abs *)
    simpl. rewrite tctx_cons in IH. eapply T_Abs; [exact IH | exact Hle].
  - (* app *)
    simpl. eapply T_App; [exact IH1 | apply T_Thunk; exact IH2 | exact Hγ].
  - (* unit *)
    simpl. eapply T_Ret; [constructor; reflexivity | | reflexivity]. subst γ. gv.
  - (* seq *)
    simpl.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2).
    + symmetry. apply q_or_1_one.
    + exact IH1.
    + rewrite Qmult_l.
      eapply T_Seq with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2).
      * apply var0_typing.
      * apply weaken0. exact IH2.
      * gv.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* inl *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Inl. apply T_Thunk. exact IH.
  - (* inr *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Inr. apply T_Thunk. exact IH.
  - (* prod *)
    simpl. apply T_CPair; assumption.
  - simpl. eapply T_Fst. exact IH.
  - simpl. eapply T_Snd. exact IH.
  - (* case *)
    simpl. rewrite tctx_cons in IH1, IH2.
   
    pose proof (q_or_1_le_one q Hq) as Hq1.
    eapply T_Let with (q1 := Qone) (q' := q) (γ1 := γ1) (γ2 := γ2).
    + symmetry. exact Hq1.
    + exact IH.
    + rewrite Qmult_l.
      eapply T_Case with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2).
      * apply var0_typing.
      * apply weaken1. exact IH1.
      * apply weaken1. exact IH2.
      * gv.
      * exact Hq.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* box *)
    simpl. eapply T_Ret with (γ1 := γ1); [| exact Hγ | reflexivity].
    apply T_Thunk. exact IH.
  - (* unbox *)
    simpl. rewrite tctx_cons in IH2.
   
    eapply T_Let with (q1 := q1) (q' := q2') (γ1 := γ1) (γ2 := γ2).
    + exact Hq.
    + exact IH1.
    + exact IH2.
    + exact Hγ.
    + symmetry. apply eff_id.
  - (* sub *)
    eapply T_CSub; eassumption.
  - (* ret *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. exact IH.
  - (* bind *)
    simpl. rewrite tctx_cons in IH2.
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk.
    subst ϕ.
    pose proof (q_or_1_idem q) as Hidem.
    eapply T_Let with (q1 := Qone) (q' := q') (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϕ1) (ϕ2 := ϕ2).
    + rewrite Hq. symmetry. exact Hidem.
    + apply let_force. exact IH1.
    + rewrite Qmult_l. apply let_force. exact IH2.
    + exact Hγ.
    + reflexivity.
  - (* coerce *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. eapply let_force_sub; eassumption.
  - (* tick *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. subst γ.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := 0s) (γ2 := 0s) (ϕ1 := tick) (ϕ2 := ϵ).
    + symmetry. apply q_or_1_one.
    + apply T_Tick; reflexivity.
    + rewrite Qmult_l.
      eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
      apply T_Thunk.
      eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
      apply var0_typing.
    + gv.
    + symmetry. apply eff_idR.
Qed.

End CBN.

Module CBV.

Import full.CBV.translation.

Lemma tctx_cons : forall n (Γ : contextL n) T,
  translateContext (T .: Γ) = translateType T .: translateContext Γ.
Proof.
  intros n Γ T. apply functional_extensionality. intro i. destruct i; reflexivity.
Qed.

Lemma tctx_cons2 : forall n (Γ : contextL n) T1 T2,
  translateContext (T1 .: (T2 .: Γ)) =
  translateType T1 .: (translateType T2 .: translateContext Γ).
Proof.
  intros n Γ T1 T2. rewrite tctx_cons. rewrite tctx_cons. reflexivity.
Qed.

Theorem cbv_translation_correct :
    forall n (γ : gradeVec n) (Γ : contextL n) e T,
    Wt γ Γ e T ->
    CWt γ (translateContext Γ)
        (translateTerm e) (CF Qone (translateType T)) ϵ.
Proof.
  intros n γ Γ e T H.
  induction H as
    [ n γ Γ i Hi Hj
    | n γ Γ q q' e T1 T2 H IH Hle
    | n γ Γ q q' e1 e2 T1 T2 γ1 γ2 Hq H1 IH1 H2 IH2 Hγ
    | n γ Γ Hγ
    | n γ Γ e1 e2 T γ1 γ2 H1 IH1 H2 IH2 Hγ
    | n γ Γ e1 e2 T1 T2 γ1 γ2 H1 IH1 H2 IH2 Hγ
    | n γ Γ q q' e1 e2 T1 T2 γ1 γ2 Hq H1 IH1 H2 IH2 Hγ
    | n γ Γ e T1 T2 H IH
    | n γ Γ e T1 T2 H IH
    | n γ Γ q e e1 e2 T1 T2 T γ1 γ2 H IH H1 IH1 H2 IH2 Hγ Hq
    | n γ Γ q q' e T γ1 Hq H IH Hγ
    | n γ Γ q1 q2 q' e1 e2 T1 T2 γ1 γ2 Hq H1 IH1 H2 IH2 Hγ
    | n γ Γ e T γ' H IH Hle
    | n γ Γ e T ϕ H IH Hϕ
    | n γ Γ q' q e1 e2 T1 T2 γ1 γ2 ϕ1 ϕ2 ϕ Hq H1 IH1 H2 IH2 Hγ Hϕ
    | n γ Γ e T ϕ ϕ' H IH Hϕ
    | n γ Γ Hγ ].
  - (* var *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    exact (T_Var γ (translateContext Γ) i Hi Hj).
  - (* abs *)
    simpl. rewrite tctx_cons in IH.
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. eapply T_Abs; [exact IH | exact Hle].
  - (* app *)
    simpl. subst γ.
   
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := q' Q* γ2) (ϕ1 := ϵ) (ϕ2 := ϵ).
    + symmetry. apply q_or_1_one.
    + exact IH1.
    + rewrite Qmult_l.
     
      eapply T_Let with (q1 := Qone) (q' := q') (γ1 := Qzero .: γ2)
        (γ2 := Qone .: 0s) (ϕ1 := ϵ) (ϕ2 := ϵ).
      * exact Hq.
      * apply weaken0. exact IH2.
      * rewrite Qmult_l.
        eapply T_App with (q := q') (γ1 := Qzero .: (Qone .: 0s)) (γ2 := Qone .: (Qzero .: 0s)).
        -- apply T_Force. apply var1_typing.
        -- apply (T_Var (Qone .: (Qzero .: 0s)) (translateType T1 .: (VThunk ϵ (CAbs q' (translateType T1) (CF Qone (translateType T2))) .: translateContext Γ)) None).
           ++ reflexivity.
           ++ intros j Hj. destruct j as [j|]; [gv_destruct; reflexivity | destruct (Hj eq_refl)].
        -- gv.
      * gv.
      * symmetry. apply eff_id.
    + gv.
    + symmetry. apply eff_id.
  - (* unit *)
    simpl. eapply T_Ret; [constructor; reflexivity | | reflexivity]. subst γ. gv.
  - (* seq *)
    simpl.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2).
    + symmetry. apply q_or_1_one.
    + exact IH1.
    + rewrite Qmult_l.
      eapply T_Seq with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2).
      * apply var0_typing.
      * apply weaken0. exact IH2.
      * gv.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* pair *)
    simpl.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ).
    + symmetry. apply q_or_1_one.
    + exact IH1.
    + rewrite Qmult_l.
     
      eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := Qzero .: γ2)
        (γ2 := Qone .: 0s) (ϕ1 := ϵ) (ϕ2 := ϵ).
      * symmetry. apply q_or_1_one.
      * apply weaken0. exact IH2.
      * rewrite Qmult_l.
        eapply T_Ret with (γ1 := Qone .: (Qone .: 0s)); [| gv | reflexivity].
        eapply T_VPair with (γ1 := Qzero .: (Qone .: 0s)) (γ2 := Qone .: (Qzero .: 0s)).
        -- apply var1_typing.
        -- apply (T_Var (Qone .: (Qzero .: 0s)) (translateType T2 .: (translateType T1 .: translateContext Γ)) None).
           ++ reflexivity.
           ++ intros j Hj. destruct j as [j|]; [gv_destruct; reflexivity | destruct (Hj eq_refl)].
        -- gv.
      * gv.
      * symmetry. apply eff_id.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* split *)
    simpl. rewrite <- Hq. rewrite tctx_cons2 in IH2.
   
    assert (Hidem : q_or_1 q' = q') by (rewrite Hq; apply q_or_1_idem).
    eapply T_Let with (q1 := Qone) (q' := q') (γ1 := γ1) (γ2 := γ2).
    + symmetry. exact Hidem.
    + exact IH1.
    + rewrite Qmult_l.
      eapply T_Split with (q := q') (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2).
      * apply var0_typing.
      * apply weaken2. exact IH2.
      * gv.
    + exact Hγ.
    + symmetry. apply eff_id.
  - (* inl *)
    simpl.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s).
    + symmetry. apply q_or_1_one.
    + exact IH.
    + rewrite Qmult_l.
      eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
      apply T_Inl. apply var0_typing.
    + gv.
    + symmetry. apply eff_id.
  - (* inr *)
    simpl.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s).
    + symmetry. apply q_or_1_one.
    + exact IH.
    + rewrite Qmult_l.
      eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
      apply T_Inr. apply var0_typing.
    + gv.
    + symmetry. apply eff_id.
  - (* case *)
    simpl. rewrite tctx_cons in IH1, IH2.
   
    pose proof (q_or_1_le_one q Hq) as Hq1.
    eapply T_Let with (q1 := Qone) (q' := q) (γ1 := γ1) (γ2 := γ2).
    + symmetry. exact Hq1.
    + exact IH.
    + rewrite Qmult_l.
      eapply T_Case with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2).
      * apply var0_typing.
      * apply weaken1. exact IH1.
      * apply weaken1. exact IH2.
      * gv.
      * exact Hq.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* box *)
    simpl. rewrite <- Hq.
    eapply T_Let with (q1 := Qone) (q' := q') (γ1 := γ1) (γ2 := 0s).
    + exact Hq.
    + exact IH.
    + rewrite Qmult_l.
      eapply T_Ret with (γ1 := q' Q* (Qone .: 0s)) ; [| gv | reflexivity].
      * apply T_Thunk. 
        eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
        apply var0_typing.
    + subst γ. gv.
    + symmetry. apply eff_id.
  - (* unbox *)
    simpl. rewrite tctx_cons in IH2.
   
    eapply T_Let with (q1 := Qone) (q' := q') (γ1 := γ1) (γ2 := γ2).
    + exact Hq.
    + exact IH1.
    + rewrite Qmult_l.
     
      eapply T_Let with (q1 := q1) (q' := q') (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2)
        (ϕ1 := ϵ) (ϕ2 := ϵ).
      * exact Hq.
      * apply T_Force. apply var0_typing.
      * apply weaken1. exact IH2.
      * gv.
      * symmetry. apply eff_id.
    + exact Hγ.
    + symmetry. apply eff_id.
  - (* sub *)
    eapply T_CSub; eassumption.
  - (* ret *)
    simpl. subst ϕ. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. exact IH.
  - (* bind *)
    simpl. rewrite tctx_cons in IH2.
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk.
    subst ϕ.
    eapply T_Let with (q1 := Qone) (q' := q') (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϕ1) (ϕ2 := ϕ2).
    + exact Hq.
    + apply let_force. exact IH1.
    + rewrite Qmult_l. apply let_force. exact IH2.
    + exact Hγ.
    + reflexivity.
  - (* coerce *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. eapply let_force_sub; eassumption.
  - (* tick *)
    simpl. eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. subst γ.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := 0s) (γ2 := 0s) (ϕ1 := tick) (ϕ2 := ϵ).
    + symmetry. apply q_or_1_one.
    + apply T_Tick; reflexivity.
    + rewrite Qmult_l.
      eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
      apply var0_typing.
    + gv.
    + symmetry. apply eff_idR.
Qed.

End CBV.
