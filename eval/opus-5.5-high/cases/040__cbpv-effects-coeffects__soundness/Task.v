Require Import full.CBPV.semantics.

Require Import full.CBPV.typing.

From Coq Require Import FunctionalExtensionality.

(* ---------- Arithmetic facts about grades ---------- *)

Lemma Qle_zero q : Qle Qzero q -> q = Qzero.
Proof.
  intros H. destruct (Qsumzero q Qzero) as [H1 _]; auto.
  rewrite (add_rident Q_POSR). exact H.
Qed.

Lemma Qadd_nz_l a b : a <> Qzero -> Qadd a b <> Qzero.
Proof.
  intros Ha Hs. apply Ha.
  destruct (Qsumzero a b) as [H _]; auto.
  rewrite Hs. apply le_refl.
Qed.

Lemma Qadd_nz_r a b : b <> Qzero -> Qadd a b <> Qzero.
Proof.
  intros Hb Hs. apply Hb.
  destruct (Qsumzero a b) as [_ H]; auto.
  rewrite Hs. apply le_refl.
Qed.

Lemma Qmult_nz a b : a <> Qzero -> b <> Qzero -> Qmult a b <> Qzero.
Proof.
  intros Ha Hb H. destruct (Qprodzero _ _ H); auto.
Qed.

Lemma Qdec q : {q = Qzero} + {q <> Qzero}.
Proof.
  destruct (Qeqb q Qzero) eqn:E.
  - left. apply (eqb_eq Q_POSR). exact E.
  - right. intro H. apply (eqb_eq Q_POSR) in H. congruence.
Qed.

Lemma q_or_1_nz q : q_or_1 q <> Qzero.
Proof.
  unfold q_or_1. destruct (Qeqb q Qzero) eqn:E.
  - exact Qnontrivial.
  - intro H. rewrite H in E.
    assert (Qeqb Qzero Qzero = true) by (apply (eqb_eq Q_POSR); reflexivity).
    congruence.
Qed.

Lemma scale_zero {n} (γ : gradeVec n) : Qzero Q* γ = gradeVecZero.
Proof.
  apply functional_extensionality. intro i.
  unfold gradeVecScale, gradeVecZero. apply zero_lannihilates.
Qed.

Lemma vadd_zero_r {n} (γ : gradeVec n) : γ Q+ gradeVecZero = γ.
Proof.
  apply functional_extensionality. intro i.
  unfold gradeVecAdd, gradeVecZero. apply add_rident.
Qed.

Lemma vadd_zero_l {n} (γ : gradeVec n) : gradeVecZero Q+ γ = γ.
Proof.
  apply functional_extensionality. intro i.
  unfold gradeVecAdd, gradeVecZero. apply add_lident.
Qed.

(* ---------- Logical relation ---------- *)

Fixpoint VRel (A : ValTy) (W : VClos) {struct A} : Prop :=
  match A with
  | VUnit => W = VClosUnit
  | VThunk ϕ B =>
    match W with
    | VClosThunk m γ ρ M =>
      exists T ϕ1, EvalComp γ ρ M T ϕ1 /\ CRel B T ϕ1 ϕ
    | _ => False
    end
  | VPair A1 A2 =>
    match W with
    | VClosPair W1 W2 => VRel A1 W1 /\ VRel A2 W2
    | _ => False
    end
  | VSum A1 A2 =>
    match W with
    | VClosInl W' => VRel A1 W'
    | VClosInr W' => VRel A2 W'
    | _ => False
    end
  end
with CRel (B : CompTy) (T : CClos) (ϕ1 ϕ : E) {struct B} : Prop :=
  match B with
  | CF q A =>
    match T with
    | CClosRet q' W => q' = q /\ (q <> Qzero -> VRel A W) /\ ϕ1 E<= ϕ
    | _ => False
    end
  | CAbs q A B' =>
    match T with
    | CClosAbs m q' γ ρ M =>
      q' = q /\
      forall W, (q <> Qzero -> VRel A W) ->
        exists T' ϕ2, EvalComp (q .: γ) (W .: ρ) M T' ϕ2 /\
                      CRel B' T' (ϕ1 E+ ϕ2) ϕ
    | _ => False
    end
  | CPair B1 B2 =>
    match T with
    | CClosPair m γ ρ M1 M2 =>
      (exists T1 ϕ2, EvalComp γ ρ M1 T1 ϕ2 /\ CRel B1 T1 (ϕ1 E+ ϕ2) ϕ) /\
      (exists T2 ϕ2, EvalComp γ ρ M2 T2 ϕ2 /\ CRel B2 T2 (ϕ1 E+ ϕ2) ϕ)
    | _ => False
    end
  end.

Lemma subeff_add a b c d : a E<= c -> b E<= d -> (a E+ b) E<= (c E+ d).
Proof.
  intros H1 H2. eapply subeff_trans.
  - apply subeff_add_right_compatible. exact H1.
  - apply subeff_add_left_compatible. exact H2.
Qed.

Lemma CRel_sub B : forall T ϕ1 ϕ ϕ', CRel B T ϕ1 ϕ -> ϕ E<= ϕ' -> CRel B T ϕ1 ϕ'.
Proof.
  induction B as [q A B IHB | q A | B1 IH1 B2 IH2]; intros T ϕ1 ϕ ϕ' HR Hle;
    destruct T as [q0 W | m q0 γ ρ M | m γ ρ M1 M2]; simpl in *; try contradiction.
  - destruct HR as [-> HR]. split; auto. intros W HW.
    destruct (HR W HW) as (T' & ϕ2 & HE & HR'). exists T', ϕ2. split; eauto.
  - destruct HR as (-> & HW & H). repeat split; auto. eapply subeff_trans; eauto.
  - destruct HR as [(T1 & ϕa & HE1 & HR1) (T2 & ϕb & HE2 & HR2)].
    split; [exists T1, ϕa | exists T2, ϕb]; split; eauto.
Qed.

Lemma CRel_prefix B : forall T ϕa ϕb ϕc ϕd, CRel B T ϕa ϕb -> ϕc E<= ϕd ->
  CRel B T (ϕc E+ ϕa) (ϕd E+ ϕb).
Proof.
  induction B as [q A B IHB | q A | B1 IH1 B2 IH2]; intros T ϕa ϕb ϕc ϕd HR Hle;
    destruct T as [q0 W | m q0 γ ρ M | m γ ρ M1 M2]; simpl in *; try contradiction.
  - destruct HR as [-> HR]. split; auto. intros W HW.
    destruct (HR W HW) as (T' & ϕ2 & HE & HR'). exists T', ϕ2. split; auto.
    rewrite eff_assoc. auto.
  - destruct HR as (-> & HW & H). repeat split; auto. apply subeff_add; auto.
  - destruct HR as [(T1 & ϕ1 & HE1 & HR1) (T2 & ϕ2 & HE2 & HR2)].
    split; [exists T1, ϕ1 | exists T2, ϕ2]; split; auto; rewrite eff_assoc; auto.
Qed.

Definition envOK {n} (γ : gradeVec n) (Γ : context n) (ρ : env n) : Prop :=
  forall i, γ i <> Qzero -> VRel (Γ i) (ρ i).

(* ---------- Fundamental lemma ---------- *)

Scheme VWt_mut := Induction for VWt Sort Prop
  with CWt_mut := Induction for CWt Sort Prop.

Definition PV n (γ : gradeVec n) (Γ : context n) (V : Val n) (A : ValTy)
  (_ : VWt γ Γ V A) : Prop :=
  forall ρ, envOK γ Γ ρ -> exists W, EvalVal γ ρ V W /\ VRel A W.

Definition PC n (γ : gradeVec n) (Γ : context n) (M : Comp n) (B : CompTy) (ϕ : E)
  (_ : CWt γ Γ M B ϕ) : Prop :=
  forall ρ, envOK γ Γ ρ -> exists T ϕ1, EvalComp γ ρ M T ϕ1 /\ CRel B T ϕ1 ϕ.

Lemma fund_comp : forall n γ Γ M B ϕ (H : CWt γ Γ M B ϕ), PC n γ Γ M B ϕ H.
Proof.
  apply (CWt_mut PV PC); unfold PV, PC.
  (* T_Var *)
  - intros n γ Γ i e n0 ρ Hρ. exists (ρ i). split.
    + eapply E_Var; eauto.
    + apply Hρ. rewrite e. exact Qnontrivial.
  (* T_Thunk *)
  - intros n γ Γ M B ϕ HM IHM ρ Hρ.
    destruct (IHM ρ Hρ) as (T & ϕ1 & HE & HR).
    exists (VClosThunk n γ ρ M). split.
    + apply E_Thunk; auto.
    + simpl. eauto.
  (* T_Unit *)
  - intros n γ Γ e ρ Hρ. exists VClosUnit. split; [apply E_Unit; auto | reflexivity].
  (* T_VPair *)
  - intros n γ Γ V1 V2 A1 A2 γ1 γ2 H1 IH1 H2 IH2 e ρ Hρ. subst γ.
    destruct (IH1 ρ) as (W1 & HE1 & HR1).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_l; auto. }
    destruct (IH2 ρ) as (W2 & HE2 & HR2).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
    exists (VClosPair W1 W2). split.
    + eapply E_VPair; eauto.
    + simpl; auto.
  (* T_Inl *)
  - intros n γ Γ V A1 A2 H IH ρ Hρ.
    destruct (IH ρ Hρ) as (W & HE & HR).
    exists (VClosInl W). split; [apply E_Inl; auto | simpl; auto].
  (* T_Inr *)
  - intros n γ Γ V A1 A2 H IH ρ Hρ.
    destruct (IH ρ Hρ) as (W & HE & HR).
    exists (VClosInr W). split; [apply E_Inr; auto | simpl; auto].
  (* T_VSub *)
  - intros n γ Γ V A γ' H IH Hle ρ Hρ.
    destruct (IH ρ) as (W & HE & HR).
    { intros i Hi. apply Hρ. intro Hz. apply Hi. apply Qle_zero.
      rewrite <- Hz. apply Hle. }
    exists W. split; [eapply E_VSub; eauto | auto].
  (* T_Abs *)
  - intros n γ Γ q q' M A B ϕ HM IHM Hle ρ Hρ.
    exists (CClosAbs n q' γ ρ M), ϵ. split.
    + apply E_Abs; auto.
    + simpl. split; [reflexivity |]. intros W HW.
      destruct (IHM (W .: ρ)) as (T & ϕ2 & HE & HR).
      { intros [i|]; simpl; intros Hi.
        - apply Hρ; auto.
        - apply HW. intro Hq'. apply Hi. rewrite Hq' in Hle. apply Qle_zero; auto. }
      exists T, ϕ2. split.
      * eapply E_CSub; eauto. intros [i|]; simpl; auto. apply le_refl.
      * rewrite eff_idL. auto.
  (* T_App *)
  - intros n γ Γ q M V A B γ1 γ2 ϕ HM IHM HV IHV e ρ Hρ. subst γ.
    destruct (IHM ρ) as (T & ϕ1 & HE & HR).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_l; auto. }
    destruct T as [q0 W0 | m q0 γ' ρ' M' | m γ' ρ' M1 M2]; simpl in HR; try contradiction.
    destruct HR as [-> HR].
    destruct (Qdec q) as [->|Hq].
    + destruct (HR JUNK) as (T' & ϕ2 & HE' & HR').
      { intro C. contradiction C. reflexivity. }
      exists T', (ϕ1 E+ ϕ2). split; auto.
      rewrite scale_zero, vadd_zero_r. eapply E_AppAbsZero; eauto.
    + destruct (IHV ρ) as (W & HEV & HRV).
      { intros i Hi. apply Hρ. unfold gradeVecAdd, gradeVecScale.
        apply Qadd_nz_r. apply Qmult_nz; auto. }
      destruct (HR W (fun _ => HRV)) as (T' & ϕ2 & HE' & HR').
      exists T', (ϕ1 E+ ϕ2). split; auto.
      eapply E_AppAbs; eauto.
  (* T_Force *)
  - intros n γ Γ V B ϕ HV IHV ρ Hρ.
    destruct (IHV ρ Hρ) as (W & HE & HR).
    destruct W as [| m γ' ρ' M | W1 W2 | W' | W' |]; simpl in HR; try contradiction.
    destruct HR as (T & ϕ1 & HE' & HR').
    exists T, ϕ1. split; auto. eapply E_ForceThunk; eauto.
  (* T_Split *)
  - intros n γ Γ q V N A1 A2 B γ1 γ2 ϕ HV IHV HN IHN e ρ Hρ. subst γ.
    destruct (Qdec q) as [->|Hq].
    + rewrite scale_zero, vadd_zero_l in *.
      destruct (IHN (JUNK .: (JUNK .: ρ))) as (T & ϕ1 & HE & HR).
      { intros [[i|]|]; simpl; intros Hi; try (contradiction Hi; reflexivity).
        apply Hρ; auto. }
      exists T, ϕ1. split; auto. apply E_SplitZero; auto.
    + destruct (IHV ρ) as (W & HEV & HRV).
      { intros i Hi. apply Hρ. unfold gradeVecAdd, gradeVecScale.
        apply Qadd_nz_l, Qmult_nz; auto. }
      destruct W as [| m γ' ρ' M | W1 W2 | W' | W' |]; simpl in HRV; try contradiction.
      destruct HRV as [HR1 HR2].
      destruct (IHN (W1 .: (W2 .: ρ))) as (T & ϕ1 & HE & HR).
      { intros [[i|]|]; simpl; intros Hi; auto.
        apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
      exists T, ϕ1. split; auto. eapply E_Split; eauto.
  (* T_Ret *)
  - intros n γ Γ q V A γ1 ϕ HV IHV e e0 ρ Hρ. subst γ ϕ.
    destruct (Qdec q) as [->|Hq].
    + exists (CClosRet Qzero JUNK), ϵ. split.
      * apply E_RetZero; auto. apply scale_zero.
      * simpl. repeat split; auto.
        -- intro C. contradiction C. reflexivity.
        -- apply subeff_refl.
    + destruct (IHV ρ) as (W & HE & HR).
      { intros i Hi. apply Hρ. unfold gradeVecScale. apply Qmult_nz; auto. }
      exists (CClosRet q W), ϵ. split.
      * eapply E_Ret; eauto.
      * simpl. repeat split; auto. apply subeff_refl.
  (* T_Let *)
  - intros n γ Γ q1 q2 q' M N A B γ1 γ2 ϕ1 ϕ2 ϕ e HM IHM HN IHN e0 e1 ρ Hρ.
    subst γ ϕ.
    assert (Hq' : q' <> Qzero) by (subst; apply q_or_1_nz).
    destruct (IHM ρ) as (T1 & ϕ1' & HE1 & HR1).
    { intros i Hi. apply Hρ. unfold gradeVecAdd, gradeVecScale.
      apply Qadd_nz_l, Qmult_nz; auto. }
    destruct T1 as [q0 W | m q0 γ' ρ' M' | m γ' ρ' M1 M2]; simpl in HR1; try contradiction.
    destruct HR1 as (-> & HW & Hϕ1).
    destruct (IHN (W .: ρ)) as (T & ϕ2' & HE2 & HR2).
    { intros [i|]; simpl; intros Hi.
      - apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto.
      - apply HW. intro Hz. apply Hi. rewrite Hz. apply zero_lannihilates. }
    exists T, (ϕ1' E+ ϕ2'). split.
    + eapply E_LetRet; eauto.
    + apply CRel_prefix; auto.
  (* T_CPair *)
  - intros n γ Γ M1 M2 B1 B2 ϕ H1 IH1 H2 IH2 ρ Hρ.
    exists (CClosPair n γ ρ M1 M2), ϵ. split.
    + apply E_CPair; auto.
    + simpl. split.
      * destruct (IH1 ρ Hρ) as (T & ϕ' & HE & HR).
        exists T, ϕ'. rewrite eff_idL. auto.
      * destruct (IH2 ρ Hρ) as (T & ϕ' & HE & HR).
        exists T, ϕ'. rewrite eff_idL. auto.
  (* T_Fst *)
  - intros n γ Γ M B1 B2 ϕ HM IHM ρ Hρ.
    destruct (IHM ρ Hρ) as (T & ϕ1 & HE & HR).
    destruct T as [q0 W | m q0 γ' ρ' M' | m γ' ρ' M1 M2]; simpl in HR; try contradiction.
    destruct HR as [(T1 & ϕ2 & HE1 & HR1) _].
    exists T1, (ϕ1 E+ ϕ2). split; auto. eapply E_Fst; eauto.
  (* T_Snd *)
  - intros n γ Γ M B1 B2 ϕ HM IHM ρ Hρ.
    destruct (IHM ρ Hρ) as (T & ϕ1 & HE & HR).
    destruct T as [q0 W | m q0 γ' ρ' M' | m γ' ρ' M1 M2]; simpl in HR; try contradiction.
    destruct HR as [_ (T2 & ϕ2 & HE2 & HR2)].
    exists T2, (ϕ1 E+ ϕ2). split; auto. eapply E_Snd; eauto.
  (* T_Seq *)
  - intros n γ Γ V N B γ1 γ2 ϕ HV IHV HN IHN e ρ Hρ. subst γ.
    destruct (IHV ρ) as (W & HEV & HRV).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_l; auto. }
    simpl in HRV. subst W.
    destruct (IHN ρ) as (T & ϕ1 & HE & HR).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
    exists T, ϕ1. split; auto. eapply E_Seq; eauto.
  (* T_Case *)
  - intros n γ Γ q V M1 M2 A1 A2 B γ1 γ2 ϕ HV IHV H1 IH1 H2 IH2 e Hq1 ρ Hρ.
    subst γ.
    assert (Hq : q <> Qzero).
    { intro Hz. subst q. apply Qnontrivial. apply Qle_zero; auto. }
    destruct (IHV ρ) as (W & HEV & HRV).
    { intros i Hi. apply Hρ. unfold gradeVecAdd, gradeVecScale.
      apply Qadd_nz_l, Qmult_nz; auto. }
    destruct W as [| m γ' ρ' M | W1 W2 | W' | W' |]; simpl in HRV; try contradiction.
    + destruct (IH1 (W' .: ρ)) as (T & ϕ1 & HE & HR).
      { intros [i|]; simpl; intros Hi; auto.
        apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
      exists T, ϕ1. split; auto. eapply E_Casel; eauto.
    + destruct (IH2 (W' .: ρ)) as (T & ϕ1 & HE & HR).
      { intros [i|]; simpl; intros Hi; auto.
        apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
      exists T, ϕ1. split; auto. eapply E_Caser; eauto.
  (* T_Tick *)
  - intros n γ Γ ϕ e e0 ρ Hρ. subst.
    exists (CClosRet Qone VClosUnit), tick. split.
    + eapply E_Tick; eauto.
    + simpl. repeat split; auto. apply subeff_refl.
  (* T_CSub *)
  - intros n γ Γ M B γ' ϕ HM IHM Hle ρ Hρ.
    destruct (IHM ρ) as (T & ϕ1 & HE & HR).
    { intros i Hi. apply Hρ. intro Hz. apply Hi. apply Qle_zero.
      rewrite <- Hz. apply Hle. }
    exists T, ϕ1. split; auto. eapply E_CSub; eauto.
  (* T_SubEff *)
  - intros n γ Γ M B ϕ ϕ' HM IHM Hle ρ Hρ.
    destruct (IHM ρ Hρ) as (T & ϕ1 & HE & HR).
    exists T, ϕ1. split; auto. eapply CRel_sub; eauto.
  (* T_LetZero *)
  - intros n γ Γ q1 M N A B γ1 γ2 ϕ2 ϕ HM IHM HN IHN e e0 ρ Hρ. subst γ ϕ.
    destruct (IHN (JUNK .: ρ)) as (T & ϕ1 & HE & HR).
    { intros [i|]; simpl; intros Hi; [apply Hρ; auto | contradiction Hi; reflexivity]. }
    exists T, ϕ1. split; auto. eapply E_LetRetZero; eauto.
Qed.

Lemma fund_val : forall n γ Γ V A (H : VWt γ Γ V A), PV n γ Γ V A H.
Proof.
  intros n γ Γ V A H. unfold PV. intros ρ Hρ.
  revert ρ Hρ. induction H; intros ρ Hρ.
  - exists (ρ i). split.
    + eapply E_Var; eauto.
    + apply Hρ. rewrite H. exact Qnontrivial.
  - destruct (fund_comp _ _ _ _ _ _ H ρ Hρ) as (T & ϕ1 & HE & HR).
    exists (VClosThunk n γ ρ M). split.
    + apply E_Thunk; auto.
    + simpl. eauto.
  - exists VClosUnit. split; [apply E_Unit; auto | reflexivity].
  - subst γ.
    destruct (IHVWt1 ρ) as (W1 & HE1 & HR1).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_l; auto. }
    destruct (IHVWt2 ρ) as (W2 & HE2 & HR2).
    { intros i Hi. apply Hρ. unfold gradeVecAdd. apply Qadd_nz_r; auto. }
    exists (VClosPair W1 W2). split.
    + eapply E_VPair; eauto.
    + simpl; auto.
  - destruct (IHVWt ρ Hρ) as (W & HE & HR).
    exists (VClosInl W). split; [apply E_Inl; auto | simpl; auto].
  - destruct (IHVWt ρ Hρ) as (W & HE & HR).
    exists (VClosInr W). split; [apply E_Inr; auto | simpl; auto].
  - destruct (IHVWt ρ) as (W & HE & HR).
    { intros i Hi. apply Hρ. intro Hz. apply Hi. apply Qle_zero.
      rewrite <- Hz. apply H0. }
    exists W. split; [eapply E_VSub; eauto | auto].
Qed.

Theorem soundness :
  (forall V A, VWt null null V A -> exists W,
    EvalVal null null V W) /\
  (forall M q A ϕ, CWt null null M (CF q A) ϕ ->
    exists T ϕ1,
    EvalComp null null M T ϕ1 /\ ϕ1 E<= ϕ).
Proof.
  split.
  - intros V A H.
    destruct (fund_val _ _ _ _ _ H null) as (W & HE & _).
    { intros []. }
    eauto.
  - intros M q A ϕ H.
    destruct (fund_comp _ _ _ _ _ _ H null) as (T & ϕ1 & HE & HR).
    { intros []. }
    destruct T as [q0 W | m q0 γ' ρ' M' | m γ' ρ' M1 M2]; simpl in HR; try contradiction.
    destruct HR as (_ & _ & Hle). eauto.
Qed.

