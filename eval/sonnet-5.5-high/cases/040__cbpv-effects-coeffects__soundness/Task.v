Require Import full.CBPV.semantics.

Require Import full.CBPV.typing.

Require Import Coq.Logic.FunctionalExtensionality.

Open Scope subst_scope.

(* ---------- facts about the grade structure ---------- *)

Lemma Qle_zero_inv q : Qle Qzero q -> q = Qzero.
Proof.
  intros H. rewrite <- (add_lident Q_POSR q) in H.
  apply Qsumzero in H. destruct H as [_ H].
  rewrite <- (add_lident Q_POSR q). 
  rewrite H. now rewrite add_lident.
Qed.

Lemma Qle_one_nz q : Qle q Qone -> q <> Qzero.
Proof.
  intros H E0. subst. apply Qle_zero_inv in H. apply Qnontrivial. now symmetry.
Qed.

Lemma Qadd_nz_l a b : Qadd a b = Qzero -> a = Qzero /\ b = Qzero.
Proof.
  intros H. apply Qsumzero. rewrite H. apply (le_refl Q_POSR).
Qed.

Lemma q_or_1_nz q : q_or_1 q <> Qzero.
Proof.
  unfold q_or_1. destruct (Qeqb q Qzero) eqn:E0.
  - apply Qnontrivial.
  - intros H. subst. pose proof (proj1 (eqb_eq Q_POSR Qzero Qzero) eq_refl) as H.
    simpl in *. congruence.
Qed.

(* ---------- logical relation ---------- *)

Fixpoint Vrel (A : ValTy) : VClos -> Prop :=
  match A with
  | VUnit => fun W => W = VClosUnit
  | VThunk ϕ B => fun W =>
      match W with
      | VClosThunk m γ ρ M =>
          exists T ϕ1 ψ, EvalComp γ ρ M T ϕ1 /\ Crel B T ψ /\ (ϕ1 E+ ψ) E<= ϕ
      | _ => False
      end
  | VPair A1 A2 => fun W =>
      match W with
      | VClosPair W1 W2 => Vrel A1 W1 /\ Vrel A2 W2
      | _ => False
      end
  | VSum A1 A2 => fun W =>
      match W with
      | VClosInl W' => Vrel A1 W'
      | VClosInr W' => Vrel A2 W'
      | _ => False
      end
  end
with Crel (B : CompTy) : CClos -> E -> Prop :=
  match B with
  | CAbs q A B' => fun T ψ =>
      match T with
      | CClosAbs m q'' γ ρ M =>
          q'' = q /\
          forall W, (q <> Qzero -> Vrel A W) ->
            exists T' ϕ2 ψ2, EvalComp (q .: γ) (W .: ρ) M T' ϕ2 /\
              Crel B' T' ψ2 /\ (ϕ2 E+ ψ2) E<= ψ
      | _ => False
      end
  | CF q A => fun T ψ =>
      match T with
      | CClosRet q' W => q' = q /\ (q <> Qzero -> Vrel A W) /\ ψ = ϵ
      | _ => False
      end
  | CPair B1 B2 => fun T ψ =>
      match T with
      | CClosPair m γ ρ M1 M2 =>
          (exists T1 ϕ1 ψ1, EvalComp γ ρ M1 T1 ϕ1 /\ Crel B1 T1 ψ1 /\ (ϕ1 E+ ψ1) E<= ψ) /\
          (exists T2 ϕ2 ψ2, EvalComp γ ρ M2 T2 ϕ2 /\ Crel B2 T2 ψ2 /\ (ϕ2 E+ ψ2) E<= ψ)
      | _ => False
      end
  end.

Definition Valid {n} (γ : gradeVec n) (Γ : context n) (ρ : env n) : Prop :=
  forall i, γ i <> Qzero -> Vrel (Γ i) (ρ i).

Lemma Valid_le {n} (γ γ' : gradeVec n) Γ ρ :
  γ Q<= γ' -> Valid γ Γ ρ -> Valid γ' Γ ρ.
Proof.
  intros Hle HV i Hi. apply HV. intros H0. apply Hi.
  specialize (Hle i). rewrite H0 in Hle. now apply Qle_zero_inv in Hle.
Qed.

Lemma Valid_addl {n} (γ1 γ2 : gradeVec n) Γ ρ :
  Valid (γ1 Q+ γ2) Γ ρ -> Valid γ1 Γ ρ.
Proof.
  intros HV i Hi. apply HV. intros H0. apply Hi.
  apply Qadd_nz_l in H0. tauto.
Qed.

Lemma Valid_addr {n} (γ1 γ2 : gradeVec n) Γ ρ :
  Valid (γ1 Q+ γ2) Γ ρ -> Valid γ2 Γ ρ.
Proof.
  intros HV i Hi. apply HV. intros H0. apply Hi.
  apply Qadd_nz_l in H0. tauto.
Qed.

Lemma Valid_scale {n} q (γ : gradeVec n) Γ ρ :
  q <> Qzero -> Valid (q Q* γ) Γ ρ -> Valid γ Γ ρ.
Proof.
  intros Hq HV i Hi. apply HV. intros H0. apply Qprodzero in H0. tauto.
Qed.

Lemma Valid_cons {n} q (γ : gradeVec n) Γ ρ A W :
  Valid γ Γ ρ -> (q <> Qzero -> Vrel A W) ->
  Valid (q .: γ) (A .: Γ) (W .: ρ).
Proof.
  intros HV HW [i|] Hi; simpl in *; auto.
Qed.

Lemma Valid_junk {n} (γ : gradeVec n) Γ ρ A :
  Valid γ Γ ρ -> Valid (Qzero .: γ) (A .: Γ) (JUNK .: ρ).
Proof.
  intros HV. apply Valid_cons; auto. intros H. congruence.
Qed.

Lemma Valid_junk2 {n} (γ : gradeVec n) Γ ρ A1 A2 :
  Valid γ Γ ρ ->
  Valid (Qzero .: (Qzero .: γ)) (A1 .: (A2 .: Γ)) (JUNK .: (JUNK .: ρ)).
Proof.
  intros HV. apply Valid_junk, Valid_junk. exact HV.
Qed.

Lemma le_cons {n} q q' (γ : gradeVec n) :
  Qle q' q -> (q' .: γ) Q<= (q .: γ).
Proof.
  intros H [i|]; simpl; auto. apply (le_refl Q_POSR).
Qed.

Lemma eff_le_idR ϕ1 ϕ : (ϕ1 E+ ϵ) E<= ϕ -> ϕ1 E<= ϕ.
Proof. rewrite eff_idR. auto. Qed.

Lemma Qdec (q : Q) : {q = Qzero} + {q <> Qzero}.
Proof.
  destruct (Qeqb q Qzero) eqn:E0.
  - left. apply (eqb_eq Q_POSR). exact E0.
  - right. intros H. apply (eqb_eq Q_POSR) in H. congruence.
Qed.

Lemma zero_scale_add {n} (γ1 γ2 : gradeVec n) :
  (Qzero Q* γ1) Q+ γ2 = γ2.
Proof.
  extensionality i. unfold gradeVecAdd, gradeVecScale.
  now rewrite zero_lannihilates, add_lident.
Qed.

Lemma add_zero_scale {n} (γ1 γ2 : gradeVec n) :
  γ1 Q+ (Qzero Q* γ2) = γ1.
Proof.
  extensionality i. unfold gradeVecAdd, gradeVecScale.
  now rewrite zero_lannihilates, add_rident.
Qed.

Lemma zero_scale {n} (γ1 : gradeVec n) :
  Qzero Q* γ1 = (0s : gradeVec n).
Proof.
  extensionality i. unfold gradeVecScale, gradeVecZero.
  now rewrite zero_lannihilates.
Qed.

Lemma eff_comb ϕ1 ϕ2 ψ1 ψ2 ϕ :
  (ϕ2 E+ ψ2) E<= ψ1 -> (ϕ1 E+ ψ1) E<= ϕ -> ((ϕ1 E+ ϕ2) E+ ψ2) E<= ϕ.
Proof.
  intros H1 H2. rewrite eff_assoc.
  eapply subeff_trans; [|exact H2]. apply subeff_add_left_compatible, H1.
Qed.

(* ---------- fundamental lemma ---------- *)

Scheme VWt_ind' := Induction for VWt Sort Prop
with CWt_ind' := Induction for CWt Sort Prop.

Combined Scheme WtMut from VWt_ind', CWt_ind'.

Lemma fundamental :
  forall n (γ : gradeVec n) Γ,
  (forall V A, VWt γ Γ V A -> forall ρ, Valid γ Γ ρ ->
     exists W, EvalVal γ ρ V W /\ Vrel A W) /\
  (forall M B ϕ, CWt γ Γ M B ϕ -> forall ρ, Valid γ Γ ρ ->
     exists T ϕ1 ψ, EvalComp γ ρ M T ϕ1 /\ Crel B T ψ /\ (ϕ1 E+ ψ) E<= ϕ).
Proof.
  apply WtMut.
  - (* Var *)
    intros n γ Γ i H1 H2 ρ HV.
    exists (ρ i). split.
    + apply E_Var; auto.
    + apply HV. rewrite H1. apply Qnontrivial.
  - (* Thunk *)
    intros n γ Γ M B ϕ _ IH ρ HV.
    destruct (IH ρ HV) as (T & ϕ1 & ψ & H1 & H2 & H3).
    exists (VClosThunk n γ ρ M). split.
    + apply E_Thunk; auto.
    + simpl. eauto.
  - (* Unit *)
    intros n γ Γ H ρ HV. exists VClosUnit. split; [apply E_Unit; auto | reflexivity].
  - (* VPair *)
    intros n γ Γ V1 V2 A1 A2 γ1 γ2 _ IH1 _ IH2 Heq ρ HV. subst γ.
    destruct (IH1 ρ (Valid_addl _ _ _ _ HV)) as (W1 & E1 & R1).
    destruct (IH2 ρ (Valid_addr _ _ _ _ HV)) as (W2 & E2 & R2).
    exists (VClosPair W1 W2). split.
    + eapply E_VPair; eauto.
    + simpl. auto.
  - (* Inl *)
    intros n γ Γ V A1 A2 _ IH ρ HV.
    destruct (IH ρ HV) as (W & E1 & R1).
    exists (VClosInl W). split; [apply E_Inl; auto | simpl; auto].
  - (* Inr *)
    intros n γ Γ V A1 A2 _ IH ρ HV.
    destruct (IH ρ HV) as (W & E1 & R1).
    exists (VClosInr W). split; [apply E_Inr; auto | simpl; auto].
  - (* VSub *)
    intros n γ Γ V A γ' _ IH Hle ρ HV.
    destruct (IH ρ (Valid_le _ _ _ _ Hle HV)) as (W & E1 & R1).
    exists W. split; [eapply E_VSub; eauto | auto].
  - (* Abs *)
    intros n γ Γ q q' M A B ϕ _ IH Hq ρ HV.
    exists (CClosAbs n q' γ ρ M), ϵ, ϕ. split; [|split].
    + apply E_Abs; auto.
    + simpl. split; [reflexivity|].
      intros W HW.
      assert (Hv : Valid (q .: γ) (A .: Γ) (W .: ρ)).
      { apply Valid_cons; auto. intros Hq0. apply HW. intros H0.
        subst q'. apply Qle_zero_inv in Hq. congruence. }
      destruct (IH _ Hv) as (T & ϕ2 & ψ2 & H1 & H2 & H3).
      exists T, ϕ2, ψ2. split; [|split; auto].
      eapply E_CSub; eauto. apply le_cons; auto.
    + rewrite eff_idL. apply subeff_refl.
  - (* App *)
    intros n γ Γ q M V A B γ1 γ2 ϕ _ IHM _ IHV Heq ρ HV. subst γ.
    destruct (IHM ρ (Valid_addl _ _ _ _ HV)) as (T & ϕ1 & ψ1 & E1 & R1 & L1).
    destruct T as [|m q'' γ' ρ' M'|]; simpl in R1; try contradiction.
    destruct R1 as [-> Hbody].
    destruct (Qdec q) as [Hz|Hnz].
    + subst q.
      destruct (Hbody JUNK (fun H => False_ind _ (H eq_refl)))
        as (T' & ϕ2 & ψ2 & E2 & R2 & L2).
      exists T', (ϕ1 E+ ϕ2), ψ2. split; [|split].
      * rewrite add_zero_scale. eapply E_AppAbsZero; eauto.
      * exact R2.
      * eapply eff_comb; eauto.
    + destruct (IHV ρ (Valid_scale _ _ _ _ Hnz (Valid_addr _ _ _ _ HV)))
        as (W & EV & RW).
      destruct (Hbody W (fun _ => RW)) as (T' & ϕ2 & ψ2 & E2 & R2 & L2).
      exists T', (ϕ1 E+ ϕ2), ψ2. split; [|split].
      * eapply E_AppAbs; eauto.
      * exact R2.
      * eapply eff_comb; eauto.
  - (* Force *)
    intros n γ Γ V B ϕ _ IH ρ HV.
    destruct (IH ρ HV) as (W & EV & RW).
    destruct W as [|m γ' ρ' M| | | |]; simpl in RW; try contradiction.
    destruct RW as (T & ϕ1 & ψ & E1 & R1 & L1).
    exists T, ϕ1, ψ. split; [|split; auto].
    eapply E_ForceThunk; eauto.
  - (* Split *)
    intros n γ Γ q V N A1 A2 B γ1 γ2 ϕ _ IHV _ IHN Heq ρ HV.
    destruct (Qdec q) as [Hz|Hnz].
    + subst q. rewrite zero_scale_add in Heq. subst γ.
      destruct (IHN (JUNK .: (JUNK .: ρ)) (Valid_junk2 _ _ _ _ _ HV))
        as (T & ϕ1 & ψ & E1 & R1 & L1).
      exists T, ϕ1, ψ. split; [|split; auto].
      apply E_SplitZero. exact E1.
    + subst γ.
      destruct (IHV ρ (Valid_scale _ _ _ _ Hnz (Valid_addl _ _ _ _ HV)))
        as (W & EV & RW).
      destruct W as [| | W1 W2 | | |]; simpl in RW; try contradiction.
      destruct RW as [R1 R2].
      assert (Hv : Valid (q .: (q .: γ2)) (A1 .: (A2 .: Γ)) (W1 .: (W2 .: ρ))).
      { apply Valid_cons; [|auto]. apply Valid_cons; [|auto].
        eapply Valid_addr; eauto. }
      destruct (IHN _ Hv) as (T & ϕ1 & ψ & E1 & R3 & L1).
      exists T, ϕ1, ψ. split; [|split; auto].
      eapply E_Split; eauto.
  - (* Ret *)
    intros n γ Γ q V A γ1 ϕ _ IH Heq Hϕ ρ HV. subst ϕ.
    destruct (Qdec q) as [Hz|Hnz].
    + subst q. rewrite zero_scale in Heq. subst γ.
      exists (CClosRet Qzero JUNK), ϵ, ϵ. split; [|split].
      * eapply E_RetZero; eauto.
      * simpl. repeat split; auto. intros H. congruence.
      * rewrite eff_idL. apply subeff_refl.
    + subst γ.
      destruct (IH ρ (Valid_scale _ _ _ _ Hnz HV)) as (W & EV & RW).
      exists (CClosRet q W), ϵ, ϵ. split; [|split].
      * eapply E_Ret; eauto.
      * simpl. repeat split; auto.
      * rewrite eff_idL. apply subeff_refl.
  - (* Let *)
    intros n γ Γ q1 q2 q' M N A B γ1 γ2 ϕ1 ϕ2 ϕ Hq' _ IHM _ IHN Heq Hϕ ρ HV.
    assert (Hq'nz : q' <> Qzero) by (subst q'; apply q_or_1_nz).
    subst γ ϕ.
    destruct (IHM ρ (Valid_scale _ _ _ _ Hq'nz (Valid_addl _ _ _ _ HV)))
      as (T & ϕ1' & ψ1 & E1 & R1 & L1).
    destruct T as [q1' W| |]; simpl in R1; try contradiction.
    destruct R1 as (-> & HW & ->).
    assert (Hv : Valid (Qmult q1 q' .: γ2) (A .: Γ) (W .: ρ)).
    { apply Valid_cons; [eapply Valid_addr; eauto|].
      intros H. apply HW. intros H0. apply H. subst. apply zero_lannihilates. }
    destruct (IHN _ Hv) as (T & ϕ2' & ψ2 & E2 & R2 & L2).
    exists T, (ϕ1' E+ ϕ2'), ψ2. split; [|split; auto].
    + eapply E_LetRet; eauto.
    + eapply eff_comb; [exact L2|].
      apply subeff_add_right_compatible, eff_le_idR. exact L1.
  - (* CPair *)
    intros n γ Γ M1 M2 B1 B2 ϕ _ IH1 _ IH2 ρ HV.
    exists (CClosPair n γ ρ M1 M2), ϵ, ϕ. split; [|split].
    + apply E_CPair; auto.
    + simpl. split; [apply IH1 | apply IH2]; auto.
    + rewrite eff_idL. apply subeff_refl.
  - (* Fst *)
    intros n γ Γ M B1 B2 ϕ _ IH ρ HV.
    destruct (IH ρ HV) as (T & ϕ1 & ψ1 & E1 & R1 & L1).
    destruct T as [| |m γ' ρ' M1 M2]; simpl in R1; try contradiction.
    destruct R1 as [(T1 & ϕ2 & ψ2 & E2 & R2 & L2) _].
    exists T1, (ϕ1 E+ ϕ2), ψ2. split; [|split; auto].
    + eapply E_Fst; eauto.
    + eapply eff_comb; eauto.
  - (* Snd *)
    intros n γ Γ M B1 B2 ϕ _ IH ρ HV.
    destruct (IH ρ HV) as (T & ϕ1 & ψ1 & E1 & R1 & L1).
    destruct T as [| |m γ' ρ' M1 M2]; simpl in R1; try contradiction.
    destruct R1 as [_ (T2 & ϕ2 & ψ2 & E2 & R2 & L2)].
    exists T2, (ϕ1 E+ ϕ2), ψ2. split; [|split; auto].
    + eapply E_Snd; eauto.
    + eapply eff_comb; eauto.
  - (* Seq *)
    intros n γ Γ V N B γ1 γ2 ϕ _ IHV _ IHN Heq ρ HV. subst γ.
    destruct (IHV ρ (Valid_addl _ _ _ _ HV)) as (W & EV & RW).
    simpl in RW. subst W.
    destruct (IHN ρ (Valid_addr _ _ _ _ HV)) as (T & ϕ1 & ψ & E1 & R1 & L1).
    exists T, ϕ1, ψ. split; [|split; auto].
    eapply E_Seq; eauto.
  - (* Case *)
    intros n γ Γ q V M1 M2 A1 A2 B γ1 γ2 ϕ _ IHV _ IH1 _ IH2 Heq Hq ρ HV. subst γ.
    pose proof (Qle_one_nz _ Hq) as Hnz.
    destruct (IHV ρ (Valid_scale _ _ _ _ Hnz (Valid_addl _ _ _ _ HV)))
      as (W & EV & RW).
    destruct W as [| | | W' | W' |]; simpl in RW; try contradiction.
    + assert (Hv : Valid (q .: γ2) (A1 .: Γ) (W' .: ρ)).
      { apply Valid_cons; [eapply Valid_addr; eauto|auto]. }
      destruct (IH1 _ Hv) as (T & ϕ1 & ψ & E1 & R1 & L1).
      exists T, ϕ1, ψ. split; [|split; auto].
      eapply E_Casel; eauto.
    + assert (Hv : Valid (q .: γ2) (A2 .: Γ) (W' .: ρ)).
      { apply Valid_cons; [eapply Valid_addr; eauto|auto]. }
      destruct (IH2 _ Hv) as (T & ϕ1 & ψ & E1 & R1 & L1).
      exists T, ϕ1, ψ. split; [|split; auto].
      eapply E_Caser; eauto.
  - (* Tick *)
    intros n γ Γ ϕ Heq Hϕ ρ HV. subst ϕ.
    exists (CClosRet Qone VClosUnit), tick, ϵ. split; [|split].
    + eapply E_Tick; [exact Heq | reflexivity].
    + simpl. repeat split; auto.
    + rewrite eff_idR. apply subeff_refl.
  - (* CSub *)
    intros n γ Γ M B γ' ϕ _ IH Hle ρ HV.
    destruct (IH ρ (Valid_le _ _ _ _ Hle HV)) as (T & ϕ1 & ψ & E1 & R1 & L1).
    exists T, ϕ1, ψ. split; [|split; auto].
    eapply E_CSub; eauto.
  - (* SubEff *)
    intros n γ Γ M B ϕ ϕ' _ IH Hs ρ HV.
    destruct (IH ρ HV) as (T & ϕ1 & ψ & E1 & R1 & L1).
    exists T, ϕ1, ψ. split; [exact E1|split; [exact R1|]].
    eapply subeff_trans; eauto.
  - (* LetZero *)
    intros n γ Γ q1 M N A B γ1 γ2 ϕ2 ϕ _ _ _ IHN Heq Hϕ ρ HV. subst γ ϕ.
    destruct (IHN (JUNK .: ρ) (Valid_junk _ _ _ _ HV)) as (T & ϕ1 & ψ & E1 & R1 & L1).
    exists T, ϕ1, ψ. split; [|split; auto].
    eapply E_LetRetZero; eauto.
Qed.

Theorem soundness :
  (forall V A, VWt null null V A -> exists W,
    EvalVal null null V W) /\
  (forall M q A ϕ, CWt null null M (CF q A) ϕ ->
    exists T ϕ1,
    EvalComp null null M T ϕ1 /\ ϕ1 E<= ϕ).
Proof.
  assert (HV : Valid (null : gradeVec 0) null (null : env 0)).
  { intros i. destruct i. }
  split.
  - intros V A H.
    destruct (fundamental 0 null null) as [F _].
    destruct (F V A H null HV) as (W & E1 & _). eauto.
  - intros M q A ϕ H.
    destruct (fundamental 0 null null) as [_ F].
    destruct (F M (CF q A) ϕ H null HV) as (T & ϕ1 & ψ & E1 & R1 & L1).
    destruct T as [q' W| |]; simpl in R1; try contradiction.
    destruct R1 as (_ & _ & ->).
    exists (CClosRet q' W), ϕ1. split; [exact E1|].
    rewrite eff_idR in L1. exact L1.
Qed.
