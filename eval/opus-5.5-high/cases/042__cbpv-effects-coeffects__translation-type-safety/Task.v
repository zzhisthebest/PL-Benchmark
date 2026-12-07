Require full.CBN.translation full.CBV.translation.

From Coq Require Import FunctionalExtensionality.

Module Helpers.

Import full.CBPV.renaming.

Definition rinv {m n} (ξ : ren m n) (ρ : fin n -> option (fin m)) :=
  (forall i, ρ (ξ i) = Some i) /\ (forall j i, ρ j = Some i -> ξ i = j).

Definition push {m n} (ρ : fin n -> option (fin m)) (γ : gradeVec m) : gradeVec n :=
  fun j => match ρ j with Some i => γ i | None => Qzero end.

Definition up_inv {m n} (ρ : fin n -> option (fin m)) : fin (S n) -> option (fin (S m)) :=
  fun j => match j with None => Some None | Some j' => option_map Some (ρ j') end.

Lemma rinv_up {m n} (ξ : ren m n) ρ : rinv ξ ρ -> rinv (up_ren ξ) (up_inv ρ).
Proof.
  intros [H1 H2]; split.
  - intros [i|]; cbn; [rewrite H1|]; reflexivity.
  - intros [j|] [i|]; cbn; try discriminate; auto.
    + destruct (ρ j) eqn:E; cbn; intro Heq; inversion Heq; subst.
      unfold funcomp, shift; f_equal; apply H2; auto.
    + destruct (ρ j); cbn; discriminate.
Qed.

Lemma push_up {m n} (ρ : fin n -> option (fin m)) q γ :
  push (up_inv ρ) (q .: γ) = q .: push ρ γ.
Proof.
  apply functional_extensionality; intros [j|]; unfold push; cbn; auto.
  destruct (ρ j); reflexivity.
Qed.

Lemma push_add {m n} (ρ : fin n -> option (fin m)) γ1 γ2 :
  push ρ (γ1 Q+ γ2) = push ρ γ1 Q+ push ρ γ2.
Proof.
  apply functional_extensionality; intros j; unfold push, gradeVecAdd.
  destruct (ρ j); auto. rewrite add_lident; auto.
Qed.

Lemma push_scale {m n} (ρ : fin n -> option (fin m)) q γ :
  push ρ (q Q* γ) = q Q* push ρ γ.
Proof.
  apply functional_extensionality; intros j; unfold push, gradeVecScale.
  destruct (ρ j); auto. rewrite zero_rannihilates; auto.
Qed.

Lemma push_zero {m n} (ρ : fin n -> option (fin m)) :
  push ρ (0s : gradeVec m) = (0s : gradeVec n).
Proof.
  apply functional_extensionality; intros j; unfold push, gradeVecZero.
  destruct (ρ j); auto.
Qed.

Lemma push_le {m n} (ρ : fin n -> option (fin m)) γ1 γ2 :
  γ1 Q<= γ2 -> push ρ γ1 Q<= push ρ γ2.
Proof.
  intros H j; unfold push; destruct (ρ j); auto. apply le_refl.
Qed.

Scheme VWt_mut := Induction for VWt Sort Prop
  with CWt_mut := Induction for CWt Sort Prop.

Combined Scheme Wt_mut from VWt_mut, CWt_mut.

Lemma ctx_up {m n} (ξ : ren m n) (Γ : context m) Δ A :
  (forall i, Δ (ξ i) = Γ i) -> forall i, (A .: Δ) (up_ren ξ i) = (A .: Γ) i.
Proof. intros H [i|]; cbn; auto. Qed.

Lemma ren_typing_aux : forall m γ Γ,
  (forall V A, @VWt m γ Γ V A ->
     forall n (ξ : ren m n) ρ Δ, rinv ξ ρ -> (forall i, Δ (ξ i) = Γ i) ->
     VWt (push ρ γ) Δ (ren_Val ξ V) A) /\
  (forall M B ϕ, @CWt m γ Γ M B ϕ ->
     forall n (ξ : ren m n) ρ Δ, rinv ξ ρ -> (forall i, Δ (ξ i) = Γ i) ->
     CWt (push ρ γ) Δ (ren_Comp ξ M) B ϕ).
Proof.
  apply (Wt_mut
    (fun m γ Γ V A _ => forall n (ξ : ren m n) ρ Δ, rinv ξ ρ ->
       (forall i, Δ (ξ i) = Γ i) -> VWt (push ρ γ) Δ (ren_Val ξ V) A)
    (fun m γ Γ M B ϕ _ => forall n (ξ : ren m n) ρ Δ, rinv ξ ρ ->
       (forall i, Δ (ξ i) = Γ i) -> CWt (push ρ γ) Δ (ren_Comp ξ M) B ϕ));
    intros; cbn; unfold upRen_Val_Val in *;
    subst;
    rewrite ?push_add, ?push_scale, ?push_zero.
  - (* Var *)
    rewrite <- H0. apply T_Var.
    + unfold push; rewrite (proj1 H); auto.
    + intros j Hj; unfold push; destruct (ρ j) eqn:E; auto.
      apply e0; intro; subst; apply Hj; symmetry; apply (proj2 H); auto.
  - eapply T_Thunk; eauto.
  - apply T_Unit; reflexivity.
  - eapply T_VPair; eauto.
  - eapply T_Inl; eauto.
  - eapply T_Inr; eauto.
  - eapply T_VSub; eauto. apply push_le; auto.
  - eapply T_Abs; eauto. rewrite <- push_up.
    apply H; [apply rinv_up; auto | apply ctx_up; auto].
  - eapply T_App; eauto.
  - eapply T_Force; eauto.
  - eapply T_Split; eauto. rewrite <- !push_up.
    apply H0; [apply rinv_up, rinv_up; auto | apply ctx_up, ctx_up; auto].
  - eapply T_Ret; eauto.
  - eapply T_Let; eauto. rewrite <- push_up.
    apply H0; [apply rinv_up; auto | apply ctx_up; auto].
  - eapply T_CPair; eauto.
  - eapply T_Fst; eauto.
  - eapply T_Snd; eauto.
  - eapply T_Seq; eauto.
  - eapply T_Case; eauto; rewrite <- push_up;
      [apply H0 | apply H1]; (apply rinv_up; auto) || (apply ctx_up; auto).
  - eapply T_Tick; eauto.
  - eapply T_CSub; eauto. apply push_le; auto.
  - eapply T_SubEff; eauto.
  - eapply T_LetZero; eauto. rewrite <- push_up.
    apply H0; [apply rinv_up; auto | apply ctx_up; auto].
Qed.

Lemma ren_typing :
  (forall m γ Γ V A, @VWt m γ Γ V A ->
     forall n (ξ : ren m n) ρ Δ, rinv ξ ρ -> (forall i, Δ (ξ i) = Γ i) ->
     VWt (push ρ γ) Δ (ren_Val ξ V) A) /\
  (forall m γ Γ M B ϕ, @CWt m γ Γ M B ϕ ->
     forall n (ξ : ren m n) ρ Δ, rinv ξ ρ -> (forall i, Δ (ξ i) = Γ i) ->
     CWt (push ρ γ) Δ (ren_Comp ξ M) B ϕ).
Proof.
  split; intros m γ Γ; apply ren_typing_aux.
Qed.

Definition shift_inv {n} : fin (S n) -> option (fin n) :=
  fun j => match j with None => None | Some j' => Some j' end.

Lemma rinv_shift {n} : rinv (@shift n) shift_inv.
Proof.
  unfold shift; split; [intros i | intros [j|] i]; cbn; auto;
    intros Hj; inversion Hj; auto.
Qed.

Lemma push_shift {n} (γ : gradeVec n) : push shift_inv γ = Qzero .: γ.
Proof. apply functional_extensionality; intros [j|]; reflexivity. Qed.

Lemma weaken_C {n} γ (Γ : context n) M B ϕ A :
  CWt γ Γ M B ϕ -> CWt (Qzero .: γ) (A .: Γ) (ren_Comp shift M) B ϕ.
Proof.
  intros H. rewrite <- push_shift.
  eapply (proj2 ren_typing); eauto using rinv_shift.
Qed.

Lemma weaken_up_C {n} q γ (Γ : context n) M B ϕ A A' :
  CWt (q .: γ) (A .: Γ) M B ϕ ->
  CWt (q .: (Qzero .: γ)) (A .: (A' .: Γ)) (ren_Comp up_ren' M) B ϕ.
Proof.
  intros H. rewrite <- push_shift, <- push_up.
  eapply (proj2 ren_typing); eauto using rinv_shift, rinv_up.
  apply ctx_up. intros i; reflexivity.
Qed.

Lemma weaken_up2_C {n} q1 q2 γ (Γ : context n) M B ϕ A1 A2 A' :
  CWt (q1 .: (q2 .: γ)) (A1 .: (A2 .: Γ)) M B ϕ ->
  CWt (q1 .: (q2 .: (Qzero .: γ))) (A1 .: (A2 .: (A' .: Γ))) (ren_Comp up2_ren' M) B ϕ.
Proof.
  intros H. rewrite <- push_shift, <- !push_up.
  eapply (proj2 ren_typing); eauto using rinv_shift, rinv_up.
  apply ctx_up, ctx_up. intros i; reflexivity.
Qed.

Lemma q_or_1_one : q_or_1 Qone = Qone.
Proof. unfold q_or_1; destruct (Qeqb Qone Qzero); auto. Qed.

Lemma q_or_1_idem q : q_or_1 (q_or_1 q) = q_or_1 q.
Proof.
  unfold q_or_1 at 2 3; destruct (Qeqb q Qzero) eqn:E.
  - apply q_or_1_one.
  - unfold q_or_1; rewrite E; auto.
Qed.

Lemma q_or_1_le_one q : Qle q Qone -> q_or_1 q = q.
Proof.
  intros H. unfold q_or_1; destruct (Qeqb q Qzero) eqn:E; auto.
  apply eqb_eq in E; subst. exfalso. apply Qnontrivial.
  rewrite <- (add_rident _ Qone) in H. apply Qsumzero in H. apply H.
Qed.

Ltac gv :=
  let i := fresh "i" in
  apply functional_extensionality; intro i;
  repeat (destruct i as [i|]);
  unfold gradeVecAdd, gradeVecScale, gradeVecZero, scons; cbn;
  rewrite ?q_or_1_one, ?mult_lident, ?mult_rident, ?zero_rannihilates,
    ?zero_lannihilates, ?add_lident, ?add_rident; reflexivity.


Ltac tvar :=
  match goal with |- VWt ?g ?G (var_Val ?i) _ => apply (T_Var g G i) end;
  [ cbn; rewrite ?mult_lident; reflexivity
  | let j := fresh "j" in let Hj := fresh "Hj" in
    intros j Hj; repeat (destruct j as [j|]); cbn;
    first [reflexivity | exfalso; apply Hj; reflexivity] ].

Ltac eff := rewrite ?eff_idL, ?eff_idR; reflexivity.

End Helpers.

Module CBN.

Import full.CBN.translation.
Import Helpers.

Lemma tc_cons {n} T (Γ : contextL n) :
  translateContext (T .: Γ) = VThunk ϵ (translateType T) .: translateContext Γ.
Proof. apply functional_extensionality; intros [i|]; reflexivity. Qed.

Theorem cbn_translation_correct :
    forall n (γ : gradeVec n) (Γ : contextL n) e T,
    Wt γ Γ e T ->
    CWt γ (translateContext Γ)
        (translateTerm e) (translateType T) ϵ.
Proof.
  intros n γ Γ e T H; induction H; cbn [translateTerm translateType] in *;
    rewrite ?tc_cons in *; subst.
  - (* var *)
    apply T_Force. change (VThunk ϵ (translateType (Γ i))) with (translateContext Γ i).
    apply T_Var; auto.
  - (* abs *)
    eapply T_Abs; eauto.
  - (* app *)
    eapply T_App; [eassumption | apply T_Thunk; eassumption | reflexivity].
  - (* unit *)
    eapply T_Ret with (γ1 := 0s); [apply T_Unit; reflexivity | gv | reflexivity].
  - (* seq *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Seq with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2);
      [tvar | apply weaken_C; eassumption | gv].
  - (* inl *)
    eapply T_Ret with (γ1 := γ); [apply T_Inl, T_Thunk; eassumption | gv | reflexivity].
  - (* inr *)
    eapply T_Ret with (γ1 := γ); [apply T_Inr, T_Thunk; eassumption | gv | reflexivity].
  - (* prod *)
    apply T_CPair; auto.
  - (* fst *)
    eapply T_Fst; eauto.
  - (* snd *)
    eapply T_Snd; eauto.
  - (* case *)
    pose proof (q_or_1_le_one q H3) as Hq.
    eapply T_Let with (q1 := Qone) (q' := q) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; exact Hq | eassumption | | reflexivity | eff].
    eapply T_Case with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2)
      (A1 := VThunk ϵ (translateType T1)) (A2 := VThunk ϵ (translateType T2));
      [tvar | apply weaken_up_C; eassumption | apply weaken_up_C; eassumption
      | gv | assumption].
  - (* box *)
    eapply T_Ret; [apply T_Thunk; eassumption | reflexivity | reflexivity].
  - (* unbox *)
    eapply T_Let with (q1 := q1) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [reflexivity | eassumption | eassumption | reflexivity | eff].
  - (* sub *)
    eapply T_CSub; eauto.
  - (* ret *)
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Ret with (γ1 := γ); [apply T_Thunk; eassumption | gv | reflexivity].
  - (* bind *)
    eapply T_Ret with (γ1 := (q_or_1 q Q* γ1) Q+ γ2); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q) (γ1 := γ1) (γ2 := γ2)
      (ϕ1 := ϵ E+ ϕ1) (ϕ2 := ϵ E+ ϕ2);
      [symmetry; apply q_or_1_idem | | | reflexivity | eff].
    + eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := 0s)
        (ϕ1 := ϵ) (ϕ2 := ϕ1);
        [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | reflexivity].
    + eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := q_or_1 q .: γ2) (γ2 := 0s)
        (ϕ1 := ϵ) (ϕ2 := ϕ2);
        [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | reflexivity].
  - (* coerce *)
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_SubEff with (ϕ := ϕ); [| eassumption].
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s) (ϕ1 := ϵ) (ϕ2 := ϕ);
      [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | eff].
  - (* tick *)
    eapply T_Ret with (γ1 := 0s); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := 0s) (γ2 := 0s) (ϕ1 := tick) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | apply T_Tick; reflexivity | | gv | eff].
    eapply T_Ret with (γ1 := Qone .: 0s); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Ret with (γ1 := Qone .: 0s); [tvar | gv | reflexivity].
Qed.

End CBN.

Module CBV.

Import full.CBV.translation.
Import Helpers.

Lemma tc_cons {n} T (Γ : contextL n) :
  translateContext (T .: Γ) = translateType T .: translateContext Γ.
Proof. apply functional_extensionality; intros [i|]; reflexivity. Qed.

Theorem cbv_translation_correct :
    forall n (γ : gradeVec n) (Γ : contextL n) e T,
    Wt γ Γ e T ->
    CWt γ (translateContext Γ)
        (translateTerm e) (CF Qone (translateType T)) ϵ.
Proof.
  intros n γ Γ e T H; induction H; cbn [translateTerm translateType] in *;
    rewrite ?tc_cons in *; subst.
  - (* var *)
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    change (translateType (Γ i)) with (translateContext Γ i).
    apply T_Var; auto.
  - (* abs *)
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk. eapply T_Abs; eauto.
  - (* app *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := q_or_1 q Q* γ2)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q) (γ1 := Qzero .: γ2)
      (γ2 := Qone .: 0s) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [reflexivity | apply weaken_C; eassumption | | gv | eff].
    eapply T_App with (q := q_or_1 q) (A := translateType T1)
      (γ1 := Qzero .: (Qone .: 0s)) (γ2 := Qone .: 0s);
      [apply T_Force; tvar | tvar | gv].
  - (* unit *)
    eapply T_Ret with (γ1 := 0s); [apply T_Unit; reflexivity | gv | reflexivity].
  - (* seq *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Seq with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2);
      [tvar | apply weaken_C; eassumption | gv].
  - (* pair *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := Qzero .: γ2) (γ2 := Qone .: 0s)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | apply weaken_C; eassumption | | gv | eff].
    eapply T_Ret with (γ1 := Qone .: (Qone .: 0s)); [| gv | reflexivity].
    eapply T_VPair with (γ1 := Qzero .: (Qone .: 0s)) (γ2 := Qone .: (Qzero .: 0s));
      [tvar | tvar | gv].
  - (* split *)
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q) (γ1 := γ1) (γ2 := γ2)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_idem | eassumption | | reflexivity | eff].
    eapply T_Split with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2)
      (A1 := translateType T1) (A2 := translateType T2);
      [tvar | apply weaken_up2_C; eassumption | gv].
  - (* inl *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Ret with (γ1 := Qone .: 0s); [apply T_Inl; tvar | gv | reflexivity].
  - (* inr *)
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | eassumption | | gv | eff].
    eapply T_Ret with (γ1 := Qone .: 0s); [apply T_Inr; tvar | gv | reflexivity].
  - (* case *)
    pose proof (q_or_1_le_one q H3) as Hq.
    eapply T_Let with (q1 := Qone) (q' := q) (γ1 := γ1) (γ2 := γ2) (ϕ1 := ϵ) (ϕ2 := ϵ);
      [symmetry; exact Hq | eassumption | | reflexivity | eff].
    eapply T_Case with (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2)
      (A1 := translateType T1) (A2 := translateType T2);
      [tvar | apply weaken_up_C; eassumption | apply weaken_up_C; eassumption
      | gv | assumption].
  - (* box *)
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q) (γ1 := γ1) (γ2 := 0s)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [reflexivity | eassumption | | gv | eff].
    eapply T_Ret with (γ1 := q_or_1 q Q* (Qone .: 0s)); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Ret with (γ1 := Qone .: 0s); [tvar | reflexivity | reflexivity].
  - (* unbox *)
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q2) (γ1 := γ1) (γ2 := γ2)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [reflexivity | eassumption | | reflexivity | eff].
    eapply T_Let with (q1 := q1) (q' := q_or_1 q2) (γ1 := Qone .: 0s) (γ2 := Qzero .: γ2)
      (ϕ1 := ϵ) (ϕ2 := ϵ);
      [reflexivity | apply T_Force; tvar | apply weaken_up_C; eassumption | gv | eff].
  - (* sub *)
    eapply T_CSub; eauto.
  - (* ret *)
    eapply T_Ret with (γ1 := γ); [apply T_Thunk; eassumption | gv | reflexivity].
  - (* bind *)
    eapply T_Ret with (γ1 := (q_or_1 q Q* γ1) Q+ γ2); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Let with (q1 := Qone) (q' := q_or_1 q) (γ1 := γ1) (γ2 := γ2)
      (ϕ1 := ϵ E+ ϕ1) (ϕ2 := ϵ E+ ϕ2);
      [reflexivity | | | reflexivity | eff].
    + eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ1) (γ2 := 0s)
        (ϕ1 := ϵ) (ϕ2 := ϕ1);
        [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | reflexivity].
    + eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := q_or_1 q .: γ2) (γ2 := 0s)
        (ϕ1 := ϵ) (ϕ2 := ϕ2);
        [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | reflexivity].
  - (* coerce *)
    eapply T_Ret with (γ1 := γ); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_SubEff with (ϕ := ϕ); [| eassumption].
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := γ) (γ2 := 0s) (ϕ1 := ϵ) (ϕ2 := ϕ);
      [symmetry; apply q_or_1_one | eassumption | apply T_Force; tvar | gv | eff].
  - (* tick *)
    eapply T_Ret with (γ1 := 0s); [| gv | reflexivity].
    apply T_Thunk.
    eapply T_Let with (q1 := Qone) (q' := Qone) (γ1 := 0s) (γ2 := 0s) (ϕ1 := tick) (ϕ2 := ϵ);
      [symmetry; apply q_or_1_one | apply T_Tick; reflexivity | | gv | eff].
    eapply T_Ret with (γ1 := Qone .: 0s); [tvar | gv | reflexivity].
Qed.

End CBV.
