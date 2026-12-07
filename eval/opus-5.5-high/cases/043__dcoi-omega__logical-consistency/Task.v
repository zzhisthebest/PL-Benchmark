Require Import imports conv par geq typing.
From Stdlib Require Import FunctionalExtensionality PropExtensionality Lia PeanoNat.

Module consistency
  (Import lattice : Lattice)
  (Import syntax : syntax_sig lattice)
  (Import par : par_sig lattice syntax)
  (Import ieq : geq_sig lattice syntax)
  (Import conv : conv_sig lattice syntax par ieq)
  (Import typing : typing_sig lattice syntax par ieq conv).

Local Open Scope lattice_scope.

Ltac unf := try unfold upRen_tm_tm in *; try unfold up_ren in *; try unfold ren1 in *; try unfold subst1 in *; try unfold ids in *; try unfold Ren_tm in *; try unfold Subst_tm in *; try unfold VarInstance_tm in *; try unfold Up_tm_tm in *; try unfold up_tm in *; try unfold funcomp in *.

Lemma up_var (σ : nat -> tm) ξ : (forall x, σ x = var_tm (ξ x)) -> forall x, up_tm_tm σ x = var_tm (upRen_tm_tm ξ x).
Proof. move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. by rewrite H. Qed.

Lemma ren_subst_gen a : forall ξ σ, (forall x, σ x = var_tm (ξ x)) -> ren_tm ξ a = subst_tm σ a.
Proof. induction a; intros ξ σ H; simpl; first [by rewrite H | f_equal; eauto using up_var]. Qed.

Lemma up_ren_ren (ξ ζ θ : nat -> nat) : (forall x, θ x = ζ (ξ x)) -> forall x, upRen_tm_tm θ x = upRen_tm_tm ζ (upRen_tm_tm ξ x).
Proof. move=> H [|x] //=. unfold upRen_tm_tm, up_ren, funcomp. simpl. by rewrite H. Qed.

Lemma ren_ren a : forall ξ ζ θ, (forall x, θ x = ζ (ξ x)) -> ren_tm ζ (ren_tm ξ a) = ren_tm θ a.
Proof. induction a; intros ξ ζ θ H; simpl; first [by rewrite H | f_equal; eauto using up_ren_ren]. Qed.

Lemma up_subst_ren (σ τ : nat -> tm) ξ : (forall x, τ x = σ (ξ x)) -> forall x, up_tm_tm τ x = up_tm_tm σ (upRen_tm_tm ξ x).
Proof. move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. by rewrite H. Qed.

Lemma subst_ren a : forall ξ σ τ, (forall x, τ x = σ (ξ x)) -> subst_tm σ (ren_tm ξ a) = subst_tm τ a.
Proof. induction a; intros ξ σ τ H; simpl; first [by rewrite H | f_equal; eauto using up_subst_ren]. Qed.

Lemma up_ren_subst (σ τ : nat -> tm) ξ : (forall x, τ x = ren_tm ξ (σ x)) -> forall x, up_tm_tm τ x = ren_tm (upRen_tm_tm ξ) (up_tm_tm σ x).
Proof.
  move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. rewrite H.
  rewrite !(ren_ren _ _ _ (fun x => S (ξ x))) //.
Qed.

Lemma ren_subst a : forall σ ξ τ, (forall x, τ x = ren_tm ξ (σ x)) -> ren_tm ξ (subst_tm σ a) = subst_tm τ a.
Proof. induction a; intros σ ξ τ H; simpl; first [by rewrite H | f_equal; eauto using up_ren_subst]. Qed.

Lemma up_subst_subst (σ τ θ : nat -> tm) : (forall x, θ x = subst_tm σ (τ x)) -> forall x, up_tm_tm θ x = subst_tm (up_tm_tm σ) (up_tm_tm τ x).
Proof.
  move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. rewrite H.
  rewrite (subst_ren _ _ _ (fun x => ren_tm S (σ x))) //.
  rewrite (ren_subst _ _ _ (fun x => ren_tm S (σ x))) //.
Qed.

Lemma subst_subst a : forall σ τ θ, (forall x, θ x = subst_tm σ (τ x)) -> subst_tm σ (subst_tm τ a) = subst_tm θ a.
Proof. induction a; intros σ τ θ H; simpl; first [by rewrite H | f_equal; eauto using up_subst_subst]. Qed.

Lemma up_id (σ : nat -> tm) : (forall x, σ x = var_tm x) -> forall x, up_tm_tm σ x = var_tm x.
Proof. move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. by rewrite H. Qed.

Lemma subst_id a : forall σ, (forall x, σ x = var_tm x) -> subst_tm σ a = a.
Proof. induction a; intros σ H; simpl; first [by rewrite H | f_equal; eauto using up_id]. Qed.

Lemma up_ext (σ τ : nat -> tm) : (forall x, σ x = τ x) -> forall x, up_tm_tm σ x = up_tm_tm τ x.
Proof. move=> H [|x] //=. unfold up_tm_tm, funcomp. simpl. by rewrite H. Qed.

Lemma subst_ext a : forall σ τ, (forall x, σ x = τ x) -> subst_tm σ a = subst_tm τ a.
Proof. induction a; intros σ τ H; simpl; first [by rewrite H | f_equal; eauto using up_ext]. Qed.

Lemma ren_as_subst ξ a : ren_tm ξ a = subst_tm (fun x => var_tm (ξ x)) a.
Proof. by apply ren_subst_gen. Qed.

Lemma subst_comp σ τ a : subst_tm σ (subst_tm τ a) = subst_tm (fun x => subst_tm σ (τ x)) a.
Proof. by apply subst_subst. Qed.

Ltac norm := do 3 (unf; repeat (rewrite ?ren_as_subst ?subst_comp); simpl).

Ltac sstep :=
  match goal with
  | |- subst_tm _ ?a = subst_tm _ ?a => apply subst_ext; let x := fresh "x" in intros [|x]; simpl
  | |- subst_tm _ ?a = ?a => apply subst_id; let x := fresh "x" in intros [|x]; simpl
  | |- ?a = subst_tm _ ?a => symmetry; apply subst_id; let x := fresh "x" in intros [|x]; simpl
  | |- context [scons _ _ ?x] => is_var x; destruct x
  | |- context [up_tm_tm _ ?x] => is_var x; destruct x
  | |- _ => f_equal
  end.

Ltac ssolve := norm; do 10 (try reflexivity; try (progress sstep; norm)); try reflexivity.



(* ------------------------------------------------------------------ *)
(* Generic rtc lemmas *)

Lemma rtc_trans' {A} (R : A -> A -> Prop) x y z : rtc R x y -> rtc R y z -> rtc R x z.
Proof. induction 1; eauto using rtc_l. Qed.

Lemma rtc_refl' {A} (R : A -> A -> Prop) x y : x = y -> rtc R x y.
Proof. move=> ->. apply rtc_refl. Qed.

Lemma rtc_one {A} (R : A -> A -> Prop) x y : R x y -> rtc R x y.
Proof. eauto using rtc_l, rtc_refl. Qed.

Lemma rtc_r' {A} (R : A -> A -> Prop) x y z : rtc R x y -> R y z -> rtc R x z.
Proof. eauto using rtc_trans', rtc_one. Qed.

Lemma T_eqb_refl ℓ : T_eqb ℓ ℓ = true.
Proof. destruct (T_eqdec ℓ ℓ); congruence. Qed.

(* ------------------------------------------------------------------ *)
(* Parallel reduction *)

Lemma Par_refl a : a ⇒ a.
Proof. induction a; constructor; auto. Qed.

Lemma P_AppAbs' a a0 b0 b1 ℓ0 c : c = subst_tm (scons b1 var_tm) a0 -> a ⇒ a0 -> b0 ⇒ b1 -> tApp (tAbs ℓ0 a) ℓ0 b0 ⇒ c.
Proof. move=> ->. apply P_AppAbs. Qed.

Lemma P_LetPack' ℓ0 ℓ1 a0 b0 c0 a1 b1 c1 d : d = subst_tm (scons b1 (scons a1 var_tm)) c1 ->
  a0 ⇒ a1 -> b0 ⇒ b1 -> c0 ⇒ c1 -> tLet ℓ0 ℓ1 (tPack ℓ0 a0 b0) c0 ⇒ d.
Proof. move=> ->. apply P_LetPack. Qed.

Lemma P_IndSuc' ℓ a0 a1 b0 b1 c0 c1 d : d = subst_tm (scons (tInd ℓ a1 b1 c1) (scons c1 var_tm)) b1 ->
  a0 ⇒ a1 -> b0 ⇒ b1 -> c0 ⇒ c1 -> tInd ℓ a0 b0 (tSuc c0) ⇒ d.
Proof. move=> ->. apply P_IndSuc. Qed.

Lemma Par_renaming a b : a ⇒ b -> forall ξ, ren_tm ξ a ⇒ ren_tm ξ b.
Proof.
  induction 1; intros ξ; simpl; try (constructor; eauto; fail).
  - eapply P_AppAbs'; eauto. ssolve.
  - eapply P_LetPack'; eauto. ssolve.
  - eapply P_IndSuc'; eauto. ssolve.
Qed.

Lemma Par_up σ τ : (forall x, σ x ⇒ τ x) -> forall x, up_tm_tm σ x ⇒ up_tm_tm τ x.
Proof. move=> H [|x]; simpl. constructor. unfold funcomp. by apply Par_renaming. Qed.

Lemma Par_morphing a b : a ⇒ b -> forall σ τ, (forall x, σ x ⇒ τ x) -> subst_tm σ a ⇒ subst_tm τ b.
Proof.
  induction 1; intros σ τ Hs; simpl; try (constructor; eauto 6 using Par_up; fail).
  - auto.
  - eapply P_AppAbs'; eauto using Par_up. ssolve.
  - eapply P_LetPack'; eauto 6 using Par_up. ssolve.
  - eapply P_IndSuc'; eauto 6 using Par_up. ssolve.
Qed.

Lemma Par_subst a b σ : a ⇒ b -> subst_tm σ a ⇒ subst_tm σ b.
Proof. move=> h. apply Par_morphing; auto using Par_refl. Qed.

Lemma Par_cong a σ τ : (forall x, σ x ⇒ τ x) -> subst_tm σ a ⇒ subst_tm τ a.
Proof. move=> h. apply Par_morphing; auto using Par_refl. Qed.

Lemma Par_scons a b σ τ : a ⇒ b -> (forall x, σ x ⇒ τ x) -> forall x, scons a σ x ⇒ scons b τ x.
Proof. move=> h1 h2 [|x] //=. Qed.

Lemma Par_ids x : var_tm x ⇒ var_tm x.
Proof. constructor. Qed.

#[local] Hint Resolve Par_refl Par_ids Par_scons : par.

Fixpoint cd (a : tm) : tm :=
  match a with
  | var_tm i => var_tm i
  | tAbs ℓ a => tAbs ℓ (cd a)
  | tApp a ℓ b =>
      match a with
      | tAbs ℓ' a' => if T_eqb ℓ' ℓ then subst_tm (scons (cd b) var_tm) (cd a') else tApp (cd a) ℓ (cd b)
      | _ => tApp (cd a) ℓ (cd b)
      end
  | tPi ℓ A B => tPi ℓ (cd A) (cd B)
  | tUniv n => tUniv n
  | tVoid => tVoid
  | tAbsurd a => tAbsurd (cd a)
  | tEq ℓ a b => tEq ℓ (cd a) (cd b)
  | tJ ℓ t p => match p with tRefl => cd t | _ => tJ ℓ (cd t) (cd p) end
  | tRefl => tRefl
  | tSig ℓ A B => tSig ℓ (cd A) (cd B)
  | tPack ℓ a b => tPack ℓ (cd a) (cd b)
  | tLet ℓ0 ℓ1 a b =>
      match a with
      | tPack ℓ a1 b1 => if T_eqb ℓ ℓ0 then subst_tm (scons (cd b1) (scons (cd a1) var_tm)) (cd b) else tLet ℓ0 ℓ1 (cd a) (cd b)
      | _ => tLet ℓ0 ℓ1 (cd a) (cd b)
      end
  | tZero => tZero
  | tSuc a => tSuc (cd a)
  | tInd ℓ a b c =>
      match c with
      | tZero => cd a
      | tSuc c' => subst_tm (scons (tInd ℓ (cd a) (cd b) (cd c')) (scons (cd c') var_tm)) (cd b)
      | _ => tInd ℓ (cd a) (cd b) (cd c)
      end
  | tNat => tNat
  | tTT => tTT
  | tSeq ℓ a b => match a with tTT => cd b | _ => tSeq ℓ (cd a) (cd b) end
  | tUnit => tUnit
  end.

Lemma Par_cd a b : a ⇒ b -> b ⇒ cd a.
Proof.
  induction 1; simpl; try (assumption || (constructor; eauto; fail)).
  - destruct a0; try (constructor; eauto; fail).
    inversion H; subst. simpl in IHPar1. inversion IHPar1; subst.
    destruct (T_eqdec t ℓ0).
    + subst. apply P_AppAbs; auto.
    + constructor; auto.
  - rewrite T_eqb_refl. apply Par_morphing; auto with par.
  - destruct p0; try (constructor; eauto; fail).
    inversion H0; subst. apply P_JRefl; auto.
  - destruct a0; try (constructor; eauto; fail).
    inversion H; subst. simpl in IHPar1. inversion IHPar1; subst.
    destruct (T_eqdec t ℓ0).
    + subst. apply P_LetPack; auto.
    + constructor; auto.
  - rewrite T_eqb_refl. apply Par_morphing; auto with par.
  - destruct c0; try (constructor; eauto; fail).
    + inversion H1; subst. apply P_IndZero; auto.
    + inversion H1; subst. simpl in IHPar3. inversion IHPar3; subst.
      apply P_IndSuc; auto.
  - apply Par_morphing; auto. apply Par_scons. constructor; auto. auto with par.
  - destruct a0; try (constructor; eauto; fail).
    inversion H; subst. apply P_SeqTT; auto.
Qed.

Lemma Par_diamond a b c : a ⇒ b -> a ⇒ c -> exists d, b ⇒ d /\ c ⇒ d.
Proof. eauto using Par_cd. Qed.

Lemma Par_strip a b c : a ⇒ b -> a ⇒* c -> exists d, b ⇒* d /\ c ⇒ d.
Proof.
  move=> h h2. revert b h. induction h2 as [|x y z h0 h1 IH]; intros b h.
  - exists b. split; auto using rtc_refl.
  - destruct (Par_diamond _ _ _ h h0) as [d [h3 h4]].
    destruct (IH _ h4) as [e [h5 h6]].
    exists e. split; eauto using rtc_l.
Qed.

Lemma Par_confluent a b c : a ⇒* b -> a ⇒* c -> exists d, b ⇒* d /\ c ⇒* d.
Proof.
  move=> h. revert c. induction h as [|x y z h0 h1 IH]; intros c h2.
  - exists c. split; auto using rtc_refl.
  - destruct (Par_strip _ _ _ h0 h2) as [d [h3 h4]].
    destruct (IH _ h3) as [e [h5 h6]].
    exists e. split; eauto using rtc_l.
Qed.

Lemma rtc_map (f : tm -> tm) a b : (forall x y, x ⇒ y -> f x ⇒ f y) -> a ⇒* b -> f a ⇒* f b.
Proof. move=> hf. induction 1; eauto using rtc_l, rtc_refl. Qed.

Lemma rtc_map2 (f : tm -> tm -> tm) a b a' b' : (forall x y x' y', x ⇒ y -> x' ⇒ y' -> f x x' ⇒ f y y') -> a ⇒* b -> a' ⇒* b' -> f a a' ⇒* f b b'.
Proof.
  move=> hf h1 h2. apply rtc_trans' with (y := f b a').
  - apply (rtc_map (fun x => f x a')); auto using Par_refl.
  - apply (rtc_map (fun x => f b x)); auto using Par_refl.
Qed.

Lemma Pars_subst a b σ : a ⇒* b -> subst_tm σ a ⇒* subst_tm σ b.
Proof. apply rtc_map. auto using Par_subst. Qed.

Lemma Pars_scons a c c' σ : c ⇒* c' -> subst_tm (scons c σ) a ⇒* subst_tm (scons c' σ) a.
Proof. apply (rtc_map (fun c => subst_tm (scons c σ) a)). move=> x y h. apply Par_cong. auto with par. Qed.

Lemma Pars_scons2 a c c' d σ : c ⇒* c' -> subst_tm (scons d (scons c σ)) a ⇒* subst_tm (scons d (scons c' σ)) a.
Proof. apply (rtc_map (fun c => subst_tm (scons d (scons c σ)) a)). move=> x y h. apply Par_cong. auto with par. Qed.

Lemma Pars_App a a' ℓ b b' : a ⇒* a' -> b ⇒* b' -> tApp a ℓ b ⇒* tApp a' ℓ b'.
Proof. apply (rtc_map2 (fun x y => tApp x ℓ y)). by constructor. Qed.
Lemma Pars_J ℓ a a' b b' : a ⇒* a' -> b ⇒* b' -> tJ ℓ a b ⇒* tJ ℓ a' b'.
Proof. apply (rtc_map2 (fun x y => tJ ℓ x y)). by constructor. Qed.
Lemma Pars_Let ℓ0 ℓ1 a a' b : a ⇒* a' -> tLet ℓ0 ℓ1 a b ⇒* tLet ℓ0 ℓ1 a' b.
Proof. apply (rtc_map (fun x => tLet ℓ0 ℓ1 x b)). move=>*. constructor; auto with par. Qed.
Lemma Pars_Ind ℓ a b c c' : c ⇒* c' -> tInd ℓ a b c ⇒* tInd ℓ a b c'.
Proof. apply (rtc_map (fun x => tInd ℓ a b x)). move=>*. constructor; auto with par. Qed.
Lemma Pars_Seq ℓ a a' b : a ⇒* a' -> tSeq ℓ a b ⇒* tSeq ℓ a' b.
Proof. apply (rtc_map (fun x => tSeq ℓ x b)). move=>*. constructor; auto with par. Qed.
Lemma Pars_Suc a a' : a ⇒* a' -> tSuc a ⇒* tSuc a'.
Proof. apply (rtc_map (fun x => tSuc x)). move=>*. constructor; auto with par. Qed.

Lemma Pars_Pi_inv ℓ A B C : tPi ℓ A B ⇒* C -> exists A' B', C = tPi ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  move E : (tPi ℓ A B) => X h. revert A B E. induction h; intros; subst.
  - repeat eexists; apply rtc_refl.
  - inversion H; subst. destruct (IHh _ _ eq_refl) as (A' & B' & -> & h1 & h2). exists A', B'; repeat split; eauto using rtc_l.
Qed.
Lemma Pars_Sig_inv ℓ A B C : tSig ℓ A B ⇒* C -> exists A' B', C = tSig ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  move E : (tSig ℓ A B) => X h. revert A B E. induction h; intros; subst.
  - repeat eexists; apply rtc_refl.
  - inversion H; subst. destruct (IHh _ _ eq_refl) as (A' & B' & -> & h1 & h2). exists A', B'; repeat split; eauto using rtc_l.
Qed.
Lemma Pars_Eq_inv ℓ A B C : tEq ℓ A B ⇒* C -> exists A' B', C = tEq ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  move E : (tEq ℓ A B) => X h. revert A B E. induction h; intros; subst.
  - repeat eexists; apply rtc_refl.
  - inversion H; subst. destruct (IHh _ _ eq_refl) as (A' & B' & -> & h1 & h2). exists A', B'; repeat split; eauto using rtc_l.
Qed.
Lemma Pars_Pack_inv ℓ A B C : tPack ℓ A B ⇒* C -> exists A' B', C = tPack ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  move E : (tPack ℓ A B) => X h. revert A B E. induction h; intros; subst.
  - repeat eexists; apply rtc_refl.
  - inversion H; subst. destruct (IHh _ _ eq_refl) as (A' & B' & -> & h1 & h2). exists A', B'; repeat split; eauto using rtc_l.
Qed.
Lemma Pars_Suc_inv A C : tSuc A ⇒* C -> exists A', C = tSuc A' /\ A ⇒* A'.
Proof.
  move E : (tSuc A) => X h. revert A E. induction h; intros; subst.
  - repeat eexists; apply rtc_refl.
  - inversion H; subst. destruct (IHh _ eq_refl) as (A' & -> & h1). exists A'; repeat split; eauto using rtc_l.
Qed.
Lemma Pars_const_inv a C : a ⇒* C -> (a = tVoid \/ a = tNat \/ a = tUnit \/ a = tZero \/ a = tTT \/ a = tRefl \/ exists n, a = tUniv n) -> C = a.
Proof.
  induction 1; intros h; auto.
  have ? : x = y by (destruct h as [|[|[|[|[|[|[]]]]]]]; subst; inversion H; auto).
  subst. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Lattice facts *)

Lemma sub_refl ℓ : ℓ ⊆ ℓ.
Proof. apply meet_idempotent. Qed.

Lemma sub_trans a b c : a ⊆ b -> b ⊆ c -> a ⊆ c.
Proof. move=> h1 h2. rewrite -h1 meet_associative h2. done. Qed.

Lemma sub_dec a b : {a ⊆ b} + {~ a ⊆ b}.
Proof. destruct (T_eqdec (a ∩ b) a); auto. Qed.

#[local] Hint Resolve sub_refl sub_trans : lat.

(* ------------------------------------------------------------------ *)
(* IOk *)

Ltac inv_iok := repeat match goal with
  | h : IOk _ _ ?t |- _ => tryif is_var t then fail else (inversion h; clear h; subst) end.

Lemma iok_mono Ξ ℓ a : IOk Ξ ℓ a -> forall ℓ', ℓ ⊆ ℓ' -> IOk Ξ ℓ' a.
Proof. induction 1; intros ℓ' h; econstructor; eauto with lat. Qed.

Lemma iok_ren_up ξ Ξ Δ ℓ0 : iok_ren_ok ξ Ξ Δ -> iok_ren_ok (upRen_tm_tm ξ) (ℓ0 :: Ξ) (ℓ0 :: Δ).
Proof.
  move=> h [|i] ℓ /= h0.
  - exists ℓ0. move: h0. rewrite /elookup /=. move=>[->]. split; auto with lat.
  - apply h. done.
Qed.

Lemma iok_ren Ξ ℓ a : IOk Ξ ℓ a -> forall ξ Δ, iok_ren_ok ξ Ξ Δ -> IOk Δ ℓ (ren_tm ξ a).
Proof.
  induction 1; intros ξ Δ hξ; simpl; try (econstructor; eauto using iok_ren_up with lat; fail).
  destruct (hξ _ _ H) as (ℓ1 & h1 & h2). econstructor; eauto with lat.
Qed.

Lemma iok_ren_shift Ξ ℓ0 : iok_ren_ok S Ξ (ℓ0 :: Ξ).
Proof. move=> i ℓ h. exists ℓ. split; auto with lat. Qed.

Lemma iok_subst_up σ Ξ Δ ℓ0 : iok_subst_ok σ Ξ Δ -> iok_subst_ok (up_tm_tm σ) (ℓ0 :: Ξ) (ℓ0 :: Δ).
Proof.
  move=> h [|i] ℓ /= h0.
  - move: h0. rewrite /elookup /=. move=>[<-]. econstructor; eauto with lat. done.
  - unfold funcomp. eapply iok_ren; eauto using iok_ren_shift.
Qed.

Lemma iok_subst Ξ ℓ a : IOk Ξ ℓ a -> forall σ Δ, iok_subst_ok σ Ξ Δ -> IOk Δ ℓ (subst_tm σ a).
Proof.
  induction 1; intros σ Δ hσ; simpl; try (econstructor; eauto using iok_subst_up with lat; fail).
  eapply iok_mono; eauto.
Qed.

Lemma iok_subst_id Ξ : iok_subst_ok var_tm Ξ Ξ.
Proof. move=> i ℓ h. econstructor; eauto with lat. Qed.

Lemma iok_subst_cons σ Ξ Δ ℓ0 a : IOk Δ ℓ0 a -> iok_subst_ok σ Ξ Δ -> iok_subst_ok (scons a σ) (ℓ0 :: Ξ) Δ.
Proof.
  move=> ha h [|i] ℓ /= h0.
  - move: h0. rewrite /elookup /=. by move=>[<-].
  - by apply h.
Qed.

#[local] Hint Resolve iok_subst_id iok_subst_cons : iok.

Lemma iok_par a b : a ⇒ b -> forall Ξ ℓ, IOk Ξ ℓ a -> IOk Ξ ℓ b.
Proof.
  induction 1; intros Ξ' ℓ' h; inv_iok; try (econstructor; eauto; fail).
  - eapply iok_subst; eauto with iok.
  - eauto.
  - eapply iok_subst; eauto with iok.
  - eapply iok_mono; eauto.
  - apply (iok_subst (ℓ :: ℓ :: Ξ') ℓ'). { eapply iok_mono; eauto. }
    apply iok_subst_cons; [econstructor; eauto with lat|]. apply iok_subst_cons; eauto with iok.
  - eauto.
Qed.

Lemma iok_pars a b : a ⇒* b -> forall Ξ ℓ, IOk Ξ ℓ a -> IOk Ξ ℓ b.
Proof. induction 1; eauto using iok_par. Qed.

(* ------------------------------------------------------------------ *)
(* IEq *)


Lemma iok_ieq Ξ ℓ0 a : IOk Ξ ℓ0 a -> forall ℓ, ℓ0 ⊆ ℓ -> IEq Ξ ℓ a a.
Proof.
  induction 1; intros ℓ' h; try (econstructor; eauto with lat; fail).
  - econstructor; eauto. destruct (sub_dec ℓ0 ℓ'); [apply GI_Dist|apply GI_InDist]; eauto with lat.
  - econstructor; eauto. destruct (sub_dec ℓ0 ℓ'); [apply GI_Dist|apply GI_InDist]; eauto with lat.
Qed.

Lemma iok_gieq Ξ ℓ0 ℓ a : IOk Ξ ℓ0 a -> GIEq Ξ ℓ ℓ0 a a.
Proof. move=> h. destruct (sub_dec ℓ0 ℓ); [apply GI_Dist|apply GI_InDist]; eauto using iok_ieq. Qed.

Lemma ieq_gieq Ξ ℓ0 ℓ a b : IEq Ξ ℓ a b -> GIEq Ξ ℓ ℓ0 a b.
Proof. move=> h. destruct (sub_dec ℓ0 ℓ); [apply GI_Dist|apply GI_InDist]; eauto. Qed.

Lemma ieq_ren Ξ ℓ a b : IEq Ξ ℓ a b -> forall ξ Δ, iok_ren_ok ξ Ξ Δ -> IEq Δ ℓ (ren_tm ξ a) (ren_tm ξ b).
Proof.
  move: Ξ ℓ a b.
  apply (IEq_ind' (fun Ξ ℓ a b _ => forall ξ Δ, iok_ren_ok ξ Ξ Δ -> IEq Δ ℓ (ren_tm ξ a) (ren_tm ξ b))
                  (fun Ξ ℓ ℓ0 a b _ => forall ξ Δ, iok_ren_ok ξ Ξ Δ -> GIEq Δ ℓ ℓ0 (ren_tm ξ a) (ren_tm ξ b)));
    intros; simpl; try (econstructor; eauto using iok_ren_up with lat; fail).
  destruct (H _ _ e) as (ℓ1 & h1 & h2). econstructor; eauto with lat.
Qed.

Lemma gieq_ren Ξ ℓ ℓ0 a b : GIEq Ξ ℓ ℓ0 a b -> forall ξ Δ, iok_ren_ok ξ Ξ Δ -> GIEq Δ ℓ ℓ0 (ren_tm ξ a) (ren_tm ξ b).
Proof. inversion 1; subst; intros; [apply GI_Dist|apply GI_InDist]; eauto using ieq_ren. Qed.

Definition gieq_subst_ok Ξ Δ ℓ σ τ := forall i ℓ0, elookup i Ξ ℓ0 -> GIEq Δ ℓ ℓ0 (σ i) (τ i).

Lemma gieq_subst_up Ξ Δ ℓ σ τ ℓ1 : gieq_subst_ok Ξ Δ ℓ σ τ -> gieq_subst_ok (ℓ1 :: Ξ) (ℓ1 :: Δ) ℓ (up_tm_tm σ) (up_tm_tm τ).
Proof.
  move=> h [|i] ℓ0 /= h0.
  - move: h0. rewrite /elookup /=. move=>[<-].
    destruct (sub_dec ℓ1 ℓ); [apply GI_Dist|apply GI_InDist]; auto. econstructor; eauto. done.
  - unfold funcomp. eapply gieq_ren; eauto using iok_ren_shift.
Qed.

Lemma ieq_subst Ξ ℓ a b : IEq Ξ ℓ a b -> forall σ τ Δ, gieq_subst_ok Ξ Δ ℓ σ τ -> IEq Δ ℓ (subst_tm σ a) (subst_tm τ b).
Proof.
  move: Ξ ℓ a b.
  apply (IEq_ind' (fun Ξ ℓ a b _ => forall σ τ Δ, gieq_subst_ok Ξ Δ ℓ σ τ -> IEq Δ ℓ (subst_tm σ a) (subst_tm τ b))
                  (fun Ξ ℓ ℓ0 a b _ => forall σ τ Δ, gieq_subst_ok Ξ Δ ℓ σ τ -> GIEq Δ ℓ ℓ0 (subst_tm σ a) (subst_tm τ b)));
    intros; simpl; try (econstructor; eauto using gieq_subst_up with lat; fail).
  specialize (H _ _ e). inversion H; subst; auto. tauto.
Qed.

Lemma gieq_subst_id Ξ ℓ : gieq_subst_ok Ξ Ξ ℓ var_tm var_tm.
Proof. move=> i ℓ0 h. destruct (sub_dec ℓ0 ℓ); [apply GI_Dist|apply GI_InDist]; auto. econstructor; eauto. Qed.

Lemma gieq_subst_cons Ξ Δ ℓ σ τ ℓ0 a b : GIEq Δ ℓ ℓ0 a b -> gieq_subst_ok Ξ Δ ℓ σ τ -> gieq_subst_ok (ℓ0 :: Ξ) Δ ℓ (scons a σ) (scons b τ).
Proof.
  move=> ha h [|i] ℓ1 /= h0.
  - move: h0. rewrite /elookup /=. by move=>[<-].
  - by apply h.
Qed.

#[local] Hint Resolve gieq_subst_id gieq_subst_cons ieq_gieq : ieq.

Lemma ieq_sym Ξ ℓ a b : IEq Ξ ℓ a b -> IEq Ξ ℓ b a.
Proof.
  move: Ξ ℓ a b.
  apply (IEq_ind' (fun Ξ ℓ a b _ => IEq Ξ ℓ b a) (fun Ξ ℓ ℓ0 a b _ => GIEq Ξ ℓ ℓ0 b a));
    intros; try (econstructor; eauto; fail).
Qed.

Lemma ieq_trans Ξ ℓ a b : IEq Ξ ℓ a b -> forall c, IEq Ξ ℓ b c -> IEq Ξ ℓ a c.
Proof.
  move: Ξ ℓ a b.
  apply (IEq_ind' (fun Ξ ℓ a b _ => forall c, IEq Ξ ℓ b c -> IEq Ξ ℓ a c)
                  (fun Ξ ℓ ℓ0 a b _ => forall c, GIEq Ξ ℓ ℓ0 b c -> GIEq Ξ ℓ ℓ0 a c)); intros.
  all: try (match goal with
       | h : IEq _ _ ?b ?c |- _ => is_var c; tryif is_var b then fail else (inversion h; subst; clear h)
       end; econstructor; eauto; fail).
  - match goal with h : GIEq _ _ _ _ _ |- _ => inversion h; subst end; [apply GI_Dist|]; eauto; tauto.
  - apply GI_InDist; auto.
Qed.

Ltac inv_ieq := repeat match goal with
  | h : IEq _ _ ?t _ |- _ => tryif is_var t then fail else (inversion h; clear h; subst) end.

Lemma ieq_sim a a' : a ⇒ a' -> forall Ξ ℓ b, IEq Ξ ℓ a b -> exists b', b ⇒ b' /\ IEq Ξ ℓ a' b'.
Proof.
  have hg : forall a a' Ξ ℓ ℓ0 b, (forall Ξ ℓ b, IEq Ξ ℓ a b -> exists b', b ⇒ b' /\ IEq Ξ ℓ a' b') ->
     GIEq Ξ ℓ ℓ0 a b -> exists b', b ⇒ b' /\ GIEq Ξ ℓ ℓ0 a' b'.
  { move=> ? ? ? ? ? bb ih h. inversion h; subst.
    - destruct (ih _ _ _ H0) as (b' & h1 & h2). exists b'. split; auto. by apply GI_Dist.
    - exists bb. split; auto using Par_refl. by apply GI_InDist. }
  induction 1; intros Ξ' ℓ' bx h; inv_ieq.
  all: try (repeat match goal with
                | ih : forall Ξ ℓ b, IEq Ξ ℓ ?x b -> _, h : IEq _ _ ?x _ |- _ =>
                    destruct (ih _ _ _ h) as (? & ? & ?); clear ih h
                | ih : forall Ξ ℓ b, IEq Ξ ℓ ?x b -> _, h : GIEq _ _ _ ?x _ |- _ =>
                    destruct (hg _ _ _ _ _ _ ih h) as (? & ? & ?); clear ih h
                end).
  all: try (eexists; split; [constructor; eauto|econstructor; eauto]; fail).
  - eexists; split; [apply P_AppAbs; eauto|]. eapply ieq_subst; eauto with ieq.
  - eexists; split; [constructor; eauto using Par_refl|]. econstructor.
  - eexists; split; [apply P_JRefl; eauto|]. eauto.
  - eexists; split; [apply P_LetPack; eauto|]. eapply ieq_subst; eauto 6 with ieq.
  - eexists; split; [apply P_IndZero; eauto|]. eauto.
  - eexists; split; [apply P_IndSuc; eauto|]. eapply ieq_subst; eauto.
    apply gieq_subst_cons; eauto with ieq. apply ieq_gieq. econstructor; eauto.
  - eexists; split; [apply P_SeqTT; eauto|]. eauto.
Qed.

Lemma ieq_sim_star a a' : a ⇒* a' -> forall Ξ ℓ b, IEq Ξ ℓ a b -> exists b', b ⇒* b' /\ IEq Ξ ℓ a' b'.
Proof.
  induction 1; intros Ξ ℓ b h.
  - exists b. split; auto using rtc_refl.
  - destruct (ieq_sim _ _ H _ _ _ h) as (b' & h1 & h2).
    destruct (IHrtc _ _ _ h2) as (b'' & h3 & h4).
    exists b''. split; eauto using rtc_l.
Qed.

Lemma ieq_down Ξ ℓ a b : IEq Ξ ℓ a b -> forall ℓ0, IOk Ξ ℓ0 a -> ℓ0 ⊆ ℓ -> IEq Ξ ℓ0 a b.
Proof.
  move: Ξ ℓ a b.
  apply (IEq_ind' (fun Ξ ℓ a b _ => forall ℓ0, IOk Ξ ℓ0 a -> ℓ0 ⊆ ℓ -> IEq Ξ ℓ0 a b)
                  (fun Ξ ℓ ℓ1 a b _ => forall ℓ0, IOk Ξ ℓ1 a -> ℓ0 ⊆ ℓ -> GIEq Ξ ℓ0 ℓ1 a b));
    intros; inv_iok; try (econstructor; eauto using iok_mono with lat; fail).
  - destruct (sub_dec ℓ0 ℓ1); [apply GI_Dist|apply GI_InDist]; eauto using iok_mono.
Qed.

(* ------------------------------------------------------------------ *)
(* iconv *)

Lemma iconv_sym Ξ ℓ a b : iconv Ξ ℓ a b -> iconv Ξ ℓ b a.
Proof. move=> [c0 [c1 [h1 [h2 h3]]]]. exists c1, c0. eauto using ieq_sym. Qed.

Lemma iconv_trans Ξ ℓ a b c : iconv Ξ ℓ a b -> iconv Ξ ℓ b c -> iconv Ξ ℓ a c.
Proof.
  move=> [a0 [b0 [h1 [h2 h3]]]] [b1 [c1 [h4 [h5 h6]]]].
  destruct (Par_confluent _ _ _ h2 h4) as (d & h7 & h8).
  destruct (ieq_sim_star _ _ h7 _ _ _ (ieq_sym _ _ _ _ h3)) as (a1 & h9 & h10).
  destruct (ieq_sim_star _ _ h8 _ _ _ h6) as (c2 & h11 & h12).
  exists a1, c2. repeat split; eauto using rtc_trans'.
  eapply ieq_trans; eauto using ieq_sym.
Qed.

Lemma iconv_pars Ξ ℓ a a' b : a ⇒* a' -> iconv Ξ ℓ a b -> iconv Ξ ℓ a' b.
Proof.
  move=> h [a0 [b0 [h1 [h2 h3]]]].
  destruct (Par_confluent _ _ _ h h1) as (d & h4 & h5).
  destruct (ieq_sim_star _ _ h5 _ _ _ h3) as (b1 & h6 & h7).
  exists d, b1. repeat split; eauto using rtc_trans'.
Qed.

Lemma iconv_pars_rev Ξ ℓ a a' b : a ⇒* a' -> iconv Ξ ℓ a' b -> iconv Ξ ℓ a b.
Proof. move=> h [a0 [b0 [h1 [h2 h3]]]]. exists a0, b0. repeat split; eauto using rtc_trans'. Qed.

Lemma iconv_refl Ξ ℓ0 ℓ a : IOk Ξ ℓ0 a -> ℓ0 ⊆ ℓ -> iconv Ξ ℓ a a.
Proof. move=> h1 h2. exists a, a. repeat split; auto using rtc_refl. eauto using iok_ieq. Qed.

Lemma iconv_pars_iff Ξ ℓ a a' b b' : a ⇒* a' -> b ⇒* b' -> (iconv Ξ ℓ a b <-> iconv Ξ ℓ a' b').
Proof.
  move=> h1 h2. split => h.
  - apply iconv_pars with (a := a); auto. apply iconv_sym. apply iconv_pars with (a := b); auto. by apply iconv_sym.
  - apply iconv_pars_rev with (a' := a'); auto. apply iconv_sym. apply iconv_pars_rev with (a' := b'); auto. by apply iconv_sym.
Qed.

(* ------------------------------------------------------------------ *)
(* Logical relation *)

Lemma pred_ext (P Q : tm -> Prop) : (forall a, P a <-> Q a) -> P = Q.
Proof. move=> h. apply functional_extensionality => a. apply propositional_extensionality. apply h. Qed.

Definition ProdSpace ℓ0 (PA : tm -> Prop) (PF : tm -> (tm -> Prop) -> Prop) (b : tm) : Prop :=
  forall a PB, IOk nil ℓ0 a -> PA a -> PF a PB -> PB (tApp b ℓ0 a).

Definition SumSpace ℓ0 (PA : tm -> Prop) (PF : tm -> (tm -> Prop) -> Prop) (t : tm) : Prop :=
  exists a b, t ⇒* tPack ℓ0 a b /\ IOk nil ℓ0 a /\ PA a /\ exists PB, PF a PB /\ PB b.

Definition EqSpace ℓ0 a b (p : tm) : Prop := p ⇒* tRefl /\ iconv nil ℓ0 a b.

Inductive is_nat : tm -> Prop :=
| N_Zero a : a ⇒* tZero -> is_nat a
| N_Suc a b : a ⇒* tSuc b -> is_nat b -> is_nat a.

Definition is_unit a := a ⇒* tTT.

Inductive InterpExt (n : nat) (I : nat -> tm -> (tm -> Prop) -> Prop) : tm -> (tm -> Prop) -> Prop :=
| IE_Void : InterpExt n I tVoid (fun _ => False)
| IE_Nat : InterpExt n I tNat is_nat
| IE_Unit : InterpExt n I tUnit is_unit
| IE_Univ m : m < n -> InterpExt n I (tUniv m) (fun A => exists PA, I m A PA)
| IE_Pi ℓ0 A B PA PF :
  InterpExt n I A PA ->
  (forall a, IOk nil ℓ0 a -> PA a -> exists PB, PF a PB) ->
  (forall a PB, PF a PB -> InterpExt n I (subst_tm (scons a var_tm) B) PB) ->
  InterpExt n I (tPi ℓ0 A B) (ProdSpace ℓ0 PA PF)
| IE_Sig ℓ0 A B PA PF :
  InterpExt n I A PA ->
  (forall a, IOk nil ℓ0 a -> PA a -> exists PB, PF a PB) ->
  (forall a PB, PF a PB -> InterpExt n I (subst_tm (scons a var_tm) B) PB) ->
  InterpExt n I (tSig ℓ0 A B) (SumSpace ℓ0 PA PF)
| IE_Eq ℓ0 a b : IOk nil ℓ0 a -> IOk nil ℓ0 b -> InterpExt n I (tEq ℓ0 a b) (EqSpace ℓ0 a b)
| IE_Step A B PA : A ⇒ B -> InterpExt n I B PA -> InterpExt n I A PA.

Fixpoint IU (n : nat) : nat -> tm -> (tm -> Prop) -> Prop :=
  match n with
  | 0 => fun _ _ _ => False
  | S n => fun m A PA => if Nat.eqb m n then InterpExt n (IU n) A PA else IU n m A PA
  end.

Definition InterpUnivN n := InterpExt n (IU n).

Lemma IU_spec n m : m < n -> IU n m = InterpUnivN m.
Proof.
  elim: n => [|n ih] h. lia.
  simpl. destruct (Nat.eqb_spec m n).
  - subst. reflexivity.
  - have h' : m < n by lia. rewrite (ih h'). reflexivity.
Qed.

Lemma InterpUnivN_Univ n m : m < n -> InterpUnivN n (tUniv m) (fun A => exists PA, InterpUnivN m A PA).
Proof. move=> h. have := IE_Univ n (IU n) m h. by rewrite IU_spec. Qed.

Lemma EqSpace_pars ℓ0 a b a' b' : a ⇒* a' -> b ⇒* b' -> EqSpace ℓ0 a b = EqSpace ℓ0 a' b'.
Proof.
  move=> h1 h2. apply pred_ext => p. rewrite /EqSpace. rewrite (iconv_pars_iff _ _ _ _ _ _ h1 h2). tauto.
Qed.

(* Inversion lemmas *)

Lemma InterpExt_const_inv n I A P : InterpExt n I A P ->
  (A = tVoid -> P = (fun _ => False)) /\ (A = tNat -> P = is_nat) /\ (A = tUnit -> P = is_unit) /\
  (forall m, A = tUniv m -> m < n /\ P = (fun A => exists PA, I m A PA)).
Proof.
  induction 1; repeat split; intros; try discriminate; auto;
    try (match goal with h : tUniv _ = tUniv _ |- _ => injection h; intros; subst; auto end);
    subst; inversion H; subst; apply IHInterpExt; auto.
Qed.

Lemma InterpExt_Void_inv n I P : InterpExt n I tVoid P -> P = (fun _ => False).
Proof. move=> h. apply (InterpExt_const_inv _ _ _ _ h). done. Qed.
Lemma InterpExt_Nat_inv n I P : InterpExt n I tNat P -> P = is_nat.
Proof. move=> h. apply (InterpExt_const_inv _ _ _ _ h). done. Qed.
Lemma InterpExt_Unit_inv n I P : InterpExt n I tUnit P -> P = is_unit.
Proof. move=> h. apply (InterpExt_const_inv _ _ _ _ h). done. Qed.
Lemma InterpExt_Univ_inv n I m P : InterpExt n I (tUniv m) P -> m < n /\ P = (fun A => exists PA, I m A PA).
Proof. move=> h. by apply (InterpExt_const_inv _ _ _ _ h). Qed.

Lemma InterpUnivN_Univ_inv n m P : InterpUnivN n (tUniv m) P -> m < n /\ P = (fun A => exists PA, InterpUnivN m A PA).
Proof. move=> h0. destruct (InterpExt_Univ_inv _ _ _ _ h0) as [h e]. subst. split; auto. by rewrite IU_spec. Qed.

Lemma InterpExt_Pi_inv n I ℓ0 A B P : InterpExt n I (tPi ℓ0 A B) P ->
  exists PA PF, InterpExt n I A PA /\ (forall a, IOk nil ℓ0 a -> PA a -> exists PB, PF a PB) /\
  (forall a PB, PF a PB -> InterpExt n I (subst_tm (scons a var_tm) B) PB) /\ P = ProdSpace ℓ0 PA PF.
Proof.
  move E : (tPi ℓ0 A B) => X h. revert A B E. induction h; intros; try discriminate.
  - injection E; intros; subst. exists PA, PF. auto.
  - subst. inversion H; subst. destruct (IHh _ _ eq_refl) as (PA0 & PF0 & h1 & h2 & h3 & ->).
    exists PA0, PF0. repeat split; auto. eapply IE_Step; eauto.
    move=> a PB hPF. eapply IE_Step; [|eauto]. apply Par_morphing; auto with par.
Qed.

Lemma InterpExt_Sig_inv n I ℓ0 A B P : InterpExt n I (tSig ℓ0 A B) P ->
  exists PA PF, InterpExt n I A PA /\ (forall a, IOk nil ℓ0 a -> PA a -> exists PB, PF a PB) /\
  (forall a PB, PF a PB -> InterpExt n I (subst_tm (scons a var_tm) B) PB) /\ P = SumSpace ℓ0 PA PF.
Proof.
  move E : (tSig ℓ0 A B) => X h. revert A B E. induction h; intros; try discriminate.
  - injection E; intros; subst. exists PA, PF. auto.
  - subst. inversion H; subst. destruct (IHh _ _ eq_refl) as (PA0 & PF0 & h1 & h2 & h3 & ->).
    exists PA0, PF0. repeat split; auto. eapply IE_Step; eauto.
    move=> a PB hPF. eapply IE_Step; [|eauto]. apply Par_morphing; auto with par.
Qed.

Lemma InterpExt_Eq_inv n I ℓ0 a b P : InterpExt n I (tEq ℓ0 a b) P -> P = EqSpace ℓ0 a b.
Proof.
  move E : (tEq ℓ0 a b) => X h. revert a b E. induction h; intros; try discriminate.
  - injection E; intros; subst. auto.
  - subst. inversion H; subst. rewrite (IHh _ _ eq_refl).
    symmetry. apply EqSpace_pars; auto using rtc_one.
Qed.

(* Preservation *)

Lemma InterpExt_preservation n I A P : InterpExt n I A P -> forall B, A ⇒ B -> InterpExt n I B P.
Proof.
  induction 1; intros C hC.
  - inversion hC; subst. constructor.
  - inversion hC; subst. constructor.
  - inversion hC; subst. constructor.
  - inversion hC; subst. constructor; auto.
  - inversion hC; subst. apply IE_Pi; auto.
    move=> a PB hPF. apply (H2 a PB hPF). apply Par_morphing; auto with par.
  - inversion hC; subst. apply IE_Sig; auto.
    move=> a PB hPF. apply (H2 a PB hPF). apply Par_morphing; auto with par.
  - inversion hC; subst. rewrite (EqSpace_pars ℓ0 a b a1 b1); auto using rtc_one.
    apply IE_Eq; eauto using iok_par.
  - destruct (Par_diamond _ _ _ H hC) as (D & h1 & h2).
    eapply IE_Step; eauto.
Qed.

Lemma InterpExt_pars n I A B P : InterpExt n I A P -> A ⇒* B -> InterpExt n I B P.
Proof. move=> h h1. induction h1; eauto using InterpExt_preservation. Qed.

Lemma InterpExt_pars_back n I A B P : A ⇒* B -> InterpExt n I B P -> InterpExt n I A P.
Proof. induction 1; eauto using IE_Step. Qed.

(* Backward closure *)

Lemma InterpUnivN_back n A P : InterpUnivN n A P -> forall a b, a ⇒ b -> P b -> P a.
Proof.
  rewrite /InterpUnivN. induction 1; intros x y hxy hy.
  - done.
  - inversion hy; subst. apply N_Zero; eauto using rtc_l. eapply N_Suc; eauto using rtc_l.
  - rewrite /is_unit in hy *. eauto using rtc_l.
  - destruct hy as [PA hPA]. exists PA. rewrite IU_spec // in hPA *. eapply IE_Step; eauto.
  - move=> a PB h1 h2 h3. apply (H2 a PB h3 _ (tApp y ℓ0 a)). constructor; auto using Par_refl. apply hy; auto.
  - destruct hy as (a & b & h1 & h2). exists a, b. split; eauto using rtc_l.
  - destruct hy as [h1 h2]. split; eauto using rtc_l.
  - eauto.
Qed.

Lemma InterpUnivN_back_star n A P : InterpUnivN n A P -> forall a b, a ⇒* b -> P b -> P a.
Proof. move=> h a b h1. induction h1; auto. move=> hz. eapply InterpUnivN_back; eauto. Qed.

(* Cumulativity *)

Lemma InterpUnivN_cumulative n A P : InterpUnivN n A P -> forall m, n <= m -> InterpUnivN m A P.
Proof.
  rewrite /InterpUnivN. induction 1; intros k hk.
  - constructor.
  - constructor.
  - constructor.
  - rewrite IU_spec //. apply InterpUnivN_Univ. lia.
  - apply IE_Pi; eauto.
  - apply IE_Sig; eauto.
  - apply IE_Eq; auto.
  - eapply IE_Step; eauto.
Qed.

(* Generic coherence *)

Section Coherence.
Context (R : tm -> tm -> Prop).
Context (R_step : forall A A' B, A ⇒ A' -> R A B -> R A' B).
Context (R_const : forall A B, R A B -> (A = tVoid \/ A = tNat \/ A = tUnit \/ exists n, A = tUniv n) -> B ⇒* A).
Context (R_pi : forall ℓ0 A B C, R (tPi ℓ0 A B) C -> exists A' B', C ⇒* tPi ℓ0 A' B' /\ R A A' /\
  forall a, IOk nil ℓ0 a -> R (subst_tm (scons a var_tm) B) (subst_tm (scons a var_tm) B')).
Context (R_sig : forall ℓ0 A B C, R (tSig ℓ0 A B) C -> exists A' B', C ⇒* tSig ℓ0 A' B' /\ R A A' /\
  forall a, IOk nil ℓ0 a -> R (subst_tm (scons a var_tm) B) (subst_tm (scons a var_tm) B')).
Context (R_eq : forall ℓ0 a b C, R (tEq ℓ0 a b) C -> IOk nil ℓ0 a -> IOk nil ℓ0 b ->
  exists a' b', C ⇒* tEq ℓ0 a' b' /\ iconv nil ℓ0 a a' /\ iconv nil ℓ0 b b').

Lemma coherence_gen n A PA : InterpUnivN n A PA -> forall m B PB, InterpUnivN m B PB -> R A B -> PA = PB.
Proof.
  rewrite {1}/InterpUnivN. induction 1; intros k X PX hX hR.
  - have h := R_const _ _ hR ltac:(tauto). have := InterpExt_pars _ _ _ _ _ hX h.
    move=> h0. by rewrite (InterpExt_Void_inv _ _ _ h0).
  - have h := R_const _ _ hR ltac:(tauto). have := InterpExt_pars _ _ _ _ _ hX h.
    move=> h0. by rewrite (InterpExt_Nat_inv _ _ _ h0).
  - have h := R_const _ _ hR ltac:(tauto). have := InterpExt_pars _ _ _ _ _ hX h.
    move=> h0. by rewrite (InterpExt_Unit_inv _ _ _ h0).
  - have h := R_const _ _ hR ltac:(right; right; right; eauto). have := InterpExt_pars _ _ _ _ _ hX h.
    move=> h0. destruct (InterpUnivN_Univ_inv _ _ _ h0) as [h1 e]. subst. by rewrite IU_spec.
  - destruct (R_pi _ _ _ _ hR) as (A' & B' & h1 & h2 & h3).
    have := InterpExt_pars _ _ _ _ _ hX h1.
    move=> h0. destruct (InterpExt_Pi_inv _ _ _ _ _ _ h0) as [PA' [PF' [h4 [h5 [h6 e]]]]]. subst.
    have ? : PA = PA' by eauto. subst PA'.
    have key : forall a PB PB', IOk nil ℓ0 a -> PA a -> PF a PB -> PF' a PB' -> PB = PB'.
    { move=> a PB PB' ha hPA hPF hPF'. apply (H2 a PB hPF k _ PB' (h6 a PB' hPF') (h3 a ha)). }
    apply pred_ext => b. rewrite /ProdSpace. split.
    + move=> hb a PB' ha hPA hPF'. destruct (H0 a ha hPA) as [PB hPF].
      have ? : PB = PB' by eauto. subst. apply hb; auto.
    + move=> hb a PB ha hPA hPF. destruct (h5 a ha hPA) as [PB' hPF'].
      have ? : PB = PB' by eauto. subst. apply hb; auto.
  - destruct (R_sig _ _ _ _ hR) as (A' & B' & h1 & h2 & h3).
    have := InterpExt_pars _ _ _ _ _ hX h1.
    move=> h0. destruct (InterpExt_Sig_inv _ _ _ _ _ _ h0) as [PA' [PF' [h4 [h5 [h6 e]]]]]. subst.
    have ? : PA = PA' by eauto. subst PA'.
    have key : forall a PB PB', IOk nil ℓ0 a -> PA a -> PF a PB -> PF' a PB' -> PB = PB'.
    { move=> a PB PB' ha hPA hPF hPF'. apply (H2 a PB hPF k _ PB' (h6 a PB' hPF') (h3 a ha)). }
    apply pred_ext => t. rewrite /SumSpace. split.
    + move=> [a [b [r [ha [hPA [PB [hPF hPB]]]]]]]. destruct (h5 a ha hPA) as [PB' hPF'].
      have ? : PB = PB' by eauto. subst. exists a, b. repeat split; eauto.
    + move=> [a [b [r [ha [hPA [PB' [hPF' hPB]]]]]]]. destruct (H0 a ha hPA) as [PB hPF].
      have ? : PB = PB' by eauto. subst. exists a, b. repeat split; eauto.
  - destruct (R_eq _ _ _ _ hR H H0) as (a' & b' & h1 & h2 & h3).
    have := InterpExt_pars _ _ _ _ _ hX h1.
    move=> h0. rewrite (InterpExt_Eq_inv _ _ _ _ _ _ h0).
    apply pred_ext => p. rewrite /EqSpace. split; move=> [r h]; split; auto.
    + apply iconv_trans with (b := b); auto. apply iconv_trans with (b := a); auto. by apply iconv_sym.
    + apply iconv_trans with (b := a'); auto. apply iconv_trans with (b := b'); auto. by apply iconv_sym.
  - eauto.
Qed.
End Coherence.

Definition joinable A B := exists C, A ⇒* C /\ B ⇒* C.

Lemma InterpUnivN_join n m A B PA PB : InterpUnivN n A PA -> InterpUnivN m B PB -> joinable A B -> PA = PB.
Proof.
  move=> h1 h2 h3. eapply (coherence_gen joinable); eauto.
  - move=> X X' Y h [C [h4 h5]]. destruct (Par_confluent _ _ _ (rtc_one _ _ _ h) h4) as (D & h6 & h7).
    exists D. split; eauto using rtc_trans'.
  - move=> X Y [C [h4 h5]] hc. have ? := Pars_const_inv _ _ h4 ltac:(tauto). by subst.
  - move=> ℓ0 X Y Z [C [h4 h5]]. destruct (Pars_Pi_inv _ _ _ _ h4) as (A' & B' & -> & h6 & h7).
    exists A', B'. repeat split; auto. exists A'. split; auto using rtc_refl.
    move=> a ha. exists (subst_tm (scons a var_tm) B'). split; auto using Pars_subst, rtc_refl.
  - move=> ℓ0 X Y Z [C [h4 h5]]. destruct (Pars_Sig_inv _ _ _ _ h4) as (A' & B' & -> & h6 & h7).
    exists A', B'. repeat split; auto. exists A'. split; auto using rtc_refl.
    move=> a ha. exists (subst_tm (scons a var_tm) B'). split; auto using Pars_subst, rtc_refl.
  - move=> ℓ0 a b Z [C [h4 h5]] ha hb. destruct (Pars_Eq_inv _ _ _ _ h4) as (a' & b' & -> & h6 & h7).
    exists a', b'. repeat split; auto.
    + apply iconv_pars_rev with (a' := a'); auto. eapply iconv_refl; eauto using iok_pars, sub_refl.
    + apply iconv_pars_rev with (a' := b'); auto. eapply iconv_refl; eauto using iok_pars, sub_refl.
Qed.

Lemma InterpUnivN_deterministic n m A PA PB : InterpUnivN n A PA -> InterpUnivN m A PB -> PA = PB.
Proof. move=> h1 h2. eapply InterpUnivN_join; eauto. exists A. split; apply rtc_refl. Qed.

Lemma InterpUnivN_pars_eq n m A B PA PB : InterpUnivN n A PA -> InterpUnivN m B PB -> A ⇒* B -> PA = PB.
Proof. move=> h1 h2 h3. eapply InterpUnivN_join; eauto. exists B. split; auto using rtc_refl. Qed.

Lemma InterpUnivN_coherent n m ℓ A B PA PB : InterpUnivN n A PA -> InterpUnivN m B PB -> iconv nil ℓ A B -> PA = PB.
Proof.
  move=> h1 h2 h3. eapply (coherence_gen (iconv nil ℓ)); eauto.
  - move=> X X' Y h h'. eapply iconv_pars; eauto using rtc_one.
  - move=> X Y [c0 [c1 [h4 [h5 h6]]]] hc. have ? := Pars_const_inv _ _ h4 ltac:(tauto). subst.
    destruct hc as [|[|[|[k]]]]; subst; inversion h6; subst; auto.
  - move=> ℓ0 X Y Z [c0 [c1 [h4 [h5 h6]]]]. destruct (Pars_Pi_inv _ _ _ _ h4) as (A0 & B0 & -> & h7 & h8).
    inversion h6; subst. do 2 eexists. split; [eassumption|]. split.
    + do 2 eexists. split; [eassumption|]. split; [apply rtc_refl|eassumption].
    + move=> a ha. do 2 eexists. split; [apply Pars_subst; eassumption|]. split; [apply rtc_refl|].
      eapply ieq_subst; [eassumption|]. apply gieq_subst_cons; auto using iok_gieq, gieq_subst_id.
  - move=> ℓ0 X Y Z [c0 [c1 [h4 [h5 h6]]]]. destruct (Pars_Sig_inv _ _ _ _ h4) as (A0 & B0 & -> & h7 & h8).
    inversion h6; subst. do 2 eexists. split; [eassumption|]. split.
    + do 2 eexists. split; [eassumption|]. split; [apply rtc_refl|eassumption].
    + move=> a ha. do 2 eexists. split; [apply Pars_subst; eassumption|]. split; [apply rtc_refl|].
      eapply ieq_subst; [eassumption|]. apply gieq_subst_cons; auto using iok_gieq, gieq_subst_id.
  - move=> ℓ0 a b Z [c0 [c1 [h4 [h5 h6]]]] ha hb. destruct (Pars_Eq_inv _ _ _ _ h4) as (a0 & b0 & -> & h7 & h8).
    inversion h6; subst. do 2 eexists. split; [eassumption|]. split.
    + do 2 eexists. split; [exact h7|]. split; [apply rtc_refl|]. eapply ieq_down; [eassumption| |eassumption]. eauto using iok_pars.
    + do 2 eexists. split; [exact h8|]. split; [apply rtc_refl|]. eapply ieq_down; [eassumption| |eassumption]. eauto using iok_pars.
Qed.

(* ------------------------------------------------------------------ *)
(* Semantic typing *)

Definition ρ_ok Γ ρ := forall i ℓ A, lookup i Γ ℓ A ->
  IOk nil ℓ (ρ i) /\ exists m PA, InterpUnivN m (subst_tm ρ A) PA /\ PA (ρ i).

Definition SemWt Γ (ℓ : T) a A := forall ρ, ρ_ok Γ ρ ->
  exists m PA, InterpUnivN m (subst_tm ρ A) PA /\ PA (subst_tm ρ a).

Lemma IU_cast n A B P : InterpUnivN n A P -> A = B -> InterpUnivN n B P.
Proof. by move=> h <-. Qed.

Lemma P_cast (P : tm -> Prop) a b : P a -> a = b -> P b.
Proof. by move=> h <-. Qed.

Lemma lookup_elookup i Γ ℓ A : lookup i Γ ℓ A -> elookup i (c2e Γ) ℓ.
Proof. induction 1; rewrite /elookup //=. Qed.

Lemma elookup_lookup Γ : forall i ℓ, elookup i (c2e Γ) ℓ -> exists A, lookup i Γ ℓ A.
Proof.
  induction Γ as [|[ℓ1 A1] Γ ih]; move=> [|i] ℓ; rewrite /elookup //=.
  - move=> [<-]. eexists. constructor.
  - move=> h. destruct (ih i ℓ h) as [A hA]. eexists. constructor. eauto.
Qed.

Lemma ρ_ok_iok Γ ρ : ρ_ok Γ ρ -> iok_subst_ok ρ (c2e Γ) nil.
Proof. move=> h i ℓ hi. destruct (elookup_lookup _ _ _ hi) as [A hA]. by apply (h _ _ _ hA). Qed.

Lemma ρ_ok_gieq Γ ρ ℓ : ρ_ok Γ ρ -> gieq_subst_ok (c2e Γ) nil ℓ ρ ρ.
Proof. move=> h i ℓ0 hi. apply iok_gieq. by apply (ρ_ok_iok _ _ h). Qed.

Lemma ρ_ok_cons Γ ρ ℓ A a m PA : ρ_ok Γ ρ -> IOk nil ℓ a -> InterpUnivN m (subst_tm ρ A) PA -> PA a ->
  ρ_ok ((ℓ, A) :: Γ) (scons a ρ).
Proof.
  move=> hρ ha hA hPA i ℓ0 B h. inversion h; subst.
  - split; auto. exists m, PA. split; auto. eapply IU_cast; eauto. ssolve.
  - match goal with h' : lookup _ Γ _ _ |- _ => destruct (hρ _ _ _ h') as [h1 [m1 [PA1 [h2 h3]]]] end. split; auto.
    exists m1, PA1. split; auto. eapply IU_cast; eauto. ssolve.
Qed.

Lemma ρ_ok_nil : ρ_ok nil var_tm.
Proof. move=> i ℓ A h. inversion h. Qed.

Lemma wt_iok Γ ℓ a A : Γ ⊢ a ; ℓ ∈ A -> IOk (c2e Γ) ℓ a.
Proof. induction 1; simpl in *; try (econstructor; eauto using lookup_elookup; fail); eauto. Qed.

Lemma wt_iok_subst Γ ℓ a A ρ : Γ ⊢ a ; ℓ ∈ A -> ρ_ok Γ ρ -> IOk nil ℓ (subst_tm ρ a).
Proof. move=> h hρ. eapply iok_subst; eauto using wt_iok, ρ_ok_iok. Qed.

Lemma SemWt_univ Γ ℓ A i ρ : SemWt Γ ℓ A (tUniv i) -> ρ_ok Γ ρ -> exists PA, InterpUnivN i (subst_tm ρ A) PA.
Proof.
  move=> h hρ. destruct (h ρ hρ) as (m & PU & h1 & h2). simpl in h1.
  destruct (InterpUnivN_Univ_inv _ _ _ h1) as [_ ->]. done.
Qed.

Lemma conv_subst Γ A B ρ : conv (c2e Γ) A B -> ρ_ok Γ ρ -> exists ℓ, iconv nil ℓ (subst_tm ρ A) (subst_tm ρ B).
Proof.
  move=> [ℓ [c0 [c1 [h1 [h2 h3]]]]] hρ. exists ℓ, (subst_tm ρ c0), (subst_tm ρ c1).
  repeat split; auto using Pars_subst. eapply ieq_subst; eauto using ρ_ok_gieq.
Qed.

Lemma InterpUnivN_Nat n : InterpUnivN n tNat is_nat.
Proof. apply IE_Nat. Qed.
Lemma InterpUnivN_Unit n : InterpUnivN n tUnit is_unit.
Proof. apply IE_Unit. Qed.

Lemma fundamental Γ ℓ a A : Γ ⊢ a ; ℓ ∈ A -> SemWt Γ ℓ a A.
Proof.
  induction 1; intros ρ hρ.
  (* T_Var *)
  - destruct (hρ _ _ _ H0) as [_ h]. exact h.
  (* T_Pi *)
  - destruct (SemWt_univ _ _ _ _ _ IHWt1 hρ) as [PA hPA].
    exists (S (max i j)), (fun A => exists PA, InterpUnivN (max i j) A PA). split.
    { apply InterpUnivN_Univ. lia. }
    exists (ProdSpace ℓ0 PA (fun a PB => InterpUnivN (max i j) (subst_tm (scons a var_tm) (subst_tm (up_tm_tm ρ) B)) PB)).
    simpl. apply IE_Pi.
    + apply (InterpUnivN_cumulative _ _ _ hPA). lia.
    + move=> a ha hPAa. have hρ' := ρ_ok_cons _ _ _ _ _ _ _ hρ ha hPA hPAa.
      destruct (SemWt_univ _ _ _ _ _ IHWt2 hρ') as [PB hPB]. exists PB.
      eapply IU_cast. apply (InterpUnivN_cumulative _ _ _ hPB). lia. ssolve.
    + auto.
  (* T_Abs *)
  - destruct (SemWt_univ _ _ _ _ _ IHWt1 hρ) as [P hP]. simpl in hP.
    destruct (InterpExt_Pi_inv _ _ _ _ _ _ hP) as (PA & PF & hA & htot & hF & ->).
    exists i, (ProdSpace ℓ0 PA PF). split; auto.
    simpl. move=> x PB hx hPAx hPF.
    have hρ' := ρ_ok_cons _ _ _ _ _ _ _ hρ hx hA hPAx.
    destruct (IHWt2 _ hρ') as (m & PB' & hB' & ha').
    have hB := hF x PB hPF.
    have ? : PB = PB'. { eapply InterpUnivN_deterministic; eauto. eapply IU_cast; eauto. ssolve. }
    subst PB'.
    apply (InterpUnivN_back _ _ _ hB _ (subst_tm (scons x var_tm) (subst_tm (up_tm_tm ρ) a))).
    + apply P_AppAbs; auto using Par_refl.
    + eapply P_cast; eauto. ssolve.
  (* T_App *)
  - destruct (IHWt1 ρ hρ) as (m & P & hP & hPa). simpl in hP.
    destruct (InterpExt_Pi_inv _ _ _ _ _ _ hP) as (PA & PF & hA & htot & hF & ->).
    destruct (IHWt2 ρ hρ) as (m' & PA' & hA' & hPb).
    have ? : PA' = PA by eauto using InterpUnivN_deterministic. subst PA'.
    have hbok := wt_iok_subst _ _ _ _ _ H0 hρ.
    destruct (htot _ hbok hPb) as [PB hPB].
    exists m, PB. split.
    + eapply IU_cast. apply hF. eauto. ssolve.
    + simpl. apply hPa; auto.
  (* T_Conv *)
  - destruct (IHWt1 ρ hρ) as (m & PA & hA & hPa).
    destruct (SemWt_univ _ _ _ _ _ IHWt2 hρ) as [PB hPB].
    destruct (conv_subst _ _ _ _ H1 hρ) as [ℓ' hc].
    have ? : PA = PB by eapply InterpUnivN_coherent; eauto. subst.
    exists i, PB. split; auto.
  (* T_Zero *)
  - exists 0, is_nat. split. apply InterpUnivN_Nat. apply N_Zero. apply rtc_refl.
  (* T_Suc *)
  - destruct (IHWt ρ hρ) as (m & P & hP & hPa). simpl in hP.
    have ? := InterpExt_Nat_inv _ _ _ hP. subst.
    exists m, is_nat. split; auto. simpl. eapply N_Suc; eauto. apply rtc_refl.
  (* T_Ind *)
  - rename H into hsub, H0 into hA, H1 into ha, H2 into hb, H3 into hc.
    have haok := wt_iok_subst _ _ _ _ _ ha hρ.
    have hbok : IOk (ℓ0 :: ℓ0 :: nil) ℓ0 (subst_tm (up_tm_tm (up_tm_tm ρ)) b).
    { have := wt_iok _ _ _ _ hb. simpl. move=> h. eapply iok_subst; eauto.
      do 2 apply iok_subst_up. eauto using ρ_ok_iok. }
    have hcok := wt_iok_subst _ _ _ _ _ hc hρ.
    destruct (IHWt4 ρ hρ) as (mc & Pc & hPc & hcc). simpl in hPc.
    have ? := InterpExt_Nat_inv _ _ _ hPc. subst.
    have hAc : forall c', is_nat c' -> IOk nil ℓ0 c' -> exists PA, InterpUnivN i (subst_tm (scons c' ρ) A) PA.
    { move=> c' h1 h2. eapply SemWt_univ; eauto. eapply ρ_ok_cons; [exact hρ|exact h2|apply (InterpUnivN_Nat 0)|exact h1]. }
    have claim : forall c', is_nat c' -> IOk nil ℓ0 c' -> exists PA, InterpUnivN i (subst_tm (scons c' ρ) A) PA /\
      PA (tInd ℓ0 (subst_tm ρ a) (subst_tm (up_tm_tm (up_tm_tm ρ)) b) c').
    { induction 1 as [c' hz | c' c'' hs hn IH]; intros hok.
      - destruct (hAc c' (N_Zero _ hz) hok) as [PA hPA]. exists PA. split; auto.
        destruct (IHWt2 ρ hρ) as (m & PA' & hA' & hPa').
        have ? : PA = PA'.
        { eapply InterpUnivN_pars_eq; [exact hPA| |apply Pars_scons; exact hz].
          eapply IU_cast; [exact hA'|ssolve]. }
        subst PA'.
        eapply InterpUnivN_back_star; eauto.
        eapply rtc_r'. apply Pars_Ind. apply hz. apply P_IndZero. apply Par_refl.
      - have hok'' : IOk nil ℓ0 c''. { have := iok_pars _ _ hs _ _ hok. move=> h. by inversion h. }
        destruct (IH hok'') as [PA'' [hA'' hPA'']].
        destruct (hAc c' (N_Suc _ _ hs hn) hok) as [PA hPA]. exists PA. split; auto.
        have hρ1 := ρ_ok_cons _ _ _ tNat _ _ _ hρ hok'' (InterpUnivN_Nat 0) hn.
        have hindok : IOk nil ℓ0 (tInd ℓ0 (subst_tm ρ a) (subst_tm (up_tm_tm (up_tm_tm ρ)) b) c'').
        { econstructor; eauto using sub_refl. }
        have hρ2 := ρ_ok_cons _ _ _ _ _ _ _ hρ1 hindok hA'' hPA''.
        destruct (IHWt3 _ hρ2) as (mb & PB & hB & hPb).
        have ? : PA = PB.
        { eapply InterpUnivN_pars_eq; [exact hPA| |apply Pars_scons; exact hs].
          eapply IU_cast; [exact hB|ssolve]. }
        subst PB.
        eapply InterpUnivN_back_star; eauto.
        eapply rtc_r'. apply Pars_Ind. apply hs.
        apply (P_IndSuc' ℓ0 _ (subst_tm ρ a) _ (subst_tm (up_tm_tm (up_tm_tm ρ)) b) _ c''); [ssolve|apply Par_refl|apply Par_refl|apply Par_refl]. }
    destruct (claim _ hcc hcok) as [PA [hPA hPind]].
    exists i, PA. split.
    + eapply IU_cast; eauto. ssolve.
    + simpl. auto.
  (* T_Nat *)
  - exists (S i), (fun A => exists PA, InterpUnivN i A PA). split. apply InterpUnivN_Univ. lia.
    exists is_nat. apply InterpUnivN_Nat.
  (* T_Univ *)
  - exists (S (S i)), (fun A => exists PA, InterpUnivN (S i) A PA). split. apply InterpUnivN_Univ. lia.
    eexists. apply InterpUnivN_Univ. lia.
  (* T_Void *)
  - exists (S i), (fun A => exists PA, InterpUnivN i A PA). split. apply InterpUnivN_Univ. lia.
    eexists. apply IE_Void.
  (* T_Absurd *)
  - destruct (IHWt1 ρ hρ) as (m & P & hP & hPa). simpl in hP.
    have ? := InterpExt_Void_inv _ _ _ hP. subst. done.
  (* T_Refl *)
  - have hok := wt_iok_subst _ _ _ _ _ H hρ.
    exists 0, (EqSpace ℓ0 (subst_tm ρ a) (subst_tm ρ a)). split.
    + simpl. apply IE_Eq; auto.
    + split. apply rtc_refl. eapply iconv_refl; eauto using sub_refl.
  (* T_Eq *)
  - exists (S i), (fun A => exists PA, InterpUnivN i A PA). split. apply InterpUnivN_Univ. lia.
    eexists. simpl. apply IE_Eq; eauto using wt_iok_subst.
  (* T_J *)
  - rename H into h1, H0 into h2, H1 into ha, H2 into hb, H3 into hA, H4 into hp, H5 into hC, H6 into ht.
    destruct (IHWt4 ρ hρ) as (mp & P & hP & hPp). simpl in hP.
    have ? := InterpExt_Eq_inv _ _ _ _ _ _ hP. subst.
    destruct hPp as [hpr hab].
    have haok : IOk nil ℓ0 (subst_tm ρ a). { eapply iok_mono; eauto using wt_iok_subst. }
    have hbok' : IOk nil ℓ1 (subst_tm ρ b) by eauto using wt_iok_subst.
    have hbok : IOk nil ℓ0 (subst_tm ρ b). { eapply iok_mono; eauto. }
    have hpok : IOk nil ℓp (subst_tm ρ p) by eauto using wt_iok_subst.
    destruct (IHWt2 ρ hρ) as (mb & PAb & hAb & hPb).
    have hρ1 := ρ_ok_cons _ _ _ _ _ _ _ hρ hbok' hAb hPb.
    have hEq : InterpUnivN 0 (subst_tm (scons (subst_tm ρ b) ρ) (tEq ℓ0 (ren_tm S a) (var_tm 0)))
                 (EqSpace ℓ0 (subst_tm ρ a) (subst_tm ρ b)).
    { eapply IU_cast. apply IE_Eq; eauto. ssolve. }
    have hρ2 := ρ_ok_cons _ _ _ _ _ _ _ hρ1 hpok hEq (conj hpr hab).
    destruct (SemWt_univ _ _ _ _ _ IHWt5 hρ2) as [PC hPC].
    destruct (IHWt6 ρ hρ) as (mt & Pt & hPt & hPtt).
    destruct hab as (a0 & b0 & ha0 & hb0 & hab0).
    have hCok : IEq (ℓp :: ℓ1 :: c2e Γ) ℓ0 C C.
    { have := wt_iok _ _ _ _ hC. simpl. move=> h. eapply iok_ieq; eauto using sub_refl. }
    have ? : Pt = PC.
    { eapply InterpUnivN_coherent with (ℓ := ℓ0); eauto.
      exists (subst_tm (scons tRefl (scons a0 ρ)) C), (subst_tm (scons tRefl (scons b0 ρ)) C).
      repeat split.
      - eapply rtc_trans'. 2: { apply Pars_scons2. apply ha0. }
        apply rtc_refl'. ssolve.
      - eapply rtc_trans'. apply Pars_scons. apply hpr. apply Pars_scons2. apply hb0.
      - eapply ieq_subst; eauto.
        apply gieq_subst_cons. apply ieq_gieq. constructor.
        apply gieq_subst_cons. apply GI_Dist; auto.
        apply ρ_ok_gieq; auto. }
    subst Pt.
    exists i, PC. split.
    + eapply IU_cast; eauto. ssolve.
    + simpl. eapply InterpUnivN_back_star; eauto.
      eapply rtc_r'. apply Pars_J. apply rtc_refl. apply hpr. apply P_JRefl. apply Par_refl.
  (* T_Sig *)
  - destruct (SemWt_univ _ _ _ _ _ IHWt1 hρ) as [PA hPA].
    exists (S (max i j)), (fun A => exists PA, InterpUnivN (max i j) A PA). split.
    { apply InterpUnivN_Univ. lia. }
    exists (SumSpace ℓ0 PA (fun a PB => InterpUnivN (max i j) (subst_tm (scons a var_tm) (subst_tm (up_tm_tm ρ) B)) PB)).
    simpl. apply IE_Sig.
    + apply (InterpUnivN_cumulative _ _ _ hPA). lia.
    + move=> a ha hPAa. have hρ' := ρ_ok_cons _ _ _ _ _ _ _ hρ ha hPA hPAa.
      destruct (SemWt_univ _ _ _ _ _ IHWt2 hρ') as [PB hPB]. exists PB.
      eapply IU_cast. apply (InterpUnivN_cumulative _ _ _ hPB). lia. ssolve.
    + auto.
  (* T_Pack *)
  - destruct (SemWt_univ _ _ _ _ _ IHWt3 hρ) as [P hP]. simpl in hP.
    destruct (InterpExt_Sig_inv _ _ _ _ _ _ hP) as (PA & PF & hA & htot & hF & ->).
    exists i, (SumSpace ℓ0 PA PF). split; auto.
    have haok := wt_iok_subst _ _ _ _ _ H hρ.
    destruct (IHWt1 ρ hρ) as (ma & PA' & hA' & hPa).
    have ? : PA' = PA by eauto using InterpUnivN_deterministic. subst PA'.
    destruct (htot _ haok hPa) as [PB hPB].
    destruct (IHWt2 ρ hρ) as (mb & PB' & hB' & hPb).
    have ? : PB = PB'. { eapply InterpUnivN_deterministic. apply hF; eauto. eapply IU_cast; eauto. ssolve. }
    subst PB'.
    simpl. exists (subst_tm ρ a), (subst_tm ρ b). repeat split; auto using rtc_refl. eauto.
  (* T_Let *)
  - rename H into h1, H0 into hA, H1 into hB, H2 into ha, H3 into hb, H4 into hC.
    destruct (IHWt3 ρ hρ) as (m & P & hP & hPa). simpl in hP.
    destruct (InterpExt_Sig_inv _ _ _ _ _ _ hP) as (PA & PF & hA' & htot & hF & ?). subst P.
    have haok := wt_iok_subst _ _ _ _ _ ha hρ.
    have hPa' := hPa.
    destruct hPa' as (x & y & hred & hx & hPAx & PB & hPF & hPBy).
    have hy : IOk nil ℓp y. { have := iok_pars _ _ hred _ _ haok. move=> h. by inversion h. }
    have hρ1 := ρ_ok_cons _ _ _ _ _ _ _ hρ hx hA' hPAx.
    have hBx : InterpUnivN m (subst_tm (scons x ρ) B) PB. { eapply IU_cast. apply hF; eauto. ssolve. }
    have hρ2 := ρ_ok_cons _ _ _ _ _ _ _ hρ1 hy hBx hPBy.
    destruct (IHWt4 _ hρ2) as (mb & Pb & hPb & hbb).
    have hρ3 := ρ_ok_cons _ _ _ (tSig ℓ0 A B) _ _ _ hρ haok hP hPa.
    destruct (SemWt_univ _ _ _ _ _ IHWt5 hρ3) as [PC hPC].
    have ? : PC = Pb.
    { eapply InterpUnivN_pars_eq; [exact hPC| |apply Pars_scons; exact hred].
      eapply IU_cast; [exact hPb|ssolve]. }
    subst Pb.
    exists i, PC. split.
    + eapply IU_cast; eauto. ssolve.
    + simpl. eapply InterpUnivN_back_star; eauto.
      eapply rtc_r'. apply Pars_Let. apply hred.
      apply (P_LetPack' _ _ _ _ _ x y (subst_tm (up_tm_tm (up_tm_tm ρ)) b)); [ssolve|apply Par_refl|apply Par_refl|apply Par_refl].
  (* T_TT *)
  - exists 0, is_unit. split. apply InterpUnivN_Unit. apply rtc_refl.
  (* T_Unit *)
  - exists (S i), (fun A => exists PA, InterpUnivN i A PA). split. apply InterpUnivN_Univ. lia.
    exists is_unit. apply InterpUnivN_Unit.
  (* T_Seq *)
  - rename H into h1, H0 into ha, H1 into hb, H2 into hC.
    destruct (IHWt1 ρ hρ) as (m & P & hP & hPa). simpl in hP.
    have ? := InterpExt_Unit_inv _ _ _ hP. subst.
    have haok := wt_iok_subst _ _ _ _ _ ha hρ.
    have hρ1 := ρ_ok_cons _ _ _ tUnit _ _ _ hρ haok (InterpUnivN_Unit 0) hPa.
    destruct (SemWt_univ _ _ _ _ _ IHWt3 hρ1) as [PC hPC].
    destruct (IHWt2 ρ hρ) as (mb & Pb & hPb & hbb).
    have ? : PC = Pb.
    { eapply InterpUnivN_pars_eq; [exact hPC| |apply Pars_scons; exact hPa].
      eapply IU_cast; [exact hPb|ssolve]. }
    subst Pb.
    exists i, PC. split.
    + eapply IU_cast; eauto. ssolve.
    + simpl. eapply InterpUnivN_back_star; eauto.
      eapply rtc_r'. apply Pars_Seq. apply hPa. apply P_SeqTT. apply Par_refl.
Qed.

Theorem consistency a ℓ : ~nil ⊢ a ; ℓ ∈ tVoid.
Proof.
  move=> h. destruct (fundamental _ _ _ _ h var_tm ρ_ok_nil) as (m & P & hP & ha).
  simpl in hP. have ? := InterpExt_Void_inv _ _ _ hP. subst. done.
Qed.

End consistency.
