Require Import imports conv par geq typing.
From Stdlib Require Import FunctionalExtensionality PropExtensionality.

Module consistency
  (Import lattice : Lattice)
  (Import syntax : syntax_sig lattice)
  (Import par : par_sig lattice syntax)
  (Import ieq : geq_sig lattice syntax)
  (Import conv : conv_sig lattice syntax par ieq)
  (Import typing : typing_sig lattice syntax par ieq conv).

(* ================= PART 0: lattice facts ================= *)
Lemma sub_refl (a : T) : a ⊆ a.
Proof. apply meet_idempotent. Qed.

Lemma sub_trans (a b c : T) : a ⊆ b -> b ⊆ c -> a ⊆ c.
Proof.
  intros h1 h2.
  rewrite <- h1. rewrite meet_associative. rewrite h2. reflexivity.
Qed.

Lemma sub_dec (a b : T) : {a ⊆ b} + {~ a ⊆ b}.
Proof.
  destruct (T_eqdec (a ∩ b) a) as [h|h]; [left|right]; assumption.
Qed.

(* ================= PART A: substitution lemmas ================= *)
Lemma A_upren_ext (ξ ζ : nat -> nat) : (forall i, ξ i = ζ i) -> forall i, upRen_tm_tm ξ i = upRen_tm_tm ζ i.
Proof. intros H [|i]; [reflexivity|]. cbn. unfold funcomp. now rewrite H. Qed.

Lemma ren_ext (ξ ζ : nat -> nat) : (forall i, ξ i = ζ i) -> forall t, ren_tm ξ t = ren_tm ζ t.
Proof.
  intros H t. induction t in ξ, ζ, H |- *; cbn; f_equal; eauto using A_upren_ext.
Qed.

Lemma A_up_ext (σ τ : nat -> tm) : (forall i, σ i = τ i) -> forall i, up_tm_tm σ i = up_tm_tm τ i.
Proof. intros H [|i]; [reflexivity|]. cbn. unfold funcomp. now rewrite H. Qed.

Lemma subst_ext (σ τ : nat -> tm) : (forall i, σ i = τ i) -> forall t, subst_tm σ t = subst_tm τ t.
Proof.
  intros H t. induction t in σ, τ, H |- *; cbn; f_equal; eauto using A_up_ext.
Qed.

Lemma A_upren_ren (ξ ζ : nat -> nat) i : upRen_tm_tm ζ (upRen_tm_tm ξ i) = upRen_tm_tm (fun i => ζ (ξ i)) i.
Proof. destruct i; reflexivity. Qed.

Lemma A_upren_ren2 (ξ ζ : nat -> nat) i :
  upRen_tm_tm (upRen_tm_tm ζ) (upRen_tm_tm (upRen_tm_tm ξ) i) = upRen_tm_tm (upRen_tm_tm (fun i => ζ (ξ i))) i.
Proof. rewrite A_upren_ren. apply A_upren_ext. intros j. apply A_upren_ren. Qed.

Lemma ren_ren (ξ ζ : nat -> nat) t : ren_tm ζ (ren_tm ξ t) = ren_tm (fun i => ζ (ξ i)) t.
Proof.
  induction t in ξ, ζ |- *; cbn; f_equal;
  repeat match goal with IH : forall _ _, _ = _ |- _ => rewrite IH; clear IH end;
  try reflexivity;
  apply ren_ext; intros; first [apply A_upren_ren | apply A_upren_ren2].
Qed.

Lemma A_up_ren (σ : nat -> tm) (ξ : nat -> nat) i :
  up_tm_tm σ (upRen_tm_tm ξ i) = up_tm_tm (fun i => σ (ξ i)) i.
Proof. destruct i; reflexivity. Qed.

Lemma A_up_ren2 (σ : nat -> tm) (ξ : nat -> nat) i :
  up_tm_tm (up_tm_tm σ) (upRen_tm_tm (upRen_tm_tm ξ) i) = up_tm_tm (up_tm_tm (fun i => σ (ξ i))) i.
Proof. rewrite A_up_ren. apply A_up_ext. intros j. apply A_up_ren. Qed.

Lemma subst_ren (σ : nat -> tm) (ξ : nat -> nat) t : subst_tm σ (ren_tm ξ t) = subst_tm (fun i => σ (ξ i)) t.
Proof.
  induction t in σ, ξ |- *; cbn; f_equal;
  repeat match goal with IH : forall _ _, _ = _ |- _ => rewrite IH; clear IH end;
  try reflexivity;
  apply subst_ext; intros; first [apply A_up_ren | apply A_up_ren2].
Qed.

Lemma A_ren_up (ξ : nat -> nat) (σ : nat -> tm) i :
  ren_tm (upRen_tm_tm ξ) (up_tm_tm σ i) = up_tm_tm (fun i => ren_tm ξ (σ i)) i.
Proof.
  destruct i as [|i]; [reflexivity|]. cbn. unfold funcomp.
  rewrite !ren_ren. apply ren_ext. intros j. reflexivity.
Qed.

Lemma A_ren_up2 (ξ : nat -> nat) (σ : nat -> tm) i :
  ren_tm (upRen_tm_tm (upRen_tm_tm ξ)) (up_tm_tm (up_tm_tm σ) i) = up_tm_tm (up_tm_tm (fun i => ren_tm ξ (σ i))) i.
Proof.
  rewrite A_ren_up. apply A_up_ext. intros j. apply A_ren_up.
Qed.

Lemma ren_subst (ξ : nat -> nat) (σ : nat -> tm) t : ren_tm ξ (subst_tm σ t) = subst_tm (fun i => ren_tm ξ (σ i)) t.
Proof.
  induction t in σ, ξ |- *; cbn; f_equal;
  repeat match goal with IH : forall _ _, _ = _ |- _ => rewrite IH; clear IH end;
  try reflexivity;
  apply subst_ext; intros; first [apply A_ren_up | apply A_ren_up2].
Qed.

Lemma A_subst_up (σ τ : nat -> tm) i :
  subst_tm (up_tm_tm τ) (up_tm_tm σ i) = up_tm_tm (fun i => subst_tm τ (σ i)) i.
Proof.
  destruct i as [|i]; [reflexivity|]. cbn. unfold funcomp.
  rewrite subst_ren; rewrite ren_subst. apply subst_ext. intros j. reflexivity.
Qed.

Lemma A_subst_up2 (σ τ : nat -> tm) i :
  subst_tm (up_tm_tm (up_tm_tm τ)) (up_tm_tm (up_tm_tm σ) i) = up_tm_tm (up_tm_tm (fun i => subst_tm τ (σ i))) i.
Proof.
  rewrite A_subst_up. apply A_up_ext. intros j. apply A_subst_up.
Qed.

Lemma subst_subst (σ τ : nat -> tm) t : subst_tm τ (subst_tm σ t) = subst_tm (fun i => subst_tm τ (σ i)) t.
Proof.
  induction t in σ, τ |- *; cbn; f_equal;
  repeat match goal with IH : forall _ _, _ = _ |- _ => rewrite IH; clear IH end;
  try reflexivity;
  apply subst_ext; intros; first [apply A_subst_up | apply A_subst_up2].
Qed.

Lemma A_up_id i : up_tm_tm var_tm i = var_tm i.
Proof. destruct i; reflexivity. Qed.

Lemma A_up_id2 i : up_tm_tm (up_tm_tm var_tm) i = var_tm i.
Proof. transitivity (up_tm_tm var_tm i); [apply A_up_ext; intros; apply A_up_id | apply A_up_id]. Qed.

Lemma subst_id t : subst_tm var_tm t = t.
Proof.
  induction t; cbn; f_equal; auto;
  try (erewrite subst_ext; [eassumption|]; first [apply A_up_id | apply A_up_id2]).
Qed.
(* Handy consequences (used all over the place). *)
Lemma A_single_up (b : tm) (γ : nat -> tm) i : subst_tm (b ..) (up_tm_tm γ i) = (b .: γ) i.
Proof.
  destruct i as [|i]; [reflexivity|]. cbn. unfold funcomp.
  rewrite subst_ren.
  transitivity (subst_tm var_tm (γ i)); [apply subst_ext; intros; reflexivity | apply subst_id].
Qed.

(* A⟨shift⟩ [b .: γ] = A[γ] *)
Lemma subst_shift_cons (A b : tm) (γ : nat -> tm) : subst_tm (b .: γ) (ren_tm S A) = subst_tm γ A.
Proof. rewrite subst_ren. apply subst_ext. intros i. reflexivity. Qed.
(* A⟨shift⟩⟨shift⟩ [x .: y .: γ] = A[γ] *)
Lemma subst_shift2_cons (A x y : tm) (γ : nat -> tm) :
  subst_tm (x .: (y .: γ)) (ren_tm S (ren_tm S A)) = subst_tm γ A.
Proof. rewrite !subst_ren. apply subst_ext. intros i. reflexivity. Qed.
(* A[up γ][b..] = A[b .: γ] *)
Lemma subst_up_single (A b : tm) (γ : nat -> tm) :
  subst_tm (b ..) (subst_tm (up_tm_tm γ) A) = subst_tm (b .: γ) A.
Proof. rewrite subst_subst. apply subst_ext. intros i. apply A_single_up. Qed.
(* A[b..][γ] = A[up γ][b[γ]..] *)
Lemma subst_single_comm (A b : tm) (γ : nat -> tm) :
  subst_tm γ (subst_tm (b ..) A) = subst_tm ((subst_tm γ b) ..) (subst_tm (up_tm_tm γ) A).
Proof.
  rewrite !subst_subst. apply subst_ext. intros [|i].
  - reflexivity.
  - symmetry. apply A_single_up.
Qed.
(* B[up (up γ)][y .: x ..] = B[y .: x .: γ] *)
Lemma subst_up2_double (B x y : tm) (γ : nat -> tm) :
  subst_tm (y .: x ..) (subst_tm (up_tm_tm (up_tm_tm γ)) B) = subst_tm (y .: (x .: γ)) B.
Proof.
  rewrite subst_subst. apply subst_ext. intros [|[|i]].
  - reflexivity.
  - reflexivity.
  - cbn. unfold funcomp. rewrite !subst_ren.
    transitivity (subst_tm var_tm (γ i)); [|apply subst_id].
    apply subst_ext. intros; reflexivity.
Qed.

(* extra substitution facts, stated in the exact syntactic form that occurs in typing.v *)
(* A[b..][γ] = A[b[γ] .: γ] *)
Lemma subst_single_comm' (A b : tm) (γ : nat -> tm) :
  subst_tm γ (subst_tm (b ..) A) = subst_tm (subst_tm γ b .: γ) A.
Proof. rewrite subst_subst. apply subst_ext. intros [|i]; reflexivity. Qed.
(* C[tRefl .: a ..][γ] = C[tRefl .: (a[γ] .: γ)] *)
Lemma subst_J_refl (C a : tm) (γ : nat -> tm) :
  subst_tm γ (subst_tm (tRefl .: a ..) C) = subst_tm (tRefl .: (subst_tm γ a .: γ)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|[|i]]; reflexivity. Qed.
(* C[p .: b ..][γ] = C[p[γ] .: (b[γ] .: γ)] *)
Lemma subst_J_p (C p b : tm) (γ : nat -> tm) :
  subst_tm γ (subst_tm (p .: b ..) C) = subst_tm (subst_tm γ p .: (subst_tm γ b .: γ)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|[|i]]; reflexivity. Qed.
(* motive of the successor case of tInd *)
Lemma subst_ind_motive (A r c1 : tm) (γ : nat -> tm) :
  subst_tm (r .: (c1 .: γ)) (ren_tm S (subst_tm (tSuc (var_tm 0) .: (S >> var_tm)) A))
  = subst_tm (tSuc c1 .: γ) A.
Proof.
  rewrite ren_subst. rewrite subst_subst. apply subst_ext. intros [|i]; reflexivity.
Qed.
(* motive of tLet *)
Lemma subst_let_motive (C : tm) ℓ0 (a' b' : tm) (γ : nat -> tm) :
  subst_tm (b' .: (a' .: γ)) (subst_tm (tPack ℓ0 (var_tm 1) (var_tm 0) .: (S >> S >> var_tm)) C)
  = subst_tm (tPack ℓ0 a' b' .: γ) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|i]; reflexivity. Qed.
(* weakening the J-context type *)
Lemma subst_J_ctx ℓ0 (a : tm) (p b : tm) (γ : nat -> tm) :
  subst_tm (p .: (b .: γ)) (ren_tm S (tEq ℓ0 (ren_tm S a) (var_tm 0)))
  = tEq ℓ0 (subst_tm γ a) b.
Proof.
  cbn [ren_tm subst_tm]. f_equal. apply subst_shift2_cons.
Qed.
(* ================= PART B: parallel reduction ================= *)
Lemma Par_refl t : t ⇒ t.
Proof. induction t; econstructor; eauto. Qed.

Lemma B_ren_subst_comm (ξ ζ : nat -> nat) (σ τ : nat -> tm) t :
  (forall i, ren_tm ξ (σ i) = τ (ζ i)) -> ren_tm ξ (subst_tm σ t) = subst_tm τ (ren_tm ζ t).
Proof.
  intros H. rewrite ren_subst subst_ren. apply subst_ext. exact H.
Qed.

Lemma Par_ren (ξ : nat -> nat) a b : a ⇒ b -> ren_tm ξ a ⇒ ren_tm ξ b.
Proof.
  intros H. revert ξ. induction H; intros ξ; cbn; try (econstructor; eauto; fail).
  - rewrite (B_ren_subst_comm ξ (upRen_tm_tm ξ) (b1 ..) ((ren_tm ξ b1) ..) _ (ltac:(intros [|j]; reflexivity))).
    econstructor; eauto.
  - rewrite (B_ren_subst_comm ξ (upRen_tm_tm (upRen_tm_tm ξ)) (b1 .: a1 ..) ((ren_tm ξ b1) .: (ren_tm ξ a1) ..) _ (ltac:(intros [|[|j]]; reflexivity))).
    econstructor; eauto.
  - rewrite (B_ren_subst_comm ξ (upRen_tm_tm (upRen_tm_tm ξ)) ((tInd ℓ a1 b1 c1) .: c1 ..)
       ((tInd ℓ (ren_tm ξ a1) (ren_tm (upRen_tm_tm (upRen_tm_tm ξ)) b1) (ren_tm ξ c1)) .: (ren_tm ξ c1) ..) _ (ltac:(intros [|[|j]]; reflexivity))).
    econstructor; eauto.
Qed.

Lemma B_up_par (σ τ : nat -> tm) : (forall i, σ i ⇒ τ i) -> forall i, up_tm_tm σ i ⇒ up_tm_tm τ i.
Proof.
  intros H [|i]; cbn.
  - constructor.
  - apply Par_ren, H.
Qed.

Lemma B_subst_pair (t x y : tm) (τ : nat -> tm) :
  subst_tm τ (subst_tm (y .: x ..) t) = subst_tm (subst_tm τ y .: (subst_tm τ x) ..) (subst_tm (up_tm_tm (up_tm_tm τ)) t).
Proof.
  rewrite subst_up2_double subst_subst. apply subst_ext. intros [|[|j]]; reflexivity.
Qed.

Lemma Par_subst (σ τ : nat -> tm) a b : (forall i, σ i ⇒ τ i) -> a ⇒ b -> subst_tm σ a ⇒ subst_tm τ b.
Proof.
  intros Hσ H. revert σ τ Hσ. induction H; intros σ τ Hσ;
    try (cbn; econstructor; eauto using B_up_par; fail).
  - apply Hσ.
  - rewrite subst_single_comm. cbn. econstructor; eauto using B_up_par.
  - rewrite B_subst_pair. cbn. econstructor; eauto using B_up_par.
  - rewrite B_subst_pair. cbn. econstructor; eauto using B_up_par.
Qed.
Lemma B_subst1 a a' b b' : a ⇒ a' -> b ⇒ b' -> subst_tm (b ..) a ⇒ subst_tm (b' ..) a'.
Proof.
  intros h1 h2. apply Par_subst; [|exact h1]. intros [|i]; [exact h2 | apply Par_refl].
Qed.

Lemma B_subst2 t t' x x' y y' : t ⇒ t' -> y ⇒ y' -> x ⇒ x' ->
  subst_tm (y .: x ..) t ⇒ subst_tm (y' .: x' ..) t'.
Proof.
  intros h1 h2 h3. apply Par_subst; [|exact h1]. intros [|[|i]]; [exact h2 | exact h3 | apply Par_refl].
Qed.

Create HintDb B_par.
Hint Constructors Par : B_par.
Hint Resolve B_subst1 B_subst2 : B_par.

Ltac B_inv_con :=
  repeat match goal with
  | H : tAbs _ _ ⇒ _ |- _ => inversion H; subst; clear H
  | H : tPack _ _ _ ⇒ _ |- _ => inversion H; subst; clear H
  | H : tSuc _ ⇒ _ |- _ => inversion H; subst; clear H
  | H : tRefl ⇒ _ |- _ => inversion H; subst; clear H
  | H : tTT ⇒ _ |- _ => inversion H; subst; clear H
  | H : tZero ⇒ _ |- _ => inversion H; subst; clear H
  end.

Ltac B_nodup T :=
  let TT := type of T in
  tryif (match goal with H0 : TT |- _ => idtac end) then fail else idtac.

Ltac B_ih :=
  repeat match goal with
  | IH : forall c, ?x ⇒ c -> @?P c, H : ?x ⇒ ?z |- _ =>
      let T := constr:(IH z H) in B_nodup T; pose proof T
  | IH : forall c, tAbs ?l ?a ⇒ c -> @?P c, H : ?a ⇒ ?z |- _ =>
      let T := constr:(IH _ (P_Abs _ _ _ H)) in B_nodup T; pose proof T
  | IH : forall c, tSuc ?a ⇒ c -> @?P c, H : ?a ⇒ ?z |- _ =>
      let T := constr:(IH _ (P_Suc _ _ H)) in B_nodup T; pose proof T
  | IH : forall c, tPack ?l ?a ?b ⇒ c -> @?P c, Ha : ?a ⇒ ?za, Hb : ?b ⇒ ?zb |- _ =>
      let T := constr:(IH _ (P_Pack _ _ _ _ _ Ha Hb)) in B_nodup T; pose proof T
  end.

Ltac B_dedup :=
  repeat match goal with H : ?a ⇒ ?b, H' : ?a ⇒ ?b |- _ => clear H' end.

Ltac B_destr :=
  repeat match goal with
  | H : exists d, _ |- _ => destruct H as [? ?]
  | H : _ /\ _ |- _ => destruct H
  end.

Lemma Par_diamond a b c : a ⇒ b -> a ⇒ c -> exists d, b ⇒ d /\ c ⇒ d.
Proof.
  intros H1. revert c. induction H1; intros c H2; inversion H2; subst;
    B_inv_con; B_ih.
  all: B_destr. all: B_inv_con. all: B_dedup.
  all: try (eexists; eauto 10 with B_par; fail).
Qed.
Lemma B_strip a b c : a ⇒* c -> a ⇒ b -> exists d, b ⇒* d /\ c ⇒* d.
Proof.
  intros H. revert b. induction H as [|a a' c h _ IH]; intros b hb.
  - exists b. split; [apply rtc_refl | eapply rtc_l; [exact hb | apply rtc_refl]].
  - destruct (Par_diamond _ _ _ hb h) as (e & h1 & h2).
    destruct (IH _ h2) as (d & h3 & h4).
    exists d. split; [eapply rtc_l; eauto | exact h4].
Qed.

Lemma rtc_Par_confluence a b c : a ⇒* b -> a ⇒* c -> exists d, b ⇒* d /\ c ⇒* d.
Proof.
  intros H. revert c. induction H as [|a a' b h _ IH]; intros c hc.
  - exists c. split; [exact hc | apply rtc_refl].
  - destruct (B_strip _ _ _ hc h) as (d & h1 & h2).
    destruct (IH _ h1) as (e & h3 & h4).
    exists e. split; [exact h3 | eapply stdpp.relations.rtc_trans; eauto].
Qed.

(* rtc helpers *)
Lemma rtc_map (f : tm -> tm) (hf : forall a b, a ⇒ b -> f a ⇒ f b) a b : a ⇒* b -> f a ⇒* f b.
Proof.
  intros H. induction H as [|a a' b h _ IH].
  - apply rtc_refl.
  - eapply rtc_l; eauto.
Qed.

Lemma rtc_Par_subst_same (σ : nat -> tm) a b : a ⇒* b -> subst_tm σ a ⇒* subst_tm σ b.
Proof.
  apply rtc_map. intros x y h. apply Par_subst; [intros; apply Par_refl | exact h].
Qed.

(* single-position reductions inside a substitution *)
Lemma rtc_subst_0 (x x' : tm) (σ : nat -> tm) t : x ⇒* x' -> subst_tm (x .: σ) t ⇒* subst_tm (x' .: σ) t.
Proof.
  intros H. induction H as [|x y z h _ IH].
  - apply rtc_refl.
  - eapply rtc_l; [|exact IH].
    apply Par_subst; [|apply Par_refl].
    intros [|i]; [exact h | apply Par_refl].
Qed.

Lemma rtc_subst_1 (y x x' : tm) (σ : nat -> tm) t : x ⇒* x' -> subst_tm (y .: (x .: σ)) t ⇒* subst_tm (y .: (x' .: σ)) t.
Proof.
  intros H. induction H as [|x x1 z h _ IH].
  - apply rtc_refl.
  - eapply rtc_l; [|exact IH].
    apply Par_subst; [|apply Par_refl].
    intros [|[|i]]; [apply Par_refl | exact h | apply Par_refl].
Qed.

Lemma rtc_subst_single (x x' : tm) t : x ⇒* x' -> subst_tm (x ..) t ⇒* subst_tm (x' ..) t.
Proof.
  intros H. exact (rtc_subst_0 x x' ids t H).
Qed.

(* congruence of ⇒* *)
Lemma rtc_App_r (a : tm) ℓ b b' : b ⇒* b' -> tApp a ℓ b ⇒* tApp a ℓ b'.
Proof. apply (rtc_map (fun b => tApp a ℓ b)). intros; constructor; auto using Par_refl. Qed.
Lemma rtc_App_l (a a' : tm) ℓ b : a ⇒* a' -> tApp a ℓ b ⇒* tApp a' ℓ b.
Proof. apply (rtc_map (fun a => tApp a ℓ b)). intros; constructor; auto using Par_refl. Qed.
Lemma rtc_Ind_c ℓ a b c c' : c ⇒* c' -> tInd ℓ a b c ⇒* tInd ℓ a b c'.
Proof. apply (rtc_map (fun c => tInd ℓ a b c)). intros; constructor; auto using Par_refl. Qed.
Lemma rtc_J_p ℓ t p p' : p ⇒* p' -> tJ ℓ t p ⇒* tJ ℓ t p'.
Proof. apply (rtc_map (fun p => tJ ℓ t p)). intros; constructor; auto using Par_refl. Qed.
Lemma rtc_Let_a ℓ0 ℓ1 a a' b : a ⇒* a' -> tLet ℓ0 ℓ1 a b ⇒* tLet ℓ0 ℓ1 a' b.
Proof. apply (rtc_map (fun a => tLet ℓ0 ℓ1 a b)). intros; constructor; auto using Par_refl. Qed.
Lemma rtc_Seq_a ℓ a a' b : a ⇒* a' -> tSeq ℓ a b ⇒* tSeq ℓ a' b.
Proof. apply (rtc_map (fun a => tSeq ℓ a b)). intros; constructor; auto using Par_refl. Qed.

(* inversion of ⇒* from canonical (type-former) heads *)
Lemma rtc_inv_void X : tVoid ⇒* X -> X = tVoid.
Proof.
  intros H. remember tVoid as x eqn:E. revert E. induction H as [|x y z h _ IH]; intros E; subst; [reflexivity|].
  inversion h; subst. apply IH; reflexivity.
Qed.
Lemma rtc_inv_unit X : tUnit ⇒* X -> X = tUnit.
Proof.
  intros H. remember tUnit as x eqn:E. revert E. induction H as [|x y z h _ IH]; intros E; subst; [reflexivity|].
  inversion h; subst. apply IH; reflexivity.
Qed.
Lemma rtc_inv_nat X : tNat ⇒* X -> X = tNat.
Proof.
  intros H. remember tNat as x eqn:E. revert E. induction H as [|x y z h _ IH]; intros E; subst; [reflexivity|].
  inversion h; subst. apply IH; reflexivity.
Qed.
Lemma rtc_inv_zero X : tZero ⇒* X -> X = tZero.
Proof.
  intros H. remember tZero as x eqn:E. revert E. induction H as [|x y z h _ IH]; intros E; subst; [reflexivity|].
  inversion h; subst. apply IH; reflexivity.
Qed.
Lemma rtc_inv_univ m X : tUniv m ⇒* X -> X = tUniv m.
Proof.
  intros H. remember (tUniv m) as x eqn:E. revert E. induction H as [|x y z h _ IH]; intros E; subst; [reflexivity|].
  inversion h; subst. apply IH; reflexivity.
Qed.
Lemma rtc_inv_eq ℓ a b X : tEq ℓ a b ⇒* X -> exists a' b', X = tEq ℓ a' b' /\ a ⇒* a' /\ b ⇒* b'.
Proof.
  intros H. remember (tEq ℓ a b) as x eqn:E. revert ℓ a b E.
  induction H as [|x y z h _ IH]; intros ℓ a b E; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion h; subst.
    destruct (IH _ _ _ eq_refl) as (a' & b' & -> & h1 & h2).
    exists a', b'. repeat split; [eapply rtc_l; eauto | eapply rtc_l; eauto].
Qed.
Lemma rtc_inv_pi ℓ A B X : tPi ℓ A B ⇒* X -> exists A' B', X = tPi ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  intros H. remember (tPi ℓ A B) as x eqn:E. revert ℓ A B E.
  induction H as [|x y z h _ IH]; intros ℓ a b E; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion h; subst.
    destruct (IH _ _ _ eq_refl) as (a' & b' & -> & h1 & h2).
    exists a', b'. repeat split; [eapply rtc_l; eauto | eapply rtc_l; eauto].
Qed.
Lemma rtc_inv_sig ℓ A B X : tSig ℓ A B ⇒* X -> exists A' B', X = tSig ℓ A' B' /\ A ⇒* A' /\ B ⇒* B'.
Proof.
  intros H. remember (tSig ℓ A B) as x eqn:E. revert ℓ A B E.
  induction H as [|x y z h _ IH]; intros ℓ a b E; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion h; subst.
    destruct (IH _ _ _ eq_refl) as (a' & b' & -> & h1 & h2).
    exists a', b'. repeat split; [eapply rtc_l; eauto | eapply rtc_l; eauto].
Qed.
Lemma rtc_inv_suc a X : tSuc a ⇒* X -> exists a', X = tSuc a' /\ a ⇒* a'.
Proof.
  intros H. remember (tSuc a) as x eqn:E. revert a E.
  induction H as [|x y z h _ IH]; intros a E; subst.
  - exists a. split; [reflexivity | apply rtc_refl].
  - inversion h; subst.
    destruct (IH _ eq_refl) as (a' & -> & h1).
    exists a'. split; [reflexivity | eapply rtc_l; eauto].
Qed.
Lemma rtc_inv_pack ℓ a b X : tPack ℓ a b ⇒* X -> exists a' b', X = tPack ℓ a' b' /\ a ⇒* a' /\ b ⇒* b'.
Proof.
  intros H. remember (tPack ℓ a b) as x eqn:E. revert ℓ a b E.
  induction H as [|x y z h _ IH]; intros ℓ a b E; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion h; subst.
    destruct (IH _ _ _ eq_refl) as (a' & b' & -> & h1 & h2).
    exists a', b'. repeat split; [eapply rtc_l; eauto | eapply rtc_l; eauto].
Qed.
(* ================= PART C: IEq theory ================= *)
Lemma elookup_det i Ξ ℓ ℓ' : elookup i Ξ ℓ -> elookup i Ξ ℓ' -> ℓ = ℓ'.
Proof. unfold elookup. intros h1 h2. rewrite h1 in h2. congruence. Qed.
Lemma lookup_elookup i Γ ℓ A : lookup i Γ ℓ A -> elookup i (c2e Γ) ℓ.
Proof.
  induction 1 as [ℓ A Γ | n A Γ ℓ B h ih].
  - reflexivity.
  - destruct B as [ℓB B]. unfold elookup in *. simpl. exact ih.
Qed.
Lemma elookup_lookup i Γ ℓ : elookup i (c2e Γ) ℓ -> exists A, lookup i Γ ℓ A.
Proof.
  revert i. induction Γ as [|[ℓ0 B] Γ ih]; intros i h.
  - destruct i; discriminate.
  - destruct i as [|i].
    + unfold elookup in h. simpl in h. injection h as <-. eexists. constructor.
    + unfold elookup in h. simpl in h. destruct (ih i h) as [A hA]. eexists. constructor. exact hA.
Qed.

Combined Scheme C1_IEq_comb from IEq_ind', GIEq_ind'.

Lemma C1_sym_comb : forall Ξ ℓ,
  (forall a b, IEq Ξ ℓ a b -> IEq Ξ ℓ b a) /\
  (forall ℓ0 a b, GIEq Ξ ℓ ℓ0 a b -> GIEq Ξ ℓ ℓ0 b a).
Proof.
  apply C1_IEq_comb; intros; first [apply GI_InDist; assumption | econstructor; eauto].
Qed.

Lemma IEq_sym Ξ ℓ a b : IEq Ξ ℓ a b -> IEq Ξ ℓ b a.
Proof. exact (proj1 (C1_sym_comb Ξ ℓ) a b). Qed.

Lemma C1_trans_comb :
  forall Ξ ℓ, (forall a b, IEq Ξ ℓ a b -> forall c, IEq Ξ ℓ b c -> IEq Ξ ℓ a c) /\
  (forall ℓ0 a b, GIEq Ξ ℓ ℓ0 a b -> forall c, GIEq Ξ ℓ ℓ0 b c -> GIEq Ξ ℓ ℓ0 a c).
Proof.
  apply C1_IEq_comb; intros;
    match goal with H : ?T |- _ => match T with IEq _ _ _ _ => inversion H; subst | GIEq _ _ _ _ _ => inversion H; subst end end;
    try (econstructor; eauto; fail); try contradiction; try (apply GI_InDist; assumption).
Qed.

Lemma IEq_trans Ξ ℓ a b c : IEq Ξ ℓ a b -> IEq Ξ ℓ b c -> IEq Ξ ℓ a c.
Proof. intros h1 h2. exact (proj1 (C1_trans_comb Ξ ℓ) a b h1 c h2). Qed.

Lemma C1_mono_comb :
  forall Ξ ℓ, (forall a b, IEq Ξ ℓ a b -> forall ℓ0, ℓ0 ⊆ ℓ -> IEq Ξ ℓ0 a a -> IEq Ξ ℓ0 a b) /\
  (forall ℓ1 a b, GIEq Ξ ℓ ℓ1 a b -> forall ℓ0, ℓ0 ⊆ ℓ -> GIEq Ξ ℓ0 ℓ1 a a -> GIEq Ξ ℓ0 ℓ1 a b).
Proof.
  apply C1_IEq_comb; intros.
  all: try (match goal with |- IEq _ _ _ _ => idtac end;
    match goal with H : ?T |- _ => match T with IEq _ _ _ _ => inversion H; subst | GIEq _ _ _ _ _ => inversion H; subst end end;
    first [assumption | econstructor; eauto; fail]).
  - (* Dist *)
    destruct (sub_dec ℓ0 ℓ1) as [h|h].
    + constructor; [exact h|]. apply H; [exact H0|]. inversion H1; subst; [assumption|contradiction].
    + apply GI_InDist; exact h.
  - (* InDist *)
    apply GI_InDist. intro h. apply n. eapply sub_trans; eassumption.
Qed.

(* ℓ0 ⊆ ℓ : IEq at the larger level ℓ, plus self-IEq at the smaller level ℓ0, gives IEq at ℓ0 *)
Lemma IEq_mono Ξ ℓ0 ℓ a b : ℓ0 ⊆ ℓ -> IEq Ξ ℓ a b -> IEq Ξ ℓ0 a a -> IEq Ξ ℓ0 a b.
Proof. intros h1 h2 h3. exact (proj1 (C1_mono_comb Ξ ℓ) a b h2 ℓ0 h1 h3). Qed.

Arguments upRen_tm_tm : simpl never.
Arguments up_tm_tm : simpl never.

Lemma C1_rok_up ξ Ξ Δ ℓ0 :
  (forall i ℓi, elookup i Ξ ℓi -> exists ℓ0, elookup (ξ i) Δ ℓ0 /\ ℓ0 ⊆ ℓi) ->
  (forall i ℓi, elookup i (ℓ0 :: Ξ) ℓi -> exists ℓ1, elookup (upRen_tm_tm ξ i) (ℓ0 :: Δ) ℓ1 /\ ℓ1 ⊆ ℓi).
Proof.
  intros h [|i] ℓi hi.
  - unfold elookup in hi. simpl in hi. injection hi as <-. exists ℓ0. split; [reflexivity|apply sub_refl].
  - unfold elookup in hi. simpl in hi. destruct (h i ℓi hi) as [ℓ1 [h1 h2]].
    exists ℓ1. split; [exact h1|exact h2].
Qed.

Lemma C1_ren_comb : forall Ξ ℓ,
  (forall a b, IEq Ξ ℓ a b -> forall Δ (ξ : nat -> nat),
    (forall i ℓi, elookup i Ξ ℓi -> exists ℓ0, elookup (ξ i) Δ ℓ0 /\ ℓ0 ⊆ ℓi) ->
    IEq Δ ℓ (ren_tm ξ a) (ren_tm ξ b)) /\
  (forall ℓ1 a b, GIEq Ξ ℓ ℓ1 a b -> forall Δ (ξ : nat -> nat),
    (forall i ℓi, elookup i Ξ ℓi -> exists ℓ0, elookup (ξ i) Δ ℓ0 /\ ℓ0 ⊆ ℓi) ->
    GIEq Δ ℓ ℓ1 (ren_tm ξ a) (ren_tm ξ b)).
Proof.
  apply C1_IEq_comb; intros.
  1: { destruct (H i ℓ0 e) as [ℓ2 [h1 h2]]. eapply I_Var; [exact h1|]. eapply sub_trans; eassumption. }
  all: try (simpl; first [apply GI_InDist; assumption | econstructor; eauto using C1_rok_up]; fail).
Qed.

Lemma IEq_ren Ξ ℓ a b : IEq Ξ ℓ a b -> forall Δ (ξ : nat -> nat),
  (forall i ℓi, elookup i Ξ ℓi -> exists ℓ0, elookup (ξ i) Δ ℓ0 /\ ℓ0 ⊆ ℓi) ->
  IEq Δ ℓ (ren_tm ξ a) (ren_tm ξ b).
Proof. intros h. exact (proj1 (C1_ren_comb Ξ ℓ) a b h). Qed.

Lemma C1_sok_up Ξ Δ ℓ ℓ0 σ τ :
  (forall i ℓi, elookup i Ξ ℓi -> ℓi ⊆ ℓ -> IEq Δ ℓ (σ i) (τ i)) ->
  (forall i ℓi, elookup i (ℓ0 :: Ξ) ℓi -> ℓi ⊆ ℓ -> IEq (ℓ0 :: Δ) ℓ (up_tm_tm σ i) (up_tm_tm τ i)).
Proof.
  intros h [|i] ℓi hi hs.
  - unfold elookup in hi. simpl in hi. injection hi as <-.
    unfold up_tm_tm. simpl. eapply I_Var; [reflexivity|exact hs].
  - unfold elookup in hi. simpl in hi.
    unfold up_tm_tm. simpl. unfold funcomp.
    eapply IEq_ren; [exact (h i ℓi hi hs)|].
    intros k ℓk hk. exists ℓk. split; [exact hk|apply sub_refl].
Qed.

Lemma C1_subst_comb : forall Ξ ℓ,
  (forall a b, IEq Ξ ℓ a b -> forall Δ (σ τ : nat -> tm),
    (forall i ℓi, elookup i Ξ ℓi -> ℓi ⊆ ℓ -> IEq Δ ℓ (σ i) (τ i)) ->
    IEq Δ ℓ (subst_tm σ a) (subst_tm τ b)) /\
  (forall ℓ1 a b, GIEq Ξ ℓ ℓ1 a b -> forall Δ (σ τ : nat -> tm),
    (forall i ℓi, elookup i Ξ ℓi -> ℓi ⊆ ℓ -> IEq Δ ℓ (σ i) (τ i)) ->
    GIEq Δ ℓ ℓ1 (subst_tm σ a) (subst_tm τ b)).
Proof.
  apply C1_IEq_comb; intros.
  1: { simpl. eapply H; eassumption. }
  all: try (simpl; first [apply GI_InDist; assumption | econstructor; eauto using C1_sok_up]; fail).
Qed.

Lemma IEq_subst Ξ ℓ a b : IEq Ξ ℓ a b -> forall Δ (σ τ : nat -> tm),
  (forall i ℓi, elookup i Ξ ℓi -> ℓi ⊆ ℓ -> IEq Δ ℓ (σ i) (τ i)) ->
  IEq Δ ℓ (subst_tm σ a) (subst_tm τ b).
Proof. intros h. exact (proj1 (C1_subst_comb Ξ ℓ) a b h). Qed.

Lemma C1_GIEq_simc Ξ ℓ ℓ1 b0 d b1 :
  GIEq Ξ ℓ ℓ1 b0 d ->
  (IEq Ξ ℓ b0 d -> exists d', d ⇒ d' /\ IEq Ξ ℓ b1 d') ->
  exists d', d ⇒ d' /\ GIEq Ξ ℓ ℓ1 b1 d' /\ (ℓ1 ⊆ ℓ -> IEq Ξ ℓ b1 d').
Proof.
  intros hg hs. inversion hg; subst.
  - destruct (hs H0) as (d' & h1 & h2). exists d'. split; [exact h1|]. split.
    + constructor; assumption.
    + intros _. exact h2.
  - exists d. split; [apply Par_refl|]. split.
    + constructor; assumption.
    + intros h. contradiction.
Qed.

Ltac C1_sim_step :=
  match goal with
  | G : GIEq ?Ξ ?ℓ ?ℓ1 ?b0 ?d, H : forall Ξ ℓ b, IEq Ξ ℓ ?b0 b -> exists b', _ |- _ =>
      let d' := fresh "d" in
      destruct (C1_GIEq_simc _ _ _ _ _ _ G (H _ _ _)) as (d' & ? & ? & ?); clear G H
  | H : forall Ξ ℓ b, IEq Ξ ℓ ?a b -> exists b', _, H' : IEq ?Ξ ?ℓ ?a ?b |- _ =>
      destruct (H _ _ _ H') as (? & ? & ?); clear H H'
  end.

Lemma C1_sim_aux a a' : a ⇒ a' -> forall Ξ ℓ b, IEq Ξ ℓ a b -> exists b', b ⇒ b' /\ IEq Ξ ℓ a' b'.
Proof.
  induction 1 as [ | | | | |
    a a0 b0 b1 ℓ0 Ha IHa Hb IHb | | | | | |
    ℓp t0 t1 Ht IHt | | |  |
    ℓ0 ℓ1 a0 b0 c0 a1 b1 c1 Ha IHa Hb IHb Hc IHc | | |
    | ℓ a0 a1 b Ha IHa
    | ℓ a0 a1 b0 b1 c0 c1 Ha IHa Hb IHb Hc IHc | | | |
    ℓ b0 b1 Hb IHb | ];
    intros Ξ ℓx c HC.
  all: try (inversion HC; subst; repeat C1_sim_step; eexists; split; [econstructor; eauto using Par_refl|];
            econstructor; eauto; fail).
  - (* AppAbs *)
    inversion HC; subst.
    match goal with H : IEq _ _ (tAbs _ _) _ |- _ => inversion H; subst end.
    destruct (IHa _ _ _ ltac:(eassumption)) as (e' & He & Hee).
    match goal with G : GIEq _ _ _ _ _ |- _ =>
      destruct (C1_GIEq_simc _ _ _ _ _ _ G (IHb _ _ _)) as (d' & Hd & Gd & Hc') end.
    exists (subst_tm (d' ..) e'). split.
    + constructor; assumption.
    + eapply IEq_subst; [exact Hee|].
      intros [|j] ℓi hi hs.
      * unfold elookup in hi. simpl in hi. injection hi as <-. simpl. apply Hc'. exact hs.
      * simpl. eapply I_Var; [exact hi|exact hs].
  - (* JRefl *)
    inversion HC; subst.
    match goal with H : IEq _ _ tRefl _ |- _ => inversion H; subst end.
    destruct (IHt _ _ _ ltac:(eassumption)) as (t' & Ht' & Htt).
    exists t'. split; [constructor; assumption|exact Htt].
  - (* LetPack *)
    inversion HC; subst.
    match goal with H : IEq _ _ (tPack _ _ _) _ |- _ => inversion H; subst end.
    destruct (IHc _ _ _ ltac:(eassumption)) as (c' & Hc' & Hcc).
    destruct (IHb _ _ _ ltac:(eassumption)) as (b' & Hb' & Hbb).
    match goal with G : GIEq _ _ _ _ _ |- _ =>
      destruct (C1_GIEq_simc _ _ _ _ _ _ G (IHa _ _ _)) as (a' & Ha' & Ga' & Hca) end.
    exists (subst_tm (b' .: a' ..) c'). split.
    + constructor; assumption.
    + eapply IEq_subst; [exact Hcc|].
      intros [|[|j]] ℓi hi hs.
      * unfold elookup in hi. simpl in hi. injection hi as <-. simpl. exact Hbb.
      * unfold elookup in hi. simpl in hi. injection hi as <-. simpl. apply Hca. exact hs.
      * simpl. eapply I_Var; [exact hi|exact hs].
  - (* IndZero *)
    inversion HC; subst.
    match goal with H : IEq _ _ tZero _ |- _ => inversion H; subst end.
    destruct (IHa _ _ _ ltac:(eassumption)) as (a' & Ha' & Haa).
    exists a'. split; [constructor; assumption|exact Haa].
  - (* IndSuc *)
    inversion HC; subst.
    match goal with H : IEq _ _ (tSuc _) _ |- _ => inversion H; subst end.
    destruct (IHa _ _ _ ltac:(eassumption)) as (a' & Ha' & Haa).
    destruct (IHb _ _ _ ltac:(eassumption)) as (b' & Hb' & Hbb).
    destruct (IHc _ _ _ ltac:(eassumption)) as (c' & Hc' & Hcc).
    exists (subst_tm (tInd ℓ a' b' c' .: c' ..) b'). split.
    + constructor; assumption.
    + eapply IEq_subst; [exact Hbb|].
      intros [|[|j]] ℓi hi hs.
      * unfold elookup in hi. simpl in hi. injection hi as <-. simpl.
        econstructor; eassumption.
      * unfold elookup in hi. simpl in hi. injection hi as <-. simpl. exact Hcc.
      * simpl. eapply I_Var; [exact hi|exact hs].
  - (* SeqTT *)
    inversion HC; subst.
    match goal with H : IEq _ _ tTT _ |- _ => inversion H; subst end.
    destruct (IHb _ _ _ ltac:(eassumption)) as (b' & Hb' & Hbb).
    exists b'. split; [constructor; assumption|exact Hbb].
Qed.
Lemma IEq_sim Ξ ℓ a b : IEq Ξ ℓ a b -> forall a', a ⇒ a' -> exists b', b ⇒ b' /\ IEq Ξ ℓ a' b'.
Proof. intros h a' hp. exact (C1_sim_aux a a' hp Ξ ℓ b h). Qed.
Lemma IEq_sim_rtc Ξ ℓ a b : IEq Ξ ℓ a b -> forall a', a ⇒* a' -> exists b', b ⇒* b' /\ IEq Ξ ℓ a' b'.
Proof.
  intros h a' hr. revert b h.
  induction hr as [a | a a1 a2 hp hr ih]; intros b h.
  - exists b. split; [apply rtc_refl|exact h].
  - destruct (IEq_sim _ _ _ _ h _ hp) as (b1 & hb1 & h1).
    destruct (ih _ h1) as (b2 & hb2 & h2).
    exists b2. split; [|exact h2]. eapply rtc_l; eassumption.
Qed.

Lemma C1_G_refl Ξ ℓ' ℓ0 b : (ℓ0 ⊆ ℓ' -> IEq Ξ ℓ' b b) -> GIEq Ξ ℓ' ℓ0 b b.
Proof.
  intros h. destruct (sub_dec ℓ0 ℓ') as [s|s].
  - constructor; [exact s|apply h; exact s].
  - apply GI_InDist; exact s.
Qed.

(* syntactic reflexivity of typed terms *)
Lemma wt_IEq_refl Γ ℓ a A : Γ ⊢ a ; ℓ ∈ A -> forall ℓ', ℓ ⊆ ℓ' -> IEq (c2e Γ) ℓ' a a.
Proof.
  intros H.
  revert Γ ℓ a A H.
  apply (wt_ind (fun Γ ℓ a A _ => forall ℓ', ℓ ⊆ ℓ' -> IEq (c2e Γ) ℓ' a a) (fun Γ _ => True)).
  - intros Γ ℓ0 ℓ i A w iw hl hs ℓ' hℓ.
    eapply I_Var; [apply (lookup_elookup _ _ _ _ hl)|]. eapply sub_trans; [exact hs|exact hℓ].
  - intros Γ i j ℓ ℓ0 A B hA IHA hB IHB ℓ' hℓ.
    constructor; [apply IHA; exact hℓ|apply IHB; exact hℓ].
  - intros Γ ℓ ℓ0 ℓ1 A a B i hP IHP ha IHa ℓ' hℓ.
    constructor. apply IHa; exact hℓ.
  - intros Γ ℓ ℓ0 a A B b ha IHa hb IHb ℓ' hℓ.
    constructor; [apply IHa; exact hℓ|].
    apply C1_G_refl. intros h. apply IHb; exact h.
  - intros Γ ℓ ℓ0 a A B i ha IHa hB IHB hc ℓ' hℓ.
    apply IHa; exact hℓ.
  - intros Γ ℓ w iw ℓ' hℓ. constructor.
  - intros Γ ℓ a ha IHa ℓ' hℓ. constructor. apply IHa; exact hℓ.
  - intros Γ ℓ ℓ0 a b c A ℓA i hs hA IHA ha IHa hb IHb hc IHc ℓ' hℓ.
    assert (hs' : ℓ0 ⊆ ℓ') by (eapply sub_trans; eassumption).
    constructor; [exact hs'|apply IHa; exact hs'|apply IHb; exact hs'|apply IHc; exact hs'].
  - intros Γ ℓ i w iw ℓ' hℓ. constructor.
  - intros Γ ℓ i w iw ℓ' hℓ. constructor.
  - intros Γ ℓ i w iw ℓ' hℓ. constructor.
  - intros Γ ℓ ℓ0 ℓ1 i a A ha IHa hA IHA ℓ' hℓ. constructor.
  - intros Γ ℓ a ℓ0 A ha IHa ℓ' hℓ. constructor.
  - intros Γ ℓ ℓ0 a b A i hs ha IHa hb IHb ℓ' hℓ.
    assert (hs' : ℓ0 ⊆ ℓ') by (eapply sub_trans; eassumption).
    constructor; [exact hs'|apply IHa; exact hs'|apply IHb; exact hs'].
  - intros Γ t a b p A i j C ℓ ℓp ℓT ℓ0 ℓ1 h1 h2 ha IHa hb IHb hA IHA hp IHp hC IHC ht IHt ℓ' hℓ.
    assert (hs' : ℓp ⊆ ℓ') by (eapply sub_trans; eassumption).
    constructor; [exact hs'|apply IHt; exact hℓ|apply IHp; exact hs'].
  - intros Γ i j ℓ ℓ0 A B hA IHA hB IHB ℓ' hℓ.
    constructor; [apply IHA; exact hℓ|apply IHB; exact hℓ].
  - intros Γ ℓ ℓ0 a A b B ℓT i ha IHa hb IHb hS IHS ℓ' hℓ.
    constructor; [|apply IHb; exact hℓ].
    apply C1_G_refl. intros h. apply IHa; exact h.
  - intros Γ ℓ ℓp ℓ0 a b ℓT A B C i j k hs hA IHA hB IHB ha IHa hb IHb hC IHC ℓ' hℓ.
    assert (hs' : ℓp ⊆ ℓ') by (eapply sub_trans; eassumption).
    constructor; [exact hs'|apply IHa; exact hs'|apply IHb; exact hℓ].
  - intros Γ ℓ w iw ℓ' hℓ. constructor.
  - intros Γ ℓ i w iw ℓ' hℓ. constructor.
  - intros Γ ℓ ℓ0 ℓC a b C i hs ha IHa hb IHb hC IHC ℓ' hℓ.
    assert (hs' : ℓ0 ⊆ ℓ') by (eapply sub_trans; eassumption).
    constructor; [exact hs'|apply IHa; exact hs'|apply IHb; exact hℓ].
  - exact I.
  - intros; exact I.
Qed.
(* iconv facts *)
Lemma iconv_refl_IEq Ξ ℓ a : IEq Ξ ℓ a a -> iconv Ξ ℓ a a.
Proof. intros h. exists a, a. repeat split; try apply rtc_refl; assumption. Qed.
Lemma iconv_sym Ξ ℓ a b : iconv Ξ ℓ a b -> iconv Ξ ℓ b a.
Proof.
  intros (c0 & c1 & h0 & h1 & h). exists c1, c0. repeat split; auto using IEq_sym.
Qed.
Lemma iconv_red Ξ ℓ a b a' b' : iconv Ξ ℓ a b -> a ⇒* a' -> b ⇒* b' -> iconv Ξ ℓ a' b'.
Proof.
  intros (c0 & c1 & h0 & h1 & h) ha hb.
  destruct (rtc_Par_confluence _ _ _ h0 ha) as (e0 & q0 & q1).
  destruct (IEq_sim_rtc _ _ _ _ h _ q0) as (e1 & r0 & r1).
  destruct (rtc_Par_confluence b e1 b' (stdpp.relations.rtc_trans _ _ _ h1 r0) hb) as (f & s0 & s1).
  destruct (IEq_sim_rtc _ _ _ _ (IEq_sym _ _ _ _ r1) _ s0) as (g & t0 & t1).
  exists g, f. repeat split.
  - eapply stdpp.relations.rtc_trans; eauto.
  - exact s1.
  - apply IEq_sym. exact t1.
Qed.
Lemma iconv_expand Ξ ℓ a b a0 b0 : iconv Ξ ℓ a b -> a0 ⇒* a -> b0 ⇒* b -> iconv Ξ ℓ a0 b0.
Proof.
  intros (c0 & c1 & h0 & h1 & h) ha hb. exists c0, c1. repeat split; auto;
  eapply stdpp.relations.rtc_trans; eauto.
Qed.
Lemma iconv_trans Ξ ℓ a b c : iconv Ξ ℓ a b -> iconv Ξ ℓ b c -> iconv Ξ ℓ a c.
Proof.
  intros (c0 & c1 & h0 & h1 & h) (d0 & d1 & k0 & k1 & k).
  destruct (rtc_Par_confluence b c1 d0 h1 k0) as (e & q0 & q1).
  destruct (IEq_sim_rtc _ _ _ _ (IEq_sym _ _ _ _ h) _ q0) as (x & r0 & r1).
  destruct (IEq_sim_rtc _ _ _ _ k _ q1) as (y & s0 & s1).
  exists x, y. repeat split.
  - eapply stdpp.relations.rtc_trans; eauto.
  - eapply stdpp.relations.rtc_trans; eauto.
  - eapply IEq_trans; [apply IEq_sym; exact r1 | exact s1].
Qed.
Lemma iconv_subst Ξ ℓ a b : iconv Ξ ℓ a b -> forall Δ (σ τ : nat -> tm),
  (forall i ℓi, elookup i Ξ ℓi -> ℓi ⊆ ℓ -> IEq Δ ℓ (σ i) (τ i)) ->
  iconv Δ ℓ (subst_tm σ a) (subst_tm τ b).
Proof.
  intros (c0 & c1 & h0 & h1 & h) Δ σ τ hs.
  exists (subst_tm σ c0), (subst_tm τ c1). repeat split.
  - apply rtc_Par_subst_same; auto.
  - apply rtc_Par_subst_same; auto.
  - eapply IEq_subst; eauto.
Qed.
(* ================= PART D: the model ================= *)
Definition ARel := tm -> Prop.

Inductive NatRel : tm -> Prop :=
| NR_Zero t : t ⇒* tZero -> NatRel t
| NR_Suc t t' : t ⇒* tSuc t' -> NatRel t' -> NatRel t.

(* strict reflexivity of a closed term at level ℓ (and every larger level) *)
Definition Refl (ℓ : T) (t : tm) : Prop := forall ℓ', ℓ ⊆ ℓ' -> IEq nil ℓ' t t.
Definition Val (ℓ : T) (R : ARel) (t : tm) : Prop := R t /\ Refl ℓ t.

Definition PiRel ℓ0 (RA : ARel) (RB : tm -> ARel) : ARel :=
  fun f => exists f0, f ⇒* tAbs ℓ0 f0 /\ forall b, Val ℓ0 RA b -> RB b (subst_tm (b ..) f0).
Definition SigRel ℓ0 (RA : ARel) (RB : tm -> ARel) : ARel :=
  fun t => exists a b, t ⇒* tPack ℓ0 a b /\ Val ℓ0 RA a /\ RB a b.
Definition EqRel ℓ0 (a b : tm) : ARel :=
  fun t => t ⇒* tRefl /\ iconv nil ℓ0 a b.

Inductive InterpExt (n : nat) (rec : nat -> tm -> ARel -> Prop) : tm -> ARel -> Prop :=
| IE_Void A : A ⇒* tVoid -> InterpExt n rec A (fun _ => False)
| IE_Unit A : A ⇒* tUnit -> InterpExt n rec A (fun t => t ⇒* tTT)
| IE_Nat A : A ⇒* tNat -> InterpExt n rec A NatRel
| IE_Univ A m : m < n -> A ⇒* tUniv m -> InterpExt n rec A (fun B => exists R, rec m B R)
| IE_Eq A ℓ0 a b : A ⇒* tEq ℓ0 a b -> Refl ℓ0 a -> Refl ℓ0 b ->
    InterpExt n rec A (EqRel ℓ0 a b)
| IE_Pi A ℓ0 A0 B0 RA (RB : tm -> ARel) :
    A ⇒* tPi ℓ0 A0 B0 -> InterpExt n rec A0 RA ->
    (forall b, Val ℓ0 RA b -> InterpExt n rec (subst_tm (b ..) B0) (RB b)) ->
    InterpExt n rec A (PiRel ℓ0 RA RB)
| IE_Sig A ℓ0 A0 B0 RA (RB : tm -> ARel) :
    A ⇒* tSig ℓ0 A0 B0 -> InterpExt n rec A0 RA ->
    (forall a, Val ℓ0 RA a -> InterpExt n rec (subst_tm (a ..) B0) (RB a)) ->
    InterpExt n rec A (SigRel ℓ0 RA RB).

Fixpoint IntLt (n : nat) : nat -> tm -> ARel -> Prop :=
  match n with
  | 0 => fun _ _ _ => False
  | S n => fun m => if Nat.eqb m n then InterpExt n (IntLt n) else IntLt n m
  end.

Definition Interp (n : nat) : tm -> ARel -> Prop := InterpExt n (IntLt n).
Definition SemTy (A : tm) (R : ARel) : Prop := exists n, Interp n A R.

Lemma D1_lt_S n m : m <> n -> (m < S n <-> m < n).
Proof.
  intros h. rewrite PeanoNat.Nat.lt_succ_r. split; [intros h1; apply PeanoNat.Nat.lt_eq_cases in h1; destruct h1 as [h1|h1]; [exact h1 | contradiction] | apply PeanoNat.Nat.lt_le_incl].
Qed.
Lemma IntLt_spec n m B R : IntLt n m B R <-> (m < n /\ Interp m B R).
Proof.
  induction n as [|n0 IH].
  - cbn [IntLt]. split; [intros [] | intros [h _]; exfalso; exact (PeanoNat.Nat.nlt_0_r _ h)].
  - cbn [IntLt]. destruct (PeanoNat.Nat.eqb_spec m n0) as [->|hne].
    + unfold Interp. split; [intros h; split; [apply PeanoNat.Nat.lt_succ_diag_r | exact h] | intros [_ h]; exact h].
    + rewrite IH. rewrite (D1_lt_S _ _ hne). split; intros [h1 h2]; split; auto.
Qed.

Lemma Interp_mono n m A R : n <= m -> Interp n A R -> Interp m A R.
Proof.
  intros hnm H. unfold Interp in H |- *. induction H.
  - apply IE_Void; auto.
  - apply IE_Unit; auto.
  - apply IE_Nat; auto.
  - assert (e : (fun B => exists R0, IntLt n m0 B R0) = (fun B => exists R0, IntLt m m0 B R0)).
    { extensionality B. apply propositional_extensionality.
      split; intros [R0 h]; exists R0; rewrite IntLt_spec in h; rewrite IntLt_spec; destruct h as [h1 h2].
      - split; [exact (PeanoNat.Nat.lt_le_trans _ _ _ h1 hnm) | exact h2].
      - split; [assumption | exact h2]. }
    rewrite e. apply IE_Univ with (m := m0); [exact (PeanoNat.Nat.lt_le_trans _ _ _ H hnm) | assumption].
  - apply IE_Eq; auto.
  - eapply IE_Pi; eauto.
  - eapply IE_Sig; eauto.
Qed.

(* expansion: types *)
Lemma InterpExt_expand n rec A R : InterpExt n rec A R -> forall A0, A0 ⇒* A -> InterpExt n rec A0 R.
Proof.
  intros H A0 h. destruct H;
  [ apply IE_Void | apply IE_Unit | apply IE_Nat | eapply IE_Univ; [eassumption|] | apply IE_Eq; try assumption
  | eapply IE_Pi; try eassumption | eapply IE_Sig; try eassumption ];
  try (eapply stdpp.relations.rtc_trans; eassumption).
Qed.
Lemma Interp_expand n A R A0 : Interp n A R -> A0 ⇒* A -> Interp n A0 R.
Proof. intros; eapply InterpExt_expand; eauto. Qed.
Lemma SemTy_expand A R A0 : SemTy A R -> A0 ⇒* A -> SemTy A0 R.
Proof. intros [n h] hr. exists n. eapply Interp_expand; eauto. Qed.

(* expansion: members *)
Lemma D1_NatRel_exp t t' : t ⇒* t' -> NatRel t' -> NatRel t.
Proof.
  intros h H. destruct H as [t0 H | t0 t1 H H1].
  - apply NR_Zero. eapply stdpp.relations.rtc_trans; eassumption.
  - eapply NR_Suc; [|eassumption]. eapply stdpp.relations.rtc_trans; eassumption.
Qed.
Lemma D1_rec_exp n m B B' R : IntLt n m B' R -> B ⇒* B' -> IntLt n m B R.
Proof.
  intros H h. rewrite IntLt_spec in H; rewrite IntLt_spec. destruct H as [h1 h2]. split; auto.
  eapply Interp_expand; eauto.
Qed.
Lemma Interp_exp_mem n A R : Interp n A R -> forall t t', t ⇒* t' -> R t' -> R t.
Proof.
  intros H t t' h hr. unfold Interp in H. destruct H.
  - exact hr.
  - eapply stdpp.relations.rtc_trans; eassumption.
  - eapply D1_NatRel_exp; eassumption.
  - destruct hr as [R0 hr]. exists R0. eapply D1_rec_exp; eassumption.
  - destruct hr as [h1 h2]. split; [eapply stdpp.relations.rtc_trans; eassumption | exact h2].
  - destruct hr as (f0 & h1 & h2). exists f0. split; [eapply stdpp.relations.rtc_trans; eassumption | exact h2].
  - destruct hr as (a & b & h1 & h2 & h3). exists a, b. split; [eapply stdpp.relations.rtc_trans; eassumption | auto].
Qed.
Lemma SemTy_exp_mem A R : SemTy A R -> forall t t', t ⇒* t' -> R t' -> R t.
Proof. intros [n h]; eapply Interp_exp_mem; eauto. Qed.

(* Refl is closed under forward reduction *)
Lemma Refl_red ℓ t t' : Refl ℓ t -> t ⇒* t' -> Refl ℓ t'.
Proof.
  intros h hr ℓ' hl. destruct (IEq_sim_rtc _ _ _ _ (h ℓ' hl) _ hr) as (b & _ & hb).
  eapply IEq_trans; [exact hb | apply IEq_sym; exact hb].
Qed.

(* inversions on syntactic shapes *)
Ltac D1_inv_mis :=
  match goal with
  | h : tVoid ⇒* _ |- _ => apply rtc_inv_void in h; discriminate h
  | h : tUnit ⇒* _ |- _ => apply rtc_inv_unit in h; discriminate h
  | h : tNat ⇒* _ |- _ => apply rtc_inv_nat in h; discriminate h
  | h : tUniv _ ⇒* _ |- _ => apply rtc_inv_univ in h; discriminate h
  | h : tEq _ _ _ ⇒* _ |- _ => apply rtc_inv_eq in h; destruct h as (?&?&h&?&?); discriminate h
  | h : tPi _ _ _ ⇒* _ |- _ => apply rtc_inv_pi in h; destruct h as (?&?&h&?&?); discriminate h
  | h : tSig _ _ _ ⇒* _ |- _ => apply rtc_inv_sig in h; destruct h as (?&?&h&?&?); discriminate h
  end.

Lemma interp_void n R : Interp n tVoid R -> R = (fun _ => False).
Proof. intros H. inversion H; subst; try reflexivity; exfalso; D1_inv_mis. Qed.
Lemma interp_unit n R : Interp n tUnit R -> R = (fun t => t ⇒* tTT).
Proof. intros H. inversion H; subst; try reflexivity; exfalso; D1_inv_mis. Qed.
Lemma interp_nat n R : Interp n tNat R -> R = NatRel.
Proof. intros H. inversion H; subst; try reflexivity; exfalso; D1_inv_mis. Qed.
Lemma interp_univ n m R : Interp n (tUniv m) R -> R = (fun B => exists R0, IntLt n m B R0).
Proof.
  intros H. inversion H; subst; try (exfalso; D1_inv_mis; fail).
  apply rtc_inv_univ in H1. injection H1 as <-. reflexivity.
Qed.
Lemma interp_eq n ℓ0 a b R : Interp n (tEq ℓ0 a b) R ->
  exists a' b', a ⇒* a' /\ b ⇒* b' /\ Refl ℓ0 a' /\ Refl ℓ0 b' /\ R = EqRel ℓ0 a' b'.
Proof.
  intros H. inversion H; subst; try (exfalso; D1_inv_mis; fail).
  apply rtc_inv_eq in H0. destruct H0 as (a' & b' & e & h1 & h2). injection e as e1 e2 e3; subst.
  exists a', b'. repeat split; auto.
Qed.
Lemma interp_pi n ℓ0 A B R : Interp n (tPi ℓ0 A B) R ->
  exists RA RB, R = PiRel ℓ0 RA RB /\ Interp n A RA /\
    (forall b, Val ℓ0 RA b -> Interp n (subst_tm (b ..) B) (RB b)).
Proof.
  intros H. inversion H; subst; try (exfalso; D1_inv_mis; fail).
  apply rtc_inv_pi in H0. destruct H0 as (A' & B' & e & h1 & h2). injection e as e1 e2 e3; subst.
  exists RA, RB. repeat split.
  - eapply Interp_expand; eauto.
  - intros b hb. eapply InterpExt_expand; [eauto |]. apply rtc_Par_subst_same; auto.
Qed.
Lemma interp_sig n ℓ0 A B R : Interp n (tSig ℓ0 A B) R ->
  exists RA RB, R = SigRel ℓ0 RA RB /\ Interp n A RA /\
    (forall a, Val ℓ0 RA a -> Interp n (subst_tm (a ..) B) (RB a)).
Proof.
  intros H. inversion H; subst; try (exfalso; D1_inv_mis; fail).
  apply rtc_inv_sig in H0. destruct H0 as (A' & B' & e & h1 & h2). injection e as e1 e2 e3; subst.
  exists RA, RB. repeat split.
  - eapply Interp_expand; eauto.
  - intros b hb. eapply InterpExt_expand; [eauto |]. apply rtc_Par_subst_same; auto.
Qed.

(* constructors / universe helpers *)
Lemma interp_void_intro n : Interp n tVoid (fun _ => False).
Proof. apply IE_Void, rtc_refl. Qed.
Lemma interp_unit_intro n : Interp n tUnit (fun t => t ⇒* tTT).
Proof. apply IE_Unit, rtc_refl. Qed.
Lemma interp_nat_intro n : Interp n tNat NatRel.
Proof. apply IE_Nat, rtc_refl. Qed.
(* tUniv m is a type in universe S m; its members are exactly the types of level m *)
Lemma univ_intro m B R : Interp m B R -> exists R0, SemTy (tUniv m) R0 /\ R0 B.
Proof.
  intros H. exists (fun B => exists R, IntLt (S m) m B R). split.
  - exists (S m). apply IE_Univ with (m := m); [apply PeanoNat.Nat.lt_succ_diag_r | apply rtc_refl].
  - exists R. apply IntLt_spec. split; [apply PeanoNat.Nat.lt_succ_diag_r | exact H].
Qed.
Lemma univ_intro_univ m : exists R0, SemTy (tUniv (S m)) R0 /\ R0 (tUniv m).
Proof.
  apply (univ_intro (S m) (tUniv m) (fun B => exists R0, IntLt (S m) m B R0)).
  apply IE_Univ with (m := m); [apply PeanoNat.Nat.lt_succ_diag_r | apply rtc_refl].
Qed.
Lemma univ_elim m R0 B : SemTy (tUniv m) R0 -> R0 B -> exists R, Interp m B R.
Proof.
  intros [n h] hb. apply interp_univ in h. subst R0. destruct hb as [R hb].
  apply IntLt_spec in hb. destruct hb as [_ hb]. eauto.
Qed.

(* the generic equivalence-respecting uniqueness lemma *)
Section CS.
Variable E : tm -> tm -> Prop.
Hypothesis E_red : forall X Y X' Y', E X Y -> X ⇒* X' -> Y ⇒* Y' -> E X' Y'.
Hypothesis E_void_unit : ~ E tVoid tUnit.
Hypothesis E_void_nat : ~ E tVoid tNat.
Hypothesis E_void_univ : forall m, ~ E tVoid (tUniv m).
Hypothesis E_void_eq : forall ℓ a b, ~ E tVoid (tEq ℓ a b).
Hypothesis E_void_pi : forall ℓ A B, ~ E tVoid (tPi ℓ A B).
Hypothesis E_void_sig : forall ℓ A B, ~ E tVoid (tSig ℓ A B).
Hypothesis E_unit_nat : ~ E tUnit tNat.
Hypothesis E_unit_univ : forall m, ~ E tUnit (tUniv m).
Hypothesis E_unit_eq : forall ℓ a b, ~ E tUnit (tEq ℓ a b).
Hypothesis E_unit_pi : forall ℓ A B, ~ E tUnit (tPi ℓ A B).
Hypothesis E_unit_sig : forall ℓ A B, ~ E tUnit (tSig ℓ A B).
Hypothesis E_nat_univ : forall m, ~ E tNat (tUniv m).
Hypothesis E_nat_eq : forall ℓ a b, ~ E tNat (tEq ℓ a b).
Hypothesis E_nat_pi : forall ℓ A B, ~ E tNat (tPi ℓ A B).
Hypothesis E_nat_sig : forall ℓ A B, ~ E tNat (tSig ℓ A B).
Hypothesis E_univ_eq : forall m ℓ a b, ~ E (tUniv m) (tEq ℓ a b).
Hypothesis E_univ_pi : forall m ℓ A B, ~ E (tUniv m) (tPi ℓ A B).
Hypothesis E_univ_sig : forall m ℓ A B, ~ E (tUniv m) (tSig ℓ A B).
Hypothesis E_eq_pi : forall ℓ a b ℓ' A B, ~ E (tEq ℓ a b) (tPi ℓ' A B).
Hypothesis E_eq_sig : forall ℓ a b ℓ' A B, ~ E (tEq ℓ a b) (tSig ℓ' A B).
Hypothesis E_pi_sig : forall ℓ A B ℓ' A' B', ~ E (tPi ℓ A B) (tSig ℓ' A' B').
(* symmetric versions *)
Hypothesis E_sym : forall X Y, E X Y -> E Y X.
Hypothesis E_univ : forall m m', E (tUniv m) (tUniv m') -> m = m'.
Hypothesis E_eq : forall ℓ a b ℓ' a' b', E (tEq ℓ a b) (tEq ℓ' a' b') ->
   Refl ℓ a -> Refl ℓ b -> Refl ℓ' a' -> Refl ℓ' b' ->
   ℓ = ℓ' /\ (iconv nil ℓ a b <-> iconv nil ℓ a' b').
Hypothesis E_pi : forall ℓ A B ℓ' A' B', E (tPi ℓ A B) (tPi ℓ' A' B') ->
   ℓ = ℓ' /\ E A A' /\ (forall b, Refl ℓ b -> E (subst_tm (b ..) B) (subst_tm (b ..) B')).
Hypothesis E_sig : forall ℓ A B ℓ' A' B', E (tSig ℓ A B) (tSig ℓ' A' B') ->
   ℓ = ℓ' /\ E A A' /\ (forall b, Refl ℓ b -> E (subst_tm (b ..) B) (subst_tm (b ..) B')).


Ltac D1_close := first [eassumption | apply E_sym; eassumption].
Ltac D1_contra := exfalso; first [
  (eapply E_void_unit; D1_close)
  |
  (eapply E_void_nat; D1_close)
  |
  (eapply E_void_univ; D1_close)
  |
  (eapply E_void_eq; D1_close)
  |
  (eapply E_void_pi; D1_close)
  |
  (eapply E_void_sig; D1_close)
  |
  (eapply E_unit_nat; D1_close)
  |
  (eapply E_unit_univ; D1_close)
  |
  (eapply E_unit_eq; D1_close)
  |
  (eapply E_unit_pi; D1_close)
  |
  (eapply E_unit_sig; D1_close)
  |
  (eapply E_nat_univ; D1_close)
  |
  (eapply E_nat_eq; D1_close)
  |
  (eapply E_nat_pi; D1_close)
  |
  (eapply E_nat_sig; D1_close)
  |
  (eapply E_univ_eq; D1_close)
  |
  (eapply E_univ_pi; D1_close)
  |
  (eapply E_univ_sig; D1_close)
  |
  (eapply E_eq_pi; D1_close)
  |
  (eapply E_eq_sig; D1_close)
  |
  (eapply E_pi_sig; D1_close)
  ].


Lemma CS_gen n rec : forall X R, InterpExt n rec X R -> forall Y R', E X Y -> InterpExt n rec Y R' -> R = R'.
Proof.
  intros X R H.
  induction H as [A h | A h | A h | A m hm h | A ℓ0 a b h hra hrb | A ℓ0 A0 B0 RA RB h hA IHA hB IHB | A ℓ0 A0 B0 RA RB h hA IHA hB IHB];
  intros Y R' HE HI;
  inversion HI as [A' h' | A' h' | A' h' | A' m' hm' h' | A' ℓ1 a1 b1 h' hra' hrb' | A' ℓ1 A1 B1 RA' RB' h' hA' hB' | A' ℓ1 A1 B1 RA' RB' h' hA' hB']; subst;
  match goal with
  | hX : ?X ⇒* ?cx, hY : ?Y ⇒* ?cy, HE : E ?X ?Y |- _ =>
      pose proof (E_red _ _ _ _ HE hX hY) as HE'
  end;
  try (D1_contra; fail).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite (E_univ _ _ HE'). reflexivity.
  - destruct (E_eq _ _ _ _ _ _ HE' hra hrb hra' hrb') as [<- hiff].
    apply functional_extensionality; intros t. apply propositional_extensionality. unfold EqRel.
    split; intros [h1 h2]; split; auto; apply hiff; auto.
  - destruct (E_pi _ _ _ _ _ _ HE') as (<- & hAA & hBB).
    pose proof (IHA _ _ hAA hA') as eA. subst RA'.
    apply functional_extensionality; intros f. apply propositional_extensionality. unfold PiRel.
    assert (eB : forall b, Val ℓ0 RA b -> RB b = RB' b).
    { intros b hb. eapply IHB; [exact hb | apply hBB; exact (proj2 hb) | apply hB'; exact hb]. }
    split; intros (f0 & h1 & h2); exists f0; split; auto; intros b hb.
    + rewrite <- (eB b hb). auto.
    + rewrite (eB b hb). auto.
  - destruct (E_sig _ _ _ _ _ _ HE') as (<- & hAA & hBB).
    pose proof (IHA _ _ hAA hA') as eA. subst RA'.
    apply functional_extensionality; intros f. apply propositional_extensionality. unfold SigRel.
    assert (eB : forall b, Val ℓ0 RA b -> RB b = RB' b).
    { intros b hb. eapply IHB; [exact hb | apply hBB; exact (proj2 hb) | apply hB'; exact hb]. }
    split; intros (a & b & h1 & h2 & h3); refine (ex_intro _ a (ex_intro _ b (conj h1 (conj h2 _)))).
    + rewrite <- (eB a h2). auto.
    + rewrite (eB a h2). auto.
Qed.
End CS.

(* instance 1: joinability => uniqueness of interpretation *)
Lemma D1_join_red X Y X' Y' : (exists Z, X ⇒* Z /\ Y ⇒* Z) -> X ⇒* X' -> Y ⇒* Y' ->
  exists Z, X' ⇒* Z /\ Y' ⇒* Z.
Proof.
  intros (Z & h1 & h2) hx hy.
  destruct (rtc_Par_confluence _ _ _ h1 hx) as (W & w1 & w2).
  destruct (rtc_Par_confluence _ _ _ h2 hy) as (V & v1 & v2).
  destruct (rtc_Par_confluence _ _ _ w1 v1) as (U & u1 & u2).
  exists U. split; eapply stdpp.relations.rtc_trans; eauto.
Qed.
Definition D1_J (X Y : tm) : Prop := exists Z, X ⇒* Z /\ Y ⇒* Z.
Ltac D1_dis :=
  repeat intro; unfold D1_J in *; match goal with h : ex _ |- _ => destruct h as (Z & h1 & h2);
  first [ apply rtc_inv_void in h1 | apply rtc_inv_unit in h1 | apply rtc_inv_nat in h1
        | apply rtc_inv_univ in h1
        | apply rtc_inv_eq in h1; destruct h1 as (?&?&h1&?&?)
        | apply rtc_inv_pi in h1; destruct h1 as (?&?&h1&?&?)
        | apply rtc_inv_sig in h1; destruct h1 as (?&?&h1&?&?) ];
  subst; D1_inv_mis end.

Lemma D1_J_red : forall X Y X' Y', D1_J X Y -> X ⇒* X' -> Y ⇒* Y' -> D1_J X' Y'.
Proof. intros X Y X' Y' h hx hy. exact (D1_join_red _ _ _ _ h hx hy). Qed.
Lemma D1_J_sym : forall X Y, D1_J X Y -> D1_J Y X.
Proof. intros X Y (Z & h1 & h2). exists Z; auto. Qed.
Lemma D1_J_univ : forall m m', D1_J (tUniv m) (tUniv m') -> m = m'.
Proof.
  intros m m' (Z & h1 & h2). apply rtc_inv_univ in h1. subst. apply rtc_inv_univ in h2. congruence.
Qed.
Lemma D1_J_eq : forall ℓ a b ℓ' a' b', D1_J (tEq ℓ a b) (tEq ℓ' a' b') ->
   Refl ℓ a -> Refl ℓ b -> Refl ℓ' a' -> Refl ℓ' b' ->
   ℓ = ℓ' /\ (iconv nil ℓ a b <-> iconv nil ℓ a' b').
Proof.
  intros ℓ a b ℓ' a' b' (Z & h1 & h2) _ _ _ _.
  apply rtc_inv_eq in h1. destruct h1 as (a1 & b1 & -> & h1a & h1b).
  apply rtc_inv_eq in h2. destruct h2 as (a2 & b2 & e & h2a & h2b).
  injection e as e1 e2 e3. subst. split; [reflexivity|]. split; intros hc.
  - eapply iconv_expand; [eapply iconv_red; [exact hc | exact h1a | exact h1b] | exact h2a | exact h2b].
  - eapply iconv_expand; [eapply iconv_red; [exact hc | exact h2a | exact h2b] | exact h1a | exact h1b].
Qed.
Lemma D1_J_pi : forall ℓ A B ℓ' A' B', D1_J (tPi ℓ A B) (tPi ℓ' A' B') ->
   ℓ = ℓ' /\ D1_J A A' /\ (forall b, Refl ℓ b -> D1_J (subst_tm (b ..) B) (subst_tm (b ..) B')).
Proof.
  intros ℓ A B ℓ' A' B' (Z & h1 & h2).
  apply rtc_inv_pi in h1. destruct h1 as (a1 & b1 & -> & h1a & h1b).
  apply rtc_inv_pi in h2. destruct h2 as (a2 & b2 & e & h2a & h2b).
  injection e as e1 e2 e3. subst. repeat split.
  - eexists; split; eassumption.
  - intros b _. eexists. split; apply rtc_Par_subst_same; eassumption.
Qed.
Lemma D1_J_sig : forall ℓ A B ℓ' A' B', D1_J (tSig ℓ A B) (tSig ℓ' A' B') ->
   ℓ = ℓ' /\ D1_J A A' /\ (forall b, Refl ℓ b -> D1_J (subst_tm (b ..) B) (subst_tm (b ..) B')).
Proof.
  intros ℓ A B ℓ' A' B' (Z & h1 & h2).
  apply rtc_inv_sig in h1. destruct h1 as (a1 & b1 & -> & h1a & h1b).
  apply rtc_inv_sig in h2. destruct h2 as (a2 & b2 & e & h2a & h2b).
  injection e as e1 e2 e3. subst. repeat split.
  - eexists; split; eassumption.
  - intros b _. eexists. split; apply rtc_Par_subst_same; eassumption.
Qed.

Lemma Interp_det n X R R' : Interp n X R -> Interp n X R' -> R = R'.
Proof.
  intros H H'.
  refine (@CS_gen D1_J D1_J_red  ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) ltac:(D1_dis) D1_J_sym D1_J_univ D1_J_eq D1_J_pi D1_J_sig n (IntLt n) X R H X R' (ex_intro _ X (conj (rtc_refl _ _) (rtc_refl _ _))) H').
Qed.
Lemma SemTy_det X R R' : SemTy X R -> SemTy X R' -> R = R'.
Proof.
  intros [n h] [m h']. eapply Interp_det.
  - eapply Interp_mono; [apply PeanoNat.Nat.le_max_l | exact h].
  - eapply Interp_mono; [apply PeanoNat.Nat.le_max_r | exact h'].
Qed.
(* choice-free packaging of a family of interpretations *)
Lemma interp_family n (P : tm -> Prop) (F : tm -> tm) :
  (forall b, P b -> exists R, Interp n (F b) R) ->
  exists RB : tm -> ARel, forall b, P b -> Interp n (F b) (RB b).
Proof.
  intros H. exists (fun b t => forall R, Interp n (F b) R -> R t). intros b hb.
  destruct (H b hb) as [R0 h0].
  assert (e : (fun t => forall R, Interp n (F b) R -> R t) = R0).
  { apply functional_extensionality; intros t. apply propositional_extensionality. split.
    - intros h. apply h. exact h0.
    - intros h R hR. rewrite (Interp_det _ _ _ _ hR h0). exact h. }
  rewrite e. exact h0.
Qed.
(* instance 2: iconv at level ℓc => equality of interpretations *)
Ltac D2_inv_rtc h :=
  first [ apply rtc_inv_void in h; subst
        | apply rtc_inv_unit in h; subst
        | apply rtc_inv_nat in h; subst
        | apply rtc_inv_univ in h; subst
        | apply rtc_inv_eq in h; destruct h as (?&?&->&?&?)
        | apply rtc_inv_pi in h; destruct h as (?&?&->&?&?)
        | apply rtc_inv_sig in h; destruct h as (?&?&->&?&?) ].

Ltac D2_mis :=
  let c0 := fresh "c0" in let c1 := fresh "c1" in
  let h0 := fresh "h0" in let h1 := fresh "h1" in let h2 := fresh "h2" in
  intros (c0 & c1 & h0 & h1 & h2);
  D2_inv_rtc h0; D2_inv_rtc h1; inversion h2.

Lemma D2_univ ℓc m m' : iconv nil ℓc (tUniv m) (tUniv m') -> m = m'.
Proof.
  intros (c0 & c1 & h0 & h1 & h2). D2_inv_rtc h0. D2_inv_rtc h1. inversion h2. reflexivity.
Qed.

Lemma D2_eq ℓc ℓ a b ℓ' a' b' : iconv nil ℓc (tEq ℓ a b) (tEq ℓ' a' b') ->
   Refl ℓ a -> Refl ℓ b -> Refl ℓ' a' -> Refl ℓ' b' ->
   ℓ = ℓ' /\ (iconv nil ℓ a b <-> iconv nil ℓ a' b').
Proof.
  intros (c0 & c1 & h0 & h1 & h2) ra rb ra' rb'.
  D2_inv_rtc h0. D2_inv_rtc h1. inversion h2; subst.
  rename H7 into hl.
  assert (Ha : iconv nil ℓ' a a').
  { exists x, x1. repeat split; auto.
    eapply IEq_mono; eauto.
    eapply (Refl_red _ a); eauto. apply sub_refl. }
  assert (Hb : iconv nil ℓ' b b').
  { exists x0, x2. repeat split; auto.
    eapply IEq_mono; eauto.
    eapply (Refl_red _ b); eauto. apply sub_refl. }
  split; [reflexivity|]. split; intros hh.
  - eapply iconv_trans; [apply iconv_sym; exact Ha|].
    eapply iconv_trans; [exact hh|exact Hb].
  - eapply iconv_trans; [exact Ha|].
    eapply iconv_trans; [exact hh|apply iconv_sym; exact Hb].
Qed.


Lemma D2_pi_gen ℓc ℓ A0 A1 B0 B1 A A' B B' :
  A ⇒* A0 -> A' ⇒* A1 -> B ⇒* B0 -> B' ⇒* B1 ->
  IEq nil ℓc A0 A1 -> IEq (ℓ :: nil) ℓc B0 B1 ->
  iconv nil ℓc A A' /\ (forall b, Refl ℓ b -> iconv nil ℓc (subst_tm (b ..) B) (subst_tm (b ..) B')).
Proof.
  intros r1 r2 r3 r4 i1 i2. split.
  - exists A0, A1; auto.
  - intros b hb.
    assert (hc : iconv (ℓ :: nil) ℓc B B') by (exists B0, B1; auto).
    eapply (iconv_subst _ _ _ _ hc nil (b ..) (b ..)).
    intros i ℓi hl hs. unfold elookup in hl.
    destruct i; simpl in hl.
    + inversion hl; subst. simpl. apply hb. exact hs.
    + destruct i; discriminate.
Qed.

Lemma D2_pi ℓc ℓ A B ℓ' A' B' : iconv nil ℓc (tPi ℓ A B) (tPi ℓ' A' B') ->
   ℓ = ℓ' /\ iconv nil ℓc A A' /\ (forall b, Refl ℓ b -> iconv nil ℓc (subst_tm (b ..) B) (subst_tm (b ..) B')).
Proof.
  intros (c0 & c1 & h0 & h1 & h2). D2_inv_rtc h0. D2_inv_rtc h1. inversion h2; subst.
  split; [reflexivity|]. eapply D2_pi_gen; eauto.
Qed.

Lemma D2_sig ℓc ℓ A B ℓ' A' B' : iconv nil ℓc (tSig ℓ A B) (tSig ℓ' A' B') ->
   ℓ = ℓ' /\ iconv nil ℓc A A' /\ (forall b, Refl ℓ b -> iconv nil ℓc (subst_tm (b ..) B) (subst_tm (b ..) B')).
Proof.
  intros (c0 & c1 & h0 & h1 & h2). D2_inv_rtc h0. D2_inv_rtc h1. inversion h2; subst.
  split; [reflexivity|]. eapply D2_pi_gen; eauto.
Qed.

Lemma Interp_iconv n X Y R R' ℓc : iconv nil ℓc X Y -> Interp n X R -> Interp n Y R' -> R = R'.
Proof.
  intros hc h1 h2.
  unfold Interp in *.
  eapply (CS_gen (fun X Y => iconv nil ℓc X Y)).
  all: try (intros; D2_mis; fail).
  all: try (intros ? ? ?; D2_mis; fail).
  all: try (intros ? ? ? ?; D2_mis; fail).
  all: try (intros ? ? ? ? ?; D2_mis; fail).
  all: try (intros ? ? ? ? ? ?; D2_mis; fail).
  - intros; eapply iconv_red; eauto.
  - intros; apply iconv_sym; auto.
  - apply D2_univ.
  - apply D2_eq.
  - apply D2_pi.
  - apply D2_sig.
  - exact h1.
  - exact hc.
  - exact h2.
Qed.

Lemma D2_le_total (n m : nat) : n <= m \/ m <= n.
Proof.
  revert m; induction n as [|n IH]; intros m.
  - left. apply le_0_n.
  - destruct m as [|m]; [right; apply le_0_n|].
    destruct (IH m) as [h|h]; [left|right]; apply le_n_S; exact h.
Qed.

Lemma SemTy_iconv X Y R R' ℓc : iconv nil ℓc X Y -> SemTy X R -> SemTy Y R' -> R = R'.
Proof.
  intros hc [n1 h1] [n2 h2].
  destruct (D2_le_total n1 n2) as [h|h].
  - apply (Interp_iconv n2 X Y R R' ℓc hc); [|exact h2]. eapply Interp_mono; eauto.
  - apply (Interp_iconv n1 X Y R R' ℓc hc); [exact h1|]. eapply Interp_mono; eauto.
Qed.
(* ================= PART E: fundamental theorem ================= *)
Definition SubOK (Γ : context) (γ : nat -> tm) : Prop :=
  forall i ℓ A, lookup i Γ ℓ A -> exists R, SemTy (subst_tm γ A) R /\ Val ℓ R (γ i).

Lemma SubOK_cons Γ γ ℓ A R b :
  SubOK Γ γ -> SemTy (subst_tm γ A) R -> Val ℓ R b -> SubOK ((ℓ, A) :: Γ) (b .: γ).
Proof.
  intros h hs hv i ℓ' A' hl. inversion hl; subst.
  - exists R. rewrite subst_shift_cons. split; [exact hs | exact hv].
  - rewrite subst_shift_cons. cbn. apply h. assumption.
Qed.

Lemma SubOK_refl Γ γ i ℓi A : SubOK Γ γ -> lookup i Γ ℓi A -> Refl ℓi (γ i).
Proof. intros h hl. destruct (h _ _ _ hl) as (R & _ & _ & hr). exact hr. Qed.

Lemma E0_refl_sub Γ γ ℓ : SubOK Γ γ ->
  forall i ℓi, elookup i (c2e Γ) ℓi -> ℓi ⊆ ℓ -> IEq nil ℓ (γ i) (γ i).
Proof.
  intros h i ℓi he hs. destruct (elookup_lookup _ _ _ he) as (A & hl).
  exact (SubOK_refl _ _ _ _ _ h hl ℓ hs).
Qed.

(* conv at the typing context, instantiated by a good substitution *)
Lemma conv_subst Γ γ A B : SubOK Γ γ -> conv (c2e Γ) A B ->
  exists ℓc, iconv nil ℓc (subst_tm γ A) (subst_tm γ B).
Proof.
  intros h (ℓc & c0 & c1 & h0 & h1 & hi). exists ℓc.
  exists (subst_tm γ c0), (subst_tm γ c1). repeat split.
  - apply rtc_Par_subst_same; assumption.
  - apply rtc_Par_subst_same; assumption.
  - eapply IEq_subst; [exact hi |]. apply E0_refl_sub; assumption.
Qed.

Lemma wt_refl_subst Γ ℓ a A : Γ ⊢ a ; ℓ ∈ A -> forall γ, SubOK Γ γ -> Refl ℓ (subst_tm γ a).
Proof.
  intros hw γ h ℓ' hl.
  eapply IEq_subst; [exact (wt_IEq_refl _ _ _ _ hw ℓ' hl) |]. apply E0_refl_sub; assumption.
Qed.

Definition FT (Γ : context) (ℓ : T) (a A : tm) : Prop :=
  forall γ, SubOK Γ γ -> exists R, SemTy (subst_tm γ A) R /\ R (subst_tm γ a).
Lemma E1_le_max_l i j : i <= max i j.
Proof. revert j; induction i as [|i IHi]; intros [|j]; cbn; [apply le_n | apply le_0_n | apply le_n | apply le_n_S; apply IHi]. Qed.
Lemma E1_le_max_r i j : j <= max i j.
Proof. revert j; induction i as [|i IHi]; intros [|j]; cbn; [apply le_n | apply le_n | apply le_0_n | apply le_n_S; apply IHi]. Qed.

(* ---- one lemma per typing rule; premises include the sub-derivations and their IHs ---- *)
Lemma ft_var Γ ℓ0 ℓ i A : ⊢ Γ -> lookup i Γ ℓ0 A -> ℓ0 ⊆ ℓ -> FT Γ ℓ (var_tm i) A.
Proof.
  intros _ hl _ γ hs. destruct (hs _ _ _ hl) as (R & hR & hv).
  exists R. split; [exact hR | exact (proj1 hv)].
Qed.

(* shared core of ft_pi / ft_sig *)
Lemma E1_binder Γ i j ℓ ℓ0 A B γ :
  FT Γ ℓ A (tUniv i) -> FT ((ℓ0, A) :: Γ) ℓ B (tUniv j) -> SubOK Γ γ ->
  exists RA RB, Interp (max i j) (subst_tm γ A) RA /\
    (forall b, Val ℓ0 RA b -> Interp (max i j) (subst_tm (b ..) (subst_tm (up_tm_tm γ) B)) (RB b)).
Proof.
  intros IHA IHB hs.
  destruct (IHA γ hs) as (R1 & hU1 & hA1). cbn in hU1.
  destruct (univ_elim _ _ _ hU1 hA1) as (RA & hIA).
  exists RA.
  destruct (interp_family (max i j) (fun b => Val ℓ0 RA b)
     (fun b => subst_tm (b ..) (subst_tm (up_tm_tm γ) B))) as (RB & hRB).
  - intros b hv.
    destruct (IHB (b .: γ) (SubOK_cons _ _ _ _ _ _ hs (ex_intro _ i hIA) hv)) as (R2 & hU2 & hB2).
    cbn in hU2.
    destruct (univ_elim _ _ _ hU2 hB2) as (R & hI).
    exists R. rewrite subst_up_single. eapply Interp_mono; [apply E1_le_max_r | exact hI].
  - exists RB. split; [eapply Interp_mono; [apply E1_le_max_l | exact hIA] | exact hRB].
Qed.

Lemma ft_pi Γ i j ℓ ℓ0 A B :
  Γ ⊢ A ; ℓ ∈ (tUniv i) -> FT Γ ℓ A (tUniv i) ->
  ((ℓ0, A) :: Γ) ⊢ B ; ℓ ∈ (tUniv j) -> FT ((ℓ0, A) :: Γ) ℓ B (tUniv j) ->
  FT Γ ℓ (tPi ℓ0 A B) (tUniv (max i j)).
Proof.
  intros _ IHA _ IHB γ hs.
  destruct (E1_binder _ _ _ _ _ _ _ γ IHA IHB hs) as (RA & RB & hIA & hB).
  destruct (univ_intro (max i j) (tPi ℓ0 (subst_tm γ A) (subst_tm (up_tm_tm γ) B)) (PiRel ℓ0 RA RB)) as (R0 & h0 & h1).
  - eapply IE_Pi; [apply rtc_refl | exact hIA | exact hB].
  - exists R0. split; [exact h0 | exact h1].
Qed.

Lemma ft_abs Γ ℓ ℓ0 ℓ1 A a B i :
  Γ ⊢ (tPi ℓ0 A B) ; ℓ1 ∈ (tUniv i) -> FT Γ ℓ1 (tPi ℓ0 A B) (tUniv i) ->
  ((ℓ0, A) :: Γ) ⊢ a ; ℓ ∈ B -> FT ((ℓ0, A) :: Γ) ℓ a B ->
  FT Γ ℓ (tAbs ℓ0 a) (tPi ℓ0 A B).
Proof.
  intros _ IH1 _ IH2 γ hs.
  destruct (IH1 γ hs) as (R1 & hU & hP). cbn in hU, hP.
  destruct (univ_elim _ _ _ hU hP) as (RP & hIP).
  destruct (interp_pi _ _ _ _ _ hIP) as (RA & RB & -> & hIA & hB).
  exists (PiRel ℓ0 RA RB). split.
  - cbn. exists i. exact hIP.
  - cbn. exists (subst_tm (up_tm_tm γ) a). split; [apply rtc_refl |].
    intros b hv.
    rewrite subst_up_single.
    destruct (IH2 (b .: γ) (SubOK_cons _ _ _ _ _ _ hs (ex_intro _ i hIA) hv)) as (R' & hR' & ha).
    pose proof (hB b hv) as hBb. rewrite subst_up_single in hBb.
    assert (R' = RB b) as ->.
    { eapply SemTy_det; [exact hR' | exists i; exact hBb]. }
    exact ha.
Qed.

Lemma ft_app Γ ℓ ℓ0 a A B b :
  Γ ⊢ a ; ℓ ∈ (tPi ℓ0 A B) -> FT Γ ℓ a (tPi ℓ0 A B) ->
  Γ ⊢ b ; ℓ0 ∈ A -> FT Γ ℓ0 b A ->
  FT Γ ℓ (tApp a ℓ0 b) (B [ b.. ]).
Proof.
  intros _ IH1 H2 IH2 γ hs.
  destruct (IH1 γ hs) as (R & hR & ha). cbn in hR.
  destruct hR as (n & hn).
  destruct (interp_pi _ _ _ _ _ hn) as (RA & RB & -> & hIA & hB).
  destruct (IH2 γ hs) as (R' & hR' & hb).
  assert (R' = RA) as ->.
  { eapply SemTy_det; [exact hR' | exists n; exact hIA]. }
  assert (hv : Val ℓ0 RA (subst_tm γ b)) by (split; [exact hb | exact (wt_refl_subst _ _ _ _ H2 γ hs)]).
  destruct ha as (f0 & hf & hmem).
  pose proof (hmem _ hv) as hm.
  pose proof (hB _ hv) as hBb.
  exists (RB (subst_tm γ b)). split.
  - rewrite subst_single_comm. exists n. exact hBb.
  - cbn. eapply SemTy_exp_mem; [exists n; exact hBb | | exact hm].
    eapply stdpp.relations.rtc_trans; [apply rtc_App_l; exact hf |].
    eapply rtc_l; [| apply rtc_refl].
    apply P_AppAbs; apply Par_refl.
Qed.

Lemma ft_conv Γ ℓ ℓ0 a A B i :
  Γ ⊢ a ; ℓ ∈ A -> FT Γ ℓ a A ->
  Γ ⊢ B ; ℓ0 ∈ (tUniv i) -> FT Γ ℓ0 B (tUniv i) ->
  conv (c2e Γ) A B ->
  FT Γ ℓ a B.
Proof.
  intros _ IH1 _ IH2 hc γ hs.
  destruct (IH1 γ hs) as (RA & hA & ha).
  destruct (IH2 γ hs) as (R2 & hU & hB). cbn in hU.
  destruct (univ_elim _ _ _ hU hB) as (RB & hIB).
  destruct (conv_subst _ _ _ _ hs hc) as (ℓc & hic).
  assert (RA = RB) as ->.
  { eapply SemTy_iconv; [exact hic | exact hA | exists i; exact hIB]. }
  exists RB. split; [exists i; exact hIB | exact ha].
Qed.

Lemma ft_sig Γ i j ℓ ℓ0 A B :
  Γ ⊢ A ; ℓ ∈ (tUniv i) -> FT Γ ℓ A (tUniv i) ->
  ((ℓ0, A) :: Γ) ⊢ B ; ℓ ∈ (tUniv j) -> FT ((ℓ0, A) :: Γ) ℓ B (tUniv j) ->
  FT Γ ℓ (tSig ℓ0 A B) (tUniv (max i j)).
Proof.
  intros _ IHA _ IHB γ hs.
  destruct (E1_binder _ _ _ _ _ _ _ γ IHA IHB hs) as (RA & RB & hIA & hB).
  destruct (univ_intro (max i j) (tSig ℓ0 (subst_tm γ A) (subst_tm (up_tm_tm γ) B)) (SigRel ℓ0 RA RB)) as (R0 & h0 & h1).
  - eapply IE_Sig; [apply rtc_refl | exact hIA | exact hB].
  - exists R0. split; [exact h0 | exact h1].
Qed.

Lemma ft_pack Γ ℓ ℓ0 a A b B ℓT i :
  Γ ⊢ a ; ℓ0 ∈ A -> FT Γ ℓ0 a A ->
  Γ ⊢ b ; ℓ ∈ B[a..] -> FT Γ ℓ b (B[a..]) ->
  Γ ⊢ tSig ℓ0 A B ; ℓT ∈ tUniv i -> FT Γ ℓT (tSig ℓ0 A B) (tUniv i) ->
  FT Γ ℓ (tPack ℓ0 a b) (tSig ℓ0 A B).
Proof.
  intros Ha IHa _ IHb _ IHs γ hs.
  destruct (IHs γ hs) as (RU & hU & hS). cbn in hU, hS.
  destruct (univ_elim _ _ _ hU hS) as (RS & hIS).
  destruct (interp_sig _ _ _ _ _ hIS) as (RA & RB & -> & hIA & hB).
  destruct (IHa γ hs) as (Ra & hRa & ha).
  assert (Ra = RA) as ->.
  { eapply SemTy_det; [exact hRa | exists i; exact hIA]. }
  assert (hv : Val ℓ0 RA (subst_tm γ a)) by (split; [exact ha | exact (wt_refl_subst _ _ _ _ Ha γ hs)]).
  destruct (IHb γ hs) as (R' & hR' & hb).
  rewrite subst_single_comm in hR'.
  assert (R' = RB (subst_tm γ a)) as ->.
  { eapply SemTy_det; [exact hR' | exists i; exact (hB _ hv)]. }
  exists (SigRel ℓ0 RA RB). split.
  - cbn. exists i. exact hIS.
  - cbn. exists (subst_tm γ a), (subst_tm γ b). split; [apply rtc_refl | split; [exact hv | exact hb]].
Qed.

Lemma E1_pack_inv ℓp ℓ0 a b : Refl ℓp (tPack ℓ0 a b) -> Refl ℓp b.
Proof.
  intros h ℓ' hl. pose proof (h ℓ' hl) as h'. inversion h'; subst. assumption.
Qed.

Lemma ft_let Γ ℓ ℓp ℓ0 a b ℓT A B C i j k :
  ℓp ⊆ ℓ ->
  Γ ⊢ A ; ℓT ∈ tUniv j -> FT Γ ℓT A (tUniv j) ->
  (ℓ0, A) :: Γ ⊢ B ; ℓT ∈ tUniv k -> FT ((ℓ0, A) :: Γ) ℓT B (tUniv k) ->
  Γ ⊢ a ; ℓp ∈ tSig ℓ0 A B -> FT Γ ℓp a (tSig ℓ0 A B) ->
  (ℓp, B) :: (ℓ0, A) :: Γ ⊢ b ; ℓ ∈ C[(tPack ℓ0 (var_tm 1) (var_tm 0)) .: (shift >> shift >> var_tm)] ->
  FT ((ℓp, B) :: (ℓ0, A) :: Γ) ℓ b (C[(tPack ℓ0 (var_tm 1) (var_tm 0)) .: (shift >> shift >> var_tm)]) ->
  (ℓp, tSig ℓ0 A B) :: Γ ⊢ C ; ℓT ∈ tUniv i -> FT ((ℓp, tSig ℓ0 A B) :: Γ) ℓT C (tUniv i) ->
  FT Γ ℓ (tLet ℓ0 ℓp a b) (C[a ..]).
Proof.
  intros hp _ IHA _ IHB Ha IHa _ IHb _ IHC γ hs.
  destruct (IHa γ hs) as (RS & hRS & hm). cbn in hRS.
  destruct hRS as (n & hn).
  destruct (interp_sig _ _ _ _ _ hn) as (RA & RB & -> & hIA & hB).
  destruct hm as (a' & b' & hred & hva & hrb).
  assert (hrefl : Refl ℓp b').
  { eapply E1_pack_inv. eapply Refl_red; [exact (wt_refl_subst _ _ _ _ Ha γ hs) | exact hred]. }
  assert (hsem : SemTy (subst_tm γ A) RA) by (exists n; exact hIA).
  pose proof (hB _ hva) as hBa. rewrite subst_up_single in hBa.
  pose proof (SubOK_cons _ _ _ _ _ _ hs hsem hva) as hs1.
  pose proof (SubOK_cons _ _ _ _ _ _ hs1 (ex_intro _ n hBa) (conj hrb hrefl)) as hs2.
  destruct (IHb _ hs2) as (R' & hR' & hb').
  rewrite subst_let_motive in hR'.
  assert (hG : SemTy (subst_tm γ (C [a ..])) R').
  { rewrite subst_single_comm'. eapply SemTy_expand; [exact hR' |].
    apply rtc_subst_0. exact hred. }
  exists R'. split; [exact hG |].
  rewrite <- subst_up2_double in hb'.
  cbn.
  eapply SemTy_exp_mem; [exact hR' | | exact hb'].
  eapply stdpp.relations.rtc_trans; [apply rtc_Let_a; exact hred |].
  eapply rtc_l; [| apply rtc_refl].
  apply P_LetPack; apply Par_refl.
Qed.
Lemma ft_zero Γ ℓ : ⊢ Γ -> FT Γ ℓ tZero tNat.
Proof.
  intros _ γ _. exists NatRel. split.
  - exists 0. apply interp_nat_intro.
  - apply NR_Zero, rtc_refl.
Qed.
Lemma ft_suc Γ ℓ a : Γ ⊢ a ; ℓ ∈ tNat -> FT Γ ℓ a tNat -> FT Γ ℓ (tSuc a) tNat.
Proof.
  intros _ IH γ Hγ. destruct (IH γ Hγ) as (R & [n hn] & hR).
  pose proof (interp_nat _ _ hn) as ->.
  exists NatRel. split.
  - exists n. exact hn.
  - eapply NR_Suc; [apply rtc_refl | exact hR].
Qed.

Lemma E2_up2_IEq Γ γ ℓ' ℓ0 ℓ1 b :
  SubOK Γ γ ->
  IEq (ℓ0 :: ℓ1 :: c2e Γ) ℓ' b b ->
  IEq (ℓ0 :: ℓ1 :: nil) ℓ' (subst_tm (up_tm_tm (up_tm_tm γ)) b) (subst_tm (up_tm_tm (up_tm_tm γ)) b).
Proof.
  intros Hγ hb.
  eapply IEq_subst; [exact hb|].
  intros i ℓi hi hle.
  destruct i as [|[|j]].
  - unfold elookup in hi; cbn in hi; injection hi as <-.
    eapply I_Var; [reflexivity | exact hle].
  - unfold elookup in hi; cbn in hi; injection hi as <-.
    eapply I_Var; [reflexivity | exact hle].
  - assert (hl : elookup j (c2e Γ) ℓi) by exact hi.
    destruct (elookup_lookup _ _ _ hl) as (A & hA).
    pose proof (SubOK_refl _ _ _ _ _ Hγ hA ℓ' hle) as h0.
    change (IEq (ℓ0 :: ℓ1 :: nil) ℓ' (ren_tm S (ren_tm S (γ j))) (ren_tm S (ren_tm S (γ j)))).
    pose proof (IEq_ren nil ℓ' _ _ h0 (ℓ0 :: ℓ1 :: nil) (fun i => S (S i))) as hh.
    rewrite !ren_ren. apply hh.
    intros i0 ? h; exfalso; unfold elookup in h; destruct i0; discriminate.
Qed.

Lemma E2_ind_main Γ ℓ0 a b A γ :
  SubOK Γ γ ->
  Γ ⊢ a ; ℓ0 ∈ A [tZero..] ->
  (exists R, SemTy (subst_tm γ (A [tZero..])) R /\ R (subst_tm γ a)) ->
  (ℓ0, A) :: (ℓ0, tNat) :: Γ ⊢ b ; ℓ0 ∈ A[tSuc (var_tm 0) .: S >> var_tm]⟨S⟩ ->
  FT ((ℓ0, A) :: (ℓ0, tNat) :: Γ) ℓ0 b (A[tSuc (var_tm 0) .: S >> var_tm]⟨S⟩) ->
  Refl ℓ0 (subst_tm γ a) ->
  forall c0, NatRel c0 -> Refl ℓ0 c0 ->
  exists R, SemTy (subst_tm (c0 .: γ) A) R /\
    R (tInd ℓ0 (subst_tm γ a) (subst_tm (up_tm_tm (up_tm_tm γ)) b) c0).
Proof.
  intros Hγ Ha IHa Hb IHb Rfa c0 Nc.
  induction Nc as [t Ht | t t' Ht Nt' IHt]; intros Rft.
  - destruct IHa as (R & HS & HR).
    rewrite subst_single_comm' in HS.
    assert (e0 : subst_tm γ tZero = tZero) by reflexivity. rewrite e0 in HS.
    exists R. split.
    + eapply SemTy_expand; [exact HS|].
      apply rtc_subst_0. exact Ht.
    + eapply SemTy_exp_mem; [exact HS| |exact HR].
      refine (stdpp.relations.rtc_trans _ _ _ (rtc_Ind_c _ _ _ _ _ Ht) _).
      eapply rtc_l; [|apply rtc_refl].
      apply P_IndZero, Par_refl.
  - assert (Rft' : Refl ℓ0 t').
    { pose proof (Refl_red _ _ _ Rft Ht) as h.
      intros ℓ' hl. specialize (h ℓ' hl). inversion h; subst. assumption. }
    destruct (IHt Rft') as (R1 & HS1 & HR1).
    set (r := tInd ℓ0 (subst_tm γ a) (subst_tm (up_tm_tm (up_tm_tm γ)) b) t') in *.
    assert (Rfr : Refl ℓ0 r).
    { intros ℓ' hl. subst r.
      apply I_Ind; [exact hl | exact (Rfa ℓ' hl) | | exact (Rft' ℓ' hl)].
      pose proof (wt_IEq_refl _ _ _ _ Hb ℓ' hl) as hb.
      apply (E2_up2_IEq Γ γ ℓ' ℓ0 ℓ0 b Hγ). exact hb. }
    assert (SOK : SubOK ((ℓ0, A) :: (ℓ0, tNat) :: Γ) (r .: (t' .: γ))).
    { apply (SubOK_cons ((ℓ0, tNat) :: Γ) (t' .: γ) ℓ0 A R1 r).
      - apply (SubOK_cons Γ γ ℓ0 tNat NatRel t'); [exact Hγ| |].
        + exists 0. apply interp_nat_intro.
        + split; [exact Nt' | exact Rft'].
      - exact HS1.
      - split; [exact HR1 | exact Rfr]. }
    destruct (IHb _ SOK) as (R' & HS' & HR').
    rewrite subst_ind_motive in HS'.
    exists R'. split.
    + eapply SemTy_expand; [exact HS'|].
      apply rtc_subst_0. exact Ht.
    + rewrite <- (subst_up2_double b t' r γ) in HR'.
      refine (SemTy_exp_mem _ _ HS' _ _ ?[red] HR').
      refine (stdpp.relations.rtc_trans _ _ _ (rtc_Ind_c _ _ _ _ _ Ht) _).
      eapply rtc_l; [|apply rtc_refl].
      apply P_IndSuc; apply Par_refl.
Qed.

Lemma ft_ind Γ ℓ ℓ0 a b c A ℓA i :
  ℓ0 ⊆ ℓ ->
  (ℓ0, tNat) :: Γ ⊢ A ; ℓA ∈ tUniv i -> FT ((ℓ0, tNat) :: Γ) ℓA A (tUniv i) ->
  Γ ⊢ a ; ℓ0 ∈ A [tZero..] -> FT Γ ℓ0 a (A [tZero..]) ->
  (ℓ0, A) :: (ℓ0, tNat) :: Γ ⊢ b ; ℓ0 ∈ A[tSuc (var_tm 0) .: S >> var_tm]⟨S⟩ ->
  FT ((ℓ0, A) :: (ℓ0, tNat) :: Γ) ℓ0 b (A[tSuc (var_tm 0) .: S >> var_tm]⟨S⟩) ->
  Γ ⊢ c ; ℓ0 ∈ tNat -> FT Γ ℓ0 c tNat ->
  FT Γ ℓ (tInd ℓ0 a b c) (A [c..]).
Proof.
  intros hl _ _ Ha IHa Hb IHb Hc IHc γ Hγ.
  destruct (IHc γ Hγ) as (Rc & [n hn] & hRc).
  pose proof (interp_nat _ _ hn) as ->.
  pose proof (IHa γ Hγ) as IHa'.
  pose proof (E2_ind_main Γ ℓ0 a b A γ Hγ Ha IHa' Hb IHb (wt_refl_subst _ _ _ _ Ha γ Hγ)
    _ hRc (wt_refl_subst _ _ _ _ Hc γ Hγ)) as (R & HS & HR).
  exists R. split.
  - rewrite subst_single_comm'. exact HS.
  - exact HR.
Qed.

Lemma ft_nat Γ ℓ i : ⊢ Γ -> FT Γ ℓ tNat (tUniv i).
Proof.
  intros _ γ _.
  destruct (univ_intro i tNat NatRel (interp_nat_intro i)) as (R0 & h1 & h2).
  exists R0. split; assumption.
Qed.
Lemma ft_univ Γ ℓ i : ⊢ Γ -> FT Γ ℓ (tUniv i) (tUniv (S i)).
Proof.
  intros _ γ _.
  destruct (univ_intro_univ i) as (R0 & h1 & h2).
  exists R0. split; assumption.
Qed.
Lemma ft_void Γ ℓ i : ⊢ Γ -> FT Γ ℓ tVoid (tUniv i).
Proof.
  intros _ γ _.
  destruct (univ_intro i tVoid _ (interp_void_intro i)) as (R0 & h1 & h2).
  exists R0. split; assumption.
Qed.
Lemma ft_absurd Γ ℓ ℓ0 ℓ1 i a A :
  Γ ⊢ a ; ℓ0 ∈ tVoid -> FT Γ ℓ0 a tVoid ->
  Γ ⊢ A ; ℓ1 ∈ tUniv i -> FT Γ ℓ1 A (tUniv i) ->
  FT Γ ℓ (tAbsurd a) A.
Proof.
  intros _ IHa _ IHA γ Hγ.
  destruct (IHa γ Hγ) as (R & [n hn] & hR).
  pose proof (interp_void _ _ hn) as ->.
  exfalso. exact hR.
Qed.
Lemma ft_refl Γ ℓ a ℓ0 A :
  Γ ⊢ a ; ℓ0 ∈ A -> FT Γ ℓ0 a A -> FT Γ ℓ tRefl (tEq ℓ0 a a).
Proof.
  intros Ha _ γ Hγ.
  pose proof (wt_refl_subst _ _ _ _ Ha γ Hγ) as hr.
  exists (EqRel ℓ0 (subst_tm γ a) (subst_tm γ a)). split.
  - exists 0. apply IE_Eq; [apply rtc_refl | exact hr | exact hr].
  - split; [apply rtc_refl|].
    apply iconv_refl_IEq. apply hr. apply sub_refl.
Qed.
Lemma ft_eq Γ ℓ ℓ0 a b A i :
  ℓ0 ⊆ ℓ ->
  Γ ⊢ a ; ℓ0 ∈ A -> FT Γ ℓ0 a A ->
  Γ ⊢ b ; ℓ0 ∈ A -> FT Γ ℓ0 b A ->
  FT Γ ℓ (tEq ℓ0 a b) (tUniv i).
Proof.
  intros _ Ha _ Hb _ γ Hγ.
  pose proof (wt_refl_subst _ _ _ _ Ha γ Hγ) as hra.
  pose proof (wt_refl_subst _ _ _ _ Hb γ Hγ) as hrb.
  assert (hi : Interp i (tEq ℓ0 (subst_tm γ a) (subst_tm γ b)) (EqRel ℓ0 (subst_tm γ a) (subst_tm γ b))).
  { apply IE_Eq; [apply rtc_refl | exact hra | exact hrb]. }
  destruct (univ_intro _ _ _ hi) as (R0 & h1 & h2).
  exists R0. split; assumption.
Qed.
Lemma ft_tt Γ ℓ : ⊢ Γ -> FT Γ ℓ tTT tUnit.
Proof.
  intros _ γ _. exists (fun t => t ⇒* tTT). split.
  - exists 0. apply interp_unit_intro.
  - apply rtc_refl.
Qed.
Lemma ft_unit Γ ℓ i : ⊢ Γ -> FT Γ ℓ tUnit (tUniv i).
Proof.
  intros _ γ _.
  destruct (univ_intro i tUnit _ (interp_unit_intro i)) as (R0 & h1 & h2).
  exists R0. split; assumption.
Qed.
Lemma ft_seq Γ ℓ ℓ0 ℓC a b C i :
  ℓ0 ⊆ ℓ ->
  Γ ⊢ a ; ℓ0 ∈ tUnit -> FT Γ ℓ0 a tUnit ->
  Γ ⊢ b ; ℓ ∈ C[tTT..] -> FT Γ ℓ b (C[tTT..]) ->
  (ℓ0, tUnit) :: Γ ⊢ C ; ℓC ∈ tUniv i -> FT ((ℓ0, tUnit) :: Γ) ℓC C (tUniv i) ->
  FT Γ ℓ (tSeq ℓ0 a b) (C[a..]).
Proof.
  intros _ _ IHa _ IHb _ _ γ Hγ.
  destruct (IHa γ Hγ) as (RU & [n hn] & hRU).
  pose proof (interp_unit _ _ hn) as ->.
  destruct (IHb γ Hγ) as (R' & HS & HR).
  rewrite subst_single_comm' in HS.
  assert (e0 : subst_tm γ tTT = tTT) by reflexivity. rewrite e0 in HS.
  exists R'. split.
  - rewrite subst_single_comm'.
    eapply SemTy_expand; [exact HS|].
    apply rtc_subst_0. exact hRU.
  - refine (SemTy_exp_mem _ _ HS _ _ ?[red] HR).
    refine (stdpp.relations.rtc_trans _ _ _ (rtc_Seq_a _ _ _ _ hRU) _).
    eapply rtc_l; [|apply rtc_refl].
    apply P_SeqTT, Par_refl.
Qed.
Lemma ft_J Γ t a b p A i j C ℓ ℓp ℓT ℓ0 ℓ1 :
  ℓ1 ⊆ ℓ0 -> ℓp ⊆ ℓ ->
  Γ ⊢ a ; ℓ1 ∈ A -> FT Γ ℓ1 a A ->
  Γ ⊢ b ; ℓ1 ∈ A -> FT Γ ℓ1 b A ->
  Γ ⊢ A ; ℓT ∈ (tUniv j) -> FT Γ ℓT A (tUniv j) ->
  Γ ⊢ p ; ℓp ∈ (tEq ℓ0 a b) -> FT Γ ℓp p (tEq ℓ0 a b) ->
  ((ℓp, tEq ℓ0 (ren_tm shift a) (var_tm 0)) :: (ℓ1, A) :: Γ) ⊢ C ; ℓ0 ∈ (tUniv i) ->
  FT ((ℓp, tEq ℓ0 (ren_tm shift a) (var_tm 0)) :: (ℓ1, A) :: Γ) ℓ0 C (tUniv i) ->
  Γ ⊢ t ; ℓ ∈ (C [tRefl .: a ..]) -> FT Γ ℓ t (C [tRefl .: a ..]) ->
  FT Γ ℓ (tJ ℓp t p) (C [p .: b..]).
Proof.
  intros hl1 hlp Ha IHa Hb IHb HA IHA Hp IHp HC IHC Ht IHt γ hγ.
  destruct (IHp γ hγ) as (RE & hRE & hpE).
  cbn in hRE, hpE.
  destruct hRE as [n hn].
  destruct (interp_eq _ _ _ _ _ hn) as (a' & b' & ha' & hb' & hra & hrb & ->).
  assert (hpE' := hpE).
  destruct hpE as [hp1 (c0 & c1 & hc0 & hc1 & hIE)].
  destruct (IHb γ hγ) as (RA & hRA & hbR).
  destruct (IHt γ hγ) as (Rt & hRt & htR).
  rewrite subst_J_refl in hRt.
  assert (hγ1 : SubOK ((ℓ1, A) :: Γ) (subst_tm γ b .: γ)).
  { eapply SubOK_cons; [exact hγ | exact hRA | ].
    split; [exact hbR | eapply wt_refl_subst; eauto]. }
  assert (hty : subst_tm (subst_tm γ b .: γ) (tEq ℓ0 (ren_tm shift a) (var_tm 0))
                = tEq ℓ0 (subst_tm γ a) (subst_tm γ b)).
  { cbn. rewrite subst_shift_cons. reflexivity. }
  assert (hγp : SubOK ((ℓp, tEq ℓ0 (ren_tm shift a) (var_tm 0)) :: (ℓ1, A) :: Γ)
                  (subst_tm γ p .: (subst_tm γ b .: γ))).
  { eapply (SubOK_cons _ _ _ _ (EqRel ℓ0 a' b')); [exact hγ1 | | ].
    - rewrite hty. exists n. exact hn.
    - split; [exact hpE' | eapply wt_refl_subst; eauto]. }
  destruct (IHC _ hγp) as (RC0 & hRC0 & hC0).
  cbn in hRC0.
  destruct (univ_elim _ _ _ hRC0 hC0) as [RC hRC].
  assert (hconv : iconv nil ℓ0 (subst_tm (tRefl .: (subst_tm γ a .: γ)) C)
                               (subst_tm (subst_tm γ p .: (subst_tm γ b .: γ)) C)).
  { exists (subst_tm (tRefl .: (c0 .: γ)) C), (subst_tm (tRefl .: (c1 .: γ)) C).
    split; [|split].
    - apply rtc_subst_1. eapply stdpp.relations.rtc_trans; eauto.
    - eapply stdpp.relations.rtc_trans.
      + apply rtc_subst_0. exact hp1.
      + apply rtc_subst_1. eapply stdpp.relations.rtc_trans; eauto.
    - pose proof (wt_IEq_refl _ _ _ _ HC ℓ0 (sub_refl ℓ0)) as hC.
      eapply IEq_subst; [exact hC|].
      intros k ℓi hl hsub.
      destruct k as [|[|m]].
      + apply I_Refl.
      + exact hIE.
      + unfold elookup in hl. cbn in hl.
        destruct (elookup_lookup m Γ ℓi hl) as [A' hl'].
        pose proof (SubOK_refl Γ γ m ℓi A' hγ hl') as hr.
        exact (hr ℓ0 hsub). }
  assert (hRR : Rt = RC).
  { eapply SemTy_iconv; [exact hconv | exact hRt | ]. exists i. exact hRC. }
  subst Rt.
  exists RC. split.
  - rewrite subst_J_p. exists i. exact hRC.
  - cbn. eapply SemTy_exp_mem; [exists i; exact hRC | | exact htR].
    eapply stdpp.relations.rtc_trans.
    + apply rtc_J_p. exact hp1.
    + apply stdpp.relations.rtc_once. apply P_JRefl. apply Par_refl.
Qed.
Theorem fundamental Γ ℓ a A : Γ ⊢ a ; ℓ ∈ A -> FT Γ ℓ a A.
Proof.
  intros h.
  refine (wt_ind (fun Γ ℓ a A _ => FT Γ ℓ a A) (fun Γ _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ ℓ a A h).
  - intros; eapply ft_var; eauto.
  - intros; eapply ft_pi; eauto.
  - intros; eapply ft_abs; eauto.
  - intros; eapply ft_app; eauto.
  - intros; eapply ft_conv; eauto.
  - intros; eapply ft_zero; eauto.
  - intros; eapply ft_suc; eauto.
  - intros; eapply ft_ind; eauto.
  - intros; eapply ft_nat; eauto.
  - intros; eapply ft_univ; eauto.
  - intros; eapply ft_void; eauto.
  - intros; eapply ft_absurd; eauto.
  - intros; eapply ft_refl; eauto.
  - intros; eapply ft_eq; eauto.
  - intros Γ0 t a0 b p A0 i j C ℓ0 ℓp ℓT ℓ1 ℓ2 H1 H2 w1 ih1 w2 ih2 w3 ih3 w4 ih4 w5 ih5 w6 ih6.
    exact (ft_J Γ0 t a0 b p A0 i j C ℓ0 ℓp ℓT ℓ1 ℓ2 H1 H2 w1 ih1 w2 ih2 w3 ih3 w4 ih4 w5 ih5 w6 ih6).
  - intros; eapply ft_sig; eauto.
  - intros; eapply ft_pack; eauto.
  - intros; eapply ft_let; eauto.
  - intros; eapply ft_tt; eauto.
  - intros; eapply ft_unit; eauto.
  - intros; eapply ft_seq; eauto.
  - intros; exact I.
  - intros; exact I.
Qed.

Theorem consistency a ℓ : ~nil ⊢ a ; ℓ ∈ tVoid.
Proof.
  intros h.
  destruct (fundamental _ _ _ _ h var_tm) as (R & hR & hr).
  - intros i ℓ0 A hl. inversion hl.
  - rewrite subst_id in hr.
    destruct hR as (n & hn).
    change (subst_tm var_tm tVoid) with tVoid in hn.
    pose proof (interp_void _ _ hn) as ->.
    exact hr.
Qed.

End consistency.
