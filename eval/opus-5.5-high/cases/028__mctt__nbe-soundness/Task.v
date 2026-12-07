From Mctt.Core Require Import Base.

From Mctt.Core.Semantic Require Export NbE.

Import Domain_Notations.

From Stdlib Require Import List Lia PeanoNat Wf_nat.

(* ===================== Syn ===================== *)

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
with wf_ctx_sub_mut := Induction for wf_ctx_sub Sort Prop
with wf_exp_mut := Induction for wf_exp Sort Prop
with wf_sub_mut := Induction for wf_sub Sort Prop
with wf_exp_eq_mut := Induction for wf_exp_eq Sort Prop
with wf_sub_eq_mut := Induction for wf_sub_eq Sort Prop
with wf_subtyp_mut := Induction for wf_subtyp Sort Prop.
Combined Scheme syn_mut from wf_ctx_mut, wf_ctx_sub_mut, wf_exp_mut, wf_sub_mut, wf_exp_eq_mut, wf_sub_eq_mut, wf_subtyp_mut.

Lemma wf_ctx_inv : forall Γ A, wf_ctx (A :: Γ) -> wf_ctx Γ /\ exists i, wf_exp Γ (a_typ i) A.
Proof. intros * H; inversion H; subst; eauto. Qed.

Lemma presup_ctx_all :
  (forall Γ, wf_ctx Γ -> True) /\
  (forall Γ Δ, wf_ctx_sub Γ Δ -> wf_ctx Γ /\ wf_ctx Δ) /\
  (forall Γ A M, wf_exp Γ A M -> wf_ctx Γ) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> wf_ctx Γ /\ wf_ctx Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> wf_ctx Γ) /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> wf_ctx Γ /\ wf_ctx Δ) /\
  (forall Γ A A', wf_subtyp Γ A A' -> wf_ctx Γ).
Proof.
  apply (syn_mut (fun Γ _ => True) (fun Γ Δ _ => wf_ctx Γ /\ wf_ctx Δ)
                 (fun Γ A M _ => wf_ctx Γ) (fun Γ Δ σ _ => wf_ctx Γ /\ wf_ctx Δ)
                 (fun Γ A M M' _ => wf_ctx Γ) (fun Γ Δ σ σ' _ => wf_ctx Γ /\ wf_ctx Δ)
                 (fun Γ A A' _ => wf_ctx Γ));
    intros; repeat match goal with
                   | H : _ /\ _ |- _ => destruct H
                   | H : wf_ctx (_ :: _) |- _ => apply wf_ctx_inv in H as [? [? ?]]
                   end;
    try solve [intuition eauto using wf_ctx].
Qed.

Lemma exp_ctx : forall Γ A M, wf_exp Γ A M -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma sub_ctx1 : forall Γ Δ σ, wf_sub Γ Δ σ -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma sub_ctx2 : forall Γ Δ σ, wf_sub Γ Δ σ -> wf_ctx Δ.
Proof. apply presup_ctx_all. Qed.
Lemma exp_eq_ctx : forall Γ A M M', wf_exp_eq Γ A M M' -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma sub_eq_ctx1 : forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma sub_eq_ctx2 : forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> wf_ctx Δ.
Proof. apply presup_ctx_all. Qed.
Lemma subtyp_ctx : forall Γ A A', wf_subtyp Γ A A' -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma ctx_sub_ctx1 : forall Γ Δ, wf_ctx_sub Γ Δ -> wf_ctx Γ.
Proof. apply presup_ctx_all. Qed.
Lemma ctx_sub_ctx2 : forall Γ Δ, wf_ctx_sub Γ Δ -> wf_ctx Δ.
Proof. apply presup_ctx_all. Qed.

#[export] Hint Resolve exp_ctx sub_ctx1 sub_ctx2 exp_eq_ctx sub_eq_ctx1 sub_eq_ctx2 subtyp_ctx : syn.
#[export] Hint Constructors wf_ctx wf_exp wf_sub ctx_lookup : syn.

(* reflexivity *)
Lemma exp_eq_refl : forall Γ A M, wf_exp Γ A M -> wf_exp_eq Γ A M M.
Proof.
  intros. eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym|]; eapply wf_exp_eq_sub_id; eauto.
Qed.

Lemma sub_eq_refl : forall Γ Δ σ, wf_sub Γ Δ σ -> wf_sub_eq Γ Δ σ σ.
Proof.
  intros. eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym|]; eapply wf_sub_eq_id_compose_right; eauto.
Qed.
#[export] Hint Resolve exp_eq_refl sub_eq_refl : syn.

(* conversion *)
Lemma conv : forall Γ A A' M i, wf_exp Γ A M -> wf_exp Γ (a_typ i) A' -> wf_exp_eq Γ (a_typ i) A A' -> wf_exp Γ A' M.
Proof. intros; eapply wf_exp_subtyp; eauto. eapply wf_subtyp_refl; eauto. Qed.

Lemma conv_eq : forall Γ A A' M M' i, wf_exp_eq Γ A M M' -> wf_exp Γ (a_typ i) A' -> wf_exp_eq Γ (a_typ i) A A' -> wf_exp_eq Γ A' M M'.
Proof. intros; eapply wf_exp_eq_subtyp; eauto. eapply wf_subtyp_refl; eauto. Qed.

Lemma typ_typ : forall Γ i, wf_ctx Γ -> wf_exp Γ (a_typ (S i)) (a_typ i).
Proof. eauto with syn. Qed.
#[export] Hint Resolve typ_typ : syn.

Lemma univ_subtyp_le : forall Γ i j, wf_ctx Γ -> i <= j -> wf_subtyp Γ (a_typ i) (a_typ j).
Proof.
  intros. destruct (Nat.eq_dec i j); subst.
  - eapply wf_subtyp_refl; eauto with syn.
  - eapply wf_subtyp_univ; eauto; lia.
Qed.

Lemma lift_exp : forall Γ i j M, wf_exp Γ (a_typ i) M -> i <= j -> wf_exp Γ (a_typ j) M.
Proof.
  intros. eapply wf_exp_subtyp; eauto with syn. apply univ_subtyp_le; eauto with syn.
Qed.

Lemma lift_exp_eq : forall Γ i j M M', wf_exp_eq Γ (a_typ i) M M' -> i <= j -> wf_exp_eq Γ (a_typ j) M M'.
Proof.
  intros. eapply wf_exp_eq_subtyp; eauto with syn. apply univ_subtyp_le; eauto with syn.
Qed.

Lemma lift_exp_max_l : forall Γ i j M, wf_exp Γ (a_typ i) M -> wf_exp Γ (a_typ (max i j)) M.
Proof. intros; eapply lift_exp; eauto; lia. Qed.
Lemma lift_exp_max_r : forall Γ i j M, wf_exp Γ (a_typ j) M -> wf_exp Γ (a_typ (max i j)) M.
Proof. intros; eapply lift_exp; eauto; lia. Qed.
Lemma lift_exp_eq_max_l : forall Γ i j M M', wf_exp_eq Γ (a_typ i) M M' -> wf_exp_eq Γ (a_typ (max i j)) M M'.
Proof. intros; eapply lift_exp_eq; eauto; lia. Qed.
Lemma lift_exp_eq_max_r : forall Γ i j M M', wf_exp_eq Γ (a_typ j) M M' -> wf_exp_eq Γ (a_typ (max i j)) M M'.
Proof. intros; eapply lift_exp_eq; eauto; lia. Qed.

(* types under substitution *)
Lemma typ_sub : forall Γ Δ σ A i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_exp Δ (a_typ i) (a_sub A σ).
Proof.
  intros. eapply conv; [eapply wf_exp_sub; eauto| |]; eauto with syn.
  eapply wf_exp_eq_typ_sub; eauto.
Qed.

Lemma typ_eq_sub : forall Γ Δ σ σ' A A' i, wf_sub Δ Γ σ -> wf_sub_eq Δ Γ σ σ' -> wf_exp_eq Γ (a_typ i) A A' -> wf_exp_eq Δ (a_typ i) (a_sub A σ) (a_sub A' σ').
Proof.
  intros. eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto| |]; eauto with syn.
  eapply wf_exp_eq_typ_sub; eauto.
Qed.

Lemma typ_eq_sub1 : forall Γ Δ σ A A' i, wf_sub Δ Γ σ -> wf_exp_eq Γ (a_typ i) A A' -> wf_exp_eq Δ (a_typ i) (a_sub A σ) (a_sub A' σ).
Proof. intros; eapply typ_eq_sub; eauto with syn. Qed.

Lemma typ_eq_sub2 : forall Γ Δ σ σ' A i, wf_sub Δ Γ σ -> wf_sub_eq Δ Γ σ σ' -> wf_exp Γ (a_typ i) A -> wf_exp_eq Δ (a_typ i) (a_sub A σ) (a_sub A σ').
Proof. intros; eapply typ_eq_sub; eauto with syn. Qed.

#[export] Hint Resolve typ_sub : syn.

Lemma lookup_typ : forall Γ x A, wf_ctx Γ -> ctx_lookup x A Γ -> exists i, wf_exp Γ (a_typ i) A.
Proof.
  intros * Hc Hl. induction Hl.
  - apply wf_ctx_inv in Hc as [? [i ?]]. exists i. eapply typ_sub; eauto with syn.
  - pose proof Hc as Hc'. apply wf_ctx_inv in Hc as [? [j ?]]. destruct IHHl as [i ?]; eauto.
    exists i. eapply typ_sub; eauto with syn.
Qed.

Lemma var_inv : forall Γ A x, wf_exp Γ A (a_var x) -> exists A0, ctx_lookup x A0 Γ /\ wf_subtyp Γ A0 A.
Proof.
  intros * H. remember (a_var x) as M eqn:E. induction H; inversion E; subst.
  - destruct (lookup_typ _ _ _ H H0) as [i ?].
    eexists; split; eauto. eapply wf_subtyp_refl; eauto with syn.
  - match goal with IH : a_var _ = a_var _ -> _ |- _ => destruct IH as [A0 [? ?]]; eauto end.
    eexists; split; eauto. eapply wf_subtyp_trans; eauto.
Qed.

Lemma wk_sub_typ : forall Γ A i, wf_exp Γ (a_typ i) A -> wf_sub (A :: Γ) Γ a_weaken.
Proof. eauto with syn. Qed.

Lemma typ_sub_compose : forall Γ Γ' Γ'' σ τ A i, wf_sub Γ Γ' τ -> wf_sub Γ' Γ'' σ -> wf_exp Γ'' (a_typ i) A ->
  wf_exp_eq Γ (a_typ i) (a_sub A (a_compose σ τ)) (a_sub (a_sub A σ) τ).
Proof.
  intros. eapply conv_eq; [eapply wf_exp_eq_sub_compose; eauto| |]; eauto with syn.
  eapply wf_exp_eq_typ_sub; eauto with syn.
Qed.

Lemma q_typ_gen : forall Γ Δ σ A A' i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_exp Δ (a_typ i) A' ->
  wf_exp_eq Δ (a_typ i) A' (a_sub A σ) -> wf_sub (A' :: Δ) (A :: Γ) (Syntax.q σ).
Proof.
  intros. simpl. assert (wf_ctx (A' :: Δ)) by eauto with syn.
  assert (wf_sub (A' :: Δ) Δ a_weaken) by eauto with syn.
  eapply wf_sub_extend; eauto with syn.
  eapply conv; [eapply wf_vlookup; eauto with syn| |]; eauto with syn.
  eapply wf_exp_eq_trans; [eapply typ_eq_sub1; eauto|].
  eapply wf_exp_eq_sym; eapply typ_sub_compose; eauto.
Qed.

Lemma q_typ : forall Γ Δ σ A i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ).
Proof. intros; eapply q_typ_gen; eauto with syn. Qed.

Lemma id_ext_typ : forall Γ A M i, wf_exp Γ (a_typ i) A -> wf_exp Γ A M -> wf_sub Γ (A :: Γ) (a_extend a_id M).
Proof.
  intros. eapply wf_sub_extend; eauto with syn.
  eapply conv; eauto with syn. eapply wf_exp_eq_sym. eapply wf_exp_eq_sub_id; eauto.
Qed.

Lemma subtyp_sub : forall Γ A A', wf_subtyp Γ A A' -> forall Δ σ, wf_sub Δ Γ σ -> wf_subtyp Δ (a_sub A σ) (a_sub A' σ).
Proof.
  induction 1; intros.
  - eapply wf_subtyp_refl; eauto with syn. eapply typ_eq_sub1; eauto.
  - eapply wf_subtyp_trans; eauto.
  - eapply wf_subtyp_trans; [eapply wf_subtyp_refl; [|eapply wf_exp_eq_typ_sub; eauto]; eauto with syn|].
    eapply wf_subtyp_trans; [eapply wf_subtyp_univ; eauto with syn|].
    eapply wf_subtyp_refl; eauto with syn.
    eapply wf_exp_eq_sym, wf_exp_eq_typ_sub; eauto.
  - assert (wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
    assert (wf_sub (a_sub A' σ :: Δ) (A' :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
    eapply wf_subtyp_trans; [eapply wf_subtyp_refl; [|eapply wf_exp_eq_pi_sub; eauto]|].
    { eapply wf_pi; eauto with syn. }
    eapply wf_subtyp_trans; [|eapply wf_subtyp_refl; [|eapply wf_exp_eq_sym, wf_exp_eq_pi_sub; eauto]]; eauto with syn.
    eapply wf_subtyp_pi; eauto with syn. eapply typ_eq_sub1; eauto.
  - assert (wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
    assert (wf_sub (a_sub A' σ :: Δ) (A' :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
    eapply wf_subtyp_trans; [eapply wf_subtyp_refl; [|eapply wf_exp_eq_sigma_sub; eauto]|].
    { eapply wf_sigma; eauto with syn. }
    eapply wf_subtyp_trans; [|eapply wf_subtyp_refl; [|eapply wf_exp_eq_sym, wf_exp_eq_sigma_sub; eauto]]; eauto with syn.
    eapply wf_subtyp_sigma; eauto with syn. eapply typ_eq_sub1; eauto.
Qed.

(* ---------- substitution calculus helpers ---------- *)

Lemma ext_typ : forall Γ Δ σ A M i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_exp Δ (a_sub A σ) M -> wf_sub Δ (A :: Γ) (a_extend σ M).
Proof. intros; eapply wf_sub_extend; eauto. Qed.
#[export] Hint Resolve ext_typ : syn.

Lemma conv_sub : forall Γ Δ σ σ' A M i, wf_exp Γ (a_typ i) A -> wf_sub Δ Γ σ -> wf_sub Δ Γ σ' -> wf_sub_eq Δ Γ σ σ' ->
  wf_exp Δ (a_sub A σ) M -> wf_exp Δ (a_sub A σ') M.
Proof. intros; eapply conv; eauto with syn. eapply typ_eq_sub2; eauto. Qed.

Lemma conv_eq_sub : forall Γ Δ σ σ' A M M' i, wf_exp Γ (a_typ i) A -> wf_sub Δ Γ σ -> wf_sub Δ Γ σ' -> wf_sub_eq Δ Γ σ σ' ->
  wf_exp_eq Δ (a_sub A σ) M M' -> wf_exp_eq Δ (a_sub A σ') M M'.
Proof. intros; eapply conv_eq; eauto with syn. eapply typ_eq_sub2; eauto. Qed.

(* M[σ][τ] has type A[σ∘τ] *)
Lemma exp_sub2_typ : forall Γ Γ' Γ'' σ τ A M i, wf_sub Γ Γ' τ -> wf_sub Γ' Γ'' σ -> wf_exp Γ'' (a_typ i) A -> wf_exp Γ'' A M ->
  wf_exp Γ (a_sub A (a_compose σ τ)) (a_sub (a_sub M σ) τ).
Proof.
  intros. eapply conv; [eapply wf_exp_sub; [eauto|eapply wf_exp_sub; eauto]| |]; eauto with syn.
  eapply wf_exp_eq_sym, typ_sub_compose; eauto.
Qed.

Lemma sub_compose_typ : forall Γ1 Γ2 Γ3 σ τ, wf_sub Γ1 Γ2 τ -> wf_sub Γ2 Γ3 σ -> wf_sub Γ1 Γ3 (a_compose σ τ).
Proof. intros; eapply wf_sub_compose; eauto. Qed.
#[export] Hint Resolve sub_compose_typ : syn.

Lemma var0_typ : forall Γ A i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_sub A a_weaken) (a_var 0).
Proof. intros; eapply wf_vlookup; eauto with syn. Qed.

Lemma var0_typ' : forall Γ Δ σ A i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A ->
  wf_exp (a_sub A σ :: Δ) (a_sub A (a_compose σ a_weaken)) (a_var 0).
Proof.
  intros. assert (wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (wf_sub (a_sub A σ :: Δ) Δ a_weaken) by eauto with syn.
  eapply conv; [eapply var0_typ; eauto| |].
  - eapply typ_sub; eauto with syn.
  - eapply wf_exp_eq_sym, typ_sub_compose; eauto with syn.
Qed.

Lemma compose_assoc_eq : forall Γ Γ' Γ'' Γ''' σ σ' σ'', wf_sub Γ' Γ σ -> wf_sub Γ'' Γ' σ' -> wf_sub Γ''' Γ'' σ'' ->
  wf_sub_eq Γ''' Γ (a_compose (a_compose σ σ') σ'') (a_compose σ (a_compose σ' σ'')).
Proof. intros; eapply wf_sub_eq_compose_assoc; eauto. Qed.

(* (q σ) ∘ (τ ,, N) ≈ (σ ∘ τ) ,, N *)
Lemma q_ext : forall Γ Δ Δ' σ τ A N i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_sub Δ' Δ τ ->
  wf_exp Δ' (a_sub (a_sub A σ) τ) N ->
  wf_sub_eq Δ' (A :: Γ) (a_compose (Syntax.q σ) (a_extend τ N)) (a_extend (a_compose σ τ) N).
Proof.
  intros. simpl.
  assert (HAσ : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (Hτ : wf_sub Δ' (a_sub A σ :: Δ) (a_extend τ N)) by eauto with syn.
  assert (Hw : wf_sub (a_sub A σ :: Δ) Δ a_weaken) by eauto with syn.
  assert (Hσw : wf_sub (a_sub A σ :: Δ) Γ (a_compose σ a_weaken)) by eauto with syn.
  assert (Hpe : wf_sub_eq Δ' Δ (a_compose a_weaken (a_extend τ N)) τ) by (eapply wf_sub_eq_p_extend; eauto).
  assert (Hs : wf_sub_eq Δ' Γ (a_compose (a_compose σ a_weaken) (a_extend τ N)) (a_compose σ τ)).
  { eapply wf_sub_eq_trans; [eapply compose_assoc_eq; eauto|].
    eapply wf_sub_eq_compose_cong; eauto with syn. }
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto using var0_typ'|].
  eapply wf_sub_eq_extend_cong; eauto.
  eapply conv_eq; [eapply wf_exp_eq_var_0_sub; eauto| |]; eauto with syn.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto|].
  eapply typ_eq_sub2; eauto with syn.
  eapply wf_sub_eq_sym; eauto.
Qed.

(* q σ ∘ q τ ≈ q (σ ∘ τ) *)
Lemma q_compose : forall Γ Δ Δ' σ τ A i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_sub Δ' Δ τ ->
  wf_sub_eq (a_sub (a_sub A σ) τ :: Δ') (A :: Γ) (a_compose (Syntax.q σ) (Syntax.q τ)) (Syntax.q (a_compose σ τ)).
Proof.
  intros. assert (HAσ : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (HAστ : wf_exp Δ' (a_typ i) (a_sub (a_sub A σ) τ)) by eauto with syn.
  assert (Hw : wf_sub (a_sub (a_sub A σ) τ :: Δ') Δ' a_weaken) by eauto with syn.
  assert (Hv : wf_exp (a_sub (a_sub A σ) τ :: Δ') (a_sub (a_sub A σ) (a_compose τ a_weaken)) (a_var 0)) by (eapply var0_typ'; eauto).
  assert (Has : wf_sub_eq (a_sub (a_sub A σ) τ :: Δ') Γ (a_compose σ (a_compose τ a_weaken)) (a_compose (a_compose σ τ) a_weaken))
    by (eapply wf_sub_eq_sym, compose_assoc_eq; eauto).
  unfold Syntax.q at 2. eapply wf_sub_eq_trans; [eapply q_ext; eauto with syn|].
  simpl. eapply wf_sub_eq_extend_cong; eauto with syn.
  eapply exp_eq_refl. eapply conv; [eapply Hv| |]; eauto with syn.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto with syn|].
  eapply typ_eq_sub2; eauto with syn.
  all: try (eapply wf_sub_eq_trans; [|eapply wf_sub_eq_sym; eauto]; eapply compose_assoc_eq; eauto).
Qed.

(* (Id ,, N) ∘ σ ≈ σ ,, N[σ] *)
Lemma id_ext_compose : forall Γ Δ σ A N i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_exp Γ A N ->
  wf_sub_eq Δ (A :: Γ) (a_compose (a_extend a_id N) σ) (a_extend σ (a_sub N σ)).
Proof.
  intros. assert (wf_exp Γ (a_sub A a_id) N) by (eapply conv; eauto with syn; eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto).
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto with syn|].
  eapply wf_sub_eq_extend_cong; eauto.
  - eapply wf_sub_eq_id_compose_right; eauto.
  - eapply exp_eq_refl. eapply conv; [eapply wf_exp_sub; eauto| |]; eauto with syn.
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto with syn|].
    eapply typ_eq_sub2; eauto with syn.
    all: try (eapply wf_sub_eq_sym, wf_sub_eq_id_compose_right; eauto).
Qed.

(* q σ ∘ (Id ,, N) ≈ σ ,, N *)
Lemma q_id_ext : forall Γ Δ σ A N i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A -> wf_exp Δ (a_sub A σ) N ->
  wf_sub_eq Δ (A :: Γ) (a_compose (Syntax.q σ) (a_extend a_id N)) (a_extend σ N).
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply wf_sub_eq_trans; [eapply q_ext; eauto with syn|].
  - eapply conv; eauto with syn. eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto with syn.
  - eapply wf_sub_eq_extend_cong; eauto with syn.
    + eapply wf_sub_eq_id_compose_left; eauto.
    + eapply exp_eq_refl. eapply conv; eauto with syn.
      eapply typ_eq_sub2; eauto with syn.
      all: try (eapply wf_sub_eq_sym, wf_sub_eq_id_compose_left; eauto).
Qed.

(* Wk ∘ σ for σ : Δ → Γ, A *)
Lemma wk_compose_typ : forall Γ Δ σ A, wf_sub Δ (A :: Γ) σ -> wf_sub Δ Γ (a_compose a_weaken σ).
Proof. intros. eapply wf_sub_compose; eauto. eapply wf_sub_weaken; eauto with syn. Qed.
#[export] Hint Resolve wk_compose_typ : syn.

Lemma ctx_typ_last : forall Γ A, wf_ctx (A :: Γ) -> exists i, wf_exp Γ (a_typ i) A.
Proof. intros. apply wf_ctx_inv in H; firstorder. Qed.

Lemma p_ext_eq : forall Γ Δ σ A M, wf_sub Δ (A :: Γ) (a_extend σ M) -> wf_sub Δ Γ σ -> wf_exp Δ (a_sub A σ) M ->
  wf_sub_eq Δ Γ (a_compose a_weaken (a_extend σ M)) σ.
Proof.
  intros. destruct (ctx_typ_last Γ A) as [i ?]; eauto with syn.
  eapply wf_sub_eq_p_extend; eauto.
Qed.

Definition eq_motive_ctx A Γ := a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0) :: a_sub A a_weaken :: A :: Γ.

Lemma eq_motive_typ : forall Γ A i, wf_exp Γ (a_typ i) A ->
  wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)).
Proof.
  intros. assert (wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (wf_ctx (a_sub A a_weaken :: A :: Γ)) by eauto with syn.
  assert (Hw2 : wf_sub (a_sub A a_weaken :: A :: Γ) (A :: Γ) a_weaken) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HE : wf_exp_eq (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_sub (a_sub A a_weaken) a_weaken) (a_sub A (a_compose a_weaken a_weaken)))
    by (eapply wf_exp_eq_sym, typ_sub_compose; eauto).
  eapply wf_eq; eauto with syn.
  - eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn.
  - eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn.
Qed.

Lemma eqrec_ext_typ : forall Γ Δ σ A M1 M2 N i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub A σ) M1 -> wf_exp Δ (a_sub A σ) M2 -> wf_exp Δ (a_eq (a_sub A σ) M1 M2) N ->
  wf_sub Δ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend σ M1) M2) N).
Proof.
  intros. unfold eq_motive_ctx.
  assert (wf_ctx Δ) by eauto with syn.
  assert (HAσ : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (Hs1 : wf_sub Δ (A :: Γ) (a_extend σ M1)) by eauto with syn.
  assert (Hp1 : wf_sub_eq Δ Γ (a_compose a_weaken (a_extend σ M1)) σ) by (eapply wf_sub_eq_p_extend; eauto).
  assert (HE1 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A a_weaken) (a_extend σ M1)) (a_sub A σ)).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto|]. eapply typ_eq_sub2; eauto with syn. }
  assert (HM2 : wf_exp Δ (a_sub (a_sub A a_weaken) (a_extend σ M1)) M2) by (eapply conv; eauto with syn; eapply wf_exp_eq_sym; eauto).
  assert (Hs2 : wf_sub Δ (a_sub A a_weaken :: A :: Γ) (a_extend (a_extend σ M1) M2)) by eauto with syn.
  assert (Hw2 : wf_sub (a_sub A a_weaken :: A :: Γ) (A :: Γ) a_weaken) by eauto with syn.
  assert (Hww : wf_sub (a_sub A a_weaken :: A :: Γ) Γ (a_compose a_weaken a_weaken)) by eauto with syn.
  assert (Hp2 : wf_sub_eq Δ (A :: Γ) (a_compose a_weaken (a_extend (a_extend σ M1) M2)) (a_extend σ M1)) by (eapply wf_sub_eq_p_extend; eauto).
  assert (HE2 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A (a_compose a_weaken a_weaken)) (a_extend (a_extend σ M1) M2)) (a_sub A σ)).
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto|].
    eapply typ_eq_sub2; eauto with syn.
    eapply wf_sub_eq_trans; [eapply compose_assoc_eq; eauto|].
    eapply wf_sub_eq_trans; [|eauto]. eapply wf_sub_eq_compose_cong; eauto with syn. }
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)))
    by (eapply eq_motive_typ; eauto).
  assert (HE' : wf_exp_eq (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_sub (a_sub A a_weaken) a_weaken) (a_sub A (a_compose a_weaken a_weaken)))
    by (eapply wf_exp_eq_sym, typ_sub_compose; eauto).
  assert (Hv1 : wf_exp (a_sub A a_weaken :: A :: Γ) (a_sub A (a_compose a_weaken a_weaken)) (a_var 1))
    by (eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn).
  assert (Hv0 : wf_exp (a_sub A a_weaken :: A :: Γ) (a_sub A (a_compose a_weaken a_weaken)) (a_var 0))
    by (eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn).
  eapply wf_sub_extend; eauto.
  eapply conv; eauto with syn.
  eapply wf_exp_eq_sym.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto with syn|].
  eapply wf_exp_eq_eq_cong; eauto.
  - assert (E1 : wf_exp_eq Δ (a_sub (a_sub A a_weaken) (a_extend σ M1)) (a_sub (a_var 1) (a_extend (a_extend σ M1) M2)) (a_sub (a_var 0) (a_extend σ M1)))
      by (eapply wf_exp_eq_var_S_sub; eauto with syn).
    assert (E2 : wf_exp_eq Δ (a_sub A σ) (a_sub (a_var 0) (a_extend σ M1)) M1) by (eapply wf_exp_eq_var_0_sub; eauto).
    eapply conv_eq; [eapply wf_exp_eq_trans; [eapply conv_eq; [exact E1|exact HAσ|exact HE1]|exact E2]|eauto with syn|eapply wf_exp_eq_sym; exact HE2].
  - assert (E3 : wf_exp_eq Δ (a_sub (a_sub A a_weaken) (a_extend σ M1)) (a_sub (a_var 0) (a_extend (a_extend σ M1) M2)) M2)
      by (eapply wf_exp_eq_var_0_sub; eauto).
    eapply conv_eq; [exact E3|eauto with syn|]. eapply wf_exp_eq_trans; [exact HE1|]. eapply wf_exp_eq_sym; exact HE2.
Qed.

Lemma presup_exp : forall Γ A M, wf_exp Γ A M -> exists i, wf_exp Γ (a_typ i) A.
Proof.
  induction 1.
  - eexists; eauto with syn.
  - eexists; eauto with syn.
  - eexists; eauto with syn.
  - eexists; eauto with syn.
  - (* natrec *) exists i. eapply typ_sub; eauto. eapply id_ext_typ; eauto with syn.
  - eexists; eauto with syn.
  - (* fn *) destruct IHwf_exp2 as [j ?]. exists (max i j). eapply wf_pi; eauto using lift_exp_max_l, lift_exp_max_r.
  - (* app *) exists i. eapply typ_sub; eauto. eapply id_ext_typ; eauto with syn.
  - eexists; eauto with syn.
  - (* pair *) exists i. eapply wf_sigma; eauto.
  - (* fst *) eauto.
  - (* snd *) exists i. eapply typ_sub; eauto. eapply id_ext_typ; eauto with syn.
  - eapply lookup_typ; eauto.
  - eexists; eauto with syn.
  - (* refl *) exists i. eapply wf_eq; eauto.
  - (* eqrec *) exists j. eapply typ_sub; eauto.
    assert (wf_ctx Γ) by eauto with syn.
    eapply eqrec_ext_typ; eauto with syn.
    + eapply conv; eauto with syn. eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto.
    + eapply conv; eauto with syn. eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto.
    + eapply conv; eauto with syn.
      * eapply wf_eq; eauto with syn; eapply conv; eauto with syn; eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto.
      * eapply wf_exp_eq_eq_cong; eauto with syn; try (eapply exp_eq_refl; eauto).
        eapply wf_exp_eq_sym, wf_exp_eq_sub_id; eauto.
  - (* sub *) destruct IHwf_exp as [k ?]. exists k. eapply typ_sub; eauto.
  - eauto.
Qed.

#[export] Hint Resolve wk_sub_typ var0_typ q_typ id_ext_typ : syn.

(* ---------- weakenings ---------- *)

Inductive wk : ctx -> sub -> ctx -> Prop :=
| wk_id : forall Δ τ, wf_sub Δ Δ τ -> wf_sub_eq Δ Δ τ a_id -> wk Δ τ Δ
| wk_wk : forall Δ' Δ A τ τ', wk Δ' τ Δ -> wf_sub (A :: Δ') Δ τ' -> wf_sub_eq (A :: Δ') Δ τ' (a_compose τ a_weaken) -> wk (A :: Δ') τ' Δ.

Lemma wk_sub : forall Δ' τ Δ, wk Δ' τ Δ -> wf_sub Δ' Δ τ.
Proof. induction 1; eauto. Qed.
#[export] Hint Resolve wk_sub : syn.

Lemma wk_refl : forall Δ, wf_ctx Δ -> wk Δ a_id Δ.
Proof. intros; econstructor; eauto with syn. Qed.

Lemma wk_resp : forall Δ' τ Δ τ', wk Δ' τ Δ -> wf_sub Δ' Δ τ' -> wf_sub_eq Δ' Δ τ τ' -> wk Δ' τ' Δ.
Proof.
  induction 1; intros.
  - econstructor; eauto. eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym|]; eauto.
  - econstructor; eauto. eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym|]; eauto.
Qed.

Lemma wk_extend : forall Δ' τ Δ A i, wk Δ' τ Δ -> wf_exp Δ' (a_typ i) A -> wk (A :: Δ') (a_compose τ a_weaken) Δ.
Proof. intros. assert (wf_sub (A :: Δ') Δ (a_compose τ a_weaken)) by eauto with syn. eapply wk_wk; eauto with syn. Qed.

Lemma wk_p : forall Δ A i, wf_exp Δ (a_typ i) A -> wk (A :: Δ) a_weaken Δ.
Proof.
  intros. eapply wk_wk; [eapply wk_refl|..]; eauto with syn.
  eapply wf_sub_eq_sym, wf_sub_eq_id_compose_right; eauto with syn.
Qed.

Lemma wk_comp : forall Δ'' τ' Δ', wk Δ'' τ' Δ' -> forall τ Δ, wk Δ' τ Δ -> wk Δ'' (a_compose τ τ') Δ.
Proof.
  induction 1; intros.
  - eapply wk_resp; eauto with syn.
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym, wf_sub_eq_id_compose_left; eauto with syn|].
    eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_sym; eauto|eauto with syn].
  - eapply wk_wk; eauto with syn.
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; eauto with syn|].
    eapply wf_sub_eq_sym, compose_assoc_eq; eauto with syn.
Qed.

Lemma wk_len : forall Δ' τ Δ, wk Δ' τ Δ -> length Δ <= length Δ'.
Proof. induction 1; simpl; lia. Qed.

Lemma wk_ctx1 : forall Δ' τ Δ, wk Δ' τ Δ -> wf_ctx Δ'.
Proof. eauto with syn. Qed.
Lemma wk_ctx2 : forall Δ' τ Δ, wk Δ' τ Δ -> wf_ctx Δ.
Proof. eauto with syn. Qed.


Lemma wk_var : forall Δ' τ Δ, wk Δ' τ Δ -> forall x T, ctx_lookup x T Δ ->
  wf_exp Δ' (a_sub T τ) (a_var (x + (length Δ' - length Δ))) /\
  wf_exp_eq Δ' (a_sub T τ) (a_sub (a_var x) τ) (a_var (x + (length Δ' - length Δ))).
Proof.
  induction 1 as [Δ τ Hτ Hτeq | Δ' Δ A τ τ' Hwk IHwk Hτ' Hτ'eq]; intros x T Hl.
  - assert (Hc : wf_ctx Δ) by eauto with syn.
    destruct (lookup_typ _ _ _ Hc Hl) as [i ?].
    replace (x + (length Δ - length Δ)) with x by lia.
    assert (E : wf_exp_eq Δ (a_typ i) (a_sub T τ) T).
    { eapply wf_exp_eq_trans; [eapply typ_eq_sub2; eauto|]. eapply wf_exp_eq_sub_id; eauto. }
    split.
    + eapply conv; eauto with syn. eapply wf_exp_eq_sym; eauto.
    + eapply wf_exp_eq_trans; [eapply wf_exp_eq_sub_cong; [eapply wf_exp_eq_var; eauto|eauto]|].
      eapply conv_eq; [eapply wf_exp_eq_sub_id| |]; eauto with syn. eapply wf_exp_eq_sym; eauto.
  - assert (Hc : wf_ctx Δ) by eauto using wk_ctx2.
    assert (Hc' : wf_ctx (A :: Δ')) by eauto with syn.
    destruct (wf_ctx_inv _ _ Hc') as [? [j ?]].
    destruct (lookup_typ _ _ _ Hc Hl) as [i ?].
    destruct (IHwk _ _ Hl) as [Ht Heq].
    pose proof (wk_len _ _ _ Hwk).
    replace (x + (length (A :: Δ') - length Δ)) with (S (x + (length Δ' - length Δ))) by (cbn [length]; lia).
    set (y := x + (length Δ' - length Δ)) in *.
    assert (Hw : wf_sub (A :: Δ') Δ' a_weaken) by eauto with syn.
    assert (HTt : wf_exp Δ' (a_typ i) (a_sub T τ)) by eauto with syn.
    assert (E : wf_exp_eq (A :: Δ') (a_typ i) (a_sub (a_sub T τ) a_weaken) (a_sub T τ')).
    { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym, typ_sub_compose; eauto with syn|].
      eapply typ_eq_sub2; eauto with syn. all: try (eapply wf_sub_eq_sym; eauto). }
    destruct (var_inv _ _ _ Ht) as [T0 [Hl0 Hs]].
    assert (Hs' : wf_subtyp (A :: Δ') (a_sub T0 a_weaken) (a_sub (a_sub T τ) a_weaken)) by (eapply subtyp_sub; eauto).
    assert (HTt' : wf_exp (A :: Δ') (a_typ i) (a_sub T τ')) by eauto with syn.
    assert (HTt2 : wf_exp (A :: Δ') (a_typ i) (a_sub (a_sub T τ) a_weaken)) by eauto with syn.
    assert (L : ctx_lookup (S y) (a_sub T0 a_weaken) (A :: Δ')) by (constructor; auto).
    assert (Hv : wf_exp (A :: Δ') (a_sub T0 a_weaken) (a_var (S y))) by (eapply wf_vlookup; eauto).
    assert (Hv' : wf_exp (A :: Δ') (a_sub (a_sub T τ) a_weaken) (a_var (S y))) by (eapply wf_exp_subtyp; eauto).
    assert (Hx : wf_exp Δ T (a_var x)) by (eapply wf_vlookup; eauto).
    assert (Hτw : wf_sub (A :: Δ') Δ (a_compose τ a_weaken)) by eauto with syn.
    split.
    + eapply conv; [exact Hv'|exact HTt'|exact E].
    + assert (E1 : wf_exp_eq (A :: Δ') (a_sub T τ') (a_sub (a_var x) τ') (a_sub (a_var x) (a_compose τ a_weaken)))
        by (eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl; eauto|eauto]).
      assert (E2 : wf_exp_eq (A :: Δ') (a_sub T τ') (a_sub (a_var x) (a_compose τ a_weaken)) (a_sub (a_sub (a_var x) τ) a_weaken)).
      { eapply conv_eq; [eapply wf_exp_eq_sub_compose; eauto with syn|exact HTt'|].
        eapply typ_eq_sub2; eauto. eapply wf_sub_eq_sym; eauto. }
      assert (E3 : wf_exp_eq (A :: Δ') (a_sub T τ') (a_sub (a_sub (a_var x) τ) a_weaken) (a_sub (a_var y) a_weaken)).
      { eapply conv_eq; [eapply wf_exp_eq_sub_cong; [exact Heq|eapply sub_eq_refl; exact Hw]|exact HTt'|exact E]. }
      assert (E4 : wf_exp_eq (A :: Δ') (a_sub T τ') (a_sub (a_var y) a_weaken) (a_var (S y))).
      { eapply conv_eq; [|exact HTt'|exact E].
        eapply wf_exp_eq_subtyp; [eapply wf_exp_eq_var_weaken; eauto|exact HTt2|exact Hs']. }
      eapply wf_exp_eq_trans; [exact E1|]. eapply wf_exp_eq_trans; [exact E2|].
      eapply wf_exp_eq_trans; [exact E3|exact E4].
Qed.

(* ===================== Dom ===================== *)

Scheme eval_exp_mut := Induction for eval_exp Sort Prop
with eval_natrec_mut := Induction for eval_natrec Sort Prop
with eval_app_mut := Induction for eval_app Sort Prop
with eval_snd_mut := Induction for eval_snd Sort Prop
with eval_eqrec_mut := Induction for eval_eqrec Sort Prop
with eval_sub_mut := Induction for eval_sub Sort Prop.
Combined Scheme eval_mut from eval_exp_mut, eval_natrec_mut, eval_app_mut, eval_snd_mut, eval_eqrec_mut, eval_sub_mut.

Lemma eval_fst_det : forall m r r', eval_fst m r -> eval_fst m r' -> r = r'.
Proof. intros * H1 H2; inversion H1; inversion H2; subst; congruence. Qed.

Lemma eval_det_all :
  (forall M ρ m, eval_exp M ρ m -> forall m', eval_exp M ρ m' -> m = m') /\
  (forall A MZ MS n ρ r, eval_natrec A MZ MS n ρ r -> forall r', eval_natrec A MZ MS n ρ r' -> r = r') /\
  (forall f a r, eval_app f a r -> forall r', eval_app f a r' -> r = r') /\
  (forall p r, eval_snd p r -> forall r', eval_snd p r' -> r = r') /\
  (forall a B BR m1 m2 n ρ r, eval_eqrec a B BR m1 m2 n ρ r -> forall r', eval_eqrec a B BR m1 m2 n ρ r' -> r = r') /\
  (forall σ ρ ρ', eval_sub σ ρ ρ' -> forall ρ'', eval_sub σ ρ ρ'' -> ρ' = ρ'').
Proof.
  apply eval_mut; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat match goal with
           | IH : forall x, ?P x -> _ = x, H : ?P _ |- _ => specialize (IH _ H); subst
           | H1 : eval_fst ?m ?r, H2 : eval_fst ?m ?r' |- _ =>
               assert (r = r') by (eapply eval_fst_det; eauto); subst; clear H2
           end; try congruence; eauto.
Qed.

Lemma eval_exp_det : forall M ρ m m', eval_exp M ρ m -> eval_exp M ρ m' -> m = m'.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.
Lemma eval_natrec_det : forall A MZ MS n ρ r r', eval_natrec A MZ MS n ρ r -> eval_natrec A MZ MS n ρ r' -> r = r'.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.
Lemma eval_app_det : forall f a r r', eval_app f a r -> eval_app f a r' -> r = r'.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.
Lemma eval_snd_det : forall p r r', eval_snd p r -> eval_snd p r' -> r = r'.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.
Lemma eval_eqrec_det : forall a B BR m1 m2 n ρ r r', eval_eqrec a B BR m1 m2 n ρ r -> eval_eqrec a B BR m1 m2 n ρ r' -> r = r'.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.
Lemma eval_sub_det : forall σ ρ ρ' ρ'', eval_sub σ ρ ρ' -> eval_sub σ ρ ρ'' -> ρ' = ρ''.
Proof. intros; pose proof eval_det_all as HH; intuition eauto. Qed.

Ltac dir_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?ρ ?m, H2 : eval_exp ?M ?ρ ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_exp_det; eauto); subst m'; clear H2
  | H1 : eval_natrec ?A ?MZ ?MS ?n ?ρ ?m, H2 : eval_natrec ?A ?MZ ?MS ?n ?ρ ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_natrec_det; eauto); subst m'; clear H2
  | H1 : eval_app ?f ?a ?m, H2 : eval_app ?f ?a ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_app_det; eauto); subst m'; clear H2
  | H1 : eval_fst ?f ?m, H2 : eval_fst ?f ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_fst_det; eauto); subst m'; clear H2
  | H1 : eval_snd ?f ?m, H2 : eval_snd ?f ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_snd_det; eauto); subst m'; clear H2
  | H1 : eval_eqrec ?a ?B ?BR ?m1 ?m2 ?n ?ρ ?m, H2 : eval_eqrec ?a ?B ?BR ?m1 ?m2 ?n ?ρ ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_eqrec_det; eauto); subst m'; clear H2
  | H1 : eval_sub ?σ ?ρ ?m, H2 : eval_sub ?σ ?ρ ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply eval_sub_det; eauto); subst m'; clear H2
  end.

Scheme read_nf_mut := Induction for read_nf Sort Prop
with read_ne_mut := Induction for read_ne Sort Prop
with read_typ_mut := Induction for read_typ Sort Prop.
Combined Scheme read_mut from read_nf_mut, read_ne_mut, read_typ_mut.

Lemma read_det_all :
  (forall s d W, read_nf s d W -> forall W', read_nf s d W' -> W = W') /\
  (forall s c V, read_ne s c V -> forall V', read_ne s c V' -> V = V') /\
  (forall s a A, read_typ s a A -> forall A', read_typ s a A' -> A = A').
Proof.
  apply read_mut; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    dir_det;
    repeat match goal with
           | IH : forall x, ?P x -> _ = x, H : ?P _ |- _ => specialize (IH _ H); subst
           end; try congruence; eauto.
Qed.

Lemma read_nf_det : forall s d W W', read_nf s d W -> read_nf s d W' -> W = W'.
Proof. intros; pose proof read_det_all as HH; intuition eauto. Qed.
Lemma read_ne_det : forall s c V V', read_ne s c V -> read_ne s c V' -> V = V'.
Proof. intros; pose proof read_det_all as HH; intuition eauto. Qed.
Lemma read_typ_det : forall s a A A', read_typ s a A -> read_typ s a A' -> A = A'.
Proof. intros; pose proof read_det_all as HH; intuition eauto. Qed.

Ltac read_det :=
  repeat match goal with
  | H1 : read_nf ?s ?d ?m, H2 : read_nf ?s ?d ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply read_nf_det; eauto); subst m'; clear H2
  | H1 : read_ne ?s ?d ?m, H2 : read_ne ?s ?d ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply read_ne_det; eauto); subst m'; clear H2
  | H1 : read_typ ?s ?d ?m, H2 : read_typ ?s ?d ?m' |- _ =>
      let E := fresh in assert (E : m' = m) by (eapply read_typ_det; eauto); subst m'; clear H2
  end.

(* ===================== Model ===================== *)

Definition rel := domain -> domain -> Prop.
Definition tpred := nat -> ctx -> exp -> Prop.
Definition epred := ctx -> exp -> exp -> domain -> Prop.

Definition rel_iff (R R' : rel) := forall x y, R x y <-> R' x y.
Definition tpred_iff (P P' : tpred) := forall k Δ T, P k Δ T <-> P' k Δ T.
Definition epred_iff (E E' : epred) := forall Δ T M m, E Δ T M m <-> E' Δ T M m.

Definition per_bot (c c' : domain_ne) := forall s, exists V, read_ne s c V /\ read_ne s c' V.
Definition per_top (d d' : domain_nf) := forall s, exists W, read_nf s d W /\ read_nf s d' W.
Definition per_top_typ (a a' : domain) := forall s, exists A, read_typ s a A /\ read_typ s a' A.

Inductive per_nat : rel :=
| pn_zero : per_nat d_zero d_zero
| pn_succ : forall m m', per_nat m m' -> per_nat (d_succ m) (d_succ m')
| pn_neut : forall a a' c c', per_bot c c' -> per_nat (d_neut a c) (d_neut a' c').

Definition per_ne : rel := fun x y => exists a a' c c', x = d_neut a c /\ y = d_neut a' c' /\ per_bot c c'.

Inductive per_eq (IR : rel) (m1 m2 : domain) : rel :=
| pe_refl : forall n n', IR m1 n -> IR m2 n -> IR n n' -> per_eq IR m1 m2 (d_refl n) (d_refl n')
| pe_neut : forall a a' c c', per_bot c c' -> per_eq IR m1 m2 (d_neut a c) (d_neut a' c').

(* gluing helpers *)
Definition glu_ne (Δ : ctx) (T M : exp) (c : domain_ne) : Prop :=
  forall Δ' τ, wk Δ' τ Δ -> exists V, read_ne (length Δ') c V /\ wf_exp_eq Δ' (a_sub T τ) (a_sub M τ) (ne_to_exp V).
Definition glu_ne_typ (k : nat) (Δ : ctx) (T : exp) (c : domain_ne) : Prop :=
  forall Δ' τ, wk Δ' τ Δ -> exists V, read_ne (length Δ') c V /\ wf_exp_eq Δ' (a_typ k) (a_sub T τ) (ne_to_exp V).
Definition rb_glu (a m : domain) (Δ : ctx) (A M : exp) : Prop :=
  forall Δ' τ, wk Δ' τ Δ -> exists W, read_nf (length Δ') (d_dom a m) W /\ wf_exp_eq Δ' (a_sub A τ) (a_sub M τ) (nf_to_exp W).

Inductive glu_nat (Δ : ctx) : exp -> domain -> Prop :=
| gn_zero : forall M, wf_exp_eq Δ a_nat M a_zero -> glu_nat Δ M d_zero
| gn_succ : forall M M' m, wf_exp_eq Δ a_nat M (a_succ M') -> wf_exp Δ a_nat M' -> glu_nat Δ M' m -> glu_nat Δ M (d_succ m)
| gn_neut : forall M a c, per_bot c c -> glu_ne Δ a_nat M c -> glu_nat Δ M (d_neut a c).

Definition UFam := nat -> rel -> tpred -> epred -> domain -> domain -> Prop.

Definition univ_R (U : UFam) (j : nat) : rel := fun x y => exists R P El, U j R P El x y.
Definition univ_P (j : nat) : tpred := fun k Δ T => j < k /\ wf_exp Δ (a_typ k) T /\ wf_exp_eq Δ (a_typ k) T (a_typ j).
Definition univ_El (U : UFam) (j : nat) : epred :=
  fun Δ T M m => wf_exp Δ T M /\ (exists k, univ_P j k Δ T) /\ exists R P El, U j R P El m m /\ P j Δ M.

Definition nat_P : tpred := fun k Δ T => wf_exp Δ (a_typ k) T /\ wf_exp_eq Δ (a_typ k) T a_nat.
Definition nat_El : epred := fun Δ T M m => wf_exp Δ T M /\ (exists k, nat_P k Δ T) /\ glu_nat Δ M m.

Definition pi_R (IR : rel) (OR : domain -> domain -> rel) : rel :=
  fun f f' => forall c c', IR c c' -> exists fc fc', eval_app f c fc /\ eval_app f' c' fc' /\ OR c c' fc fc'.
Definition pi_body (IP : tpred) (IEl : epred) (OP : domain -> domain -> tpred) (k : nat) (Δ : ctx) (T A B : exp) : Prop :=
  wf_exp Δ (a_typ k) T /\ wf_exp_eq Δ (a_typ k) T (a_pi A B) /\ wf_exp (A :: Δ) (a_typ k) B /\ IP k Δ A /\
  (forall Δ' τ N n, wk Δ' τ Δ -> IEl Δ' (a_sub A τ) N n -> OP n n k Δ' (a_sub B (a_extend τ N))).
Definition pi_P IP IEl OP : tpred := fun k Δ T => exists A B, pi_body IP IEl OP k Δ T A B.
Definition pi_El (R : rel) IP IEl OP (OEl : domain -> domain -> epred) : epred :=
  fun Δ T M f => wf_exp Δ T M /\ R f f /\ exists k A B, pi_body IP IEl OP k Δ T A B /\
    (forall Δ' τ N n, wk Δ' τ Δ -> IEl Δ' (a_sub A τ) N n ->
       exists fn, eval_app f n fn /\ OEl n n Δ' (a_sub B (a_extend τ N)) (a_app (a_sub M τ) N) fn).

Definition sigma_R (IR : rel) (OR : domain -> domain -> rel) : rel :=
  fun p p' => exists p1 p1' p2 p2', eval_fst p p1 /\ eval_fst p' p1' /\ IR p1 p1' /\
                              eval_snd p p2 /\ eval_snd p' p2' /\ OR p1 p1' p2 p2'.
Definition sigma_body (IP : tpred) (IEl : epred) (OP : domain -> domain -> tpred) (k : nat) (Δ : ctx) (T A B : exp) : Prop :=
  wf_exp Δ (a_typ k) T /\ wf_exp_eq Δ (a_typ k) T (a_sigma A B) /\ wf_exp (A :: Δ) (a_typ k) B /\ IP k Δ A /\
  (forall Δ' τ N n, wk Δ' τ Δ -> IEl Δ' (a_sub A τ) N n -> OP n n k Δ' (a_sub B (a_extend τ N))).
Definition sigma_P IP IEl OP : tpred := fun k Δ T => exists A B, sigma_body IP IEl OP k Δ T A B.
Definition sigma_El (R : rel) IP IEl OP (OEl : domain -> domain -> epred) : epred :=
  fun Δ T M p => wf_exp Δ T M /\ R p p /\ exists k A B, sigma_body IP IEl OP k Δ T A B /\
    exists p1 p2, eval_fst p p1 /\ eval_snd p p2 /\ IEl Δ A (a_fst M) p1 /\
             OEl p1 p1 Δ (a_sub B (a_extend a_id (a_fst M))) (a_snd M) p2.

Definition eq_body (IP : tpred) (a m1 m2 : domain) (k : nat) (Δ : ctx) (T A M1 M2 : exp) : Prop :=
  wf_exp Δ (a_typ k) T /\ wf_exp_eq Δ (a_typ k) T (a_eq A M1 M2) /\ IP k Δ A /\
  wf_exp Δ A M1 /\ wf_exp Δ A M2 /\ rb_glu a m1 Δ A M1 /\ rb_glu a m2 Δ A M2.
Definition eq_P IP a m1 m2 : tpred := fun k Δ T => exists A M1 M2, eq_body IP a m1 m2 k Δ T A M1 M2.
Definition eq_El (R : rel) IP (IEl : epred) a m1 m2 : epred :=
  fun Δ T M m => wf_exp Δ T M /\ R m m /\ exists k A M1 M2, eq_body IP a m1 m2 k Δ T A M1 M2 /\
    ((exists n N, m = d_refl n /\ wf_exp_eq Δ T M (a_refl A N) /\ wf_exp_eq Δ A N M1 /\ wf_exp_eq Δ A N M2 /\ IEl Δ A N n) \/
     (exists b c, m = d_neut b c /\ glu_ne Δ T M c)).

Definition neut_P (c : domain_ne) : tpred := fun k Δ T => wf_exp Δ (a_typ k) T /\ glu_ne_typ k Δ T c.
Definition neut_El (c : domain_ne) : epred :=
  fun Δ T M m => wf_exp Δ T M /\ (exists k, neut_P c k Δ T) /\ per_ne m m /\ exists b c', m = d_neut b c' /\ glu_ne Δ T M c'.

Inductive pc (i : nat) (U : UFam) : rel -> tpred -> epred -> domain -> domain -> Prop :=
| pc_univ : forall j R P El, j < i ->
    rel_iff R (univ_R U j) -> tpred_iff P (univ_P j) -> epred_iff El (univ_El U j) ->
    pc i U R P El (d_univ j) (d_univ j)
| pc_nat : forall R P El,
    rel_iff R per_nat -> tpred_iff P nat_P -> epred_iff El nat_El ->
    pc i U R P El d_nat d_nat
| pc_pi : forall a a' ρ ρ' B B' IR IP IEl (OR : domain -> domain -> rel) (OP : domain -> domain -> tpred) (OEl : domain -> domain -> epred) R P El,
    pc i U IR IP IEl a a' ->
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') ->
    rel_iff R (pi_R IR OR) -> tpred_iff P (pi_P IP IEl OP) -> epred_iff El (pi_El R IP IEl OP OEl) ->
    pc i U R P El (d_pi a ρ B) (d_pi a' ρ' B')
| pc_sigma : forall a a' ρ ρ' B B' IR IP IEl (OR : domain -> domain -> rel) (OP : domain -> domain -> tpred) (OEl : domain -> domain -> epred) R P El,
    pc i U IR IP IEl a a' ->
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') ->
    rel_iff R (sigma_R IR OR) -> tpred_iff P (sigma_P IP IEl OP) -> epred_iff El (sigma_El R IP IEl OP OEl) ->
    pc i U R P El (d_sigma a ρ B) (d_sigma a' ρ' B')
| pc_eq : forall a a' m1 m1' m2 m2' IR IP IEl R P El,
    pc i U IR IP IEl a a' -> IR m1 m1' -> IR m2 m2' ->
    rel_iff R (per_eq IR m1 m2) -> tpred_iff P (eq_P IP a m1 m2) -> epred_iff El (eq_El R IP IEl a m1 m2) ->
    pc i U R P El (d_eq a m1 m2) (d_eq a' m1' m2')
| pc_neut : forall b b' c c' R P El,
    per_bot c c' ->
    rel_iff R per_ne -> tpred_iff P (neut_P c) -> epred_iff El (neut_El c) ->
    pc i U R P El (d_neut b c) (d_neut b' c').

Fixpoint Ufam (i : nat) : UFam :=
  match i with
  | 0 => fun _ _ _ _ _ _ => False
  | S i' => fun j R P El a a' => (j = i' /\ pc i' (Ufam i') R P El a a') \/ Ufam i' j R P El a a'
  end.

Definition per i := pc i (Ufam i).

Lemma Ufam_iff : forall i j R P El a a', Ufam i j R P El a a' <-> j < i /\ per j R P El a a'.
Proof.
  induction i; simpl; intros; split; intros.
  - contradiction.
  - lia.
  - destruct H as [[? ?]|?]; subst; [split; auto|]. apply IHi in H as [? ?]. split; auto.
  - destruct H. destruct (Nat.eq_dec j i); subst; [left; auto|right]. apply IHi; split; auto. lia.
Qed.

Lemma pc_resp : forall i U R P El a a' R' P' El', pc i U R P El a a' ->
  rel_iff R R' -> tpred_iff P P' -> epred_iff El El' -> pc i U R' P' El' a a'.
Proof.
  intros * H HR HP HE. unfold rel_iff, tpred_iff, epred_iff in *.
  destruct H.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
    unfold pi_El in *. rewrite H4. split; intros [? [? ?]]; repeat split; auto; apply HR; auto.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
    unfold sigma_El in *. rewrite H4. split; intros [? [? ?]]; repeat split; auto; apply HR; auto.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
    unfold eq_El in *. rewrite H4. split; intros [? [? ?]]; repeat split; auto; apply HR; auto.
  - econstructor; eauto; unfold rel_iff, tpred_iff, epred_iff in *; intros; rewrite <- ?HR, <- ?HP, <- ?HE; eauto.
Qed.

(* ===================== PER ===================== *)

#[export] Hint Constructors per_nat per_eq glu_nat read_nf read_ne read_typ eval_exp eval_app eval_fst eval_snd eval_natrec eval_eqrec eval_sub : dom.

Lemma per_bot_sym : forall c c', per_bot c c' -> per_bot c' c.
Proof. unfold per_bot; intros. destruct (H s) as [? [? ?]]; eauto. Qed.
Lemma per_bot_trans : forall c c' c'', per_bot c c' -> per_bot c' c'' -> per_bot c c''.
Proof. unfold per_bot; intros. destruct (H s) as [? [? ?]]; destruct (H0 s) as [? [? ?]]; read_det; eauto. Qed.
Lemma per_top_sym : forall c c', per_top c c' -> per_top c' c.
Proof. unfold per_top; intros. destruct (H s) as [? [? ?]]; eauto. Qed.
Lemma per_top_trans : forall c c' c'', per_top c c' -> per_top c' c'' -> per_top c c''.
Proof. unfold per_top; intros. destruct (H s) as [? [? ?]]; destruct (H0 s) as [? [? ?]]; read_det; eauto. Qed.
Lemma per_top_typ_sym : forall c c', per_top_typ c c' -> per_top_typ c' c.
Proof. unfold per_top_typ; intros. destruct (H s) as [? [? ?]]; eauto. Qed.
Lemma per_top_typ_trans : forall c c' c'', per_top_typ c c' -> per_top_typ c' c'' -> per_top_typ c c''.
Proof. unfold per_top_typ; intros. destruct (H s) as [? [? ?]]; destruct (H0 s) as [? [? ?]]; read_det; eauto. Qed.
Lemma per_bot_var : forall x, per_bot (d_var x) (d_var x).
Proof. unfold per_bot; eauto with dom. Qed.
#[export] Hint Resolve per_bot_sym per_bot_trans per_bot_var : dom.

Lemma per_nat_sym : forall m m', per_nat m m' -> per_nat m' m.
Proof. induction 1; eauto with dom. Qed.
Lemma per_nat_trans : forall m m', per_nat m m' -> forall m'', per_nat m' m'' -> per_nat m m''.
Proof. induction 1; intros m'' H'; inversion H'; subst; eauto with dom. Qed.
Lemma per_ne_sym : forall m m', per_ne m m' -> per_ne m' m.
Proof. unfold per_ne; intros; destruct H as (? & ? & ? & ? & ? & ? & ?); subst; do 4 eexists; eauto with dom. Qed.
Lemma per_ne_trans : forall m m' m'', per_ne m m' -> per_ne m' m'' -> per_ne m m''.
Proof.
  unfold per_ne; intros; destruct H as (? & ? & ? & ? & ? & ? & ?); destruct H0 as (? & ? & ? & ? & ? & ? & ?); subst.
  inversion H0; subst. do 4 eexists; eauto with dom.
Qed.

Lemma glu_nat_per : forall Δ M m, glu_nat Δ M m -> per_nat m m.
Proof. induction 1; eauto with dom. Qed.

(* ---------- basic projections ---------- *)

Ltac unf := unfold rel_iff, tpred_iff, epred_iff in *.

Lemma pc_El_R : forall i U R P El a a', pc i U R P El a a' -> forall Δ T M m, El Δ T M m -> R m m.
Proof.
  intros * H; destruct H; intros Δ T M m HE; unf.
  - apply H2 in HE as (? & ? & ? & ? & ? & ? & ?). apply H0. do 3 eexists; eauto.
  - apply H1 in HE as (? & ? & ?). apply H. eapply glu_nat_per; eauto.
  - apply H4 in HE as (? & ? & ?). auto.
  - apply H4 in HE as (? & ? & ?). auto.
  - apply H4 in HE as (? & ? & ?). auto.
  - apply H2 in HE as (? & ? & ? & ?). apply H0. auto.
Qed.

Lemma pc_El_typ : forall i U R P El a a', pc i U R P El a a' -> forall Δ T M m, El Δ T M m -> wf_exp Δ T M.
Proof.
  intros * H; destruct H; intros Δ T M m HE; unf.
  - apply H2 in HE; firstorder.
  - apply H1 in HE; firstorder.
  - apply H4 in HE; firstorder.
  - apply H4 in HE; firstorder.
  - apply H4 in HE; firstorder.
  - apply H2 in HE; firstorder.
Qed.

Lemma pc_P_typ : forall i U R P El a a', pc i U R P El a a' -> forall k Δ T, P k Δ T -> wf_exp Δ (a_typ k) T.
Proof.
  intros * H; destruct H; intros k Δ T HP; unf.
  - apply H1 in HP; firstorder.
  - apply H0 in HP; firstorder.
  - apply H3 in HP; unfold pi_P, pi_body in HP; firstorder.
  - apply H3 in HP; unfold sigma_P, sigma_body in HP; firstorder.
  - apply H3 in HP; unfold eq_P, eq_body in HP; firstorder.
  - apply H1 in HP; firstorder.
Qed.

Lemma pc_El_P : forall i U R P El a a', pc i U R P El a a' -> forall Δ T M m, El Δ T M m -> exists k, P k Δ T.
Proof.
  intros * H; destruct H; intros Δ T M m HE; unf.
  - apply H2 in HE as (? & [k ?] & ?). exists k. apply H1; auto.
  - apply H1 in HE as (? & [k ?] & ?). exists k. apply H0; auto.
  - apply H4 in HE as (? & ? & k & A0 & B0 & ? & ?). exists k. apply H3. do 2 eexists; eauto.
  - apply H4 in HE as (? & ? & k & A0 & B0 & ? & ?). exists k. apply H3. do 2 eexists; eauto.
  - apply H4 in HE as (? & ? & k & A & M1 & M2 & ? & ?). exists k. apply H3. do 3 eexists; eauto.
  - apply H2 in HE as (? & [k ?] & ?). exists k. apply H1; auto.
Qed.

(* ---------- iff helpers ---------- *)

Lemma per_eq_iff : forall IR IR' m1 m2, rel_iff IR IR' -> rel_iff (per_eq IR m1 m2) (per_eq IR' m1 m2).
Proof. unf; intros; split; intros HH; destruct HH; econstructor; try apply H; eauto. Qed.

Lemma pi_R_iff : forall IR IR' OR OR', rel_iff IR IR' -> (forall c c', IR c c' -> rel_iff (OR c c') (OR' c c')) ->
  rel_iff (pi_R IR OR) (pi_R IR' OR').
Proof.
  unfold pi_R; unf; intros; split; intros HH c c' Hc.
  - assert (IR c c') by (apply H; auto). destruct (HH _ _ H1) as (? & ? & ? & ? & ?). do 2 eexists; split; eauto. split; eauto. apply H0; auto.
  - destruct (HH _ _ (proj1 (H _ _) Hc)) as (? & ? & ? & ? & ?). do 2 eexists; split; eauto. split; eauto. apply H0; auto.
Qed.

Lemma sigma_R_iff : forall IR IR' OR OR', rel_iff IR IR' -> (forall c c', IR c c' -> rel_iff (OR c c') (OR' c c')) ->
  rel_iff (sigma_R IR OR) (sigma_R IR' OR').
Proof.
  unfold sigma_R; unf; intros; split; intros HH.
  - destruct HH as (p1 & p1' & p2 & p2' & ? & ? & ? & ? & ? & ?). exists p1, p1', p2, p2'. repeat split; auto. apply H; auto. apply H0; auto.
  - destruct HH as (p1 & p1' & p2 & p2' & ? & ? & ? & ? & ? & ?). exists p1, p1', p2, p2'.
    assert (IR p1 p1') by (apply H; auto). repeat split; auto. apply H0; auto.
Qed.

Lemma pi_body_iff : forall IP IP' IEl IEl' OP OP' k Δ T A B,
  tpred_iff IP IP' -> epred_iff IEl IEl' -> (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  pi_body IP IEl OP k Δ T A B <-> pi_body IP' IEl' OP' k Δ T A B.
Proof.
  unfold pi_body; unf; intros; split; intros (? & ? & ? & ? & HH); repeat split; auto; try apply H; auto.
  - intros Δ' τ N n Hw HI. assert (HI0 : IEl Δ' (a_sub A τ) N n) by (apply H0; auto). apply (proj1 (H1 _ _ _ _ HI0 _ _ _)). apply HH; auto.
  - intros Δ' τ N n Hw HI. assert (HI0 : IEl' Δ' (a_sub A τ) N n) by (apply H0; auto). apply (proj2 (H1 _ _ _ _ HI _ _ _)). apply HH; auto.
Qed.

Lemma sigma_body_iff : forall IP IP' IEl IEl' OP OP' k Δ T A B,
  tpred_iff IP IP' -> epred_iff IEl IEl' -> (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  sigma_body IP IEl OP k Δ T A B <-> sigma_body IP' IEl' OP' k Δ T A B.
Proof.
  unfold sigma_body; unf; intros; split; intros (? & ? & ? & ? & HH); repeat split; auto; try apply H; auto.
  - intros Δ' τ N n Hw HI. assert (HI0 : IEl Δ' (a_sub A τ) N n) by (apply H0; auto). apply (proj1 (H1 _ _ _ _ HI0 _ _ _)). apply HH; auto.
  - intros Δ' τ N n Hw HI. assert (HI0 : IEl' Δ' (a_sub A τ) N n) by (apply H0; auto). apply (proj2 (H1 _ _ _ _ HI _ _ _)). apply HH; auto.
Qed.

Lemma pi_P_iff : forall IP IP' IEl IEl' OP OP',
  tpred_iff IP IP' -> epred_iff IEl IEl' -> (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  tpred_iff (pi_P IP IEl OP) (pi_P IP' IEl' OP').
Proof.
  unfold pi_P; intros; intros k Δ T; split; intros (A & B & HH); exists A, B; [apply (proj1 (pi_body_iff _ _ _ _ _ _ k Δ T A B H H0 H1))|apply (proj2 (pi_body_iff _ _ _ _ _ _ k Δ T A B H H0 H1))]; auto.
Qed.

Lemma sigma_P_iff : forall IP IP' IEl IEl' OP OP',
  tpred_iff IP IP' -> epred_iff IEl IEl' -> (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  tpred_iff (sigma_P IP IEl OP) (sigma_P IP' IEl' OP').
Proof.
  unfold sigma_P; intros; intros k Δ T; split; intros (A & B & HH); exists A, B; [apply (proj1 (sigma_body_iff _ _ _ _ _ _ k Δ T A B H H0 H1))|apply (proj2 (sigma_body_iff _ _ _ _ _ _ k Δ T A B H H0 H1))]; auto.
Qed.

Lemma pi_El_iff : forall R R' IP IP' IEl IEl' OP OP' OEl OEl',
  rel_iff R R' -> tpred_iff IP IP' -> epred_iff IEl IEl' ->
  (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  (forall Δ T M n, IEl Δ T M n -> epred_iff (OEl n n) (OEl' n n)) ->
  epred_iff (pi_El R IP IEl OP OEl) (pi_El R' IP' IEl' OP' OEl').
Proof.
  unfold pi_El; intros R R' IP IP' IEl IEl' OP OP' OEl OEl' HR HP HE HO HOE Δ T M m.
  split; intros (Ht & Hr & k & A & B & Hb & HH); (split; [exact Ht|split; [apply HR; exact Hr|]]); exists k, A, B.
  - split; [apply (proj1 (pi_body_iff _ _ _ _ _ _ k Δ T A B HP HE HO)); exact Hb|].
    intros Δ' τ N n Hw HI. assert (HI0 : IEl Δ' (a_sub A τ) N n) by (apply HE; exact HI).
    destruct (HH _ _ _ _ Hw HI0) as (fn & Hfn & HO').
    exists fn; split; [exact Hfn|]. apply (proj1 (HOE _ _ _ _ HI0 _ _ _ _)); exact HO'.
  - split; [apply (proj2 (pi_body_iff _ _ _ _ _ _ k Δ T A B HP HE HO)); exact Hb|].
    intros Δ' τ N n Hw HI. assert (HI0 : IEl' Δ' (a_sub A τ) N n) by (apply HE; exact HI).
    destruct (HH _ _ _ _ Hw HI0) as (fn & Hfn & HO').
    exists fn; split; [exact Hfn|]. apply (proj2 (HOE _ _ _ _ HI _ _ _ _)); exact HO'.
Qed.

Lemma sigma_El_iff : forall R R' IP IP' IEl IEl' OP OP' OEl OEl',
  rel_iff R R' -> tpred_iff IP IP' -> epred_iff IEl IEl' ->
  (forall Δ T M n, IEl Δ T M n -> tpred_iff (OP n n) (OP' n n)) ->
  (forall Δ T M n, IEl Δ T M n -> epred_iff (OEl n n) (OEl' n n)) ->
  epred_iff (sigma_El R IP IEl OP OEl) (sigma_El R' IP' IEl' OP' OEl').
Proof.
  unfold sigma_El; intros R R' IP IP' IEl IEl' OP OP' OEl OEl' HR HP HE HO HOE Δ T M m.
  split; intros (Ht & Hr & k & A & B & Hb & p1 & p2 & H1 & H2 & HI & HO'); (split; [exact Ht|split; [apply HR; exact Hr|]]); exists k, A, B.
  - split; [apply (proj1 (sigma_body_iff _ _ _ _ _ _ k Δ T A B HP HE HO)); exact Hb|].
    exists p1, p2. repeat split; auto. apply HE; auto. apply (proj1 (HOE _ _ _ _ HI _ _ _ _)); auto.
  - split; [apply (proj2 (sigma_body_iff _ _ _ _ _ _ k Δ T A B HP HE HO)); exact Hb|].
    exists p1, p2. assert (HI0 : IEl Δ A (a_fst M) p1) by (apply HE; auto).
    repeat split; auto. apply (proj2 (HOE _ _ _ _ HI0 _ _ _ _)); auto.
Qed.

Lemma eq_P_iff : forall IP IP' a m1 m2, tpred_iff IP IP' -> tpred_iff (eq_P IP a m1 m2) (eq_P IP' a m1 m2).
Proof.
  unfold eq_P, eq_body; unf; intros; split; intros (A & M1 & M2 & ? & ? & ? & ? & ? & ? & ?); exists A, M1, M2; repeat split; auto; apply H; auto.
Qed.

Lemma eq_El_iff : forall R R' IP IP' IEl IEl' a m1 m2, rel_iff R R' -> tpred_iff IP IP' -> epred_iff IEl IEl' ->
  epred_iff (eq_El R IP IEl a m1 m2) (eq_El R' IP' IEl' a m1 m2).
Proof.
  unfold eq_El, eq_body; unf; intros; split; intros (? & ? & k & A & M1 & M2 & (? & ? & ? & ? & ? & ? & ?) & HH); (split; [auto|split; [apply H; auto|]]);
    exists k, A, M1, M2; (split; [repeat split; auto; apply H0; auto|]);
    (destruct HH as [(n & N & ? & ? & ? & ? & ?)|?]; [left; exists n, N; repeat split; auto; apply H1; auto|right; auto]).
Qed.

(* ---------- inversion lemmas ---------- *)

Lemma pc_inv_univ_l : forall i U R P El j x, pc i U R P El (d_univ j) x ->
  x = d_univ j /\ j < i /\ rel_iff R (univ_R U j) /\ tpred_iff P (univ_P j) /\ epred_iff El (univ_El U j).
Proof. intros * H; inversion H; subst; auto. Qed.
Lemma pc_inv_univ_r : forall i U R P El j x, pc i U R P El x (d_univ j) ->
  x = d_univ j /\ j < i /\ rel_iff R (univ_R U j) /\ tpred_iff P (univ_P j) /\ epred_iff El (univ_El U j).
Proof. intros * H; inversion H; subst; auto. Qed.
Lemma pc_inv_nat_l : forall i U R P El x, pc i U R P El d_nat x ->
  x = d_nat /\ rel_iff R per_nat /\ tpred_iff P nat_P /\ epred_iff El nat_El.
Proof. intros * H; inversion H; subst; auto. Qed.
Lemma pc_inv_nat_r : forall i U R P El x, pc i U R P El x d_nat ->
  x = d_nat /\ rel_iff R per_nat /\ tpred_iff P nat_P /\ epred_iff El nat_El.
Proof. intros * H; inversion H; subst; auto. Qed.
Lemma pc_inv_neut_l : forall i U R P El b c x, pc i U R P El (d_neut b c) x ->
  exists b' c', x = d_neut b' c' /\ per_bot c c' /\ rel_iff R per_ne /\ tpred_iff P (neut_P c) /\ epred_iff El (neut_El c).
Proof. intros * H; inversion H; subst; do 2 eexists; eauto. Qed.
Lemma pc_inv_neut_r : forall i U R P El b c x, pc i U R P El x (d_neut b c) ->
  exists b' c', x = d_neut b' c' /\ per_bot c' c /\ rel_iff R per_ne /\ tpred_iff P (neut_P c') /\ epred_iff El (neut_El c').
Proof. intros * H; inversion H; subst; do 2 eexists; eauto. Qed.
Lemma pc_inv_eq_l : forall i U R P El a m1 m2 x, pc i U R P El (d_eq a m1 m2) x ->
  exists a' m1' m2' IR IP IEl, x = d_eq a' m1' m2' /\ pc i U IR IP IEl a a' /\ IR m1 m1' /\ IR m2 m2' /\
    rel_iff R (per_eq IR m1 m2) /\ tpred_iff P (eq_P IP a m1 m2) /\ epred_iff El (eq_El R IP IEl a m1 m2).
Proof. intros * H; inversion H; subst; do 6 eexists; eauto 10. Qed.
Lemma pc_inv_eq_r : forall i U R P El a m1 m2 x, pc i U R P El x (d_eq a m1 m2) ->
  exists a' m1' m2' IR IP IEl, x = d_eq a' m1' m2' /\ pc i U IR IP IEl a' a /\ IR m1' m1 /\ IR m2' m2 /\
    rel_iff R (per_eq IR m1' m2') /\ tpred_iff P (eq_P IP a' m1' m2') /\ epred_iff El (eq_El R IP IEl a' m1' m2').
Proof. intros * H; inversion H; subst; do 6 eexists; eauto 10. Qed.
Lemma pc_inv_pi_l : forall i U R P El a ρ B x, pc i U R P El (d_pi a ρ B) x ->
  exists a' ρ' B' IR IP IEl OR OP OEl, x = d_pi a' ρ' B' /\ pc i U IR IP IEl a a' /\
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') /\
    rel_iff R (pi_R IR OR) /\ tpred_iff P (pi_P IP IEl OP) /\ epred_iff El (pi_El R IP IEl OP OEl).
Proof. intros * H; inversion H; subst; do 9 eexists; eauto 10. Qed.
Lemma pc_inv_pi_r : forall i U R P El a' ρ' B' x, pc i U R P El x (d_pi a' ρ' B') ->
  exists a ρ B IR IP IEl OR OP OEl, x = d_pi a ρ B /\ pc i U IR IP IEl a a' /\
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') /\
    rel_iff R (pi_R IR OR) /\ tpred_iff P (pi_P IP IEl OP) /\ epred_iff El (pi_El R IP IEl OP OEl).
Proof. intros * H; inversion H; subst; do 9 eexists; eauto 10. Qed.
Lemma pc_inv_sigma_l : forall i U R P El a ρ B x, pc i U R P El (d_sigma a ρ B) x ->
  exists a' ρ' B' IR IP IEl OR OP OEl, x = d_sigma a' ρ' B' /\ pc i U IR IP IEl a a' /\
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') /\
    rel_iff R (sigma_R IR OR) /\ tpred_iff P (sigma_P IP IEl OP) /\ epred_iff El (sigma_El R IP IEl OP OEl).
Proof. intros * H; inversion H; subst; do 9 eexists; eauto 10. Qed.
Lemma pc_inv_sigma_r : forall i U R P El a' ρ' B' x, pc i U R P El x (d_sigma a' ρ' B') ->
  exists a ρ B IR IP IEl OR OP OEl, x = d_sigma a ρ B /\ pc i U IR IP IEl a a' /\
    (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') /\
    rel_iff R (sigma_R IR OR) /\ tpred_iff P (sigma_P IP IEl OP) /\ epred_iff El (sigma_El R IP IEl OP OEl).
Proof. intros * H; inversion H; subst; do 9 eexists; eauto 10. Qed.

Lemma rel_iff_ts : forall R R' X, rel_iff R X -> rel_iff R' X -> rel_iff R R'.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma tpred_iff_ts : forall R R' X, tpred_iff R X -> tpred_iff R' X -> tpred_iff R R'.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma epred_iff_ts : forall R R' X, epred_iff R X -> epred_iff R' X -> epred_iff R R'.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma rel_iff_trans : forall R R' R'', rel_iff R R' -> rel_iff R' R'' -> rel_iff R R''.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma tpred_iff_trans : forall R R' R'', tpred_iff R R' -> tpred_iff R' R'' -> tpred_iff R R''.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma epred_iff_trans : forall R R' R'', epred_iff R R' -> epred_iff R' R'' -> epred_iff R R''.
Proof. unf; intros; rewrite H, H0; tauto. Qed.
Lemma rel_iff_sym : forall R R', rel_iff R R' -> rel_iff R' R.
Proof. unf; intros; rewrite H; tauto. Qed.
Lemma tpred_iff_sym : forall R R', tpred_iff R R' -> tpred_iff R' R.
Proof. unf; intros; rewrite H; tauto. Qed.
Lemma epred_iff_sym : forall R R', epred_iff R R' -> epred_iff R' R.
Proof. unf; intros; rewrite H; tauto. Qed.
Lemma rel_iff_refl : forall R, rel_iff R R.
Proof. unf; tauto. Qed.
Lemma tpred_iff_refl : forall R, tpred_iff R R.
Proof. unf; tauto. Qed.
Lemma epred_iff_refl : forall R, epred_iff R R.
Proof. unf; tauto. Qed.
#[export] Hint Resolve rel_iff_refl tpred_iff_refl epred_iff_refl : dom.

Ltac iff3 := split; [eapply rel_iff_ts; eassumption|split; [eapply tpred_iff_ts; eassumption|eapply epred_iff_ts; eassumption]].

(* ---------- left determinism ---------- *)

Lemma pc_left_det : forall i U R P El a a', pc i U R P El a a' ->
  forall R' P' El' a'', pc i U R' P' El' a a'' -> rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El'.
Proof.
  induction 1; intros R0 P0 El0 a0 H'.
  - apply pc_inv_univ_l in H' as (-> & ? & ? & ? & ?). iff3.
  - apply pc_inv_nat_l in H' as (-> & ? & ? & ?). iff3.
  - apply pc_inv_pi_l in H' as (a0' & ρ0 & B0 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd' & Hex' & Hcod' & HR' & HP' & HE').
    destruct (IHpc _ _ _ _ Hd') as (HIR & HIP & HIE).
    assert (Hc : forall c c', IR c c' -> rel_iff (OR c c') (OR0 c c') /\ tpred_iff (OP c c') (OP0 c c') /\ epred_iff (OEl c c') (OEl0 c c')).
    { intros c c' Hcc. destruct (H0 _ _ Hcc) as (b & b' & ? & ?).
      destruct (Hex' c c') as (b0 & b0' & ? & ?). apply HIR; auto. dir_det.
      eapply H2; eauto. eapply Hcod'; eauto. apply HIR; auto. }
    assert (HRR : rel_iff R R0).
    { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto].
      apply pi_R_iff; auto. intros; apply Hc; auto. }
    assert (Hd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
    split; [auto|split].
    + eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto].
      apply pi_P_iff; auto. intros; apply Hc; eauto.
    + eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto].
      apply pi_El_iff; auto; intros; apply Hc; eauto.
  - apply pc_inv_sigma_l in H' as (a0' & ρ0 & B0 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd' & Hex' & Hcod' & HR' & HP' & HE').
    destruct (IHpc _ _ _ _ Hd') as (HIR & HIP & HIE).
    assert (Hc : forall c c', IR c c' -> rel_iff (OR c c') (OR0 c c') /\ tpred_iff (OP c c') (OP0 c c') /\ epred_iff (OEl c c') (OEl0 c c')).
    { intros c c' Hcc. destruct (H0 _ _ Hcc) as (b & b' & ? & ?).
      destruct (Hex' c c') as (b0 & b0' & ? & ?). apply HIR; auto. dir_det.
      eapply H2; eauto. eapply Hcod'; eauto. apply HIR; auto. }
    assert (HRR : rel_iff R R0).
    { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto].
      apply sigma_R_iff; auto. intros; apply Hc; auto. }
    assert (Hd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
    split; [auto|split].
    + eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto].
      apply sigma_P_iff; auto. intros; apply Hc; eauto.
    + eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto].
      apply sigma_El_iff; auto; intros; apply Hc; eauto.
  - apply pc_inv_eq_l in H' as (a0' & m10 & m20 & IR0 & IP0 & IEl0 & -> & Hd' & ? & ? & HR' & HP' & HE').
    destruct (IHpc _ _ _ _ Hd') as (HIR & HIP & HIE).
    assert (HRR : rel_iff R R0).
    { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto]. apply per_eq_iff; auto. }
    split; [auto|split].
    + eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto]. apply eq_P_iff; auto.
    + eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto]. apply eq_El_iff; auto.
  - apply pc_inv_neut_l in H' as (? & ? & -> & ? & ? & ? & ?). iff3.
Qed.

(* ---------- cumulativity ---------- *)

Lemma Ufam_S : forall i j R P El a a', j < i -> (Ufam (S i) j R P El a a' <-> Ufam i j R P El a a').
Proof. intros; simpl; split; intros; [destruct H0 as [[? ?]|?]; [lia|auto]|right; auto]. Qed.

Lemma univ_R_S : forall i j, j < i -> rel_iff (univ_R (Ufam i) j) (univ_R (Ufam (S i)) j).
Proof.
  unfold univ_R; unf; intros; split; intros (R & P & El & HH); exists R, P, El; apply Ufam_S; auto.
Qed.
Lemma univ_El_S : forall i j, j < i -> epred_iff (univ_El (Ufam i) j) (univ_El (Ufam (S i)) j).
Proof.
  unfold univ_El; unf; intros; split; intros (? & ? & R & P & El & HH & ?); split; auto; split; auto; exists R, P, El; split; auto; apply Ufam_S; auto.
Qed.

Ltac pc_ind H := induction H as [ j R P El Hj HR HP HE
| R P El HR HP HE
| a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El Hd IHd Hex Hcod IHcod HR HP HE
| a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El Hd IHd Hex Hcod IHcod HR HP HE
| a a' m1 m1' m2 m2' IR IP IEl R P El Hd IHd Hm1 Hm2 HR HP HE
| b b' c c' R P El Hc HR HP HE ].

Lemma per_cumu : forall i R P El a a', per i R P El a a' -> per (S i) R P El a a'.
Proof.
  unfold per; intros * H. pc_ind H.
  - eapply pc_univ; [lia|eapply rel_iff_trans; [eauto|apply univ_R_S; auto]|eauto|eapply epred_iff_trans; [eauto|apply univ_El_S; auto]].
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma per_cumu_le : forall i j R P El a a', per i R P El a a' -> i <= j -> per j R P El a a'.
Proof. intros. induction H0; auto. apply per_cumu; auto. Qed.

Lemma per_left_det : forall i j R P El a a' R' P' El' a'', per i R P El a a' -> per j R' P' El' a a'' ->
  rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El'.
Proof.
  intros. eapply pc_left_det; [eapply (per_cumu_le i (max i j)); eauto; lia|eapply (per_cumu_le j (max i j)); eauto; lia].
Qed.

(* ---------- realizability (PER level) ---------- *)

Lemma per_real : forall i R P El a a', per i R P El a a' ->
  per_top_typ a a' /\ (forall c c', per_bot c c' -> R (d_neut a c) (d_neut a' c')) /\
  (forall m m', R m m' -> per_top (d_dom a m) (d_dom a' m')).
Proof.
  intro i; induction i as [i IHi] using lt_wf_ind; intros * H.
  unfold per in H; pc_ind H; unf.
  - split; [|split].
    + intros s; eauto with dom.
    + intros. apply HR. exists per_ne, (neut_P c), (neut_El c). apply Ufam_iff; split; auto.
      econstructor; eauto with dom.
    + intros m m' Hm. apply HR in Hm as (R' & P' & El' & Hm). apply Ufam_iff in Hm as [? Hm].
      destruct (IHi _ H _ _ _ _ _ Hm) as [Ht _]. intros s. destruct (Ht s) as (A & ? & ?). eauto with dom.
  - split; [|split].
    + intros s; eauto with dom.
    + intros; apply HR; eauto with dom.
    + intros m m' Hm. apply HR in Hm. clear HR. induction Hm; intros s.
      * eauto with dom.
      * destruct (IHHm s) as (W & ? & ?). eauto with dom.
      * destruct (H s) as (V & ? & ?). eauto with dom.
  - destruct IHd as (Ht & Hb & Hm).
    assert (Hv : forall s, IR (d_neut a (d_var s)) (d_neut a' (d_var s))) by eauto with dom.
    split; [|split].
    + intros s. destruct (Ht s) as (A & ? & ?).
      destruct (Hex _ _ (Hv s)) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ (Hv s) Hb1 Hb2) as (Ht' & _ & _). destruct (Ht' (S s)) as (B0 & ? & ?).
      eauto with dom.
    + intros c c' Hcc. apply HR. intros n n' Hn.
      destruct (Hex _ _ Hn) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ Hn Hb1 Hb2) as (_ & Hb' & _).
      do 2 eexists; split; [econstructor; eauto|split; [econstructor; eauto|]].
      apply Hb'. intros s. destruct (Hcc s) as (V & ? & ?). destruct (Hm _ _ Hn s) as (W & ? & ?). eauto with dom.
    + intros f f' Hf. apply HR in Hf. intros s.
      destruct (Ht s) as (A & ? & ?).
      destruct (Hf _ _ (Hv s)) as (fs & fs' & ? & ? & Hfs).
      destruct (Hex _ _ (Hv s)) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ (Hv s) Hb1 Hb2) as (_ & _ & Hm'). destruct (Hm' _ _ Hfs (S s)) as (W & ? & ?).
      eauto with dom.
  - destruct IHd as (Ht & Hb & Hm).
    assert (Hv : forall s, IR (d_neut a (d_var s)) (d_neut a' (d_var s))) by eauto with dom.
    split; [|split].
    + intros s. destruct (Ht s) as (A & ? & ?).
      destruct (Hex _ _ (Hv s)) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ (Hv s) Hb1 Hb2) as (Ht' & _ & _). destruct (Ht' (S s)) as (B0 & ? & ?).
      eauto with dom.
    + intros c c' Hcc. apply HR.
      assert (H1 : IR (d_neut a (d_fst c)) (d_neut a' (d_fst c'))).
      { apply Hb. intros s. destruct (Hcc s) as (V & ? & ?). eauto with dom. }
      destruct (Hex _ _ H1) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ H1 Hb1 Hb2) as (_ & Hb' & _).
      do 4 eexists; split; [econstructor|split; [econstructor|split; [eauto|split; [econstructor; eauto|split; [econstructor; eauto|]]]]].
      apply Hb'. intros s. destruct (Hcc s) as (V & ? & ?). eauto with dom.
    + intros p p' Hp. apply HR in Hp as (p1 & p1' & p2 & p2' & ? & ? & Hp1 & ? & ? & Hp2). intros s.
      destruct (Ht s) as (A & ? & ?).
      destruct (Hex _ _ (Hv s)) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ (Hv s) Hb1 Hb2) as (Ht' & _ & _). destruct (Ht' (S s)) as (B0 & ? & ?).
      destruct (Hex _ _ Hp1) as (c & c' & Hc1 & Hc2).
      destruct (IHcod _ _ _ _ Hp1 Hc1 Hc2) as (_ & _ & Hm'). destruct (Hm' _ _ Hp2 s) as (N & ? & ?).
      destruct (Hm _ _ Hp1 s) as (M & ? & ?).
      eexists; split; econstructor; eauto.
  - destruct IHd as (Ht & Hb & Hm).
    split; [|split].
    + intros s. destruct (Ht s) as (A & ? & ?). destruct (Hm _ _ Hm1 s) as (M1 & ? & ?). destruct (Hm _ _ Hm2 s) as (M2 & ? & ?).
      eauto with dom.
    + intros; apply HR; econstructor; eauto.
    + intros x y Hxy. apply HR in Hxy. destruct Hxy; intros s.
      * destruct (Ht s) as (A & ? & ?). destruct (Hm _ _ H1 s) as (N & ? & ?). eauto with dom.
      * destruct (H s) as (V & ? & ?). eauto with dom.
  - split; [|split].
    + intros s. destruct (Hc s) as (V & ? & ?). eauto with dom.
    + intros; apply HR. do 4 eexists; eauto.
    + intros x y Hxy. apply HR in Hxy as (? & ? & ? & ? & -> & -> & Hb). intros s.
      destruct (Hb s) as (V & ? & ?). eauto with dom.
Qed.

(* ---------- symmetry / transitivity / right determinism ---------- *)

Lemma per_eq_iff2 : forall IR IR0 m1 m2 m10 m20,
  (forall x y, IR x y -> IR y x) -> (forall x y z, IR x y -> IR y z -> IR x z) ->
  rel_iff IR IR0 -> IR m1 m10 -> IR m2 m20 -> rel_iff (per_eq IR m1 m2) (per_eq IR0 m10 m20).
Proof.
  unf; intros * Hs Ht Hi H1 H2 x y; split; intros HH; destruct HH as [n n' Hn1 Hn2 Hnn | ? ? ? ? Hb].
  - constructor; apply Hi; [exact (Ht _ _ _ (Hs _ _ H1) Hn1)|exact (Ht _ _ _ (Hs _ _ H2) Hn2)|exact Hnn].
  - constructor; auto.
  - apply Hi in Hn1, Hn2, Hnn. constructor; [exact (Ht _ _ _ H1 Hn1)|exact (Ht _ _ _ H2 Hn2)|exact Hnn].
  - constructor; auto.
Qed.

Lemma rb_glu_iff : forall a m a0 m0 Δ A M, per_top (d_dom a m) (d_dom a0 m0) -> (rb_glu a m Δ A M <-> rb_glu a0 m0 Δ A M).
Proof.
  unfold rb_glu, per_top; intros; split; intros HH Δ' τ Hw; destruct (HH _ _ Hw) as (W & ? & ?);
    destruct (H (length Δ')) as (W' & ? & ?); read_det; eauto.
Qed.

Lemma eq_body_iff2 : forall IP IP0 a m1 m2 a0 m10 m20 k Δ T A M1 M2, tpred_iff IP IP0 ->
  per_top (d_dom a m1) (d_dom a0 m10) -> per_top (d_dom a m2) (d_dom a0 m20) ->
  eq_body IP a m1 m2 k Δ T A M1 M2 <-> eq_body IP0 a0 m10 m20 k Δ T A M1 M2.
Proof.
  unfold eq_body; unf; intros; split; intros (? & ? & ? & ? & ? & ? & ?); repeat split; auto.
  - apply H; auto.
  - apply (proj1 (rb_glu_iff _ _ _ _ _ _ _ H0)); auto.
  - apply (proj1 (rb_glu_iff _ _ _ _ _ _ _ H1)); auto.
  - apply H; auto.
  - apply (proj2 (rb_glu_iff _ _ _ _ _ _ _ H0)); auto.
  - apply (proj2 (rb_glu_iff _ _ _ _ _ _ _ H1)); auto.
Qed.

Lemma eq_P_iff2 : forall IP IP0 a m1 m2 a0 m10 m20, tpred_iff IP IP0 ->
  per_top (d_dom a m1) (d_dom a0 m10) -> per_top (d_dom a m2) (d_dom a0 m20) ->
  tpred_iff (eq_P IP a m1 m2) (eq_P IP0 a0 m10 m20).
Proof.
  unfold eq_P; intros; intros k Δ T; split; intros (A & M1 & M2 & Hb); exists A, M1, M2;
    [apply (proj1 (eq_body_iff2 _ _ _ _ _ _ _ _ k Δ T A M1 M2 H H0 H1))|apply (proj2 (eq_body_iff2 _ _ _ _ _ _ _ _ k Δ T A M1 M2 H H0 H1))]; auto.
Qed.

Lemma eq_El_iff2 : forall R R0 IP IP0 IEl IEl0 a m1 m2 a0 m10 m20, rel_iff R R0 -> tpred_iff IP IP0 -> epred_iff IEl IEl0 ->
  per_top (d_dom a m1) (d_dom a0 m10) -> per_top (d_dom a m2) (d_dom a0 m20) ->
  epred_iff (eq_El R IP IEl a m1 m2) (eq_El R0 IP0 IEl0 a0 m10 m20).
Proof.
  unfold eq_El; intros * HR HP HE T1 T2 Δ T M m; split; intros (? & ? & k & A & M1 & M2 & Hb & HH); (split; [auto|split; [apply HR; auto|]]); exists k, A, M1, M2.
  - split; [apply (proj1 (eq_body_iff2 _ _ _ _ _ _ _ _ k Δ T A M1 M2 HP T1 T2)); auto|].
    destruct HH as [(n & N & ? & ? & ? & ? & ?)|?]; [left; exists n, N; repeat split; auto; apply HE; auto|right; auto].
  - split; [apply (proj2 (eq_body_iff2 _ _ _ _ _ _ _ _ k Δ T A M1 M2 HP T1 T2)); auto|].
    destruct HH as [(n & N & ? & ? & ? & ? & ?)|?]; [left; exists n, N; repeat split; auto; apply HE; auto|right; auto].
Qed.

Lemma glu_ne_typ_iff : forall c c0 k Δ T, per_bot c c0 -> (glu_ne_typ k Δ T c <-> glu_ne_typ k Δ T c0).
Proof.
  unfold glu_ne_typ, per_bot; intros; split; intros HH Δ' τ Hw; destruct (HH _ _ Hw) as (V & ? & ?);
    destruct (H (length Δ')) as (V' & ? & ?); read_det; eauto.
Qed.

Lemma neut_P_iff : forall c c0, per_bot c c0 -> tpred_iff (neut_P c) (neut_P c0).
Proof.
  unfold neut_P; unf; intros; split; intros [? ?]; split; auto;
    [apply (proj1 (glu_ne_typ_iff _ _ _ _ _ H))|apply (proj2 (glu_ne_typ_iff _ _ _ _ _ H))]; auto.
Qed.

Lemma neut_El_iff : forall c c0, per_bot c c0 -> epred_iff (neut_El c) (neut_El c0).
Proof.
  unfold neut_El; intros c c0 H Δ T M m; split; intros (? & [k ?] & ?); split; auto; split; auto; exists k;
    [apply (proj1 (neut_P_iff c c0 H _ _ _))|apply (proj2 (neut_P_iff c c0 H _ _ _))]; auto.
Qed.

Definition big i (R : rel) (P : tpred) (El : epred) (a a' : domain) : Prop :=
  (forall x y, R x y -> R y x) /\
  (forall x y z, R x y -> R y z -> R x z) /\
  (forall R' P' El' a0, per i R' P' El' a0 a' -> rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El') /\
  per i R P El a' a /\
  (forall R' P' El' a'', per i R' P' El' a' a'' -> per i R P El a a'').

Lemma per_big : forall i R P El a a', per i R P El a a' -> big i R P El a a'.
Proof.
  intro i; induction i as [i IHi] using lt_wf_ind; intros * H.
  unfold per in H; pc_ind H; unfold big, per in *.
  - (* univ *)
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR in Hxy as (R' & P' & El' & Hxy). apply HR.
      apply Ufam_iff in Hxy as [? Hxy]. destruct (IHi _ H _ _ _ _ _ Hxy) as (_ & _ & _ & Hs & _).
      exists R', P', El'. apply Ufam_iff; split; [auto|exact Hs].
    + intros x y z Hxy Hyz. apply HR in Hxy as (R1 & P1 & El1 & Hxy). apply HR in Hyz as (R2 & P2 & El2 & Hyz). apply HR.
      apply Ufam_iff in Hxy as [? Hxy]. apply Ufam_iff in Hyz as [? Hyz].
      destruct (IHi _ H _ _ _ _ _ Hxy) as (_ & _ & _ & _ & Ht).
      exists R1, P1, El1. apply Ufam_iff; split; [auto|eapply Ht; exact Hyz].
    + intros * H'. apply pc_inv_univ_r in H' as (-> & ? & ? & ? & ?). iff3.
    + econstructor; eauto.
    + intros * H'. apply pc_inv_univ_l in H' as (-> & ? & ? & ? & ?). econstructor; eauto.
  - (* nat *)
    split; [|split; [|split; [|split]]].
    + intros. apply HR. apply HR in H. apply per_nat_sym; auto.
    + intros. apply HR. apply HR in H, H0. eapply per_nat_trans; eauto.
    + intros * H'. apply pc_inv_nat_r in H' as (-> & ? & ? & ?). iff3.
    + econstructor; eauto.
    + intros * H'. apply pc_inv_nat_l in H' as (-> & ? & ? & ?). econstructor; eauto.
  - (* pi *)
    destruct IHd as (IRs & IRt & IRd & Hds & Hdt).
    assert (IRr : forall c c', IR c c' -> IR c c /\ IR c' c') by (intros; split; eapply IRt; eauto).
    assert (ORswap : forall c c', IR c c' -> rel_iff (OR c c') (OR c' c)).
    { intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
      destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
      destruct (Hex _ _ (IRs _ _ Hcc)) as (b1 & b1' & Eb1 & Eb1').
      destruct (Hex _ _ Hc) as (b2 & b2' & Eb2 & Eb2').
      assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
      assert (b2' = b1') by (eapply eval_exp_det; eauto). subst b2'.
      pose proof (Hcod _ _ _ _ Hcc Eb Eb') as D1.
      pose proof (Hcod _ _ _ _ Hc Eb Eb1') as D2.
      destruct (pc_left_det _ _ _ _ _ _ _ D1 _ _ _ _ D2) as (E1 & _ & _).
      destruct (IHcod _ _ _ _ (IRs _ _ Hcc) Eb1 Eb1') as (_ & _ & Hrd & _ & _).
      destruct (Hrd _ _ _ _ D2) as (E2 & _ & _).
      eapply rel_iff_trans; [exact E1|]. apply rel_iff_sym; exact E2. }
    assert (ORr : forall c c', IR c c' -> rel_iff (OR c c') (OR c' c')).
    { intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
      destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
      destruct (Hex _ _ Hc') as (b2 & b2' & Eb2 & Eb2').
      assert (b2' = b') by (eapply eval_exp_det; eauto). subst b2'.
      destruct (IHcod _ _ _ _ Hcc Eb Eb') as (_ & _ & Hrd & _ & _).
      destruct (Hrd _ _ _ _ (Hcod _ _ _ _ Hc' Eb2 Eb')) as (E2 & _ & _). exact E2. }
    assert (ORl : forall c c' c'', IR c c' -> IR c c'' -> rel_iff (OR c c') (OR c c'')).
    { intros c c' c'' H1 H2.
      destruct (Hex _ _ H1) as (b & b' & Eb & Eb'). destruct (Hex _ _ H2) as (b2 & b2' & Eb2 & Eb2').
      assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
      destruct (pc_left_det _ _ _ _ _ _ _ (Hcod _ _ _ _ H1 Eb Eb') _ _ _ _ (Hcod _ _ _ _ H2 Eb Eb2')) as (E & _ & _). exact E. }
    split; [|split; [|split; [|split]]].
    + intros f f' Hf. apply HR. apply HR in Hf. intros c c' Hcc.
      destruct (Hf _ _ (IRs _ _ Hcc)) as (fc & fc' & ? & ? & Hfc).
      destruct (Hex _ _ (IRs _ _ Hcc)) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ (IRs _ _ Hcc) Hb1 Hb2) as (Hs & _).
      exists fc', fc. split; auto. split; auto. apply (ORswap _ _ Hcc). apply Hs; auto.
    + intros f f' f'' Hf Hf'. apply HR. apply HR in Hf, Hf'. intros c c' Hcc.
      destruct (IRr _ _ Hcc) as [Hc Hc'].
      destruct (Hf _ _ Hcc) as (fc & fc' & ? & ? & Hfc).
      destruct (Hf' _ _ Hc') as (gc & gc' & ? & ? & Hgc). dir_det.
      destruct (Hex _ _ Hcc) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ Hcc Hb1 Hb2) as (_ & Ht & _).
      exists fc, gc'. split; auto. split; auto. eapply Ht; eauto. apply (ORr _ _ Hcc); auto.
    + intros * H'. apply pc_inv_pi_r in H' as (a00 & ρ0 & B0 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd0 & Hex0 & Hcod0 & HR0 & HP0 & HE0).
      destruct (IRd _ _ _ _ Hd0) as (HIR & HIP & HIE).
      assert (Hc : forall c c', IR c c' -> rel_iff (OR c c') (OR0 c c') /\ tpred_iff (OP c c') (OP0 c c') /\ epred_iff (OEl c c') (OEl0 c c')).
      { intros c c' Hcc. destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
        assert (Hcc0 : IR0 c c') by (apply HIR; auto).
        destruct (Hex0 _ _ Hcc0) as (b0 & b0' & Eb0 & Eb0').
        assert (b0' = b') by (eapply eval_exp_det; eauto). subst b0'.
        destruct (IHcod _ _ _ _ Hcc Eb Eb') as (_ & _ & Hrd & _ & _).
        exact (Hrd _ _ _ _ (Hcod0 _ _ _ _ Hcc0 Eb0 Eb')). }
      assert (HRR : rel_iff R R').
      { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto].
        apply pi_R_iff; auto. intros; apply Hc; auto. }
      assert (Hdd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
      split; [auto|split].
      * eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto].
        apply pi_P_iff; auto. intros; apply Hc; eauto.
      * eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto].
        apply pi_El_iff; auto; intros; apply Hc; eauto.
    + eapply pc_pi with (OR := fun c c' => OR c' c) (OP := fun c c' => OP c' c) (OEl := fun c c' => OEl c' c); eauto.
      * intros c c' Hcc. destruct (Hex _ _ (IRs _ _ Hcc)) as (b & b' & ? & ?). eauto.
      * intros c c' b b' Hcc E1 E2. destruct (IHcod _ _ _ _ (IRs _ _ Hcc) E2 E1) as (_ & _ & _ & Hs & _). exact Hs.
      * eapply rel_iff_trans; [eauto|]. apply pi_R_iff; [apply rel_iff_refl|intros; apply ORswap; auto].
    + intros * H'. apply pc_inv_pi_l in H' as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & -> & Hd2 & Hex2 & Hcod2 & HR2 & HP2 & HE2).
      assert (HI2 : rel_iff IR IR2) by (destruct (pc_left_det _ _ _ _ _ _ _ Hds _ _ _ _ Hd2) as [E _]; exact E).
      eapply pc_pi; eauto.
      * intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
        destruct (Hex _ _ Hcc) as (b & b' & ? & ?). destruct (Hex2 c' c') as (b1 & b2 & ? & ?). apply HI2; auto. eauto.
      * intros c c' b b2 Hcc E1 E2. destruct (IRr _ _ Hcc) as [Hc Hc'].
        destruct (Hex _ _ Hcc) as (b0 & b' & Eb0 & Eb'). assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
        assert (Hc2 : IR2 c' c') by (apply HI2; auto).
        destruct (IHcod _ _ _ _ Hcc E1 Eb') as (_ & _ & _ & _ & Ht).
        eapply Ht. eapply Hcod2; [exact Hc2|exact Eb'|exact E2].
  - (* sigma *)
    destruct IHd as (IRs & IRt & IRd & Hds & Hdt).
    assert (IRr : forall c c', IR c c' -> IR c c /\ IR c' c') by (intros; split; eapply IRt; eauto).
    assert (ORswap : forall c c', IR c c' -> rel_iff (OR c c') (OR c' c)).
    { intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
      destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
      destruct (Hex _ _ (IRs _ _ Hcc)) as (b1 & b1' & Eb1 & Eb1').
      destruct (Hex _ _ Hc) as (b2 & b2' & Eb2 & Eb2').
      assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
      assert (b2' = b1') by (eapply eval_exp_det; eauto). subst b2'.
      pose proof (Hcod _ _ _ _ Hcc Eb Eb') as D1.
      pose proof (Hcod _ _ _ _ Hc Eb Eb1') as D2.
      destruct (pc_left_det _ _ _ _ _ _ _ D1 _ _ _ _ D2) as (E1 & _ & _).
      destruct (IHcod _ _ _ _ (IRs _ _ Hcc) Eb1 Eb1') as (_ & _ & Hrd & _ & _).
      destruct (Hrd _ _ _ _ D2) as (E2 & _ & _).
      eapply rel_iff_trans; [exact E1|]. apply rel_iff_sym; exact E2. }
    assert (ORr : forall c c', IR c c' -> rel_iff (OR c c') (OR c' c')).
    { intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
      destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
      destruct (Hex _ _ Hc') as (b2 & b2' & Eb2 & Eb2').
      assert (b2' = b') by (eapply eval_exp_det; eauto). subst b2'.
      destruct (IHcod _ _ _ _ Hcc Eb Eb') as (_ & _ & Hrd & _ & _).
      destruct (Hrd _ _ _ _ (Hcod _ _ _ _ Hc' Eb2 Eb')) as (E2 & _ & _). exact E2. }
    assert (ORl : forall c c' c'', IR c c' -> IR c c'' -> rel_iff (OR c c') (OR c c'')).
    { intros c c' c'' H1 H2.
      destruct (Hex _ _ H1) as (b & b' & Eb & Eb'). destruct (Hex _ _ H2) as (b2 & b2' & Eb2 & Eb2').
      assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
      destruct (pc_left_det _ _ _ _ _ _ _ (Hcod _ _ _ _ H1 Eb Eb') _ _ _ _ (Hcod _ _ _ _ H2 Eb Eb2')) as (E & _ & _). exact E. }
    split; [|split; [|split; [|split]]].
    + intros p p' Hp. apply HR. apply HR in Hp as (p1 & p1' & p2 & p2' & ? & ? & Hp1 & ? & ? & Hp2).
      exists p1', p1, p2', p2. repeat split; auto.
      destruct (Hex _ _ Hp1) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ Hp1 Hb1 Hb2) as (Hs & _).
      apply (ORswap _ _ Hp1). apply Hs. auto.
    + intros p p' p'' Hp Hp'. apply HR. apply HR in Hp as (p1 & p1' & p2 & p2' & ? & ? & Hp1 & ? & ? & Hp2).
      apply HR in Hp' as (q1 & q1' & q2 & q2' & ? & ? & Hq1 & ? & ? & Hq2). dir_det.
      exists p1, q1', p2, q2'. assert (H13 : IR p1 q1') by eauto. repeat split; auto.
      destruct (Hex _ _ H13) as (b & b' & Hb1 & Hb2).
      destruct (IHcod _ _ _ _ H13 Hb1 Hb2) as (_ & Ht & _).
      eapply Ht.
      * apply (ORl _ _ _ Hp1 H13); eauto.
      * apply (rel_iff_sym _ _ (ORr _ _ H13)). apply (ORr _ _ Hq1). auto.
    + intros * H'. apply pc_inv_sigma_r in H' as (a00 & ρ0 & B0 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd0 & Hex0 & Hcod0 & HR0 & HP0 & HE0).
      destruct (IRd _ _ _ _ Hd0) as (HIR & HIP & HIE).
      assert (Hc : forall c c', IR c c' -> rel_iff (OR c c') (OR0 c c') /\ tpred_iff (OP c c') (OP0 c c') /\ epred_iff (OEl c c') (OEl0 c c')).
      { intros c c' Hcc. destruct (Hex _ _ Hcc) as (b & b' & Eb & Eb').
        assert (Hcc0 : IR0 c c') by (apply HIR; auto).
        destruct (Hex0 _ _ Hcc0) as (b0 & b0' & Eb0 & Eb0').
        assert (b0' = b') by (eapply eval_exp_det; eauto). subst b0'.
        destruct (IHcod _ _ _ _ Hcc Eb Eb') as (_ & _ & Hrd & _ & _).
        exact (Hrd _ _ _ _ (Hcod0 _ _ _ _ Hcc0 Eb0 Eb')). }
      assert (HRR : rel_iff R R').
      { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto].
        apply sigma_R_iff; auto. intros; apply Hc; auto. }
      assert (Hdd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
      split; [auto|split].
      * eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto].
        apply sigma_P_iff; auto. intros; apply Hc; eauto.
      * eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto].
        apply sigma_El_iff; auto; intros; apply Hc; eauto.
    + eapply pc_sigma with (OR := fun c c' => OR c' c) (OP := fun c c' => OP c' c) (OEl := fun c c' => OEl c' c); eauto.
      * intros c c' Hcc. destruct (Hex _ _ (IRs _ _ Hcc)) as (b & b' & ? & ?). eauto.
      * intros c c' b b' Hcc E1 E2. destruct (IHcod _ _ _ _ (IRs _ _ Hcc) E2 E1) as (_ & _ & _ & Hs & _). exact Hs.
      * eapply rel_iff_trans; [eauto|]. apply sigma_R_iff; [apply rel_iff_refl|intros; apply ORswap; auto].
    + intros * H'. apply pc_inv_sigma_l in H' as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & -> & Hd2 & Hex2 & Hcod2 & HR2 & HP2 & HE2).
      assert (HI2 : rel_iff IR IR2) by (destruct (pc_left_det _ _ _ _ _ _ _ Hds _ _ _ _ Hd2) as [E _]; exact E).
      eapply pc_sigma; eauto.
      * intros c c' Hcc. destruct (IRr _ _ Hcc) as [Hc Hc'].
        destruct (Hex _ _ Hcc) as (b & b' & ? & ?). destruct (Hex2 c' c') as (b1 & b2 & ? & ?). apply HI2; auto. eauto.
      * intros c c' b b2 Hcc E1 E2. destruct (IRr _ _ Hcc) as [Hc Hc'].
        destruct (Hex _ _ Hcc) as (b0 & b' & Eb0 & Eb'). assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
        assert (Hc2 : IR2 c' c') by (apply HI2; auto).
        destruct (IHcod _ _ _ _ Hcc E1 Eb') as (_ & _ & _ & _ & Ht).
        eapply Ht. eapply Hcod2; [exact Hc2|exact Eb'|exact E2].
  - (* eq *)
    destruct IHd as (IRs & IRt & IRd & Hds & Hdt).
    destruct (per_real _ _ _ _ _ _ Hd) as (_ & _ & Hrm).
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR. apply HR in Hxy. destruct Hxy; econstructor; eauto with dom.
    + intros x y z Hxy Hyz. apply HR. apply HR in Hxy, Hyz. destruct Hxy; inversion Hyz; subst; econstructor; eauto with dom.
    + intros * H'. apply pc_inv_eq_r in H' as (a00 & m10 & m20 & IR0 & IP0 & IEl0 & -> & Hd0 & Hm10 & Hm20 & HR0 & HP0 & HE0).
      destruct (IRd _ _ _ _ Hd0) as (HIR & HIP & HIE).
      destruct (per_real _ _ _ _ _ _ Hd0) as (_ & _ & Hrm0).
      assert (E1 : IR m1 m10) by (eapply IRt; [exact Hm1|]; apply IRs; apply HIR; exact Hm10).
      assert (E2 : IR m2 m20) by (eapply IRt; [exact Hm2|]; apply IRs; apply HIR; exact Hm20).
      assert (T1 : per_top (d_dom a m1) (d_dom a00 m10)) by exact (per_top_trans _ _ _ (Hrm _ _ Hm1) (per_top_sym _ _ (Hrm0 _ _ Hm10))).
      assert (T2 : per_top (d_dom a m2) (d_dom a00 m20)) by exact (per_top_trans _ _ _ (Hrm _ _ Hm2) (per_top_sym _ _ (Hrm0 _ _ Hm20))).
      assert (HRR : rel_iff R R').
      { eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [|eapply rel_iff_sym; eauto]. apply per_eq_iff2; auto. }
      split; [auto|split].
      * eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto]. apply eq_P_iff2; auto.
      * eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto]. apply eq_El_iff2; auto.
    + eapply pc_eq; eauto.
      * eapply rel_iff_trans; [eauto|]. apply per_eq_iff2; auto with dom.
      * eapply tpred_iff_trans; [eauto|]. apply eq_P_iff2; auto with dom.
      * eapply epred_iff_trans; [eauto|]. apply eq_El_iff2; auto with dom.
    + intros * H'. apply pc_inv_eq_l in H' as (a2 & m12 & m22 & IR2 & IP2 & IEl2 & -> & Hd2 & ? & ? & HR2 & HP2 & HE2).
      assert (HI2 : rel_iff IR IR2) by (destruct (pc_left_det _ _ _ _ _ _ _ Hds _ _ _ _ Hd2) as [E _]; exact E).
      eapply pc_eq; eauto.
      * eapply IRt; eauto. apply HI2; auto.
      * eapply IRt; eauto. apply HI2; auto.
  - (* neut *)
    split; [|split; [|split; [|split]]].
    + intros. apply HR. apply HR in H. apply per_ne_sym; auto.
    + intros. apply HR. apply HR in H, H0. eapply per_ne_trans; eauto.
    + intros * H'. apply pc_inv_neut_r in H' as (b0 & c0 & -> & ? & ? & ? & ?).
      split; [eapply rel_iff_ts; eauto|split].
      * eapply tpred_iff_trans; [eauto|]. eapply tpred_iff_trans; [|eapply tpred_iff_sym; eauto]. apply neut_P_iff; eauto with dom.
      * eapply epred_iff_trans; [eauto|]. eapply epred_iff_trans; [|eapply epred_iff_sym; eauto]. apply neut_El_iff; eauto with dom.
    + econstructor; eauto with dom.
      * eapply tpred_iff_trans; [eauto|]. apply neut_P_iff; auto.
      * eapply epred_iff_trans; [eauto|]. apply neut_El_iff; auto.
    + intros * H'. apply pc_inv_neut_l in H' as (b0 & c0 & -> & ? & ? & ? & ?).
      econstructor; eauto with dom.
Qed.

(* ===================== Sem ===================== *)

(* ---------- corollaries ---------- *)

Lemma per_sym : forall i R P El a a', per i R P El a a' -> per i R P El a' a.
Proof. intros; apply per_big in H; firstorder. Qed.
Lemma per_trans : forall i R P El a a' R' P' El' a'', per i R P El a a' -> per i R' P' El' a' a'' -> per i R P El a a''.
Proof. intros; apply per_big in H; destruct H as (_ & _ & _ & _ & H); eauto. Qed.
Lemma per_refl_l : forall i R P El a a', per i R P El a a' -> per i R P El a a.
Proof. intros; eapply per_trans; eauto using per_sym. Qed.
Lemma per_refl_r : forall i R P El a a', per i R P El a a' -> per i R P El a' a'.
Proof. intros; eapply per_trans; eauto using per_sym. Qed.
Lemma per_R_sym : forall i R P El a a' x y, per i R P El a a' -> R x y -> R y x.
Proof. intros; apply per_big in H; firstorder. Qed.
Lemma per_R_trans : forall i R P El a a' x y z, per i R P El a a' -> R x y -> R y z -> R x z.
Proof. intros; apply per_big in H; destruct H as (_ & H & _); eauto. Qed.
Lemma per_R_refl_l : forall i R P El a a' x y, per i R P El a a' -> R x y -> R x x.
Proof. intros; eapply per_R_trans; eauto; eapply per_R_sym; eauto. Qed.
Lemma per_R_refl_r : forall i R P El a a' x y, per i R P El a a' -> R x y -> R y y.
Proof. intros; eapply per_R_trans; eauto; eapply per_R_sym; eauto. Qed.

Lemma per_right_det : forall i j R P El a a' R' P' El' a0, per i R P El a a' -> per j R' P' El' a0 a' ->
  rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El'.
Proof.
  intros. eapply per_left_det; [eapply per_sym; eauto|eapply per_sym; eauto].
Qed.

(* relation determined by either side *)
Lemma per_det_lr : forall i j R P El a a' R' P' El' a0, per i R P El a a' -> per j R' P' El' a0 a ->
  rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El'.
Proof. intros. eapply per_left_det; [eauto|eapply per_sym; eauto]. Qed.

Lemma per_det_rl : forall i j R P El a a' R' P' El' a0, per i R P El a a' -> per j R' P' El' a' a0 ->
  rel_iff R R' /\ tpred_iff P P' /\ epred_iff El El'.
Proof. intros. eapply per_left_det; [eapply per_sym; eauto|eauto]. Qed.

Lemma per_trans_any : forall i j R P El a a' R' P' El' a'', per i R P El a a' -> per j R' P' El' a' a'' -> per (max i j) R P El a a''.
Proof.
  intros. eapply per_trans; [eapply per_cumu_le; eauto; lia|eapply per_cumu_le; eauto; lia].
Qed.

Lemma per_rel_iff : forall i R P El a a' R' P' El', per i R P El a a' -> rel_iff R R' -> tpred_iff P P' -> epred_iff El El' -> per i R' P' El' a a'.
Proof. intros; eapply pc_resp; eauto. Qed.

(* universe *)
Lemma per_univ : forall i j, j < i -> per i (univ_R (Ufam i) j) (univ_P j) (univ_El (Ufam i) j) (d_univ j) (d_univ j).
Proof. intros; econstructor; eauto with dom. Qed.

Lemma per_univ_elim : forall i R P El j x y, per i R P El (d_univ j) (d_univ j) -> R x y -> exists R' P' El', per j R' P' El' x y.
Proof.
  intros. apply pc_inv_univ_l in H as (_ & ? & HR & _ & _). apply HR in H0 as (R' & P' & El' & HH).
  apply Ufam_iff in HH as [_ HH]. eauto.
Qed.

Lemma per_univ_intro : forall i R P El j x y R' P' El', per i R P El (d_univ j) (d_univ j) -> per j R' P' El' x y -> R x y.
Proof.
  intros. apply pc_inv_univ_l in H as (_ & ? & HR & _ & _). apply HR. exists R', P', El'. apply Ufam_iff; auto.
Qed.

(* ---------- semantic subtyping ---------- *)

Inductive psub (i : nat) : domain -> domain -> Prop :=
| ps_eq : forall R P El a a', per i R P El a a' -> psub i a a'
| ps_univ : forall j k, j <= k -> k < i -> psub i (d_univ j) (d_univ k)
| ps_pi : forall a a' ρ ρ' B B' IR IP IEl R P El R' P' El',
    per i IR IP IEl a a' ->
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> psub i b b') ->
    per i R P El (d_pi a ρ B) (d_pi a ρ B) -> per i R' P' El' (d_pi a' ρ' B') (d_pi a' ρ' B') ->
    psub i (d_pi a ρ B) (d_pi a' ρ' B')
| ps_sigma : forall a a' ρ ρ' B B' IR IP IEl R P El R' P' El',
    per i IR IP IEl a a' ->
    (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> psub i b b') ->
    per i R P El (d_sigma a ρ B) (d_sigma a ρ B) -> per i R' P' El' (d_sigma a' ρ' B') (d_sigma a' ρ' B') ->
    psub i (d_sigma a ρ B) (d_sigma a' ρ' B').

Lemma psub_cumu : forall i a a', psub i a a' -> psub (S i) a a'.
Proof.
  induction 1.
  - econstructor; apply per_cumu; eauto.
  - econstructor; eauto; lia.
  - eapply ps_pi; eauto using per_cumu.
  - eapply ps_sigma; eauto using per_cumu.
Qed.

Lemma psub_cumu_le : forall i j a a', psub i a a' -> i <= j -> psub j a a'.
Proof. intros. induction H0; auto. apply psub_cumu; auto. Qed.

Lemma psub_left : forall i a a', psub i a a' -> exists R P El, per i R P El a a.
Proof.
  induction 1; eauto using per_refl_l.
  do 3 eexists; apply per_univ; lia.
Qed.
Lemma psub_right : forall i a a', psub i a a' -> exists R P El, per i R P El a' a'.
Proof.
  induction 1; eauto using per_refl_r.
  do 3 eexists; apply per_univ; lia.
Qed.

(* relation inclusion *)
Lemma psub_R : forall i a a', psub i a a' -> forall R P El R' P' El', per i R P El a a -> per i R' P' El' a' a' ->
  forall x y, R x y -> R' x y.
Proof.
  induction 1; intros R0 P0 El0 R1 P1 El1 G0 G1 x y Hxy.
  - destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ G0 H) as (E1 & _).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ H G1) as (E2 & _).
    apply E2, E1; auto.
  - apply pc_inv_univ_l in G0 as (_ & _ & HR0 & _). apply pc_inv_univ_l in G1 as (_ & _ & HR1 & _).
    apply HR0 in Hxy as (R' & P' & El' & HH). apply Ufam_iff in HH as [_ HH].
    apply HR1. exists R', P', El'. apply Ufam_iff. split; [lia|]. eapply per_cumu_le; eauto.
  - apply pc_inv_pi_l in G0 as (? & ? & ? & IR0 & ? & ? & OR0 & ? & ? & E0 & Hd0 & Hex0 & Hcod0 & HR0 & _).
    inversion E0; subst.
    apply pc_inv_pi_l in G1 as (? & ? & ? & IR1 & ? & ? & OR1 & ? & ? & E1 & Hd1 & Hex1 & Hcod1 & HR1 & _).
    inversion E1; subst.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H Hd0) as (EI0 & _).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ H Hd1) as (EI1 & _).
    apply HR0 in Hxy. apply HR1. intros c c' Hcc.
    assert (Hcc' : IR c c') by (apply EI1; auto).
    assert (Hc0 : IR0 c c') by (apply EI0; auto).
    assert (Hcc0 : IR0 c c) by (eapply per_R_refl_l; eauto).
    assert (Hc'c'1 : IR1 c' c') by (eapply per_R_refl_r; eauto).
    destruct (Hxy _ _ Hc0) as (fc & fc' & ? & ? & Hf).
    destruct (Hex0 _ _ Hc0) as (b & bc' & Eb & Ebc').
    destruct (Hex0 _ _ Hcc0) as (b0 & b0' & Eb0 & Eb0'). dir_det.
    destruct (Hex1 _ _ Hcc) as (b'c & b' & Eb'c & Eb').
    destruct (Hex1 _ _ Hc'c'1) as (b1 & b1' & Eb1 & Eb1'). dir_det.
    pose proof (Hcod0 _ _ _ _ Hc0 Eb Ebc') as D0.
    pose proof (Hcod0 _ _ _ _ Hcc0 Eb Eb) as D0'.
    pose proof (Hcod1 _ _ _ _ Hcc Eb'c Eb') as D1.
    pose proof (Hcod1 _ _ _ _ Hc'c'1 Eb' Eb') as D1'.
    destruct (pc_left_det _ _ _ _ _ _ _ D0 _ _ _ _ D0') as (F0 & _).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ D1 D1') as (F1 & _).
    exists fc, fc'. split; auto. split; auto. apply F1. eapply (H1 _ _ _ _ Hcc' Eb Eb' _ _ _ _ _ _ D0' D1'). apply F0; auto.
  - apply pc_inv_sigma_l in G0 as (? & ? & ? & IR0 & ? & ? & OR0 & ? & ? & E0 & Hd0 & Hex0 & Hcod0 & HR0 & _).
    inversion E0; subst.
    apply pc_inv_sigma_l in G1 as (? & ? & ? & IR1 & ? & ? & OR1 & ? & ? & E1 & Hd1 & Hex1 & Hcod1 & HR1 & _).
    inversion E1; subst.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H Hd0) as (EI0 & _).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ H Hd1) as (EI1 & _).
    apply HR0 in Hxy as (c & c' & p2 & p2' & ? & ? & Hc0 & ? & ? & Hf). apply HR1.
    assert (Hcc : IR c c') by (apply EI0; auto).
    assert (Hcc1 : IR1 c c') by (apply EI1; auto).
    assert (Hcc0 : IR0 c c) by (eapply per_R_refl_l; eauto).
    assert (Hc'c'1 : IR1 c' c') by (eapply per_R_refl_r; eauto).
    destruct (Hex0 _ _ Hc0) as (b & bc' & Eb & Ebc').
    destruct (Hex0 _ _ Hcc0) as (b0 & b0' & Eb0 & Eb0'). dir_det.
    destruct (Hex1 _ _ Hcc1) as (b'c & b' & Eb'c & Eb').
    destruct (Hex1 _ _ Hc'c'1) as (b1 & b1' & Eb1 & Eb1'). dir_det.
    pose proof (Hcod0 _ _ _ _ Hc0 Eb Ebc') as D0.
    pose proof (Hcod0 _ _ _ _ Hcc0 Eb Eb) as D0'.
    pose proof (Hcod1 _ _ _ _ Hcc1 Eb'c Eb') as D1.
    pose proof (Hcod1 _ _ _ _ Hc'c'1 Eb' Eb') as D1'.
    destruct (pc_left_det _ _ _ _ _ _ _ D0 _ _ _ _ D0') as (F0 & _).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ D1 D1') as (F1 & _).
    exists c, c', p2, p2'. repeat split; auto. apply F1. eapply (H1 _ _ _ _ Hcc Eb Eb' _ _ _ _ _ _ D0' D1'). apply F0; auto.
Qed.

Lemma psub_per_l : forall i a' a'', psub i a' a'' -> forall R P El a, per i R P El a a' -> psub i a a''.
Proof.
  induction 1; intros R0 P0 El0 a0 G0.
  - econstructor. eapply per_trans; eauto.
  - apply pc_inv_univ_r in G0 as (-> & _). eapply ps_univ; eauto.
  - pose proof G0 as G0x.
    apply pc_inv_pi_r in G0 as (a1 & ρ1 & B1 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd0 & Hex0 & Hcod0 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd0 H) as (EI & _).
    eapply ps_pi; [eapply per_trans; eauto| |eapply per_refl_l; eauto|eauto].
    intros c c' b0 b'' Hcc E0 E''.
    assert (Hc' : IR c' c') by (apply EI; eapply per_R_refl_r; eauto).
    destruct (Hex0 _ _ Hcc) as (b0' & b' & ? & Eb'). dir_det.
    eapply H1; eauto. eapply Hcod0; eauto.
  - pose proof G0 as G0x.
    apply pc_inv_sigma_r in G0 as (a1 & ρ1 & B1 & IR0 & IP0 & IEl0 & OR0 & OP0 & OEl0 & -> & Hd0 & Hex0 & Hcod0 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd0 H) as (EI & _).
    eapply ps_sigma; [eapply per_trans; eauto| |eapply per_refl_l; eauto|eauto].
    intros c c' b0 b'' Hcc E0 E''.
    assert (Hc' : IR c' c') by (apply EI; eapply per_R_refl_r; eauto).
    destruct (Hex0 _ _ Hcc) as (b0' & b' & ? & Eb'). dir_det.
    eapply H1; eauto. eapply Hcod0; eauto.
Qed.

Lemma psub_inv_univ_l : forall i k x, psub i (d_univ k) x ->
  (exists R P El, per i R P El (d_univ k) x) \/ (exists l, x = d_univ l /\ k <= l /\ l < i).
Proof. intros * H; inversion H; subst; eauto 10. Qed.

Lemma psub_inv_pi_l : forall i a ρ B x, psub i (d_pi a ρ B) x ->
  (exists R P El, per i R P El (d_pi a ρ B) x) \/
  (exists a' ρ' B' IR IP IEl R P El R' P' El', x = d_pi a' ρ' B' /\ per i IR IP IEl a a' /\
     (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> psub i b b') /\
     per i R P El (d_pi a ρ B) (d_pi a ρ B) /\ per i R' P' El' (d_pi a' ρ' B') (d_pi a' ρ' B')).
Proof. intros * H; inversion H; subst; [left; eauto|right; do 12 eexists; eauto]. Qed.

Lemma psub_inv_sigma_l : forall i a ρ B x, psub i (d_sigma a ρ B) x ->
  (exists R P El, per i R P El (d_sigma a ρ B) x) \/
  (exists a' ρ' B' IR IP IEl R P El R' P' El', x = d_sigma a' ρ' B' /\ per i IR IP IEl a a' /\
     (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> psub i b b') /\
     per i R P El (d_sigma a ρ B) (d_sigma a ρ B) /\ per i R' P' El' (d_sigma a' ρ' B') (d_sigma a' ρ' B')).
Proof. intros * H; inversion H; subst; [left; eauto|right; do 12 eexists; eauto]. Qed.

Lemma psub_trans : forall i a a', psub i a a' -> forall a'', psub i a' a'' -> psub i a a''.
Proof.
  induction 1 as [R P El a a' Hp|j k Hjk Hk|a a' ρ ρ' B B' IR IP IEl R P El R' P' El' Hd Hcod IH Hs1 Hs2
                 |a a' ρ ρ' B B' IR IP IEl R P El R' P' El' Hd Hcod IH Hs1 Hs2]; intros a'' H'.
  - eapply psub_per_l; eauto.
  - apply psub_inv_univ_l in H' as [(R0 & P0 & El0 & H0)|(l & -> & ? & ?)].
    + apply pc_inv_univ_l in H0 as (-> & _). eapply ps_univ; eauto.
    + eapply ps_univ; lia.
  - apply psub_inv_pi_l in H' as [(R2 & P2 & El2 & H2)|(a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & R3 & P3 & El3 & R4 & P4 & El4 & -> & Hd2 & Hcod2 & Hs3 & Hs4)].
    + pose proof H2 as H2'.
      apply pc_inv_pi_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & -> & Hd2 & Hex2 & Hcod2 & _).
      destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (EI & _).
      eapply ps_pi; [eapply per_trans; eauto| |eauto|eapply per_refl_r; eauto].
      intros c c' b b2 Hcc Eb Eb2.
      assert (Hc' : IR2 c' c') by (apply EI; eapply per_R_refl_r; eauto).
      destruct (Hex2 _ _ Hc') as (b' & b2' & Eb' & ?). dir_det.
      eapply IH; eauto. econstructor. eapply Hcod2; eauto.
    + destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (EI & _).
      eapply ps_pi; [eapply per_trans; eauto| |eauto|eauto].
      intros c c' b b2 Hcc Eb Eb2.
      assert (Hc' : IR2 c' c') by (apply EI; eapply per_R_refl_r; eauto).
      apply pc_inv_pi_l in Hs2 as (? & ? & ? & IR4' & ? & ? & ? & ? & ? & E4 & Hd4 & Hex4 & _). inversion E4; subst.
      destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd4) as (EI4 & _).
      assert (Hc'' : IR4' c' c') by (apply EI4; eapply per_R_refl_r; eauto).
      destruct (Hex4 _ _ Hc'') as (b' & b'' & Eb' & ?).
      eapply IH; eauto.
  - apply psub_inv_sigma_l in H' as [(R2 & P2 & El2 & H2)|(a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & R3 & P3 & El3 & R4 & P4 & El4 & -> & Hd2 & Hcod2 & Hs3 & Hs4)].
    + pose proof H2 as H2'.
      apply pc_inv_sigma_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & -> & Hd2 & Hex2 & Hcod2 & _).
      destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (EI & _).
      eapply ps_sigma; [eapply per_trans; eauto| |eauto|eapply per_refl_r; eauto].
      intros c c' b b2 Hcc Eb Eb2.
      assert (Hc' : IR2 c' c') by (apply EI; eapply per_R_refl_r; eauto).
      destruct (Hex2 _ _ Hc') as (b' & b2' & Eb' & ?). dir_det.
      eapply IH; eauto. econstructor. eapply Hcod2; eauto.
    + destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (EI & _).
      eapply ps_sigma; [eapply per_trans; eauto| |eauto|eauto].
      intros c c' b b2 Hcc Eb Eb2.
      assert (Hc' : IR2 c' c') by (apply EI; eapply per_R_refl_r; eauto).
      apply pc_inv_sigma_l in Hs2 as (? & ? & ? & IR4' & ? & ? & ? & ? & ? & E4 & Hd4 & Hex4 & _). inversion E4; subst.
      destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd4) as (EI4 & _).
      assert (Hc'' : IR4' c' c') by (apply EI4; eapply per_R_refl_r; eauto).
      destruct (Hex4 _ _ Hc'') as (b' & b'' & Eb' & ?).
      eapply IH; eauto.
Qed.

(* ===================== PFT ===================== *)

Fixpoint env_rel (Γ : ctx) (ρ ρ' : env) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ0 => env_rel Γ0 (drop_env ρ) (drop_env ρ') /\
      exists i R P El a a', eval_exp A (drop_env ρ) a /\ eval_exp A (drop_env ρ') a' /\ per i R P El a a' /\ R (ρ 0) (ρ' 0)
  end.

Definition rel_at (A : exp) (ρ : env) (A' : exp) (ρ' : env) (m m' : domain) :=
  exists i R P El a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per i R P El a a' /\ R m m'.
Definition typ_at (i : nat) (A : exp) (ρ : env) (A' : exp) (ρ' : env) :=
  exists R P El a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per i R P El a a'.

Definition sem_eq Γ M M' A := forall ρ ρ', env_rel Γ ρ ρ' -> exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ rel_at A ρ A ρ' m m'.
Definition sem_sub Γ σ σ' Δ := forall ρ ρ', env_rel Γ ρ ρ' -> exists ρ1 ρ1', eval_sub σ ρ ρ1 /\ eval_sub σ' ρ' ρ1' /\ env_rel Δ ρ1 ρ1'.
Definition sem_subtyp Γ A A' := forall ρ ρ', env_rel Γ ρ ρ' -> exists i a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ psub i a a'.
Definition sem_ctx_sub Γ Δ := forall ρ ρ', env_rel Γ ρ ρ' -> env_rel Δ ρ ρ'.

(* ---------- env_rel is a PER ---------- *)

Lemma env_rel_sym : forall Γ ρ ρ', env_rel Γ ρ ρ' -> env_rel Γ ρ' ρ.
Proof.
  induction Γ; simpl; intros; auto.
  destruct H as (? & i & R & P & El & a0 & a' & ? & ? & ? & ?). split; auto.
  exists i, R, P, El, a', a0. repeat split; auto using per_sym. eapply per_R_sym; eauto.
Qed.

Lemma env_rel_trans : forall Γ ρ ρ' ρ'', env_rel Γ ρ ρ' -> env_rel Γ ρ' ρ'' -> env_rel Γ ρ ρ''.
Proof.
  induction Γ; simpl; intros; auto.
  destruct H as (? & i & R & P & El & a0 & a' & ? & ? & ? & ?).
  destruct H0 as (? & j & R' & P' & El' & a1 & a'' & ? & ? & ? & ?). dir_det.
  split; eauto.
  destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ H3 H7) as (E & _).
  exists (max i j), R, P, El, a0, a''. repeat split; auto.
  - eapply per_trans_any; eauto.
  - eapply per_R_trans; eauto. apply E; auto.
Qed.

Lemma env_rel_refl : forall Γ ρ ρ', env_rel Γ ρ ρ' -> env_rel Γ ρ ρ.
Proof. intros; eapply env_rel_trans; eauto using env_rel_sym. Qed.
Lemma env_rel_refl' : forall Γ ρ ρ', env_rel Γ ρ ρ' -> env_rel Γ ρ' ρ'.
Proof. intros; eapply env_rel_trans; eauto using env_rel_sym. Qed.

Lemma env_rel_ext : forall Γ A ρ ρ' i R P El a a' c c', env_rel Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' ->
  per i R P El a a' -> R c c' -> env_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof. intros; simpl; split; auto. do 6 eexists; eauto. Qed.

(* ---------- rel_at / typ_at ---------- *)

Lemma rel_at_sym : forall A ρ A' ρ' m m', rel_at A ρ A' ρ' m m' -> rel_at A' ρ' A ρ m' m.
Proof.
  unfold rel_at; intros; destruct H as (i & R & P & El & a & a' & ? & ? & ? & ?).
  do 6 eexists; repeat split; eauto using per_sym. eapply per_R_sym; eauto.
Qed.

(* change right type *)
Lemma rel_at_l : forall A ρ A' ρ' m m' j A'' ρ'', rel_at A ρ A' ρ' m m' -> typ_at j A ρ A'' ρ'' -> rel_at A ρ A'' ρ'' m m'.
Proof.
  unfold rel_at, typ_at; intros. destruct H as (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  destruct H0 as (R' & P' & El' & a0 & a'' & Ea0 & Ea'' & Hp'). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp Hp') as (E & _).
  exists j, R', P', El', a, a''. repeat split; auto. apply E; auto.
Qed.

(* change left type *)
Lemma rel_at_r : forall A ρ A' ρ' m m' j A'' ρ'', rel_at A ρ A' ρ' m m' -> typ_at j A'' ρ'' A' ρ' -> rel_at A'' ρ'' A' ρ' m m'.
Proof.
  unfold rel_at, typ_at; intros. destruct H as (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  destruct H0 as (R' & P' & El' & a0 & a'' & Ea0 & Ea'' & Hp'). dir_det.
  destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ Hp Hp') as (E & _).
  exists j, R', P', El', a0, a'. repeat split; auto. apply E; auto.
Qed.

(* relation part for given type derivation *)
Lemma rel_at_get : forall A ρ A' ρ' m m' j R P El a a', rel_at A ρ A' ρ' m m' -> eval_exp A ρ a -> per j R P El a a' -> R m m'.
Proof.
  unfold rel_at; intros. destruct H as (i & R' & P' & El' & a0 & a0' & Ea & Ea' & Hp & Hr). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp H1) as (E & _). apply E; auto.
Qed.

Lemma rel_at_trans : forall A ρ A' ρ' A'' ρ'' m m' m'', rel_at A ρ A' ρ' m m' -> rel_at A' ρ' A'' ρ'' m' m'' -> rel_at A ρ A'' ρ'' m m''.
Proof.
  unfold rel_at; intros. destruct H as (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  destruct H0 as (j & R' & P' & El' & a1 & a'' & Ea1 & Ea'' & Hp' & Hr'). dir_det.
  destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hp Hp') as (E & _).
  exists (max i j), R, P, El, a, a''. repeat split; auto.
  - eapply per_trans_any; eauto.
  - eapply per_R_trans; eauto. apply E; auto.
Qed.

Lemma typ_at_sym : forall i A ρ A' ρ', typ_at i A ρ A' ρ' -> typ_at i A' ρ' A ρ.
Proof. unfold typ_at; intros; destruct H as (R & P & El & a & a' & ? & ? & ?). do 5 eexists; eauto using per_sym. Qed.

Lemma typ_at_trans : forall i A ρ A' ρ' A'' ρ'', typ_at i A ρ A' ρ' -> typ_at i A' ρ' A'' ρ'' -> typ_at i A ρ A'' ρ''.
Proof.
  unfold typ_at; intros; destruct H as (R & P & El & a & a' & ? & ? & ?); destruct H0 as (R' & P' & El' & a1 & a'' & ? & ? & ?).
  dir_det. do 5 eexists; repeat split; eauto. eapply per_trans; eauto.
Qed.

Lemma typ_at_cumu : forall i j A ρ A' ρ', typ_at i A ρ A' ρ' -> i <= j -> typ_at j A ρ A' ρ'.
Proof. unfold typ_at; intros; destruct H as (R & P & El & a & a' & ? & ? & ?). do 5 eexists; eauto using per_cumu_le. Qed.

(* universes *)
Lemma rel_at_univ : forall i ρ ρ' a a', rel_at (a_typ i) ρ (a_typ i) ρ' a a' <-> exists R P El, per i R P El a a'.
Proof.
  unfold rel_at; split; intros.
  - destruct H as (k & R & P & El & a0 & a0' & E1 & E2 & ? & ?). inversion E1; inversion E2; subst.
    eapply per_univ_elim; eauto.
  - destruct H as (R & P & El & ?). exists (S i), (univ_R (Ufam (S i)) i), (univ_P i), (univ_El (Ufam (S i)) i), (d_univ i), (d_univ i).
    split; [constructor|]. split; [constructor|]. split; [apply per_univ; lia|]. eapply per_univ_intro; [apply per_univ; lia|eauto].
Qed.

Lemma sem_typ_iff : forall Γ A A' i, sem_eq Γ A A' (a_typ i) <-> forall ρ ρ', env_rel Γ ρ ρ' -> typ_at i A ρ A' ρ'.
Proof.
  unfold sem_eq, typ_at; split; intros.
  - destruct (H _ _ H0) as (a & a' & ? & ? & Hr). apply rel_at_univ in Hr as (R & P & El & ?). do 5 eexists; eauto.
  - destruct (H _ _ H0) as (R & P & El & a & a' & ? & ? & ?). do 2 eexists; repeat split; eauto. apply rel_at_univ; eauto.
Qed.

Lemma typ_at_rel : forall i A ρ A' ρ', typ_at i A ρ A' ρ' -> forall m m', rel_at A ρ A' ρ' m m' <-> (forall R P El a a', eval_exp A ρ a -> eval_exp A' ρ' a' -> per i R P El a a' -> R m m').
Proof.
  unfold typ_at, rel_at; split; intros.
  - destruct H0 as (j & R' & P' & El' & a0 & a0' & Ea & Ea' & Hp & Hr). dir_det.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp H3) as (E & _). apply E; auto.
  - destruct H as (R & P & El & a & a' & Ea & Ea' & Hp). exists i, R, P, El, a, a'. repeat split; auto. eapply H0; eauto.
Qed.

(* ---------- type constructors ---------- *)

Definition fam_R (i : nat) (B : exp) (ρ : env) (c : domain) : rel :=
  fun x y => exists b R P El b', eval_exp B (extend_env ρ c) b /\ per i R P El b b' /\ R x y.
Definition fam_P (i : nat) (B : exp) (ρ : env) (c : domain) : tpred :=
  fun k Δ T => exists b R P El b', eval_exp B (extend_env ρ c) b /\ per i R P El b b' /\ P k Δ T.
Definition fam_El (i : nat) (B : exp) (ρ : env) (c : domain) : epred :=
  fun Δ T M m => exists b R P El b', eval_exp B (extend_env ρ c) b /\ per i R P El b b' /\ El Δ T M m.

Lemma fam_iff : forall i B ρ c b R P El b', eval_exp B (extend_env ρ c) b -> per i R P El b b' ->
  rel_iff (fam_R i B ρ c) R /\ tpred_iff (fam_P i B ρ c) P /\ epred_iff (fam_El i B ρ c) El.
Proof.
  unfold fam_R, fam_P, fam_El; unf; intros; repeat split; intros.
  - destruct H1 as (b0 & R0 & P0 & El0 & b0' & ? & ? & ?). dir_det.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H0 H2) as (E & _). apply E; auto.
  - do 5 eexists; eauto.
  - destruct H1 as (b0 & R0 & P0 & El0 & b0' & ? & ? & ?). dir_det.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H0 H2) as (_ & E & _). apply E; auto.
  - do 5 eexists; eauto.
  - destruct H1 as (b0 & R0 & P0 & El0 & b0' & ? & ? & ?). dir_det.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H0 H2) as (_ & _ & E). apply E; auto.
  - do 5 eexists; eauto.
Qed.

Lemma mk_pi : forall i IR IP IEl a a' ρ ρ' B B', per i IR IP IEl a a' ->
  (forall c c', IR c c' -> exists R P El b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ per i R P El b b') ->
  exists R P El, per i R P El (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros.
  set (OR := fun c c' : domain => fam_R i B ρ c). set (OP := fun c c' : domain => fam_P i B ρ c). set (OEl := fun c c' : domain => fam_El i B ρ c).
  exists (pi_R IR OR), (pi_P IP IEl OP), (pi_El (pi_R IR OR) IP IEl OP OEl).
  eapply pc_pi; eauto with dom.
  - intros c c' Hc. destruct (H0 _ _ Hc) as (R & P & El & b & b' & ? & ? & ?); eauto.
  - intros c c' b b' Hc Eb Eb'. destruct (H0 _ _ Hc) as (R & P & El & b0 & b0' & Eb0 & Eb0' & Hp). dir_det.
    destruct (fam_iff _ _ _ _ _ _ _ _ _ Eb Hp) as (E1 & E2 & E3).
    eapply pc_resp; eauto using rel_iff_sym, tpred_iff_sym, epred_iff_sym.
Qed.

Lemma mk_sigma : forall i IR IP IEl a a' ρ ρ' B B', per i IR IP IEl a a' ->
  (forall c c', IR c c' -> exists R P El b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\ per i R P El b b') ->
  exists R P El, per i R P El (d_sigma a ρ B) (d_sigma a' ρ' B').
Proof.
  intros.
  set (OR := fun c c' : domain => fam_R i B ρ c). set (OP := fun c c' : domain => fam_P i B ρ c). set (OEl := fun c c' : domain => fam_El i B ρ c).
  exists (sigma_R IR OR), (sigma_P IP IEl OP), (sigma_El (sigma_R IR OR) IP IEl OP OEl).
  eapply pc_sigma; eauto with dom.
  - intros c c' Hc. destruct (H0 _ _ Hc) as (R & P & El & b & b' & ? & ? & ?); eauto.
  - intros c c' b b' Hc Eb Eb'. destruct (H0 _ _ Hc) as (R & P & El & b0 & b0' & Eb0 & Eb0' & Hp). dir_det.
    destruct (fam_iff _ _ _ _ _ _ _ _ _ Eb Hp) as (E1 & E2 & E3).
    eapply pc_resp; eauto using rel_iff_sym, tpred_iff_sym, epred_iff_sym.
Qed.

Lemma mk_eq : forall i IR IP IEl a a' m1 m1' m2 m2', per i IR IP IEl a a' -> IR m1 m1' -> IR m2 m2' ->
  exists R P El, per i R P El (d_eq a m1 m2) (d_eq a' m1' m2').
Proof.
  intros. exists (per_eq IR m1 m2), (eq_P IP a m1 m2), (eq_El (per_eq IR m1 m2) IP IEl a m1 m2).
  eapply pc_eq; eauto with dom.
Qed.

Lemma mk_nat : forall i, per i per_nat nat_P nat_El d_nat d_nat.
Proof. intros; econstructor; eauto with dom. Qed.

Lemma mk_neut : forall i b b' c c', per_bot c c' -> per i per_ne (neut_P c) (neut_El c) (d_neut b c) (d_neut b' c').
Proof. intros; econstructor; eauto with dom. Qed.

(* ===================== PFT_str ===================== *)

Notation SUB := a_sub.
Notation EXT := a_extend.
Notation CMP := a_compose.
Notation WK := a_weaken.
Notation TY := a_typ.

(* ---------- helpers ---------- *)

Lemma str_env_rel_cons : forall Γ A ρ ρ', env_rel (A :: Γ) ρ ρ' <-> env_rel Γ (drop_env ρ) (drop_env ρ') /\ rel_at A (drop_env ρ) A (drop_env ρ') (ρ 0) (ρ' 0).
Proof. unfold rel_at; simpl; tauto. Qed.

Lemma str_eval_sub_inv : forall M σ ρ m, eval_exp (a_sub M σ) ρ m -> exists ρ1, eval_sub σ ρ ρ1 /\ eval_exp M ρ1 m.
Proof. intros; inversion H; subst; eauto. Qed.

Lemma str_rel_at_sub : forall A A' σ σ' ρ ρ' ρ1 ρ1' m m', eval_sub σ ρ ρ1 -> eval_sub σ' ρ' ρ1' ->
  rel_at A ρ1 A' ρ1' m m' -> rel_at (a_sub A σ) ρ (a_sub A' σ') ρ' m m'.
Proof.
  unfold rel_at; intros. destruct H1 as (i & R & P & El & a & a' & ? & ? & ? & ?).
  exists i, R, P, El, a, a'. repeat split; eauto using eval_exp_sub.
Qed.

Lemma str_rel_at_sub_inv : forall A A' σ σ' ρ ρ' ρ1 ρ1' m m', eval_sub σ ρ ρ1 -> eval_sub σ' ρ' ρ1' ->
  rel_at (a_sub A σ) ρ (a_sub A' σ') ρ' m m' -> rel_at A ρ1 A' ρ1' m m'.
Proof.
  unfold rel_at; intros. destruct H1 as (i & R & P & El & a & a' & E1 & E2 & ? & ?).
  apply str_eval_sub_inv in E1 as (ρ2 & ? & ?). apply str_eval_sub_inv in E2 as (ρ2' & ? & ?). dir_det.
  exists i, R, P, El, a, a'. repeat split; eauto.
Qed.

Lemma str_sem_eq_typ : forall Γ M M' A ρ ρ', sem_eq Γ M M' A -> env_rel Γ ρ ρ' -> exists i, typ_at i A ρ A ρ'.
Proof.
  intros. destruct (H _ _ H0) as (m & m' & ? & ? & (i & R & P & El & a & a' & ? & ? & ? & ?)).
  exists i. do 5 eexists; eauto.
Qed.

Lemma str_psub_R_any : forall k a a' j R P El a0 l R' P' El' a1 x y, psub k a a' -> per j R P El a a0 -> per l R' P' El' a1 a' ->
  R x y -> R' x y.
Proof.
  intros. set (m := max k (max j l)).
  eapply (psub_R m a a'); [eapply psub_cumu_le; eauto; lia| eapply per_refl_l; eapply per_cumu_le; eauto; lia
                          | eapply per_refl_r; eapply per_cumu_le; eauto; lia| eauto].
Qed.

Lemma str_lookup : forall Γ x A, ctx_lookup x A Γ -> forall ρ ρ', env_rel Γ ρ ρ' -> rel_at A ρ A ρ' (ρ x) (ρ' x).
Proof.
  induction 1; intros ρ ρ' Hr.
  - apply str_env_rel_cons in Hr as [_ Hr]. eapply str_rel_at_sub; eauto using eval_sub_weaken.
  - apply str_env_rel_cons in Hr as [Hr _]. eapply str_rel_at_sub; eauto using eval_sub_weaken.
Qed.

(* ===== ctx_sub ===== *)
Lemma s_ctx_sub_empty : sem_ctx_sub nil nil.
Proof. unfold sem_ctx_sub; auto. Qed.

Lemma s_ctx_sub_extend : forall Γ Δ A A' i, sem_ctx_sub Γ Δ -> sem_eq Γ A A (TY i) -> sem_eq Δ A' A' (TY i) -> sem_subtyp Γ A A' -> sem_ctx_sub (A :: Γ) (A' :: Δ).
Proof.
  unfold sem_ctx_sub; intros * HΓ HA HA' Hs ρ ρ' Hr.
  apply str_env_rel_cons in Hr as [Hr Hm]. apply str_env_rel_cons. split; auto.
  assert (HrΔ : env_rel Δ (drop_env ρ) (drop_env ρ')) by auto.
  pose proof (proj1 (sem_typ_iff _ _ _ _) HA') as HA'2; clear HA'; rename HA'2 into HA'. destruct (HA' _ _ HrΔ) as (R' & P' & El' & x & x' & Ex & Ex' & Hx).
  destruct (Hs _ _ Hr) as (k & a0 & a1 & Ea0 & Ea1 & Hps). dir_det.
  destruct Hm as (j & R & P & El & a & a' & Ea & Ea' & Hp & HR). dir_det.
  exists i, R', P', El', x, x'. repeat split; auto.
  eapply str_psub_R_any; eauto.
Qed.

(* ===== exp ===== *)
Lemma s_typ : forall Γ i, sem_eq Γ (TY i) (TY i) (TY (S i)).
Proof.
  unfold sem_eq; intros. exists (d_univ i), (d_univ i). repeat split; try constructor.
  apply rel_at_univ. do 3 eexists. apply per_univ; lia.
Qed.

Lemma s_vlookup : forall Γ x A, ctx_lookup x A Γ -> sem_eq Γ (a_var x) (a_var x) A.
Proof.
  unfold sem_eq; intros. exists (ρ x), (ρ' x). repeat split; try constructor. eapply str_lookup; eauto.
Qed.

Lemma s_exp_sub : forall Γ Δ σ M A, sem_sub Γ σ σ Δ -> sem_eq Δ M M A -> sem_eq Γ (SUB M σ) (SUB M σ) (SUB A σ).
Proof.
  unfold sem_eq, sem_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H0 _ _ H4) as (m & m' & ? & ? & ?).
  exists m, m'. repeat split; eauto using eval_exp_sub. eapply str_rel_at_sub; eauto.
Qed.

Lemma s_exp_subtyp : forall Γ M A A' i, sem_eq Γ M M A -> sem_eq Γ A' A' (TY i) -> sem_subtyp Γ A A' -> sem_eq Γ M M A'.
Proof.
  unfold sem_eq; intros * HM HA' Hs ρ ρ' Hr.
  destruct (HM _ _ Hr) as (m & m' & ? & ? & (j & R & P & El & a & a' & Ea & Ea' & Hp & HR)).
  pose proof (proj1 (sem_typ_iff _ _ _ _) HA') as HA'2; clear HA'; rename HA'2 into HA'. destruct (HA' _ _ Hr) as (R' & P' & El' & x & x' & Ex & Ex' & Hx).
  destruct (Hs _ _ Hr) as (k & a0 & a1 & Ea0 & Ea1 & Hps). dir_det.
  exists m, m'. repeat split; auto. exists i, R', P', El', x, x'. repeat split; auto.
  eapply str_psub_R_any; eauto.
Qed.

(* ===== sub ===== *)
Lemma s_sub_id : forall Γ, sem_sub Γ a_id a_id Γ.
Proof. unfold sem_sub; intros; do 2 eexists; repeat split; eauto; constructor. Qed.

Lemma s_sub_weaken : forall Γ A, sem_sub (A :: Γ) WK WK Γ.
Proof. unfold sem_sub; intros. apply str_env_rel_cons in H as [? _]. do 2 eexists; repeat split; eauto; constructor. Qed.

Lemma s_sub_compose : forall Γ1 Γ2 Γ3 σ1 σ2, sem_sub Γ1 σ2 σ2 Γ2 -> sem_sub Γ2 σ1 σ1 Γ3 -> sem_sub Γ1 (CMP σ1 σ2) (CMP σ1 σ2) Γ3.
Proof.
  unfold sem_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?). destruct (H0 _ _ H4) as (ρ2 & ρ2' & ? & ? & ?).
  do 2 eexists; repeat split; eauto; econstructor; eauto.
Qed.

Lemma s_sub_extend : forall Γ Δ σ A M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Γ M M (SUB A σ) -> sem_sub Γ (EXT σ M) (EXT σ M) (A :: Δ).
Proof.
  unfold sem_sub, sem_eq; intros. destruct (H _ _ H2) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H1 _ _ H2) as (m & m' & ? & ? & ?).
  exists (extend_env ρ1 m), (extend_env ρ1' m'). split; [econstructor; eauto|split; [econstructor; eauto|]].
  apply str_env_rel_cons; split; auto. eapply str_rel_at_sub_inv; eauto.
Qed.

Lemma s_sub_subtyp : forall Γ Δ Δ' σ, sem_sub Γ σ σ Δ -> sem_ctx_sub Δ Δ' -> sem_sub Γ σ σ Δ'.
Proof.
  unfold sem_sub, sem_ctx_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?). eauto 10.
Qed.

(* ===== exp_eq (structural) ===== *)
Lemma s_eq_typ_sub : forall Γ Δ σ i, sem_sub Γ σ σ Δ -> sem_eq Γ (SUB (TY i) σ) (TY i) (TY (S i)).
Proof.
  unfold sem_eq, sem_sub; intros. destruct (H _ _ H0) as (ρ1 & ρ1' & ? & ? & ?).
  exists (d_univ i), (d_univ i). repeat split; try (econstructor; eauto; constructor).
  apply rel_at_univ. do 3 eexists. apply per_univ; lia.
Qed.

Lemma s_eq_var : forall Γ x A, ctx_lookup x A Γ -> sem_eq Γ (a_var x) (a_var x) A.
Proof. apply s_vlookup. Qed.

Lemma s_eq_var_0_sub : forall Γ Δ σ A M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Γ M M (SUB A σ) ->
  sem_eq Γ (SUB (a_var 0) (EXT σ M)) M (SUB A σ).
Proof.
  unfold sem_eq, sem_sub; intros. destruct (H _ _ H2) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H1 _ _ H2) as (m & m' & ? & ? & ?).
  exists m, m'. repeat split; auto. econstructor; [econstructor; eauto|]. apply (eval_exp_var 0).
Qed.

Lemma s_eq_var_S_sub : forall Γ Δ σ A M x B i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Γ M M (SUB A σ) -> ctx_lookup x B Δ ->
  sem_eq Γ (SUB (a_var (S x)) (EXT σ M)) (SUB (a_var x) σ) (SUB B σ).
Proof.
  unfold sem_eq, sem_sub; intros. destruct (H _ _ H3) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H1 _ _ H3) as (m & m' & ? & ? & ?).
  exists (ρ1 x), (ρ1' x). repeat split.
  - econstructor; [econstructor; eauto|]. apply (eval_exp_var (S x)).
  - econstructor; eauto. constructor.
  - eapply str_rel_at_sub; eauto. eapply str_lookup; eauto.
Qed.

Lemma s_eq_var_weaken : forall Γ B x A, ctx_lookup x A Γ -> sem_eq (B :: Γ) (SUB (a_var x) WK) (a_var (S x)) (SUB A WK).
Proof.
  unfold sem_eq; intros. apply str_env_rel_cons in H0 as [H0 _].
  exists (ρ (S x)), (ρ' (S x)). repeat split.
  - econstructor; [constructor|]. apply (eval_exp_var x).
  - constructor.
  - eapply str_rel_at_sub; try constructor. apply (str_lookup _ _ _ H _ _ H0).
Qed.

Lemma s_eq_sub_cong : forall Γ Δ M M' A σ σ', sem_eq Δ M M' A -> sem_sub Γ σ σ' Δ -> sem_eq Γ (SUB M σ) (SUB M' σ') (SUB A σ).
Proof.
  unfold sem_eq, sem_sub; intros * HM Hs ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  destruct (Hs _ _ (env_rel_refl' _ _ _ Hr)) as (ρ2 & ρ2' & E2 & E2' & Hr2). dir_det.
  destruct (HM _ _ Hr1) as (m & m' & ? & ? & Hm).
  assert (Hr3 : env_rel Δ ρ1 ρ2) by (eapply env_rel_trans; eauto using env_rel_sym).
  destruct (str_sem_eq_typ _ _ _ _ _ _ HM Hr3) as (i & Ht).
  exists m, m'. repeat split; eauto using eval_exp_sub.
  eapply str_rel_at_sub; eauto. eapply rel_at_l; eauto.
Qed.

Lemma s_eq_sub_id : forall Γ M A, sem_eq Γ M M A -> sem_eq Γ (SUB M a_id) M A.
Proof.
  unfold sem_eq; intros. destruct (H _ _ H0) as (m & m' & ? & ? & ?).
  exists m, m'. repeat split; auto. econstructor; eauto. constructor.
Qed.

Lemma s_eq_sub_compose : forall Γ Γ' Γ'' τ σ M A, sem_sub Γ τ τ Γ' -> sem_sub Γ' σ σ Γ'' -> sem_eq Γ'' M M A ->
  sem_eq Γ (SUB M (CMP σ τ)) (SUB (SUB M σ) τ) (SUB A (CMP σ τ)).
Proof.
  unfold sem_eq, sem_sub; intros. destruct (H _ _ H2) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H0 _ _ H5) as (ρ2 & ρ2' & ? & ? & ?). destruct (H1 _ _ H8) as (m & m' & ? & ? & ?).
  exists m, m'. repeat split.
  - econstructor; eauto. econstructor; eauto.
  - econstructor; eauto. econstructor; eauto.
  - eapply str_rel_at_sub; eauto; econstructor; eauto.
Qed.

Lemma s_eq_subtyp : forall Γ M M' A A' i, sem_eq Γ M M' A -> sem_eq Γ A' A' (TY i) -> sem_subtyp Γ A A' -> sem_eq Γ M M' A'.
Proof.
  unfold sem_eq; intros * HM HA' Hs ρ ρ' Hr.
  destruct (HM _ _ Hr) as (m & m' & ? & ? & (j & R & P & El & a & a' & Ea & Ea' & Hp & HR)).
  pose proof (proj1 (sem_typ_iff _ _ _ _) HA') as HA'2; clear HA'; rename HA'2 into HA'. destruct (HA' _ _ Hr) as (R' & P' & El' & x & x' & Ex & Ex' & Hx).
  destruct (Hs _ _ Hr) as (k & a0 & a1 & Ea0 & Ea1 & Hps). dir_det.
  exists m, m'. repeat split; auto. exists i, R', P', El', x, x'. repeat split; auto.
  eapply str_psub_R_any; eauto.
Qed.

Lemma s_eq_sym : forall Γ M M' A, sem_eq Γ M M' A -> sem_eq Γ M' M A.
Proof.
  unfold sem_eq; intros. destruct (H _ _ (env_rel_sym _ _ _ H0)) as (m & m' & ? & ? & ?).
  exists m', m. repeat split; auto. apply rel_at_sym; auto.
Qed.

Lemma s_eq_trans : forall Γ M M' M'' A, sem_eq Γ M M' A -> sem_eq Γ M' M'' A -> sem_eq Γ M M'' A.
Proof.
  unfold sem_eq; intros. destruct (H _ _ H1) as (m & m' & ? & ? & ?).
  destruct (H0 _ _ (env_rel_refl' _ _ _ H1)) as (n & n' & ? & ? & ?). dir_det.
  exists m, n'. repeat split; auto. eapply rel_at_trans; eauto.
Qed.

(* ===== sub_eq ===== *)
Lemma s_seq_id : forall Γ, sem_sub Γ a_id a_id Γ.
Proof. apply s_sub_id. Qed.
Lemma s_seq_weaken : forall Γ A, sem_sub (A :: Γ) WK WK Γ.
Proof. apply s_sub_weaken. Qed.

Lemma s_seq_compose_cong : forall Γ Γ' Γ'' τ τ' σ σ', sem_sub Γ τ τ' Γ' -> sem_sub Γ' σ σ' Γ'' -> sem_sub Γ (CMP σ τ) (CMP σ' τ') Γ''.
Proof.
  unfold sem_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?). destruct (H0 _ _ H4) as (ρ2 & ρ2' & ? & ? & ?).
  do 2 eexists; repeat split; eauto; econstructor; eauto.
Qed.

Lemma s_seq_extend_cong : forall Γ Δ σ σ' A M M' i, sem_sub Γ σ σ' Δ -> sem_eq Δ A A (TY i) -> sem_eq Γ M M' (SUB A σ) ->
  sem_sub Γ (EXT σ M) (EXT σ' M') (A :: Δ).
Proof.
  unfold sem_sub, sem_eq; intros * Hs HA HM ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  destruct (Hs _ _ (env_rel_refl' _ _ _ Hr)) as (ρ2 & ρ2' & E2 & E2' & Hr2). dir_det.
  destruct (HM _ _ Hr) as (m & m' & ? & ? & Hm).
  assert (Hr3 : env_rel Δ ρ1 ρ2) by (eapply env_rel_trans; eauto using env_rel_sym).
  exists (extend_env ρ1 m), (extend_env ρ1' m'). split; [econstructor; eauto|split; [econstructor; eauto|]].
  apply str_env_rel_cons; split; auto.
  pose proof (proj1 (sem_typ_iff _ _ _ _) HA) as HA2; clear HA; rename HA2 into HA. specialize (HA _ _ Hr1).
  eapply rel_at_l; [|eauto]. eapply str_rel_at_sub_inv; eauto.
Qed.

Lemma s_seq_id_compose_right : forall Γ Δ σ, sem_sub Γ σ σ Δ -> sem_sub Γ (CMP a_id σ) σ Δ.
Proof.
  unfold sem_sub; intros. destruct (H _ _ H0) as (ρ1 & ρ1' & ? & ? & ?).
  do 2 eexists; repeat split; eauto. econstructor; eauto. constructor.
Qed.

Lemma s_seq_id_compose_left : forall Γ Δ σ, sem_sub Γ σ σ Δ -> sem_sub Γ (CMP σ a_id) σ Δ.
Proof.
  unfold sem_sub; intros. destruct (H _ _ H0) as (ρ1 & ρ1' & ? & ? & ?).
  do 2 eexists; repeat split; eauto. econstructor; eauto. constructor.
Qed.

Lemma s_seq_compose_assoc : forall Γ Γ' Γ'' Γ''' σ σ' σ'', sem_sub Γ' σ σ Γ -> sem_sub Γ'' σ' σ' Γ' -> sem_sub Γ''' σ'' σ'' Γ'' ->
  sem_sub Γ''' (CMP (CMP σ σ') σ'') (CMP σ (CMP σ' σ'')) Γ.
Proof.
  unfold sem_sub; intros. destruct (H1 _ _ H2) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H0 _ _ H5) as (ρ2 & ρ2' & ? & ? & ?). destruct (H _ _ H8) as (ρ3 & ρ3' & ? & ? & ?).
  do 2 eexists; repeat split; eauto; repeat (econstructor; eauto).
Qed.

Lemma s_seq_extend_compose : forall Γ Γ' Γ'' σ A M τ i, sem_sub Γ' σ σ Γ'' -> sem_eq Γ'' A A (TY i) -> sem_eq Γ' M M (SUB A σ) -> sem_sub Γ τ τ Γ' ->
  sem_sub Γ (CMP (EXT σ M) τ) (EXT (CMP σ τ) (SUB M τ)) (A :: Γ'').
Proof.
  intros. pose proof (s_sub_extend _ _ _ _ _ _ H H0 H1) as He.
  unfold sem_sub in *; intros. destruct (H2 _ _ H3) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  destruct (He _ _ Hr1) as (ρ2 & ρ2' & E2 & E2' & Hr2).
  inversion E2; subst. inversion E2'; subst.
  match goal with
  | H1 : eval_sub σ ρ1 ?x, H2 : eval_exp M ρ1 ?y, H3 : eval_sub σ ρ1' ?x', H4 : eval_exp M ρ1' ?y' |- _ =>
    exists (extend_env x y), (extend_env x' y'); split; [econstructor; eauto|split; [econstructor; [econstructor; eauto|econstructor; eauto]|exact Hr2]]
  end.
Qed.

Lemma s_seq_p_extend : forall Γ Γ' σ A M i, sem_sub Γ' σ σ Γ -> sem_eq Γ A A (TY i) -> sem_eq Γ' M M (SUB A σ) ->
  sem_sub Γ' (CMP WK (EXT σ M)) σ Γ.
Proof.
  intros. pose proof (s_sub_extend _ _ _ _ _ _ H H0 H1) as He.
  unfold sem_sub in *; intros. destruct (He _ _ H2) as (ρ2 & ρ2' & E2 & E2' & ?).
  inversion E2; inversion E2'; subst. apply str_env_rel_cons in H3 as [? _].
  do 2 eexists; repeat split; eauto. econstructor; eauto. constructor.
Qed.

Lemma s_seq_extend : forall Γ Γ' A σ, sem_sub Γ' σ σ (A :: Γ) -> sem_sub Γ' σ (EXT (CMP WK σ) (SUB (a_var 0) σ)) (A :: Γ).
Proof.
  unfold sem_sub; intros. destruct (H _ _ H0) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  exists ρ1, (extend_env (drop_env ρ1') (ρ1' 0)). split; [auto|split].
  - econstructor; [econstructor; eauto; constructor|]. econstructor; eauto. apply (eval_exp_var 0).
  - exact Hr1.
Qed.

Lemma s_seq_sym : forall Γ Δ σ σ', sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ Δ.
Proof.
  unfold sem_sub; intros. destruct (H _ _ (env_rel_sym _ _ _ H0)) as (ρ1 & ρ1' & ? & ? & ?).
  do 2 eexists; repeat split; eauto. apply env_rel_sym; auto.
Qed.

Lemma s_seq_trans : forall Γ Δ σ σ' σ'', sem_sub Γ σ σ' Δ -> sem_sub Γ σ' σ'' Δ -> sem_sub Γ σ σ'' Δ.
Proof.
  unfold sem_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?).
  destruct (H0 _ _ (env_rel_refl' _ _ _ H1)) as (ρ2 & ρ2' & ? & ? & ?). dir_det.
  do 2 eexists; repeat split; eauto. eapply env_rel_trans; eauto.
Qed.

Lemma s_seq_subtyp : forall Γ Δ Δ' σ σ', sem_sub Γ σ σ' Δ -> sem_ctx_sub Δ Δ' -> sem_sub Γ σ σ' Δ'.
Proof.
  unfold sem_sub, sem_ctx_sub; intros. destruct (H _ _ H1) as (ρ1 & ρ1' & ? & ? & ?). eauto 10.
Qed.

(* ===== subtyp (structural) ===== *)
Lemma s_st_refl : forall Γ M M' i, sem_eq Γ M' M' (TY i) -> sem_eq Γ M M' (TY i) -> sem_subtyp Γ M M'.
Proof.
  unfold sem_subtyp; intros. pose proof (proj1 (sem_typ_iff _ _ _ _) H0) as H02; clear H0; rename H02 into H0. destruct (H0 _ _ H1) as (R & P & El & a & a' & ? & ? & ?).
  exists i, a, a'. repeat split; auto. econstructor; eauto.
Qed.

Lemma s_st_trans : forall Γ M M' M'', sem_subtyp Γ M M' -> sem_subtyp Γ M' M'' -> sem_subtyp Γ M M''.
Proof.
  unfold sem_subtyp; intros. destruct (H _ _ H1) as (i & a & a' & ? & ? & ?).
  destruct (H0 _ _ (env_rel_refl' _ _ _ H1)) as (j & b & b' & ? & ? & ?). dir_det.
  exists (max i j), a, b'. repeat split; auto.
  eapply psub_trans; eapply psub_cumu_le; eauto; lia.
Qed.

Lemma s_st_univ : forall Γ i j, i < j -> sem_subtyp Γ (TY i) (TY j).
Proof.
  unfold sem_subtyp; intros. exists (S j), (d_univ i), (d_univ j). split; [constructor|split; [constructor|]].
  eapply ps_univ; lia.
Qed.

(* ===================== PFT_nat ===================== *)


(* ===== helpers ===== *)

Lemma natg_rel_nat : forall ρ ρ' m m', rel_at a_nat ρ a_nat ρ' m m' <-> per_nat m m'.
Proof.
  intros; split; intros H.
  - eapply (rel_at_get _ _ _ _ _ _ 0 per_nat nat_P nat_El d_nat d_nat); [exact H|constructor|apply mk_nat].
  - exists 0, per_nat, nat_P, nat_El, d_nat, d_nat. split; [constructor|split; [constructor|split; [apply mk_nat|exact H]]].
Qed.

Lemma natg_eval_sub_inv : forall A σ ρ ρσ a, eval_exp (SUB A σ) ρ a -> eval_sub σ ρ ρσ -> eval_exp A ρσ a.
Proof. intros * H Hs. inversion H; subst. dir_det. assumption. Qed.

Lemma natg_rel_at_sub_l : forall A σ ρ ρσ A' ρ' m m', eval_sub σ ρ ρσ ->
  (rel_at (SUB A σ) ρ A' ρ' m m' <-> rel_at A ρσ A' ρ' m m').
Proof.
  intros * Hs; split; intros (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  - exists i, R, P, El, a, a'. split; [eapply natg_eval_sub_inv; eauto|auto].
  - exists i, R, P, El, a, a'. split; [econstructor; eauto|auto].
Qed.

Lemma natg_rel_at_sub_r : forall A ρ A' σ ρ' ρσ' m m', eval_sub σ ρ' ρσ' ->
  (rel_at A ρ (SUB A' σ) ρ' m m' <-> rel_at A ρ A' ρσ' m m').
Proof.
  intros * Hs; split; intros (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  - exists i, R, P, El, a, a'. split; [auto|split; [eapply natg_eval_sub_inv; eauto|auto]].
  - exists i, R, P, El, a, a'. split; [auto|split; [econstructor; eauto|auto]].
Qed.

Lemma natg_typ_at_sub_r : forall i A ρ A' σ ρ' ρσ', eval_sub σ ρ' ρσ' ->
  (typ_at i A ρ (SUB A' σ) ρ' <-> typ_at i A ρ A' ρσ').
Proof.
  intros * Hs; split; intros (R & P & El & a & a' & Ea & Ea' & Hp).
  - exists R, P, El, a, a'. split; [auto|split; [eapply natg_eval_sub_inv; eauto|auto]].
  - exists R, P, El, a, a'. split; [auto|split; [econstructor; eauto|auto]].
Qed.

Lemma natg_eval_id_ext : forall M ρ m, eval_exp M ρ m -> eval_sub (EXT a_id M) ρ (extend_env ρ m).
Proof. intros; econstructor; [constructor|exact H]. Qed.

Lemma natg_eval_wkwk_succ : forall ρ n r,
  eval_sub (EXT (CMP WK WK) (a_succ (a_var 1))) (extend_env (extend_env ρ n) r) (extend_env ρ (d_succ n)).
Proof.
  intros. change (extend_env ρ (d_succ n)) with
    (extend_env (drop_env (drop_env (extend_env (extend_env ρ n) r))) (d_succ (extend_env (extend_env ρ n) r 1))).
  econstructor; [econstructor; constructor|constructor; constructor].
Qed.

Lemma natg_eval_q : forall σ ρ ρσ c, eval_sub σ ρ ρσ -> eval_sub (Syntax.q σ) (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros * Hs. unfold Syntax.q.
  change (extend_env ρσ c) with (extend_env ρσ (extend_env ρ c 0)).
  econstructor; [econstructor; [constructor|exact Hs]|constructor].
Qed.

Lemma natg_sem_refl_l : forall Γ M M' A, sem_eq Γ M M' A -> sem_eq Γ M M A.
Proof.
  intros * H ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (m & m1 & Em & Em1 & Hm).
  destruct (H _ _ (env_rel_refl' _ _ _ Hρ)) as (m' & m2 & Em' & Em2 & Hm').
  dir_det. exists m, m'. split; [exact Em|split; [exact Em'|]].
  eapply rel_at_trans; [exact Hm|apply rel_at_sym; exact Hm'].
Qed.

Lemma natg_env_nat : forall Γ ρ ρ' n n', env_rel Γ ρ ρ' -> per_nat n n' ->
  env_rel (a_nat :: Γ) (extend_env ρ n) (extend_env ρ' n').
Proof.
  intros. eapply env_rel_ext; [exact H|constructor|constructor|apply (mk_nat 0)|exact H0].
Qed.

Lemma natg_env_ext : forall Γ A ρ ρ' c c', env_rel Γ ρ ρ' -> rel_at A ρ A ρ' c c' ->
  env_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof.
  intros * H (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr). eapply env_rel_ext; eauto.
Qed.

Lemma natg_natrec_sem : forall ρ1 ρ2 A1 A2 MZ1 MZ2 MS1 MS2 i,
  (forall n n', per_nat n n' -> typ_at i A1 (extend_env ρ1 n) A2 (extend_env ρ2 n')) ->
  (exists mz mz', eval_exp MZ1 ρ1 mz /\ eval_exp MZ2 ρ2 mz' /\ rel_at A1 (extend_env ρ1 d_zero) A2 (extend_env ρ2 d_zero) mz mz') ->
  (forall n n' r r', per_nat n n' -> rel_at A1 (extend_env ρ1 n) A2 (extend_env ρ2 n') r r' ->
      exists ms ms', eval_exp MS1 (extend_env (extend_env ρ1 n) r) ms /\ eval_exp MS2 (extend_env (extend_env ρ2 n') r') ms' /\
          rel_at A1 (extend_env ρ1 (d_succ n)) A2 (extend_env ρ2 (d_succ n')) ms ms') ->
  forall m m', per_nat m m' -> exists r r', eval_natrec A1 MZ1 MS1 m ρ1 r /\ eval_natrec A2 MZ2 MS2 m' ρ2 r' /\
      rel_at A1 (extend_env ρ1 m) A2 (extend_env ρ2 m') r r'.
Proof.
  intros ρ1 ρ2 A1 A2 MZ1 MZ2 MS1 MS2 i HA HZ HS m m' Hm.
  induction Hm as [| m m' Hm IH | a a' c c' Hc].
  - destruct HZ as (mz & mz' & Ez & Ez' & Hz). exists mz, mz'.
    split; [constructor; exact Ez|split; [constructor; exact Ez'|exact Hz]].
  - destruct IH as (r & r' & Er & Er' & Hr).
    destruct (HS m m' r r' Hm Hr) as (ms & ms' & Ems & Ems' & Hms).
    exists ms, ms'. split; [eapply eval_natrec_succ; [exact Er|exact Ems]|].
    split; [eapply eval_natrec_succ; [exact Er'|exact Ems']|exact Hms].
  - destruct HZ as (mz & mz' & Ez & Ez' & Hz).
    destruct (HA _ _ (pn_neut a a' c c' Hc)) as (R & P & El & b & b' & Eb & Eb' & Hb).
    exists (d_neut b (d_natrec ρ1 A1 mz MS1 c)), (d_neut b' (d_natrec ρ2 A2 mz' MS2 c')).
    split; [eapply eval_natrec_neut; [exact Ez|exact Eb]|].
    split; [eapply eval_natrec_neut; [exact Ez'|exact Eb']|].
    exists i, R, P, El, b, b'. split; [exact Eb|split; [exact Eb'|split; [exact Hb|]]].
    destruct (per_real _ _ _ _ _ _ Hb) as (_ & Hneu & _). apply Hneu.
    intro s.
    assert (Hv : per_nat (d_neut d_nat (d_var s)) (d_neut d_nat (d_var s))) by (constructor; apply per_bot_var).
    destruct (HA _ _ Hv) as (Rv & Pv & Elv & bv & bv' & Ebv & Ebv' & Hbv).
    destruct (per_real _ _ _ _ _ _ Hbv) as (Htv & Hneuv & _).
    destruct (Htv (S s)) as (B' & RB & RB').
    destruct Hz as (jz & Rz & Pz & Elz & bz & bz' & Ebz & Ebz' & Hbz & Hrz).
    destruct (per_real _ _ _ _ _ _ Hbz) as (_ & _ & Htz).
    destruct (Htz _ _ Hrz s) as (MZ' & RZ & RZ').
    assert (Hrv : rel_at A1 (extend_env ρ1 (d_neut d_nat (d_var s))) A2 (extend_env ρ2 (d_neut d_nat (d_var s)))
                    (d_neut bv (d_var (S s))) (d_neut bv' (d_var (S s)))).
    { exists i, Rv, Pv, Elv, bv, bv'. split; [exact Ebv|split; [exact Ebv'|split; [exact Hbv|]]].
      apply Hneuv. apply per_bot_var. }
    destruct (HS _ _ _ _ Hv Hrv) as (ms & ms' & Ems & Ems' & Hms).
    destruct Hms as (js & Rs & Ps & Els & bs & bs' & Ebs & Ebs' & Hbs & Hrs).
    destruct (per_real _ _ _ _ _ _ Hbs) as (_ & _ & Hts).
    destruct (Hts _ _ Hrs (S (S s))) as (MS' & RS & RS').
    destruct (Hc s) as (M & RM & RM').
    eexists. split.
    + eapply read_ne_natrec; [exact Ebv|exact RB|exact Ebz|exact RZ|exact Ebs|exact Ems|exact RS|exact RM].
    + eapply read_ne_natrec; [exact Ebv'|exact RB'|exact Ebz'|exact RZ'|exact Ebs'|exact Ems'|exact RS'|exact RM'].
Qed.

Lemma natg_natrec_env : forall Γ A A' MZ MZ' MS MS' i ρ ρ',
  sem_eq (a_nat :: Γ) A A (TY i) -> sem_eq (a_nat :: Γ) A A' (TY i) ->
  sem_eq Γ MZ MZ' (SUB A (EXT a_id a_zero)) ->
  sem_eq (A :: a_nat :: Γ) MS MS' (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) ->
  env_rel Γ ρ ρ' ->
  forall m m', per_nat m m' -> exists r r', eval_natrec A MZ MS m ρ r /\ eval_natrec A' MZ' MS' m' ρ' r' /\
      rel_at A (extend_env ρ m) A' (extend_env ρ' m') r r'.
Proof.
  intros * HAA HA HZ HS Hρ.
  assert (HtAA : forall n n', per_nat n n' -> typ_at i A (extend_env ρ n) A (extend_env ρ' n')).
  { intros n n' Hn. eapply sem_typ_iff; [exact HAA|apply natg_env_nat; assumption]. }
  assert (HtA : forall n n', per_nat n n' -> typ_at i A (extend_env ρ n) A' (extend_env ρ' n')).
  { intros n n' Hn. eapply sem_typ_iff; [exact HA|apply natg_env_nat; assumption]. }
  apply (natg_natrec_sem ρ ρ' A A' MZ MZ' MS MS' i HtA).
  - destruct (HZ _ _ Hρ) as (mz & mz' & Ez & Ez' & Hz). exists mz, mz'.
    split; [exact Ez|split; [exact Ez'|]].
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ))) in Hz.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ'))) in Hz.
    eapply rel_at_l; [exact Hz|apply HtA; constructor].
  - intros n n' r r' Hn Hr.
    assert (Hr' : rel_at A (extend_env ρ n) A (extend_env ρ' n') r r') by (eapply rel_at_l; [exact Hr|apply HtAA; exact Hn]).
    assert (Hρ2 : env_rel (A :: a_nat :: Γ) (extend_env (extend_env ρ n) r) (extend_env (extend_env ρ' n') r')).
    { apply natg_env_ext; [apply natg_env_nat; assumption|exact Hr']. }
    destruct (HS _ _ Hρ2) as (ms & ms' & Ems & Ems' & Hms). exists ms, ms'.
    split; [exact Ems|split; [exact Ems'|]].
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    eapply rel_at_l; [exact Hms|apply HtA; constructor; exact Hn].
Qed.

(* ===== main lemmas ===== *)

Lemma s_nat : forall Γ, sem_eq Γ a_nat a_nat (TY 0).
Proof.
  intros Γ ρ ρ' Hρ. exists d_nat, d_nat. split; [constructor|split; [constructor|]].
  apply rel_at_univ. exists per_nat, nat_P, nat_El. apply mk_nat.
Qed.

Lemma s_zero : forall Γ, sem_eq Γ a_zero a_zero a_nat.
Proof.
  intros Γ ρ ρ' Hρ. exists d_zero, d_zero. split; [constructor|split; [constructor|]].
  apply natg_rel_nat. constructor.
Qed.

Lemma s_succ : forall Γ M, sem_eq Γ M M a_nat -> sem_eq Γ (a_succ M) (a_succ M) a_nat.
Proof.
  intros Γ M HM ρ ρ' Hρ. destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  exists (d_succ m), (d_succ m'). split; [constructor; exact Em|split; [constructor; exact Em'|]].
  apply natg_rel_nat. constructor. apply natg_rel_nat in Hm. exact Hm.
Qed.

Lemma s_eq_natrec_cong : forall Γ A A' MZ MZ' MS MS' M M' i, sem_eq (a_nat :: Γ) A A (TY i) -> sem_eq (a_nat :: Γ) A A' (TY i) ->
  sem_eq Γ MZ MZ' (SUB A (EXT a_id a_zero)) -> sem_eq (A :: a_nat :: Γ) MS MS' (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) ->
  sem_eq Γ M M' a_nat ->
  sem_eq Γ (a_natrec A MZ MS M) (a_natrec A' MZ' MS' M') (SUB A (EXT a_id M)).
Proof.
  intros * HAA HA HZ HS HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm). apply natg_rel_nat in Hm.
  destruct (natg_sem_refl_l _ _ _ _ HM _ _ Hρ) as (m1 & m0 & Em1 & Em0 & Hm0).
  dir_det. apply natg_rel_nat in Hm0.
  destruct (natg_natrec_env _ _ _ _ _ _ _ _ _ _ HAA HA HZ HS Hρ _ _ Hm) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [econstructor; [exact Em|exact Er]|split; [econstructor; [exact Em'|exact Er']|]].
  apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ Em)).
  apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ Em0)).
  eapply rel_at_l; [exact Hr|].
  eapply sem_typ_iff; [exact HAA|apply natg_env_nat; [exact Hρ|exact Hm0]].
Qed.

Lemma s_natrec : forall Γ A MZ MS M i, sem_eq (a_nat :: Γ) A A (TY i) -> sem_eq Γ MZ MZ (SUB A (EXT a_id a_zero)) ->
  sem_eq (A :: a_nat :: Γ) MS MS (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) -> sem_eq Γ M M a_nat ->
  sem_eq Γ (a_natrec A MZ MS M) (a_natrec A MZ MS M) (SUB A (EXT a_id M)).
Proof. intros. eapply s_eq_natrec_cong; eauto. Qed.

Lemma s_eq_nat_sub : forall Γ Δ σ, sem_sub Γ σ σ Δ -> sem_eq Γ (SUB a_nat σ) a_nat (TY 0).
Proof.
  intros Γ Δ σ Hσ ρ ρ' Hρ. destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  exists d_nat, d_nat. split; [econstructor; [exact Es|constructor]|split; [constructor|]].
  apply rel_at_univ. exists per_nat, nat_P, nat_El. apply mk_nat.
Qed.

Lemma s_eq_zero_sub : forall Γ Δ σ, sem_sub Γ σ σ Δ -> sem_eq Γ (SUB a_zero σ) a_zero a_nat.
Proof.
  intros Γ Δ σ Hσ ρ ρ' Hρ. destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  exists d_zero, d_zero. split; [econstructor; [exact Es|constructor]|split; [constructor|]].
  apply natg_rel_nat. constructor.
Qed.

Lemma s_eq_succ_sub : forall Γ Δ σ M, sem_sub Γ σ σ Δ -> sem_eq Δ M M a_nat -> sem_eq Γ (SUB (a_succ M) σ) (a_succ (SUB M σ)) a_nat.
Proof.
  intros Γ Δ σ M Hσ HM ρ ρ' Hρ. destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  destruct (HM _ _ Hρ1) as (m & m' & Em & Em' & Hm).
  exists (d_succ m), (d_succ m'). split; [econstructor; [exact Es|constructor; exact Em]|].
  split; [constructor; econstructor; [exact Es'|exact Em']|].
  apply natg_rel_nat. constructor. apply natg_rel_nat in Hm. exact Hm.
Qed.

Lemma s_eq_succ_cong : forall Γ M M', sem_eq Γ M M' a_nat -> sem_eq Γ (a_succ M) (a_succ M') a_nat.
Proof.
  intros Γ M M' HM ρ ρ' Hρ. destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  exists (d_succ m), (d_succ m'). split; [constructor; exact Em|split; [constructor; exact Em'|]].
  apply natg_rel_nat. constructor. apply natg_rel_nat in Hm. exact Hm.
Qed.

Lemma s_eq_nat_beta_zero : forall Γ A MZ MS i, sem_eq (a_nat :: Γ) A A (TY i) -> sem_eq Γ MZ MZ (SUB A (EXT a_id a_zero)) ->
  sem_eq (A :: a_nat :: Γ) MS MS (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) ->
  sem_eq Γ (a_natrec A MZ MS a_zero) MZ (SUB A (EXT a_id a_zero)).
Proof.
  intros * HA HZ HS ρ ρ' Hρ. destruct (HZ _ _ Hρ) as (mz & mz' & Ez & Ez' & Hz).
  exists mz, mz'. split; [econstructor; [constructor|constructor; exact Ez]|split; [exact Ez'|exact Hz]].
Qed.

Lemma s_eq_nat_beta_succ : forall Γ A MZ MS M i, sem_eq (a_nat :: Γ) A A (TY i) -> sem_eq Γ MZ MZ (SUB A (EXT a_id a_zero)) ->
  sem_eq (A :: a_nat :: Γ) MS MS (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) -> sem_eq Γ M M a_nat ->
  sem_eq Γ (a_natrec A MZ MS (a_succ M)) (SUB MS (EXT (EXT a_id M) (a_natrec A MZ MS M))) (SUB A (EXT a_id (a_succ M))).
Proof.
  intros * HA HZ HS HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm). apply natg_rel_nat in Hm.
  destruct (natg_natrec_env _ _ _ _ _ _ _ _ _ _ HA HA HZ HS Hρ _ _ Hm) as (r & r' & Er & Er' & Hr).
  assert (Hρ2 : env_rel (A :: a_nat :: Γ) (extend_env (extend_env ρ m) r) (extend_env (extend_env ρ' m') r')).
  { apply natg_env_ext; [apply natg_env_nat; assumption|exact Hr]. }
  destruct (HS _ _ Hρ2) as (ms & ms' & Ems & Ems' & Hms).
  exists ms, ms'.
  split; [econstructor; [constructor; exact Em|eapply eval_natrec_succ; [exact Er|exact Ems]]|].
  split.
  - econstructor; [econstructor; [apply natg_eval_id_ext; exact Em'|econstructor; [exact Em'|exact Er']]|exact Ems'].
  - apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_succ _ _ _ Em))).
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_succ _ _ _ Em'))).
    exact Hms.
Qed.

Lemma s_eq_natrec_sub : forall Γ Δ σ A MZ MS M i, sem_sub Γ σ σ Δ -> sem_eq (a_nat :: Δ) A A (TY i) -> sem_eq Δ MZ MZ (SUB A (EXT a_id a_zero)) ->
  sem_eq (A :: a_nat :: Δ) MS MS (SUB A (EXT (CMP WK WK) (a_succ (a_var 1)))) -> sem_eq Δ M M a_nat ->
  sem_eq Γ (SUB (a_natrec A MZ MS M) σ) (a_natrec (SUB A (Syntax.q σ)) (SUB MZ σ) (SUB MS (Syntax.q (Syntax.q σ))) (SUB M σ)) (SUB A (EXT σ (SUB M σ))).
Proof.
  intros * Hσ HA HZ HS HM ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  destruct (HM _ _ Hρ1) as (m & m' & Em & Em' & Hm). apply natg_rel_nat in Hm.
  assert (HtA : forall n n', per_nat n n' -> typ_at i A (extend_env ρ1 n) A (extend_env ρ1' n')).
  { intros n n' Hn. eapply sem_typ_iff; [exact HA|apply natg_env_nat; [exact Hρ1|exact Hn]]. }
  destruct (natg_natrec_sem ρ1 ρ' A (SUB A (Syntax.q σ)) MZ (SUB MZ σ) MS (SUB MS (Syntax.q (Syntax.q σ))) i)
    with (m := m) (m' := m') as (r & r' & Er & Er' & Hr).
  - intros n n' Hn. apply (natg_typ_at_sub_r _ _ _ _ _ _ _ (natg_eval_q _ _ _ n' Es')). apply HtA; exact Hn.
  - destruct (HZ _ _ Hρ1) as (mz & mz' & Ez & Ez' & Hz). exists mz, mz'.
    split; [exact Ez|split; [econstructor; [exact Es'|exact Ez']|]].
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_q _ _ _ d_zero Es')).
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ1))) in Hz.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ1'))) in Hz.
    exact Hz.
  - intros n n' r r' Hn Hr.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_q _ _ _ n' Es')) in Hr.
    assert (Hρ2 : env_rel (A :: a_nat :: Δ) (extend_env (extend_env ρ1 n) r) (extend_env (extend_env ρ1' n') r')).
    { apply natg_env_ext; [apply natg_env_nat; assumption|exact Hr]. }
    destruct (HS _ _ Hρ2) as (ms & ms' & Ems & Ems' & Hms). exists ms, ms'.
    split; [exact Ems|split; [econstructor; [apply natg_eval_q; apply natg_eval_q; exact Es'|exact Ems']|]].
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_q _ _ _ (d_succ n') Es')).
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    exact Hms.
  - exact Hm.
  - exists r, r'.
    split; [econstructor; [exact Es|econstructor; [exact Em|exact Er]]|].
    split; [econstructor; [econstructor; [exact Es'|exact Em']|exact Er']|].
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_q _ _ _ m' Es')) in Hr.
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (eval_sub_extend _ _ _ _ _ Es (eval_exp_sub _ _ _ _ _ Es Em))).
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (eval_sub_extend _ _ _ _ _ Es' (eval_exp_sub _ _ _ _ _ Es' Em'))).
    exact Hr.
Qed.

(* ===================== PFT_eq ===================== *)


(* ===================== helpers ===================== *)

Lemma eqg_eval_sub_inv : forall M τ ρ m, eval_exp (a_sub M τ) ρ m -> exists ρ1, eval_sub τ ρ ρ1 /\ eval_exp M ρ1 m.
Proof. intros * H; inversion H; subst; eauto. Qed.

Lemma eqg_rel_at_sub_l : forall B τ ρ ρ1 B' ρ' m m', eval_sub τ ρ ρ1 ->
  (rel_at (a_sub B τ) ρ B' ρ' m m' <-> rel_at B ρ1 B' ρ' m m').
Proof.
  unfold rel_at; intros * Hs; split; intros (k & R & P & El & b & b' & Eb & Eb' & Hp & Hr).
  - apply eqg_eval_sub_inv in Eb as (ρ2 & Hs2 & Eb).
    assert (ρ2 = ρ1) by (eapply eval_sub_det; eauto). subst ρ2.
    exists k, R, P, El, b, b'. repeat split; auto.
  - exists k, R, P, El, b, b'. repeat split; auto. econstructor; eauto.
Qed.

Lemma eqg_rel_at_sub_r : forall B ρ B' τ ρ' ρ1' m m', eval_sub τ ρ' ρ1' ->
  (rel_at B ρ (a_sub B' τ) ρ' m m' <-> rel_at B ρ B' ρ1' m m').
Proof.
  unfold rel_at; intros * Hs; split; intros (k & R & P & El & b & b' & Eb & Eb' & Hp & Hr).
  - apply eqg_eval_sub_inv in Eb' as (ρ2 & Hs2 & Eb').
    assert (ρ2 = ρ1') by (eapply eval_sub_det; eauto). subst ρ2.
    exists k, R, P, El, b, b'. repeat split; auto.
  - exists k, R, P, El, b, b'. repeat split; auto. econstructor; eauto.
Qed.

Lemma eqg_typ_at_sub_r : forall j B ρ B' τ ρ' ρ1', eval_sub τ ρ' ρ1' ->
  (typ_at j B ρ (a_sub B' τ) ρ' <-> typ_at j B ρ B' ρ1').
Proof.
  unfold typ_at; intros * Hs; split; intros (R & P & El & b & b' & Eb & Eb' & Hp).
  - apply eqg_eval_sub_inv in Eb' as (ρ2 & Hs2 & Eb').
    assert (ρ2 = ρ1') by (eapply eval_sub_det; eauto). subst ρ2.
    exists R, P, El, b, b'. repeat split; auto.
  - exists R, P, El, b, b'. repeat split; auto. econstructor; eauto.
Qed.

Lemma eqg_sem_refl : forall Γ M M' A, sem_eq Γ M M' A -> sem_eq Γ M M A.
Proof.
  unfold sem_eq; intros * H ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (m & m' & Em & Em' & Hr).
  destruct (H _ _ (env_rel_refl' _ _ _ Hρ)) as (m0 & m0' & Em0 & Em0' & Hr0).
  assert (m0' = m') by (eapply eval_exp_det; eauto). subst m0'.
  exists m, m0. split; [exact Em|split; [exact Em0|]].
  eapply rel_at_trans; [exact Hr|]. apply rel_at_sym; exact Hr0.
Qed.

Lemma eqg_mk_eq : forall i IR IP IEl a a' x x' y y', per i IR IP IEl a a' -> IR x x' -> IR y y' ->
  per i (per_eq IR x y) (eq_P IP a x y) (eq_El (per_eq IR x y) IP IEl a x y) (d_eq a x y) (d_eq a' x' y').
Proof. intros. eapply pc_eq; eauto with dom. Qed.

Lemma eqg_eval_q : forall σ ρ ρ1 x, eval_sub σ ρ ρ1 -> eval_sub (Syntax.q σ) (extend_env ρ x) (extend_env ρ1 x).
Proof.
  intros * H. unfold Syntax.q. econstructor; [econstructor; [constructor|exact H]|constructor].
Qed.

Lemma eqg_eval_brsub : forall A ρ x,
  eval_sub (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0))) (extend_env ρ x)
    (extend_env (extend_env (extend_env ρ x) x) (d_refl x)).
Proof.
  intros. econstructor; [econstructor; [constructor|constructor]|constructor; constructor].
Qed.

Lemma eqg_eval_ext3 : forall σ M1 M2 N ρ ρ1 m1 m2 n, eval_sub σ ρ ρ1 -> eval_exp M1 ρ m1 -> eval_exp M2 ρ m2 -> eval_exp N ρ n ->
  eval_sub (EXT (EXT (EXT σ M1) M2) N) ρ (extend_env (extend_env (extend_env ρ1 m1) m2) n).
Proof.
  intros. econstructor; [econstructor; [econstructor; eauto|eauto]|eauto].
Qed.

Lemma eqg_env_A : forall Γ A i ρ ρ' k IR IP IEl a a'' x x',
  sem_eq Γ A A (TY i) -> env_rel Γ ρ ρ' -> eval_exp A ρ a -> per k IR IP IEl a a'' -> IR x x' ->
  env_rel (A :: Γ) (extend_env ρ x) (extend_env ρ' x').
Proof.
  intros * HA Hρ Ea Hp Hx.
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ) as (R & P & El & a0 & a0' & Ea0 & Ea0' & Hp0).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp Hp0) as (E & _).
  eapply env_rel_ext; [exact Hρ|exact Ea|exact Ea0'|exact Hp0|]. apply (proj1 (E _ _)); exact Hx.
Qed.

Lemma eqg_env_motive : forall Γ A i ρ ρ' k IR IP IEl a a'' x x' y y' e e',
  sem_eq Γ A A (TY i) -> env_rel Γ ρ ρ' -> eval_exp A ρ a -> per k IR IP IEl a a'' ->
  IR x x' -> IR y y' -> per_eq IR x y e e' ->
  env_rel (eq_motive_ctx A Γ) (extend_env (extend_env (extend_env ρ x) y) e) (extend_env (extend_env (extend_env ρ' x') y') e').
Proof.
  intros * HA Hρ Ea Hp Hx Hy He.
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ) as (R & P & El & a0 & a0' & Ea0 & Ea0' & Hp0).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp Hp0) as (E & _).
  assert (Hx0 : R x x') by (apply (proj1 (E _ _)); exact Hx).
  assert (Hy0 : R y y') by (apply (proj1 (E _ _)); exact Hy).
  assert (H1 : env_rel (A :: Γ) (extend_env ρ x) (extend_env ρ' x')) by (eapply env_rel_ext; eauto).
  assert (H2 : env_rel (a_sub A a_weaken :: A :: Γ) (extend_env (extend_env ρ x) y) (extend_env (extend_env ρ' x') y')).
  { eapply env_rel_ext with (a := a) (a' := a0'); [exact H1| | |exact Hp0|exact Hy0].
    - eapply eval_exp_sub; [constructor|exact Ea].
    - eapply eval_exp_sub; [constructor|exact Ea0']. }
  unfold eq_motive_ctx.
  eapply env_rel_ext with (a := d_eq a x y) (a' := d_eq a0' x' y'); [exact H2| | |eapply eqg_mk_eq; [exact Hp0|exact Hx0|exact Hy0]|].
  - econstructor; [eapply eval_exp_sub; [econstructor; constructor|exact Ea]|constructor|constructor].
  - econstructor; [eapply eval_exp_sub; [econstructor; constructor|exact Ea0']|constructor|constructor].
  - apply (proj1 (per_eq_iff _ _ _ _ E _ _)); exact He.
Qed.

Lemma eqg_motive_typ : forall Γ A B B' i j ρ ρ' k IR IP IEl a a'' x x' y y' e e',
  sem_eq Γ A A (TY i) -> sem_eq (eq_motive_ctx A Γ) B B' (TY j) -> env_rel Γ ρ ρ' -> eval_exp A ρ a -> per k IR IP IEl a a'' ->
  IR x x' -> IR y y' -> per_eq IR x y e e' ->
  typ_at j B (extend_env (extend_env (extend_env ρ x) y) e) B' (extend_env (extend_env (extend_env ρ' x') y') e').
Proof.
  intros * HA HB Hρ Ea Hp Hx Hy He.
  apply (proj1 (sem_typ_iff _ _ _ _) HB). eapply eqg_env_motive; eauto.
Qed.

Lemma eqg_branch : forall Γ A B BR BR' i ρ ρ' k IR IP IEl a a'' x x',
  sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) BR BR' (SUB B (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0)))) ->
  env_rel Γ ρ ρ' -> eval_exp A ρ a -> per k IR IP IEl a a'' -> IR x x' ->
  exists r r', eval_exp BR (extend_env ρ x) r /\ eval_exp BR' (extend_env ρ' x') r' /\
    rel_at B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) B (extend_env (extend_env (extend_env ρ' x') x') (d_refl x')) r r'.
Proof.
  intros * HA HBR Hρ Ea Hp Hx.
  destruct (HBR _ _ (eqg_env_A _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hρ Ea Hp Hx)) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [exact Er|split; [exact Er'|]].
  apply (proj1 (eqg_rel_at_sub_l _ _ _ _ _ _ _ _ (eqg_eval_brsub A ρ x))) in Hr.
  apply (proj1 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (eqg_eval_brsub A ρ' x'))) in Hr.
  exact Hr.
Qed.

Lemma eqg_eqrec_sem : forall i IR IP IEl a a' m1 m1' m2 m2' ρ ρ' B B' BR BR' j,
  per i IR IP IEl a a' -> IR m1 m1' -> IR m2 m2' ->
  (forall x x' y y' e e', IR x x' -> IR y y' -> per_eq IR x y e e' ->
     typ_at j B (extend_env (extend_env (extend_env ρ x) y) e) B' (extend_env (extend_env (extend_env ρ' x') y') e')) ->
  (forall x x', IR x x' -> exists r r', eval_exp BR (extend_env ρ x) r /\ eval_exp BR' (extend_env ρ' x') r' /\
     rel_at B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) B' (extend_env (extend_env (extend_env ρ' x') x') (d_refl x')) r r') ->
  forall n n', per_eq IR m1 m2 n n' ->
  exists r r', eval_eqrec a B BR m1 m2 n ρ r /\ eval_eqrec a' B' BR' m1' m2' n' ρ' r' /\
     rel_at B (extend_env (extend_env (extend_env ρ m1) m2) n) B' (extend_env (extend_env (extend_env ρ' m1') m2') n') r r'.
Proof.
  intros * Hp H1 H2 Hmot Hbr n n' Hn.
  destruct Hn as [k k' Hk1 Hk2 Hkk | c0 c0' c c' Hc].
  - destruct (Hbr _ _ Hkk) as (r & r' & Er & Er' & Hr).
    exists r, r'. split; [constructor; exact Er|split; [constructor; exact Er'|]].
    assert (Hk1' : IR m1 k') by (eapply per_R_trans; [exact Hp|exact Hk1|exact Hkk]).
    assert (Hk2' : IR m2 k') by (eapply per_R_trans; [exact Hp|exact Hk2|exact Hkk]).
    assert (Hrefl : per_eq IR m1 m2 (d_refl k) (d_refl k')) by (constructor; assumption).
    eapply rel_at_l; [eapply rel_at_r; [exact Hr|]|].
    + apply Hmot; assumption.
    + apply Hmot; assumption.
  - assert (Hn : per_eq IR m1 m2 (d_neut c0 c) (d_neut c0' c')) by (apply pe_neut; exact Hc).
    destruct (Hmot _ _ _ _ _ _ H1 H2 Hn) as (R & P & El & b & b' & Eb & Eb' & Hpb).
    exists (d_neut b (d_eqrec ρ a B BR m1 m2 c)), (d_neut b' (d_eqrec ρ' a' B' BR' m1' m2' c')).
    split; [econstructor; exact Eb|split; [econstructor; exact Eb'|]].
    exists j, R, P, El, b, b'. split; [exact Eb|split; [exact Eb'|split; [exact Hpb|]]].
    destruct (per_real _ _ _ _ _ _ Hpb) as (_ & Hbot & _).
    apply Hbot.
    destruct (per_real _ _ _ _ _ _ Hp) as (HtA & HbA & HmA).
    intros s.
    destruct (HtA s) as (Aq & RA & RA').
    destruct (HmA _ _ H1 s) as (M1q & RM1 & RM1').
    destruct (HmA _ _ H2 s) as (M2q & RM2 & RM2').
    assert (Hx : IR (d_neut a (d_var s)) (d_neut a' (d_var s))) by (apply HbA; apply per_bot_var).
    assert (Hy : IR (d_neut a (d_var (S s))) (d_neut a' (d_var (S s)))) by (apply HbA; apply per_bot_var).
    assert (He : per_eq IR (d_neut a (d_var s)) (d_neut a (d_var (S s)))
                   (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s))))
                   (d_neut (d_eq a' (d_neut a' (d_var s)) (d_neut a' (d_var (S s)))) (d_var (S (S s)))))
      by (apply pe_neut; apply per_bot_var).
    destruct (Hmot _ _ _ _ _ _ Hx Hy He) as (R2 & P2 & El2 & b2 & b2' & Eb2 & Eb2' & Hpb2).
    destruct (per_real _ _ _ _ _ _ Hpb2) as (Htb2 & _ & _).
    destruct (Htb2 (S (S (S s)))) as (Bq & RB & RB').
    destruct (Hbr _ _ Hx) as (r & r' & Er & Er' & Hr).
    destruct Hr as (k3 & R3 & P3 & El3 & b3 & b3' & Eb3 & Eb3' & Hpb3 & Hr3).
    destruct (per_real _ _ _ _ _ _ Hpb3) as (_ & _ & Hm3).
    destruct (Hm3 _ _ Hr3 (S s)) as (BRq & RBR & RBR').
    destruct (Hc s) as (Nq & RN & RN').
    eexists; split; econstructor; eassumption.
Qed.

Lemma eqg_eq_typ_env : forall Γ A A' M M' N N' i ρ ρ', sem_eq Γ A A' (TY i) -> sem_eq Γ M M' A -> sem_eq Γ N N' A -> env_rel Γ ρ ρ' ->
  exists a a' m m' n n' R P El, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ eval_exp M ρ m /\ eval_exp M' ρ' m' /\
    eval_exp N ρ n /\ eval_exp N' ρ' n' /\ per i R P El (d_eq a m n) (d_eq a' m' n').
Proof.
  intros * HA HM HN Hρ.
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ) as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  assert (Hmm : IR m m') by (eapply rel_at_get; [exact Hm|exact Ea|exact Hp]).
  assert (Hnn : IR n n') by (eapply rel_at_get; [exact Hn|exact Ea|exact Hp]).
  exists a, a', m, m', n, n'. do 3 eexists.
  repeat (split; [eassumption|]). eapply eqg_mk_eq; eauto.
Qed.

Lemma eqg_refl_env : forall Γ A M M' i ρ ρ', sem_eq Γ A A (TY i) -> sem_eq Γ M M' A -> env_rel Γ ρ ρ' ->
  exists a a0 m m' m0 R P El, eval_exp A ρ a /\ eval_exp A ρ' a0 /\ eval_exp M ρ m /\ eval_exp M' ρ' m' /\ eval_exp M ρ' m0 /\
    per i R P El (d_eq a m m) (d_eq a0 m0 m0) /\ R (d_refl m) (d_refl m').
Proof.
  intros * HA HM Hρ.
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ) as (IR & IP & IEl & a & a0 & Ea & Ea0 & Hp).
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (eqg_sem_refl _ _ _ _ HM _ _ Hρ) as (m1 & m0 & Em1 & Em0 & Hm0).
  assert (m1 = m) by (eapply eval_exp_det; eauto). subst m1.
  assert (Hmm : IR m m') by (eapply rel_at_get; [exact Hm|exact Ea|exact Hp]).
  assert (Hmm0 : IR m m0) by (eapply rel_at_get; [exact Hm0|exact Ea|exact Hp]).
  assert (Hmr : IR m m) by (eapply per_R_refl_l; [exact Hp|exact Hmm]).
  exists a, a0, m, m', m0, (per_eq IR m m), (eq_P IP a m m), (eq_El (per_eq IR m m) IP IEl a m m).
  repeat (split; [eassumption|]). split.
  - eapply eqg_mk_eq; eauto.
  - constructor; assumption.
Qed.

(* ===================== main lemmas ===================== *)

Lemma s_eq : forall Γ A M N i, sem_eq Γ A A (TY i) -> sem_eq Γ M M A -> sem_eq Γ N N A -> sem_eq Γ (a_eq A M N) (a_eq A M N) (TY i).
Proof.
  intros * HA HM HN. apply (proj2 (sem_typ_iff _ _ _ _)). intros ρ ρ' Hρ.
  destruct (eqg_eq_typ_env _ _ _ _ _ _ _ _ _ _ HA HM HN Hρ) as (a & a' & m & m' & n & n' & R & P & El & Ea & Ea' & Em & Em' & En & En' & Hp).
  exists R, P, El, (d_eq a m n), (d_eq a' m' n'). split; [econstructor; eauto|split; [econstructor; eauto|exact Hp]].
Qed.

Lemma s_eq_eq_cong : forall Γ A A' M M' N N' i, sem_eq Γ A A' (TY i) -> sem_eq Γ M M' A -> sem_eq Γ N N' A ->
  sem_eq Γ (a_eq A M N) (a_eq A' M' N') (TY i).
Proof.
  intros * HA HM HN. apply (proj2 (sem_typ_iff _ _ _ _)). intros ρ ρ' Hρ.
  destruct (eqg_eq_typ_env _ _ _ _ _ _ _ _ _ _ HA HM HN Hρ) as (a & a' & m & m' & n & n' & R & P & El & Ea & Ea' & Em & Em' & En & En' & Hp).
  exists R, P, El, (d_eq a m n), (d_eq a' m' n'). split; [econstructor; eauto|split; [econstructor; eauto|exact Hp]].
Qed.

Lemma s_eq_eq_sub : forall Γ Δ σ A M N i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Δ M M A -> sem_eq Δ N N A ->
  sem_eq Γ (SUB (a_eq A M N) σ) (a_eq (SUB A σ) (SUB M σ) (SUB N σ)) (TY i).
Proof.
  intros * Hσ HA HM HN. apply (proj2 (sem_typ_iff _ _ _ _)). intros ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  destruct (eqg_eq_typ_env _ _ _ _ _ _ _ _ _ _ HA HM HN Hρ1) as (a & a' & m & m' & n & n' & R & P & El & Ea & Ea' & Em & Em' & En & En' & Hp).
  exists R, P, El, (d_eq a m n), (d_eq a' m' n'). split; [|split; [|exact Hp]].
  - eapply eval_exp_sub; [exact Es|econstructor; eauto].
  - econstructor; eapply eval_exp_sub; eauto.
Qed.

Lemma s_refl : forall Γ A M i, sem_eq Γ A A (TY i) -> sem_eq Γ M M A -> sem_eq Γ (a_refl A M) (a_refl A M) (a_eq A M M).
Proof.
  intros * HA HM ρ ρ' Hρ.
  destruct (eqg_refl_env _ _ _ _ _ _ _ HA HM Hρ) as (a & a0 & m & m' & m0 & R & P & El & Ea & Ea0 & Em & Em' & Em0 & Hp & Hr).
  assert (m0 = m') by (eapply eval_exp_det; eauto). subst m0.
  exists (d_refl m), (d_refl m'). split; [econstructor; eauto|split; [econstructor; eauto|]].
  exists i, R, P, El, (d_eq a m m), (d_eq a0 m' m'). split; [econstructor; eauto|split; [econstructor; eauto|split; [exact Hp|exact Hr]]].
Qed.

Lemma s_eq_refl_cong : forall Γ A A' M M' i, sem_eq Γ A A' (TY i) -> sem_eq Γ M M' A -> sem_eq Γ (a_refl A M) (a_refl A' M') (a_eq A M M).
Proof.
  intros * HAA' HM ρ ρ' Hρ.
  pose proof (eqg_sem_refl _ _ _ _ HAA') as HA.
  destruct (eqg_refl_env _ _ _ _ _ _ _ HA HM Hρ) as (a & a0 & m & m' & m0 & R & P & El & Ea & Ea0 & Em & Em' & Em0 & Hp & Hr).
  exists (d_refl m), (d_refl m'). split; [econstructor; eauto|split; [econstructor; eauto|]].
  exists i, R, P, El, (d_eq a m m), (d_eq a0 m0 m0). split; [econstructor; eauto|split; [econstructor; eauto|split; [exact Hp|exact Hr]]].
Qed.

Lemma s_eq_refl_sub : forall Γ Δ σ A M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Δ M M A ->
  sem_eq Γ (SUB (a_refl A M) σ) (a_refl (SUB A σ) (SUB M σ)) (SUB (a_eq A M M) σ).
Proof.
  intros * Hσ HA HM ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  destruct (eqg_refl_env _ _ _ _ _ _ _ HA HM Hρ1) as (a & a0 & m & m' & m0 & R & P & El & Ea & Ea0 & Em & Em' & Em0 & Hp & Hr).
  assert (m0 = m') by (eapply eval_exp_det; eauto). subst m0.
  exists (d_refl m), (d_refl m'). split; [eapply eval_exp_sub; [exact Es|econstructor; eauto]|split; [econstructor; eapply eval_exp_sub; eauto|]].
  apply (proj2 (eqg_rel_at_sub_l _ _ _ _ _ _ _ _ Es)).
  apply (proj2 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ Es')).
  exists i, R, P, El, (d_eq a m m), (d_eq a0 m' m'). split; [econstructor; eauto|split; [econstructor; eauto|split; [exact Hp|exact Hr]]].
Qed.

Lemma s_eq_eqrec_cong : forall Γ A A' M1 M1' M2 M2' B B' BR BR' N N' i j, sem_eq Γ A A (TY i) -> sem_eq Γ M1 M1 A -> sem_eq Γ M2 M2 A ->
  sem_eq Γ A A' (TY i) -> sem_eq Γ M1 M1' A -> sem_eq Γ M2 M2' A ->
  sem_eq (eq_motive_ctx A Γ) B B' (TY j) ->
  sem_eq (A :: Γ) BR BR' (SUB B (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0)))) ->
  sem_eq Γ N N' (a_eq A M1 M2) ->
  sem_eq Γ (a_eqrec A B BR M1 M2 N) (a_eqrec A' B' BR' M1' M2' N') (SUB B (EXT (EXT (EXT a_id M1) M2) N)).
Proof.
  intros * HA HM1 HM2 HAA' HM1' HM2' HB HBR HN ρ ρ' Hρ.
  pose proof (eqg_sem_refl _ _ _ _ HB) as HBB.
  pose proof (eqg_sem_refl _ _ _ _ HN) as HNN.
  destruct (proj1 (sem_typ_iff _ _ _ _) HAA' _ _ Hρ) as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (HM1' _ _ Hρ) as (m1 & m1' & Em1 & Em1' & Hm1).
  destruct (HM2' _ _ Hρ) as (m2 & m2' & Em2 & Em2' & Hm2).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  destruct (HM1 _ _ Hρ) as (m1x & m10 & Em1x & Em10 & Hm10).
  destruct (HM2 _ _ Hρ) as (m2x & m20 & Em2x & Em20 & Hm20).
  destruct (HNN _ _ Hρ) as (nx & n0 & Enx & En0 & Hn0).
  assert (m1x = m1) by (eapply eval_exp_det; eauto). subst m1x.
  assert (m2x = m2) by (eapply eval_exp_det; eauto). subst m2x.
  assert (nx = n) by (eapply eval_exp_det; eauto). subst nx.
  assert (H1 : IR m1 m1') by (eapply rel_at_get; [exact Hm1|exact Ea|exact Hp]).
  assert (H2 : IR m2 m2') by (eapply rel_at_get; [exact Hm2|exact Ea|exact Hp]).
  assert (H10 : IR m1 m10) by (eapply rel_at_get; [exact Hm10|exact Ea|exact Hp]).
  assert (H20 : IR m2 m20) by (eapply rel_at_get; [exact Hm20|exact Ea|exact Hp]).
  assert (Eeq : eval_exp (a_eq A M1 M2) ρ (d_eq a m1 m2)) by (econstructor; eauto).
  assert (Hn' : per_eq IR m1 m2 n n')
    by (eapply rel_at_get; [exact Hn|exact Eeq|eapply eqg_mk_eq; [exact Hp|exact H1|exact H2]]).
  assert (Hn0' : per_eq IR m1 m2 n n0)
    by (eapply rel_at_get; [exact Hn0|exact Eeq|eapply eqg_mk_eq; [exact Hp|exact H1|exact H2]]).
  assert (Hmot : forall x x' y y' e e', IR x x' -> IR y y' -> per_eq IR x y e e' ->
     typ_at j B (extend_env (extend_env (extend_env ρ x) y) e) B' (extend_env (extend_env (extend_env ρ' x') y') e')).
  { intros * Hx Hy He. eapply eqg_motive_typ; [exact HA|exact HB|exact Hρ|exact Ea|exact Hp|exact Hx|exact Hy|exact He]. }
  assert (Hbr : forall x x', IR x x' -> exists r r', eval_exp BR (extend_env ρ x) r /\ eval_exp BR' (extend_env ρ' x') r' /\
     rel_at B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) B' (extend_env (extend_env (extend_env ρ' x') x') (d_refl x')) r r').
  { intros x x' Hx.
    destruct (eqg_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HBR Hρ Ea Hp Hx) as (r & r' & Er & Er' & Hr).
    exists r, r'. split; [exact Er|split; [exact Er'|]].
    assert (Hxx : IR x x) by (eapply per_R_refl_l; [exact Hp|exact Hx]).
    eapply rel_at_l; [exact Hr|]. apply Hmot; [exact Hx|exact Hx|constructor; assumption]. }
  destruct (eqg_eqrec_sem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp H1 H2 Hmot Hbr _ _ Hn') as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [econstructor; eauto|split; [econstructor; eauto|]].
  apply (proj2 (eqg_rel_at_sub_l _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ (eval_sub_id ρ) Em1 Em2 En))).
  apply (proj2 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ (eval_sub_id ρ') Em10 Em20 En0))).
  eapply rel_at_l; [exact Hr|].
  eapply eqg_motive_typ; [exact HA|exact HBB|exact Hρ|exact Ea|exact Hp|exact H10|exact H20|exact Hn0'].
Qed.

Lemma s_eqrec : forall Γ A M1 M2 B BR N i j, sem_eq Γ A A (TY i) -> sem_eq Γ M1 M1 A -> sem_eq Γ M2 M2 A ->
  sem_eq (eq_motive_ctx A Γ) B B (TY j) ->
  sem_eq (A :: Γ) BR BR (SUB B (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0)))) ->
  sem_eq Γ N N (a_eq A M1 M2) ->
  sem_eq Γ (a_eqrec A B BR M1 M2 N) (a_eqrec A B BR M1 M2 N) (SUB B (EXT (EXT (EXT a_id M1) M2) N)).
Proof.
  intros * HA HM1 HM2 HB HBR HN.
  eapply s_eq_eqrec_cong; [exact HA|exact HM1|exact HM2|exact HA|exact HM1|exact HM2|exact HB|exact HBR|exact HN].
Qed.

Lemma s_eq_eqrec_beta : forall Γ A M B BR i j, sem_eq Γ A A (TY i) -> sem_eq Γ M M A ->
  sem_eq (eq_motive_ctx A Γ) B B (TY j) ->
  sem_eq (A :: Γ) BR BR (SUB B (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0)))) ->
  sem_eq Γ (a_eqrec A B BR M M (a_refl A M)) (SUB BR (EXT a_id M)) (SUB B (EXT (EXT (EXT a_id M) M) (a_refl A M))).
Proof.
  intros * HA HM HB HBR ρ ρ' Hρ.
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ) as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  assert (Hmm : IR m m') by (eapply rel_at_get; [exact Hm|exact Ea|exact Hp]).
  destruct (eqg_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HBR Hρ Ea Hp Hmm) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [|split].
  - econstructor; [exact Ea|exact Em|exact Em|econstructor; exact Em|constructor; exact Er].
  - eapply eval_exp_sub; [econstructor; [constructor|exact Em']|exact Er'].
  - assert (Erm : eval_exp (a_refl A M) ρ (d_refl m)) by (constructor; exact Em).
    assert (Erm' : eval_exp (a_refl A M) ρ' (d_refl m')) by (constructor; exact Em').
    apply (proj2 (eqg_rel_at_sub_l _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ (eval_sub_id ρ) Em Em Erm))).
    apply (proj2 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ (eval_sub_id ρ') Em' Em' Erm'))).
    exact Hr.
Qed.

Lemma s_eq_eqrec_sub : forall Γ Δ σ A M1 M2 B BR N i j, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Δ M1 M1 A -> sem_eq Δ M2 M2 A ->
  sem_eq (eq_motive_ctx A Δ) B B (TY j) ->
  sem_eq (A :: Δ) BR BR (SUB B (EXT (EXT a_id (a_var 0)) (a_refl (SUB A WK) (a_var 0)))) ->
  sem_eq Δ N N (a_eq A M1 M2) ->
  sem_eq Γ (SUB (a_eqrec A B BR M1 M2 N) σ)
    (a_eqrec (SUB A σ) (SUB B (Syntax.q (Syntax.q (Syntax.q σ)))) (SUB BR (Syntax.q σ)) (SUB M1 σ) (SUB M2 σ) (SUB N σ))
    (SUB B (EXT (EXT (EXT σ (SUB M1 σ)) (SUB M2 σ)) (SUB N σ))).
Proof.
  intros * Hσ HA HM1 HM2 HB HBR HN ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & Es & Es' & Hρ1).
  destruct (proj1 (sem_typ_iff _ _ _ _) HA _ _ Hρ1) as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (HM1 _ _ Hρ1) as (m1 & m1' & Em1 & Em1' & Hm1).
  destruct (HM2 _ _ Hρ1) as (m2 & m2' & Em2 & Em2' & Hm2).
  destruct (HN _ _ Hρ1) as (n & n' & En & En' & Hn).
  assert (H1 : IR m1 m1') by (eapply rel_at_get; [exact Hm1|exact Ea|exact Hp]).
  assert (H2 : IR m2 m2') by (eapply rel_at_get; [exact Hm2|exact Ea|exact Hp]).
  assert (Eeq : eval_exp (a_eq A M1 M2) ρ1 (d_eq a m1 m2)) by (econstructor; eauto).
  assert (Hn' : per_eq IR m1 m2 n n')
    by (eapply rel_at_get; [exact Hn|exact Eeq|eapply eqg_mk_eq; [exact Hp|exact H1|exact H2]]).
  assert (Eq3 : forall x y e, eval_sub (Syntax.q (Syntax.q (Syntax.q σ))) (extend_env (extend_env (extend_env ρ' x) y) e)
                                (extend_env (extend_env (extend_env ρ1' x) y) e))
    by (intros; apply eqg_eval_q; apply eqg_eval_q; apply eqg_eval_q; exact Es').
  assert (HmotB : forall x x' y y' e e', IR x x' -> IR y y' -> per_eq IR x y e e' ->
     typ_at j B (extend_env (extend_env (extend_env ρ1 x) y) e) B (extend_env (extend_env (extend_env ρ1' x') y') e')).
  { intros * Hx Hy He. eapply eqg_motive_typ; [exact HA|exact HB|exact Hρ1|exact Ea|exact Hp|exact Hx|exact Hy|exact He]. }
  assert (Hmot : forall x x' y y' e e', IR x x' -> IR y y' -> per_eq IR x y e e' ->
     typ_at j B (extend_env (extend_env (extend_env ρ1 x) y) e)
       (SUB B (Syntax.q (Syntax.q (Syntax.q σ)))) (extend_env (extend_env (extend_env ρ' x') y') e')).
  { intros * Hx Hy He. apply (proj2 (eqg_typ_at_sub_r _ _ _ _ _ _ _ (Eq3 x' y' e'))). apply HmotB; assumption. }
  assert (Hbr : forall x x', IR x x' -> exists r r', eval_exp BR (extend_env ρ1 x) r /\
     eval_exp (SUB BR (Syntax.q σ)) (extend_env ρ' x') r' /\
     rel_at B (extend_env (extend_env (extend_env ρ1 x) x) (d_refl x))
       (SUB B (Syntax.q (Syntax.q (Syntax.q σ)))) (extend_env (extend_env (extend_env ρ' x') x') (d_refl x')) r r').
  { intros x x' Hx.
    destruct (eqg_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HBR Hρ1 Ea Hp Hx) as (r & r' & Er & Er' & Hr).
    exists r, r'. split; [exact Er|split; [eapply eval_exp_sub; [apply eqg_eval_q; exact Es'|exact Er']|]].
    assert (Hxx : IR x x) by (eapply per_R_refl_l; [exact Hp|exact Hx]).
    apply (proj2 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (Eq3 x' x' (d_refl x')))).
    eapply rel_at_l; [exact Hr|]. apply HmotB; [exact Hx|exact Hx|constructor; assumption]. }
  destruct (eqg_eqrec_sem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp H1 H2 Hmot Hbr _ _ Hn') as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [|split].
  - eapply eval_exp_sub; [exact Es|econstructor; eauto].
  - econstructor; [eapply eval_exp_sub; eauto|eapply eval_exp_sub; eauto|eapply eval_exp_sub; eauto|eapply eval_exp_sub; eauto|exact Er'].
  - assert (Em1s : eval_exp (SUB M1 σ) ρ m1) by (eapply eval_exp_sub; eauto).
    assert (Em2s : eval_exp (SUB M2 σ) ρ m2) by (eapply eval_exp_sub; eauto).
    assert (Ens : eval_exp (SUB N σ) ρ n) by (eapply eval_exp_sub; eauto).
    assert (Em1s' : eval_exp (SUB M1 σ) ρ' m1') by (eapply eval_exp_sub; eauto).
    assert (Em2s' : eval_exp (SUB M2 σ) ρ' m2') by (eapply eval_exp_sub; eauto).
    assert (Ens' : eval_exp (SUB N σ) ρ' n') by (eapply eval_exp_sub; eauto).
    apply (proj2 (eqg_rel_at_sub_l _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ Es Em1s Em2s Ens))).
    apply (proj2 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (eqg_eval_ext3 _ _ _ _ _ _ _ _ _ Es' Em1s' Em2s' Ens'))).
    apply (proj1 (eqg_rel_at_sub_r _ _ _ _ _ _ _ _ (Eq3 m1' m2' n'))). exact Hr.
Qed.

(* ===================== PFT_pisig ===================== *)


(* ===================================================================== *)
(*  Helpers for the Pi / Sigma cases (all names prefixed with pisig_)   *)
(* ===================================================================== *)

(* ---------- evaluation inversions ---------- *)
Lemma pisig_inv_sub : forall M σ ρ m, eval_exp (a_sub M σ) ρ m -> exists ρ1, eval_sub σ ρ ρ1 /\ eval_exp M ρ1 m.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_ext : forall σ N ρ ρ1, eval_sub (a_extend σ N) ρ ρ1 -> exists ρσ n, eval_sub σ ρ ρσ /\ eval_exp N ρ n /\ ρ1 = extend_env ρσ n.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_id : forall ρ ρ1, eval_sub a_id ρ ρ1 -> ρ1 = ρ.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_pi : forall A B ρ p, eval_exp (a_pi A B) ρ p -> exists a, eval_exp A ρ a /\ p = d_pi a ρ B.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_sigma : forall A B ρ p, eval_exp (a_sigma A B) ρ p -> exists a, eval_exp A ρ a /\ p = d_sigma a ρ B.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_app : forall M N ρ r, eval_exp (a_app M N) ρ r -> exists m n, eval_exp M ρ m /\ eval_exp N ρ n /\ eval_app m n r.
Proof. intros * H; inversion H; subst; eauto 6. Qed.
Lemma pisig_inv_pair : forall M A N B ρ p, eval_exp (a_pair M A N B) ρ p -> exists m n, eval_exp M ρ m /\ eval_exp N ρ n /\ p = d_pair m n.
Proof. intros * H; inversion H; subst; eauto 6. Qed.
Lemma pisig_inv_fst : forall M ρ r, eval_exp (a_fst M) ρ r -> exists m, eval_exp M ρ m /\ eval_fst m r.
Proof. intros * H; inversion H; subst; eauto. Qed.
Lemma pisig_inv_snd : forall M ρ r, eval_exp (a_snd M) ρ r -> exists m, eval_exp M ρ m /\ eval_snd m r.
Proof. intros * H; inversion H; subst; eauto. Qed.

(* ---------- evaluation of substitutions ---------- *)
Lemma pisig_e_sub : forall σ ρ ρσ M m, eval_sub σ ρ ρσ -> eval_exp M ρσ m -> eval_exp (a_sub M σ) ρ m.
Proof. intros; econstructor; eauto. Qed.
Lemma pisig_e_sub_inv : forall σ ρ ρσ M m, eval_sub σ ρ ρσ -> eval_exp (a_sub M σ) ρ m -> eval_exp M ρσ m.
Proof.
  intros * Hs H. apply pisig_inv_sub in H as (ρ1 & Hs1 & H).
  rewrite (eval_sub_det _ _ _ _ Hs Hs1). exact H.
Qed.
Lemma pisig_e_ext : forall σ ρ ρσ N n B b, eval_sub σ ρ ρσ -> eval_exp N ρ n -> eval_exp B (extend_env ρσ n) b ->
  eval_exp (a_sub B (a_extend σ N)) ρ b.
Proof. intros; econstructor; [econstructor; eauto|auto]. Qed.
Lemma pisig_e_ext_inv : forall σ ρ ρσ N n B b, eval_sub σ ρ ρσ -> eval_exp N ρ n -> eval_exp (a_sub B (a_extend σ N)) ρ b ->
  eval_exp B (extend_env ρσ n) b.
Proof. intros * Hs Hn H. apply (pisig_e_sub_inv (a_extend σ N) ρ); [econstructor; eauto|exact H]. Qed.
Lemma pisig_e_ext_id : forall ρ N n B b, eval_exp N ρ n -> eval_exp B (extend_env ρ n) b -> eval_exp (a_sub B (a_extend a_id N)) ρ b.
Proof. intros; eapply pisig_e_ext; [constructor|eauto|eauto]. Qed.
Lemma pisig_e_ext_id_inv : forall ρ N n B b, eval_exp N ρ n -> eval_exp (a_sub B (a_extend a_id N)) ρ b -> eval_exp B (extend_env ρ n) b.
Proof. intros; eapply pisig_e_ext_inv; [constructor|eauto|eauto]. Qed.
Lemma pisig_e_ext_gen_inv : forall σ ρ N B b, eval_exp (a_sub B (a_extend σ N)) ρ b ->
  exists ρσ n, eval_sub σ ρ ρσ /\ eval_exp N ρ n /\ eval_exp B (extend_env ρσ n) b.
Proof.
  intros * H. apply pisig_inv_sub in H as (ρ1 & Hs & H). apply pisig_inv_ext in Hs as (ρσ & n & Hs & Hn & ->). eauto.
Qed.
Lemma pisig_e_q_sub : forall σ ρ ρσ c, eval_sub σ ρ ρσ -> eval_sub (Syntax.q σ) (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros. unfold Syntax.q. eapply eval_sub_extend.
  - eapply eval_sub_compose; [apply eval_sub_weaken|exact H].
  - change c with (extend_env ρ c 0) at 2. apply eval_exp_var.
Qed.
Lemma pisig_e_q : forall σ ρ ρσ c B b, eval_sub σ ρ ρσ -> eval_exp B (extend_env ρσ c) b ->
  eval_exp (a_sub B (Syntax.q σ)) (extend_env ρ c) b.
Proof. intros; econstructor; [apply pisig_e_q_sub; eauto|auto]. Qed.
Lemma pisig_e_q_inv : forall σ ρ ρσ c B b, eval_sub σ ρ ρσ -> eval_exp (a_sub B (Syntax.q σ)) (extend_env ρ c) b ->
  eval_exp B (extend_env ρσ c) b.
Proof. intros * Hs H. apply (pisig_e_sub_inv (Syntax.q σ) (extend_env ρ c)); [apply pisig_e_q_sub; exact Hs|exact H]. Qed.

(* ---------- transport of rel_at / typ_at along evaluation ---------- *)
Lemma pisig_rel_conv : forall A ρ A' ρ' m m' A2 ρ2 A2' ρ2', rel_at A ρ A' ρ' m m' ->
  (forall a, eval_exp A ρ a -> eval_exp A2 ρ2 a) -> (forall a, eval_exp A' ρ' a -> eval_exp A2' ρ2' a) ->
  rel_at A2 ρ2 A2' ρ2' m m'.
Proof.
  intros * H H1 H2. destruct H as (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  exists i, R, P, El, a, a'. split; [auto|split; [auto|split; [exact Hp|exact Hr]]].
Qed.
Lemma pisig_typ_conv : forall i A ρ A' ρ' A2 ρ2 A2' ρ2', typ_at i A ρ A' ρ' ->
  (forall a, eval_exp A ρ a -> eval_exp A2 ρ2 a) -> (forall a, eval_exp A' ρ' a -> eval_exp A2' ρ2' a) ->
  typ_at i A2 ρ2 A2' ρ2'.
Proof.
  intros * H H1 H2. destruct H as (R & P & El & a & a' & Ea & Ea' & Hp).
  exists R, P, El, a, a'. split; [auto|split; [auto|exact Hp]].
Qed.

(* ---------- semantic-judgement level helpers ---------- *)
Lemma pisig_typ : forall Γ A A' i ρ ρ', sem_eq Γ A A' (TY i) -> env_rel Γ ρ ρ' -> typ_at i A ρ A' ρ'.
Proof. intros * H Hρ. exact (proj1 (sem_typ_iff Γ A A' i) H ρ ρ' Hρ). Qed.

Lemma pisig_sem_cumu : forall Γ A A' i j, sem_eq Γ A A' (TY i) -> i <= j -> sem_eq Γ A A' (TY j).
Proof. intros * H Hij. apply sem_typ_iff. intros ρ ρ' Hρ. eapply typ_at_cumu; [eapply pisig_typ; eauto|exact Hij]. Qed.

Lemma pisig_sem_refl_l : forall Γ M M' A, sem_eq Γ M M' A -> sem_eq Γ M M A.
Proof.
  intros * H ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (H _ _ (env_rel_refl' _ _ _ Hρ)) as (m2 & m2' & Em2 & Em2' & Hm2).
  assert (m2' = m') by (eapply eval_exp_det; eauto). subst m2'.
  exists m, m2. split; [exact Em|split; [exact Em2|]].
  eapply rel_at_trans; [exact Hm|apply rel_at_sym; exact Hm2].
Qed.

Lemma pisig_ext : forall Γ A ρ ρ' c c', env_rel Γ ρ ρ' -> rel_at A ρ A ρ' c c' -> env_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof.
  intros * Hρ Hc. destruct Hc as (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr).
  eapply env_rel_ext; eauto.
Qed.

Lemma pisig_fix : forall Γ A i ρ ρ' A' ρ'' c c', sem_eq Γ A A (TY i) -> env_rel Γ ρ ρ' -> rel_at A ρ A' ρ'' c c' -> rel_at A ρ A ρ' c c'.
Proof. intros * HA Hρ Hc. eapply rel_at_l; [exact Hc|eapply pisig_typ; eauto]. Qed.

(* ---------- type formers ---------- *)
Lemma pisig_typ_at_pi : forall i A ρ A' ρ' B B', typ_at i A ρ A' ρ' ->
  (forall c c', rel_at A ρ A' ρ' c c' -> typ_at i B (extend_env ρ c) B' (extend_env ρ' c')) ->
  typ_at i (a_pi A B) ρ (a_pi A' B') ρ'.
Proof.
  intros * HA HB. destruct HA as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (mk_pi i IR IP IEl a a' ρ ρ' B B' Hp) as (R & P & El & Hpi).
  - intros c c' Hc. destruct (HB c c') as (R1 & P1 & El1 & b & b' & Eb & Eb' & Hb).
    + exists i, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hp|exact Hc]]].
    + exists R1, P1, El1, b, b'. split; [exact Eb|split; [exact Eb'|exact Hb]].
  - exists R, P, El, (d_pi a ρ B), (d_pi a' ρ' B'). split; [constructor; exact Ea|split; [constructor; exact Ea'|exact Hpi]].
Qed.

Lemma pisig_typ_at_sigma : forall i A ρ A' ρ' B B', typ_at i A ρ A' ρ' ->
  (forall c c', rel_at A ρ A' ρ' c c' -> typ_at i B (extend_env ρ c) B' (extend_env ρ' c')) ->
  typ_at i (a_sigma A B) ρ (a_sigma A' B') ρ'.
Proof.
  intros * HA HB. destruct HA as (IR & IP & IEl & a & a' & Ea & Ea' & Hp).
  destruct (mk_sigma i IR IP IEl a a' ρ ρ' B B' Hp) as (R & P & El & Hpi).
  - intros c c' Hc. destruct (HB c c') as (R1 & P1 & El1 & b & b' & Eb & Eb' & Hb).
    + exists i, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hp|exact Hc]]].
    + exists R1, P1, El1, b, b'. split; [exact Eb|split; [exact Eb'|exact Hb]].
  - exists R, P, El, (d_sigma a ρ B), (d_sigma a' ρ' B'). split; [constructor; exact Ea|split; [constructor; exact Ea'|exact Hpi]].
Qed.

Lemma pisig_typ_pi_inv : forall i A B A' B' ρ ρ' a a', typ_at i (a_pi A B) ρ (a_pi A' B') ρ' ->
  eval_exp A ρ a -> eval_exp A' ρ' a' -> exists R P El, per i R P El (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros * HT Ea Ea'. destruct HT as (R & P & El & p & p' & Ep & Ep' & Hp).
  apply pisig_inv_pi in Ep as (a0 & Ea0 & ->). apply pisig_inv_pi in Ep' as (a0' & Ea0' & ->).
  assert (a0 = a) by (eapply eval_exp_det; eauto). assert (a0' = a') by (eapply eval_exp_det; eauto). subst.
  eauto.
Qed.

Lemma pisig_typ_sigma_inv : forall i A B A' B' ρ ρ' a a', typ_at i (a_sigma A B) ρ (a_sigma A' B') ρ' ->
  eval_exp A ρ a -> eval_exp A' ρ' a' -> exists R P El, per i R P El (d_sigma a ρ B) (d_sigma a' ρ' B').
Proof.
  intros * HT Ea Ea'. destruct HT as (R & P & El & p & p' & Ep & Ep' & Hp).
  apply pisig_inv_sigma in Ep as (a0 & Ea0 & ->). apply pisig_inv_sigma in Ep' as (a0' & Ea0' & ->).
  assert (a0 = a) by (eapply eval_exp_det; eauto). assert (a0' = a') by (eapply eval_exp_det; eauto). subst.
  eauto.
Qed.

Lemma pisig_typ_pi_cong : forall Γ A A' B B' i ρ ρ', sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) -> sem_eq (A :: Γ) B B' (TY i) ->
  env_rel Γ ρ ρ' -> typ_at i (a_pi A B) ρ (a_pi A' B') ρ'.
Proof.
  intros * HA HAA HB Hρ. apply pisig_typ_at_pi; [eapply pisig_typ; eauto|].
  intros c c' Hc. eapply pisig_typ; [exact HB|]. eapply pisig_ext; [exact Hρ|]. eapply pisig_fix; eauto.
Qed.

Lemma pisig_typ_sigma_cong : forall Γ A A' B B' i ρ ρ', sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) -> sem_eq (A :: Γ) B B' (TY i) ->
  env_rel Γ ρ ρ' -> typ_at i (a_sigma A B) ρ (a_sigma A' B') ρ'.
Proof.
  intros * HA HAA HB Hρ. apply pisig_typ_at_sigma; [eapply pisig_typ; eauto|].
  intros c c' Hc. eapply pisig_typ; [exact HB|]. eapply pisig_ext; [exact Hρ|]. eapply pisig_fix; eauto.
Qed.

(* ---------- elements of Π and Σ types ---------- *)
Lemma pisig_pi_intro : forall i A B A' B' ρ ρ' f f', typ_at i (a_pi A B) ρ (a_pi A' B') ρ' ->
  (forall c c', rel_at A ρ A' ρ' c c' -> exists fc fc', eval_app f c fc /\ eval_app f' c' fc' /\
     rel_at B (extend_env ρ c) B' (extend_env ρ' c') fc fc') ->
  rel_at (a_pi A B) ρ (a_pi A' B') ρ' f f'.
Proof.
  intros * HT HF. destruct HT as (R & P & El & p & p' & Ep & Ep' & Hp).
  apply pisig_inv_pi in Ep as (a & Ea & ->). apply pisig_inv_pi in Ep' as (a' & Ea' & ->).
  pose proof Hp as Hp0.
  apply pc_inv_pi_l in Hp as (a1 & ρ1 & B1 & IR & IP & IEl & OR & OP & OEl & Heq & Hd & Hex & Hcod & HR & _).
  injection Heq as <- <- <-.
  exists i, R, P, El, (d_pi a ρ B), (d_pi a' ρ' B').
  split; [constructor; exact Ea|split; [constructor; exact Ea'|split; [exact Hp0|]]].
  apply HR. intros c c' Hc.
  destruct (HF c c') as (fc & fc' & Ef & Ef' & Hr).
  { exists i, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hd|exact Hc]]]. }
  exists fc, fc'. split; [exact Ef|split; [exact Ef'|]].
  destruct (Hex _ _ Hc) as (b & b' & Eb & Eb').
  eapply rel_at_get; [exact Hr|exact Eb|exact (Hcod _ _ _ _ Hc Eb Eb')].
Qed.

Lemma pisig_pi_elim : forall A B A' B' ρ ρ' f f' c c', rel_at (a_pi A B) ρ (a_pi A' B') ρ' f f' -> rel_at A ρ A' ρ' c c' ->
  exists fc fc', eval_app f c fc /\ eval_app f' c' fc' /\ rel_at B (extend_env ρ c) B' (extend_env ρ' c') fc fc'.
Proof.
  intros * Hf Hc. destruct Hf as (k & R & P & El & p & p' & Ep & Ep' & Hp & Hff).
  apply pisig_inv_pi in Ep as (a & Ea & ->). apply pisig_inv_pi in Ep' as (a' & Ea' & ->).
  apply pc_inv_pi_l in Hp as (a1 & ρ1 & B1 & IR & IP & IEl & OR & OP & OEl & Heq & Hd & Hex & Hcod & HR & _).
  injection Heq as <- <- <-.
  assert (Hc' : IR c c') by (eapply rel_at_get; [exact Hc|exact Ea|exact Hd]).
  apply HR in Hff. destruct (Hff _ _ Hc') as (fc & fc' & Ef & Ef' & Ho).
  destruct (Hex _ _ Hc') as (b & b' & Eb & Eb').
  exists fc, fc'. split; [exact Ef|split; [exact Ef'|]].
  exists k, (OR c c'), (OP c c'), (OEl c c'), b, b'.
  split; [exact Eb|split; [exact Eb'|split; [exact (Hcod _ _ _ _ Hc' Eb Eb')|exact Ho]]].
Qed.

Lemma pisig_sigma_intro : forall i A B A' B' ρ ρ' p p' p1 p1' p2 p2', typ_at i (a_sigma A B) ρ (a_sigma A' B') ρ' ->
  eval_fst p p1 -> eval_fst p' p1' -> rel_at A ρ A' ρ' p1 p1' -> eval_snd p p2 -> eval_snd p' p2' ->
  rel_at B (extend_env ρ p1) B' (extend_env ρ' p1') p2 p2' -> rel_at (a_sigma A B) ρ (a_sigma A' B') ρ' p p'.
Proof.
  intros * HT F F' H1 G G' H2. destruct HT as (R & P & El & s & s' & Es & Es' & Hs).
  apply pisig_inv_sigma in Es as (a & Ea & ->). apply pisig_inv_sigma in Es' as (a' & Ea' & ->).
  pose proof Hs as Hs0.
  apply pc_inv_sigma_l in Hs as (a1 & ρ1 & B1 & IR & IP & IEl & OR & OP & OEl & Heq & Hd & Hex & Hcod & HR & _).
  injection Heq as <- <- <-.
  exists i, R, P, El, (d_sigma a ρ B), (d_sigma a' ρ' B').
  split; [constructor; exact Ea|split; [constructor; exact Ea'|split; [exact Hs0|]]].
  apply HR. assert (Hc : IR p1 p1') by (eapply rel_at_get; [exact H1|exact Ea|exact Hd]).
  destruct (Hex _ _ Hc) as (b & b' & Eb & Eb').
  exists p1, p1', p2, p2'.
  split; [exact F|split; [exact F'|split; [exact Hc|split; [exact G|split; [exact G'|]]]]].
  eapply rel_at_get; [exact H2|exact Eb|exact (Hcod _ _ _ _ Hc Eb Eb')].
Qed.

Lemma pisig_sigma_elim : forall A B A' B' ρ ρ' p p', rel_at (a_sigma A B) ρ (a_sigma A' B') ρ' p p' ->
  exists p1 p1' p2 p2', eval_fst p p1 /\ eval_fst p' p1' /\ rel_at A ρ A' ρ' p1 p1' /\ eval_snd p p2 /\ eval_snd p' p2' /\
    rel_at B (extend_env ρ p1) B' (extend_env ρ' p1') p2 p2'.
Proof.
  intros * Hpp. destruct Hpp as (k & R & P & El & s & s' & Es & Es' & Hs & Hr).
  apply pisig_inv_sigma in Es as (a & Ea & ->). apply pisig_inv_sigma in Es' as (a' & Ea' & ->).
  apply pc_inv_sigma_l in Hs as (a1 & ρ1 & B1 & IR & IP & IEl & OR & OP & OEl & Heq & Hd & Hex & Hcod & HR & _).
  injection Heq as <- <- <-.
  apply HR in Hr as (p1 & p1' & p2 & p2' & F & F' & Hc & G & G' & Ho).
  destruct (Hex _ _ Hc) as (b & b' & Eb & Eb').
  exists p1, p1', p2, p2'. split; [exact F|split; [exact F'|split; [|split; [exact G|split; [exact G'|]]]]].
  - exists k, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hd|exact Hc]]].
  - exists k, (OR p1 p1'), (OP p1 p1'), (OEl p1 p1'), b, b'.
    split; [exact Eb|split; [exact Eb'|split; [exact (Hcod _ _ _ _ Hc Eb Eb')|exact Ho]]].
Qed.

(* ---------- downward level transfer (for subtyping) ---------- *)
Lemma pisig_per_down : forall k R P El b b', per k R P El b b' ->
  forall i R1 P1 El1 R2 P2 El2, per i R1 P1 El1 b b -> per i R2 P2 El2 b' b' -> per i R1 P1 El1 b b'.
Proof.
  intros k R P El b b' H. unfold per in H. pc_ind H; intros i R1 P1 El1 R2 P2 El2 H1 H2.
  - exact H1.
  - exact H1.
  - apply pc_inv_pi_l in H1 as (a1 & ρ1 & B1 & IR1 & IP1 & IEl1 & OR1 & OP1 & OEl1 & Heq1 & Hd1 & Hex1 & Hcod1 & HR1 & HP1 & HE1).
    injection Heq1 as <- <- <-.
    apply pc_inv_pi_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & Heq2 & Hd2 & Hex2 & Hcod2 & _).
    injection Heq2 as <- <- <-.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hd1) as (E1 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (E2 & _).
    eapply pc_pi with (IR := IR1) (OR := OR1) (OP := OP1) (OEl := OEl1);
      [exact (IHd _ _ _ _ _ _ _ Hd1 Hd2)| | |exact HR1|exact HP1|exact HE1].
    + intros c c' Hc. apply Hex. apply E1; exact Hc.
    + intros c c' d d' Hc Ed Ed'.
      assert (Hc0 : IR c c') by (apply E1; exact Hc).
      assert (Hcc1 : IR1 c c) by (eapply per_R_refl_l; [exact Hd1|exact Hc]).
      assert (Hc'c'2 : IR2 c' c') by (apply E2; eapply per_R_refl_r; [exact Hd|exact Hc0]).
      pose proof (Hcod1 _ _ _ _ Hcc1 Ed Ed) as D1.
      pose proof (Hcod2 _ _ _ _ Hc'c'2 Ed' Ed') as D2.
      pose proof (IHcod _ _ _ _ Hc0 Ed Ed' _ _ _ _ _ _ _ D1 D2) as D3.
      destruct (Hex1 _ _ Hc) as (d0 & d0' & Ed0 & Ed0').
      assert (d0 = d) by (eapply eval_exp_det; eauto). subst d0.
      pose proof (Hcod1 _ _ _ _ Hc Ed Ed0') as D4.
      destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ D3 D4) as (F1 & F2 & F3).
      eapply per_rel_iff; [exact D3|exact F1|exact F2|exact F3].
  - apply pc_inv_sigma_l in H1 as (a1 & ρ1 & B1 & IR1 & IP1 & IEl1 & OR1 & OP1 & OEl1 & Heq1 & Hd1 & Hex1 & Hcod1 & HR1 & HP1 & HE1).
    injection Heq1 as <- <- <-.
    apply pc_inv_sigma_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & Heq2 & Hd2 & Hex2 & Hcod2 & _).
    injection Heq2 as <- <- <-.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hd1) as (E1 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (E2 & _).
    eapply pc_sigma with (IR := IR1) (OR := OR1) (OP := OP1) (OEl := OEl1);
      [exact (IHd _ _ _ _ _ _ _ Hd1 Hd2)| | |exact HR1|exact HP1|exact HE1].
    + intros c c' Hc. apply Hex. apply E1; exact Hc.
    + intros c c' d d' Hc Ed Ed'.
      assert (Hc0 : IR c c') by (apply E1; exact Hc).
      assert (Hcc1 : IR1 c c) by (eapply per_R_refl_l; [exact Hd1|exact Hc]).
      assert (Hc'c'2 : IR2 c' c') by (apply E2; eapply per_R_refl_r; [exact Hd|exact Hc0]).
      pose proof (Hcod1 _ _ _ _ Hcc1 Ed Ed) as D1.
      pose proof (Hcod2 _ _ _ _ Hc'c'2 Ed' Ed') as D2.
      pose proof (IHcod _ _ _ _ Hc0 Ed Ed' _ _ _ _ _ _ _ D1 D2) as D3.
      destruct (Hex1 _ _ Hc) as (d0 & d0' & Ed0 & Ed0').
      assert (d0 = d) by (eapply eval_exp_det; eauto). subst d0.
      pose proof (Hcod1 _ _ _ _ Hc Ed Ed0') as D4.
      destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ D3 D4) as (F1 & F2 & F3).
      eapply per_rel_iff; [exact D3|exact F1|exact F2|exact F3].
  - apply pc_inv_eq_l in H1 as (a1 & m10 & m20 & IR1 & IP1 & IEl1 & Heq1 & Hd1 & _ & _ & HR1 & HP1 & HE1).
    injection Heq1 as <- <- <-.
    apply pc_inv_eq_l in H2 as (a2 & m12 & m22 & IR2 & IP2 & IEl2 & Heq2 & Hd2 & _).
    injection Heq2 as <- <- <-.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hd1) as (E1 & _).
    eapply pc_eq; [exact (IHd _ _ _ _ _ _ _ Hd1 Hd2)|apply E1; exact Hm1|apply E1; exact Hm2|exact HR1|exact HP1|exact HE1].
  - apply pc_inv_neut_l in H1 as (b1 & c1 & Heq1 & _ & HR1 & HP1 & HE1).
    eapply pc_neut; [exact Hc|exact HR1|exact HP1|exact HE1].
Qed.

Lemma pisig_psub_down : forall k b b', psub k b b' ->
  forall i R1 P1 El1 R2 P2 El2, per i R1 P1 El1 b b -> per i R2 P2 El2 b' b' -> psub i b b'.
Proof.
  induction 1 as [R P El a a' Hp|j l Hjl Hl|a a' ρ ρ' B B' IR IP IEl R P El R' P' El' Hd Hcod IH Hs1 Hs2
                 |a a' ρ ρ' B B' IR IP IEl R P El R' P' El' Hd Hcod IH Hs1 Hs2]; intros i R1 P1 El1 R2 P2 El2 H1 H2.
  - exact (ps_eq _ _ _ _ _ _ (pisig_per_down _ _ _ _ _ _ Hp _ _ _ _ _ _ _ H1 H2)).
  - apply pc_inv_univ_l in H2 as (_ & Hli & _). eapply ps_univ; eauto.
  - pose proof H1 as H1x. pose proof H2 as H2x.
    apply pc_inv_pi_l in H1 as (a1 & ρ1 & B1 & IR1 & IP1 & IEl1 & OR1 & OP1 & OEl1 & Heq1 & Hd1 & Hex1 & Hcod1 & _).
    injection Heq1 as <- <- <-.
    apply pc_inv_pi_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & Heq2 & Hd2 & Hex2 & Hcod2 & _).
    injection Heq2 as <- <- <-.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hd1) as (E1 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (E2 & _).
    eapply ps_pi; [exact (pisig_per_down _ _ _ _ _ _ Hd _ _ _ _ _ _ _ Hd1 Hd2)| |exact H1x|exact H2x].
    intros c c' d d' Hc Ed Ed'.
    assert (Hc0 : IR c c') by (apply E1; exact Hc).
    assert (Hcc1 : IR1 c c) by (eapply per_R_refl_l; [exact Hd1|exact Hc]).
    assert (Hc'c'2 : IR2 c' c') by (apply E2; eapply per_R_refl_r; [exact Hd|exact Hc0]).
    exact (IH _ _ _ _ Hc0 Ed Ed' _ _ _ _ _ _ _ (Hcod1 _ _ _ _ Hcc1 Ed Ed) (Hcod2 _ _ _ _ Hc'c'2 Ed' Ed')).
  - pose proof H1 as H1x. pose proof H2 as H2x.
    apply pc_inv_sigma_l in H1 as (a1 & ρ1 & B1 & IR1 & IP1 & IEl1 & OR1 & OP1 & OEl1 & Heq1 & Hd1 & Hex1 & Hcod1 & _).
    injection Heq1 as <- <- <-.
    apply pc_inv_sigma_l in H2 as (a2 & ρ2 & B2 & IR2 & IP2 & IEl2 & OR2 & OP2 & OEl2 & Heq2 & Hd2 & Hex2 & Hcod2 & _).
    injection Heq2 as <- <- <-.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hd1) as (E1 & _).
    destruct (per_det_rl _ _ _ _ _ _ _ _ _ _ _ Hd Hd2) as (E2 & _).
    eapply ps_sigma; [exact (pisig_per_down _ _ _ _ _ _ Hd _ _ _ _ _ _ _ Hd1 Hd2)| |exact H1x|exact H2x].
    intros c c' d d' Hc Ed Ed'.
    assert (Hc0 : IR c c') by (apply E1; exact Hc).
    assert (Hcc1 : IR1 c c) by (eapply per_R_refl_l; [exact Hd1|exact Hc]).
    assert (Hc'c'2 : IR2 c' c') by (apply E2; eapply per_R_refl_r; [exact Hd|exact Hc0]).
    exact (IH _ _ _ _ Hc0 Ed Ed' _ _ _ _ _ _ _ (Hcod1 _ _ _ _ Hcc1 Ed Ed) (Hcod2 _ _ _ _ Hc'c'2 Ed' Ed')).
Qed.

(* ===================================================================== *)
(*  Π                                                                    *)
(* ===================================================================== *)

Lemma s_eq_pi_cong : forall Γ A A' B B' i, sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) -> sem_eq (A :: Γ) B B' (TY i) ->
  sem_eq Γ (a_pi A B) (a_pi A' B') (TY i).
Proof.
  intros * HA HAA HB. apply sem_typ_iff. intros ρ ρ' Hρ. eapply pisig_typ_pi_cong; eauto.
Qed.

Lemma s_pi : forall Γ A B i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ (a_pi A B) (a_pi A B) (TY i).
Proof. intros * HA HB. apply s_eq_pi_cong; auto. Qed.

Lemma s_eq_pi_sub : forall Γ Δ σ A B i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) ->
  sem_eq Γ (SUB (a_pi A B) σ) (a_pi (SUB A σ) (SUB B (Syntax.q σ))) (TY i).
Proof.
  intros * Hσ HA HB. apply sem_typ_iff. intros ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  apply (pisig_typ_conv i (a_pi A B) ρ1 (a_pi (SUB A σ) (SUB B (Syntax.q σ))) ρ').
  - apply pisig_typ_at_pi.
    + eapply pisig_typ_conv; [eapply pisig_typ; [exact HA|exact Hρ1]|auto|intros; eapply pisig_e_sub; eauto].
    + intros c c' Hc. apply (pisig_typ_conv i B (extend_env ρ1 c) B (extend_env ρ1' c')); [eapply pisig_typ; [exact HB|]|auto|intros; eapply pisig_e_q; eauto].
      eapply pisig_ext; [exact Hρ1|]. eapply pisig_fix; [exact HA|exact Hρ1|exact Hc].
  - intros; eapply pisig_e_sub; eauto.
  - auto.
Qed.

Lemma pisig_s_eq_fn_cong : forall Γ A A' M M' B i j, sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) ->
  sem_eq (A :: Γ) B B (TY j) -> sem_eq (A :: Γ) M M' B ->
  sem_eq Γ (a_fn A M) (a_fn A' M') (a_pi A B).
Proof.
  intros * HA HAA HB HM ρ ρ' Hρ.
  exists (d_fn ρ M), (d_fn ρ' M'). split; [constructor|split; [constructor|]].
  eapply pisig_pi_intro.
  - apply (pisig_typ_pi_cong Γ A A B B (max i j)); [| |eapply pisig_sem_cumu; [exact HB|lia]|exact Hρ];
      (eapply pisig_sem_cumu; [exact HA|lia]).
  - intros c c' Hc. destruct (HM _ _ (pisig_ext _ _ _ _ _ _ Hρ Hc)) as (m & m' & Em & Em' & Hm).
    exists m, m'. split; [constructor; exact Em|split; [constructor; exact Em'|exact Hm]].
Qed.

Lemma pisig_s_fn : forall Γ A B M i j, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY j) -> sem_eq (A :: Γ) M M B ->
  sem_eq Γ (a_fn A M) (a_fn A M) (a_pi A B).
Proof. intros * HA HB HM. eapply pisig_s_eq_fn_cong; eauto. Qed.

Lemma pisig_s_eq_fn_sub : forall Γ Δ σ A M B i j, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) ->
  sem_eq (A :: Δ) B B (TY j) -> sem_eq (A :: Δ) M M B ->
  sem_eq Γ (SUB (a_fn A M) σ) (a_fn (SUB A σ) (SUB M (Syntax.q σ))) (SUB (a_pi A B) σ).
Proof.
  intros * Hσ HA HB HM ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  exists (d_fn ρ1 M), (d_fn ρ' (SUB M (Syntax.q σ))).
  split; [econstructor; [exact E1|constructor]|split; [constructor|]].
  apply (pisig_rel_conv (a_pi A B) ρ1 (a_pi A B) ρ1'); [| intros; eapply pisig_e_sub; eauto | intros; eapply pisig_e_sub; eauto].
  eapply pisig_pi_intro.
  - apply (pisig_typ_pi_cong Δ A A B B (max i j)); [| |eapply pisig_sem_cumu; [exact HB|lia]|exact Hρ1];
      (eapply pisig_sem_cumu; [exact HA|lia]).
  - intros c c' Hc. destruct (HM _ _ (pisig_ext _ _ _ _ _ _ Hρ1 Hc)) as (m & m' & Em & Em' & Hm).
    exists m, m'. split; [constructor; exact Em|split; [constructor; eapply pisig_e_q; eauto|exact Hm]].
Qed.

Lemma s_eq_app_cong : forall Γ A B M M' N N' i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M' (a_pi A B) -> sem_eq Γ N N' A ->
  sem_eq Γ (a_app M N) (a_app M' N') (SUB B (EXT a_id N)).
Proof.
  intros * HA HB HM HN ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  destruct (pisig_pi_elim _ _ _ _ _ _ _ _ _ _ Hm Hn) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [eapply eval_exp_app; [exact Em|exact En|exact Er]|split; [eapply eval_exp_app; [exact Em'|exact En'|exact Er']|]].
  destruct (pisig_sem_refl_l _ _ _ _ HN _ _ Hρ) as (n0 & nn & En0 & Enn & Hnn).
  assert (n0 = n) by (eapply eval_exp_det; eauto). subst n0.
  assert (Ht : typ_at i B (extend_env ρ n) B (extend_env ρ' nn)).
  { eapply pisig_typ; [exact HB|]. eapply pisig_ext; [exact Hρ|exact Hnn]. }
  pose proof (rel_at_l _ _ _ _ _ _ _ _ _ Hr Ht) as Hr'.
  eapply pisig_rel_conv; [exact Hr'| |]; intros a Ha.
  - eapply pisig_e_ext_id; [exact En|exact Ha].
  - eapply pisig_e_ext_id; [exact Enn|exact Ha].
Qed.

Lemma s_app : forall Γ A B M N i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M (a_pi A B) -> sem_eq Γ N N A ->
  sem_eq Γ (a_app M N) (a_app M N) (SUB B (EXT a_id N)).
Proof. intros. eapply s_eq_app_cong; eauto. Qed.

Lemma s_eq_app_sub : forall Γ Δ σ A B M N i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) ->
  sem_eq Δ M M (a_pi A B) -> sem_eq Δ N N A ->
  sem_eq Γ (SUB (a_app M N) σ) (a_app (SUB M σ) (SUB N σ)) (SUB B (EXT σ (SUB N σ))).
Proof.
  intros * Hσ HA HB HM HN ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  destruct (s_eq_app_cong Δ A B M M N N i HA HB HM HN _ _ Hρ1) as (r & r' & Er & Er' & Hr).
  destruct (HN _ _ Hρ1) as (n & n' & En & En' & Hn).
  exists r, r'. split; [eapply pisig_e_sub; eauto|split].
  - apply pisig_inv_app in Er' as (m0 & n0 & Em0 & En0 & Ea).
    eapply eval_exp_app; [eapply pisig_e_sub; [exact E1'|exact Em0]|eapply pisig_e_sub; [exact E1'|exact En0]|exact Ea].
  - eapply pisig_rel_conv; [exact Hr| |]; intros a Ha.
    + eapply pisig_e_ext; [exact E1|eapply pisig_e_sub; [exact E1|exact En]|].
      eapply pisig_e_ext_id_inv; [exact En|exact Ha].
    + eapply pisig_e_ext; [exact E1'|eapply pisig_e_sub; [exact E1'|exact En']|].
      eapply pisig_e_ext_id_inv; [exact En'|exact Ha].
Qed.

Lemma s_eq_pi_beta : forall Γ A B M N i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq (A :: Γ) M M B -> sem_eq Γ N N A ->
  sem_eq Γ (a_app (a_fn A M) N) (SUB M (EXT a_id N)) (SUB B (EXT a_id N)).
Proof.
  intros * HA HB HM HN ρ ρ' Hρ.
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  destruct (HM _ _ (pisig_ext _ _ _ _ _ _ Hρ Hn)) as (m & m' & Em & Em' & Hm).
  exists m, m'. split; [econstructor; [constructor|exact En|constructor; exact Em]|split].
  - eapply pisig_e_ext_id; eauto.
  - eapply pisig_rel_conv; [exact Hm| |]; intros; eapply pisig_e_ext_id; eauto.
Qed.

Lemma s_eq_pi_eta : forall Γ A B M i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M (a_pi A B) ->
  sem_eq Γ M (a_fn A (a_app (SUB M WK) (a_var 0))) (a_pi A B).
Proof.
  intros * HA HB HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (f & f' & Ef & Ef' & Hf).
  exists f, (d_fn ρ' (a_app (SUB M WK) (a_var 0))). split; [exact Ef|split; [constructor|]].
  eapply pisig_pi_intro; [eapply (pisig_typ_pi_cong Γ A A B B i); eauto|].
  intros c c' Hc.
  destruct (pisig_pi_elim _ _ _ _ _ _ _ _ _ _ Hf Hc) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [exact Er|split; [|exact Hr]].
  constructor. econstructor; [econstructor; [constructor|exact Ef']|constructor|exact Er'].
Qed.

(* ===================================================================== *)
(*  Σ                                                                    *)
(* ===================================================================== *)

Lemma s_eq_sigma_cong : forall Γ A A' B B' i, sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) -> sem_eq (A :: Γ) B B' (TY i) ->
  sem_eq Γ (a_sigma A B) (a_sigma A' B') (TY i).
Proof.
  intros * HA HAA HB. apply sem_typ_iff. intros ρ ρ' Hρ. eapply pisig_typ_sigma_cong; eauto.
Qed.

Lemma s_sigma : forall Γ A B i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ (a_sigma A B) (a_sigma A B) (TY i).
Proof. intros * HA HB. apply s_eq_sigma_cong; auto. Qed.

Lemma s_eq_sigma_sub : forall Γ Δ σ A B i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) ->
  sem_eq Γ (SUB (a_sigma A B) σ) (a_sigma (SUB A σ) (SUB B (Syntax.q σ))) (TY i).
Proof.
  intros * Hσ HA HB. apply sem_typ_iff. intros ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  apply (pisig_typ_conv i (a_sigma A B) ρ1 (a_sigma (SUB A σ) (SUB B (Syntax.q σ))) ρ').
  - apply pisig_typ_at_sigma.
    + eapply pisig_typ_conv; [eapply pisig_typ; [exact HA|exact Hρ1]|auto|intros; eapply pisig_e_sub; eauto].
    + intros c c' Hc. apply (pisig_typ_conv i B (extend_env ρ1 c) B (extend_env ρ1' c')); [eapply pisig_typ; [exact HB|]|auto|intros; eapply pisig_e_q; eauto].
      eapply pisig_ext; [exact Hρ1|]. eapply pisig_fix; [exact HA|exact Hρ1|exact Hc].
  - intros; eapply pisig_e_sub; eauto.
  - auto.
Qed.

Lemma s_eq_pair_cong : forall Γ A A' B B' M M' N N' i, sem_eq Γ A A (TY i) -> sem_eq Γ A A' (TY i) -> sem_eq (A :: Γ) B B' (TY i) ->
  sem_eq Γ M M' A -> sem_eq Γ N N' (SUB B (EXT a_id M)) ->
  sem_eq Γ (a_pair M A N B) (a_pair M' A' N' B') (a_sigma A B).
Proof.
  intros * HA HAA HB HM HN ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  exists (d_pair m n), (d_pair m' n'). split; [constructor; auto|split; [constructor; auto|]].
  eapply pisig_sigma_intro;
    [eapply (pisig_typ_sigma_cong Γ A A B B i); [exact HA|exact HA|eapply pisig_sem_refl_l; exact HB|exact Hρ]
    |constructor|constructor|exact Hm|constructor|constructor|].
  destruct (pisig_sem_refl_l _ _ _ _ HM _ _ Hρ) as (m0 & mm & Em0 & Emm & Hmm).
  assert (m0 = m) by (eapply eval_exp_det; eauto). subst m0.
  assert (Hn1 : rel_at B (extend_env ρ m) B (extend_env ρ' mm) n n').
  { eapply pisig_rel_conv; [exact Hn| |]; intros a Ha.
    - eapply pisig_e_ext_id_inv; [exact Em|exact Ha].
    - eapply pisig_e_ext_id_inv; [exact Emm|exact Ha]. }
  eapply rel_at_l; [exact Hn1|]. eapply pisig_typ; [eapply pisig_sem_refl_l; exact HB|].
  eapply pisig_ext; [exact Hρ|exact Hm].
Qed.

Lemma s_pair : forall Γ A B M N i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M A -> sem_eq Γ N N (SUB B (EXT a_id M)) ->
  sem_eq Γ (a_pair M A N B) (a_pair M A N B) (a_sigma A B).
Proof. intros. eapply s_eq_pair_cong; eauto. Qed.

Lemma s_eq_pair_sub : forall Γ Δ σ A B M N i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) ->
  sem_eq Δ M M A -> sem_eq Δ N N (SUB B (EXT a_id M)) ->
  sem_eq Γ (SUB (a_pair M A N B) σ) (a_pair (SUB M σ) (SUB A σ) (SUB N σ) (SUB B (Syntax.q σ))) (SUB (a_sigma A B) σ).
Proof.
  intros * Hσ HA HB HM HN ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  destruct (s_eq_pair_cong Δ A A B B M M N N i HA HA HB HM HN _ _ Hρ1) as (p & p' & Ep & Ep' & Hp).
  exists p, p'. split; [eapply pisig_e_sub; eauto|split].
  - apply pisig_inv_pair in Ep' as (m & n & Em & En & ->). constructor; eapply pisig_e_sub; eauto.
  - eapply pisig_rel_conv; [exact Hp| |]; intros; eapply pisig_e_sub; eauto.
Qed.

Lemma s_eq_fst_cong : forall Γ A B M M' i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M' (a_sigma A B) ->
  sem_eq Γ (a_fst M) (a_fst M') A.
Proof.
  intros * HA HB HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (pisig_sigma_elim _ _ _ _ _ _ _ _ Hm) as (p1 & p1' & p2 & p2' & F & F' & H1 & G & G' & H2).
  exists p1, p1'. split; [econstructor; eauto|split; [econstructor; eauto|exact H1]].
Qed.

Lemma s_fst : forall Γ A B M i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M (a_sigma A B) -> sem_eq Γ (a_fst M) (a_fst M) A.
Proof. intros. eapply s_eq_fst_cong; eauto. Qed.

Lemma s_eq_fst_sub : forall Γ Δ σ A B M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) -> sem_eq Δ M M (a_sigma A B) ->
  sem_eq Γ (SUB (a_fst M) σ) (a_fst (SUB M σ)) (SUB A σ).
Proof.
  intros * Hσ HA HB HM ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  destruct (s_eq_fst_cong Δ A B M M i HA HB HM _ _ Hρ1) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [eapply pisig_e_sub; eauto|split].
  - apply pisig_inv_fst in Er' as (m & Em & Ef). econstructor; [eapply pisig_e_sub; eauto|exact Ef].
  - eapply pisig_rel_conv; [exact Hr| |]; intros; eapply pisig_e_sub; eauto.
Qed.

Lemma s_eq_snd_cong : forall Γ A B M M' i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M' (a_sigma A B) ->
  sem_eq Γ (a_snd M) (a_snd M') (SUB B (EXT a_id (a_fst M))).
Proof.
  intros * HA HB HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (pisig_sigma_elim _ _ _ _ _ _ _ _ Hm) as (p1 & p1' & p2 & p2' & F & F' & H1 & G & G' & H2).
  destruct (pisig_sem_refl_l _ _ _ _ HM _ _ Hρ) as (m0 & mm & Em0 & Emm & Hmm).
  assert (m0 = m) by (eapply eval_exp_det; eauto). subst m0.
  destruct (pisig_sigma_elim _ _ _ _ _ _ _ _ Hmm) as (q1 & q1' & q2 & q2' & Fq & Fq' & Hq1 & Gq & Gq' & Hq2).
  assert (q1 = p1) by (eapply eval_fst_det; eauto). subst q1.
  exists p2, p2'. split; [econstructor; eauto|split; [econstructor; eauto|]].
  assert (Ht : typ_at i B (extend_env ρ p1) B (extend_env ρ' q1')).
  { eapply pisig_typ; [exact HB|]. eapply pisig_ext; [exact Hρ|exact Hq1]. }
  pose proof (rel_at_l _ _ _ _ _ _ _ _ _ H2 Ht) as H3.
  eapply pisig_rel_conv; [exact H3| |]; intros a Ha.
  - eapply pisig_e_ext_id; [|exact Ha]. econstructor; [exact Em|exact F].
  - eapply pisig_e_ext_id; [|exact Ha]. econstructor; [exact Emm|exact Fq'].
Qed.

Lemma s_snd : forall Γ A B M i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M (a_sigma A B) ->
  sem_eq Γ (a_snd M) (a_snd M) (SUB B (EXT a_id (a_fst M))).
Proof. intros. eapply s_eq_snd_cong; eauto. Qed.

Lemma s_eq_snd_sub : forall Γ Δ σ A B M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) -> sem_eq Δ M M (a_sigma A B) ->
  sem_eq Γ (SUB (a_snd M) σ) (a_snd (SUB M σ)) (SUB B (EXT σ (a_fst (SUB M σ)))).
Proof.
  intros * Hσ HA HB HM ρ ρ' Hρ.
  destruct (Hσ _ _ Hρ) as (ρ1 & ρ1' & E1 & E1' & Hρ1).
  destruct (s_eq_snd_cong Δ A B M M i HA HB HM _ _ Hρ1) as (r & r' & Er & Er' & Hr).
  exists r, r'. split; [eapply pisig_e_sub; eauto|split].
  - apply pisig_inv_snd in Er' as (m & Em & Es). econstructor; [eapply pisig_e_sub; eauto|exact Es].
  - eapply pisig_rel_conv; [exact Hr| |]; intros a Ha.
    + apply pisig_e_ext_gen_inv in Ha as (ρ2 & x & Eid & Ex & Hb). apply pisig_inv_id in Eid. subst ρ2.
      apply pisig_inv_fst in Ex as (m0 & Em0 & Ef0).
      eapply pisig_e_ext; [exact E1| |exact Hb]. econstructor; [eapply pisig_e_sub; eauto|exact Ef0].
    + apply pisig_e_ext_gen_inv in Ha as (ρ2 & x & Eid & Ex & Hb). apply pisig_inv_id in Eid. subst ρ2.
      apply pisig_inv_fst in Ex as (m0 & Em0 & Ef0).
      eapply pisig_e_ext; [exact E1'| |exact Hb]. econstructor; [eapply pisig_e_sub; eauto|exact Ef0].
Qed.

Lemma s_eq_fst_beta : forall Γ A B M N i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M A -> sem_eq Γ N N (SUB B (EXT a_id M)) ->
  sem_eq Γ (a_fst (a_pair M A N B)) M A.
Proof.
  intros * HA HB HM HN ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  exists m, m'. split; [econstructor; [constructor; [exact Em|exact En]|constructor]|split; [exact Em'|exact Hm]].
Qed.

Lemma s_eq_snd_beta : forall Γ A B M N i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M A -> sem_eq Γ N N (SUB B (EXT a_id M)) ->
  sem_eq Γ (a_snd (a_pair M A N B)) N (SUB B (EXT a_id M)).
Proof.
  intros * HA HB HM HN ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (m & m' & Em & Em' & Hm).
  destruct (HN _ _ Hρ) as (n & n' & En & En' & Hn).
  exists n, n'. split; [econstructor; [constructor; [exact Em|exact En]|constructor]|split; [exact En'|exact Hn]].
Qed.

Lemma s_eq_sigma_eta : forall Γ A B M i, sem_eq Γ A A (TY i) -> sem_eq (A :: Γ) B B (TY i) -> sem_eq Γ M M (a_sigma A B) ->
  sem_eq Γ M (a_pair (a_fst M) A (a_snd M) B) (a_sigma A B).
Proof.
  intros * HA HB HM ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (p & p' & Ep & Ep' & Hp).
  destruct (pisig_sigma_elim _ _ _ _ _ _ _ _ Hp) as (p1 & p1' & p2 & p2' & F & F' & H1 & G & G' & H2).
  exists p, (d_pair p1' p2'). split; [exact Ep|split; [apply eval_exp_pair; econstructor; eauto|]].
  eapply pisig_sigma_intro;
    [eapply (pisig_typ_sigma_cong Γ A A B B i); eauto|exact F|constructor|exact H1|exact G|constructor|exact H2].
Qed.

(* ===================================================================== *)
(*  subtyping                                                            *)
(* ===================================================================== *)

Lemma s_st_pi : forall Γ A A' B B' i, sem_eq Γ A A (TY i) -> sem_eq Γ A' A' (TY i) -> sem_eq Γ A A' (TY i) ->
  sem_eq (A :: Γ) B B (TY i) -> sem_eq (A' :: Γ) B' B' (TY i) -> sem_subtyp (A' :: Γ) B B' -> sem_subtyp Γ (a_pi A B) (a_pi A' B').
Proof.
  intros * HA HA' HAA HB HB' Hs ρ ρ' Hρ.
  destruct (pisig_typ _ _ _ _ _ _ HAA Hρ) as (IR & IP & IEl & a & a' & Ea & Ea' & Hd).
  pose proof (pisig_typ_pi_cong Γ A A B B i ρ ρ HA HA HB (env_rel_refl _ _ _ Hρ)) as T1.
  pose proof (pisig_typ_pi_cong Γ A' A' B' B' i ρ' ρ' HA' HA' HB' (env_rel_refl' _ _ _ Hρ)) as T2.
  destruct (pisig_typ_pi_inv _ _ _ _ _ _ _ _ _ T1 Ea Ea) as (R1 & P1 & El1 & H1).
  destruct (pisig_typ_pi_inv _ _ _ _ _ _ _ _ _ T2 Ea' Ea') as (R2 & P2 & El2 & H2).
  exists i, (d_pi a ρ B), (d_pi a' ρ' B'). split; [constructor; exact Ea|split; [constructor; exact Ea'|]].
  eapply ps_pi; [exact Hd| |exact H1|exact H2].
  intros c c' d d' Hc Ed Ed'.
  assert (Hc1 : rel_at A ρ A' ρ' c c').
  { exists i, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hd|exact Hc]]]. }
  assert (HcA : rel_at A ρ A ρ' c c') by (eapply pisig_fix; [exact HA|exact Hρ|exact Hc1]).
  assert (HcA' : rel_at A' ρ A' ρ' c c') by (eapply rel_at_r; [exact Hc1|eapply pisig_typ; [exact HA'|exact Hρ]]).
  destruct (pisig_typ _ _ _ _ _ _ HB (pisig_ext _ _ _ _ _ _ Hρ HcA)) as (RB & PB & ElB & d1 & d1' & Ed1 & Ed1' & Hd1).
  destruct (pisig_typ _ _ _ _ _ _ HB' (pisig_ext _ _ _ _ _ _ Hρ HcA')) as (RB' & PB' & ElB' & d2 & d2' & Ed2 & Ed2' & Hd2).
  destruct (Hs _ _ (pisig_ext _ _ _ _ _ _ Hρ HcA')) as (k & d3 & d3' & Ed3 & Ed3' & Hsub).
  assert (d1 = d) by (eapply eval_exp_det; eauto). assert (d2' = d') by (eapply eval_exp_det; eauto).
  assert (d3 = d) by (eapply eval_exp_det; eauto). assert (d3' = d') by (eapply eval_exp_det; eauto). subst.
  eapply pisig_psub_down; [exact Hsub|eapply per_refl_l; exact Hd1|eapply per_refl_r; exact Hd2].
Qed.

Lemma s_st_sigma : forall Γ A A' B B' i, sem_eq Γ A A (TY i) -> sem_eq Γ A' A' (TY i) -> sem_eq Γ A A' (TY i) ->
  sem_eq (A :: Γ) B B (TY i) -> sem_eq (A' :: Γ) B' B' (TY i) -> sem_subtyp (A' :: Γ) B B' -> sem_subtyp Γ (a_sigma A B) (a_sigma A' B').
Proof.
  intros * HA HA' HAA HB HB' Hs ρ ρ' Hρ.
  destruct (pisig_typ _ _ _ _ _ _ HAA Hρ) as (IR & IP & IEl & a & a' & Ea & Ea' & Hd).
  pose proof (pisig_typ_sigma_cong Γ A A B B i ρ ρ HA HA HB (env_rel_refl _ _ _ Hρ)) as T1.
  pose proof (pisig_typ_sigma_cong Γ A' A' B' B' i ρ' ρ' HA' HA' HB' (env_rel_refl' _ _ _ Hρ)) as T2.
  destruct (pisig_typ_sigma_inv _ _ _ _ _ _ _ _ _ T1 Ea Ea) as (R1 & P1 & El1 & H1).
  destruct (pisig_typ_sigma_inv _ _ _ _ _ _ _ _ _ T2 Ea' Ea') as (R2 & P2 & El2 & H2).
  exists i, (d_sigma a ρ B), (d_sigma a' ρ' B'). split; [constructor; exact Ea|split; [constructor; exact Ea'|]].
  eapply ps_sigma; [exact Hd| |exact H1|exact H2].
  intros c c' d d' Hc Ed Ed'.
  assert (Hc1 : rel_at A ρ A' ρ' c c').
  { exists i, IR, IP, IEl, a, a'. split; [exact Ea|split; [exact Ea'|split; [exact Hd|exact Hc]]]. }
  assert (HcA : rel_at A ρ A ρ' c c') by (eapply pisig_fix; [exact HA|exact Hρ|exact Hc1]).
  assert (HcA' : rel_at A' ρ A' ρ' c c') by (eapply rel_at_r; [exact Hc1|eapply pisig_typ; [exact HA'|exact Hρ]]).
  destruct (pisig_typ _ _ _ _ _ _ HB (pisig_ext _ _ _ _ _ _ Hρ HcA)) as (RB & PB & ElB & d1 & d1' & Ed1 & Ed1' & Hd1).
  destruct (pisig_typ _ _ _ _ _ _ HB' (pisig_ext _ _ _ _ _ _ Hρ HcA')) as (RB' & PB' & ElB' & d2 & d2' & Ed2 & Ed2' & Hd2).
  destruct (Hs _ _ (pisig_ext _ _ _ _ _ _ Hρ HcA')) as (k & d3 & d3' & Ed3 & Ed3' & Hsub).
  assert (d1 = d) by (eapply eval_exp_det; eauto). assert (d2' = d') by (eapply eval_exp_det; eauto).
  assert (d3 = d) by (eapply eval_exp_det; eauto). assert (d3' = d') by (eapply eval_exp_det; eauto). subst.
  eapply pisig_psub_down; [exact Hsub|eapply per_refl_l; exact Hd1|eapply per_refl_r; exact Hd2].
Qed.

(* ===================== PFT_all ===================== *)

Fixpoint ctx_valid (Γ : ctx) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ0 => ctx_valid Γ0 /\ exists j, forall ρ ρ', env_rel Γ0 ρ ρ' -> typ_at j A ρ A ρ'
  end.
Definition typ_valid Γ A := exists j, forall ρ ρ', env_rel Γ ρ ρ' -> typ_at j A ρ A ρ'.

Definition V_exp Γ M M' A := ctx_valid Γ /\ typ_valid Γ A /\ sem_eq Γ M M' A.
Definition V_sub Γ σ σ' Δ := ctx_valid Γ /\ ctx_valid Δ /\ sem_sub Γ σ σ' Δ.

Lemma tv_sem : forall Γ A A' i, sem_eq Γ A A' (TY i) -> typ_valid Γ A.
Proof. intros. exists i. intros. eapply pisig_typ; eauto. eapply pisig_sem_refl_l; eauto. Qed.

Lemma tv_univ : forall Γ i, typ_valid Γ (TY i).
Proof. intros. exists (S i). intros. eapply pisig_typ; eauto. apply s_typ. Qed.

Lemma tv_nat : forall Γ, typ_valid Γ a_nat.
Proof. intros. exists 0. intros. eapply pisig_typ; eauto. apply s_nat. Qed.

Lemma tv_sub : forall Γ Δ σ A, sem_sub Γ σ σ Δ -> typ_valid Δ A -> typ_valid Γ (SUB A σ).
Proof.
  intros * Hs [j HA]. exists j. intros. destruct (Hs _ _ H) as (ρ1 & ρ1' & E1 & E1' & Hr).
  eapply pisig_typ_conv; [eapply HA; eauto|intros; eapply pisig_e_sub; eauto|intros; eapply pisig_e_sub; eauto].
Qed.

Lemma tv_lookup : forall Γ x A, ctx_lookup x A Γ -> ctx_valid Γ -> typ_valid Γ A.
Proof.
  induction 1; simpl; intros [Hc [j HA]].
  - exists j. intros. apply str_env_rel_cons in H as [H _].
    eapply pisig_typ_conv; [eapply HA; eauto|intros; eapply pisig_e_sub; eauto; constructor|intros; eapply pisig_e_sub; eauto; constructor].
  - destruct (IHctx_lookup Hc) as [k HA']. exists k. intros. apply str_env_rel_cons in H0 as [H0 _].
    eapply pisig_typ_conv; [eapply HA'; eauto|intros; eapply pisig_e_sub; eauto; constructor|intros; eapply pisig_e_sub; eauto; constructor].
Qed.

Lemma tv_pi : forall Γ A B i, sem_eq Γ A A (TY i) -> typ_valid (A :: Γ) B -> typ_valid Γ (a_pi A B).
Proof.
  intros * HA [j HB]. exists (max i j). intros.
  eapply pisig_typ_at_pi; [eapply typ_at_cumu; [eapply pisig_typ; eauto|lia]|].
  intros. eapply typ_at_cumu; [eapply HB|lia]. eapply pisig_ext; eauto.
Qed.

Lemma tv_sigma : forall Γ A B i, sem_eq Γ A A (TY i) -> typ_valid (A :: Γ) B -> typ_valid Γ (a_sigma A B).
Proof.
  intros * HA [j HB]. exists (max i j). intros.
  eapply pisig_typ_at_sigma; [eapply typ_at_cumu; [eapply pisig_typ; eauto|lia]|].
  intros. eapply typ_at_cumu; [eapply HB|lia]. eapply pisig_ext; eauto.
Qed.

Lemma ss_ext : forall Γ Δ σ A N, sem_sub Γ σ σ Δ -> sem_eq Γ N N (SUB A σ) -> sem_sub Γ (EXT σ N) (EXT σ N) (A :: Δ).
Proof.
  intros * Hs HN ρ ρ' Hr. destruct (Hs _ _ Hr) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  destruct (HN _ _ Hr) as (n & n' & En & En' & Hn).
  exists (extend_env ρ1 n), (extend_env ρ1' n'). split; [econstructor; eauto|split; [econstructor; eauto|]].
  apply str_env_rel_cons; split; auto. eapply str_rel_at_sub_inv; eauto.
Qed.

Lemma sem_eq_id : forall Γ N N' A, sem_eq Γ N N' A -> sem_eq Γ N N' (SUB A a_id).
Proof.
  intros * H ρ ρ' Hr. destruct (H _ _ Hr) as (n & n' & ? & ? & ?). exists n, n'. repeat split; auto.
  eapply str_rel_at_sub; eauto; constructor.
Qed.

Lemma tv_ext_id : forall Γ A B N, typ_valid (A :: Γ) B -> sem_eq Γ N N A -> typ_valid Γ (SUB B (EXT a_id N)).
Proof. intros. eapply tv_sub; eauto. eapply ss_ext; [apply s_sub_id|apply sem_eq_id; auto]. Qed.

Lemma tv_ext : forall Γ Δ σ A B N, typ_valid (A :: Δ) B -> sem_sub Γ σ σ Δ -> sem_eq Γ N N (SUB A σ) -> typ_valid Γ (SUB B (EXT σ N)).
Proof. intros. eapply tv_sub; eauto. eapply ss_ext; eauto. Qed.

Lemma sem_sub_refl : forall Γ Δ σ σ', sem_sub Γ σ σ' Δ -> sem_sub Γ σ σ Δ.
Proof. intros. eapply s_seq_trans; eauto. apply s_seq_sym; auto. Qed.

Lemma sem_eq_refl : forall Γ M M' A, sem_eq Γ M M' A -> sem_eq Γ M M A.
Proof. apply pisig_sem_refl_l. Qed.

(* the eqrec motive substitution *)
Lemma ss_eqrec : forall Γ Δ σ A M1 M2 N i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq Γ M1 M1 (SUB A σ) -> sem_eq Γ M2 M2 (SUB A σ) ->
  sem_eq Γ N N (a_eq (SUB A σ) M1 M2) -> sem_sub Γ (EXT (EXT (EXT σ M1) M2) N) (EXT (EXT (EXT σ M1) M2) N) (eq_motive_ctx A Δ).
Proof.
  intros * Hs HA H1 H2 HN ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρ1 & ρ1' & E1 & E1' & Hr1).
  destruct (H1 _ _ Hr) as (m1 & m1' & Em1 & Em1' & Hm1).
  destruct (H2 _ _ Hr) as (m2 & m2' & Em2 & Em2' & Hm2).
  destruct (HN _ _ Hr) as (n & n' & En & En' & Hn).
  exists (extend_env (extend_env (extend_env ρ1 m1) m2) n), (extend_env (extend_env (extend_env ρ1' m1') m2') n').
  split; [repeat econstructor; eauto|split; [repeat econstructor; eauto|]].
  unfold eq_motive_ctx. apply str_env_rel_cons; split; [apply str_env_rel_cons; split; [apply str_env_rel_cons; split|]|].
  - exact Hr1.
  - exact (str_rel_at_sub_inv _ _ _ _ _ _ _ _ _ _ E1 E1' Hm1).
  - pose proof (str_rel_at_sub_inv _ _ _ _ _ _ _ _ _ _ E1 E1' Hm2) as Hm2'.
    exact (str_rel_at_sub _ _ a_weaken a_weaken (extend_env ρ1 m1) (extend_env ρ1' m1') ρ1 ρ1' _ _ (eval_sub_weaken _) (eval_sub_weaken _) Hm2').
  - eapply pisig_rel_conv; [exact Hn| |].
    + intros a Ea. inversion Ea; subst.
      match goal with H : eval_exp (a_sub A σ) ρ _ |- _ => apply str_eval_sub_inv in H as (ρ2 & ? & ?) end. dir_det.
      econstructor; [econstructor; [econstructor; constructor|]; eauto|apply (eval_exp_var 1)|apply (eval_exp_var 0)].
    + intros a Ea. inversion Ea; subst.
      match goal with H : eval_exp (a_sub A σ) ρ' _ |- _ => apply str_eval_sub_inv in H as (ρ2 & ? & ?) end. dir_det.
      econstructor; [econstructor; [econstructor; constructor|]; eauto|apply (eval_exp_var 1)|apply (eval_exp_var 0)].
Qed.

Lemma cv_cons : forall Γ A, ctx_valid Γ -> typ_valid Γ A -> ctx_valid (A :: Γ).
Proof. simpl; intros; split; auto. Qed.
Lemma cv_tail : forall Γ A, ctx_valid (A :: Γ) -> ctx_valid Γ.
Proof. simpl; tauto. Qed.

Lemma tv_to_sem : forall Γ A, typ_valid Γ A -> exists j, sem_eq Γ A A (TY j).
Proof. intros * [j H]. exists j. apply sem_typ_iff; auto. Qed.

Lemma sem_eq_conv : forall Γ M M' A A', sem_eq Γ M M' A -> (forall ρ a, eval_exp A ρ a -> eval_exp A' ρ a) -> sem_eq Γ M M' A'.
Proof.
  intros * H HA ρ ρ' Hr. destruct (H _ _ Hr) as (m & m' & ? & ? & ?). exists m, m'. repeat split; auto.
  eapply pisig_rel_conv; eauto.
Qed.

Lemma eval_eq_id : forall A M1 M2 ρ a, eval_exp (a_eq A M1 M2) ρ a -> eval_exp (a_eq (SUB A a_id) M1 M2) ρ a.
Proof. intros. inversion H; subst. econstructor; eauto. econstructor; eauto. constructor. Qed.

Lemma eval_eq_sub : forall A M1 M2 σ ρ a, eval_exp (SUB (a_eq A M1 M2) σ) ρ a -> eval_exp (a_eq (SUB A σ) (SUB M1 σ) (SUB M2 σ)) ρ a.
Proof.
  intros. inversion H; subst. match goal with H : eval_exp (a_eq _ _ _) _ _ |- _ => inversion H; subst end.
  econstructor; econstructor; eauto.
Qed.

Lemma sem_fst_sub : forall Γ Δ σ A B M i, sem_sub Γ σ σ Δ -> sem_eq Δ A A (TY i) -> sem_eq (A :: Δ) B B (TY i) -> sem_eq Δ M M (a_sigma A B) ->
  sem_eq Γ (a_fst (SUB M σ)) (a_fst (SUB M σ)) (SUB A σ).
Proof.
  intros. pose proof (s_eq_fst_sub _ _ _ _ _ _ _ H H0 H1 H2) as E.
  eapply s_eq_trans; [eapply s_eq_sym; exact E|exact E].
Qed.

Ltac vdes := repeat match goal with
  | H : V_exp _ _ _ _ |- _ => let c := fresh "Hc" in let t := fresh "Ht" in let s := fresh "Hs" in destruct H as (c & t & s)
  | H : V_sub _ _ _ _ |- _ => let c := fresh "Hc" in let c' := fresh "Hc" in let s := fresh "Hs" in destruct H as (c & c' & s)
  end.

Ltac ctx_solve := first [assumption | eapply cv_tail; eassumption | eapply cv_cons; [eassumption|eapply tv_sem; eassumption]].

Theorem per_ft2 :
  (forall Γ, wf_ctx Γ -> ctx_valid Γ) /\
  (forall Γ Δ, wf_ctx_sub Γ Δ -> sem_ctx_sub Γ Δ) /\
  (forall Γ A M, wf_exp Γ A M -> V_exp Γ M M A) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> V_sub Γ σ σ Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> V_exp Γ M M' A) /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> V_sub Γ σ σ' Δ) /\
  (forall Γ A A', wf_subtyp Γ A A' -> sem_subtyp Γ A A').
Proof.
  apply (syn_mut (fun Γ _ => ctx_valid Γ) (fun Γ Δ _ => sem_ctx_sub Γ Δ)
                 (fun Γ A M _ => V_exp Γ M M A) (fun Γ Δ σ _ => V_sub Γ σ σ Δ)
                 (fun Γ A M M' _ => V_exp Γ M M' A) (fun Γ Δ σ σ' _ => V_sub Γ σ σ' Δ)
                 (fun Γ A A' _ => sem_subtyp Γ A A')); intros; vdes; unfold V_exp, V_sub.
  (* ctx *)
  - simpl; auto.
  - ctx_solve.
  (* ctx_sub *)
  - apply s_ctx_sub_empty.
  - eapply s_ctx_sub_extend; eauto.
  (* exp *)
  - split; [auto|split; [apply tv_univ|apply s_typ]].
  - split; [auto|split; [apply tv_univ|apply s_nat]].
  - split; [auto|split; [apply tv_nat|apply s_zero]].
  - split; [auto|split; [apply tv_nat|apply s_succ; auto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eauto]|eapply s_natrec; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_pi; eauto]].
  - match goal with H : typ_valid (_ :: _) _ |- _ => destruct (tv_to_sem _ _ H) as [j HB] end.
    split; [ctx_solve|split; [eapply tv_pi; eauto|eapply pisig_s_fn with (j := j); eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eauto]|eapply s_app; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_sigma; eauto]].
  - split; [ctx_solve|split; [eapply tv_sigma; eauto; eapply tv_sem; eauto|eapply s_pair; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eauto|eapply s_fst; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eapply s_fst; eauto]|eapply s_snd; eauto]].
  - split; [ctx_solve|split; [eapply tv_lookup; eauto|eapply s_vlookup; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eapply s_eq; eauto|eapply s_refl; eauto]].
  - split; [ctx_solve|split; [|eapply s_eqrec; eauto]].
    eapply tv_sub; [|eapply tv_sem; eauto].
    eapply ss_eqrec; eauto using s_sub_id, sem_eq_id.
    eapply sem_eq_conv; eauto using eval_eq_id.
  - split; [ctx_solve|split; [eapply tv_sub; eauto|eapply s_exp_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eauto|eapply s_exp_subtyp; eauto]].
  (* sub *)
  - split; [auto|split; [auto|apply s_sub_id]].
  - split; [auto|split; [ctx_solve|apply s_sub_weaken]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_sub_compose; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_sub_extend; eauto]].
  - split; [ctx_solve|split; [auto|eapply s_sub_subtyp; eauto]].
  (* exp_eq *)
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_typ_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_nat_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_nat|eapply s_eq_zero_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_nat|eapply s_eq_succ_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_nat|eapply s_eq_succ_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eapply sem_eq_refl; eauto]|eapply s_eq_natrec_cong; eauto]].
  - split; [ctx_solve|split; [|eapply s_eq_natrec_sub; eauto]].
    eapply tv_ext; [eapply tv_sem; eauto|eauto|eapply s_exp_sub; eauto].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|apply s_zero]|eapply s_eq_nat_beta_zero; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|apply s_succ; eauto]|eapply s_eq_nat_beta_succ; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_pi_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_pi_cong; eauto]].
  - match goal with H : typ_valid (_ :: _) _ |- _ => destruct (tv_to_sem _ _ H) as [j HB] end.
    split; [ctx_solve|split; [eapply tv_pi; eauto|eapply pisig_s_eq_fn_cong with (j := j); eauto]].
  - match goal with H : typ_valid (_ :: _) _ |- _ => destruct (tv_to_sem _ _ H) as [j HB] end.
    split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_pi; eauto]|eapply pisig_s_eq_fn_sub with (j := j); eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eapply sem_eq_refl; eauto]|eapply s_eq_app_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext; [eapply tv_sem; eauto|eauto|eapply s_exp_sub; eauto]|eapply s_eq_app_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eauto]|eapply s_eq_pi_beta; eauto]].
  - split; [ctx_solve|split; [eapply tv_pi; eauto; eapply tv_sem; eauto|eapply s_eq_pi_eta; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_sigma_sub; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_sigma_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_sigma; eauto; eapply tv_sem; eapply sem_eq_refl; eauto|eapply s_eq_pair_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_sigma; eauto; eapply tv_sem; eauto]|eapply s_eq_pair_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eauto|eapply s_eq_fst_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_sem; eauto]|eapply s_eq_fst_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eapply s_fst; eauto; eapply sem_eq_refl; eauto]|eapply s_eq_snd_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext; [eapply tv_sem; eauto|eauto|eapply sem_fst_sub; eauto]|eapply s_eq_snd_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eauto|eapply s_eq_fst_beta; eauto]].
  - split; [ctx_solve|split; [eapply tv_ext_id; [eapply tv_sem; eauto|eauto]|eapply s_eq_snd_beta; eauto]].
  - split; [ctx_solve|split; [eapply tv_sigma; eauto; eapply tv_sem; eauto|eapply s_eq_sigma_eta; eauto]].
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_eq_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_sem; eapply s_eq; eauto]|eapply s_eq_refl_sub; eauto]].
  - split; [ctx_solve|split; [|eapply s_eq_eqrec_sub; eauto]].
    eapply tv_sub; [|eapply tv_sem; eauto].
    eapply ss_eqrec; eauto using s_exp_sub.
    eapply sem_eq_conv; [eapply s_exp_sub; eauto|]. intros; apply eval_eq_sub; auto.
  - split; [ctx_solve|split; [apply tv_univ|eapply s_eq_eq_cong; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eapply s_eq; eauto; eapply sem_eq_refl; eauto|eapply s_eq_refl_cong; eauto]].
  - split; [ctx_solve|split; [|eapply s_eq_eqrec_cong; eauto]].
    eapply tv_sub; [|eapply tv_sem; eapply sem_eq_refl; eauto].
    eapply ss_eqrec; eauto using s_sub_id, sem_eq_id, sem_eq_refl.
    eapply sem_eq_conv; [eapply sem_eq_refl; eauto|]. apply eval_eq_id.
  - split; [ctx_solve|split; [|eapply s_eq_eqrec_beta; eauto]].
    eapply tv_sub; [|eapply tv_sem; eauto].
    eapply ss_eqrec; eauto using s_sub_id, sem_eq_id.
    eapply sem_eq_conv; [eapply s_refl; eauto|]. apply eval_eq_id.
  - split; [ctx_solve|split; [eapply tv_lookup; eauto|eapply s_eq_var; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_sem; eauto]|eapply s_eq_var_0_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eauto|eapply tv_lookup; eauto]|eapply s_eq_var_S_sub; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [apply s_sub_weaken|eapply tv_lookup; eauto; eapply cv_tail; eauto]|eapply s_eq_var_weaken; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eapply sem_sub_refl; eauto|eauto]|eapply s_eq_sub_cong; eauto]].
  - split; [ctx_solve|split; [eauto|eapply s_eq_sub_id; eauto]].
  - split; [ctx_solve|split; [eapply tv_sub; [eapply s_sub_compose; eauto|eauto]|eapply s_eq_sub_compose; eauto]].
  - split; [ctx_solve|split; [eapply tv_sem; eauto|eapply s_eq_subtyp; eauto]].
  - split; [ctx_solve|split; [eauto|eapply s_eq_sym; eauto]].
  - split; [ctx_solve|split; [eauto|eapply s_eq_trans; eauto]].
  (* sub_eq *)
  - split; [auto|split; [auto|apply s_seq_id]].
  - split; [auto|split; [ctx_solve|apply s_seq_weaken]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_compose_cong; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_extend_cong; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_id_compose_right; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_id_compose_left; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_compose_assoc; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_extend_compose; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_p_extend; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_extend; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_sym; eauto]].
  - split; [ctx_solve|split; [ctx_solve|eapply s_seq_trans; eauto]].
  - split; [ctx_solve|split; [auto|eapply s_seq_subtyp; eauto]].
  (* subtyp *)
  - eapply s_st_refl; eauto.
  - eapply s_st_trans; eauto.
  - eapply s_st_univ; eauto.
  - eapply s_st_pi; eauto.
  - eapply s_st_sigma; eauto.
Qed.

(* ===================== Glue ===================== *)

(* ---------- syntactic helpers ---------- *)

Lemma lift_eq_le : forall Γ i j M M', wf_exp_eq Γ (a_typ i) M M' -> i <= j -> wf_exp_eq Γ (a_typ j) M M'.
Proof. intros; eapply lift_exp_eq; eauto. Qed.

Lemma conv_any : forall Γ T T' M k, wf_exp Γ T M -> wf_exp Γ (a_typ k) T' -> wf_exp_eq Γ (a_typ k) T T' -> wf_exp Γ T' M.
Proof. intros; eapply conv; eauto. Qed.

Lemma conv_eq_any : forall Γ T T' M M' k, wf_exp_eq Γ T M M' -> wf_exp Γ (a_typ k) T' -> wf_exp_eq Γ (a_typ k) T T' -> wf_exp_eq Γ T' M M'.
Proof. intros; eapply conv_eq; eauto. Qed.

Lemma eq_sym : forall Γ T M M', wf_exp_eq Γ T M M' -> wf_exp_eq Γ T M' M.
Proof. intros; apply wf_exp_eq_sym; auto. Qed.
Lemma eq_trans : forall Γ T M M' M'', wf_exp_eq Γ T M M' -> wf_exp_eq Γ T M' M'' -> wf_exp_eq Γ T M M''.
Proof. intros; eapply wf_exp_eq_trans; eauto. Qed.

(* T ≈ T' at two levels gives at max *)
Lemma eq_max_l : forall Γ i j T T', wf_exp_eq Γ (a_typ i) T T' -> wf_exp_eq Γ (a_typ (max i j)) T T'.
Proof. intros; eapply lift_exp_eq; eauto; lia. Qed.
Lemma eq_max_r : forall Γ i j T T', wf_exp_eq Γ (a_typ j) T T' -> wf_exp_eq Γ (a_typ (max i j)) T T'.
Proof. intros; eapply lift_exp_eq; eauto; lia. Qed.
Lemma typ_max_l : forall Γ i j T, wf_exp Γ (a_typ i) T -> wf_exp Γ (a_typ (max i j)) T.
Proof. intros; eapply lift_exp; eauto; lia. Qed.
Lemma typ_max_r : forall Γ i j T, wf_exp Γ (a_typ j) T -> wf_exp Γ (a_typ (max i j)) T.
Proof. intros; eapply lift_exp; eauto; lia. Qed.

(* the substitution of a type, at its level *)
Lemma typ_sub_eq_compose : forall Γ Γ' Γ'' σ τ A i, wf_sub Γ Γ' τ -> wf_sub Γ' Γ'' σ -> wf_exp Γ'' (a_typ i) A ->
  wf_exp_eq Γ (a_typ i) (a_sub (a_sub A σ) τ) (a_sub A (a_compose σ τ)).
Proof. intros; apply wf_exp_eq_sym; eapply typ_sub_compose; eauto. Qed.

(* M[σ][τ] ≈ M[σ∘τ] *)
Lemma exp_sub_eq_compose : forall Γ Γ' Γ'' σ τ A M i, wf_sub Γ Γ' τ -> wf_sub Γ' Γ'' σ -> wf_exp Γ'' (a_typ i) A -> wf_exp Γ'' A M ->
  wf_exp_eq Γ (a_sub (a_sub A σ) τ) (a_sub (a_sub M σ) τ) (a_sub M (a_compose σ τ)).
Proof.
  intros. eapply conv_eq; [apply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto| |]; eauto with syn.
  eapply typ_sub_compose; eauto.
Qed.

Lemma exp_sub_eq_compose' : forall Γ Γ' Γ'' σ τ A M i, wf_sub Γ Γ' τ -> wf_sub Γ' Γ'' σ -> wf_exp Γ'' (a_typ i) A -> wf_exp Γ'' A M ->
  wf_exp_eq Γ (a_sub A (a_compose σ τ)) (a_sub (a_sub M σ) τ) (a_sub M (a_compose σ τ)).
Proof.
  intros. apply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto.
Qed.

(* ---------- gluing: basic closure properties ---------- *)

Ltac unfold_glu := unfold univ_P, univ_El, nat_P, nat_El, pi_P, pi_El, pi_body, sigma_P, sigma_El, sigma_body,
  eq_P, eq_El, eq_body, neut_P, neut_El in *.

(* P-cumulativity *)
Lemma pc_P_cumu : forall i U R P El a a', pc i U R P El a a' -> forall k Δ T, P k Δ T -> P (S k) Δ T.
Proof.
  intros * H. pc_ind H; intros k Δ T HPk; unf.
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk as (? & ? & ?). split; [lia|split; [eapply lift_exp|eapply lift_exp_eq]; eauto].
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk. split; [eapply lift_exp|eapply lift_exp_eq]; eauto.
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk as (A & B0 & ? & ? & ? & ? & HO).
    assert (Hdd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
    exists A, B0. repeat split; eauto using lift_exp, lift_exp_eq.
    intros. specialize (HO _ _ _ _ H3 H4).
    assert (IR n n) by eauto. destruct (Hex _ _ H5) as (b & b' & ? & ?). eapply IHcod; eauto.
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk as (A & B0 & ? & ? & ? & ? & HO).
    assert (Hdd : forall Δ T M n, IEl Δ T M n -> IR n n) by (eapply pc_El_R; eauto).
    exists A, B0. repeat split; eauto using lift_exp, lift_exp_eq.
    intros. specialize (HO _ _ _ _ H3 H4).
    assert (IR n n) by eauto. destruct (Hex _ _ H5) as (b & b' & ? & ?). eapply IHcod; eauto.
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk as (A & M1 & M2 & ? & ? & ? & ? & ? & ? & ?).
    exists A, M1, M2. repeat split; eauto using lift_exp, lift_exp_eq.
  - apply HP in HPk. apply HP. unfold_glu. destruct HPk as (? & HG). split; [eapply lift_exp; eauto|].
    intros Δ' τ Hw. destruct (HG _ _ Hw) as (V & ? & ?). eexists; split; eauto. eapply lift_exp_eq; eauto.
Qed.

Lemma pc_P_cumu_le : forall i U R P El a a', pc i U R P El a a' -> forall k k' Δ T, P k Δ T -> k <= k' -> P k' Δ T.
Proof. intros. induction H1; auto. eapply pc_P_cumu; eauto. Qed.

(* ---------- application / projection typing helpers ---------- *)

Lemma pi_typ_sub : forall Δ Δ' τ A B k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp_eq Δ' (a_typ k) (a_sub (a_pi A B) τ) (a_pi (a_sub A τ) (a_sub B (Syntax.q τ))).
Proof. intros; eapply wf_exp_eq_pi_sub; eauto. Qed.

Lemma sigma_typ_sub : forall Δ Δ' τ A B k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp_eq Δ' (a_typ k) (a_sub (a_sigma A B) τ) (a_sigma (a_sub A τ) (a_sub B (Syntax.q τ))).
Proof. intros; eapply wf_exp_eq_sigma_sub; eauto. Qed.

Lemma typ_q_id_ext : forall Δ Δ' τ A B N k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp Δ' (a_sub A τ) N ->
  wf_exp_eq Δ' (a_typ k) (a_sub (a_sub B (Syntax.q τ)) (a_extend a_id N)) (a_sub B (a_extend τ N)).
Proof.
  intros. assert (wf_ctx Δ') by eauto with syn.
  assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  eapply wf_exp_eq_trans; [eapply typ_sub_eq_compose; eauto with syn|].
  eapply typ_eq_sub2; eauto with syn. eapply q_id_ext; eauto.
Qed.

Lemma pi_app_typ : forall Δ Δ' τ A B M N k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp Δ (a_pi A B) M -> wf_exp Δ' (a_sub A τ) N -> wf_exp Δ' (a_sub B (a_extend τ N)) (a_app (a_sub M τ) N).
Proof.
  intros. assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  assert (wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B (Syntax.q τ))) by eauto with syn.
  eapply conv; [eapply wf_app; eauto| |eapply typ_q_id_ext; eauto]; eauto with syn.
  eapply conv; [eapply wf_exp_sub; eauto| |eapply pi_typ_sub; eauto]; eauto with syn.
Qed.

Lemma pi_app_eq : forall Δ Δ' τ A B M M' N N' k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp_eq Δ (a_pi A B) M M' -> wf_exp Δ' (a_sub A τ) N -> wf_exp_eq Δ' (a_sub A τ) N N' ->
  wf_exp_eq Δ' (a_sub B (a_extend τ N)) (a_app (a_sub M τ) N) (a_app (a_sub M' τ) N').
Proof.
  intros. assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  assert (wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B (Syntax.q τ))) by eauto with syn.
  eapply conv_eq; [eapply wf_exp_eq_app_cong; eauto| |eapply typ_q_id_ext; eauto]; eauto with syn.
  eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto with syn| |eapply pi_typ_sub; eauto]; eauto with syn.
Qed.

(* ---------- closure under type equality ---------- *)

Ltac pc_destr H := destruct H as [ j R P El Hj HR HP HE
| R P El HR HP HE
| a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El Hd Hex Hcod HR HP HE
| a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El Hd Hex Hcod HR HP HE
| a a' m1 m1' m2 m2' IR IP IEl R P El Hd Hm1 Hm2 HR HP HE
| b b' c c' R P El Hc HR HP HE ].

Lemma pc_P_resp : forall i U R P El a a', pc i U R P El a a' -> forall k Δ T T', P k Δ T ->
  wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> P k Δ T'.
Proof.
  intros * H; pc_destr H; intros k Δ T T' HPk HT' HE0; unf; apply HP; apply HP in HPk; unfold_glu.
  - destruct HPk as (? & ? & ?); split; auto; split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
  - destruct HPk as [? ?]; split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
  - destruct HPk as (A & B0 & ? & ? & ? & ? & ?). exists A, B0. repeat split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
  - destruct HPk as (A & B0 & ? & ? & ? & ? & ?). exists A, B0. repeat split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
  - destruct HPk as (A & M1 & M2 & ? & ? & ? & ? & ? & ? & ?). exists A, M1, M2. repeat split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
  - destruct HPk as [? HG]; split; auto. intros Δ' τ Hw. destruct (HG _ _ Hw) as (V & ? & ?). exists V; split; auto.
    eapply eq_trans; [|eauto]. eapply typ_eq_sub1; eauto with syn. apply eq_sym; auto.
Qed.

Lemma glu_ne_resp_typ : forall Δ T T' M c k, glu_ne Δ T M c -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> glu_ne Δ T' M c.
Proof.
  unfold glu_ne; intros. destruct (H _ _ H2) as (V & ? & ?). exists V; split; auto.
  eapply conv_eq; eauto with syn. eapply typ_eq_sub1; eauto with syn.
Qed.

Lemma pi_body_lift : forall IP IEl OP k k' Δ T A B,
  (forall k k' Δ T, IP k Δ T -> k <= k' -> IP k' Δ T) ->
  (forall Δ T M n, IEl Δ T M n -> forall k k' Δ' T', OP n n k Δ' T' -> k <= k' -> OP n n k' Δ' T') ->
  pi_body IP IEl OP k Δ T A B -> k <= k' -> pi_body IP IEl OP k' Δ T A B.
Proof.
  unfold pi_body; intros * H1 H2 (? & ? & ? & ? & HO) Hk. repeat split; eauto using lift_exp, lift_exp_eq.
Qed.

Lemma sigma_body_lift : forall IP IEl OP k k' Δ T A B,
  (forall k k' Δ T, IP k Δ T -> k <= k' -> IP k' Δ T) ->
  (forall Δ T M n, IEl Δ T M n -> forall k k' Δ' T', OP n n k Δ' T' -> k <= k' -> OP n n k' Δ' T') ->
  sigma_body IP IEl OP k Δ T A B -> k <= k' -> sigma_body IP IEl OP k' Δ T A B.
Proof.
  unfold sigma_body; intros * H1 H2 (? & ? & ? & ? & HO) Hk. repeat split; eauto using lift_exp, lift_exp_eq.
Qed.

Lemma eq_body_lift : forall IP a m1 m2 k k' Δ T A M1 M2,
  (forall k k' Δ T, IP k Δ T -> k <= k' -> IP k' Δ T) ->
  eq_body IP a m1 m2 k Δ T A M1 M2 -> k <= k' -> eq_body IP a m1 m2 k' Δ T A M1 M2.
Proof.
  unfold eq_body; intros * H1 (? & ? & ? & ? & ? & ? & ?) Hk. repeat split; eauto using lift_exp, lift_exp_eq.
Qed.

Lemma pc_cod_P_cumu : forall i U IR IP IEl a a' (B B' : exp) ρ ρ' OR OP OEl,
  pc i U IR IP IEl a a' ->
  (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> pc i U (OR c c') (OP c c') (OEl c c') b b') ->
  forall Δ T M n, IEl Δ T M n -> forall k k' Δ' T', OP n n k Δ' T' -> k <= k' -> OP n n k' Δ' T'.
Proof.
  intros. assert (IR n n) by (eapply pc_El_R; eauto). destruct (H0 _ _ H5) as (b & b' & ? & ?).
  eapply pc_P_cumu_le; eauto.
Qed.

Lemma pc_El_resp_typ : forall i U R P El a a', pc i U R P El a a' -> forall Δ T T' M m k, El Δ T M m ->
  wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> El Δ T' M m.
Proof.
  intros * H; pose proof H as H0; pc_destr H; intros Δ T T' M m k HEl HT' HE0; unf; apply HE; apply HE in HEl; unfold_glu.
  - destruct HEl as (? & (k' & ? & ? & ?) & ?). split; [eapply conv; eauto|split; auto].
    exists (max k k'). split; [lia|]. split; eauto using typ_max_l. eapply eq_trans; [apply eq_sym|]; eauto using eq_max_l, eq_max_r.
  - destruct HEl as (? & (k' & ? & ?) & ?). split; [eapply conv; eauto|split; auto].
    exists (max k k'). split; eauto using typ_max_l. eapply eq_trans; [apply eq_sym|]; eauto using eq_max_l, eq_max_r.
  - destruct HEl as (? & ? & k' & A & B0 & Hb & Happ). split; [eapply conv; eauto|split; auto].
    exists (max k k'), A, B0. split; auto.
    assert (Hb' : pi_body IP IEl OP (max k k') Δ T A B0) by (eapply pi_body_lift; [intros; eapply pc_P_cumu_le; eauto|eapply pc_cod_P_cumu; eauto|exact Hb|lia]).
    clear Hb; rename Hb' into Hb. destruct Hb as (? & ? & ?). split; eauto using typ_max_l. split; auto.
    eapply eq_trans; [apply eq_sym; eauto using eq_max_l|]; eauto.
  - destruct HEl as (? & ? & k' & A & B0 & Hb & Happ). split; [eapply conv; eauto|split; auto].
    exists (max k k'), A, B0. split; auto.
    assert (Hb' : sigma_body IP IEl OP (max k k') Δ T A B0) by (eapply sigma_body_lift; [intros; eapply pc_P_cumu_le; eauto|eapply pc_cod_P_cumu; eauto|exact Hb|lia]).
    clear Hb; rename Hb' into Hb. destruct Hb as (? & ? & ?). split; eauto using typ_max_l. split; auto.
    eapply eq_trans; [apply eq_sym; eauto using eq_max_l|]; eauto.
  - destruct HEl as (? & ? & k' & A & M1 & M2 & Hb & Hg). split; [eapply conv; eauto|split; auto].
    exists (max k k'), A, M1, M2.
    assert (Hb' : eq_body IP a m1 m2 (max k k') Δ T A M1 M2) by (eapply eq_body_lift; [intros; eapply pc_P_cumu_le; eauto|exact Hb|lia]).
    clear Hb; rename Hb' into Hb.
    destruct Hb as (? & ? & ?). split; [split; eauto using typ_max_l; split; auto; eapply eq_trans; [apply eq_sym; eauto using eq_max_l|]; eauto|].
    destruct Hg as [(n & N & ? & ? & ? & ? & ?)|(b0 & c0 & ? & ?)]; [left; exists n, N; repeat split; eauto using conv_eq|right; exists b0, c0; split; eauto using glu_ne_resp_typ].
  - destruct HEl as (? & (k' & HN1 & HN2) & ? & b0 & c0 & ? & ?). split; [eapply conv; eauto|split; [|split; auto]].
    + exists (max k k'). split; [eauto using typ_max_l|]. intros Δ' τ Hw. destruct (HN2 _ _ Hw) as (V & ? & ?).
      exists V; split; auto. eapply eq_trans; [|eapply eq_max_r; eauto]. eapply eq_max_l. eapply typ_eq_sub1; eauto with syn. apply eq_sym; auto.
    + exists b0, c0. split; eauto using glu_ne_resp_typ.
Qed.

(* general app / proj typing at substituted Π/Σ types *)
Lemma app_typ_gen : forall Δ Δ' τ A B M N k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp Δ' (a_sub (a_pi A B) τ) M -> wf_exp Δ' (a_sub A τ) N -> wf_exp Δ' (a_sub B (a_extend τ N)) (a_app M N).
Proof.
  intros. assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  assert (wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B (Syntax.q τ))) by eauto with syn.
  eapply conv; [eapply wf_app; eauto| |eapply typ_q_id_ext; eauto]; eauto with syn.
  eapply conv; [eauto| |eapply pi_typ_sub; eauto]; eauto with syn.
Qed.

Lemma app_eq_gen : forall Δ Δ' τ A B M M' N N' k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp_eq Δ' (a_sub (a_pi A B) τ) M M' -> wf_exp Δ' (a_sub A τ) N -> wf_exp_eq Δ' (a_sub A τ) N N' ->
  wf_exp_eq Δ' (a_sub B (a_extend τ N)) (a_app M N) (a_app M' N').
Proof.
  intros. assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  assert (wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B (Syntax.q τ))) by eauto with syn.
  eapply conv_eq; [eapply wf_exp_eq_app_cong; eauto| |eapply typ_q_id_ext; eauto]; eauto with syn.
  eapply conv_eq; [eauto| |eapply pi_typ_sub; eauto]; eauto with syn.
Qed.

Lemma typ_id_sub : forall Δ T k, wf_exp Δ (a_typ k) T -> wf_exp_eq Δ (a_typ k) (a_sub T a_id) T.
Proof. intros; eapply wf_exp_eq_sub_id; eauto. Qed.

Lemma conv_to_pi_id : forall Δ A B M k, wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B -> wf_exp Δ (a_pi A B) M ->
  wf_exp Δ (a_sub (a_pi A B) a_id) M.
Proof.
  intros. eapply conv; eauto with syn. apply eq_sym, typ_id_sub. eapply wf_pi; eauto.
Qed.

(* conversion to a universe *)
Lemma conv_univ : forall Δ T M j k, wf_exp Δ T M -> wf_exp_eq Δ (a_typ k) T (a_typ j) -> wf_exp Δ (a_typ j) M.
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply conv with (i := max k (S j)); eauto using eq_max_l. apply typ_max_r; eauto with syn.
Qed.
Lemma conv_eq_univ : forall Δ T M M' j k, wf_exp_eq Δ T M M' -> wf_exp_eq Δ (a_typ k) T (a_typ j) -> wf_exp_eq Δ (a_typ j) M M'.
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply conv_eq with (i := max k (S j)); eauto using eq_max_l. apply typ_max_r; eauto with syn.
Qed.
Lemma conv_univ_r : forall Δ T M j k, wf_exp Δ (a_typ j) M -> wf_exp Δ (a_typ k) T -> wf_exp_eq Δ (a_typ k) T (a_typ j) -> wf_exp Δ T M.
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply conv with (i := max k (S j)); eauto using typ_max_l. apply eq_sym; eauto using eq_max_l.
Qed.
Lemma conv_eq_univ_r : forall Δ T M M' j k, wf_exp_eq Δ (a_typ j) M M' -> wf_exp Δ (a_typ k) T -> wf_exp_eq Δ (a_typ k) T (a_typ j) -> wf_exp_eq Δ T M M'.
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply conv_eq with (i := max k (S j)); eauto using typ_max_l. apply eq_sym; eauto using eq_max_l.
Qed.

(* ---------- closure under term equality ---------- *)

Lemma glu_ne_resp_exp : forall Δ T M M' c, glu_ne Δ T M c -> wf_exp_eq Δ T M M' -> glu_ne Δ T M' c.
Proof.
  unfold glu_ne; intros. destruct (H _ _ H1) as (V & ? & ?). exists V; split; auto.
  eapply eq_trans; [|eauto]. apply eq_sym. eapply wf_exp_eq_sub_cong; eauto with syn.
Qed.

Lemma glu_nat_resp : forall Δ M M' m, glu_nat Δ M m -> wf_exp_eq Δ a_nat M M' -> glu_nat Δ M' m.
Proof.
  intros * H HE; destruct H.
  - constructor. eapply eq_trans; [apply eq_sym|]; eauto.
  - econstructor; eauto. eapply eq_trans; [apply eq_sym|]; eauto.
  - constructor; auto. eapply glu_ne_resp_exp; eauto.
Qed.

Lemma pc_El_resp_exp : forall i R P El a a', per i R P El a a' -> forall Δ T M M' m, El Δ T M m ->
  wf_exp Δ T M' -> wf_exp_eq Δ T M M' -> El Δ T M' m.
Proof.
  intros * H; unfold per in H; pc_ind H; intros Δ T M M' m HEl HM' HE0; unf; apply HE; apply HE in HEl; unfold_glu.
  - destruct HEl as (? & (k & Hjk & HT1 & HT2) & R' & P' & El' & HU & HP'). split; auto. split; [exists k; repeat split; auto|].
    exists R', P', El'. split; auto.
    destruct (proj1 (Ufam_iff _ _ _ _ _ _ _) HU) as [_ Hp].
    eapply pc_P_resp; eauto.
    + eapply conv_univ; eauto.
    + eapply conv_eq_univ; eauto.
  - destruct HEl as (? & (k & HT1 & HT2) & Hg). split; auto. split; [exists k; split; auto|].
    eapply glu_nat_resp; eauto. eapply conv_eq with (i := k); eauto. eapply lift_exp; [constructor; eauto with syn|lia].
  - destruct HEl as (? & ? & k & A & B0 & Hb & Happ). split; auto. split; auto. exists k, A, B0. split; auto.
    destruct Hb as (HT & HTe & HB & HIP & HO).
    assert (HA : wf_exp Δ (a_typ k) A) by (eapply pc_P_typ; eauto).
    assert (HM'pi : wf_exp Δ (a_pi A B0) M') by (eapply conv; eauto; eapply wf_pi; eauto).
    assert (HEpi : wf_exp_eq Δ (a_pi A B0) M M') by (eapply conv_eq; eauto; eapply wf_pi; eauto).
    intros Δ' τ N n Hw HN. destruct (Happ _ _ _ _ Hw HN) as (fn & Efn & HO').
    exists fn. split; auto.
    assert (Hn : IR n n) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hn) as (b & b' & Eb & Eb').
    assert (HNt : wf_exp Δ' (a_sub A τ) N) by (eapply pc_El_typ; eauto).
    eapply IHcod; eauto.
    + eapply pi_app_typ; eauto with syn.
    + eapply pi_app_eq; eauto with syn.
  - destruct HEl as (? & ? & k & A & B0 & Hb & p1 & p2 & Ep1 & Ep2 & HI & HO'). split; auto. split; auto. exists k, A, B0. split; auto.
    destruct Hb as (HT & HTe & HB & HIP & HO).
    assert (HA : wf_exp Δ (a_typ k) A) by (eapply pc_P_typ; eauto).
    assert (HM'sg : wf_exp Δ (a_sigma A B0) M') by (eapply conv; eauto; eapply wf_sigma; eauto).
    assert (HEsg : wf_exp_eq Δ (a_sigma A B0) M M') by (eapply conv_eq; eauto; eapply wf_sigma; eauto).
    assert (HMsg : wf_exp Δ (a_sigma A B0) M) by (eapply conv; eauto; eapply wf_sigma; eauto).
    assert (Hfst : wf_exp_eq Δ A (a_fst M) (a_fst M')) by (eapply wf_exp_eq_fst_cong; eauto).
    assert (Hfst' : wf_exp Δ A (a_fst M')) by (eapply wf_fst; eauto).
    exists p1, p2. split; auto. split; auto. split.
    + eapply IHd; eauto.
    + assert (Hp1 : IR p1 p1) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hp1) as (b & b' & Eb & Eb').
      assert (HBt : wf_exp_eq Δ (a_typ k) (a_sub B0 (a_extend a_id (a_fst M))) (a_sub B0 (a_extend a_id (a_fst M')))).
      { eapply typ_eq_sub2; [eapply id_ext_typ; [exact HA|eapply wf_fst; [exact HA|exact HB|exact HMsg]]| |exact HB].
        eapply wf_sub_eq_extend_cong; [eapply sub_eq_refl; eauto with syn|exact HA|].
        eapply conv_eq; [exact Hfst|eauto with syn|eapply eq_sym, wf_exp_eq_sub_id; eauto]. }
      assert (HBt' : wf_exp Δ (a_typ k) (a_sub B0 (a_extend a_id (a_fst M')))) by (eapply typ_sub; eauto using id_ext_typ).
      eapply IHcod; eauto.
      * eapply pc_El_resp_typ; eauto.
      * eapply wf_snd with (A := A) (B := B0); eauto.
      * eapply conv_eq; [eapply wf_exp_eq_snd_cong with (A := A) (B := B0); eauto|eauto|eauto].
  - destruct HEl as (? & ? & k & A & M1 & M2 & Hb & Hg). split; auto. split; auto. exists k, A, M1, M2. split; auto.
    destruct Hg as [(n & N & ? & ? & ? & ? & ?)|(b0 & c0 & ? & ?)].
    + left. exists n, N. repeat split; auto. eapply eq_trans; [apply eq_sym|]; eauto.
    + right. exists b0, c0. split; auto. eapply glu_ne_resp_exp; eauto.
  - destruct HEl as (? & ? & ? & b0 & c0 & ? & ?). split; auto. split; auto. split; auto.
    exists b0, c0. split; auto. eapply glu_ne_resp_exp; eauto.
Qed.

(* ---------- monotonicity under weakenings ---------- *)

Lemma typ_wk_compose : forall Δ Δ' Δ'' τ τ' T k, wk Δ' τ Δ -> wk Δ'' τ' Δ' -> wf_exp Δ (a_typ k) T ->
  wf_exp_eq Δ'' (a_typ k) (a_sub (a_sub T τ) τ') (a_sub T (a_compose τ τ')).
Proof. intros; eapply typ_sub_eq_compose; eauto with syn. Qed.

Lemma glu_ne_mono : forall Δ T M c Δ' τ k, glu_ne Δ T M c -> wk Δ' τ Δ -> wf_exp Δ (a_typ k) T -> wf_exp Δ T M ->
  glu_ne Δ' (a_sub T τ) (a_sub M τ) c.
Proof.
  unfold glu_ne; intros. assert (wk Δ'0 (a_compose τ τ0) Δ) by (eapply wk_comp; eauto).
  destruct (H _ _ H4) as (V & ? & ?). exists V; split; auto.
  eapply eq_trans; [eapply exp_sub_eq_compose; eauto with syn|].
  eapply conv_eq; eauto with syn. apply eq_sym. eapply typ_wk_compose; eauto.
Qed.

Lemma glu_ne_typ_mono : forall Δ T c Δ' τ k, glu_ne_typ k Δ T c -> wk Δ' τ Δ -> wf_exp Δ (a_typ k) T ->
  glu_ne_typ k Δ' (a_sub T τ) c.
Proof.
  unfold glu_ne_typ; intros. assert (wk Δ'0 (a_compose τ τ0) Δ) by (eapply wk_comp; eauto).
  destruct (H _ _ H3) as (V & ? & ?). exists V; split; auto.
  eapply eq_trans; [eapply typ_wk_compose; eauto|]; auto.
Qed.

Lemma rb_glu_mono : forall a m Δ A M Δ' τ k, rb_glu a m Δ A M -> wk Δ' τ Δ -> wf_exp Δ (a_typ k) A -> wf_exp Δ A M ->
  rb_glu a m Δ' (a_sub A τ) (a_sub M τ).
Proof.
  unfold rb_glu; intros. assert (wk Δ'0 (a_compose τ τ0) Δ) by (eapply wk_comp; eauto).
  destruct (H _ _ H4) as (W & ? & ?). exists W; split; auto.
  eapply eq_trans; [eapply exp_sub_eq_compose; eauto with syn|].
  eapply conv_eq; eauto with syn. apply eq_sym. eapply typ_wk_compose; eauto.
Qed.

Lemma nat_sub_eq : forall Δ Δ' τ, wf_sub Δ' Δ τ -> wf_exp_eq Δ' (a_typ 0) (a_sub a_nat τ) a_nat.
Proof. intros; eapply wf_exp_eq_nat_sub; eauto. Qed.

Lemma glu_nat_mono : forall Δ M m, glu_nat Δ M m -> wf_exp Δ a_nat M -> forall Δ' τ, wk Δ' τ Δ -> glu_nat Δ' (a_sub M τ) m.
Proof.
  induction 1; intros HM Δ' τ Hw; assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn; assert (wf_ctx Δ') by eauto with syn.
  - constructor. eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto with syn|constructor; eauto|eapply nat_sub_eq; eauto]|].
    eapply wf_exp_eq_zero_sub; eauto.
  - econstructor; eauto.
    + eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto with syn|constructor; eauto|eapply nat_sub_eq; eauto]|].
      eapply wf_exp_eq_succ_sub; eauto.
    + eapply conv; [eapply wf_exp_sub; eauto|constructor; eauto|eapply nat_sub_eq; eauto].
  - constructor; auto. eapply glu_ne_resp_typ with (k := 0); [eapply glu_ne_mono; eauto; constructor; eauto with syn|constructor; auto|].
    eapply nat_sub_eq; eauto.
Qed.

Lemma typ_q_ext : forall Δ Δ' Δ'' τ τ' A B N k, wf_sub Δ' Δ τ -> wf_sub Δ'' Δ' τ' -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp Δ'' (a_sub (a_sub A τ) τ') N ->
  wf_exp_eq Δ'' (a_typ k) (a_sub (a_sub B (Syntax.q τ)) (a_extend τ' N)) (a_sub B (a_extend (a_compose τ τ') N)).
Proof.
  intros. assert (wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
  eapply eq_trans; [eapply typ_sub_eq_compose; eauto with syn|].
  eapply typ_eq_sub2; eauto with syn. eapply q_ext; eauto.
Qed.


Lemma body_mono_aux : forall (IP : tpred) (IEl : epred) (OP : domain -> domain -> tpred) k Δ A B Δ' τ,
  (forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) ->
  (forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m) ->
  (forall Δ0 T0 M0 n, IEl Δ0 T0 M0 n -> forall k Δ T T', OP n n k Δ T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> OP n n k Δ T') ->
  wk Δ' τ Δ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  (forall Δ1 τ1 N n, wk Δ1 τ1 Δ -> IEl Δ1 (a_sub A τ1) N n -> OP n n k Δ1 (a_sub B (a_extend τ1 N))) ->
  (forall Δ'' τ' N n, wk Δ'' τ' Δ' -> IEl Δ'' (a_sub (a_sub A τ) τ') N n -> OP n n k Δ'' (a_sub (a_sub B (Syntax.q τ)) (a_extend τ' N))).
Proof.
  intros IP IEl OP k Δ A B Δ' τ HEt HEr HOr Hw HA HB HO Δ'' τ' N n Hw' HN.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (Hτ' : wf_sub Δ'' Δ' τ') by eauto with syn.
  assert (Hw2 : wk Δ'' (a_compose τ τ') Δ) by (eapply wk_comp; eauto).
  assert (HNt : wf_exp Δ'' (a_sub (a_sub A τ) τ') N) by eauto.
  assert (HN' : IEl Δ'' (a_sub A (a_compose τ τ')) N n) by (eapply HEr; eauto with syn; eapply typ_wk_compose; eauto).
  eapply HOr; [exact HN'|exact (HO _ _ _ _ Hw2 HN')| |].
  - eapply typ_sub; [eapply ext_typ; [exact Hτ'|eapply typ_sub; eauto|exact HNt]|eapply typ_sub; [eapply q_typ; eauto|exact HB]].
  - apply eq_sym. eapply typ_q_ext; eauto.
Qed.

Lemma pi_body_mono : forall (IP : tpred) (IEl : epred) (OP : domain -> domain -> tpred) k Δ T A B Δ' τ,
  (forall k Δ T Δ' τ, wk Δ' τ Δ -> IP k Δ T -> IP k Δ' (a_sub T τ)) ->
  (forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) ->
  (forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) ->
  (forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m) ->
  (forall Δ0 T0 M0 n, IEl Δ0 T0 M0 n -> forall k Δ T T', OP n n k Δ T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> OP n n k Δ T') ->
  wk Δ' τ Δ -> pi_body IP IEl OP k Δ T A B -> pi_body IP IEl OP k Δ' (a_sub T τ) (a_sub A τ) (a_sub B (Syntax.q τ)).
Proof.
  unfold pi_body; intros * HPm HPt HEt HEr HOr Hw (HT & HTe & HB & HIP & HO).
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (HA : wf_exp Δ (a_typ k) A) by eauto.
  split; [eapply typ_sub; eauto|split; [|split; [eapply typ_sub; eauto with syn|split; [eauto|]]]].
  - eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply wf_exp_eq_pi_sub; eauto.
  - eapply body_mono_aux; eauto.
Qed.

Lemma sigma_body_mono : forall (IP : tpred) (IEl : epred) (OP : domain -> domain -> tpred) k Δ T A B Δ' τ,
  (forall k Δ T Δ' τ, wk Δ' τ Δ -> IP k Δ T -> IP k Δ' (a_sub T τ)) ->
  (forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) ->
  (forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) ->
  (forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m) ->
  (forall Δ0 T0 M0 n, IEl Δ0 T0 M0 n -> forall k Δ T T', OP n n k Δ T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> OP n n k Δ T') ->
  wk Δ' τ Δ -> sigma_body IP IEl OP k Δ T A B -> sigma_body IP IEl OP k Δ' (a_sub T τ) (a_sub A τ) (a_sub B (Syntax.q τ)).
Proof.
  unfold sigma_body; intros * HPm HPt HEt HEr HOr Hw (HT & HTe & HB & HIP & HO).
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (HA : wf_exp Δ (a_typ k) A) by eauto.
  split; [eapply typ_sub; eauto|split; [|split; [eapply typ_sub; eauto with syn|split; [eauto|]]]].
  - eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply wf_exp_eq_sigma_sub; eauto.
  - eapply body_mono_aux; eauto.
Qed.

Lemma typ_univ_sub_eq : forall Δ Δ' τ j k, wf_sub Δ' Δ τ -> j < k -> wf_exp_eq Δ' (a_typ k) (a_sub (a_typ j) τ) (a_typ j).
Proof. intros; eapply lift_exp_eq; [eapply wf_exp_eq_typ_sub; eauto|lia]. Qed.

Lemma nat_typ_le : forall Δ k, wf_ctx Δ -> wf_exp Δ (a_typ k) a_nat.
Proof. intros; eapply lift_exp; [constructor; auto|lia]. Qed.

Lemma per_mono : forall i R P El a a', per i R P El a a' ->
  (forall k Δ T Δ' τ, wk Δ' τ Δ -> P k Δ T -> P k Δ' (a_sub T τ)) /\
  (forall Δ T M m Δ' τ, wk Δ' τ Δ -> El Δ T M m -> El Δ' (a_sub T τ) (a_sub M τ) m).
Proof.
  intro i; induction i as [i IHi] using lt_wf_ind; intros * H.
  unfold per in H; pc_ind H; unf.
  - (* univ *)
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (Hjk & HT & HTe).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      split; auto. split; [eapply typ_sub; eauto|]. eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply typ_univ_sub_eq; eauto.
    + intros Δ T M m Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & (k & Hjk & HT & HTe) & R' & P' & El' & HU & HP').
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      split; [eapply wf_exp_sub; eauto|]. split.
      * exists k. split; auto. split; [eapply typ_sub; eauto|]. eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply typ_univ_sub_eq; eauto.
      * exists R', P', El'. split; auto. destruct (proj1 (Ufam_iff _ _ _ _ _ _ _) HU) as [Hji Hp].
        destruct (IHi _ Hji _ _ _ _ _ Hp) as [HPm _]. eapply HPm; eauto.
  - (* nat *)
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (HT & HTe).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      split; [eapply typ_sub; eauto|]. eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply lift_exp_eq; [eapply nat_sub_eq; eauto|lia].
    + intros Δ T M m Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & (k & HT & HTe) & Hg).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      split; [eapply wf_exp_sub; eauto|]. split.
      * exists k. split; [eapply typ_sub; eauto|]. eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply lift_exp_eq; [eapply nat_sub_eq; eauto|lia].
      * eapply glu_nat_mono; eauto. eapply conv; eauto. apply nat_typ_le; eauto with syn.
  - (* pi *)
    destruct IHd as [IPm IElm].
    assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
    assert (HIEt : forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) by (eapply pc_El_typ; eauto).
    assert (HIEr : forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m)
      by (intros; eapply pc_El_resp_typ; eauto).
    assert (HOr : forall Δ0 T0 M0 n, IEl Δ0 T0 M0 n -> forall k Δ T T', OP n n k Δ T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> OP n n k Δ T').
    { intros. assert (Hn : IR n n) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hn) as (b & b' & ? & ?). eapply pc_P_resp; eauto. }
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (A & B0 & Hb).
      exists (a_sub A τ), (a_sub B0 (Syntax.q τ)). eapply pi_body_mono; eauto.
    + intros Δ T M f Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & Hf & k & A & B0 & Hb & Happ).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      pose proof Hb as (HT & HTe & HB & HIP & HO).
      assert (HA : wf_exp Δ (a_typ k) A) by eauto.
      assert (HMpi : wf_exp Δ (a_pi A B0) M) by (eapply conv; eauto; eapply wf_pi; eauto).
      split; [eapply wf_exp_sub; eauto|]. split; [auto|].
      exists k, (a_sub A τ), (a_sub B0 (Syntax.q τ)). split; [eapply pi_body_mono; eauto|].
      intros Δ'' τ' N n Hw' HN.
      assert (Hτ' : wf_sub Δ'' Δ' τ') by eauto with syn.
      assert (Hw2 : wk Δ'' (a_compose τ τ') Δ) by (eapply wk_comp; eauto).
      assert (HNt : wf_exp Δ'' (a_sub (a_sub A τ) τ') N) by eauto.
      assert (HN' : IEl Δ'' (a_sub A (a_compose τ τ')) N n) by (eapply HIEr; eauto with syn; eapply typ_wk_compose; eauto).
      assert (HNt' : wf_exp Δ'' (a_sub A (a_compose τ τ')) N) by eauto.
      destruct (Happ _ _ _ _ Hw2 HN') as (fn & Efn & HOn).
      exists fn. split; auto.
      assert (Hn : IR n n) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hn) as (b & b' & Eb & Eb').
      pose proof (Hcod _ _ _ _ Hn Eb Eb') as Dn.
      assert (Hσ : wf_sub Δ'' Δ (a_compose τ τ')) by eauto with syn.
      assert (HM2 : wf_exp Δ'' (a_sub (a_pi A B0) (a_compose τ τ')) (a_sub (a_sub M τ) τ')) by (eapply exp_sub2_typ; eauto; eapply wf_pi; eauto).
      eapply pc_El_resp_typ; [exact Dn| | |].
      * eapply pc_El_resp_exp; [exact Dn|exact HOn| |].
        -- eapply app_typ_gen; eauto.
        -- eapply app_eq_gen; [eauto|eauto|eauto|apply eq_sym; eapply exp_sub_eq_compose'; eauto; eapply wf_pi; eauto|eauto|apply exp_eq_refl; eauto].
      * eapply typ_sub; [eapply ext_typ; [exact Hτ'|eapply typ_sub; eauto|exact HNt]|eapply typ_sub; [eapply q_typ; eauto|exact HB]].
      * apply eq_sym. eapply typ_q_ext; eauto.
  - (* sigma *)
    destruct IHd as [IPm IElm].
    assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
    assert (HIEt : forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) by (eapply pc_El_typ; eauto).
    assert (HIEr : forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m)
      by (intros; eapply pc_El_resp_typ; eauto).
    assert (HOr : forall Δ0 T0 M0 n, IEl Δ0 T0 M0 n -> forall k Δ T T', OP n n k Δ T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> OP n n k Δ T').
    { intros. assert (Hn : IR n n) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hn) as (b & b' & ? & ?). eapply pc_P_resp; eauto. }
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (A & B0 & Hb).
      exists (a_sub A τ), (a_sub B0 (Syntax.q τ)). eapply sigma_body_mono; eauto.
    + intros Δ T M p Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & Hp & k & A & B0 & Hb & p1 & p2 & Ep1 & Ep2 & HI & HO').
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      pose proof Hb as (HT & HTe & HB & HIP & HO).
      assert (HA : wf_exp Δ (a_typ k) A) by eauto.
      assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
      assert (HBτ : wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B0 (Syntax.q τ))) by eauto with syn.
      assert (HMsg : wf_exp Δ (a_sigma A B0) M) by (eapply conv; eauto; eapply wf_sigma; eauto).
      assert (HMτ : wf_exp Δ' (a_sigma (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
      { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_sigma; eauto|eapply sigma_typ_sub; eauto]. }
      assert (Hfst : wf_exp Δ' (a_sub A τ) (a_fst (a_sub M τ))) by (eapply wf_fst; eauto).
      assert (Hfst_eq : wf_exp_eq Δ' (a_sub A τ) (a_sub (a_fst M) τ) (a_fst (a_sub M τ))) by (eapply wf_exp_eq_fst_sub; eauto).
      split; [eapply wf_exp_sub; eauto|]. split; [auto|].
      exists k, (a_sub A τ), (a_sub B0 (Syntax.q τ)). split; [eapply sigma_body_mono; eauto|].
      exists p1, p2. split; auto. split; auto. split.
      * eapply pc_El_resp_exp; [exact Hd|eapply IElm; eauto|eauto|eauto].
      * assert (Hn : IR p1 p1) by (eapply pc_El_R; eauto). destruct (Hex _ _ Hn) as (b & b' & Eb & Eb').
        pose proof (Hcod _ _ _ _ Hn Eb Eb') as Dn.
        destruct (IHcod _ _ _ _ Hn Eb Eb') as [_ HOm].
        assert (Hfst0 : wf_exp Δ A (a_fst M)) by (eapply wf_fst; eauto).
        assert (HB1 : wf_exp Δ' (a_typ k) (a_sub B0 (a_extend τ (a_fst (a_sub M τ))))) by (eapply typ_sub; eauto; eapply ext_typ; eauto).
        assert (E1 : wf_exp_eq Δ' (a_typ k) (a_sub (a_sub B0 (a_extend a_id (a_fst M))) τ) (a_sub B0 (a_extend τ (a_fst (a_sub M τ))))).
        { eapply eq_trans; [eapply typ_sub_eq_compose; eauto using id_ext_typ|].
          eapply typ_eq_sub2; eauto with syn.
          eapply wf_sub_eq_trans; [eapply id_ext_compose; eauto|].
          eapply wf_sub_eq_extend_cong; eauto with syn. }
        eapply pc_El_resp_typ; [exact Dn| | |].
        -- eapply pc_El_resp_exp; [exact Dn|eapply pc_El_resp_typ; [exact Dn|eapply HOm; eauto|exact HB1|exact E1]| |].
           ++ eapply conv; [eapply wf_snd with (A := a_sub A τ) (B := a_sub B0 (Syntax.q τ)); eauto|exact HB1|eapply typ_q_id_ext; eauto].
           ++ eapply wf_exp_eq_snd_sub; eauto.
        -- eapply typ_sub; eauto with syn.
        -- apply eq_sym. eapply typ_q_id_ext; eauto.
  - (* eq *)
    destruct IHd as [IPm IElm].
    assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
    assert (Hbody : forall k Δ T A M1 M2 Δ' τ, wk Δ' τ Δ -> eq_body IP a m1 m2 k Δ T A M1 M2 ->
                      eq_body IP a m1 m2 k Δ' (a_sub T τ) (a_sub A τ) (a_sub M1 τ) (a_sub M2 τ)).
    { unfold eq_body; intros * Hw (HT & HTe & HIP & HM1 & HM2 & Hr1 & Hr2).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
      repeat split; eauto with syn.
      - eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply wf_exp_eq_eq_sub; eauto.
      - eapply rb_glu_mono; eauto.
      - eapply rb_glu_mono; eauto. }
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (A & M1 & M2 & Hb).
      exists (a_sub A τ), (a_sub M1 τ), (a_sub M2 τ). eapply Hbody; eauto.
    + intros Δ T M m Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & Hm & k & A & M1 & M2 & Hb & Hg).
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      split; [eapply wf_exp_sub; eauto|]. split; [auto|].
      exists k, (a_sub A τ), (a_sub M1 τ), (a_sub M2 τ). split; [eapply Hbody; eauto|].
      pose proof Hb as (HT & HTe & HIP & HM1 & HM2 & _ & _).
      assert (HA : wf_exp Δ (a_typ k) A) by eauto.
      destruct Hg as [(n & N & -> & HMN & HN1 & HN2 & HIN)|(b0 & c0 & -> & Hgn)].
      * left. exists n, (a_sub N τ). split; auto.
        assert (HN : wf_exp Δ A N) by (eapply pc_El_typ; eauto).
        assert (HTE : wf_exp_eq Δ (a_typ k) T (a_eq A N N)).
        { eapply eq_trans; [eauto|]. eapply wf_exp_eq_eq_cong; [eapply exp_eq_refl; eauto|apply eq_sym; auto|apply eq_sym; auto]. }
        split; [|split; [eapply wf_exp_eq_sub_cong; eauto with syn|split; [eapply wf_exp_eq_sub_cong; eauto with syn|eapply IElm; eauto]]].
        eapply eq_trans; [eapply wf_exp_eq_sub_cong; eauto with syn|].
        eapply conv_eq; [eapply wf_exp_eq_refl_sub; eauto| |]; eauto with syn.
        eapply typ_eq_sub1; eauto. apply eq_sym; auto.
      * right. exists b0, c0. split; auto. eapply glu_ne_mono; eauto.
  - (* neut *)
    split.
    + intros k Δ T Δ' τ Hw HPk. apply HP; apply HP in HPk; unfold_glu. destruct HPk as (HT & HG).
      split; [eauto with syn|]. eapply glu_ne_typ_mono; eauto.
    + intros Δ T M m Δ' τ Hw HEl. apply HE; apply HE in HEl; unfold_glu.
      destruct HEl as (HM & (k & HT & HG) & Hpn & b0 & c0 & -> & Hgn).
      split; [eauto with syn|]. split; [exists k; split; [eauto with syn|eapply glu_ne_typ_mono; eauto]|].
      split; auto. exists b0, c0. split; auto. eapply glu_ne_mono; eauto.
Qed.

(* ===================== Real ===================== *)

Definition real_prop (a : domain) (R : rel) (P : tpred) (El : epred) : Prop :=
  (forall k Δ T, P k Δ T -> forall Δ' τ, wk Δ' τ Δ -> exists V, read_typ (length Δ') a V /\ wf_exp_eq Δ' (a_typ k) (a_sub T τ) (nf_to_exp V)) /\
  (forall Δ T M m, El Δ T M m -> forall Δ' τ, wk Δ' τ Δ -> exists W, read_nf (length Δ') (d_dom a m) W /\ wf_exp_eq Δ' (a_sub T τ) (a_sub M τ) (nf_to_exp W)) /\
  (forall k Δ T M c, P k Δ T -> wf_exp Δ T M -> per_bot c c -> glu_ne Δ T M c -> El Δ T M (d_neut a c)).

Lemma per_bot_app : forall c c' d d', per_bot c c' -> per_top d d' -> per_bot (d_app c d) (d_app c' d').
Proof. unfold per_bot, per_top; intros. destruct (H s) as (V & ? & ?). destruct (H0 s) as (W & ? & ?). eauto with dom. Qed.
Lemma per_bot_fst : forall c c', per_bot c c' -> per_bot (d_fst c) (d_fst c').
Proof. unfold per_bot; intros. destruct (H s) as (V & ? & ?). eauto with dom. Qed.
Lemma per_bot_snd : forall c c', per_bot c c' -> per_bot (d_snd c) (d_snd c').
Proof. unfold per_bot; intros. destruct (H s) as (V & ? & ?). eauto with dom. Qed.

(* the generic variable *)
Lemma glu_var0 : forall (a : domain) (P : tpred) (El : epred) k Δ A,
  (forall k Δ T Δ' τ, wk Δ' τ Δ -> P k Δ T -> P k Δ' (a_sub T τ)) ->
  (forall k Δ T M c, P k Δ T -> wf_exp Δ T M -> per_bot c c -> glu_ne Δ T M c -> El Δ T M (d_neut a c)) ->
  (forall k Δ T, P k Δ T -> wf_exp Δ (a_typ k) T) ->
  P k Δ A -> El (A :: Δ) (a_sub A a_weaken) (a_var 0) (d_neut a (d_var (length Δ))).
Proof.
  intros * Hm Hn Ht HP.
  assert (HA : wf_exp Δ (a_typ k) A) by eauto.
  assert (Hw : wk (A :: Δ) a_weaken Δ) by (eapply wk_p; eauto).
  eapply Hn; [eapply Hm; eauto|eapply var0_typ; eauto|apply per_bot_var|].
  intros Δ3 τ3 Hw3. destruct (wk_var _ _ _ Hw3 0 (a_sub A a_weaken) (here _ _)) as [_ HE].
  exists (ne_var (length Δ3 - length Δ - 1)). split; [constructor|].
  replace (length Δ3 - length Δ - 1) with (0 + (length Δ3 - length (A :: Δ))) by (simpl; lia). exact HE.
Qed.

(* ----- neutral types ----- *)
Lemma real_neut : forall R P El b c c', per_bot c c' ->
  rel_iff R per_ne -> tpred_iff P (neut_P c) -> epred_iff El (neut_El c) -> real_prop (d_neut b c) R P El.
Proof.
  unfold real_prop; unf; intros * Hc HR HP HE. split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (HT & HG). destruct (HG _ _ Hw) as (V & ? & ?).
    exists (nf_neut V). split; [econstructor; eauto|auto].
  - intros Δ T M m HEl Δ' τ Hw. apply HE in HEl as (HM & _ & _ & b0 & c0 & -> & Hg).
    destruct (Hg _ _ Hw) as (V & ? & ?). exists (nf_neut V). split; [econstructor; eauto|auto].
  - intros k Δ T M c0 HPk HM Hb Hg. apply HE. unfold neut_El. split; auto. split; [exists k; apply HP; auto|]. split; [unfold per_ne; exists (d_neut b c), (d_neut b c), c0, c0; auto|]. exists (d_neut b c), c0; auto.
Qed.

(* ----- natural numbers ----- *)
Lemma glu_nat_real : forall Δ M m, glu_nat Δ M m -> wf_exp Δ a_nat M -> forall Δ' τ, wk Δ' τ Δ ->
  exists W, read_nf (length Δ') (d_dom d_nat m) W /\ wf_exp_eq Δ' a_nat (a_sub M τ) (nf_to_exp W).
Proof.
  induction 1; intros HM Δ' τ Hw; assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn; assert (wf_ctx Δ') by eauto with syn.
  - exists nf_zero. split; [constructor|].
    eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto with syn|constructor; eauto|eapply nat_sub_eq; eauto]|].
    eapply wf_exp_eq_zero_sub; eauto.
  - destruct (IHglu_nat H0 _ _ Hw) as (W & ? & ?). exists (nf_succ W). split; [constructor; auto|].
    eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_cong; eauto with syn|constructor; eauto|eapply nat_sub_eq; eauto]|].
    eapply eq_trans; [eapply wf_exp_eq_succ_sub; eauto|]. apply wf_exp_eq_succ_cong; auto.
  - destruct (H0 _ _ Hw) as (V & ? & ?). exists (nf_neut V). split; [constructor; auto|].
    eapply conv_eq; eauto; [constructor; eauto|eapply nat_sub_eq; eauto].
Qed.

Lemma real_nat : forall R P El, rel_iff R per_nat -> tpred_iff P nat_P -> epred_iff El nat_El -> real_prop d_nat R P El.
Proof.
  unfold real_prop; unf; intros * HR HP HE. split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (HT & HTe). assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    exists nf_nat. split; [constructor|]. simpl.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply lift_exp_eq; [eapply nat_sub_eq; eauto|lia].
  - intros Δ T M m HEl Δ' τ Hw. apply HE in HEl as (HM & (k & HT & HTe) & Hg). assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    assert (HMn : wf_exp Δ a_nat M) by (eapply conv; eauto; apply nat_typ_le; eauto with syn).
    destruct (glu_nat_real _ _ _ Hg HMn _ _ Hw) as (W & ? & ?). exists W. split; auto.
    eapply conv_eq; [eauto|eapply typ_sub; eauto|]. apply eq_sym.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply lift_exp_eq; [eapply nat_sub_eq; eauto|lia].
  - intros k Δ T M c HPk HM Hb Hg. apply HE. pose proof HPk as HPk'. apply HP in HPk as (HT & HTe).
    split; auto. split; [exists k; split; auto|]. constructor; auto.
    eapply glu_ne_resp_typ; [exact Hg|apply nat_typ_le; eauto with syn|exact HTe].
Qed.

(* ----- universes ----- *)
Lemma real_univ : forall i j R P El, j < i ->
  (forall R' P' El' x y, per j R' P' El' x y -> real_prop x R' P' El') ->
  rel_iff R (univ_R (Ufam i) j) -> tpred_iff P (univ_P j) -> epred_iff El (univ_El (Ufam i) j) -> real_prop (d_univ j) R P El.
Proof.
  unfold real_prop; unf; intros * Hj IH HR HP HE. split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (Hjk & HT & HTe). assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    exists (nf_typ j). split; [constructor|]. simpl.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply typ_univ_sub_eq; eauto.
  - intros Δ T M m HEl Δ' τ Hw. apply HE in HEl as (HM & (k & Hjk & HT & HTe) & R' & P' & El' & HU & HP').
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    apply Ufam_iff in HU as [_ HU]. destruct (IH _ _ _ _ _ HU) as (Ha & _ & _).
    destruct (Ha _ _ _ HP' _ _ Hw) as (V & ? & ?). exists V. split; [constructor; auto|].
    eapply conv_eq_univ_r; [eauto|eapply typ_sub; eauto|].
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply typ_univ_sub_eq; eauto.
  - intros k Δ T M c HPk HM Hb Hg. apply HE. pose proof HPk as HPk'. apply HP in HPk as (Hjk & HT & HTe).
    split; auto. split; [exists k; split; auto|].
    exists per_ne, (neut_P c), (neut_El c). split.
    + apply Ufam_iff. split; auto. eapply pc_neut; eauto with dom.
    + split; [eapply conv_univ; eauto|]. intros Δ' τ Hw. destruct (Hg _ _ Hw) as (V & ? & ?). exists V. split; auto.
      assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      eapply conv_eq_univ; eauto. eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply typ_univ_sub_eq; eauto.
Qed.

(* ----- identity types ----- *)
Lemma real_eq : forall i a a' m1 m1' m2 m2' IR IP IEl R P El, per i IR IP IEl a a' -> real_prop a IR IP IEl ->
  IR m1 m1' -> IR m2 m2' ->
  rel_iff R (per_eq IR m1 m2) -> tpred_iff P (eq_P IP a m1 m2) -> epred_iff El (eq_El R IP IEl a m1 m2) ->
  real_prop (d_eq a m1 m2) R P El.
Proof.
  unfold real_prop; unf; intros * Hd (IHa & IHb & IHc) Hm1 Hm2 HR HP HE.
  assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
  split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (A & M1 & M2 & HT & HTe & HIP & HM1 & HM2 & Hr1 & Hr2).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & ? & ?).
    destruct (Hr1 _ _ Hw) as (W1 & ? & ?). destruct (Hr2 _ _ Hw) as (W2 & ? & ?).
    exists (nf_eq VA W1 W2). split; [econstructor; eauto|]. simpl.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
    eapply wf_exp_eq_eq_cong; eauto.
  - intros Δ T M m HEl Δ' τ Hw. apply HE in HEl as (HM & Hmm & k & A & M1 & M2 & (HT & HTe & HIP & HM1 & HM2 & Hr1 & Hr2) & Hg).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & ? & ?).
    destruct Hg as [(n & N & -> & HMN & HN1 & HN2 & HIN)|(b0 & c0 & -> & Hgn)].
    + destruct (IHb _ _ _ _ HIN _ _ Hw) as (WN & ? & ?).
      assert (HN : wf_exp Δ A N) by (eapply pc_El_typ; eauto).
      exists (nf_refl VA WN). split; [econstructor; eauto|]. simpl.
      assert (HTE : wf_exp_eq Δ (a_typ k) T (a_eq A N N)).
      { eapply eq_trans; [eauto|]. eapply wf_exp_eq_eq_cong; [eapply exp_eq_refl; eauto|apply eq_sym; auto|apply eq_sym; auto]. }
      assert (HTE' : wf_exp_eq Δ' (a_typ k) (a_sub T τ) (a_eq (a_sub A τ) (a_sub N τ) (a_sub N τ))).
      { eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply wf_exp_eq_eq_sub; eauto. }
      eapply eq_trans; [eapply wf_exp_eq_sub_cong; eauto with syn|].
      eapply conv_eq; [|eapply typ_sub; eauto|apply eq_sym; exact HTE'].
      eapply eq_trans; [|eapply wf_exp_eq_refl_cong; eauto].
      eapply conv_eq; [eapply wf_exp_eq_refl_sub; eauto| |eapply wf_exp_eq_eq_sub; eauto].
      eapply wf_eq; eauto with syn.
    + destruct (Hgn _ _ Hw) as (V & ? & ?). exists (nf_neut V). split; [econstructor; eauto|auto].
  - intros k Δ T M c HPk HM Hb Hg. apply HE. pose proof HPk as HPk'. apply HP in HPk as (A & M1 & M2 & Hb0).
    split; auto. split; [apply HR; constructor; auto|]. exists k, A, M1, M2. split; auto.
    right. exists (d_eq a m1 m2), c. auto.
Qed.

(* ----- Π ----- *)
Lemma typ_ext_compose : forall Δ Δ' Δ'' τ τ' A B N k, wf_sub Δ' Δ τ -> wf_sub Δ'' Δ' τ' -> wf_exp Δ (a_typ k) A ->
  wf_exp (A :: Δ) (a_typ k) B -> wf_exp Δ' (a_sub A τ) N ->
  wf_exp_eq Δ'' (a_typ k) (a_sub (a_sub B (a_extend τ N)) τ') (a_sub B (a_extend (a_compose τ τ') (a_sub N τ'))).
Proof.
  intros. eapply eq_trans; [eapply typ_sub_eq_compose; eauto with syn|].
  eapply typ_eq_sub2; eauto with syn. eapply wf_sub_eq_extend_compose; eauto.
Qed.

Lemma real_pi : forall i a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El,
  per i IR IP IEl a a' -> real_prop a IR IP IEl ->
  (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> per i (OR c c') (OP c c') (OEl c c') b b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> real_prop b (OR c c') (OP c c') (OEl c c')) ->
  rel_iff R (pi_R IR OR) -> tpred_iff P (pi_P IP IEl OP) -> epred_iff El (pi_El R IP IEl OP OEl) ->
  per i R P El (d_pi a ρ B) (d_pi a' ρ' B') ->
  real_prop (d_pi a ρ B) R P El.
Proof.
  intros * Hd (IHa & IHb & IHc) Hex Hcod IHcod HR HP HE Hall. unfold real_prop; unf.
  destruct (per_mono _ _ _ _ _ _ Hd) as [HIPm _].
  assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
  assert (HIEt : forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) by (eapply pc_El_typ; eauto).
  assert (HIER : forall Δ T M m, IEl Δ T M m -> IR m m) by (eapply pc_El_R; eauto).
  assert (HIEr : forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m)
    by (intros; eapply pc_El_resp_typ; eauto).
  assert (Hvar : forall k Δ A, IP k Δ A -> IEl (A :: Δ) (a_sub A a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { intros. eapply glu_var0; eauto. }
  (* generic setup *)
  assert (Hgen : forall k Δ A B0 Δ' τ, wk Δ' τ Δ -> IP k Δ A -> wf_exp (A :: Δ) (a_typ k) B0 ->
            wk (a_sub A τ :: Δ') (a_compose τ a_weaken) Δ /\
            IEl (a_sub A τ :: Δ') (a_sub A (a_compose τ a_weaken)) (a_var 0) (d_neut a (d_var (length Δ')))).
  { intros * Hw HIP HB0. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    split; [eapply wk_extend; eauto|].
    eapply HIEr; [eapply Hvar; eauto| |].
    - eapply typ_sub; eauto with syn.
    - eapply typ_sub_eq_compose; eauto with syn. }
  split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (A & B0 & (HT & HTe & HB0 & HIP & HO)).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    destruct (Hgen _ _ _ _ _ _ Hw HIP HB0) as [Hw1 Hv].
    pose proof (HO _ _ _ _ Hw1 Hv) as HOv.
    assert (Hc0 : IR (d_neut a (d_var (length Δ'))) (d_neut a (d_var (length Δ')))) by eauto.
    destruct (Hex _ _ Hc0) as (b & b' & Eb & Eb').
    destruct (IHcod _ _ _ _ Hc0 Eb Eb') as (IHa' & _ & _).
    destruct (IHa' _ _ _ HOv _ _ (wk_refl (a_sub A τ :: Δ') ltac:(eauto with syn))) as (VB & HrB & HeB).
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & HrA & HeA).
    exists (nf_pi VA VB). split; [econstructor; eauto|]. simpl.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply eq_trans; [eapply wf_exp_eq_pi_sub; eauto|].
    eapply wf_exp_eq_pi_cong; eauto.
    eapply eq_trans; [|exact HeB]. apply eq_sym. apply typ_id_sub. simpl. eapply typ_sub; eauto with syn.
  - intros Δ T M f HEl Δ' τ Hw. apply HE in HEl as (HM & Hf & k & A & B0 & (HT & HTe & HB0 & HIP & HO) & Happ).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    assert (HBτ : wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B0 (Syntax.q τ))) by eauto with syn.
    destruct (Hgen _ _ _ _ _ _ Hw HIP HB0) as [Hw1 Hv].
    destruct (Happ _ _ _ _ Hw1 Hv) as (fn & Efn & HOv).
    assert (Hc0 : IR (d_neut a (d_var (length Δ'))) (d_neut a (d_var (length Δ')))) by eauto.
    destruct (Hex _ _ Hc0) as (b & b' & Eb & Eb').
    destruct (IHcod _ _ _ _ Hc0 Eb Eb') as (_ & IHb' & _).
    destruct (IHb' _ _ _ _ HOv _ _ (wk_refl (a_sub A τ :: Δ') ltac:(eauto with syn))) as (WB & HrB & HeB).
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & HrA & HeA).
    exists (nf_fn VA WB). split; [econstructor; eauto|]. simpl.
    assert (Hw1s : wf_sub (a_sub A τ :: Δ') Δ (a_compose τ a_weaken)) by eauto with syn.
    assert (HMpi : wf_exp Δ (a_pi A B0) M) by (eapply conv; eauto; eapply wf_pi; eauto).
    assert (HMτ : wf_exp Δ' (a_pi (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
    { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_pi; eauto|eapply pi_typ_sub; eauto]. }
    assert (Hv0 : wf_exp (a_sub A τ :: Δ') (a_sub A (a_compose τ a_weaken)) (a_var 0)) by eauto.
    assert (Happt : wf_exp (a_sub A τ :: Δ') (a_sub B0 (Syntax.q τ)) (a_app (a_sub M (a_compose τ a_weaken)) (a_var 0))).
    { eapply app_typ_gen; eauto. eapply wf_exp_sub; eauto. }
    assert (Hbody : wf_exp_eq (a_sub A τ :: Δ') (a_sub B0 (Syntax.q τ)) (a_app (a_sub (a_sub M τ) a_weaken) (a_var 0)) WB).
    { eapply eq_trans.
      - eapply app_eq_gen; [eauto|eauto|eauto| |eauto|apply exp_eq_refl; eauto].
        eapply exp_sub_eq_compose'; eauto with syn.
      - eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_id; eauto|].
        eapply conv_eq; [exact HeB|eauto|apply typ_id_sub; eauto]. }
    eapply conv_eq; [|eapply typ_sub; eauto|apply eq_sym; eapply eq_trans; [eapply typ_eq_sub1; eauto|eapply pi_typ_sub; eauto]].
    eapply eq_trans; [eapply wf_exp_eq_pi_eta; eauto|].
    eapply wf_exp_eq_fn_cong; eauto.
  - intros k Δ T M c HPk HM Hb Hg. apply HE. pose proof HPk as HPk'. apply HP in HPk as (A & B0 & Hbody).
    pose proof Hbody as (HT & HTe & HB0 & HIP & HO).
    assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HMpi : wf_exp Δ (a_pi A B0) M) by (eapply conv; eauto; eapply wf_pi; eauto).
    split; auto. split.
    { destruct (per_real _ _ _ _ _ _ (per_refl_l _ _ _ _ _ _ Hall)) as (_ & Hb2 & _). auto. }
    exists k, A, B0. split; auto.
    intros Δ' τ N n Hw HN.
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    assert (Hn : IR n n) by eauto. destruct (Hex _ _ Hn) as (bn & bn' & Ebn & Ebn').
    exists (d_neut bn (d_app c (d_dom a n))). split; [econstructor; eauto|].
    destruct (IHcod _ _ _ _ Hn Ebn Ebn') as (_ & _ & IHc').
    assert (HNt : wf_exp Δ' (a_sub A τ) N) by eauto.
    eapply IHc'; [apply HO; eauto|eapply pi_app_typ; eauto|apply per_bot_app; auto|].
    { destruct (per_real _ _ _ _ _ _ (per_refl_l _ _ _ _ _ _ Hd)) as (_ & _ & Hm3). auto. }
    intros Δ'' τ' Hw'.
    assert (Hτ' : wf_sub Δ'' Δ' τ') by eauto with syn.
    assert (Hw2 : wk Δ'' (a_compose τ τ') Δ) by (eapply wk_comp; eauto).
    destruct (Hg _ _ Hw2) as (V & HrV & HeV).
    destruct (IHb _ _ _ _ HN _ _ Hw') as (WN & HrN & HeN).
    exists (ne_app V WN). split; [constructor; auto|]. simpl.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    assert (HMτ : wf_exp Δ' (a_pi (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
    { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_pi; eauto with syn|eapply pi_typ_sub; eauto]. }
    assert (Hσ : wf_sub Δ'' Δ (a_compose τ τ')) by eauto with syn.
    assert (HNτ' : wf_exp Δ'' (a_sub A (a_compose τ τ')) (a_sub N τ')) by (eapply conv; [eapply wf_exp_sub; eauto|eapply typ_sub; eauto|eapply typ_sub_eq_compose; eauto]).
    assert (HB1 : wf_exp Δ'' (a_typ k) (a_sub B0 (a_extend (a_compose τ τ') (a_sub N τ')))) by (eapply typ_sub; [eapply ext_typ; eauto|exact HB0]).
    assert (E1 : wf_exp_eq Δ'' (a_sub B0 (a_extend (a_compose τ τ') (a_sub N τ'))) (a_sub (a_app (a_sub M τ) N) τ') (a_app (a_sub (a_sub M τ) τ') (a_sub N τ'))).
    { eapply conv_eq; [eapply wf_exp_eq_app_sub with (A := a_sub A τ) (B := a_sub B0 (Syntax.q τ)); eauto with syn|exact HB1|eapply typ_q_ext; eauto; eapply wf_exp_sub; eauto]. }
    assert (E2 : wf_exp_eq Δ'' (a_sub B0 (a_extend (a_compose τ τ') (a_sub N τ'))) (a_app (a_sub (a_sub M τ) τ') (a_sub N τ')) (a_app V WN)).
    { eapply app_eq_gen; [exact Hσ|exact HA|exact HB0| |exact HNτ'|].
      - eapply eq_trans; [eapply exp_sub_eq_compose' with (i := k); [exact Hτ'|exact Hτ|eapply wf_pi; eauto|exact HMpi]|].
        eapply conv_eq; [exact HeV|eapply typ_sub; eauto; eapply wf_pi; eauto|]. eapply typ_eq_sub1; eauto.
      - eapply conv_eq; [exact HeN|eapply typ_sub; eauto|eapply typ_sub_eq_compose; eauto]. }
    eapply conv_eq; [eapply eq_trans; [exact E1|exact E2]| |apply eq_sym; eapply typ_ext_compose; eauto].
    eapply typ_sub; [exact Hτ'|]. eapply typ_sub; [eapply ext_typ; eauto|exact HB0].
Qed.

(* ----- Σ ----- *)
Lemma typ_id_fst_sub : forall Δ Δ' τ A B M k, wf_sub Δ' Δ τ -> wf_exp Δ (a_typ k) A -> wf_exp (A :: Δ) (a_typ k) B ->
  wf_exp Δ (a_sigma A B) M ->
  wf_exp_eq Δ' (a_typ k) (a_sub (a_sub B (a_extend a_id (a_fst M))) τ) (a_sub B (a_extend τ (a_fst (a_sub M τ)))).
Proof.
  intros. assert (Hfst0 : wf_exp Δ A (a_fst M)) by (eapply wf_fst; eauto).
  eapply eq_trans; [eapply typ_sub_eq_compose; eauto using id_ext_typ|].
  eapply typ_eq_sub2; eauto with syn.
  eapply wf_sub_eq_trans; [eapply id_ext_compose; eauto|].
  eapply wf_sub_eq_extend_cong; eauto with syn. eapply wf_exp_eq_fst_sub; eauto.
Qed.

Lemma real_sigma : forall i a a' ρ ρ' B B' IR IP IEl OR OP OEl R P El,
  per i IR IP IEl a a' -> real_prop a IR IP IEl ->
  (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> per i (OR c c') (OP c c') (OEl c c') b b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> real_prop b (OR c c') (OP c c') (OEl c c')) ->
  rel_iff R (sigma_R IR OR) -> tpred_iff P (sigma_P IP IEl OP) -> epred_iff El (sigma_El R IP IEl OP OEl) ->
  per i R P El (d_sigma a ρ B) (d_sigma a' ρ' B') ->
  real_prop (d_sigma a ρ B) R P El.
Proof.
  intros * Hd (IHa & IHb & IHc) Hex Hcod IHcod HR HP HE Hall. unfold real_prop; unf.
  destruct (per_mono _ _ _ _ _ _ Hd) as [HIPm _].
  assert (HIPt : forall k Δ T, IP k Δ T -> wf_exp Δ (a_typ k) T) by (eapply pc_P_typ; eauto).
  assert (HIEt : forall Δ T M m, IEl Δ T M m -> wf_exp Δ T M) by (eapply pc_El_typ; eauto).
  assert (HIER : forall Δ T M m, IEl Δ T M m -> IR m m) by (eapply pc_El_R; eauto).
  assert (HIEr : forall Δ T T' M m k, IEl Δ T M m -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' -> IEl Δ T' M m)
    by (intros; eapply pc_El_resp_typ; eauto).
  assert (Hvar : forall k Δ A, IP k Δ A -> IEl (A :: Δ) (a_sub A a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { intros. eapply glu_var0; eauto. }
  assert (Hgen : forall k Δ A B0 Δ' τ, wk Δ' τ Δ -> IP k Δ A -> wf_exp (A :: Δ) (a_typ k) B0 ->
            wk (a_sub A τ :: Δ') (a_compose τ a_weaken) Δ /\
            IEl (a_sub A τ :: Δ') (a_sub A (a_compose τ a_weaken)) (a_var 0) (d_neut a (d_var (length Δ')))).
  { intros * Hw HIP HB0. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    split; [eapply wk_extend; eauto|].
    eapply HIEr; [eapply Hvar; eauto| |].
    - eapply typ_sub; eauto with syn.
    - eapply typ_sub_eq_compose; eauto with syn. }
  (* the codomain type at the generic variable *)
  assert (Hcodv : forall k Δ A B0 Δ' τ, wk Δ' τ Δ -> IP k Δ A -> wf_exp (A :: Δ) (a_typ k) B0 ->
            (forall Δ' τ N n, wk Δ' τ Δ -> IEl Δ' (a_sub A τ) N n -> OP n n k Δ' (a_sub B0 (a_extend τ N))) ->
            exists b VB, eval_exp B (extend_env ρ (d_neut a (d_var (length Δ')))) b /\ read_typ (S (length Δ')) b VB /\
              wf_exp_eq (a_sub A τ :: Δ') (a_typ k) (a_sub B0 (Syntax.q τ)) (nf_to_exp VB)).
  { intros * Hw HIP HB0 HO. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    destruct (Hgen _ _ _ _ _ _ Hw HIP HB0) as [Hw1 Hv].
    pose proof (HO _ _ _ _ Hw1 Hv) as HOv.
    assert (Hc0 : IR (d_neut a (d_var (length Δ'))) (d_neut a (d_var (length Δ')))) by eauto.
    destruct (Hex _ _ Hc0) as (b & b' & Eb & Eb').
    destruct (IHcod _ _ _ _ Hc0 Eb Eb') as (IHa' & _ & _).
    destruct (IHa' _ _ _ HOv _ _ (wk_refl (a_sub A τ :: Δ') ltac:(eauto with syn))) as (VB & HrB & HeB).
    exists b, VB. split; auto. split; auto.
    eapply eq_trans; [|exact HeB]. apply eq_sym. apply typ_id_sub. eapply typ_sub; eauto with syn. }
  split; [|split].
  - intros k Δ T HPk Δ' τ Hw. apply HP in HPk as (A & B0 & (HT & HTe & HB0 & HIP & HO)).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    destruct (Hcodv _ _ _ _ _ _ Hw HIP HB0 HO) as (b & VB & Eb & HrB & HeB).
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & HrA & HeA).
    exists (nf_sigma VA VB). split; [econstructor; eauto|]. simpl.
    eapply eq_trans; [eapply typ_eq_sub1; eauto|]. eapply eq_trans; [eapply wf_exp_eq_sigma_sub; eauto|].
    eapply wf_exp_eq_sigma_cong; eauto.
  - intros Δ T M p HEl Δ' τ Hw.
    apply HE in HEl as (HM & Hp & k & A & B0 & (HT & HTe & HB0 & HIP & HO) & p1 & p2 & Ep1 & Ep2 & HI & HOp).
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    assert (HBτ : wf_exp (a_sub A τ :: Δ') (a_typ k) (a_sub B0 (Syntax.q τ))) by eauto with syn.
    destruct (Hcodv _ _ _ _ _ _ Hw HIP HB0 HO) as (b & VB & Eb & HrB & HeB).
    destruct (IHa _ _ _ HIP _ _ Hw) as (VA & HrA & HeA).
    destruct (IHb _ _ _ _ HI _ _ Hw) as (W1 & Hr1 & He1).
    assert (Hp1 : IR p1 p1) by eauto. destruct (Hex _ _ Hp1) as (b1 & b1' & Eb1 & Eb1').
    destruct (IHcod _ _ _ _ Hp1 Eb1 Eb1') as (_ & IHb' & _).
    destruct (IHb' _ _ _ _ HOp _ _ Hw) as (W2 & Hr2 & He2).
    exists (nf_pair W1 VA W2 VB). split; [econstructor; eauto|]. simpl.
    assert (HMs : wf_exp Δ (a_sigma A B0) M) by (eapply conv; eauto; eapply wf_sigma; eauto).
    assert (HMτ : wf_exp Δ' (a_sigma (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
    { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_sigma; eauto|eapply sigma_typ_sub; eauto]. }
    assert (Hfst : wf_exp Δ' (a_sub A τ) (a_fst (a_sub M τ))) by (eapply wf_fst; eauto).
    assert (HB1 : wf_exp Δ' (a_typ k) (a_sub B0 (a_extend τ (a_fst (a_sub M τ))))) by (eapply typ_sub; eauto; eapply ext_typ; eauto).
    eapply conv_eq; [|eapply typ_sub; eauto|apply eq_sym; eapply eq_trans; [eapply typ_eq_sub1; eauto|eapply sigma_typ_sub; eauto]].
    assert (Hsnd : wf_exp_eq Δ' (a_sub B0 (a_extend τ (a_fst (a_sub M τ)))) (a_snd (a_sub M τ)) (nf_to_exp W2)).
    { eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_snd_sub with (A := A) (B := B0); eauto|].
      eapply conv_eq; [exact He2|exact HB1|eapply typ_id_fst_sub; eauto]. }
    eapply eq_trans; [eapply wf_exp_eq_sigma_eta with (i := k); [exact HAτ|exact HBτ|exact HMτ]|].
    eapply wf_exp_eq_pair_cong with (A := a_sub A τ) (B := a_sub B0 (Syntax.q τ)) (i := k); [exact HAτ|exact HeA|exact HeB| |].
    + eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_fst_sub with (A := A) (B := B0); eauto|exact He1].
    + eapply conv_eq; [exact Hsnd|eapply typ_sub; [eapply id_ext_typ; [exact HAτ|exact Hfst]|exact HBτ]|].
      apply eq_sym. exact (typ_q_id_ext Δ Δ' τ A B0 (a_fst (a_sub M τ)) k Hτ HA HB0 Hfst).
  - intros k Δ T M c HPk HM Hb Hg. apply HE. pose proof HPk as HPk'. apply HP in HPk as (A & B0 & Hbody).
    pose proof Hbody as (HT & HTe & HB0 & HIP & HO).
    assert (HA : wf_exp Δ (a_typ k) A) by eauto.
    assert (HMs : wf_exp Δ (a_sigma A B0) M) by (eapply conv; eauto; eapply wf_sigma; eauto).
    split; auto. split.
    { destruct (per_real _ _ _ _ _ _ (per_refl_l _ _ _ _ _ _ Hall)) as (_ & Hb2 & _). auto. }
    exists k, A, B0. split; auto.
    assert (Hp1 : IR (d_neut a (d_fst c)) (d_neut a (d_fst c))).
    { destruct (per_real _ _ _ _ _ _ (per_refl_l _ _ _ _ _ _ Hd)) as (_ & Hb2 & _). apply Hb2. apply per_bot_fst; auto. }
    destruct (Hex _ _ Hp1) as (b1 & b1' & Eb1 & Eb1').
    exists (d_neut a (d_fst c)), (d_neut b1 (d_snd c)).
    split; [constructor|]. split; [econstructor; eauto|].
    assert (Hfst : wf_exp Δ A (a_fst M)) by (eapply wf_fst; eauto).
    assert (HI : IEl Δ A (a_fst M) (d_neut a (d_fst c))).
    { eapply IHc; [exact HIP|exact Hfst|apply per_bot_fst; auto|].
      intros Δ' τ Hw. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
      destruct (Hg _ _ Hw) as (V & HrV & HeV). exists (ne_fst V). split; [constructor; auto|]. simpl.
      assert (HMτ : wf_exp Δ' (a_sigma (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
      { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_sigma; eauto with syn|eapply sigma_typ_sub; eauto]. }
      eapply eq_trans; [eapply wf_exp_eq_fst_sub; eauto|].
      eapply wf_exp_eq_fst_cong with (B := a_sub B0 (Syntax.q τ)); eauto with syn.
      eapply conv_eq; [exact HeV|eapply wf_sigma; eauto with syn|].
      eapply eq_trans; [eapply typ_eq_sub1; eauto|eapply sigma_typ_sub; eauto]. }
    split; [exact HI|].
    destruct (IHcod _ _ _ _ Hp1 Eb1 Eb1') as (_ & _ & IHc').
    assert (HIid : IEl Δ (a_sub A a_id) (a_fst M) (d_neut a (d_fst c))).
    { eapply HIEr; [exact HI|eapply typ_sub; eauto with syn|apply eq_sym; apply typ_id_sub; auto]. }
    eapply IHc'; [apply HO; [apply wk_refl; eauto with syn|exact HIid]|eapply wf_snd; eauto|apply per_bot_snd; auto|].
    intros Δ' τ Hw. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    destruct (Hg _ _ Hw) as (V & HrV & HeV). exists (ne_snd V). split; [constructor; auto|]. simpl.
    assert (HAτ : wf_exp Δ' (a_typ k) (a_sub A τ)) by eauto with syn.
    assert (HMτ : wf_exp Δ' (a_sigma (a_sub A τ) (a_sub B0 (Syntax.q τ))) (a_sub M τ)).
    { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_sigma; eauto with syn|eapply sigma_typ_sub; eauto]. }
    assert (Hfstτ : wf_exp Δ' (a_sub A τ) (a_fst (a_sub M τ))) by (eapply wf_fst; [exact HAτ| |exact HMτ]; eauto with syn).
    assert (HB1 : wf_exp Δ' (a_typ k) (a_sub B0 (a_extend τ (a_fst (a_sub M τ))))) by (eapply typ_sub; [eapply ext_typ; [exact Hτ|exact HA|exact Hfstτ]|exact HB0]).
    eapply conv_eq; [|eapply typ_sub; eauto; eapply typ_sub; eauto using id_ext_typ|apply eq_sym; eapply typ_id_fst_sub; eauto].
    eapply eq_trans; [eapply wf_exp_eq_snd_sub; eauto|].
    eapply conv_eq; [|exact HB1|eapply typ_q_id_ext; eauto; eapply wf_fst; eauto with syn].
    eapply wf_exp_eq_snd_cong with (A := a_sub A τ); eauto with syn.
    eapply conv_eq; [exact HeV|eapply wf_sigma; eauto with syn|].
    eapply eq_trans; [eapply typ_eq_sub1; eauto|eapply sigma_typ_sub; eauto].
Qed.

Theorem per_glu_real : forall i R P El a a', per i R P El a a' -> real_prop a R P El.
Proof.
  intro i; induction i as [i IHi] using lt_wf_ind; intros * H.
  pose proof H as Hall. unfold per in H. revert Hall. pc_ind H; intros Hall.
  - eapply real_univ; eauto.
  - eapply real_nat; eauto.
  - eapply real_pi; [exact Hd|apply IHd; exact Hd|exact Hex|exact Hcod|intros; eapply IHcod; eauto; eapply Hcod; eauto|exact HR|exact HP|exact HE|exact Hall].
  - eapply real_sigma; [exact Hd|apply IHd; exact Hd|exact Hex|exact Hcod|intros; eapply IHcod; eauto; eapply Hcod; eauto|exact HR|exact HP|exact HE|exact Hall].
  - eapply real_eq; [exact Hd|apply IHd; exact Hd|eauto..].
  - eapply real_neut; eauto.
Qed.

(* ===================== GSub ===================== *)

Lemma glu_eq_typ_gen : forall i R P El a a0 j R' P' El' a' a1 k k' Δ T T',
  per i R P El a a0 -> per j R' P' El' a' a1 -> per_top_typ a a' -> P k Δ T -> P' k' Δ T' ->
  wf_exp_eq Δ (a_typ (max k k')) T T'.
Proof.
  intros * H H' Ht HP HP'.
  assert (Hc : wf_ctx Δ) by (eapply exp_ctx; eapply (pc_P_typ _ _ _ _ _ _ _ H); exact HP).
  destruct (per_glu_real _ _ _ _ _ _ H) as (Ha & _ & _). destruct (per_glu_real _ _ _ _ _ _ H') as (Ha' & _ & _).
  destruct (Ha _ _ _ HP _ _ (wk_refl _ Hc)) as (V & HV & HeV).
  destruct (Ha' _ _ _ HP' _ _ (wk_refl _ Hc)) as (V' & HV' & HeV').
  destruct (Ht (length Δ)) as (V0 & ? & ?). read_det.
  assert (HT : wf_exp Δ (a_typ k) T) by (eapply (pc_P_typ _ _ _ _ _ _ _ H); exact HP).
  assert (HT' : wf_exp Δ (a_typ k') T') by (eapply (pc_P_typ _ _ _ _ _ _ _ H'); exact HP').
  eapply eq_trans; [apply eq_max_l; apply eq_sym; apply typ_id_sub; eauto|].
  eapply eq_trans; [apply eq_max_l; eauto|].
  eapply eq_trans; [apply eq_max_r; apply eq_sym; eauto|]. apply eq_max_r; apply typ_id_sub; eauto.
Qed.

(* two glued types for related semantic types *)
Lemma glu_eq_typ : forall i R P El a a' k k' Δ T T', per i R P El a a' -> P k Δ T -> P k' Δ T' ->
  wf_exp_eq Δ (a_typ (max k k')) T T'.
Proof.
  intros. eapply glu_eq_typ_gen; eauto. destruct (per_real _ _ _ _ _ _ (per_refl_l _ _ _ _ _ _ H)) as (? & _). auto.
Qed.

(* El transfer along semantic subtyping *)
Lemma glu_subtyp : forall k a a', psub k a a' -> forall R P El R' P' El', per k R P El a a -> per k R' P' El' a' a' ->
  forall l Δ T T' M m, P' l Δ T' -> wf_exp Δ T' M -> El Δ T M m -> El' Δ T' M m.
Proof.
  induction 1 as [R0 P0 El0 a a' Hp|j j' Hjj Hj'|a a' ρ ρ' B B' IR IP IEl R0 P0 El0 R0' P0' El0' Hd Hcod IH Hs1 Hs2
                 |a a' ρ ρ' B B' IR IP IEl R0 P0 El0 R0' P0' El0' Hd Hcod IH Hs1 Hs2];
    intros R P El R' P' El' H H' l Δ T T' M m HP' HM HEl.
  - destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ H Hp) as (_ & EP & EE).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ Hp H') as (_ & EP' & EE').
    apply EE'. apply EE in HEl.
    destruct (pc_El_P _ _ _ _ _ _ _ Hp _ _ _ _ HEl) as [l0 HP0].
    apply EP' in HP'.
    eapply pc_El_resp_typ with (k := max l0 l); [exact Hp|exact HEl|eapply lift_exp; [eapply (pc_P_typ _ _ _ _ _ _ _ Hp); exact HP'|lia]|].
    exact (glu_eq_typ _ _ _ _ _ _ _ _ _ _ _ Hp HP0 HP').
  - apply pc_inv_univ_l in H as (_ & Hji & HR & HP & HE). apply pc_inv_univ_l in H' as (_ & Hj'i & HRu & HPu & HEu).
    apply HE in HEl. apply HEu. apply HPu in HP'. unfold univ_El in *.
    destruct HEl as (_ & _ & R1 & P1 & El1 & HU & HP1). split; auto. split; [eauto|].
    apply Ufam_iff in HU as [_ HU].
    exists R1, P1, El1. split; [apply Ufam_iff; split; auto; eapply per_cumu_le; eauto|].
    eapply pc_P_cumu_le; eauto.
  - pose proof (ps_pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hcod Hs1 Hs2) as Hps.
    pose proof (psub_R _ _ _ Hps _ _ _ _ _ _ H H') as HRR.
    apply pc_inv_pi_l in H as (a0 & ρ0 & B00 & IRa & IPa & IEla & ORa & OPa & OEla & Ea & Hda & Hexa & Hcoda & HRa & HPa & HEa).
    injection Ea as Ha Hρ HB; subst a0 ρ0 B00.
    apply pc_inv_pi_l in H' as (a0 & ρ0 & B00 & IRb & IPb & IElb & ORb & OPb & OElb & Eb & Hdb & Hexb & Hcodb & HRb & HPb & HEb).
    injection Eb as Ha Hρ HB; subst a0 ρ0 B00.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hda) as (EIa & EPa & EEa).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ Hd Hdb) as (EIb & EPb & EEb).
    assert (Htop : per_top_typ a a') by (destruct (per_real _ _ _ _ _ _ Hd) as (? & _); auto).
    destruct (per_mono _ _ _ _ _ _ Hda) as [HIPma _].
    destruct (per_mono _ _ _ _ _ _ Hdb) as [HIPmb _].
    apply HEb. apply HEa in HEl as (HMT & Hf & k0 & A & B0 & (HT & HTe & HB0 & HIP & HO) & Happ).
    apply HPb in HP' as (A' & B0' & (HT' & HTe' & HB0' & HIP' & HO')).
    assert (HA : wf_exp Δ (a_typ k0) A) by (eapply (pc_P_typ _ _ _ _ _ _ _ Hda); exact HIP).
    assert (HA' : wf_exp Δ (a_typ l) A') by (eapply (pc_P_typ _ _ _ _ _ _ _ Hdb); exact HIP').
    assert (HMpi : wf_exp Δ (a_pi A' B0') M) by (eapply conv; [exact HM|eapply wf_pi; eauto|exact HTe']).
    split; auto. split; [apply HRR; auto|]. exists l, A', B0'. split; [repeat split; auto|].
    intros Δ' τ N n Hw HN'.
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    assert (HAτ : wf_exp Δ' (a_typ k0) (a_sub A τ)) by eauto with syn.
    assert (HAE : wf_exp_eq Δ' (a_typ (max l k0)) (a_sub A' τ) (a_sub A τ)).
    { eapply glu_eq_typ_gen; [exact Hdb|exact Hda|apply per_top_typ_sym; exact Htop|eapply HIPmb; eauto|eapply HIPma; eauto]. }
    assert (HN : IEla Δ' (a_sub A τ) N n).
    { apply EEa. eapply pc_El_resp_typ with (k := max l k0); [exact Hd|apply EEb; exact HN'|eapply lift_exp; [exact HAτ|lia]|exact HAE]. }
    destruct (Happ _ _ _ _ Hw HN) as (fn & Efn & HOn).
    exists fn. split; auto.
    assert (Hn : IR n n) by (eapply pc_El_R; [exact Hd|apply EEb; exact HN']).
    destruct (Hexa n n) as (b & b0 & Eb1 & Eb2). apply EIa; auto.
    destruct (Hexb n n) as (b'0 & b' & Eb3 & Eb4). apply EIb; auto.
    dir_det.
    eapply IH; [exact Hn|exact Eb1|exact Eb3|eapply Hcoda; [apply EIa; auto|exact Eb1|exact Eb1]
               |eapply Hcodb; [apply EIb; auto|exact Eb3|exact Eb3]|apply HO'; eauto|eapply pi_app_typ; eauto; eapply pc_El_typ; eauto|exact HOn]. exact Hn.
  - pose proof (ps_sigma _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hcod Hs1 Hs2) as Hps.
    pose proof (psub_R _ _ _ Hps _ _ _ _ _ _ H H') as HRR.
    apply pc_inv_sigma_l in H as (a0 & ρ0 & B00 & IRa & IPa & IEla & ORa & OPa & OEla & Ea & Hda & Hexa & Hcoda & HRa & HPa & HEa).
    injection Ea as Ha Hρ HB; subst a0 ρ0 B00.
    apply pc_inv_sigma_l in H' as (a0 & ρ0 & B00 & IRb & IPb & IElb & ORb & OPb & OElb & Eb & Hdb & Hexb & Hcodb & HRb & HPb & HEb).
    injection Eb as Ha Hρ HB; subst a0 ρ0 B00.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hda) as (EIa & EPa & EEa).
    destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ Hd Hdb) as (EIb & EPb & EEb).
    assert (Htop : per_top_typ a a') by (destruct (per_real _ _ _ _ _ _ Hd) as (? & _); auto).
    apply HEb. apply HEa in HEl as (HMT & Hf & k0 & A & B0 & (HT & HTe & HB0 & HIP & HO) & p1 & p2 & Ep1 & Ep2 & HI & HOp).
    apply HPb in HP' as (A' & B0' & (HT' & HTe' & HB0' & HIP' & HO')).
    assert (HA : wf_exp Δ (a_typ k0) A) by (eapply (pc_P_typ _ _ _ _ _ _ _ Hda); exact HIP).
    assert (HA' : wf_exp Δ (a_typ l) A') by (eapply (pc_P_typ _ _ _ _ _ _ _ Hdb); exact HIP').
    assert (HMs : wf_exp Δ (a_sigma A' B0') M) by (eapply conv; [exact HM|eapply wf_sigma; eauto|exact HTe']).
    split; auto. split; [apply HRR; auto|]. exists l, A', B0'. split; [repeat split; auto|].
    exists p1, p2. split; auto. split; auto.
    assert (HAE : wf_exp_eq Δ (a_typ (max k0 l)) A A').
    { eapply glu_eq_typ_gen; [exact Hda|exact Hdb|exact Htop|exact HIP|exact HIP']. }
    assert (HI' : IElb Δ A' (a_fst M) p1).
    { apply EEb. eapply pc_El_resp_typ with (k := max k0 l); [exact Hd|apply EEa; exact HI|eapply lift_exp; [exact HA'|lia]|exact HAE]. }
    split; [exact HI'|].
    assert (Hn : IR p1 p1) by (eapply pc_El_R; [exact Hd|apply EEa; exact HI]).
    destruct (Hexa p1 p1) as (b & b0 & Eb1 & Eb2). apply EIa; auto.
    destruct (Hexb p1 p1) as (b'0 & b' & Eb3 & Eb4). apply EIb; auto.
    dir_det.
    assert (HI'id : IElb Δ (a_sub A' a_id) (a_fst M) p1).
    { eapply pc_El_resp_typ; [exact Hdb|exact HI'|eapply typ_sub; eauto with syn|apply eq_sym; apply typ_id_sub; auto]. }
    eapply IH; [exact Hn|exact Eb1|exact Eb3|eapply Hcoda; [apply EIa; auto|exact Eb1|exact Eb1]
               |eapply Hcodb; [apply EIb; auto|exact Eb3|exact Eb3]|apply HO'; [apply wk_refl; eauto with syn|exact HI'id]
               |eapply wf_snd; eauto|exact HOp]. all: try exact Hn.
Qed.

(* ===================== GFT ===================== *)

Fixpoint genv (Γ : ctx) (Δ : ctx) (σ : sub) (ρ : env) : Prop :=
  match Γ with
  | nil => wf_sub Δ nil σ
  | A :: Γ0 => wf_sub Δ (A :: Γ0) σ /\ genv Γ0 Δ (a_compose a_weaken σ) (drop_env ρ) /\
      exists i R P El a, eval_exp A (drop_env ρ) a /\ per i R P El a a /\
        P i Δ (a_sub A (a_compose a_weaken σ)) /\ El Δ (a_sub A (a_compose a_weaken σ)) (a_sub (a_var 0) σ) (ρ 0)
  end.

Definition glu_typ_u Γ A k := wf_exp Γ (a_typ k) A /\ forall Δ σ ρ, genv Γ Δ σ ρ ->
  exists R P El a, eval_exp A ρ a /\ per k R P El a a /\ P k Δ (a_sub A σ).
Fixpoint ctx_glu (Γ : ctx) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ0 => ctx_glu Γ0 /\ exists k, glu_typ_u Γ0 A k
  end.
Definition glu_trm Γ M A := forall Δ σ ρ, genv Γ Δ σ ρ ->
  exists i R P El a m, eval_exp A ρ a /\ per i R P El a a /\ eval_exp M ρ m /\ El Δ (a_sub A σ) (a_sub M σ) m.
Definition glu_exp Γ M A := (exists k, glu_typ_u Γ A k) /\ glu_trm Γ M A.
Definition glu_sub Γ τ Γ' := forall Δ σ ρ, genv Γ Δ σ ρ -> exists ρ', eval_sub τ ρ ρ' /\ genv Γ' Δ (a_compose τ σ) ρ'.

Lemma genv_sub : forall Γ Δ σ ρ, genv Γ Δ σ ρ -> wf_sub Δ Γ σ.
Proof. destruct Γ; simpl; tauto. Qed.
#[export] Hint Resolve genv_sub : syn.

Lemma genv_env_rel : forall Γ Δ σ ρ, genv Γ Δ σ ρ -> env_rel Γ ρ ρ.
Proof.
  induction Γ; simpl; intros; auto.
  destruct H as (_ & Hg & i & R & P & El & a0 & Ea & Hp & _ & HE). split; eauto.
  exists i, R, P, El, a0, a0. repeat split; auto. eapply pc_El_R; eauto.
Qed.

Lemma ctx_of_wf_sub : forall Δ Γ σ, wf_sub Δ Γ σ -> wf_ctx Γ.
Proof. eauto with syn. Qed.

(* closure of genv under substitution equality *)
Lemma genv_resp : forall Γ Δ σ σ' ρ, genv Γ Δ σ ρ -> wf_sub Δ Γ σ' -> wf_sub_eq Δ Γ σ σ' -> genv Γ Δ σ' ρ.
Proof.
  induction Γ as [|A Γ IH]; simpl; intros * Hg Hs' He; auto.
  destruct Hg as (Hs & Hg & i & R & P & El & a & Ea & Hp & HP & HE).
  assert (HcA : wf_ctx (A :: Γ)) by eauto with syn.
  destruct (ctx_typ_last _ _ HcA) as [j HA].
  assert (Hw : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (Hws : wf_sub Δ Γ (a_compose a_weaken σ)) by eauto with syn.
  assert (Hws' : wf_sub Δ Γ (a_compose a_weaken σ')) by eauto with syn.
  assert (Hwe : wf_sub_eq Δ Γ (a_compose a_weaken σ) (a_compose a_weaken σ')) by (eapply wf_sub_eq_compose_cong; eauto with syn).
  split; auto. split; [eapply IH; eauto|].
  assert (HTE : wf_exp_eq Δ (a_typ j) (a_sub A (a_compose a_weaken σ)) (a_sub A (a_compose a_weaken σ'))) by (eapply typ_eq_sub2; eauto).
  assert (HT' : wf_exp Δ (a_typ j) (a_sub A (a_compose a_weaken σ'))) by eauto with syn.
  exists (max i j), R, P, El, a. split; auto. split; [eapply per_cumu_le; eauto; lia|]. split.
  - eapply pc_P_resp; [exact Hp|eapply pc_P_cumu_le; [exact Hp|exact HP|lia]|eauto using typ_max_r|eauto using eq_max_r].
  - eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact HE|exact HT'|exact HTE]| |].
    + eapply conv; [eapply wf_exp_sub; [exact Hs'|exact (var0_typ _ _ _ HA)]|exact HT'|].
      apply eq_sym. eapply typ_sub_compose; eauto.
    + eapply conv_eq; [eapply wf_exp_eq_sub_cong; [exact (exp_eq_refl _ _ _ (var0_typ _ _ _ HA))|exact He]|exact HT'|].
      eapply eq_trans; [apply eq_sym; eapply typ_sub_compose; eauto|exact HTE].
Qed.

(* monotonicity *)
Lemma genv_mono : forall Γ Δ σ ρ, genv Γ Δ σ ρ -> forall Δ' τ, wk Δ' τ Δ -> genv Γ Δ' (a_compose σ τ) ρ.
Proof.
  induction Γ as [|A Γ IH]; simpl; intros Δ σ ρ Hg Δ' τ Hw; assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  - eauto with syn.
  - destruct Hg as (Hs & Hg & i & R & P & El & a & Ea & Hp & HP & HE).
    assert (HcA : wf_ctx (A :: Γ)) by eauto with syn.
    destruct (ctx_typ_last _ _ HcA) as [j HA].
    assert (Hwk : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
    assert (Hws : wf_sub Δ Γ (a_compose a_weaken σ)) by eauto with syn.
    assert (Hasc : wf_sub_eq Δ' Γ (a_compose (a_compose a_weaken σ) τ) (a_compose a_weaken (a_compose σ τ)))
      by (eapply compose_assoc_eq; eauto).
    split; [eauto with syn|]. split; [eapply genv_resp; [eapply IH; eauto|eauto with syn|exact Hasc]|].
    destruct (per_mono _ _ _ _ _ _ Hp) as [HPm HEm].
    assert (HTE : wf_exp_eq Δ' (a_typ j) (a_sub (a_sub A (a_compose a_weaken σ)) τ) (a_sub A (a_compose a_weaken (a_compose σ τ)))).
    { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|]. eapply typ_eq_sub2; eauto with syn. }
    assert (HT' : wf_exp Δ' (a_typ j) (a_sub A (a_compose a_weaken (a_compose σ τ)))) by eauto with syn.
    exists (max i j), R, P, El, a. split; auto. split; [eapply per_cumu_le; eauto; lia|]. split.
    + eapply pc_P_resp; [exact Hp|eapply pc_P_cumu_le; [exact Hp|eapply HPm; eauto|lia]|eauto using typ_max_r|eauto using eq_max_r].
    + eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|eapply HEm; eauto|exact HT'|exact HTE]| |].
      * eapply conv; [eapply wf_exp_sub; [eauto with syn|exact (var0_typ _ _ _ HA)]|exact HT'|].
        apply eq_sym. eapply typ_sub_compose; eauto with syn.
      * eapply conv_eq; [eapply exp_sub_eq_compose with (i := j); [exact Hτ|exact Hs|eapply typ_sub; [exact Hwk|exact HA]|exact (var0_typ _ _ _ HA)]|exact HT'|].
        eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hτ|exact Hs|eapply typ_sub; [exact Hwk|exact HA]]|].
        apply eq_sym. eapply typ_sub_compose; [eauto with syn|exact Hwk|exact HA].
Qed.

Lemma eval_wk : forall A ρ a, eval_exp A (drop_env ρ) a -> eval_exp (a_sub A a_weaken) ρ a.
Proof. intros; econstructor; eauto; constructor. Qed.

Lemma genv_lookup : forall Γ x A, ctx_lookup x A Γ -> forall Δ σ ρ, genv Γ Δ σ ρ ->
  exists i R P El a, eval_exp A ρ a /\ per i R P El a a /\ El Δ (a_sub A σ) (a_sub (a_var x) σ) (ρ x).
Proof.
  induction 1 as [A Γ|n A Γ B Hl IH]; intros Δ σ ρ Hg; simpl in Hg.
  - destruct Hg as (Hs & Hg & i & R & P & El & a & Ea & Hp & HP & HE).
    assert (HcA : wf_ctx (A :: Γ)) by eauto with syn. destruct (ctx_typ_last _ _ HcA) as [j HA].
    exists i, R, P, El, a. split; [apply eval_wk; auto|split; auto].
    eapply pc_El_resp_typ; [exact Hp|exact HE| |].
    + eapply typ_sub; [exact Hs|eapply typ_sub; eauto with syn].
    + eapply typ_sub_compose; eauto with syn.
  - destruct Hg as (Hs & Hg & _).
    assert (HcA : wf_ctx (B :: Γ)) by eauto with syn. apply wf_ctx_inv in HcA as [Hc [jB HB]].
    destruct (lookup_typ _ _ _ Hc Hl) as [j HA].
    destruct (IH _ _ _ Hg) as (i & R & P & El & a & Ea & Hp & HE).
    assert (Hw : wf_sub (B :: Γ) Γ a_weaken) by eauto with syn.
    exists i, R, P, El, a. split; [apply eval_wk; auto|split; auto].
    assert (HT : wf_exp Δ (a_typ j) (a_sub (a_sub A a_weaken) σ)) by eauto with syn.
    eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact HE|exact HT|eapply typ_sub_compose; eauto]| |].
    + eapply wf_exp_sub; [exact Hs|]. eapply wf_vlookup; [eauto with syn|constructor; auto].
    + eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_compose; [exact Hs|exact Hw|eapply wf_vlookup; eauto]|exact HT|]|].
      * eapply typ_sub_compose; eauto.
      * eapply wf_exp_eq_sub_cong; [eapply wf_exp_eq_var_weaken; eauto with syn|apply sub_eq_refl; auto].
Qed.

Lemma ctx_glu_lookup : forall Γ x A, ctx_lookup x A Γ -> ctx_glu Γ -> exists k, glu_typ_u Γ A k.
Proof.
  induction 1 as [A Γ|n A Γ B Hl IH]; simpl; intros [Hc [k [HA HG]]].
  - exists k. split; [eapply typ_sub; eauto with syn|].
    intros Δ σ ρ Hg. simpl in Hg. destruct Hg as (Hs & Hg & _).
    destruct (HG _ _ _ Hg) as (R & P & El & a & Ea & Hp & HP).
    exists R, P, El, a. split; [apply eval_wk; auto|split; auto].
    eapply pc_P_resp; [exact Hp|exact HP|eapply typ_sub; [exact Hs|eapply typ_sub; eauto with syn]|eapply typ_sub_compose; eauto with syn].
  - destruct (IH Hc) as [k' [HA' HG']]. exists k'. split; [eapply typ_sub; eauto with syn|].
    intros Δ σ ρ Hg. simpl in Hg. destruct Hg as (Hs & Hg & _).
    destruct (HG' _ _ _ Hg) as (R & P & El & a & Ea & Hp & HP).
    exists R, P, El, a. split; [apply eval_wk; auto|split; auto].
    eapply pc_P_resp; [exact Hp|exact HP|eapply typ_sub; [exact Hs|eapply typ_sub; eauto with syn]|eapply typ_sub_compose; eauto with syn].
Qed.

(* extending a glued substitution *)
Lemma genv_ext : forall Γ Δ σ ρ A k i R P El a Δ' τ N n, genv Γ Δ σ ρ -> wk Δ' τ Δ -> wf_exp Γ (a_typ k) A ->
  eval_exp A ρ a -> per i R P El a a -> P k Δ (a_sub A σ) -> El Δ' (a_sub (a_sub A σ) τ) N n ->
  genv (A :: Γ) Δ' (a_extend (a_compose σ τ) N) (extend_env ρ n).
Proof.
  intros * Hg Hw HA Ea Hp HP HE. simpl.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  assert (Hst : wf_sub Δ' Γ (a_compose σ τ)) by eauto with syn.
  assert (HN : wf_exp Δ' (a_sub (a_sub A σ) τ) N) by (eapply pc_El_typ; eauto).
  assert (HN' : wf_exp Δ' (a_sub A (a_compose σ τ)) N) by (eapply conv; [exact HN|eauto with syn|eapply typ_sub_eq_compose; eauto]).
  assert (Hext : wf_sub Δ' (A :: Γ) (a_extend (a_compose σ τ) N)) by (eapply ext_typ; eauto).
  assert (Hpe : wf_sub_eq Δ' Γ (a_compose σ τ) (a_compose a_weaken (a_extend (a_compose σ τ) N))) by (apply wf_sub_eq_sym; eapply wf_sub_eq_p_extend; eauto).
  assert (Hw2 : wf_sub Δ' Γ (a_compose a_weaken (a_extend (a_compose σ τ) N))) by eauto with syn.
  assert (HTE : wf_exp_eq Δ' (a_typ k) (a_sub (a_sub A σ) τ) (a_sub A (a_compose a_weaken (a_extend (a_compose σ τ) N)))).
  { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|]. eapply typ_eq_sub2; eauto. }
  assert (HT2 : wf_exp Δ' (a_typ k) (a_sub A (a_compose a_weaken (a_extend (a_compose σ τ) N)))) by eauto with syn.
  destruct (per_mono _ _ _ _ _ _ Hp) as [HPm _].
  split; auto. split; [eapply genv_resp; [eapply genv_mono; eauto|exact Hw2|exact Hpe]|].
  exists (max i k), R, P, El, a. split; auto. split; [eapply per_cumu_le; eauto; lia|]. split.
  - eapply (pc_P_cumu_le _ _ _ _ _ _ _ Hp k); [|lia]. eapply pc_P_resp; [exact Hp|eapply HPm; eauto|exact HT2|exact HTE].
  - eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact HE|exact HT2|exact HTE]| |].
    + eapply conv; [eapply wf_exp_sub; [exact Hext|eapply var0_typ; eauto]|exact HT2|]. apply eq_sym. eapply typ_sub_compose; eauto with syn.
    + apply eq_sym. eapply conv_eq; [eapply wf_exp_eq_var_0_sub; eauto|exact HT2|].
      eapply typ_eq_sub2; eauto.
Qed.

(* ===================== GFT2 ===================== *)

Lemma per_part : forall Γ A M ρ, wf_exp Γ A M -> env_rel Γ ρ ρ ->
  exists i R P El a m, eval_exp A ρ a /\ per i R P El a a /\ eval_exp M ρ m /\ R m m.
Proof.
  intros. destruct per_ft2 as (_ & _ & H1 & _). destruct (H1 _ _ _ H) as (_ & _ & Hs).
  destruct (Hs _ _ H0) as (m & m' & Em & Em' & (i & R & P & El & a & a' & Ea & Ea' & Hp & Hr)). dir_det.
  exists i, R, P, El, a, m. auto.
Qed.

Lemma per_part_univ : forall Γ j X ρ, wf_exp Γ (a_typ j) X -> env_rel Γ ρ ρ ->
  exists R P El x, eval_exp X ρ x /\ per j R P El x x.
Proof.
  intros. destruct per_ft2 as (_ & _ & H1 & _). destruct (H1 _ _ _ H) as (_ & _ & Hs).
  destruct (Hs _ _ H0) as (m & m' & Em & Em' & Hr). dir_det.
  apply rel_at_univ in Hr as (R & P & El & Hp). exists R, P, El, m; auto.
Qed.

Lemma tv_part : forall Γ A M, wf_exp Γ A M -> exists j, forall ρ, env_rel Γ ρ ρ -> exists R P El a, eval_exp A ρ a /\ per j R P El a a.
Proof.
  intros. destruct per_ft2 as (_ & _ & H1 & _). destruct (H1 _ _ _ H) as (_ & [j Ht] & _).
  exists j. intros. destruct (Ht _ _ H0) as (R & P & El & a & a' & Ea & Ea' & Hp). dir_det. exists R, P, El, a; auto.
Qed.

Lemma glu_typ_lift : forall Γ A k k', glu_typ_u Γ A k -> k <= k' -> glu_typ_u Γ A k'.
Proof.
  intros * [HA HG] Hk. split; [eapply lift_exp; eauto|]. intros. destruct (HG _ _ _ H) as (R & P & El & a & ? & ? & ?).
  exists R, P, El, a. split; auto. split; [eapply per_cumu_le; eauto|eapply pc_P_cumu_le; eauto].
Qed.

Lemma glu_typ_univ : forall Γ j, wf_ctx Γ -> glu_typ_u Γ (a_typ j) (S j).
Proof.
  intros. split; [eauto with syn|]. intros. exists (univ_R (Ufam (S j)) j), (univ_P j), (univ_El (Ufam (S j)) j), (d_univ j).
  split; [constructor|split; [apply per_univ; lia|]].
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  unfold univ_P. split; [lia|split; [eapply typ_sub; eauto with syn|eapply wf_exp_eq_typ_sub; eauto]].
Qed.

Lemma glu_trm_of_typ : forall Γ X j, glu_typ_u Γ X j -> glu_trm Γ X (a_typ j).
Proof.
  intros * [HX HG] Δ σ ρ Hg. destruct (HG _ _ _ Hg) as (R & P & El & x & Ex & Hp & HP).
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  exists (S j), (univ_R (Ufam (S j)) j), (univ_P j), (univ_El (Ufam (S j)) j), (d_univ j), x.
  split; [constructor|split; [apply per_univ; lia|split; auto]].
  unfold univ_El. split; [eapply wf_exp_sub; eauto|]. split.
  - exists (S j). unfold univ_P. split; [lia|split; [eapply typ_sub; eauto with syn|eapply wf_exp_eq_typ_sub; eauto]].
  - exists R, P, El. split; auto. apply Ufam_iff; split; auto.
Qed.

Lemma glu_typ_of_trm : forall Γ X j, wf_exp Γ (a_typ j) X -> glu_trm Γ X (a_typ j) -> glu_typ_u Γ X j.
Proof.
  intros * HX HG. split; auto. intros Δ σ ρ Hg. destruct (HG _ _ _ Hg) as (i & R & P & El & a & x & Ea & Hp & Ex & HE).
  inversion Ea; subst. apply pc_inv_univ_l in Hp as (_ & _ & _ & _ & HEu). apply HEu in HE.
  destruct HE as (_ & _ & R' & P' & El' & HU & HP'). apply Ufam_iff in HU as [_ HU]. eauto 10.
Qed.

Lemma glu_typ_mk : forall Γ A m j, wf_exp Γ (a_typ m) A ->
  (forall ρ, env_rel Γ ρ ρ -> exists R P El a, eval_exp A ρ a /\ per j R P El a a) ->
  (forall Δ σ ρ, genv Γ Δ σ ρ -> exists i R P El a, eval_exp A ρ a /\ per i R P El a a /\ P m Δ (a_sub A σ)) ->
  glu_typ_u Γ A (max j m).
Proof.
  intros * HA Hv HG. split; [eapply lift_exp; eauto; lia|]. intros Δ σ ρ Hg.
  destruct (HG _ _ _ Hg) as (i & R & P & El & a & Ea & Hp & HP).
  destruct (Hv _ (genv_env_rel _ _ _ _ Hg)) as (R' & P' & El' & a' & Ea' & Hp'). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp' Hp) as (_ & EP & _).
  exists R', P', El', a. split; auto. split; [eapply per_cumu_le; eauto; lia|].
  eapply pc_P_cumu_le; [exact Hp'|apply EP; exact HP|lia].
Qed.

(* ===== type formers ===== *)

Lemma glu_typ_nat : forall Γ, wf_ctx Γ -> glu_typ_u Γ a_nat 0.
Proof.
  intros. split; [constructor; auto|]. intros. exists per_nat, nat_P, nat_El, d_nat. split; [constructor|split; [apply mk_nat|]].
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. unfold nat_P. split; [eapply typ_sub; eauto with syn|eapply nat_sub_eq; eauto].
Qed.

Lemma glu_typ_pi : forall Γ A B i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  glu_typ_u Γ A i -> glu_typ_u (A :: Γ) B i ->
  (forall ρ, env_rel Γ ρ ρ -> exists R P El x, eval_exp (a_pi A B) ρ x /\ per i R P El x x) ->
  glu_typ_u Γ (a_pi A B) i.
Proof.
  intros * HA HB [_ GA] [_ GB] Hv. split; [eapply wf_pi; eauto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (Hv _ (genv_env_rel _ _ _ _ Hg)) as (R & P & El & x & Ex & Hp).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  exists R, P, El, (d_pi a ρ B). split; auto. split; auto.
  pose proof Hp as Hp'.
  apply pc_inv_pi_l in Hp' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HP & HE).
  injection E as <- <- <-.
  destruct (GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (EIR & EIP & EIE).
  apply HP. exists (a_sub A σ), (a_sub B (Syntax.q σ)).
  split; [eapply typ_sub; eauto; eapply wf_pi; eauto|]. split; [eapply wf_exp_eq_pi_sub; eauto|].
  split; [eauto with syn|]. split; [apply EIP; auto|].
  intros Δ' τ N n Hw HN.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (HN' : ElA Δ' (a_sub (a_sub A σ) τ) N n) by (apply EIE; auto).
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HA EaA HpA HPA HN') as Hg'.
  destruct (GB _ _ _ Hg') as (RB & PB & ElB & b & Eb & HpB & HPB).
  assert (Hn : IR n n) by (eapply pc_El_R; eauto).
  destruct (Hex _ _ Hn) as (b0 & b0' & Eb0 & Eb0'). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ (Hcod _ _ _ _ Hn Eb Eb) HpB) as (_ & EOP & _).
  apply EOP. eapply pc_P_resp; [exact HpB|exact HPB| |].
  - eapply typ_sub; [|eapply typ_sub; eauto with syn]. eapply ext_typ; eauto with syn. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'.
  - apply eq_sym. eapply typ_q_ext; eauto. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'.
Qed.

Lemma glu_typ_sigma : forall Γ A B i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  glu_typ_u Γ A i -> glu_typ_u (A :: Γ) B i ->
  (forall ρ, env_rel Γ ρ ρ -> exists R P El x, eval_exp (a_sigma A B) ρ x /\ per i R P El x x) ->
  glu_typ_u Γ (a_sigma A B) i.
Proof.
  intros * HA HB [_ GA] [_ GB] Hv. split; [eapply wf_sigma; eauto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (Hv _ (genv_env_rel _ _ _ _ Hg)) as (R & P & El & x & Ex & Hp).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  exists R, P, El, (d_sigma a ρ B). split; auto. split; auto.
  pose proof Hp as Hp'.
  apply pc_inv_sigma_l in Hp' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HP & HE).
  injection E as <- <- <-.
  destruct (GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (EIR & EIP & EIE).
  apply HP. exists (a_sub A σ), (a_sub B (Syntax.q σ)).
  split; [eapply typ_sub; eauto; eapply wf_sigma; eauto|]. split; [eapply wf_exp_eq_sigma_sub; eauto|].
  split; [eauto with syn|]. split; [apply EIP; auto|].
  intros Δ' τ N n Hw HN.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (HN' : ElA Δ' (a_sub (a_sub A σ) τ) N n) by (apply EIE; auto).
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HA EaA HpA HPA HN') as Hg'.
  destruct (GB _ _ _ Hg') as (RB & PB & ElB & b & Eb & HpB & HPB).
  assert (Hn : IR n n) by (eapply pc_El_R; eauto).
  destruct (Hex _ _ Hn) as (b0 & b0' & Eb0 & Eb0'). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ (Hcod _ _ _ _ Hn Eb Eb) HpB) as (_ & EOP & _).
  apply EOP. eapply pc_P_resp; [exact HpB|exact HPB| |].
  - eapply typ_sub; [|eapply typ_sub; eauto with syn]. eapply ext_typ; eauto with syn. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'.
  - apply eq_sym. eapply typ_q_ext; eauto. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'.
Qed.

(* glued generic variable: extend a glued substitution by q *)
Lemma genv_q : forall Γ Δ σ ρ A k Δ' τ, genv Γ Δ σ ρ -> glu_typ_u Γ A k -> wk Δ' τ Δ ->
  exists a, eval_exp A ρ a /\
    genv (A :: Γ) (a_sub A (a_compose σ τ) :: Δ') (Syntax.q (a_compose σ τ)) (extend_env ρ (d_neut a (d_var (length Δ')))).
Proof.
  intros * Hg [HA GA] Hw. destruct (GA _ _ _ Hg) as (R & P & El & a & Ea & Hp & HP).
  exists a. split; auto.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn. assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  assert (HAt : wf_exp Δ' (a_typ k) (a_sub A (a_compose σ τ))) by eauto with syn.
  assert (Hw1 : wk (a_sub A (a_compose σ τ) :: Δ') (a_compose τ a_weaken) Δ) by (eapply wk_extend; eauto).
  destruct (per_mono _ _ _ _ _ _ Hp) as [HPm HEm].
  destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & _ & Hc).
  assert (HP' : P k Δ' (a_sub A (a_compose σ τ))).
  { eapply pc_P_resp; [exact Hp|eapply HPm; eauto|exact HAt|eapply typ_sub_eq_compose; eauto]. }
  assert (Hv : El (a_sub A (a_compose σ τ) :: Δ') (a_sub (a_sub A (a_compose σ τ)) a_weaken) (a_var 0) (d_neut a (d_var (length Δ')))).
  { eapply glu_var0; eauto. eapply pc_P_typ; eauto. }
  assert (Hv' : El (a_sub A (a_compose σ τ) :: Δ') (a_sub (a_sub A σ) (a_compose τ a_weaken)) (a_var 0) (d_neut a (d_var (length Δ')))).
  { eapply pc_El_resp_typ; [exact Hp|exact Hv|eapply typ_sub; eauto with syn|].
    eapply eq_trans; [eapply typ_sub_eq_compose; eauto with syn|].
    eapply eq_trans; [eapply typ_eq_sub2; [|eapply compose_assoc_eq; eauto with syn|exact HA]; eauto with syn|].
    apply eq_sym. eapply typ_sub_eq_compose; eauto with syn. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw1 HA Ea Hp HP Hv') as Hg'.
  eapply genv_resp; [exact Hg'|eapply q_typ; eauto with syn|].
  simpl. eapply wf_sub_eq_extend_cong; eauto with syn.
  - eapply wf_sub_eq_sym, compose_assoc_eq; eauto with syn.
  - eapply exp_eq_refl. eapply conv; [eapply var0_typ; eauto with syn|eauto with syn|].
    eapply eq_trans; [eapply typ_sub_eq_compose; eauto with syn|]. eapply typ_eq_sub2; eauto with syn.
    eapply compose_assoc_eq; eauto with syn.
Qed.

(* type glue of B[Id,,N] *)
Lemma glu_typ_ext_id : forall Γ A B N k kA, glu_typ_u (A :: Γ) B k -> glu_typ_u Γ A kA -> wf_exp Γ A N -> glu_trm Γ N A ->
  glu_typ_u Γ (a_sub B (a_extend a_id N)) k.
Proof.
  intros * [HB GB] [HA GA] HN GN. split; [eapply typ_sub; eauto using id_ext_typ|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (GA _ _ _ Hg) as (RA & PA & ElA & a & Ea & HpA & HPA).
  destruct (GN _ _ _ Hg) as (i & R & P & El & a0 & n & Ea0 & Hp & En & HE). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp HpA) as (_ & _ & EE).
  assert (HE' : ElA Δ (a_sub (a_sub A σ) a_id) (a_sub N σ) n).
  { eapply pc_El_resp_typ; [exact HpA|apply EE; exact HE|eapply typ_sub; eauto with syn|apply eq_sym; apply typ_id_sub; eauto with syn]. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg (wk_refl _ Hc) HA Ea HpA HPA HE') as Hg'.
  destruct (GB _ _ _ Hg') as (RB & PB & ElB & b & Eb & HpB & HPB).
  exists RB, PB, ElB, b. split; [econstructor; eauto; econstructor; eauto; constructor|]. split; auto.
  assert (Hid : wf_sub Γ (A :: Γ) (a_extend a_id N)) by (eapply id_ext_typ; eauto).
  assert (Hext : wf_sub Δ (A :: Γ) (a_extend (a_compose σ a_id) (a_sub N σ))) by (eapply genv_sub; eauto).
  assert (HNs : wf_exp Δ (a_sub A σ) (a_sub N σ)) by (eapply wf_exp_sub; eauto).
  assert (Hse : wf_sub_eq Δ (A :: Γ) (a_compose (a_extend a_id N) σ) (a_extend (a_compose σ a_id) (a_sub N σ))).
  { eapply wf_sub_eq_trans; [eapply id_ext_compose; eauto|].
    eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_sym, wf_sub_eq_id_compose_left; auto|exact HA|apply exp_eq_refl; auto]. }
  eapply pc_P_resp; [exact HpB|exact HPB|eapply typ_sub; [exact Hs|eapply typ_sub; [exact Hid|exact HB]]|].
  apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hs|exact Hid|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn|exact Hse|exact HB].
Qed.

(* ===================== GFT3 ===================== *)

Lemma glu_case_typ : forall Γ j, wf_ctx Γ -> glu_exp Γ (a_typ j) (a_typ (S j)).
Proof. intros. split; [exists (S (S j)); apply glu_typ_univ; auto|apply glu_trm_of_typ; apply glu_typ_univ; auto]. Qed.

Lemma glu_case_nat : forall Γ, wf_ctx Γ -> glu_exp Γ a_nat (a_typ 0).
Proof. intros. split; [exists 1; apply glu_typ_univ; auto|apply glu_trm_of_typ; apply glu_typ_nat; auto]. Qed.

Lemma glu_case_zero : forall Γ, wf_ctx Γ -> glu_exp Γ a_zero a_nat.
Proof.
  intros. split; [exists 0; apply glu_typ_nat; auto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  exists 0, per_nat, nat_P, nat_El, d_nat, d_zero. split; [constructor|split; [apply mk_nat|split; [constructor|]]].
  unfold nat_El. split; [eapply wf_exp_sub; eauto; constructor; auto|]. split.
  - exists 0. unfold nat_P. split; [eapply typ_sub; eauto; constructor; auto|eapply nat_sub_eq; eauto].
  - constructor. eapply wf_exp_eq_zero_sub; eauto.
Qed.

Lemma glu_case_succ : forall Γ M, wf_exp Γ a_nat M -> glu_exp Γ M a_nat -> glu_exp Γ (a_succ M) a_nat.
Proof.
  intros * HM [_ GM]. assert (HcΓ : wf_ctx Γ) by eauto with syn.
  split; [exists 0; apply glu_typ_nat; auto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (GM _ _ _ Hg) as (i & R & P & El & a & m & Ea & Hp & Em & HE).
  inversion Ea; subst. apply pc_inv_nat_l in Hp as (_ & _ & _ & HEn). apply HEn in HE as (_ & _ & Hgn).
  exists 0, per_nat, nat_P, nat_El, d_nat, (d_succ m). split; [constructor|split; [apply mk_nat|split; [constructor; auto|]]].
  unfold nat_El. split; [eapply wf_exp_sub; eauto; constructor; auto|]. split.
  - exists 0. unfold nat_P. split; [eapply typ_sub; eauto; constructor; auto|eapply nat_sub_eq; eauto].
  - econstructor; eauto.
    + eapply wf_exp_eq_succ_sub; eauto.
    + eapply conv; [eapply wf_exp_sub; eauto|constructor; auto|eapply nat_sub_eq; eauto].
Qed.

Lemma glu_case_pi : forall Γ A B i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ (a_pi A B) (a_typ i).
Proof.
  intros * HA HB [_ GA] [_ GB]. split; [exists (S i); apply glu_typ_univ; eauto with syn|].
  apply glu_trm_of_typ. eapply glu_typ_pi; eauto using glu_typ_of_trm.
  intros. eapply per_part_univ; eauto. eapply wf_pi; eauto.
Qed.

Lemma glu_case_sigma : forall Γ A B i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ (a_sigma A B) (a_typ i).
Proof.
  intros * HA HB [_ GA] [_ GB]. split; [exists (S i); apply glu_typ_univ; eauto with syn|].
  apply glu_trm_of_typ. eapply glu_typ_sigma; eauto using glu_typ_of_trm.
  intros. eapply per_part_univ; eauto. eapply wf_sigma; eauto.
Qed.

Lemma glu_case_vlookup : forall Γ x A, wf_ctx Γ -> ctx_glu Γ -> ctx_lookup x A Γ -> glu_exp Γ (a_var x) A.
Proof.
  intros. split; [eapply ctx_glu_lookup; eauto|]. intros Δ σ ρ Hg.
  destruct (genv_lookup _ _ _ H1 _ _ _ Hg) as (i & R & P & El & a & Ea & Hp & HE).
  exists i, R, P, El, a, (ρ x). repeat split; auto. constructor.
Qed.

Lemma glu_case_exp_sub : forall Γ Γ' τ M A, wf_sub Γ Γ' τ -> wf_exp Γ' A M -> glu_sub Γ τ Γ' -> glu_exp Γ' M A ->
  glu_exp Γ (a_sub M τ) (a_sub A τ).
Proof.
  intros * Hτ HM Gτ [[k [HAk GA]] GM]. split.
  - exists k. split; [eapply typ_sub; eauto|]. intros Δ σ ρ Hg.
    destruct (Gτ _ _ _ Hg) as (ρ' & Eτ & Hg').
    destruct (GA _ _ _ Hg') as (R & P & El & a & Ea & Hp & HP).
    assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
    exists R, P, El, a. split; [econstructor; eauto|split; auto].
    eapply pc_P_resp; [exact Hp|exact HP|eapply typ_sub; eauto with syn|eapply typ_sub_compose; eauto].
  - intros Δ σ ρ Hg. destruct (Gτ _ _ _ Hg) as (ρ' & Eτ & Hg').
    destruct (GM _ _ _ Hg') as (i & R & P & El & a & m & Ea & Hp & Em & HE).
    assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
    exists i, R, P, El, a, m. split; [econstructor; eauto|split; auto]. split; [econstructor; eauto|].
    eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact HE|eapply typ_sub; eauto with syn|eapply typ_sub_compose; eauto]| |].
    + eapply wf_exp_sub; eauto. eapply wf_exp_sub; eauto.
    + eapply conv_eq; [eapply wf_exp_eq_sub_compose; eauto| |eapply typ_sub_compose; eauto]; eauto with syn.
Qed.

Lemma glu_case_exp_subtyp : forall Γ M A A' i, wf_exp Γ A M -> wf_exp Γ (a_typ i) A' -> wf_subtyp Γ A A' ->
  glu_exp Γ M A -> glu_exp Γ A' (a_typ i) -> glu_exp Γ M A'.
Proof.
  intros * HM HA' Hsub [_ GM] [_ GA']. pose proof (glu_typ_of_trm _ _ _ HA' GA') as [_ GA''].
  split; [exists i; apply glu_typ_of_trm; auto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (GM _ _ _ Hg) as (i0 & R & P & El & a & m & Ea & Hp & Em & HE).
  destruct (GA'' _ _ _ Hg) as (R' & P' & El' & a' & Ea' & Hp' & HP').
  destruct per_ft2 as (_ & _ & _ & _ & _ & _ & Hst).
  destruct (Hst _ _ _ Hsub _ _ (genv_env_rel _ _ _ _ Hg)) as (k & a0 & a0' & Ea0 & Ea0' & Hps). dir_det.
  exists i, R', P', El', a', m. repeat split; auto.
  set (K := max k (max i0 i)).
  eapply (glu_subtyp K a a'); [eapply psub_cumu_le; eauto; lia|eapply per_cumu_le; eauto; lia|eapply per_cumu_le; eauto; lia|exact HP'| |exact HE].
  eapply wf_exp_sub; eauto. eapply wf_exp_subtyp; eauto.
Qed.

Lemma pi_body_of : forall Γ A B k Δ σ ρ a IR IP IEl (OR : domain -> domain -> rel) (OP : domain -> domain -> tpred) (OEl : domain -> domain -> epred),
  wf_exp Γ (a_typ k) A -> wf_exp (A :: Γ) (a_typ k) B -> glu_typ_u Γ A k -> glu_typ_u (A :: Γ) B k ->
  genv Γ Δ σ ρ -> eval_exp A ρ a -> pc k (Ufam k) IR IP IEl a a ->
  (forall c c', IR c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B (extend_env ρ c') b') ->
  (forall c c' b b', IR c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B (extend_env ρ c') b' -> pc k (Ufam k) (OR c c') (OP c c') (OEl c c') b b') ->
  pi_body IP IEl OP k Δ (a_sub (a_pi A B) σ) (a_sub A σ) (a_sub B (Syntax.q σ)) /\
  sigma_body IP IEl OP k Δ (a_sub (a_sigma A B) σ) (a_sub A σ) (a_sub B (Syntax.q σ)).
Proof.
  intros * HA HB [_ GA] [_ GB] Hg EaA Hd Hex Hcod.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (EIR & EIP & EIE).
  assert (HO : forall Δ' τ N n, wk Δ' τ Δ -> IEl Δ' (a_sub (a_sub A σ) τ) N n -> OP n n k Δ' (a_sub (a_sub B (Syntax.q σ)) (a_extend τ N))).
  { intros Δ' τ N n Hw HN.
    assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    assert (HN' : ElA Δ' (a_sub (a_sub A σ) τ) N n) by (apply EIE; auto).
    pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HA EaA HpA HPA HN') as Hg'.
    destruct (GB _ _ _ Hg') as (RB & PB & ElB & b & Eb & HpB & HPB).
    assert (Hn : IR n n) by (eapply pc_El_R; eauto).
    destruct (Hex _ _ Hn) as (b0 & b0' & Eb0 & Eb0'). dir_det.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ (Hcod _ _ _ _ Hn Eb Eb) HpB) as (_ & EOP & _).
    apply EOP. eapply pc_P_resp; [exact HpB|exact HPB| |].
    - eapply typ_sub; [|eapply typ_sub; eauto with syn]. eapply ext_typ; eauto with syn. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'.
    - apply eq_sym. eapply typ_q_ext; eauto. eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN'. }
  split.
  - split; [eapply typ_sub; eauto; eapply wf_pi; eauto|]. split; [eapply wf_exp_eq_pi_sub; eauto|].
    split; [eauto with syn|]. split; [apply EIP; auto|exact HO].
  - split; [eapply typ_sub; eauto; eapply wf_sigma; eauto|]. split; [eapply wf_exp_eq_sigma_sub; eauto|].
    split; [eauto with syn|]. split; [apply EIP; auto|exact HO].
Qed.

Lemma glu_typ_eq : forall Γ A M N i, wf_exp Γ (a_typ i) A -> wf_exp Γ A M -> wf_exp Γ A N ->
  glu_typ_u Γ A i -> glu_trm Γ M A -> glu_trm Γ N A -> glu_typ_u Γ (a_eq A M N) i.
Proof.
  intros * HA HM HN [_ GA] GM GN. split; [eapply wf_eq; eauto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (per_part_univ Γ i (a_eq A M N) ρ ltac:(eapply wf_eq; eauto) (genv_env_rel _ _ _ _ Hg)) as (R & P & El & x & Ex & Hp).
  inversion Ex; subst.
  match goal with HA0 : eval_exp A ρ ?a, HM0 : eval_exp M ρ ?m1, HN0 : eval_exp N ρ ?m2 |- _ =>
    rename HA0 into EaA; rename HM0 into Em1; rename HN0 into Em2; exists R, P, El, (d_eq a m1 m2) end.
  split; [econstructor; eauto|]. split; auto.
  pose proof Hp as Hp'.
  apply pc_inv_eq_l in Hp' as (? & ? & ? & IR & IP & IEl & E & Hd & _ & _ & HR & HP & HE). injection E as <- <- <-.
  destruct (GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (_ & EIP & _).
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & n1 & Ea1 & Hp1 & En1 & HE1). dir_det.
  destruct (GN _ _ _ Hg) as (i2 & R2 & P2 & El2 & a2 & n2 & Ea2 & Hp2 & En2 & HE2). dir_det.
  destruct (per_glu_real _ _ _ _ _ _ Hp1) as (_ & Hb1 & _). destruct (per_glu_real _ _ _ _ _ _ Hp2) as (_ & Hb2 & _).
  apply HP. exists (a_sub A σ), (a_sub M σ), (a_sub N σ).
  split; [eapply typ_sub; eauto; eapply wf_eq; eauto|]. split; [eapply wf_exp_eq_eq_sub; eauto|].
  split; [apply EIP; auto|]. split; [eapply wf_exp_sub; eauto|]. split; [eapply wf_exp_sub; eauto|].
  split; intros Δ' τ Hw; [eapply Hb1|eapply Hb2]; eauto.
Qed.

Lemma glu_case_eq : forall Γ A M N i, wf_exp Γ (a_typ i) A -> wf_exp Γ A M -> wf_exp Γ A N ->
  glu_exp Γ A (a_typ i) -> glu_exp Γ M A -> glu_exp Γ N A -> glu_exp Γ (a_eq A M N) (a_typ i).
Proof.
  intros * HA HM HN [_ GA] [_ GM] [_ GN]. split; [exists (S i); apply glu_typ_univ; eauto with syn|].
  apply glu_trm_of_typ. eapply glu_typ_eq; eauto using glu_typ_of_trm.
Qed.

Lemma glu_case_refl : forall Γ A M i, wf_exp Γ (a_typ i) A -> wf_exp Γ A M ->
  glu_exp Γ A (a_typ i) -> glu_exp Γ M A -> glu_exp Γ (a_refl A M) (a_eq A M M).
Proof.
  intros * HA HM [_ GA0] [_ GM]. pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA.
  split; [exists i; eapply glu_typ_eq; eauto|]. intros Δ σ ρ Hg.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (per_part _ _ _ ρ (wf_refl _ _ _ _ HA HM) (genv_env_rel _ _ _ _ Hg)) as (i0 & R & P & El & x & r & Ex & Hp & Er & Hr).
  inversion Ex; subst. inversion Er; subst. dir_det.
  match goal with HA0 : eval_exp A ρ ?a, HM0 : eval_exp M ρ ?m |- _ => rename HA0 into EaA; rename HM0 into Em end.
  pose proof Hp as Hp'.
  apply pc_inv_eq_l in Hp' as (? & ? & ? & IR & IP & IEl & E & Hd & _ & _ & HR & HP & HE). injection E as <- <- <-.
  destruct (proj2 GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (_ & EIP & EIE).
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & n1 & Ea1 & Hp1 & En1 & HE1). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hp1) as (_ & _ & EIE1).
  destruct (per_glu_real _ _ _ _ _ _ Hp1) as (_ & Hb1 & _).
  do 6 eexists. split; [econstructor; eauto|]. split; [exact Hp|]. split; [econstructor; eauto|].
  apply HE. unfold eq_El.
  split; [eapply wf_exp_sub; eauto; eapply wf_refl; eauto|]. split; [auto|].
  exists i, (a_sub A σ), (a_sub M σ), (a_sub M σ). split.
  - split; [eapply typ_sub; eauto; eapply wf_eq; eauto|]. split; [eapply wf_exp_eq_eq_sub; eauto|].
    split; [apply EIP; auto|]. split; [eapply wf_exp_sub; eauto|]. split; [eapply wf_exp_sub; eauto|].
    split; intros Δ' τ Hw; eapply Hb1; eauto.
  - left. eexists; exists (a_sub M σ). split; [reflexivity|]. split; [eapply wf_exp_eq_refl_sub; eauto|].
    split; [apply exp_eq_refl; eapply wf_exp_sub; eauto|]. split; [apply exp_eq_refl; eapply wf_exp_sub; eauto|].
    apply EIE1. auto.
Qed.

(* the β-equation used for λ *)
Lemma fn_beta_sub : forall Γ Δ' σ' A B M N m, wf_sub Δ' Γ σ' -> wf_exp Γ (a_typ m) A -> wf_exp (A :: Γ) (a_typ m) B ->
  wf_exp (A :: Γ) B M -> wf_exp Δ' (a_sub A σ') N ->
  wf_exp_eq Δ' (a_sub B (a_extend σ' N)) (a_app (a_fn (a_sub A σ') (a_sub M (Syntax.q σ'))) N) (a_sub M (a_extend σ' N)).
Proof.
  intros * Hσ HA HB HM HN.
  assert (HAs : wf_exp Δ' (a_typ m) (a_sub A σ')) by eauto with syn.
  assert (Hq : wf_sub (a_sub A σ' :: Δ') (A :: Γ) (Syntax.q σ')) by eauto with syn.
  assert (HBs : wf_exp (a_sub A σ' :: Δ') (a_typ m) (a_sub B (Syntax.q σ'))) by eauto with syn.
  assert (HMs : wf_exp (a_sub A σ' :: Δ') (a_sub B (Syntax.q σ')) (a_sub M (Syntax.q σ'))) by (eapply wf_exp_sub; eauto).
  assert (Hid : wf_sub Δ' (a_sub A σ' :: Δ') (a_extend a_id N)) by (eapply id_ext_typ; eauto).
  assert (HE : wf_exp_eq Δ' (a_typ m) (a_sub (a_sub B (Syntax.q σ')) (a_extend a_id N)) (a_sub B (a_extend σ' N))) by (eapply typ_q_id_ext; eauto).
  assert (HBt : wf_exp Δ' (a_typ m) (a_sub B (a_extend σ' N))) by (eapply typ_sub; [eapply ext_typ; eauto|exact HB]).
  assert (Hqe : wf_sub_eq Δ' (A :: Γ) (a_compose (Syntax.q σ') (a_extend a_id N)) (a_extend σ' N)) by (eapply q_id_ext; eauto).
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_pi_beta; eauto|exact HBt|exact HE]|].
  eapply eq_trans; [eapply conv_eq; [eapply exp_sub_eq_compose; eauto|exact HBt|exact HE]|].
  eapply conv_eq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HM|exact Hqe]|exact HBt|].
  eapply typ_eq_sub2; eauto with syn.
Qed.

Lemma glu_case_fn : forall Γ A B M i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) B M ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) M B -> glu_exp Γ (a_fn A M) (a_pi A B).
Proof.
  intros * HA HM [_ GA0] [[kB GB] GM].
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA.
  assert (HB : wf_exp (A :: Γ) (a_typ kB) B) by (destruct GB; auto).
  assert (Hfn : wf_exp Γ (a_pi A B) (a_fn A M)) by (eapply wf_fn; eauto).
  destruct (tv_part _ _ _ Hfn) as [j Hv].
  set (m := max j (max i kB)).
  assert (GAm : glu_typ_u Γ A m) by (eapply glu_typ_lift; eauto; lia).
  assert (GBm : glu_typ_u (A :: Γ) B m) by (eapply glu_typ_lift; eauto; lia).
  assert (HAm : wf_exp Γ (a_typ m) A) by (eapply lift_exp; eauto; lia).
  assert (HBm : wf_exp (A :: Γ) (a_typ m) B) by (eapply lift_exp; eauto; lia).
  assert (GP : glu_typ_u Γ (a_pi A B) m).
  { eapply glu_typ_pi; eauto. intros. destruct (Hv _ H) as (R & P & El & x & Ex & Hp). exists R, P, El, x. split; auto. eapply per_cumu_le; eauto; lia. }
  split; [exists m; exact GP|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (Hv _ (genv_env_rel _ _ _ _ Hg)) as (R & P & El & x & Ex & Hp0).
  assert (Hp : per m R P El x x) by (eapply per_cumu_le; eauto; lia).
  destruct (per_part _ _ _ ρ Hfn (genv_env_rel _ _ _ _ Hg)) as (i0 & R0 & P0 & El0 & x0 & f & Ex0 & Hp1 & Ef & Hf). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp Hp1) as (ER & _ & _).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  inversion Ef; subst.
  pose proof Hp as Hp'.
  apply pc_inv_pi_l in Hp' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HPp & HE). injection E as <- <- <-.
  destruct (pi_body_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAm HBm GAm GBm Hg EaA Hd Hex Hcod) as [Hbody _].
  destruct (proj2 GAm _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (_ & _ & EIE).
  do 6 eexists. split; [eauto|]. split; [exact Hp|]. split; [constructor|].
  apply HE. split; [eapply wf_exp_sub; eauto|]. split; [apply ER; auto|].
  exists m, (a_sub A σ), (a_sub B (Syntax.q σ)). split; [exact Hbody|].
  intros Δ' τ N n Hw HN.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (HN' : ElA Δ' (a_sub (a_sub A σ) τ) N n) by (apply EIE; auto).
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HAm EaA HpA HPA HN') as Hg'.
  destruct (GM _ _ _ Hg') as (i2 & R2 & P2 & El2 & b & fn & Eb & Hp2 & Efn & HE2).
  exists fn. split; [constructor; auto|].
  assert (Hn : IR n n) by (eapply pc_El_R; eauto).
  destruct (Hex _ _ Hn) as (b0 & b0' & Eb0 & Eb0'). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ (Hcod _ _ _ _ Hn Eb Eb) Hp2) as (_ & _ & EOE).
  apply EOE.
  assert (Hσ' : wf_sub Δ' Γ (a_compose σ τ)) by eauto with syn.
  assert (HNt : wf_exp Δ' (a_sub (a_sub A σ) τ) N) by (eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HN').
  assert (HNt' : wf_exp Δ' (a_sub A (a_compose σ τ)) N) by (eapply conv; [exact HNt|eauto with syn|eapply typ_sub_eq_compose; eauto]).
  assert (HAs : wf_exp Δ (a_typ m) (a_sub A σ)) by eauto with syn.
  assert (HBt : wf_exp Δ' (a_typ m) (a_sub (a_sub B (Syntax.q σ)) (a_extend τ N))).
  { eapply typ_sub; [eapply ext_typ; [exact Hτ|exact HAs|exact HNt]|eapply typ_sub; [eapply q_typ; eauto|exact HBm]]. }
  assert (HTE : wf_exp_eq Δ' (a_typ m) (a_sub B (a_extend (a_compose σ τ) N)) (a_sub (a_sub B (Syntax.q σ)) (a_extend τ N))).
  { apply eq_sym; eapply typ_q_ext; eauto. }
  assert (HBs : wf_exp (a_sub A σ :: Δ) (a_typ m) (a_sub B (Syntax.q σ))) by eauto with syn.
  assert (Hfs : wf_exp Δ (a_pi (a_sub A σ) (a_sub B (Syntax.q σ))) (a_sub (a_fn A M) σ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_pi; eauto|eapply pi_typ_sub; eauto]. }
  eapply pc_El_resp_exp; [exact Hp2|eapply pc_El_resp_typ; [exact Hp2|exact HE2|exact HBt|exact HTE]| |].
  - eapply pi_app_typ; [exact Hτ|exact HAs|exact HBs|exact Hfs|exact HNt].
  - apply eq_sym. eapply conv_eq; [|exact HBt|exact HTE].
    eapply eq_trans; [|eapply fn_beta_sub; eauto].
    eapply app_eq_gen; [exact Hσ'|exact HAm|exact HBm| |exact HNt'|apply exp_eq_refl; exact HNt'].
    eapply eq_trans; [eapply exp_sub_eq_compose'; [exact Hτ|exact Hs|eapply wf_pi; eauto|exact Hfn]|].
    eapply wf_exp_eq_fn_sub; eauto.
Qed.

Lemma glu_case_app : forall Γ A B M N i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  wf_exp Γ (a_pi A B) M -> wf_exp Γ A N ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ M (a_pi A B) -> glu_exp Γ N A ->
  glu_exp Γ (a_app M N) (a_sub B (a_extend a_id N)).
Proof.
  intros * HA HB HM HN [_ GA0] [_ GB0] [_ GM] [_ GN].
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA. pose proof (glu_typ_of_trm _ _ _ HB GB0) as GB.
  pose proof (glu_typ_ext_id _ _ _ _ _ _ GB GA HN GN) as GBN.
  split; [exists i; exact GBN|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & x & f & Ex & Hp1 & Ef & HE1).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  pose proof Hp1 as Hp1'.
  apply pc_inv_pi_l in Hp1' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HPp & HE). injection E as <- <- <-.
  apply HE in HE1 as (_ & _ & k & A' & B' & (HT' & HTe' & HB' & HIP' & HO') & Happ).
  destruct (GN _ _ _ Hg) as (i2 & R2 & P2 & El2 & a2 & n & Ea2 & Hp2 & En & HE2). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hp2) as (_ & _ & EIE).
  destruct (proj2 GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (_ & EIP & _).
  assert (HAE : wf_exp_eq Δ (a_typ (max i k)) (a_sub A σ) A') by (eapply glu_eq_typ; [exact Hd|apply EIP; exact HPA|exact HIP']).
  assert (HA' : wf_exp Δ (a_typ k) A') by (eapply (pc_P_typ _ _ _ _ _ _ _ Hd); exact HIP').
  assert (HNσ : IEl Δ (a_sub A' a_id) (a_sub N σ) n).
  { eapply pc_El_resp_typ with (k := max i k); [exact Hd|apply EIE; exact HE2|eapply lift_exp; [eapply typ_sub; [eapply wf_sub_id; auto|exact HA']|lia]|].
    eapply eq_trans; [exact HAE|]. apply eq_sym. apply eq_max_r. apply typ_id_sub; auto. }
  destruct (Happ _ _ _ _ (wk_refl _ Hc) HNσ) as (fn & Efn & HOn).
  assert (Hn : IR n n) by (eapply pc_El_R; eauto).
  destruct (Hex _ _ Hn) as (b & b' & Eb & Eb'). dir_det.
  pose proof (Hcod _ _ _ _ Hn Eb Eb) as Dn.
  exists i1, (OR n n), (OP n n), (OEl n n), b, fn.
  split; [econstructor; [econstructor; [constructor|eauto]|eauto]|]. split; [exact Dn|]. split; [econstructor; eauto|].
  (* types *)
  destruct (proj2 GBN _ _ _ Hg) as (RB & PB & ElB & b1 & Eb1 & HpB & HPB).
  inversion Eb1; subst. match goal with H : eval_sub (a_extend a_id N) ρ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub a_id ρ _ |- _ => inversion H; subst end. dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Dn HpB) as (_ & EOP & _).
  assert (HOP : OP n n k Δ (a_sub B' (a_extend a_id (a_sub N σ)))) by (apply HO'; [apply wk_refl; auto|exact HNσ]).
  assert (HTE : wf_exp_eq Δ (a_typ (max k i)) (a_sub B' (a_extend a_id (a_sub N σ))) (a_sub (a_sub B (a_extend a_id N)) σ)).
  { eapply glu_eq_typ; [exact Dn|exact HOP|apply EOP; exact HPB]. }
  assert (HBt : wf_exp Δ (a_typ i) (a_sub (a_sub B (a_extend a_id N)) σ)) by (eapply typ_sub; [exact Hs|eapply typ_sub; [eapply id_ext_typ; [exact HA|exact HN]|exact HB]]).
  eapply pc_El_resp_exp; [exact Dn|eapply pc_El_resp_typ with (k := max k i); [exact Dn|exact HOn|eapply lift_exp; [exact HBt|lia]|exact HTE]| |].
  - eapply wf_exp_sub; eauto. eapply wf_app; eauto.
  - assert (HMσ : wf_exp Δ (a_sub (a_pi A B) σ) (a_sub M σ)) by (eapply wf_exp_sub; eauto).
    assert (HNσ' : wf_exp Δ (a_sub A σ) (a_sub N σ)) by (eapply wf_exp_sub; eauto).
    apply eq_sym. eapply conv_eq; [|exact HBt|].
    + eapply eq_trans; [eapply wf_exp_eq_app_sub; eauto|].
      eapply app_eq_gen; [exact Hs|exact HA|exact HB| |exact HNσ'|apply exp_eq_refl; exact HNσ'].
      apply eq_sym. eapply wf_exp_eq_sub_id; exact HMσ.
    + apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; eauto using id_ext_typ|].
      eapply typ_eq_sub2; eauto with syn. eapply id_ext_compose; eauto.
Qed.

Lemma glu_case_fst : forall Γ A B M i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B -> wf_exp Γ (a_sigma A B) M ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ M (a_sigma A B) -> glu_exp Γ (a_fst M) A.
Proof.
  intros * HA HB HM [_ GA0] [_ GB0] [_ GM].
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA.
  split; [exists i; exact GA|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & x & p & Ex & Hp1 & Ep & HE1).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  pose proof Hp1 as Hp1'.
  apply pc_inv_sigma_l in Hp1' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HPs & HE). injection E as <- <- <-.
  apply HE in HE1 as (_ & _ & k & A' & B' & (HT' & HTe' & HB' & HIP' & HO') & p1 & p2 & Ep1 & Ep2 & HI & HO).
  destruct (proj2 GA _ _ _ Hg) as (RA & PA & ElA & a0 & Ea0 & HpA & HPA). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd HpA) as (_ & EIP & _).
  assert (HAE : wf_exp_eq Δ (a_typ (max k i)) A' (a_sub A σ)) by (eapply glu_eq_typ; [exact Hd|exact HIP'|apply EIP; exact HPA]).
  exists i1, IR, IP, IEl; eexists; exists p1. split; [exact EaA|]. split; [exact Hd|]. split; [econstructor; eauto|].
  assert (HAs : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  eapply pc_El_resp_exp; [exact Hd|eapply pc_El_resp_typ with (k := max k i); [exact Hd|exact HI|eapply lift_exp; [exact HAs|lia]|exact HAE]| |].
  - eapply wf_exp_sub; eauto. eapply wf_fst; eauto.
  - apply eq_sym. eapply wf_exp_eq_fst_sub; eauto.
Qed.

Lemma glu_case_snd : forall Γ A B M i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B -> wf_exp Γ (a_sigma A B) M ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ M (a_sigma A B) ->
  glu_exp Γ (a_snd M) (a_sub B (a_extend a_id (a_fst M))).
Proof.
  intros * HA HB HM GA1 GB1 GM1.
  pose proof (glu_case_fst _ _ _ _ _ HA HB HM GA1 GB1 GM1) as [_ GF].
  destruct GA1 as [_ GA0]. destruct GB1 as [_ GB0]. destruct GM1 as [_ GM].
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA. pose proof (glu_typ_of_trm _ _ _ HB GB0) as GB.
  assert (HF : wf_exp Γ A (a_fst M)) by (eapply wf_fst; eauto).
  pose proof (glu_typ_ext_id _ _ _ _ _ _ GB GA HF GF) as GBF.
  split; [exists i; exact GBF|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & x & p & Ex & Hp1 & Ep & HE1).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  pose proof Hp1 as Hp1'.
  apply pc_inv_sigma_l in Hp1' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HPs & HE). injection E as <- <- <-.
  apply HE in HE1 as (_ & _ & k & A' & B' & (HT' & HTe' & HB' & HIP' & HO') & p1 & p2 & Ep1 & Ep2 & HI & HO).
  assert (Hn : IR p1 p1) by (eapply pc_El_R; eauto).
  destruct (Hex _ _ Hn) as (b & b' & Eb & Eb'). dir_det.
  pose proof (Hcod _ _ _ _ Hn Eb Eb) as Dn.
  assert (Efst : eval_exp (a_fst M) ρ p1) by (econstructor; eauto).
  exists i1, (OR p1 p1), (OP p1 p1), (OEl p1 p1), b, p2.
  split; [econstructor; [econstructor; [constructor|exact Efst]|exact Eb]|]. split; [exact Dn|]. split; [econstructor; eauto|].
  destruct (proj2 GBF _ _ _ Hg) as (RB & PB & ElB & b1 & Eb1 & HpB & HPB).
  inversion Eb1; subst. match goal with H : eval_sub (a_extend a_id (a_fst M)) ρ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub a_id ρ _ |- _ => inversion H; subst end. dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Dn HpB) as (_ & EOP & _).
  assert (HA' : wf_exp Δ (a_typ k) A') by (eapply (pc_P_typ _ _ _ _ _ _ _ Hd); exact HIP').
  assert (HIid : IEl Δ (a_sub A' a_id) (a_fst (a_sub M σ)) p1).
  { eapply pc_El_resp_typ; [exact Hd|exact HI|eapply typ_sub; [eapply wf_sub_id; auto|exact HA']|apply eq_sym, typ_id_sub; auto]. }
  assert (HOP : OP p1 p1 k Δ (a_sub B' (a_extend a_id (a_fst (a_sub M σ))))) by (apply HO'; [apply wk_refl; auto|exact HIid]).
  assert (HTE : wf_exp_eq Δ (a_typ (max k i)) (a_sub B' (a_extend a_id (a_fst (a_sub M σ)))) (a_sub (a_sub B (a_extend a_id (a_fst M))) σ)).
  { eapply glu_eq_typ; [exact Dn|exact HOP|apply EOP; exact HPB]. }
  assert (HBt : wf_exp Δ (a_typ i) (a_sub (a_sub B (a_extend a_id (a_fst M))) σ)) by (eapply typ_sub; [exact Hs|eapply typ_sub; [eapply id_ext_typ; [exact HA|exact HF]|exact HB]]).
  eapply pc_El_resp_exp; [exact Dn|eapply pc_El_resp_typ with (k := max k i); [exact Dn|exact HO|eapply lift_exp; [exact HBt|lia]|exact HTE]| |].
  - eapply wf_exp_sub; eauto. eapply wf_snd; eauto.
  - apply eq_sym. eapply conv_eq; [eapply wf_exp_eq_snd_sub; eauto|exact HBt|].
    apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hs|eapply id_ext_typ; [exact HA|exact HF]|exact HB]|].
    eapply typ_eq_sub2; [eauto with syn| |exact HB].
    eapply wf_sub_eq_trans; [eapply id_ext_compose; eauto|].
    eapply wf_sub_eq_extend_cong; [apply sub_eq_refl; auto|exact HA|eapply wf_exp_eq_fst_sub; eauto].
Qed.

Lemma glu_case_pair : forall Γ A B M N i, wf_exp Γ (a_typ i) A -> wf_exp (A :: Γ) (a_typ i) B ->
  wf_exp Γ A M -> wf_exp Γ (a_sub B (a_extend a_id M)) N ->
  glu_exp Γ A (a_typ i) -> glu_exp (A :: Γ) B (a_typ i) -> glu_exp Γ M A -> glu_exp Γ N (a_sub B (a_extend a_id M)) ->
  glu_exp Γ (a_pair M A N B) (a_sigma A B).
Proof.
  intros * HA HB HM HN [_ GA0] [_ GB0] [_ GM] [_ GN].
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as GA. pose proof (glu_typ_of_trm _ _ _ HB GB0) as GB.
  assert (HS : wf_exp Γ (a_typ i) (a_sigma A B)) by (eapply wf_sigma; eauto).
  assert (Hpr : wf_exp Γ (a_sigma A B) (a_pair M A N B)) by (eapply wf_pair; eauto).
  split; [exists i; eapply glu_typ_sigma; eauto; intros; eapply per_part_univ; eauto|].
  intros Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (per_part _ _ _ ρ Hpr (genv_env_rel _ _ _ _ Hg)) as (i0 & R & P & El & x & p & Ex & Hp0 & Ep & Hr).
  set (K := max i0 i).
  assert (Hp : per K R P El x x) by (eapply per_cumu_le; eauto; lia).
  assert (GAK : glu_typ_u Γ A K) by (eapply glu_typ_lift; eauto; lia).
  assert (GBK : glu_typ_u (A :: Γ) B K) by (eapply glu_typ_lift; eauto; lia).
  assert (HAK : wf_exp Γ (a_typ K) A) by (eapply lift_exp; eauto; lia).
  assert (HBK : wf_exp (A :: Γ) (a_typ K) B) by (eapply lift_exp; eauto; lia).
  inversion Ex; subst. match goal with H : eval_exp A ρ _ |- _ => rename H into EaA end.
  inversion Ep; subst. match goal with H : eval_exp M ρ _ |- _ => rename H into Em end.
  match goal with H : eval_exp N ρ _ |- _ => rename H into En end.
  pose proof Hp as Hp'.
  apply pc_inv_sigma_l in Hp' as (? & ? & ? & IR & IP & IEl & OR & OP & OEl & E & Hd & Hex & Hcod & HR & HPs & HE). injection E as <- <- <-.
  destruct (pi_body_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAK HBK GAK GBK Hg EaA Hd Hex Hcod) as [_ Hbody].
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & m1 & Ea1 & Hp1 & Em1 & HE1). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hd Hp1) as (_ & _ & EIE).
  destruct (GN _ _ _ Hg) as (i2 & R2 & P2 & El2 & b2 & n2 & Eb2 & Hp2 & En2 & HE2). dir_det.
  pose proof (pisig_e_ext_id_inv _ _ _ _ _ Em Eb2) as Eb.
  assert (Hn : IR _ _) by (eapply pc_El_R; [exact Hd|apply EIE; exact HE1]).
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ (Hcod _ _ _ _ Hn Eb Eb) Hp2) as (_ & _ & EOE).
  do 6 eexists. split; [eauto|]. split; [exact Hp|]. split; [econstructor; eauto|].
  apply HE. split; [eapply wf_exp_sub; eauto|]. split; [exact Hr|].
  exists K, (a_sub A σ), (a_sub B (Syntax.q σ)). split; [exact Hbody|].
  do 2 eexists. split; [constructor|]. split; [constructor|].
  (* syntactic facts *)
  assert (HAs : wf_exp Δ (a_typ K) (a_sub A σ)) by eauto with syn.
  assert (HBs : wf_exp (a_sub A σ :: Δ) (a_typ K) (a_sub B (Syntax.q σ))) by eauto with syn.
  assert (HMs : wf_exp Δ (a_sub A σ) (a_sub M σ)) by (eapply wf_exp_sub; eauto).
  assert (HEq1 : wf_exp_eq Δ (a_typ K) (a_sub (a_sub B (a_extend a_id M)) σ) (a_sub (a_sub B (Syntax.q σ)) (a_extend a_id (a_sub M σ)))).
  { eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hs|eapply id_ext_typ; eauto|exact HBK]|].
    eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|eapply id_ext_compose; eauto|exact HBK]|].
    apply eq_sym. eapply typ_q_id_ext; eauto. }
  assert (HNs : wf_exp Δ (a_sub (a_sub B (Syntax.q σ)) (a_extend a_id (a_sub M σ))) (a_sub N σ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eapply typ_sub; eauto using id_ext_typ|exact HEq1]. }
  assert (Hpe : wf_exp_eq Δ (a_sigma (a_sub A σ) (a_sub B (Syntax.q σ))) (a_sub (a_pair M A N B) σ)
                  (a_pair (a_sub M σ) (a_sub A σ) (a_sub N σ) (a_sub B (Syntax.q σ)))).
  { eapply conv_eq; [eapply wf_exp_eq_pair_sub; eauto|eapply wf_sigma; eauto|eapply sigma_typ_sub; eauto]. }
  assert (Hps : wf_exp Δ (a_sigma (a_sub A σ) (a_sub B (Syntax.q σ))) (a_sub (a_pair M A N B) σ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_sigma; eauto|eapply sigma_typ_sub; eauto]. }
  assert (Hfst : wf_exp_eq Δ (a_sub A σ) (a_fst (a_sub (a_pair M A N B) σ)) (a_sub M σ)).
  { eapply eq_trans; [eapply wf_exp_eq_fst_cong with (B := a_sub B (Syntax.q σ)); eauto|].
    eapply wf_exp_eq_fst_beta; eauto. }
  assert (HBf : wf_exp_eq Δ (a_typ K) (a_sub (a_sub B (Syntax.q σ)) (a_extend a_id (a_sub M σ)))
                  (a_sub (a_sub B (Syntax.q σ)) (a_extend a_id (a_fst (a_sub (a_pair M A N B) σ))))).
  { eapply typ_eq_sub2; [eapply id_ext_typ; eauto| |exact HBs].
    eapply wf_sub_eq_extend_cong; [apply sub_eq_refl; apply wf_sub_id; auto|exact HAs|].
    eapply conv_eq; [apply eq_sym; exact Hfst|eapply typ_sub; [apply wf_sub_id; auto|exact HAs]|apply eq_sym, typ_id_sub; auto]. }
  assert (Hft : wf_exp Δ (a_sub A σ) (a_fst (a_sub (a_pair M A N B) σ))) by (eapply wf_fst; eauto).
  split.
  - apply EIE. eapply pc_El_resp_exp; [exact Hp1|exact HE1| |apply eq_sym; exact Hfst]. exact Hft.
  - apply EOE. eapply pc_El_resp_exp; [exact Hp2|eapply pc_El_resp_typ; [exact Hp2|exact HE2| |eapply eq_trans; [exact HEq1|exact HBf]]| |].
    + eapply typ_sub; [eapply id_ext_typ; eauto|exact HBs].
    + eapply wf_snd; eauto.
    + apply eq_sym. eapply eq_trans; [eapply wf_exp_eq_snd_cong with (A := a_sub A σ); eauto|].
      eapply conv_eq; [eapply wf_exp_eq_snd_beta; eauto|eapply typ_sub; [eapply id_ext_typ; eauto|exact HBs]|exact HBf].
Qed.

(* ===== substitutions ===== *)
Lemma glu_case_sub_id : forall Γ, wf_ctx Γ -> glu_sub Γ a_id Γ.
Proof.
  intros Γ Hc Δ σ ρ Hg. exists ρ. split; [constructor|].
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  eapply genv_resp; [exact Hg|eauto with syn|]. apply wf_sub_eq_sym, wf_sub_eq_id_compose_right; auto.
Qed.

Lemma glu_case_sub_weaken : forall Γ A, wf_ctx (A :: Γ) -> glu_sub (A :: Γ) a_weaken Γ.
Proof. intros Γ A Hc Δ σ ρ Hg. simpl in Hg. exists (drop_env ρ). split; [constructor|tauto]. Qed.

Lemma glu_case_sub_compose : forall Γ1 Γ2 Γ3 σ1 σ2, wf_sub Γ1 Γ2 σ2 -> wf_sub Γ2 Γ3 σ1 ->
  glu_sub Γ1 σ2 Γ2 -> glu_sub Γ2 σ1 Γ3 -> glu_sub Γ1 (a_compose σ1 σ2) Γ3.
Proof.
  intros * H2 H1 G2 G1 Δ σ ρ Hg. assert (Hs : wf_sub Δ Γ1 σ) by eauto with syn.
  destruct (G2 _ _ _ Hg) as (ρ2 & E2 & Hg2). destruct (G1 _ _ _ Hg2) as (ρ3 & E3 & Hg3).
  exists ρ3. split; [econstructor; eauto|].
  eapply genv_resp; [exact Hg3|eauto with syn|]. apply wf_sub_eq_sym; eapply compose_assoc_eq; [exact H1|exact H2|exact Hs].
Qed.

Lemma glu_case_sub_extend : forall Γ Δ0 σ0 A M i, wf_sub Γ Δ0 σ0 -> wf_exp Δ0 (a_typ i) A -> wf_exp Γ (a_sub A σ0) M ->
  glu_sub Γ σ0 Δ0 -> glu_exp Δ0 A (a_typ i) -> glu_exp Γ M (a_sub A σ0) -> glu_sub Γ (a_extend σ0 M) (A :: Δ0).
Proof.
  intros * Hσ0 HA HM G0 [_ GA0] [_ GM] Δ σ ρ Hg.
  pose proof (glu_typ_of_trm _ _ _ HA GA0) as [_ GA].
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (G0 _ _ _ Hg) as (ρ0 & E0 & Hg0).
  destruct (GA _ _ _ Hg0) as (RA & PA & ElA & a & Ea & HpA & HPA).
  destruct (GM _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & m & Ea1 & Hp1 & Em & HE1).
  inversion Ea1; subst. match goal with H : eval_sub σ0 ρ _ |- _ => rename H into E0' end. dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp1 HpA) as (_ & _ & EE).
  exists (extend_env ρ0 m). split; [constructor; auto|].
  assert (Hst : wf_sub Δ Δ0 (a_compose σ0 σ)) by eauto with syn.
  assert (HE1' : ElA Δ (a_sub (a_sub A (a_compose σ0 σ)) a_id) (a_sub M σ) m).
  { eapply pc_El_resp_typ; [exact HpA|apply EE; exact HE1|eapply typ_sub; [apply wf_sub_id; auto|eauto with syn]|].
    eapply eq_trans; [eapply typ_sub_eq_compose; eauto|]. apply eq_sym, typ_id_sub; eauto with syn. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg0 (wk_refl _ Hc) HA Ea HpA HPA HE1') as Hg'.
  eapply genv_resp; [exact Hg'|eapply wf_sub_compose; [exact Hs|eapply wf_sub_extend; eauto]|].
  assert (HEC : wf_sub_eq Δ (A :: Δ0) (a_compose (a_extend σ0 M) σ) (a_extend (a_compose σ0 σ) (a_sub M σ))) by (eapply wf_sub_eq_extend_compose; eauto).
  assert (HMs : wf_exp Δ (a_sub A (a_compose σ0 σ)) (a_sub M σ)) by (eapply conv; [eapply wf_exp_sub; eauto|eauto with syn|apply eq_sym; eapply typ_sub_compose; eauto]).
  apply wf_sub_eq_sym. eapply wf_sub_eq_trans; [exact HEC|].
  eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_sym, wf_sub_eq_id_compose_left; exact Hst|exact HA|apply exp_eq_refl; exact HMs].
Qed.

Lemma glu_case_sub_subtyp : forall Γ Δ Δ' σ, glu_sub Γ σ Δ -> (forall Δ0 σ0 ρ, genv Δ Δ0 σ0 ρ -> genv Δ' Δ0 σ0 ρ) ->
  glu_sub Γ σ Δ'.
Proof. intros * G H Δ0 σ0 ρ Hg. destruct (G _ _ _ Hg) as (ρ' & E & Hg'). eauto. Qed.

(* ===== contexts ===== *)
Lemma glu_case_ctx_extend : forall Γ A i, wf_exp Γ (a_typ i) A -> ctx_glu Γ -> glu_exp Γ A (a_typ i) -> ctx_glu (A :: Γ).
Proof. intros * HA Hc [_ G]. simpl. split; auto. exists i. apply glu_typ_of_trm; auto. Qed.

Lemma glu_case_ctx_sub_extend : forall Γ Δ A A' i, wf_ctx_sub Γ Δ -> wf_exp Γ (a_typ i) A -> wf_exp Δ (a_typ i) A' -> wf_subtyp Γ A A' ->
  (forall Δ0 σ ρ, genv Γ Δ0 σ ρ -> genv Δ Δ0 σ ρ) -> glu_exp Γ A (a_typ i) -> glu_exp Δ A' (a_typ i) ->
  forall Δ0 σ ρ, genv (A :: Γ) Δ0 σ ρ -> genv (A' :: Δ) Δ0 σ ρ.
Proof.
  intros * Hcs HA HA' Hst IH [_ GA0] [_ GA'0] Δ0 σ ρ Hg. simpl in *.
  pose proof (glu_typ_of_trm _ _ _ HA' GA'0) as [_ GA'].
  destruct Hg as (Hs & Hg & i0 & R & P & El & a & Ea & Hp & HP & HE).
  assert (HcΔ : wf_ctx (A' :: Δ)) by eauto with syn.
  split; [eapply wf_sub_subtyp; [exact Hs|exact HcΔ|econstructor; eauto]|].
  pose proof (IH _ _ _ Hg) as Hg'. split; [exact Hg'|].
  destruct (GA' _ _ _ Hg') as (R' & P' & El' & a' & Ea' & Hp' & HP').
  destruct per_ft2 as (_ & _ & _ & _ & _ & _ & Hsub).
  destruct (Hsub _ _ _ Hst _ _ (genv_env_rel _ _ _ _ Hg)) as (k & a0 & a0' & Ea0 & Ea0' & Hps). dir_det.
  exists i, R', P', El', a'. split; auto. split; auto. split; auto.
  set (K := max k (max i0 i)).
  eapply (glu_subtyp K a a'); [eapply psub_cumu_le; eauto; lia|eapply per_cumu_le; eauto; lia|eapply per_cumu_le; eauto; lia|exact HP'| |exact HE].
  assert (Hw : wf_sub Δ0 Γ (a_compose a_weaken σ)) by eauto with syn.
  eapply wf_exp_subtyp; [exact (pc_El_typ _ _ _ _ _ _ _ Hp _ _ _ _ HE)|eapply typ_sub; [eapply wk_compose_typ; eapply wf_sub_subtyp; [exact Hs|exact HcΔ|econstructor; eauto]|exact HA']|eapply subtyp_sub; [exact Hst|exact Hw]].
Qed.

(* ===================== GFT_nat ===================== *)

Local Notation EE := (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1))).

(* ===== generic syntactic helpers ===== *)

Lemma gnat_ctx_nat : forall Δ, wf_ctx Δ -> wf_ctx (a_nat :: Δ).
Proof. intros. eapply wf_ctx_extend with (i := 0); [auto|apply wf_nat; auto]. Qed.

Lemma gnat_nat_eq : forall Θ Δ τ, wf_sub Θ Δ τ -> wf_exp_eq Θ (a_typ 0) (a_sub a_nat τ) a_nat.
Proof. intros; eapply wf_exp_eq_nat_sub; eauto. Qed.

Lemma gnat_nat_eq2 : forall Θ Δ1 Δ0 τ τ0, wf_sub Θ Δ1 τ -> wf_sub Δ1 Δ0 τ0 ->
  wf_exp_eq Θ (a_typ 0) (a_sub (a_sub a_nat τ0) τ) a_nat.
Proof.
  intros. eapply eq_trans; [eapply typ_eq_sub1; [eauto|eapply gnat_nat_eq; eauto]|eapply gnat_nat_eq; eauto].
Qed.

Lemma gnat_to_nat : forall Θ T M, wf_exp Θ T M -> wf_exp_eq Θ (a_typ 0) T a_nat -> wf_exp Θ a_nat M.
Proof. intros. eapply conv; eauto. apply wf_nat; eauto with syn. Qed.
Lemma gnat_of_nat : forall Θ T M, wf_exp Θ a_nat M -> wf_exp Θ (a_typ 0) T -> wf_exp_eq Θ (a_typ 0) T a_nat -> wf_exp Θ T M.
Proof. intros. eapply conv; eauto. apply eq_sym; auto. Qed.
Lemma gnat_to_nat_eq : forall Θ T M M', wf_exp_eq Θ T M M' -> wf_exp_eq Θ (a_typ 0) T a_nat -> wf_exp_eq Θ a_nat M M'.
Proof. intros. eapply conv_eq; eauto. apply wf_nat; eauto with syn. Qed.
Lemma gnat_of_nat_eq : forall Θ T M M', wf_exp_eq Θ a_nat M M' -> wf_exp Θ (a_typ 0) T -> wf_exp_eq Θ (a_typ 0) T a_nat -> wf_exp_eq Θ T M M'.
Proof. intros. eapply conv_eq; eauto. apply eq_sym; auto. Qed.

Lemma gnat_nat_sub_typ : forall Θ Δ τ, wf_sub Θ Δ τ -> wf_exp Θ (a_typ 0) (a_sub a_nat τ).
Proof. intros. eapply typ_sub; [eauto|apply wf_nat; eauto with syn]. Qed.

Lemma gnat_to_natσ : forall Δ Γ σ N, wf_sub Δ Γ σ -> wf_exp Δ a_nat N -> wf_exp Δ (a_sub a_nat σ) N.
Proof. intros. eapply gnat_of_nat; eauto using gnat_nat_sub_typ, gnat_nat_eq. Qed.

Lemma gnat_var1 : forall Δ B k, wf_exp (a_nat :: Δ) (a_typ k) B -> wf_exp (B :: a_nat :: Δ) a_nat (a_var 1).
Proof.
  intros. assert (Hc1 : wf_ctx (a_nat :: Δ)) by eauto with syn.
  assert (Hc : wf_ctx (B :: a_nat :: Δ)) by (eapply wf_ctx_extend; eauto).
  eapply gnat_to_nat; [eapply wf_vlookup; [exact Hc|apply there; apply here]|].
  eapply gnat_nat_eq2; [eapply wf_sub_weaken; exact Hc|eapply wf_sub_weaken; exact Hc1].
Qed.

Lemma gnat_E_typ : forall Δ B k, wf_exp (a_nat :: Δ) (a_typ k) B -> wf_sub (B :: a_nat :: Δ) (a_nat :: Δ) EE.
Proof.
  intros. assert (Hc1 : wf_ctx (a_nat :: Δ)) by eauto with syn.
  assert (Hc0 : wf_ctx Δ) by (apply wf_ctx_inv in Hc1; tauto).
  assert (Hc : wf_ctx (B :: a_nat :: Δ)) by (eapply wf_ctx_extend; eauto).
  assert (Hww : wf_sub (B :: a_nat :: Δ) Δ (a_compose a_weaken a_weaken)).
  { eapply sub_compose_typ; eapply wf_sub_weaken; eauto. }
  eapply ext_typ with (i := 0); [exact Hww|apply wf_nat; auto|].
  eapply gnat_of_nat; [apply wf_succ; eapply gnat_var1; eauto|eapply gnat_nat_sub_typ; eauto|eapply gnat_nat_eq; eauto].
Qed.

Lemma gnat_q_nat : forall Δ Γ σ, wf_sub Δ Γ σ -> wf_sub (a_nat :: Δ) (a_nat :: Γ) (Syntax.q σ).
Proof.
  intros. eapply q_typ_gen with (i := 0); [eauto|apply wf_nat; eauto with syn|apply wf_nat; eauto with syn|].
  apply eq_sym; eapply gnat_nat_eq; eauto.
Qed.

Lemma gnat_var0 : forall Δ Γ σ B B' k, wf_sub Δ Γ σ -> wf_exp Γ (a_typ k) B -> wf_exp Δ (a_typ k) B' ->
  wf_exp_eq Δ (a_typ k) B' (a_sub B σ) -> wf_exp (B' :: Δ) (a_sub B (a_compose σ a_weaken)) (a_var 0).
Proof.
  intros * Hσ HB HB' HBe. assert (Hw : wf_sub (B' :: Δ) Δ a_weaken) by eauto with syn.
  eapply conv; [eapply var0_typ; exact HB'|eapply typ_sub; [eauto with syn|exact HB]|].
  eapply eq_trans; [eapply typ_eq_sub1; [exact Hw|exact HBe]|]. eapply typ_sub_eq_compose; eauto.
Qed.

Lemma gnat_q_cong : forall Δ Γ σ σ' B B' k, wf_sub Δ Γ σ -> wf_sub_eq Δ Γ σ σ' -> wf_exp Γ (a_typ k) B -> wf_exp Δ (a_typ k) B' ->
  wf_exp_eq Δ (a_typ k) B' (a_sub B σ) -> wf_sub_eq (B' :: Δ) (B :: Γ) (Syntax.q σ) (Syntax.q σ').
Proof.
  intros * Hσ He HB HB' HBe. assert (Hw : wf_sub (B' :: Δ) Δ a_weaken) by eauto with syn. simpl.
  eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_compose_cong; [apply sub_eq_refl; exact Hw|exact He]|exact HB|].
  apply exp_eq_refl. eapply gnat_var0; eauto.
Qed.

Lemma gnat_q_compose : forall Δ Γ Δ' σ τ B B' k, wf_sub Δ Γ σ -> wf_exp Γ (a_typ k) B -> wf_sub Δ' Δ τ ->
  wf_exp Δ' (a_typ k) B' -> wf_exp_eq Δ' (a_typ k) B' (a_sub (a_sub B σ) τ) ->
  wf_sub_eq (B' :: Δ') (B :: Γ) (a_compose (Syntax.q σ) (Syntax.q τ)) (Syntax.q (a_compose σ τ)).
Proof.
  intros * Hσ HB Hτ HB' HBe.
  assert (Hw : wf_sub (B' :: Δ') Δ' a_weaken) by eauto with syn.
  assert (Hτw : wf_sub (B' :: Δ') Δ (a_compose τ a_weaken)) by eauto with syn.
  assert (HBσ : wf_exp Δ (a_typ k) (a_sub B σ)) by eauto with syn.
  assert (Hv : wf_exp (B' :: Δ') (a_sub (a_sub B σ) (a_compose τ a_weaken)) (a_var 0)) by (eapply gnat_var0; eauto).
  change (Syntax.q τ) with (a_extend (a_compose τ a_weaken) (a_var 0)).
  eapply wf_sub_eq_trans; [eapply q_ext with (i := k); [exact Hσ|exact HB|exact Hτw|exact Hv]|].
  change (Syntax.q (a_compose σ τ)) with (a_extend (a_compose (a_compose σ τ) a_weaken) (a_var 0)).
  eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_sym; eapply compose_assoc_eq; eauto|exact HB|].
  apply exp_eq_refl. eapply conv; [exact Hv|eapply typ_sub; [|exact HB]; eauto with syn|].
  eapply typ_sub_eq_compose; eauto.
Qed.

(* B[q σ][Id,,N] ≈ B[σ,,N] *)
Lemma gnat_qid : forall Δ Γ σ B k N, wf_sub Δ Γ σ -> wf_exp (a_nat :: Γ) (a_typ k) B -> wf_exp Δ a_nat N ->
  wf_exp_eq Δ (a_typ k) (a_sub (a_sub B (Syntax.q σ)) (a_extend a_id N)) (a_sub B (a_extend σ N)).
Proof.
  intros * Hσ HB HN. assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (Hq : wf_sub (a_nat :: Δ) (a_nat :: Γ) (Syntax.q σ)) by (apply gnat_q_nat; auto).
  assert (HidN : wf_sub Δ (a_nat :: Δ) (a_extend a_id N)) by (eapply id_ext_typ with (i := 0); [apply wf_nat; auto|auto]).
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact HidN|exact Hq|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn| |exact HB].
  eapply q_id_ext with (i := 0); [exact Hσ|apply wf_nat; eauto with syn|eapply gnat_to_natσ; eauto].
Qed.

(* B[Id,,N][σ] ≈ B[σ,,N[σ]] *)
Lemma gnat_ids : forall Δ Γ σ B k N, wf_sub Δ Γ σ -> wf_exp (a_nat :: Γ) (a_typ k) B -> wf_exp Γ a_nat N ->
  wf_exp_eq Δ (a_typ k) (a_sub (a_sub B (a_extend a_id N)) σ) (a_sub B (a_extend σ (a_sub N σ))).
Proof.
  intros * Hσ HB HN. assert (Hc : wf_ctx Γ) by eauto with syn.
  assert (HidN : wf_sub Γ (a_nat :: Γ) (a_extend a_id N)) by (eapply id_ext_typ with (i := 0); [apply wf_nat; auto|auto]).
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hσ|exact HidN|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn| |exact HB].
  eapply id_ext_compose with (i := 0); [exact Hσ|apply wf_nat; auto|exact HN].
Qed.

Lemma gnat_ext_cong : forall Δ Γ σ B k N N', wf_sub Δ Γ σ -> wf_exp (a_nat :: Γ) (a_typ k) B -> wf_exp Δ a_nat N ->
  wf_exp_eq Δ a_nat N N' -> wf_exp_eq Δ (a_typ k) (a_sub B (a_extend σ N)) (a_sub B (a_extend σ N')).
Proof.
  intros * Hσ HB HN HNe. assert (Hc : wf_ctx Γ) by eauto with syn.
  eapply typ_eq_sub2; [eapply ext_typ with (i := 0); [exact Hσ|apply wf_nat; auto|eapply gnat_to_natσ; eauto]| |exact HB].
  eapply wf_sub_eq_extend_cong with (i := 0); [apply sub_eq_refl; exact Hσ|apply wf_nat; auto|].
  eapply gnat_of_nat_eq; [exact HNe|eapply gnat_nat_sub_typ; eauto|eapply gnat_nat_eq; eauto].
Qed.

(* B[σ,,N][τ] ≈ B[σ∘τ,,N[τ]] *)
Lemma gnat_ext_comp : forall Δ' Δ Γ σ τ B k N, wf_sub Δ Γ σ -> wf_sub Δ' Δ τ -> wf_exp (a_nat :: Γ) (a_typ k) B -> wf_exp Δ a_nat N ->
  wf_exp_eq Δ' (a_typ k) (a_sub (a_sub B (a_extend σ N)) τ) (a_sub B (a_extend (a_compose σ τ) (a_sub N τ))).
Proof.
  intros * Hσ Hτ HB HN. assert (Hc : wf_ctx Γ) by eauto with syn.
  assert (HNσ : wf_exp Δ (a_sub a_nat σ) N) by (eapply gnat_to_natσ; eauto).
  assert (Hext : wf_sub Δ (a_nat :: Γ) (a_extend σ N)) by (eapply ext_typ with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]).
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hτ|exact Hext|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn| |exact HB].
  eapply wf_sub_eq_extend_compose with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ|exact Hτ].
Qed.

(* B[Wk∘Wk,,succ #1][q (q σ)] ≈ B[q σ][Wk∘Wk,,succ #1] *)
Lemma gnat_E_q : forall Δ Γ σ B k, wf_sub Δ Γ σ -> wf_exp (a_nat :: Γ) (a_typ k) B ->
  wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_typ k)
    (a_sub (a_sub B EE) (Syntax.q (Syntax.q σ))) (a_sub (a_sub B (Syntax.q σ)) EE).
Proof.
  intros * Hσ HB.
  assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (Hc1 : wf_ctx (a_nat :: Δ)) by (apply gnat_ctx_nat; auto).
  assert (HcG1 : wf_ctx (a_nat :: Γ)) by (apply gnat_ctx_nat; auto).
  assert (Hq : wf_sub (a_nat :: Δ) (a_nat :: Γ) (Syntax.q σ)) by (apply gnat_q_nat; auto).
  assert (HBq : wf_exp (a_nat :: Δ) (a_typ k) (a_sub B (Syntax.q σ))) by (eapply typ_sub; eauto).
  assert (HcT : wf_ctx (a_sub B (Syntax.q σ) :: a_nat :: Δ)) by (eapply wf_ctx_extend; eauto).
  assert (HcGB : wf_ctx (B :: a_nat :: Γ)) by (eapply wf_ctx_extend; eauto).
  assert (Hqq : wf_sub (a_sub B (Syntax.q σ) :: a_nat :: Δ) (B :: a_nat :: Γ) (Syntax.q (Syntax.q σ))) by (eapply q_typ; eauto).
  assert (HEG : wf_sub (B :: a_nat :: Γ) (a_nat :: Γ) EE) by (eapply gnat_E_typ; eauto).
  assert (HED : wf_sub (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_nat :: Δ) EE) by (eapply gnat_E_typ; eauto).
  assert (Hw1 : wf_sub (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_nat :: Δ) a_weaken) by (apply wf_sub_weaken; auto).
  assert (Hw0 : wf_sub (a_nat :: Δ) Δ a_weaken) by (apply wf_sub_weaken; auto).
  assert (Hww : wf_sub (a_sub B (Syntax.q σ) :: a_nat :: Δ) Δ (a_compose a_weaken a_weaken)) by eauto with syn.
  assert (Hw1G : wf_sub (B :: a_nat :: Γ) (a_nat :: Γ) a_weaken) by (apply wf_sub_weaken; auto).
  assert (Hw0G : wf_sub (a_nat :: Γ) Γ a_weaken) by (apply wf_sub_weaken; auto).
  assert (HwwG : wf_sub (B :: a_nat :: Γ) Γ (a_compose a_weaken a_weaken)) by eauto with syn.
  assert (Hv1 : wf_exp (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat (a_var 1)) by (eapply gnat_var1; eauto).
  assert (Hv1G : wf_exp (B :: a_nat :: Γ) a_nat (a_var 1)) by (eapply gnat_var1; eauto).
  assert (Hqw : wf_sub (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_nat :: Γ) (a_compose (Syntax.q σ) a_weaken)) by eauto with syn.
  assert (Hσw : wf_sub (a_nat :: Δ) Γ (a_compose σ a_weaken)) by eauto with syn.
  assert (Hv0 : wf_exp (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_sub B (a_compose (Syntax.q σ) a_weaken)) (a_var 0))
    by (eapply var0_typ'; eauto).
  assert (Hv0N : wf_exp (a_nat :: Δ) (a_sub a_nat (a_compose σ a_weaken)) (a_var 0)).
  { eapply gnat_var0 with (k := 0); [exact Hσ|apply wf_nat; auto|apply wf_nat; auto|apply eq_sym; eapply gnat_nat_eq; eauto]. }
  assert (Hpq : wf_sub_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_nat :: Γ)
                  (a_compose a_weaken (Syntax.q (Syntax.q σ))) (a_compose (Syntax.q σ) a_weaken)).
  { eapply wf_sub_eq_p_extend; [exact Hqw|exact HB|exact Hv0]. }
  assert (Hp : wf_sub_eq (a_nat :: Δ) Γ (a_compose a_weaken (Syntax.q σ)) (a_compose σ a_weaken)).
  { eapply wf_sub_eq_p_extend with (i := 0); [exact Hσw|apply wf_nat; auto|exact Hv0N]. }
  assert (Hs_eq : wf_sub_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) Γ
                    (a_compose (a_compose a_weaken a_weaken) (Syntax.q (Syntax.q σ))) (a_compose σ (a_compose a_weaken a_weaken))).
  { eapply wf_sub_eq_trans; [eapply compose_assoc_eq; [exact Hw0G|exact Hw1G|exact Hqq]|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [exact Hpq|apply sub_eq_refl; exact Hw0G]|].
    eapply wf_sub_eq_trans; [apply wf_sub_eq_sym; eapply compose_assoc_eq; [exact Hw0G|exact Hq|exact Hw1]|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [apply sub_eq_refl; exact Hw1|exact Hp]|].
    eapply compose_assoc_eq; [exact Hσ|exact Hw0|exact Hw1]. }
  assert (Hm_eq : wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat
                    (a_sub (a_succ (a_var 1)) (Syntax.q (Syntax.q σ))) (a_succ (a_var 1))).
  { eapply eq_trans; [eapply wf_exp_eq_succ_sub; [exact Hqq|exact Hv1G]|]. apply wf_exp_eq_succ_cong.
    assert (E1 : wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat
                   (a_sub (a_var 1) (Syntax.q (Syntax.q σ))) (a_sub (a_var 0) (a_compose (Syntax.q σ) a_weaken))).
    { eapply gnat_to_nat_eq; [eapply wf_exp_eq_var_S_sub; [exact Hqw|exact HB|exact Hv0|apply here]|].
      eapply gnat_nat_eq2; [exact Hqw|exact Hw0G]. }
    assert (E2 : wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat
                   (a_sub (a_var 0) (a_compose (Syntax.q σ) a_weaken)) (a_sub (a_sub (a_var 0) (Syntax.q σ)) a_weaken)).
    { eapply gnat_to_nat_eq; [eapply wf_exp_eq_sub_compose; [exact Hw1|exact Hq|eapply var0_typ; apply wf_nat; auto]|].
      eapply gnat_nat_eq2; [exact Hqw|exact Hw0G]. }
    assert (E3' : wf_exp_eq (a_nat :: Δ) a_nat (a_sub (a_var 0) (Syntax.q σ)) (a_var 0)).
    { eapply gnat_to_nat_eq; [eapply wf_exp_eq_var_0_sub with (i := 0); [exact Hσw|apply wf_nat; auto|exact Hv0N]|].
      eapply gnat_nat_eq; exact Hσw. }
    assert (E3 : wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat
                   (a_sub (a_sub (a_var 0) (Syntax.q σ)) a_weaken) (a_sub (a_var 0) a_weaken)).
    { eapply gnat_to_nat_eq; [eapply wf_exp_eq_sub_cong; [exact E3'|apply sub_eq_refl; exact Hw1]|eapply gnat_nat_eq; exact Hw1]. }
    assert (E4 : wf_exp_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) a_nat (a_sub (a_var 0) a_weaken) (a_var 1)).
    { eapply gnat_to_nat_eq; [eapply wf_exp_eq_var_weaken; [exact HcT|apply here]|]. eapply gnat_nat_eq2; [exact Hw1|exact Hw0]. }
    eapply eq_trans; [exact E1|]. eapply eq_trans; [exact E2|]. eapply eq_trans; [exact E3|exact E4]. }
  assert (Hsub : wf_sub_eq (a_sub B (Syntax.q σ) :: a_nat :: Δ) (a_nat :: Γ)
                   (a_compose EE (Syntax.q (Syntax.q σ))) (a_compose (Syntax.q σ) EE)).
  { eapply wf_sub_eq_trans.
    { eapply wf_sub_eq_extend_compose with (i := 0); [exact HwwG|apply wf_nat; auto| |exact Hqq].
      eapply gnat_of_nat; [apply wf_succ; exact Hv1G|eapply gnat_nat_sub_typ; eauto|eapply gnat_nat_eq; eauto]. }
    eapply wf_sub_eq_trans; [|apply wf_sub_eq_sym; eapply q_ext with (i := 0); [exact Hσ|apply wf_nat; auto|exact Hww|]].
    - eapply wf_sub_eq_extend_cong with (i := 0); [exact Hs_eq|apply wf_nat; auto|].
      eapply gnat_of_nat_eq; [exact Hm_eq|eapply gnat_nat_sub_typ; eauto with syn|eapply gnat_nat_eq; eauto with syn].
    - eapply gnat_of_nat; [apply wf_succ; exact Hv1|eapply typ_sub; [exact Hww|eapply gnat_nat_sub_typ; eauto]|].
      eapply gnat_nat_eq2; eauto. }
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hqq|exact HEG|exact HB]|].
  eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|exact Hsub|exact HB]|].
  apply eq_sym. eapply typ_sub_eq_compose; [exact HED|exact Hq|exact HB].
Qed.

(* B[Wk∘Wk,,succ #1][(σ,,N),,R] ≈ B[σ,,succ N] *)
Lemma gnat_E_ext : forall Δ Γ σ B k N R, wf_sub Δ Γ σ -> wf_exp (a_nat :: Γ) (a_typ k) B -> wf_exp Δ a_nat N ->
  wf_exp Δ (a_sub B (a_extend σ N)) R ->
  wf_exp_eq Δ (a_typ k) (a_sub (a_sub B EE) (a_extend (a_extend σ N) R)) (a_sub B (a_extend σ (a_succ N))).
Proof.
  intros * Hσ HB HN HR.
  assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (HcG1 : wf_ctx (a_nat :: Γ)) by (apply gnat_ctx_nat; auto).
  assert (HcGB : wf_ctx (B :: a_nat :: Γ)) by (eapply wf_ctx_extend; eauto).
  assert (HNσ : wf_exp Δ (a_sub a_nat σ) N) by (eapply gnat_to_natσ; eauto).
  assert (Hext1 : wf_sub Δ (a_nat :: Γ) (a_extend σ N)) by (eapply ext_typ with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]).
  assert (HX : wf_sub Δ (B :: a_nat :: Γ) (a_extend (a_extend σ N) R)) by (eapply ext_typ; eauto).
  assert (HEG : wf_sub (B :: a_nat :: Γ) (a_nat :: Γ) EE) by (eapply gnat_E_typ; eauto).
  assert (Hw1G : wf_sub (B :: a_nat :: Γ) (a_nat :: Γ) a_weaken) by (apply wf_sub_weaken; auto).
  assert (Hw0G : wf_sub (a_nat :: Γ) Γ a_weaken) by (apply wf_sub_weaken; auto).
  assert (HwwG : wf_sub (B :: a_nat :: Γ) Γ (a_compose a_weaken a_weaken)) by eauto with syn.
  assert (Hv1G : wf_exp (B :: a_nat :: Γ) a_nat (a_var 1)) by (eapply gnat_var1; eauto).
  assert (Hs_eq : wf_sub_eq Δ Γ (a_compose (a_compose a_weaken a_weaken) (a_extend (a_extend σ N) R)) σ).
  { eapply wf_sub_eq_trans; [eapply compose_assoc_eq; [exact Hw0G|exact Hw1G|exact HX]|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; [exact Hext1|exact HB|exact HR]|apply sub_eq_refl; exact Hw0G]|].
    eapply wf_sub_eq_p_extend with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]. }
  assert (Hm_eq : wf_exp_eq Δ a_nat (a_sub (a_succ (a_var 1)) (a_extend (a_extend σ N) R)) (a_succ N)).
  { eapply eq_trans; [eapply wf_exp_eq_succ_sub; [exact HX|exact Hv1G]|]. apply wf_exp_eq_succ_cong.
    eapply eq_trans.
    - eapply gnat_to_nat_eq; [eapply wf_exp_eq_var_S_sub; [exact Hext1|exact HB|exact HR|apply here]|].
      eapply gnat_nat_eq2; [exact Hext1|exact Hw0G].
    - eapply gnat_to_nat_eq; [eapply wf_exp_eq_var_0_sub with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]|].
      eapply gnat_nat_eq; exact Hσ. }
  assert (Hsub : wf_sub_eq Δ (a_nat :: Γ) (a_compose EE (a_extend (a_extend σ N) R)) (a_extend σ (a_succ N))).
  { eapply wf_sub_eq_trans.
    { eapply wf_sub_eq_extend_compose with (i := 0); [exact HwwG|apply wf_nat; auto| |exact HX].
      eapply gnat_of_nat; [apply wf_succ; exact Hv1G|eapply gnat_nat_sub_typ; eauto|eapply gnat_nat_eq; eauto]. }
    eapply wf_sub_eq_extend_cong with (i := 0); [exact Hs_eq|apply wf_nat; auto|].
    eapply gnat_of_nat_eq; [exact Hm_eq|eapply gnat_nat_sub_typ; eauto with syn|eapply gnat_nat_eq; eauto with syn]. }
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact HX|exact HEG|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn|exact Hsub|exact HB].
Qed.

(* ===== natrec-specific syntax ===== *)
Section gnat_syn.
Variables (Γ : ctx) (A MZ MS : exp) (i : nat).
Hypothesis (HA : wf_exp (a_nat :: Γ) (a_typ i) A).
Hypothesis (HZ : wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ).
Hypothesis (HS : wf_exp (A :: a_nat :: Γ) (a_sub A EE) MS).

Local Notation NR s N := (a_natrec (a_sub A (Syntax.q s)) (a_sub MZ s) (a_sub MS (Syntax.q (Syntax.q s))) N).

Lemma gnat_Aq : forall Δ σ, wf_sub Δ Γ σ -> wf_exp (a_nat :: Δ) (a_typ i) (a_sub A (Syntax.q σ)).
Proof. intros. eapply typ_sub; [apply gnat_q_nat; eauto|exact HA]. Qed.

Lemma gnat_zty : forall Δ σ, wf_sub Δ Γ σ ->
  wf_exp_eq Δ (a_typ i) (a_sub (a_sub A (a_extend a_id a_zero)) σ) (a_sub (a_sub A (Syntax.q σ)) (a_extend a_id a_zero)).
Proof.
  intros Δ σ Hσ. assert (Hc : wf_ctx Δ) by eauto with syn. assert (HcG : wf_ctx Γ) by eauto with syn.
  eapply eq_trans; [eapply gnat_ids; [exact Hσ|exact HA|apply wf_zero; auto]|].
  eapply eq_trans; [eapply gnat_ext_cong; [exact Hσ|exact HA| |eapply wf_exp_eq_zero_sub; exact Hσ]|].
  - eapply gnat_to_nat; [eapply wf_exp_sub; [exact Hσ|apply wf_zero; auto]|eapply gnat_nat_eq; eauto].
  - apply eq_sym. eapply gnat_qid; [exact Hσ|exact HA|apply wf_zero; auto].
Qed.

Lemma gnat_Zs : forall Δ σ, wf_sub Δ Γ σ -> wf_exp Δ (a_sub (a_sub A (Syntax.q σ)) (a_extend a_id a_zero)) (a_sub MZ σ).
Proof.
  intros Δ σ Hσ. assert (Hc : wf_ctx Δ) by eauto with syn.
  eapply conv; [eapply wf_exp_sub; [exact Hσ|exact HZ]| |apply gnat_zty; exact Hσ].
  eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|apply gnat_Aq; auto].
Qed.

Lemma gnat_Ss : forall Δ σ, wf_sub Δ Γ σ ->
  wf_exp (a_sub A (Syntax.q σ) :: a_nat :: Δ) (a_sub (a_sub A (Syntax.q σ)) EE) (a_sub MS (Syntax.q (Syntax.q σ))).
Proof.
  intros Δ σ Hσ. assert (HAq := gnat_Aq _ _ Hσ).
  eapply conv; [eapply wf_exp_sub; [eapply q_typ; [apply gnat_q_nat; exact Hσ|exact HA]|exact HS]| |eapply gnat_E_q; eauto].
  eapply typ_sub; [eapply gnat_E_typ; exact HAq|exact HAq].
Qed.

Lemma gnat_NR_typ0 : forall Δ σ N, wf_sub Δ Γ σ -> wf_exp Δ a_nat N ->
  wf_exp Δ (a_sub (a_sub A (Syntax.q σ)) (a_extend a_id N)) (NR σ N).
Proof. intros. eapply wf_natrec; [apply gnat_Aq; eauto|apply gnat_Zs; auto|apply gnat_Ss; auto|auto]. Qed.

Lemma gnat_ty_ext : forall Δ σ N, wf_sub Δ Γ σ -> wf_exp Δ a_nat N -> wf_exp Δ (a_typ i) (a_sub A (a_extend σ N)).
Proof.
  intros. assert (wf_ctx Γ) by eauto with syn.
  eapply typ_sub; [eapply ext_typ with (i := 0); [eauto|apply wf_nat; auto|eapply gnat_to_natσ; eauto]|exact HA].
Qed.

Lemma gnat_NR_typ : forall Δ σ N, wf_sub Δ Γ σ -> wf_exp Δ a_nat N -> wf_exp Δ (a_sub A (a_extend σ N)) (NR σ N).
Proof.
  intros. eapply conv; [apply gnat_NR_typ0; auto|apply gnat_ty_ext; auto|eapply gnat_qid; eauto].
Qed.

Lemma gnat_NR_cong : forall Δ σ N N', wf_sub Δ Γ σ -> wf_exp Δ a_nat N -> wf_exp_eq Δ a_nat N N' ->
  wf_exp_eq Δ (a_sub A (a_extend σ N)) (NR σ N) (NR σ N').
Proof.
  intros. eapply conv_eq; [|apply gnat_ty_ext; auto|eapply gnat_qid; eauto].
  eapply wf_exp_eq_natrec_cong; [apply gnat_Aq; eauto|apply exp_eq_refl; apply gnat_Aq; eauto|apply exp_eq_refl; apply gnat_Zs; auto
    |apply exp_eq_refl; apply gnat_Ss; auto|auto].
Qed.

Lemma gnat_NR_zero : forall Δ σ, wf_sub Δ Γ σ -> wf_exp_eq Δ (a_sub A (a_extend σ a_zero)) (NR σ a_zero) (a_sub MZ σ).
Proof.
  intros. assert (wf_ctx Δ) by eauto with syn.
  eapply conv_eq; [|apply gnat_ty_ext; [auto|apply wf_zero; auto]|eapply gnat_qid; [eauto|eauto|apply wf_zero; auto]].
  eapply wf_exp_eq_nat_beta_zero; [apply gnat_Aq; eauto|apply gnat_Zs; auto|apply gnat_Ss; auto].
Qed.

Lemma gnat_NR_succ : forall Δ σ N, wf_sub Δ Γ σ -> wf_exp Δ a_nat N ->
  wf_exp_eq Δ (a_sub A (a_extend σ (a_succ N))) (NR σ (a_succ N)) (a_sub MS (a_extend (a_extend σ N) (NR σ N))).
Proof.
  intros Δ σ N Hσ HN. assert (Hc : wf_ctx Δ) by eauto with syn. assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (HAq := gnat_Aq _ _ Hσ).
  assert (Hq : wf_sub (a_nat :: Δ) (a_nat :: Γ) (Syntax.q σ)) by (apply gnat_q_nat; auto).
  assert (HNR0 := gnat_NR_typ0 _ _ _ Hσ HN).
  assert (HNR := gnat_NR_typ _ _ _ Hσ HN).
  assert (HidN : wf_sub Δ (a_nat :: Δ) (a_extend a_id N)) by (eapply id_ext_typ with (i := 0); [apply wf_nat; auto|auto]).
  assert (HX : wf_sub Δ (a_sub A (Syntax.q σ) :: a_nat :: Δ) (a_extend (a_extend a_id N) (NR σ N))) by (eapply ext_typ; eauto).
  assert (HNσ : wf_exp Δ (a_sub a_nat σ) N) by (eapply gnat_to_natσ; eauto).
  assert (Hext1 : wf_sub Δ (a_nat :: Γ) (a_extend σ N)) by (eapply ext_typ with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]).
  assert (HY : wf_sub Δ (A :: a_nat :: Γ) (a_extend (a_extend σ N) (NR σ N))) by (eapply ext_typ; eauto).
  assert (Hqq : wf_sub (a_sub A (Syntax.q σ) :: a_nat :: Δ) (A :: a_nat :: Γ) (Syntax.q (Syntax.q σ))) by (eapply q_typ; eauto).
  assert (HAE : wf_exp (A :: a_nat :: Γ) (a_typ i) (a_sub A EE)) by (eapply typ_sub; [eapply gnat_E_typ; exact HA|exact HA]).
  assert (Hsub : wf_sub_eq Δ (A :: a_nat :: Γ) (a_compose (Syntax.q (Syntax.q σ)) (a_extend (a_extend a_id N) (NR σ N)))
                   (a_extend (a_extend σ N) (NR σ N))).
  { eapply wf_sub_eq_trans; [eapply q_ext with (i := i); [exact Hq|exact HA|exact HidN|exact HNR0]|].
    eapply wf_sub_eq_extend_cong; [eapply q_id_ext with (i := 0); [exact Hσ|apply wf_nat; auto|exact HNσ]|exact HA|].
    apply exp_eq_refl. eapply conv; [exact HNR0|eapply typ_sub; [eauto with syn|exact HA]|].
    eapply typ_sub_eq_compose; eauto. }
  assert (HE := gnat_E_ext _ _ _ _ _ _ _ Hσ HA HN HNR).
  assert (HT : wf_exp Δ (a_typ i) (a_sub A (a_extend σ (a_succ N)))) by (apply gnat_ty_ext; auto using wf_succ).
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_nat_beta_succ; [exact HAq|apply gnat_Zs; auto|apply gnat_Ss; auto|exact HN]|exact HT|]|].
  { eapply gnat_qid; eauto using wf_succ. }
  eapply eq_trans; [eapply conv_eq; [eapply exp_sub_eq_compose with (i := i); [exact HX|exact Hqq|exact HAE|exact HS]|exact HT|]|].
  { eapply eq_trans; [eapply typ_sub_eq_compose; [exact HX|exact Hqq|exact HAE]|].
    eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|exact Hsub|exact HAE]|exact HE]. }
  eapply conv_eq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HS|exact Hsub]|exact HT|].
  eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|exact Hsub|exact HAE]|exact HE].
Qed.

(* (NR σ N)[τ] ≈ NR (σ∘τ) N[τ] *)
Lemma gnat_NR_sub : forall Δ' Δ σ τ N, wf_sub Δ Γ σ -> wf_sub Δ' Δ τ -> wf_exp Δ a_nat N ->
  wf_exp_eq Δ' (a_sub A (a_extend (a_compose σ τ) (a_sub N τ))) (a_sub (NR σ N) τ) (NR (a_compose σ τ) (a_sub N τ)).
Proof.
  intros Δ' Δ σ τ N Hσ Hτ HN.
  assert (Hc : wf_ctx Δ) by eauto with syn. assert (Hc' : wf_ctx Δ') by eauto with syn. assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (Hστ : wf_sub Δ' Γ (a_compose σ τ)) by eauto with syn.
  assert (HNτ : wf_exp Δ' a_nat (a_sub N τ)) by (eapply gnat_to_nat; [eapply wf_exp_sub; eauto|eapply gnat_nat_eq; eauto]).
  assert (Hq : wf_sub (a_nat :: Δ) (a_nat :: Γ) (Syntax.q σ)) by (apply gnat_q_nat; auto).
  assert (Hqτ : wf_sub (a_nat :: Δ') (a_nat :: Δ) (Syntax.q τ)) by (apply gnat_q_nat; auto).
  assert (HAq := gnat_Aq _ _ Hσ).
  assert (HAqq : wf_exp (a_nat :: Δ') (a_typ i) (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ))) by (eapply typ_sub; eauto).
  assert (Hqc : wf_sub_eq (a_nat :: Δ') (a_nat :: Γ) (a_compose (Syntax.q σ) (Syntax.q τ)) (Syntax.q (a_compose σ τ))).
  { eapply gnat_q_compose with (k := 0); [exact Hσ|apply wf_nat; auto|exact Hτ|apply wf_nat; auto|].
    apply eq_sym; eapply gnat_nat_eq2; eauto. }
  assert (HmotEq : wf_exp_eq (a_nat :: Δ') (a_typ i) (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ)) (a_sub A (Syntax.q (a_compose σ τ)))).
  { eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hqτ|exact Hq|exact HA]|]. eapply typ_eq_sub2; [eauto with syn|exact Hqc|exact HA]. }
  assert (HT : wf_exp Δ' (a_typ i) (a_sub A (a_extend (a_compose σ τ) (a_sub N τ)))) by (apply gnat_ty_ext; auto).
  assert (HidNτ : wf_sub Δ' (a_nat :: Δ') (a_extend a_id (a_sub N τ))) by (eapply id_ext_typ with (i := 0); [apply wf_nat; auto|auto]).
  eapply eq_trans.
  { eapply conv_eq; [eapply wf_exp_eq_natrec_sub; [exact Hτ|exact HAq|apply gnat_Zs; auto|apply gnat_Ss; auto|exact HN]|exact HT|].
    assert (HNτσ : wf_exp Δ' (a_sub (a_sub a_nat σ) τ) (a_sub N τ)).
    { eapply gnat_of_nat; [exact HNτ|eapply typ_sub; [exact Hτ|eapply gnat_nat_sub_typ; eauto]|eapply gnat_nat_eq2; eauto]. }
    assert (Hext : wf_sub Δ' (a_nat :: Δ) (a_extend τ (a_sub N τ))).
    { eapply ext_typ with (i := 0); [exact Hτ|apply wf_nat; auto|eapply gnat_to_natσ; eauto]. }
    eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hext|exact Hq|exact HA]|].
    eapply typ_eq_sub2; [eauto with syn| |exact HA].
    eapply q_ext with (i := 0); [exact Hσ|apply wf_nat; auto|exact Hτ|exact HNτσ]. }
  eapply conv_eq; [eapply wf_exp_eq_natrec_cong; [exact HAqq|exact HmotEq| | |apply exp_eq_refl; exact HNτ]|exact HT|].
  - (* zero branch *)
    assert (HAz : wf_exp Γ (a_typ i) (a_sub A (a_extend a_id a_zero))).
    { eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|exact HA]. }
    eapply conv_eq; [eapply exp_sub_eq_compose with (i := i); [exact Hτ|exact Hσ|exact HAz|exact HZ]| |].
    + eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|exact HAqq].
    + eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hτ|exact Hσ|exact HAz]|].
      eapply eq_trans; [apply gnat_zty; exact Hστ|].
      apply eq_sym. eapply typ_eq_sub1; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|exact HmotEq].
  - (* succ branch *)
    assert (Hqqτ : wf_sub (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ) :: a_nat :: Δ') (a_sub A (Syntax.q σ) :: a_nat :: Δ) (Syntax.q (Syntax.q τ)))
      by (eapply q_typ; eauto).
    assert (Hqqσ : wf_sub (a_sub A (Syntax.q σ) :: a_nat :: Δ) (A :: a_nat :: Γ) (Syntax.q (Syntax.q σ))) by (eapply q_typ; eauto).
    assert (HAE : wf_exp (A :: a_nat :: Γ) (a_typ i) (a_sub A EE)) by (eapply typ_sub; [eapply gnat_E_typ; exact HA|exact HA]).
    assert (HcT : wf_ctx (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ) :: a_nat :: Δ')) by (eapply wf_ctx_extend; [apply gnat_ctx_nat; auto|exact HAqq]).
    assert (Hqqc : wf_sub_eq (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ) :: a_nat :: Δ') (A :: a_nat :: Γ)
                     (a_compose (Syntax.q (Syntax.q σ)) (Syntax.q (Syntax.q τ))) (Syntax.q (Syntax.q (a_compose σ τ)))).
    { eapply wf_sub_eq_trans; [eapply gnat_q_compose with (B := A); [exact Hq|exact HA|exact Hqτ|exact HAqq|apply exp_eq_refl; exact HAqq]|].
      eapply gnat_q_cong; [eauto with syn|exact Hqc|exact HA|exact HAqq|].
      eapply typ_sub_eq_compose; eauto. }
    assert (HTS : wf_exp (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ) :: a_nat :: Δ') (a_typ i)
                    (a_sub (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ)) EE)).
    { eapply typ_sub; [eapply gnat_E_typ; exact HAqq|exact HAqq]. }
    assert (HTyEq : wf_exp_eq (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ) :: a_nat :: Δ') (a_typ i)
                      (a_sub (a_sub (a_sub A EE) (Syntax.q (Syntax.q σ))) (Syntax.q (Syntax.q τ)))
                      (a_sub (a_sub (a_sub A (Syntax.q σ)) (Syntax.q τ)) EE)).
    { eapply eq_trans; [eapply typ_eq_sub1; [exact Hqqτ|eapply gnat_E_q; eauto]|]. eapply gnat_E_q; eauto. }
    eapply conv_eq; [|exact HTS|exact HTyEq].
    eapply eq_trans; [eapply exp_sub_eq_compose with (i := i); [exact Hqqτ|exact Hqqσ|exact HAE|exact HS]|].
    eapply conv_eq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HS|exact Hqqc]|eapply typ_sub; [exact Hqqτ|eapply typ_sub; eauto]|].
    apply eq_sym. eapply typ_sub_eq_compose; eauto.
  - eapply eq_trans; [eapply typ_eq_sub1; [exact HidNτ|exact HmotEq]|]. eapply gnat_qid; eauto.
Qed.

End gnat_syn.

(* ===== glued environments ===== *)

Lemma gnat_strip : forall Θ T T' M W k, wf_exp Θ T M -> wf_exp Θ (a_typ k) T ->
  wf_exp_eq Θ (a_sub T a_id) (a_sub M a_id) W -> wf_exp Θ (a_typ k) T' -> wf_exp_eq Θ (a_typ k) T T' -> wf_exp_eq Θ T' M W.
Proof.
  intros * HM HT HE HT' HTe. eapply conv_eq; [|exact HT'|exact HTe].
  eapply eq_trans; [apply eq_sym; apply wf_exp_eq_sub_id; exact HM|].
  eapply conv_eq; [exact HE|exact HT|apply typ_id_sub; exact HT].
Qed.

Lemma gnat_genv_ext : forall Γ Δ σ ρ B k i R P El a N n, genv Γ Δ σ ρ -> wf_exp Γ (a_typ k) B -> eval_exp B ρ a ->
  per i R P El a a -> P k Δ (a_sub B σ) -> El Δ (a_sub B σ) N n -> genv (B :: Γ) Δ (a_extend σ N) (extend_env ρ n).
Proof.
  intros * Hg HB Ea Hp HP HE.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HBs : wf_exp Δ (a_typ k) (a_sub B σ)) by eauto with syn.
  assert (HN : wf_exp Δ (a_sub B σ) N) by (eapply pc_El_typ; eauto).
  assert (HE' : El Δ (a_sub (a_sub B σ) a_id) N n).
  { eapply pc_El_resp_typ; [exact Hp|exact HE|eapply typ_sub; [apply wf_sub_id; auto|exact HBs]|apply eq_sym; apply typ_id_sub; exact HBs]. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg (wk_refl _ Hc) HB Ea Hp HP HE') as Hg'.
  eapply genv_resp; [exact Hg'|eapply ext_typ; eauto|].
  eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_id_compose_left; exact Hs|exact HB|].
  apply exp_eq_refl. eapply conv; [exact HN|eapply typ_sub; [eauto with syn|exact HB]|].
  eapply typ_eq_sub2; [exact Hs|apply wf_sub_eq_sym, wf_sub_eq_id_compose_left; exact Hs|exact HB].
Qed.

Lemma gnat_genv_nat : forall Γ Δ σ ρ N n, genv Γ Δ σ ρ -> glu_nat Δ N n -> wf_exp Δ a_nat N ->
  genv (a_nat :: Γ) Δ (a_extend σ N) (extend_env ρ n).
Proof.
  intros * Hg Hn HN. assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (wf_ctx Γ) by eauto with syn.
  assert (HP : nat_P 0 Δ (a_sub a_nat σ)) by (split; [eapply gnat_nat_sub_typ; eauto|eapply gnat_nat_eq; eauto]).
  eapply gnat_genv_ext with (k := 0) (i := 0) (R := per_nat) (P := nat_P) (El := nat_El) (a := d_nat);
    [exact Hg|apply wf_nat; auto|constructor|apply mk_nat|exact HP|].
  split; [eapply gnat_to_natσ; eauto|split; [exists 0; exact HP|exact Hn]].
Qed.

Lemma gnat_genv_q : forall Γ Δ σ ρ B B' k, genv Γ Δ σ ρ -> glu_typ_u Γ B k -> wf_exp Δ (a_typ k) B' ->
  wf_exp_eq Δ (a_typ k) B' (a_sub B σ) ->
  exists a, eval_exp B ρ a /\ genv (B :: Γ) (B' :: Δ) (Syntax.q σ) (extend_env ρ (d_neut a (d_var (length Δ)))).
Proof.
  intros * Hg [HB GB] HB' HBe. destruct (GB _ _ _ Hg) as (R & P & El & a & Ea & Hp & HP).
  exists a. split; auto.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  assert (Hw : wk (B' :: Δ) a_weaken Δ) by (eapply wk_p; eauto).
  destruct (per_mono _ _ _ _ _ _ Hp) as [HPm _].
  destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & _ & Hc).
  assert (HP' : P k Δ B') by (eapply pc_P_resp; [exact Hp|exact HP|exact HB'|apply eq_sym; exact HBe]).
  assert (Hv : El (B' :: Δ) (a_sub B' a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { eapply glu_var0; [exact HPm|exact Hc|intros; eapply pc_P_typ; eauto|exact HP']. }
  assert (Hw' : wf_sub (B' :: Δ) Δ a_weaken) by eauto with syn.
  assert (Hv' : El (B' :: Δ) (a_sub (a_sub B σ) a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { eapply pc_El_resp_typ; [exact Hp|exact Hv|eapply typ_sub; [exact Hw'|eauto with syn]|eapply typ_eq_sub1; [exact Hw'|exact HBe]]. }
  exact (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HB Ea Hp HP Hv').
Qed.

(* ===== PER-level: the natrec neutral is in per_bot ===== *)
Lemma gnat_bot : forall Γ A MZ MS i ρ mz c,
  wf_exp (a_nat :: Γ) (a_typ i) A -> wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ -> wf_exp (A :: a_nat :: Γ) (a_sub A EE) MS ->
  env_rel Γ ρ ρ -> eval_exp MZ ρ mz -> per_bot c c -> per_bot (d_natrec ρ A mz MS c) (d_natrec ρ A mz MS c).
Proof.
  intros * HA HZ HS Hρ Emz Hc.
  destruct per_ft2 as (_ & _ & Hft & _).
  destruct (Hft _ _ _ HA) as (_ & _ & HAA).
  destruct (Hft _ _ _ HZ) as (_ & _ & HZZ).
  destruct (Hft _ _ _ HS) as (_ & _ & HSS).
  assert (HtA : forall n n', per_nat n n' -> typ_at i A (extend_env ρ n) A (extend_env ρ n')).
  { intros n n' Hn. eapply sem_typ_iff; [exact HAA|apply natg_env_nat; assumption]. }
  assert (Hz : rel_at A (extend_env ρ d_zero) A (extend_env ρ d_zero) mz mz).
  { destruct (HZZ _ _ Hρ) as (mz1 & mz1' & Ez & Ez' & Hz).
    assert (mz1 = mz) by (eapply eval_exp_det; eauto). assert (mz1' = mz) by (eapply eval_exp_det; eauto). subst.
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ))) in Hz.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_id_ext _ _ _ (eval_exp_zero ρ))) in Hz.
    eapply rel_at_l; [exact Hz|apply HtA; constructor]. }
  assert (HSm : forall n n' r r', per_nat n n' -> rel_at A (extend_env ρ n) A (extend_env ρ n') r r' ->
      exists ms ms', eval_exp MS (extend_env (extend_env ρ n) r) ms /\ eval_exp MS (extend_env (extend_env ρ n') r') ms' /\
          rel_at A (extend_env ρ (d_succ n)) A (extend_env ρ (d_succ n')) ms ms').
  { intros n n' r r' Hn Hr.
    assert (Hρ2 : env_rel (A :: a_nat :: Γ) (extend_env (extend_env ρ n) r) (extend_env (extend_env ρ n') r')).
    { apply natg_env_ext; [apply natg_env_nat; assumption|exact Hr]. }
    destruct (HSS _ _ Hρ2) as (ms & ms' & Ems & Ems' & Hms). exists ms, ms'.
    split; [exact Ems|split; [exact Ems'|]].
    apply (natg_rel_at_sub_l _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    apply (natg_rel_at_sub_r _ _ _ _ _ _ _ _ (natg_eval_wkwk_succ _ _ _)) in Hms.
    eapply rel_at_l; [exact Hms|apply HtA; constructor; exact Hn]. }
  intro s.
  assert (Hv : per_nat (d_neut d_nat (d_var s)) (d_neut d_nat (d_var s))) by (constructor; apply per_bot_var).
  destruct (HtA _ _ Hv) as (Rv & Pv & Elv & bv & bv' & Ebv & Ebv' & Hbv).
  destruct (per_real _ _ _ _ _ _ Hbv) as (Htv & Hneuv & _).
  destruct (Htv (S s)) as (B' & RB & RB').
  destruct Hz as (jz & Rz & Pz & Elz & bz & bz' & Ebz & Ebz' & Hbz & Hrz).
  destruct (per_real _ _ _ _ _ _ Hbz) as (_ & _ & Htz).
  destruct (Htz _ _ Hrz s) as (MZ' & RZ & RZ').
  assert (Hrv : rel_at A (extend_env ρ (d_neut d_nat (d_var s))) A (extend_env ρ (d_neut d_nat (d_var s)))
                  (d_neut bv (d_var (S s))) (d_neut bv' (d_var (S s)))).
  { exists i, Rv, Pv, Elv, bv, bv'. split; [exact Ebv|split; [exact Ebv'|split; [exact Hbv|]]].
    apply Hneuv. apply per_bot_var. }
  destruct (HSm _ _ _ _ Hv Hrv) as (ms & ms' & Ems & Ems' & Hms).
  destruct Hms as (js & Rs & Ps & Els & bs & bs' & Ebs & Ebs' & Hbs & Hrs).
  destruct (per_real _ _ _ _ _ _ Hbs) as (_ & _ & Hts).
  destruct (Hts _ _ Hrs (S (S s))) as (MS' & RS & RS').
  destruct (Hc s) as (M & RM & RM').
  exists (ne_natrec B' MZ' MS' M). split.
  - eapply read_ne_natrec; [exact Ebv|exact RB|exact Ebz|exact RZ|exact Ebs|exact Ems|exact RS|exact RM].
  - eapply read_ne_natrec; [exact Ebv'|exact RB'|exact Ebz'|exact RZ'|exact Ebs'|exact Ems'|exact RS'|exact RM'].
Qed.

(* ===== the semantic part ===== *)
Section gnat_sem.
Variables (Γ : ctx) (A MZ MS : exp) (i : nat).
Hypothesis (HA : wf_exp (a_nat :: Γ) (a_typ i) A).
Hypothesis (HZ : wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ).
Hypothesis (HS : wf_exp (A :: a_nat :: Γ) (a_sub A EE) MS).
Hypothesis (GA : glu_typ_u (a_nat :: Γ) A i).
Hypothesis (GZ : glu_trm Γ MZ (a_sub A (a_extend a_id a_zero))).
Hypothesis (GS : glu_trm (A :: a_nat :: Γ) MS (a_sub A EE)).

Local Notation NR s N := (a_natrec (a_sub A (Syntax.q s)) (a_sub MZ s) (a_sub MS (Syntax.q (Syntax.q s))) N).

Lemma gnat_ne_rb : forall Δ σ ρ N c V0 mz, genv Γ Δ σ ρ -> wf_exp Δ a_nat N -> read_ne (length Δ) c V0 ->
  wf_exp_eq Δ a_nat N (ne_to_exp V0) -> eval_exp MZ ρ mz ->
  exists V, read_ne (length Δ) (d_natrec ρ A mz MS c) V /\ wf_exp_eq Δ (a_sub A (a_extend σ N)) (NR σ N) (ne_to_exp V).
Proof.
  intros * Hg HN RV0 HNV Emz.
  assert (Hσ : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn. assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (Hc1 : wf_ctx (a_nat :: Δ)) by (apply gnat_ctx_nat; auto).
  destruct (gnat_genv_q _ _ _ _ a_nat a_nat 0 Hg (glu_typ_nat _ HcG) (wf_nat _ Hc) (eq_sym _ _ _ _ (gnat_nat_eq _ _ _ Hσ)))
    as (an & Ean & Hg1).
  assert (an = d_nat) by (inversion Ean; auto). subst an.
  destruct (proj2 GA _ _ _ Hg1) as (RA & PA & ElA & bv & Ebv & HpA & HPA).
  destruct (per_glu_real _ _ _ _ _ _ HpA) as (RtA & _ & _).
  destruct (RtA _ _ _ HPA _ _ (wk_refl _ Hc1)) as (B' & RB & HB').
  assert (HAq : wf_exp (a_nat :: Δ) (a_typ i) (a_sub A (Syntax.q σ))) by (eapply gnat_Aq; eauto).
  assert (HcT : wf_ctx (a_sub A (Syntax.q σ) :: a_nat :: Δ)) by (eapply wf_ctx_extend; eauto).
  destruct (gnat_genv_q _ _ _ _ A (a_sub A (Syntax.q σ)) i Hg1 GA HAq (exp_eq_refl _ _ _ HAq)) as (b2 & Eb2 & Hg2).
  assert (b2 = bv) by (eapply eval_exp_det; eauto). subst b2.
  destruct (GS _ _ _ Hg2) as (iS & RS & PS & ElS & aS & ms & EaS & HpS & Ems & HES).
  assert (EaS' : eval_exp A (extend_env ρ (d_succ (d_neut d_nat (d_var (length Δ))))) aS).
  { eapply natg_eval_sub_inv; [exact EaS|apply natg_eval_wkwk_succ]. }
  destruct (per_glu_real _ _ _ _ _ _ HpS) as (_ & RbS & _).
  destruct (RbS _ _ _ _ HES _ _ (wk_refl _ HcT)) as (WS & RWS & HWS).
  destruct (GZ _ _ _ Hg) as (iZ & RZ & PZ & ElZ & az & mz' & Eaz & HpZ & Emz' & HEZ).
  assert (mz' = mz) by (eapply eval_exp_det; eauto). subst mz'.
  assert (Eaz' : eval_exp A (extend_env ρ d_zero) az) by (eapply natg_eval_sub_inv; [exact Eaz|apply natg_eval_id_ext; constructor]).
  destruct (per_glu_real _ _ _ _ _ _ HpZ) as (_ & RbZ & _).
  destruct (RbZ _ _ _ _ HEZ _ _ (wk_refl _ Hc)) as (WZ & RWZ & HWZ).
  exists (ne_natrec B' WZ WS V0). split.
  - eapply read_ne_natrec; [exact Ebv|exact RB|exact Eaz'|exact RWZ|exact EaS'|exact Ems|exact RWS|exact RV0].
  - change (ne_to_exp (ne_natrec B' WZ WS V0)) with (a_natrec (nf_to_exp B') (nf_to_exp WZ) (nf_to_exp WS) (ne_to_exp V0)).
    eapply conv_eq; [|eapply gnat_ty_ext; eauto|eapply gnat_qid; eauto].
    assert (Hqq : wf_sub (a_sub A (Syntax.q σ) :: a_nat :: Δ) (A :: a_nat :: Γ) (Syntax.q (Syntax.q σ)))
      by (eapply q_typ; [apply gnat_q_nat; exact Hσ|exact HA]).
    assert (HAE : wf_exp (A :: a_nat :: Γ) (a_typ i) (a_sub A EE)) by (eapply typ_sub; [eapply gnat_E_typ; exact HA|exact HA]).
    assert (HAz : wf_exp Γ (a_typ i) (a_sub A (a_extend a_id a_zero))).
    { eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|exact HA]. }
    eapply wf_exp_eq_natrec_cong; [exact HAq| | | |exact HNV].
    + eapply eq_trans; [apply eq_sym; apply typ_id_sub; exact HAq|exact HB'].
    + eapply gnat_strip; [eapply wf_exp_sub; [exact Hσ|exact HZ]|eapply typ_sub; [exact Hσ|exact HAz]|exact HWZ| |].
      * eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|apply wf_zero; auto]|exact HAq].
      * eapply gnat_zty; eauto.
    + eapply gnat_strip; [eapply wf_exp_sub; [exact Hqq|exact HS]|eapply typ_sub; [exact Hqq|exact HAE]|exact HWS| |].
      * eapply typ_sub; [eapply gnat_E_typ; exact HAq|exact HAq].
      * eapply gnat_E_q; eauto.
Qed.

Lemma gnat_main : forall Δ σ ρ, genv Γ Δ σ ρ -> forall M' m, glu_nat Δ M' m -> wf_exp Δ a_nat M' ->
  exists r j R P El a, eval_natrec A MZ MS m ρ r /\ eval_exp A (extend_env ρ m) a /\ per j R P El a a /\
    El Δ (a_sub A (a_extend σ M')) (NR σ M') r.
Proof.
  intros Δ σ ρ Hg M' m Hgn.
  assert (Hσ : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn. assert (HcG : wf_ctx Γ) by eauto with syn.
  induction Hgn as [M' HM0 | M' M'' m'' HMe HM'' Hgn IH | M' a c Hc0 Hne]; intros HM'.
  - (* zero *)
    destruct (GZ _ _ _ Hg) as (iZ & RZ & PZ & ElZ & az & mz & Eaz & HpZ & Emz & HEZ).
    exists mz, iZ, RZ, PZ, ElZ, az. split; [constructor; exact Emz|].
    split; [eapply natg_eval_sub_inv; [exact Eaz|apply natg_eval_id_ext; constructor]|]. split; [exact HpZ|].
    assert (HT : wf_exp Δ (a_typ i) (a_sub A (a_extend σ M'))) by (eapply gnat_ty_ext; eauto).
    assert (HTz : wf_exp_eq Δ (a_typ i) (a_sub A (a_extend σ a_zero)) (a_sub A (a_extend σ M'))).
    { eapply gnat_ext_cong; [exact Hσ|exact HA|apply wf_zero; auto|apply eq_sym; exact HM0]. }
    eapply pc_El_resp_exp; [exact HpZ|eapply pc_El_resp_typ; [exact HpZ|exact HEZ|exact HT|]|eapply gnat_NR_typ; eauto|].
    + eapply eq_trans; [eapply gnat_zty; eauto|]. eapply eq_trans; [eapply gnat_qid; [exact Hσ|exact HA|apply wf_zero; auto]|exact HTz].
    + apply eq_sym. eapply eq_trans; [eapply gnat_NR_cong; eauto|].
      eapply conv_eq; [eapply gnat_NR_zero; eauto|exact HT|exact HTz].
  - (* succ *)
    destruct (IH HM'') as (r & j & R & P & El & a & Er & Ea & Hp & HE).
    pose proof (gnat_genv_nat _ _ _ _ _ _ Hg Hgn HM'') as Hg1.
    destruct (proj2 GA _ _ _ Hg1) as (RA & PA & ElA & aA & EaA & HpA & HPA).
    assert (aA = a) by (eapply eval_exp_det; eauto). subst aA.
    destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp HpA) as (_ & _ & EEl).
    assert (HEA : ElA Δ (a_sub A (a_extend σ M'')) (NR σ M'') r) by (apply EEl; exact HE).
    pose proof (gnat_genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ Hg1 HA EaA HpA HPA HEA) as Hg2.
    destruct (GS _ _ _ Hg2) as (iS & RS & PS & ElS & aS & ms & EaS & HpS & Ems & HES).
    exists ms, iS, RS, PS, ElS, aS. split; [eapply eval_natrec_succ; [exact Er|exact Ems]|].
    split; [eapply natg_eval_sub_inv; [exact EaS|apply natg_eval_wkwk_succ]|]. split; [exact HpS|].
    assert (HT : wf_exp Δ (a_typ i) (a_sub A (a_extend σ M'))) by (eapply gnat_ty_ext; eauto).
    assert (HNR'' : wf_exp Δ (a_sub A (a_extend σ M'')) (NR σ M'')) by (eapply gnat_NR_typ; eauto).
    assert (HTs : wf_exp_eq Δ (a_typ i) (a_sub A (a_extend σ (a_succ M''))) (a_sub A (a_extend σ M'))).
    { eapply gnat_ext_cong; [exact Hσ|exact HA|apply wf_succ; auto|apply eq_sym; exact HMe]. }
    eapply pc_El_resp_exp; [exact HpS|eapply pc_El_resp_typ; [exact HpS|exact HES|exact HT|]|eapply gnat_NR_typ; eauto|].
    + eapply eq_trans; [eapply gnat_E_ext; [exact Hσ|exact HA|exact HM''|exact HNR'']|exact HTs].
    + apply eq_sym. eapply eq_trans; [eapply gnat_NR_cong; eauto|].
      eapply conv_eq; [eapply gnat_NR_succ; eauto|exact HT|exact HTs].
  - (* neutral *)
    destruct (GZ _ _ _ Hg) as (iZ & RZ & PZ & ElZ & az & mz & Eaz & HpZ & Emz & HEZ).
    pose proof (gnat_genv_nat _ _ _ _ _ _ Hg (gn_neut _ M' a c Hc0 Hne) HM') as Hg1.
    destruct (proj2 GA _ _ _ Hg1) as (RA & PA & ElA & b & Eb & HpA & HPA).
    exists (d_neut b (d_natrec ρ A mz MS c)), i, RA, PA, ElA, b.
    split; [eapply eval_natrec_neut; [exact Emz|exact Eb]|]. split; [exact Eb|]. split; [exact HpA|].
    destruct (per_glu_real _ _ _ _ _ _ HpA) as (_ & _ & Hreal).
    eapply Hreal; [exact HPA|eapply gnat_NR_typ; eauto|eapply gnat_bot; [exact HA|exact HZ|exact HS|eapply genv_env_rel; exact Hg|exact Emz|exact Hc0]|].
    intros Δ' τ Hw. assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
    destruct (Hne _ _ Hw) as (V0 & RV0 & HV0).
    assert (HNτ : wf_exp Δ' a_nat (a_sub M' τ)) by (eapply gnat_to_nat; [eapply wf_exp_sub; eauto|eapply gnat_nat_eq; eauto]).
    assert (HNV : wf_exp_eq Δ' a_nat (a_sub M' τ) (ne_to_exp V0)) by (eapply gnat_to_nat_eq; [exact HV0|eapply gnat_nat_eq; eauto]).
    destruct (gnat_ne_rb _ _ _ _ _ _ _ (genv_mono _ _ _ _ Hg _ _ Hw) HNτ RV0 HNV Emz) as (V & RV & HV).
    exists V. split; [exact RV|].
    eapply conv_eq; [eapply eq_trans; [eapply gnat_NR_sub; eauto|exact HV]| |].
    + eapply typ_sub; [exact Hτ|eapply gnat_ty_ext; eauto].
    + apply eq_sym. eapply gnat_ext_comp; eauto.
Qed.

End gnat_sem.

(* ===== the natrec case of the gluing fundamental theorem ===== *)
Lemma glu_natrec : forall Γ A MZ MS M i,
  wf_exp (a_nat :: Γ) (a_typ i) A ->
  wf_exp Γ (a_sub A (a_extend a_id a_zero)) MZ ->
  wf_exp (A :: a_nat :: Γ) (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) MS ->
  wf_exp Γ a_nat M ->
  glu_exp (a_nat :: Γ) A (a_typ i) -> glu_exp Γ MZ (a_sub A (a_extend a_id a_zero)) ->
  glu_exp (A :: a_nat :: Γ) MS (a_sub A (a_extend (a_compose a_weaken a_weaken) (a_succ (a_var 1)))) ->
  glu_exp Γ M a_nat ->
  glu_exp Γ (a_natrec A MZ MS M) (a_sub A (a_extend a_id M)).
Proof.
  intros Γ A MZ MS M i HA HZ HS HM [_ GA0] [_ GZ] [_ GS] [_ GM].
  assert (HcG : wf_ctx Γ) by eauto with syn.
  assert (GA : glu_typ_u (a_nat :: Γ) A i) by (apply glu_typ_of_trm; auto).
  split.
  - exists i. eapply glu_typ_ext_id; [exact GA|exact (glu_typ_nat _ HcG)|exact HM|exact GM].
  - intros Δ σ ρ Hg. assert (Hσ : wf_sub Δ Γ σ) by eauto with syn.
    destruct (GM _ _ _ Hg) as (iM & RM & PM & ElM & aM & m & EaM & HpM & Em & HEM).
    assert (aM = d_nat) by (inversion EaM; auto). subst aM.
    apply pc_inv_nat_l in HpM as (_ & _ & _ & HElM). apply HElM in HEM as (HMσ & _ & Hgn).
    assert (HMσ' : wf_exp Δ a_nat (a_sub M σ)) by (eapply gnat_to_nat; [exact HMσ|eapply gnat_nat_eq; eauto]).
    destruct (gnat_main Γ A MZ MS i HA HZ HS GA GZ GS Δ σ ρ Hg _ _ Hgn HMσ') as (r & j & R & P & El & a & Er & Ea & Hp & HE).
    exists j, R, P, El, a, r.
    split; [eapply eval_exp_sub; [apply natg_eval_id_ext; exact Em|exact Ea]|].
    split; [exact Hp|]. split; [eapply eval_exp_natrec; [exact Em|exact Er]|].
    assert (HT : wf_exp Δ (a_typ i) (a_sub (a_sub A (a_extend a_id M)) σ)).
    { eapply typ_sub; [exact Hσ|eapply typ_sub; [eapply id_ext_typ with (i := 0); [apply wf_nat; auto|exact HM]|exact HA]]. }
    assert (HTe : wf_exp_eq Δ (a_typ i) (a_sub A (a_extend σ (a_sub M σ))) (a_sub (a_sub A (a_extend a_id M)) σ)).
    { apply eq_sym. eapply gnat_ids; eauto. }
    eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact HE|exact HT|exact HTe]| |].
    + eapply wf_exp_sub; [exact Hσ|eapply wf_natrec; eauto].
    + apply eq_sym. eapply conv_eq; [eapply wf_exp_eq_natrec_sub; [exact Hσ|exact HA|exact HZ|exact HS|exact HM]|exact HT|exact HTe].
Qed.

(* ===================== GFT_eq ===================== *)

(* ================= syntactic toolkit for eqrec ================= *)

Local Notation EqM A := (a_eq (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) (a_var 0)).

Lemma geq_v_typ : forall Γ A i, wf_exp Γ (a_typ i) A ->
  wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_sub A (a_compose a_weaken a_weaken)) /\
  wf_exp (a_sub A a_weaken :: A :: Γ) (a_sub A (a_compose a_weaken a_weaken)) (a_var 1) /\
  wf_exp (a_sub A a_weaken :: A :: Γ) (a_sub A (a_compose a_weaken a_weaken)) (a_var 0).
Proof.
  intros. assert (wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (wf_ctx (a_sub A a_weaken :: A :: Γ)) by eauto with syn.
  assert (Hw2 : wf_sub (a_sub A a_weaken :: A :: Γ) (A :: Γ) a_weaken) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HE : wf_exp_eq (a_sub A a_weaken :: A :: Γ) (a_typ i) (a_sub (a_sub A a_weaken) a_weaken) (a_sub A (a_compose a_weaken a_weaken)))
    by (eapply wf_exp_eq_sym, typ_sub_compose; eauto).
  split; [eauto with syn|split].
  - eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn.
  - eapply conv; [eapply wf_vlookup; eauto with syn| |eauto]; eauto with syn.
Qed.

(* (EqM A)[δ2,,X2] ≈ Eq A[Wk∘δ2] #0[δ2] X2 *)
Lemma geq_eqm_sub : forall Γ Δ A δ2 X2 i, wf_sub Δ (A :: Γ) δ2 -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub (a_sub A a_weaken) δ2) X2 ->
  wf_exp_eq Δ (a_typ i) (a_sub (EqM A) (a_extend δ2 X2)) (a_eq (a_sub A (a_compose a_weaken δ2)) (a_sub (a_var 0) δ2) X2).
Proof.
  intros * Hδ HA HX.
  destruct (geq_v_typ _ _ _ HA) as (HAww & Hv1 & Hv0).
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (Hc2 : wf_ctx (a_sub A a_weaken :: A :: Γ)) by eauto with syn.
  assert (Hw2 : wf_sub (a_sub A a_weaken :: A :: Γ) (A :: Γ) a_weaken) by eauto with syn.
  assert (Hww : wf_sub (a_sub A a_weaken :: A :: Γ) Γ (a_compose a_weaken a_weaken)) by eauto with syn.
  assert (Hθ : wf_sub Δ (a_sub A a_weaken :: A :: Γ) (a_extend δ2 X2)) by (eapply ext_typ; eauto).
  assert (Hpe : wf_sub_eq Δ (A :: Γ) (a_compose a_weaken (a_extend δ2 X2)) δ2) by (eapply wf_sub_eq_p_extend; eauto).
  assert (Hwδ : wf_sub Δ Γ (a_compose a_weaken δ2)) by eauto with syn.
  assert (E1 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A (a_compose a_weaken a_weaken)) (a_extend δ2 X2)) (a_sub A (a_compose a_weaken δ2))).
  { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|].
    eapply typ_eq_sub2; [eauto with syn| |exact HA].
    eapply wf_sub_eq_trans; [eapply compose_assoc_eq; eauto|].
    eapply wf_sub_eq_compose_cong; [exact Hpe|eapply sub_eq_refl; exact Hw1]. }
  assert (E2 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A a_weaken) δ2) (a_sub A (a_compose a_weaken δ2)))
    by (eapply typ_sub_eq_compose; eauto).
  assert (HT : wf_exp Δ (a_typ i) (a_sub (a_sub A (a_compose a_weaken a_weaken)) (a_extend δ2 X2))) by eauto with syn.
  assert (E3 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A a_weaken) δ2) (a_sub (a_sub A (a_compose a_weaken a_weaken)) (a_extend δ2 X2)))
    by (eapply eq_trans; [exact E2|apply eq_sym; exact E1]).
  eapply eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
  eapply wf_exp_eq_eq_cong; [exact E1| |].
  - eapply conv_eq; [eapply wf_exp_eq_var_S_sub; eauto; constructor|exact HT|exact E3].
  - eapply conv_eq; [eapply wf_exp_eq_var_0_sub; eauto|exact HT|exact E3].
Qed.

Lemma geq_m_typ : forall Γ Δ A δ2 X2 X3 i, wf_sub Δ (A :: Γ) δ2 -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub (a_sub A a_weaken) δ2) X2 -> wf_exp Δ (a_sub (EqM A) (a_extend δ2 X2)) X3 ->
  wf_sub Δ (eq_motive_ctx A Γ) (a_extend (a_extend δ2 X2) X3).
Proof.
  intros. unfold eq_motive_ctx. assert (wf_ctx (A :: Γ)) by eauto with syn.
  eapply ext_typ; [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto|auto].
Qed.

Lemma geq_m_cong : forall Γ Δ A δ2 δ2' X2 X2' X3 X3' i, wf_sub_eq Δ (A :: Γ) δ2 δ2' -> wf_exp Γ (a_typ i) A ->
  wf_exp_eq Δ (a_sub (a_sub A a_weaken) δ2) X2 X2' -> wf_exp_eq Δ (a_sub (EqM A) (a_extend δ2 X2)) X3 X3' ->
  wf_sub_eq Δ (eq_motive_ctx A Γ) (a_extend (a_extend δ2 X2) X3) (a_extend (a_extend δ2' X2') X3').
Proof.
  intros. unfold eq_motive_ctx. assert (wf_ctx (A :: Γ)) by eauto with syn.
  eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_extend_cong; eauto with syn|eapply eq_motive_typ; eauto|auto].
Qed.

Lemma geq_m_compose : forall Γ Δ Δ' A δ2 X2 X3 τ i, wf_sub Δ (A :: Γ) δ2 -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub (a_sub A a_weaken) δ2) X2 -> wf_exp Δ (a_sub (EqM A) (a_extend δ2 X2)) X3 -> wf_sub Δ' Δ τ ->
  wf_sub_eq Δ' (eq_motive_ctx A Γ) (a_compose (a_extend (a_extend δ2 X2) X3) τ)
    (a_extend (a_extend (a_compose δ2 τ) (a_sub X2 τ)) (a_sub X3 τ)) /\
  wf_exp Δ' (a_sub (a_sub A a_weaken) (a_compose δ2 τ)) (a_sub X2 τ) /\
  wf_exp Δ' (a_sub (EqM A) (a_extend (a_compose δ2 τ) (a_sub X2 τ))) (a_sub X3 τ).
Proof.
  intros * Hδ HA HX2 HX3 Hτ. unfold eq_motive_ctx.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (EqM A)) by (eapply eq_motive_typ; eauto).
  assert (Hθ : wf_sub Δ (a_sub A a_weaken :: A :: Γ) (a_extend δ2 X2)) by (eapply ext_typ; eauto).
  assert (Hθτ : wf_sub_eq Δ' (a_sub A a_weaken :: A :: Γ) (a_compose (a_extend δ2 X2) τ) (a_extend (a_compose δ2 τ) (a_sub X2 τ)))
    by (eapply wf_sub_eq_extend_compose; eauto).
  assert (HX2' : wf_exp Δ' (a_sub (a_sub A a_weaken) (a_compose δ2 τ)) (a_sub X2 τ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eauto with syn|]. eapply typ_sub_eq_compose; eauto. }
  assert (HX3a : wf_exp Δ' (a_sub (EqM A) (a_compose (a_extend δ2 X2) τ)) (a_sub X3 τ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eauto with syn|]. eapply typ_sub_eq_compose; eauto. }
  split; [|split; auto].
  - eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
    eapply wf_sub_eq_extend_cong; [exact Hθτ|exact HM|apply exp_eq_refl; exact HX3a].
  - eapply conv; [exact HX3a|eauto with syn|]. eapply typ_eq_sub2; [eauto with syn|exact Hθτ|exact HM].
Qed.

Lemma geq_m_q : forall Γ Δ Δ'' A σ δ2 X2 X3 i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A ->
  wf_sub Δ'' (a_sub A σ :: Δ) δ2 ->
  wf_exp Δ'' (a_sub (a_sub A a_weaken) (a_compose (Syntax.q σ) δ2)) X2 ->
  wf_exp Δ'' (a_sub (EqM A) (a_extend (a_compose (Syntax.q σ) δ2) X2)) X3 ->
  wf_sub_eq Δ'' (eq_motive_ctx A Γ) (a_compose (Syntax.q (Syntax.q (Syntax.q σ))) (a_extend (a_extend δ2 X2) X3))
    (a_extend (a_extend (a_compose (Syntax.q σ) δ2) X2) X3).
Proof.
  intros * Hσ HA Hδ HX2 HX3. unfold eq_motive_ctx.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (EqM A)) by (eapply eq_motive_typ; eauto).
  assert (Hq1 : wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
  assert (Hq2 : wf_sub (a_sub (a_sub A a_weaken) (Syntax.q σ) :: a_sub A σ :: Δ) (a_sub A a_weaken :: A :: Γ) (Syntax.q (Syntax.q σ)))
    by (eapply q_typ; eauto).
  assert (HX2' : wf_exp Δ'' (a_sub (a_sub (a_sub A a_weaken) (Syntax.q σ)) δ2) X2).
  { eapply conv; [exact HX2|eauto with syn|]. apply eq_sym. eapply typ_sub_eq_compose; eauto. }
  assert (Hqe : wf_sub_eq Δ'' (a_sub A a_weaken :: A :: Γ) (a_compose (Syntax.q (Syntax.q σ)) (a_extend δ2 X2))
                  (a_extend (a_compose (Syntax.q σ) δ2) X2)) by (eapply q_ext; eauto).
  assert (Hδ2 : wf_sub Δ'' (a_sub (a_sub A a_weaken) (Syntax.q σ) :: a_sub A σ :: Δ) (a_extend δ2 X2))
    by (eapply ext_typ; eauto with syn).
  assert (Hext : wf_sub Δ'' (a_sub A a_weaken :: A :: Γ) (a_extend (a_compose (Syntax.q σ) δ2) X2)) by (eapply ext_typ; eauto with syn).
  assert (HX3' : wf_exp Δ'' (a_sub (a_sub (EqM A) (Syntax.q (Syntax.q σ))) (a_extend δ2 X2)) X3).
  { eapply conv; [exact HX3|eauto with syn|]. apply eq_sym.
    eapply eq_trans; [eapply typ_sub_eq_compose; eauto|]. eapply typ_eq_sub2; eauto with syn. }
  eapply wf_sub_eq_trans; [eapply q_ext with (A := EqM A); eauto|].
  eapply wf_sub_eq_extend_cong; [exact Hqe|exact HM|]. apply exp_eq_refl.
  eapply conv; [exact HX3|eauto with syn|]. eapply typ_eq_sub2; eauto with syn. apply wf_sub_eq_sym; auto.
Qed.

(* pieces of δ,,X1,,X2,,X3 *)
Lemma geq_pieces : forall Γ Δ A δ X1 X2 X3 i, wf_sub Δ Γ δ -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub A δ) X1 -> wf_exp Δ (a_sub A δ) X2 -> wf_exp Δ (a_eq (a_sub A δ) X1 X2) X3 ->
  wf_sub Δ (A :: Γ) (a_extend δ X1) /\
  wf_exp_eq Δ (a_typ i) (a_sub (a_sub A a_weaken) (a_extend δ X1)) (a_sub A δ) /\
  wf_exp Δ (a_sub (a_sub A a_weaken) (a_extend δ X1)) X2 /\
  wf_exp_eq Δ (a_typ i) (a_sub (EqM A) (a_extend (a_extend δ X1) X2)) (a_eq (a_sub A δ) X1 X2) /\
  wf_exp Δ (a_sub (EqM A) (a_extend (a_extend δ X1) X2)) X3.
Proof.
  intros * Hδ HA HX1 HX2 HX3.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (Hs1 : wf_sub Δ (A :: Γ) (a_extend δ X1)) by eauto with syn.
  assert (HAd : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (Hp1 : wf_sub_eq Δ Γ (a_compose a_weaken (a_extend δ X1)) δ) by (eapply wf_sub_eq_p_extend; eauto).
  assert (E1 : wf_exp_eq Δ (a_typ i) (a_sub A (a_compose a_weaken (a_extend δ X1))) (a_sub A δ))
    by (eapply typ_eq_sub2; eauto with syn).
  assert (E0 : wf_exp_eq Δ (a_typ i) (a_sub (a_sub A a_weaken) (a_extend δ X1)) (a_sub A δ)).
  { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|exact E1]. }
  assert (HX2' : wf_exp Δ (a_sub (a_sub A a_weaken) (a_extend δ X1)) X2) by (eapply conv; eauto with syn; apply eq_sym; auto).
  assert (E2 : wf_exp_eq Δ (a_typ i) (a_sub (EqM A) (a_extend (a_extend δ X1) X2)) (a_eq (a_sub A δ) X1 X2)).
  { eapply eq_trans; [eapply geq_eqm_sub; eauto|].
    assert (HAw : wf_exp Δ (a_typ i) (a_sub A (a_compose a_weaken (a_extend δ X1)))) by eauto with syn.
    eapply wf_exp_eq_eq_cong; [exact E1| |].
    - eapply conv_eq; [eapply wf_exp_eq_var_0_sub; eauto|exact HAw|apply eq_sym; exact E1].
    - eapply conv_eq; [apply exp_eq_refl; exact HX2|exact HAw|apply eq_sym; exact E1]. }
  split; auto. split; auto. split; auto. split; auto.
  eapply conv; [exact HX3| |apply eq_sym; exact E2].
  eapply typ_sub with (Γ := a_sub A a_weaken :: A :: Γ); [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto].
Qed.

(* (Id,,M1,,M2,,N)∘σ ≈ σ,,M1[σ],,M2[σ],,N[σ] *)
Lemma geq_F1 : forall Γ Δ A M1 M2 N σ i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A ->
  wf_exp Γ A M1 -> wf_exp Γ A M2 -> wf_exp Γ (a_eq A M1 M2) N ->
  wf_sub_eq Δ (eq_motive_ctx A Γ) (a_compose (a_extend (a_extend (a_extend a_id M1) M2) N) σ)
    (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ)).
Proof.
  intros * Hσ HA HM1 HM2 HN.
  assert (Hc : wf_ctx Γ) by eauto with syn.
  assert (EA : wf_exp_eq Γ (a_typ i) A (a_sub A a_id)) by (apply eq_sym, typ_id_sub; auto).
  assert (HM1' : wf_exp Γ (a_sub A a_id) M1) by (eapply conv; eauto with syn).
  assert (HM2' : wf_exp Γ (a_sub A a_id) M2) by (eapply conv; eauto with syn).
  assert (HN' : wf_exp Γ (a_eq (a_sub A a_id) M1 M2) N).
  { eapply conv; [exact HN|eapply wf_eq; eauto with syn|]. eapply wf_exp_eq_eq_cong; eauto with syn. }
  destruct (geq_pieces _ _ _ _ _ _ _ _ (wf_sub_id _ Hc) HA HM1' HM2' HN') as (Hs1 & E1 & HX2 & E2 & HX3).
  destruct (geq_m_compose _ _ _ _ _ _ _ _ _ Hs1 HA HX2 HX3 Hσ) as (Ec & HX2' & HX3').
  eapply wf_sub_eq_trans; [exact Ec|].
  eapply geq_m_cong; [eapply id_ext_compose; eauto|exact HA|apply exp_eq_refl; auto|apply exp_eq_refl; auto].
Qed.

(* q(q(q σ)) ∘ (Id,,X1,,X2,,X3) ≈ σ,,X1,,X2,,X3 *)
Lemma geq_F2 : forall Γ Δ A σ X1 X2 X3 i, wf_sub Δ Γ σ -> wf_exp Γ (a_typ i) A ->
  wf_exp Δ (a_sub A σ) X1 -> wf_exp Δ (a_sub A σ) X2 -> wf_exp Δ (a_eq (a_sub A σ) X1 X2) X3 ->
  wf_sub_eq Δ (eq_motive_ctx A Γ) (a_compose (Syntax.q (Syntax.q (Syntax.q σ))) (a_extend (a_extend (a_extend a_id X1) X2) X3))
    (a_extend (a_extend (a_extend σ X1) X2) X3).
Proof.
  intros * Hσ HA HX1 HX2 HX3.
  destruct (geq_pieces _ _ _ _ _ _ _ _ Hσ HA HX1 HX2 HX3) as (Hs1 & E1 & HX2' & E2 & HX3').
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ i) (EqM A)) by (eapply eq_motive_typ; eauto).
  assert (HAs : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (Hid : wf_sub Δ (a_sub A σ :: Δ) (a_extend a_id X1)) by (eapply id_ext_typ; eauto).
  assert (Hq1 : wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
  assert (Hqe : wf_sub_eq Δ (A :: Γ) (a_compose (Syntax.q σ) (a_extend a_id X1)) (a_extend σ X1)) by (eapply q_id_ext; eauto).
  assert (Hqs : wf_sub Δ (A :: Γ) (a_compose (Syntax.q σ) (a_extend a_id X1))) by eauto with syn.
  assert (HX2q : wf_exp Δ (a_sub (a_sub A a_weaken) (a_compose (Syntax.q σ) (a_extend a_id X1))) X2).
  { eapply conv; [exact HX2'|eauto with syn|]. eapply typ_eq_sub2; [exact Hs1|apply wf_sub_eq_sym; exact Hqe|exact HA1]. }
  assert (Hqe2 : wf_sub_eq Δ (a_sub A a_weaken :: A :: Γ) (a_extend (a_extend σ X1) X2) (a_extend (a_compose (Syntax.q σ) (a_extend a_id X1)) X2)).
  { eapply wf_sub_eq_extend_cong; [apply wf_sub_eq_sym; exact Hqe|exact HA1|apply exp_eq_refl; exact HX2']. }
  assert (HX3q : wf_exp Δ (a_sub (EqM A) (a_extend (a_compose (Syntax.q σ) (a_extend a_id X1)) X2)) X3).
  { eapply conv; [exact HX3'|eauto with syn|]. eapply typ_eq_sub2; [eauto with syn|exact Hqe2|exact HM]. }
  eapply wf_sub_eq_trans; [eapply geq_m_q; eauto|].
  eapply geq_m_cong; [exact Hqe|exact HA|apply exp_eq_refl; auto|apply exp_eq_refl; auto].
Qed.

Lemma geq_qfacts : forall Γ Δ A δ θ i, wf_sub Δ Γ δ -> wf_exp Γ (a_typ i) A ->
  wf_sub (a_sub A δ :: Δ) (A :: Γ) θ -> wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) θ (Syntax.q δ) ->
  wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A a_weaken) θ) (a_sub (a_sub A δ) a_weaken) /\
  wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub A (a_compose a_weaken θ)) (a_sub (a_sub A δ) a_weaken) /\
  wf_exp_eq (a_sub A δ :: Δ) (a_sub (a_sub A δ) a_weaken) (a_sub (a_var 0) θ) (a_var 0).
Proof.
  intros * Hδ HA Hθ Hθq.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HAd : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (Hw : wf_sub (a_sub A δ :: Δ) Δ a_weaken) by eauto with syn.
  assert (Hq : wf_sub (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
  assert (Hv : wf_exp (a_sub A δ :: Δ) (a_sub A (a_compose δ a_weaken)) (a_var 0)) by (eapply var0_typ'; eauto).
  assert (Hpe : wf_sub_eq (a_sub A δ :: Δ) Γ (a_compose a_weaken (Syntax.q δ)) (a_compose δ a_weaken))
    by (eapply wf_sub_eq_p_extend; eauto with syn).
  assert (e2 : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub A (a_compose a_weaken θ)) (a_sub (a_sub A δ) a_weaken)).
  { eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|eapply wf_sub_eq_compose_cong; [exact Hθq|apply sub_eq_refl; exact Hw1]|exact HA]|].
    eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|exact Hpe|exact HA]|].
    apply eq_sym. eapply typ_sub_eq_compose; eauto. }
  assert (e1 : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A a_weaken) θ) (a_sub (a_sub A δ) a_weaken)).
  { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|exact e2]. }
  assert (HAdw : wf_exp (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A δ) a_weaken)) by eauto with syn.
  assert (e1q : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A a_weaken) (Syntax.q δ)) (a_sub (a_sub A δ) a_weaken)).
  { eapply eq_trans; [eapply typ_sub_eq_compose; eauto|].
    eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|exact Hpe|exact HA]|].
    apply eq_sym. eapply typ_sub_eq_compose; eauto. }
  split; auto. split; auto.
  eapply eq_trans.
  - eapply conv_eq; [eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; eapply var0_typ; exact HA|exact Hθq]|exact HAdw|exact e1].
  - eapply conv_eq; [eapply wf_exp_eq_var_0_sub; eauto with syn|exact HAdw|].
    apply eq_sym. eapply typ_sub_eq_compose; eauto.
Qed.

Lemma geq_eqm_q : forall Γ Δ A δ θ X2 i, wf_sub Δ Γ δ -> wf_exp Γ (a_typ i) A ->
  wf_sub (a_sub A δ :: Δ) (A :: Γ) θ -> wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) θ (Syntax.q δ) ->
  wf_exp (a_sub A δ :: Δ) (a_sub (a_sub A a_weaken) θ) X2 ->
  wf_exp_eq (a_sub A δ :: Δ) (a_sub (a_sub A δ) a_weaken) X2 (a_var 0) ->
  wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (EqM A) (a_extend θ X2)) (a_eq (a_sub (a_sub A δ) a_weaken) (a_var 0) (a_var 0)).
Proof.
  intros * Hδ HA Hθ Hθq HX HXe.
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hθ Hθq) as (e1 & e2 & e3).
  assert (HAw : wf_exp (a_sub A δ :: Δ) (a_typ i) (a_sub A (a_compose a_weaken θ))) by eauto with syn.
  eapply eq_trans; [eapply geq_eqm_sub; eauto|].
  eapply wf_exp_eq_eq_cong; [exact e2| |].
  - eapply conv_eq; [exact e3|exact HAw|apply eq_sym; exact e2].
  - eapply conv_eq; [exact HXe|exact HAw|apply eq_sym; exact e2].
Qed.

Lemma geq_rho0 : forall Γ A i, wf_exp Γ (a_typ i) A ->
  wf_exp (A :: Γ) (a_sub (a_sub A a_weaken) a_id) (a_var 0) /\
  wf_exp (A :: Γ) (a_sub (EqM A) (a_extend a_id (a_var 0))) (a_refl (a_sub A a_weaken) (a_var 0)) /\
  wf_sub (A :: Γ) (eq_motive_ctx A Γ) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0))).
Proof.
  intros * HA.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (Hid : wf_sub (A :: Γ) (A :: Γ) a_id) by eauto with syn.
  assert (Hv : wf_exp (A :: Γ) (a_sub A a_weaken) (a_var 0)) by (eapply var0_typ; eauto).
  assert (E0 : wf_exp_eq (A :: Γ) (a_typ i) (a_sub (a_sub A a_weaken) a_id) (a_sub A a_weaken)) by (apply typ_id_sub; auto).
  assert (HX2 : wf_exp (A :: Γ) (a_sub (a_sub A a_weaken) a_id) (a_var 0)) by (eapply conv; eauto with syn; apply eq_sym; auto).
  assert (E1 : wf_exp_eq (A :: Γ) (a_typ i) (a_sub A (a_compose a_weaken a_id)) (a_sub A a_weaken))
    by (eapply typ_eq_sub2; [eauto with syn|eapply wf_sub_eq_id_compose_left; eauto|exact HA]).
  assert (HAw : wf_exp (A :: Γ) (a_typ i) (a_sub A (a_compose a_weaken a_id))) by eauto with syn.
  assert (E2 : wf_exp_eq (A :: Γ) (a_typ i) (a_sub (EqM A) (a_extend a_id (a_var 0))) (a_eq (a_sub A a_weaken) (a_var 0) (a_var 0))).
  { eapply eq_trans; [eapply geq_eqm_sub; eauto|].
    eapply wf_exp_eq_eq_cong; [exact E1| |].
    - eapply conv_eq; [eapply wf_exp_eq_sub_id; exact Hv|exact HAw|apply eq_sym; exact E1].
    - eapply conv_eq; [apply exp_eq_refl; exact Hv|exact HAw|apply eq_sym; exact E1]. }
  assert (HX3 : wf_exp (A :: Γ) (a_sub (EqM A) (a_extend a_id (a_var 0))) (a_refl (a_sub A a_weaken) (a_var 0))).
  { eapply conv; [eapply wf_refl; eauto| |apply eq_sym; exact E2].
    eapply typ_sub with (Γ := a_sub A a_weaken :: A :: Γ); [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto]. }
  split; auto. split; auto. eapply geq_m_typ; eauto.
Qed.

(* the branch substitution commutes with q *)
Lemma geq_F4 : forall Γ Δ A δ i, wf_sub Δ Γ δ -> wf_exp Γ (a_typ i) A ->
  wf_sub_eq (a_sub A δ :: Δ) (eq_motive_ctx A Γ)
    (a_compose (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0))) (Syntax.q δ))
    (a_compose (Syntax.q (Syntax.q (Syntax.q δ))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))).
Proof.
  intros * Hδ HA.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HAd : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (Hc : wf_ctx (a_sub A δ :: Δ)) by eauto with syn.
  assert (HAdw : wf_exp (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A δ) a_weaken)) by eauto with syn.
  assert (Hq : wf_sub (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
  assert (Hqr : wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ) (Syntax.q δ)) by (apply sub_eq_refl; auto).
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hq Hqr) as (e1q & e2q & e3q).
  assert (Hv : wf_exp (a_sub A δ :: Δ) (a_sub (a_sub A δ) a_weaken) (a_var 0)) by (eapply var0_typ; eauto).
  assert (HR' : wf_exp (a_sub A δ :: Δ) (a_eq (a_sub (a_sub A δ) a_weaken) (a_var 0) (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))
    by (eapply wf_refl; eauto).
  (* common middle: (q δ,,#0),,R' *)
  (* LHS *)
  destruct (geq_rho0 _ _ _ HA) as (HX2 & HX3 & _).
  destruct (geq_m_compose _ _ _ _ _ _ _ _ _ (wf_sub_id _ Hc1) HA HX2 HX3 Hq) as (EcL & HX2L & HX3L).
  assert (Hiq : wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) (a_compose a_id (Syntax.q δ)) (Syntax.q δ)) by (eapply wf_sub_eq_id_compose_right; eauto).
  assert (Hiqt : wf_sub (a_sub A δ :: Δ) (A :: Γ) (a_compose a_id (Syntax.q δ))) by eauto with syn.
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hiqt Hiq) as (e1iq & e2iq & e3iq).
  assert (L : wf_sub_eq (a_sub A δ :: Δ) (eq_motive_ctx A Γ)
    (a_compose (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0))) (Syntax.q δ))
    (a_extend (a_extend (Syntax.q δ) (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))).
  { eapply wf_sub_eq_trans; [exact EcL|].
    eapply geq_m_cong; [exact Hiq|exact HA| |].
    - eapply conv_eq; [exact e3q|eauto with syn|apply eq_sym; exact e1iq].
    - assert (ET : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (EqM A) (a_extend (a_compose a_id (Syntax.q δ)) (a_sub (a_var 0) (Syntax.q δ))))
                      (a_eq (a_sub (a_sub A δ) a_weaken) (a_var 0) (a_var 0))).
      { eapply geq_eqm_q; eauto. }
      assert (HTt : wf_exp (a_sub A δ :: Δ) (a_typ i) (a_sub (EqM A) (a_extend (a_compose a_id (Syntax.q δ)) (a_sub (a_var 0) (Syntax.q δ))))).
      { eapply typ_sub with (Γ := a_sub A a_weaken :: A :: Γ); [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto]. }
      assert (HE1 : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_eq (a_sub (a_sub A a_weaken) (Syntax.q δ)) (a_sub (a_var 0) (Syntax.q δ)) (a_sub (a_var 0) (Syntax.q δ)))
                     (a_eq (a_sub (a_sub A δ) a_weaken) (a_var 0) (a_var 0))).
      { eapply wf_exp_eq_eq_cong; [exact e1q| |];
          (eapply conv_eq; [exact e3q|eauto with syn|apply eq_sym; exact e1q]). }
      eapply eq_trans.
      + eapply conv_eq; [eapply wf_exp_eq_refl_sub; [exact Hq|exact HA1|eapply var0_typ; exact HA]|exact HTt|].
        eapply eq_trans; [eapply wf_exp_eq_eq_sub; [exact Hq|exact HA1|eapply var0_typ; exact HA|eapply var0_typ; exact HA]|].
        eapply eq_trans; [exact HE1|apply eq_sym; exact ET].
      + eapply conv_eq; [eapply wf_exp_eq_refl_cong; [exact e1q|]|exact HTt|].
        * eapply conv_eq; [exact e3q|eauto with syn|apply eq_sym; exact e1q].
        * eapply eq_trans; [exact HE1|apply eq_sym; exact ET]. }
  (* RHS *)
  assert (Hqi : wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) (a_compose (Syntax.q δ) a_id) (Syntax.q δ)) by (eapply wf_sub_eq_id_compose_left; eauto).
  assert (Hqit : wf_sub (a_sub A δ :: Δ) (A :: Γ) (a_compose (Syntax.q δ) a_id)) by eauto with syn.
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hqit Hqi) as (e1qi & e2qi & e3qi).
  assert (HY2 : wf_exp (a_sub A δ :: Δ) (a_sub (a_sub A a_weaken) (a_compose (Syntax.q δ) a_id)) (a_var 0))
    by (eapply conv; [exact Hv|eauto with syn|apply eq_sym; exact e1qi]).
  assert (ET2 : wf_exp_eq (a_sub A δ :: Δ) (a_typ i) (a_sub (EqM A) (a_extend (a_compose (Syntax.q δ) a_id) (a_var 0)))
                    (a_eq (a_sub (a_sub A δ) a_weaken) (a_var 0) (a_var 0))).
  { eapply geq_eqm_q; eauto. apply exp_eq_refl; auto. }
  assert (HY3 : wf_exp (a_sub A δ :: Δ) (a_sub (EqM A) (a_extend (a_compose (Syntax.q δ) a_id) (a_var 0))) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0))).
  { eapply conv; [exact HR'| |apply eq_sym; exact ET2].
    eapply typ_sub with (Γ := a_sub A a_weaken :: A :: Γ); [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto]. }
  assert (Rr : wf_sub_eq (a_sub A δ :: Δ) (eq_motive_ctx A Γ)
    (a_compose (Syntax.q (Syntax.q (Syntax.q δ))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0))))
    (a_extend (a_extend (Syntax.q δ) (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))).
  { eapply wf_sub_eq_trans; [eapply geq_m_q; [exact Hδ|exact HA|eapply wf_sub_id; exact Hc|exact HY2|exact HY3]|].
    eapply geq_m_cong; [exact Hqi|exact HA|apply exp_eq_refl; exact HY2|apply exp_eq_refl; exact HY3]. }
  eapply wf_sub_eq_trans; [exact L|apply wf_sub_eq_sym; exact Rr].
Qed.

(* the third motive type *)
Lemma geq_C3 : forall Γ Δ A δ i, wf_sub Δ Γ δ -> wf_exp Γ (a_typ i) A ->
  wf_exp_eq (a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ) (a_typ i) (EqM (a_sub A δ)) (a_sub (EqM A) (Syntax.q (Syntax.q δ))).
Proof.
  intros * Hδ HA.
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw1 : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  assert (HAd : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (Hc : wf_ctx (a_sub A δ :: Δ)) by eauto with syn.
  assert (HAdw : wf_exp (a_sub A δ :: Δ) (a_typ i) (a_sub (a_sub A δ) a_weaken)) by eauto with syn.
  assert (Hc2 : wf_ctx (a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ)) by eauto with syn.
  assert (Hw : wf_sub (a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ) (a_sub A δ :: Δ) a_weaken) by eauto with syn.
  assert (Hq : wf_sub (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
  assert (Hqr : wf_sub_eq (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ) (Syntax.q δ)) by (apply sub_eq_refl; auto).
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hq Hqr) as (e1q & e2q & e3q).
  assert (Hqw : wf_sub (a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ) (A :: Γ) (a_compose (Syntax.q δ) a_weaken)) by eauto with syn.
  set (Δ2 := a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ) in *.
  assert (HT2 : wf_exp Δ2 (a_typ i) (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken)) by eauto with syn.
  assert (Ew : wf_exp_eq Δ2 (a_typ i) (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken) (a_sub (a_sub A δ) (a_compose a_weaken a_weaken)))
    by (eapply typ_sub_eq_compose; eauto with syn).
  assert (Ea : wf_exp_eq Δ2 (a_typ i) (a_sub (a_sub A a_weaken) (a_compose (Syntax.q δ) a_weaken)) (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken)).
  { eapply eq_trans; [apply eq_sym; eapply typ_sub_eq_compose; eauto|]. eapply typ_eq_sub1; eauto. }
  assert (Hv : wf_exp Δ2 (a_sub (a_sub A a_weaken) (a_compose (Syntax.q δ) a_weaken)) (a_var 0)).
  { eapply conv; [eapply var0_typ; exact HAdw|eauto with syn|apply eq_sym; exact Ea]. }
  apply eq_sym. eapply eq_trans; [eapply geq_eqm_sub; eauto|].
  assert (EA : wf_exp_eq Δ2 (a_typ i) (a_sub A (a_compose a_weaken (a_compose (Syntax.q δ) a_weaken))) (a_sub (a_sub A δ) (a_compose a_weaken a_weaken))).
  { eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|apply wf_sub_eq_sym; eapply compose_assoc_eq; eauto|exact HA]|].
    eapply eq_trans; [apply eq_sym; eapply typ_sub_eq_compose; eauto with syn|].
    eapply eq_trans; [eapply typ_eq_sub1; [exact Hw|exact e2q]|exact Ew]. }
  assert (HAw : wf_exp Δ2 (a_typ i) (a_sub A (a_compose a_weaken (a_compose (Syntax.q δ) a_weaken)))) by eauto with syn.
  assert (Eb : wf_exp_eq Δ2 (a_typ i) (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken) (a_sub A (a_compose a_weaken (a_compose (Syntax.q δ) a_weaken))))
    by (eapply eq_trans; [exact Ew|apply eq_sym; exact EA]).
  eapply wf_exp_eq_eq_cong; [exact EA| |].
  - eapply conv_eq; [|exact HAw|eapply eq_trans; [exact Ea|exact Eb]].
    eapply eq_trans; [eapply wf_exp_eq_sub_compose; [exact Hw|exact Hq|eapply var0_typ; exact HA]|].
    eapply conv_eq; [|eauto with syn|apply eq_sym; exact Ea].
    eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_sub_cong; [exact e3q|apply sub_eq_refl; exact Hw]|exact HT2|apply exp_eq_refl; exact HT2]|].
    eapply wf_exp_eq_var_weaken; [exact Hc2|constructor].
  - eapply conv_eq; [apply exp_eq_refl; exact Hv|exact HAw|eapply eq_trans; [exact Ea|exact Eb]].
Qed.

(* ================= semantic helpers ================= *)

Lemma geq_genv_ext0 : forall Γ Δ σ ρ A k i R P El a N n, genv Γ Δ σ ρ -> wf_exp Γ (a_typ k) A ->
  eval_exp A ρ a -> per i R P El a a -> P k Δ (a_sub A σ) -> El Δ (a_sub A σ) N n ->
  genv (A :: Γ) Δ (a_extend σ N) (extend_env ρ n).
Proof.
  intros * Hg HA Ea Hp HP HE.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn. assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HAs : wf_exp Δ (a_typ k) (a_sub A σ)) by eauto with syn.
  assert (HE' : El Δ (a_sub (a_sub A σ) a_id) N n).
  { eapply pc_El_resp_typ; [exact Hp|exact HE|eapply typ_sub; eauto with syn|apply eq_sym, typ_id_sub; auto]. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg (wk_refl _ Hc) HA Ea Hp HP HE') as Hg'.
  assert (HN : wf_exp Δ (a_sub A σ) N) by (eapply pc_El_typ; eauto).
  assert (Hsi : wf_sub_eq Δ Γ (a_compose σ a_id) σ) by (eapply wf_sub_eq_id_compose_left; eauto).
  eapply genv_resp; [exact Hg'|eapply ext_typ; eauto|].
  eapply wf_sub_eq_extend_cong; [exact Hsi|exact HA|].
  apply exp_eq_refl. eapply conv; [exact HN|eauto with syn|]. eapply typ_eq_sub2; eauto with syn. apply wf_sub_eq_sym; auto.
Qed.

Lemma geq_genv_q : forall Γ Δ σ ρ A C k i R P El a, genv Γ Δ σ ρ -> wf_exp Γ (a_typ k) A ->
  eval_exp A ρ a -> per i R P El a a -> P k Δ C -> wf_exp_eq Δ (a_typ k) C (a_sub A σ) ->
  genv (A :: Γ) (C :: Δ) (Syntax.q σ) (extend_env ρ (d_neut a (d_var (length Δ)))) /\
  El (C :: Δ) (a_sub C a_weaken) (a_var 0) (d_neut a (d_var (length Δ))).
Proof.
  intros * Hg HA Ea Hp HP HCe.
  assert (Hs : wf_sub Δ Γ σ) by eauto with syn.
  destruct (per_mono _ _ _ _ _ _ Hp) as [HPm HEm].
  destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & _ & Hc).
  assert (HC : wf_exp Δ (a_typ k) C) by (eapply pc_P_typ; eauto).
  assert (Hv : El (C :: Δ) (a_sub C a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { eapply glu_var0; eauto. eapply pc_P_typ; eauto. }
  split; auto.
  assert (HPs : P k Δ (a_sub A σ)) by (eapply pc_P_resp; eauto with syn).
  assert (Hw : wk (C :: Δ) a_weaken Δ) by (eapply wk_p; eauto).
  assert (Hv' : El (C :: Δ) (a_sub (a_sub A σ) a_weaken) (a_var 0) (d_neut a (d_var (length Δ)))).
  { eapply pc_El_resp_typ; [exact Hp|exact Hv|eapply typ_sub; eauto with syn|eapply typ_eq_sub1; eauto with syn]. }
  pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hw HA Ea Hp HPs Hv') as Hg'.
  exact Hg'.
Qed.

Lemma geq_rb : forall i R P El a a' Δ T M m, per i R P El a a' -> El Δ T M m -> rb_glu a m Δ T M.
Proof.
  intros * Hp HE. destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & Hb & _). unfold rb_glu. intros. eapply Hb; eauto.
Qed.

Lemma geq_rb_same : forall a m Δ T T' X Y k, rb_glu a m Δ T X -> rb_glu a m Δ T' Y ->
  wf_exp Δ T X -> wf_exp Δ T' Y -> wf_exp Δ (a_typ k) T -> wf_exp Δ (a_typ k) T' -> wf_exp_eq Δ (a_typ k) T T' ->
  wf_exp_eq Δ T X Y.
Proof.
  intros * H1 H2 HX HY HT HT' HE.
  assert (Hc : wf_ctx Δ) by eauto with syn.
  destruct (H1 _ _ (wk_refl _ Hc)) as (W & HW & E1). destruct (H2 _ _ (wk_refl _ Hc)) as (W' & HW' & E2). read_det.
  assert (ET : wf_exp_eq Δ (a_typ k) (a_sub T a_id) T) by (apply typ_id_sub; auto).
  assert (ET' : wf_exp_eq Δ (a_typ k) (a_sub T' a_id) T) by (eapply eq_trans; [apply typ_id_sub; auto|apply eq_sym; auto]).
  eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_id; exact HX|].
  eapply eq_trans; [eapply conv_eq; [exact E1|exact HT|exact ET]|].
  eapply eq_trans; [apply eq_sym; eapply conv_eq; [exact E2|exact HT|exact ET']|].
  eapply conv_eq; [eapply wf_exp_eq_sub_id; exact HY|exact HT|apply eq_sym; exact HE].
Qed.

Lemma geq_wk2 : forall Δ C1 C2 i1 i2, wf_exp Δ (a_typ i1) C1 -> wf_exp (C1 :: Δ) (a_typ i2) C2 ->
  wk (C2 :: C1 :: Δ) (a_compose a_weaken a_weaken) Δ.
Proof.
  intros. eapply wk_wk; [eapply wk_p; eauto| |]; eauto with syn.
Qed.

(* glued generic variables for the motive *)
Lemma geq_genv_motive : forall Γ Δ δ ρ A k i R P El a, genv Γ Δ δ ρ -> wf_exp Γ (a_typ k) A ->
  eval_exp A ρ a -> per i R P El a a -> P k Δ (a_sub A δ) ->
  genv (A :: Γ) (a_sub A δ :: Δ) (Syntax.q δ) (extend_env ρ (d_neut a (d_var (length Δ)))) /\
  genv (eq_motive_ctx A Γ) (eq_motive_ctx (a_sub A δ) Δ) (Syntax.q (Syntax.q (Syntax.q δ)))
    (extend_env (extend_env (extend_env ρ (d_neut a (d_var (length Δ)))) (d_neut a (d_var (S (length Δ)))))
       (d_neut (d_eq a (d_neut a (d_var (length Δ))) (d_neut a (d_var (S (length Δ))))) (d_var (S (S (length Δ)))))).
Proof.
  intros * Hg HA Ea Hp HP.
  assert (Hδ : wf_sub Δ Γ δ) by eauto with syn.
  assert (HAd : wf_exp Δ (a_typ k) (a_sub A δ)) by eauto with syn.
  set (x := d_neut a (d_var (length Δ))). set (y := d_neut a (d_var (S (length Δ)))).
  destruct (per_mono _ _ _ _ _ _ Hp) as [HPm HEm].
  (* step 1 *)
  destruct (geq_genv_q _ _ _ _ _ _ _ _ _ _ _ _ Hg HA Ea Hp HP (exp_eq_refl _ _ _ HAd)) as (G1 & Hv1).
  split; [exact G1|].
  (* step 2 *)
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ k) (a_sub A a_weaken)) by eauto with syn.
  assert (Ea1 : eval_exp (a_sub A a_weaken) (extend_env ρ x) a) by (apply eval_wk; exact Ea).
  assert (Hq : wf_sub (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
  destruct (geq_qfacts _ _ _ _ _ _ Hδ HA Hq (sub_eq_refl _ _ _ Hq)) as (e1q & _ & _).
  assert (HAdw : wf_exp (a_sub A δ :: Δ) (a_typ k) (a_sub (a_sub A δ) a_weaken)) by eauto with syn.
  assert (Hw1 : wk (a_sub A δ :: Δ) a_weaken Δ) by (eapply wk_p; eauto).
  assert (HP1 : P k (a_sub A δ :: Δ) (a_sub (a_sub A δ) a_weaken)) by (eapply HPm; eauto).
  destruct (geq_genv_q _ _ _ _ _ _ _ _ _ _ _ _ G1 HA1 Ea1 Hp HP1 (eq_sym _ _ _ _ e1q)) as (G2 & Hv2).
  simpl length in G2, Hv2. fold y in G2, Hv2.
  (* step 3 *)
  set (Δ2 := a_sub (a_sub A δ) a_weaken :: a_sub A δ :: Δ) in *.
  destruct (geq_v_typ _ _ _ HAd) as (HA0 & Hv1t & Hv0t).
  assert (Hc2 : wf_ctx Δ2) by eauto with syn.
  assert (Hw2 : wk Δ2 a_weaken (a_sub A δ :: Δ)) by (eapply wk_p; eauto).
  assert (Hww : wk Δ2 (a_compose a_weaken a_weaken) Δ) by (eapply geq_wk2; eauto).
  assert (Ew : wf_exp_eq Δ2 (a_typ k) (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken) (a_sub (a_sub A δ) (a_compose a_weaken a_weaken)))
    by (eapply typ_sub_eq_compose; eauto with syn).
  assert (Hxx : R x x) by (destruct (per_real _ _ _ _ _ _ Hp) as (_ & Hb & _); apply Hb; apply per_bot_var).
  assert (Hyy : R y y) by (destruct (per_real _ _ _ _ _ _ Hp) as (_ & Hb & _); apply Hb; apply per_bot_var).
  pose proof (eqg_mk_eq _ _ _ _ _ _ _ _ _ _ Hp Hxx Hyy) as Hpe.
  assert (HEx : El Δ2 (a_sub (a_sub A δ) (a_compose a_weaken a_weaken)) (a_var 1) x).
  { assert (H0 : El Δ2 (a_sub (a_sub (a_sub A δ) a_weaken) a_weaken) (a_sub (a_var 0) a_weaken) x) by (eapply HEm; eauto).
    eapply pc_El_resp_exp; [exact Hp|eapply pc_El_resp_typ; [exact Hp|exact H0|exact HA0|exact Ew]|exact Hv1t|].
    eapply conv_eq; [eapply wf_exp_eq_var_weaken; [exact Hc2|constructor]|exact HA0|exact Ew]. }
  assert (HEy : El Δ2 (a_sub (a_sub A δ) (a_compose a_weaken a_weaken)) (a_var 0) y).
  { eapply pc_El_resp_typ; [exact Hp|exact Hv2|exact HA0|exact Ew]. }
  assert (HP3 : eq_P P a x y k Δ2 (EqM (a_sub A δ))).
  { exists (a_sub (a_sub A δ) (a_compose a_weaken a_weaken)), (a_var 1), (a_var 0).
    split; [eapply eq_motive_typ; eauto|]. split; [apply exp_eq_refl; eapply eq_motive_typ; eauto|].
    split; [eapply HPm; eauto|]. split; [exact Hv1t|]. split; [exact Hv0t|].
    split; [eapply geq_rb; eauto|eapply geq_rb; eauto]. }
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ k) (EqM A)) by (eapply eq_motive_typ; eauto).
  assert (Ea3 : eval_exp (EqM A) (extend_env (extend_env ρ x) y) (d_eq a x y)).
  { econstructor; [eapply eval_exp_sub; [econstructor; constructor|exact Ea]|constructor|constructor]. }
  destruct (geq_genv_q _ _ _ _ _ _ _ _ _ _ _ _ G2 HM Ea3 Hpe HP3 (geq_C3 _ _ _ _ _ Hδ HA)) as (G3 & _).
  unfold eq_motive_ctx. simpl length in G3. exact G3.
Qed.

Lemma geq_per_bot : forall i IR IP IEl a m1 m2 ρ B BR j c,
  per i IR IP IEl a a -> IR m1 m1 -> IR m2 m2 ->
  (forall x x' y y' e e', IR x x' -> IR y y' -> per_eq IR x y e e' ->
     typ_at j B (extend_env (extend_env (extend_env ρ x) y) e) B (extend_env (extend_env (extend_env ρ x') y') e')) ->
  (forall x x', IR x x' -> exists r r', eval_exp BR (extend_env ρ x) r /\ eval_exp BR (extend_env ρ x') r' /\
     rel_at B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) B (extend_env (extend_env (extend_env ρ x') x') (d_refl x')) r r') ->
  per_bot c c -> per_bot (d_eqrec ρ a B BR m1 m2 c) (d_eqrec ρ a B BR m1 m2 c).
Proof.
  intros * Hp H1 H2 Hmot Hbr Hc.
  destruct (per_real _ _ _ _ _ _ Hp) as (HtA & HbA & HmA).
  intros s.
  destruct (HtA s) as (Aq & RA & RA').
  destruct (HmA _ _ H1 s) as (M1q & RM1 & RM1').
  destruct (HmA _ _ H2 s) as (M2q & RM2 & RM2').
  assert (Hx : IR (d_neut a (d_var s)) (d_neut a (d_var s))) by (apply HbA; apply per_bot_var).
  assert (Hy : IR (d_neut a (d_var (S s))) (d_neut a (d_var (S s)))) by (apply HbA; apply per_bot_var).
  assert (He : per_eq IR (d_neut a (d_var s)) (d_neut a (d_var (S s)))
                 (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s))))
                 (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s)))))
    by (apply pe_neut; apply per_bot_var).
  destruct (Hmot _ _ _ _ _ _ Hx Hy He) as (R2 & P2 & El2 & b2 & b2' & Eb2 & Eb2' & Hpb2).
  destruct (per_real _ _ _ _ _ _ Hpb2) as (Htb2 & _ & _).
  destruct (Htb2 (S (S (S s)))) as (Bq & RB & RB').
  destruct (Hbr _ _ Hx) as (r & r' & Er & Er' & Hr).
  destruct Hr as (k3 & R3 & P3 & El3 & b3 & b3' & Eb3 & Eb3' & Hpb3 & Hr3).
  destruct (per_real _ _ _ _ _ _ Hpb3) as (_ & _ & Hm3).
  destruct (Hm3 _ _ Hr3 (S s)) as (BRq & RBR & RBR').
  destruct (Hc s) as (Nq & RN & RN').
  dir_det.
  eexists; split; econstructor; eassumption.
Qed.

(* ================= the eqrec case ================= *)

Section GEq.
Variables (Γ : ctx) (A M1 M2 B BR N : exp) (i j kBR kN : nat).
Local Notation Bbr := (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))).
Local Notation Gt := (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)).
Local Notation Er := (a_eqrec A B BR M1 M2 N).
Hypotheses (HA : wf_exp Γ (a_typ i) A) (HM1 : wf_exp Γ A M1) (HM2 : wf_exp Γ A M2)
  (HB : wf_exp (eq_motive_ctx A Γ) (a_typ j) B) (HBR : wf_exp (A :: Γ) Bbr BR)
  (HN : wf_exp Γ (a_eq A M1 M2) N)
  (GA : glu_typ_u Γ A i) (TM1 : glu_trm Γ M1 A) (TM2 : glu_trm Γ M2 A)
  (GB : glu_typ_u (eq_motive_ctx A Γ) B j)
  (GBR : glu_typ_u (A :: Γ) Bbr kBR) (TBR : glu_trm (A :: Γ) BR Bbr)
  (GN : glu_typ_u Γ (a_eq A M1 M2) kN) (TN : glu_trm Γ N (a_eq A M1 M2)).

Lemma geq_setup : forall Δ σ ρ, genv Γ Δ σ ρ -> exists a m1 m2 n RA PA ElA,
  eval_exp A ρ a /\ per i RA PA ElA a a /\ PA i Δ (a_sub A σ) /\
  eval_exp M1 ρ m1 /\ ElA Δ (a_sub A σ) (a_sub M1 σ) m1 /\ eval_exp M2 ρ m2 /\ ElA Δ (a_sub A σ) (a_sub M2 σ) m2 /\
  eval_exp N ρ n /\ eq_P PA a m1 m2 kN Δ (a_sub (a_eq A M1 M2) σ) /\
  eq_El (per_eq RA m1 m2) PA ElA a m1 m2 Δ (a_sub (a_eq A M1 M2) σ) (a_sub N σ) n.
Proof.
  intros Δ σ ρ Hg.
  destruct GA as [_ GA']. destruct (GA' _ _ _ Hg) as (RA & PA & ElA & a & Ea & HpA & HPA).
  destruct (TM1 _ _ _ Hg) as (i1 & R1 & P1 & El1 & a1 & m1 & Ea1 & Hp1 & Em1 & HE1). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp1 HpA) as (_ & _ & EE1).
  destruct (TM2 _ _ _ Hg) as (i2 & R2 & P2 & El2 & a2 & m2 & Ea2 & Hp2 & Em2 & HE2). dir_det.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hp2 HpA) as (_ & _ & EE2).
  apply EE1 in HE1. apply EE2 in HE2.
  destruct (TN _ _ _ Hg) as (iN & RN & PN & ElN & aN & n & EaN & HpN & En & HEN).
  inversion EaN; subst. dir_det.
  destruct GN as [_ GN']. destruct (GN' _ _ _ Hg) as (RN' & PN' & ElN' & aN' & EaN' & HpN' & HPN'). dir_det.
  assert (Hm1 : RA m1 m1) by (eapply pc_El_R; eauto).
  assert (Hm2 : RA m2 m2) by (eapply pc_El_R; eauto).
  pose proof (eqg_mk_eq _ _ _ _ _ _ _ _ _ _ HpA Hm1 Hm2) as Peq.
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ HpN Peq) as (_ & _ & EEN).
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ HpN' Peq) as (_ & EPN & _).
  exists a, m1, m2, n, RA, PA, ElA. do 8 (split; [assumption|]). split; [apply EPN; auto|apply EEN; auto].
Qed.

Lemma geq_typ_part : forall Δ σ ρ a m1 m2 n RA PA ElA, genv Γ Δ σ ρ ->
  eval_exp A ρ a -> per i RA PA ElA a a -> PA i Δ (a_sub A σ) ->
  ElA Δ (a_sub A σ) (a_sub M1 σ) m1 -> ElA Δ (a_sub A σ) (a_sub M2 σ) m2 ->
  eq_P PA a m1 m2 kN Δ (a_sub (a_eq A M1 M2) σ) ->
  eq_El (per_eq RA m1 m2) PA ElA a m1 m2 Δ (a_sub (a_eq A M1 M2) σ) (a_sub N σ) n ->
  exists R P El b, eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) n) b /\ per j R P El b b /\ P j Δ (a_sub Gt σ).
Proof.
  intros * Hg Ea HpA HPA HE1 HE2 HPN HEN.
  assert (Hσ : wf_sub Δ Γ σ) by eauto with syn.
  assert (Hc : wf_ctx Γ) by eauto with syn.
  assert (HM1s : wf_exp Δ (a_sub A σ) (a_sub M1 σ)) by (eapply wf_exp_sub; eauto).
  assert (HM2s : wf_exp Δ (a_sub A σ) (a_sub M2 σ)) by (eapply wf_exp_sub; eauto).
  assert (HEq : wf_exp Γ (a_typ i) (a_eq A M1 M2)) by (eapply wf_eq; eauto).
  assert (EEq : wf_exp_eq Δ (a_typ i) (a_sub (a_eq A M1 M2) σ) (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)))
    by (eapply wf_exp_eq_eq_sub; eauto).
  assert (HNs : wf_exp Δ (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)) (a_sub N σ)).
  { eapply conv; [eapply wf_exp_sub; eauto|eapply wf_eq; eauto with syn|exact EEq]. }
  destruct (geq_pieces _ _ _ _ _ _ _ _ Hσ HA HM1s HM2s HNs) as (Hs1 & E1 & HX2 & E2 & HX3).
  assert (Hc1 : wf_ctx (A :: Γ)) by eauto with syn.
  assert (HA1 : wf_exp (A :: Γ) (a_typ i) (a_sub A a_weaken)) by eauto with syn.
  pose proof (geq_genv_ext0 _ _ _ _ _ _ _ _ _ _ _ _ _ Hg HA Ea HpA HPA HE1) as G1.
  assert (HAws : wf_exp Δ (a_typ i) (a_sub (a_sub A a_weaken) (a_extend σ (a_sub M1 σ)))) by eauto with syn.
  assert (HP2 : PA i Δ (a_sub (a_sub A a_weaken) (a_extend σ (a_sub M1 σ)))).
  { eapply pc_P_resp; [exact HpA|exact HPA|exact HAws|apply eq_sym; exact E1]. }
  assert (HE2' : ElA Δ (a_sub (a_sub A a_weaken) (a_extend σ (a_sub M1 σ))) (a_sub M2 σ) m2).
  { eapply pc_El_resp_typ; [exact HpA|exact HE2|exact HAws|apply eq_sym; exact E1]. }
  pose proof (geq_genv_ext0 _ _ _ _ _ _ _ _ _ _ _ _ _ G1 HA1 (eval_wk _ _ _ Ea) HpA HP2 HE2') as G2.
  assert (Hm1 : RA m1 m1) by (eapply pc_El_R; eauto).
  assert (Hm2 : RA m2 m2) by (eapply pc_El_R; eauto).
  pose proof (eqg_mk_eq _ _ _ _ _ _ _ _ _ _ HpA Hm1 Hm2) as Peq.
  set (kk := max i kN).
  assert (HM : wf_exp (a_sub A a_weaken :: A :: Γ) (a_typ kk) (EqM A)) by (eapply lift_exp; [eapply eq_motive_typ; eauto|lia]).
  assert (Hs2 : wf_sub Δ (a_sub A a_weaken :: A :: Γ) (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ))) by eauto with syn.
  assert (HT3 : wf_exp Δ (a_typ kk) (a_sub (EqM A) (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)))) by eauto with syn.
  assert (ET3 : wf_exp_eq Δ (a_typ kk) (a_sub (a_eq A M1 M2) σ) (a_sub (EqM A) (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)))).
  { eapply lift_exp_eq; [eapply eq_trans; [exact EEq|apply eq_sym; exact E2]|lia]. }
  assert (HP3 : eq_P PA a m1 m2 kk Δ (a_sub (EqM A) (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)))).
  { eapply pc_P_resp; [exact Peq|eapply pc_P_cumu_le; [exact Peq|exact HPN|lia]|exact HT3|exact ET3]. }
  assert (HE3 : eq_El (per_eq RA m1 m2) PA ElA a m1 m2 Δ (a_sub (EqM A) (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ))) (a_sub N σ) n).
  { eapply pc_El_resp_typ; [exact Peq|exact HEN|exact HT3|exact ET3]. }
  assert (Ea3 : eval_exp (EqM A) (extend_env (extend_env ρ m1) m2) (d_eq a m1 m2)).
  { econstructor; [eapply eval_exp_sub; [econstructor; constructor|exact Ea]|constructor|constructor]. }
  pose proof (geq_genv_ext0 _ _ _ _ _ _ _ _ _ _ _ _ _ G2 HM Ea3 Peq HP3 HE3) as G3.
  destruct GB as [_ GB']. destruct (GB' _ _ _ G3) as (R & P & El & b & Eb & Hpb & HPb).
  exists R, P, El, b. split; auto. split; auto.
  assert (Hext : wf_sub Γ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend a_id M1) M2) N)).
  { pose proof (eqrec_ext_typ Γ Γ a_id A M1 M2 N i (wf_sub_id _ Hc) HA) as HH. eapply HH.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; [exact HN|eapply wf_eq; eauto with syn; eapply conv; eauto with syn; apply eq_sym, typ_id_sub; auto|].
      eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; auto. }
  eapply pc_P_resp; [exact Hpb|exact HPb|eapply typ_sub; [exact Hσ|eapply typ_sub; eauto]|].
  apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; eauto|].
  eapply typ_eq_sub2; [eauto with syn|eapply geq_F1; eauto|exact HB].
Qed.


Lemma geq_br_typ : forall Δ δ, wf_sub Δ Γ δ ->
  wf_sub (eq_motive_ctx (a_sub A δ) Δ) (eq_motive_ctx A Γ) (Syntax.q (Syntax.q (Syntax.q δ))) ->
  wf_exp_eq (a_sub A δ :: Δ) (a_typ j) (a_sub Bbr (Syntax.q δ))
    (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))) /\
  wf_exp (a_sub A δ :: Δ)
    (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0))))
    (a_sub BR (Syntax.q δ)).
Proof.
  intros Δ δ Hδ Hq3.
  assert (Hq : wf_sub (a_sub A δ :: Δ) (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
  assert (HAd : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  destruct (geq_rho0 _ _ _ HA) as (_ & _ & Hρ0).
  destruct (geq_rho0 _ _ _ HAd) as (_ & _ & Hρ0').
  assert (E : wf_exp_eq (a_sub A δ :: Δ) (a_typ j) (a_sub Bbr (Syntax.q δ))
    (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0))))).
  { eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hq|exact Hρ0|exact HB]|].
    eapply eq_trans; [eapply typ_eq_sub2; [eauto with syn|eapply geq_F4; eauto|exact HB]|].
    apply eq_sym. eapply typ_sub_eq_compose; [exact Hρ0'|exact Hq3|exact HB]. }
  split; auto.
  eapply conv; [eapply wf_exp_sub; [exact Hq|exact HBR]| |exact E].
  eapply typ_sub; [exact Hρ0'|eapply typ_sub; [exact Hq3|exact HB]].
Qed.

Lemma geq_refl_case : forall Δ σ ρ a m1 m2 n0 RA PA ElA R P El b k A0 X1 X2 N0,
  genv Γ Δ σ ρ -> eval_exp A ρ a -> per i RA PA ElA a a -> PA i Δ (a_sub A σ) ->
  ElA Δ (a_sub A σ) (a_sub M1 σ) m1 -> ElA Δ (a_sub A σ) (a_sub M2 σ) m2 ->
  per_eq RA m1 m2 (d_refl n0) (d_refl n0) ->
  eq_body PA a m1 m2 k Δ (a_sub (a_eq A M1 M2) σ) A0 X1 X2 ->
  wf_exp_eq Δ (a_sub (a_eq A M1 M2) σ) (a_sub N σ) (a_refl A0 N0) ->
  wf_exp_eq Δ A0 N0 X1 -> wf_exp_eq Δ A0 N0 X2 -> ElA Δ A0 N0 n0 ->
  eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) (d_refl n0)) b -> per j R P El b b -> P j Δ (a_sub Gt σ) ->
  exists r, eval_eqrec a B BR m1 m2 (d_refl n0) ρ r /\ El Δ (a_sub Gt σ) (a_sub Er σ) r.
Proof.
  intros * Hg Ea HpA HPA HE1 HE2 Hrefl Hbody HNe HN1 HN2 HEN0 Eb Hpb HPb.
  destruct Hbody as (HT & HTe & HPA0 & HX1 & HX2 & Hr1 & Hr2).
  assert (Hσ : wf_sub Δ Γ σ) by eauto with syn.
  assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HcΓ : wf_ctx Γ) by eauto with syn.
  assert (HAs : wf_exp Δ (a_typ i) (a_sub A σ)) by eauto with syn.
  assert (HA0 : wf_exp Δ (a_typ k) A0) by (eapply (pc_P_typ _ _ _ _ _ _ _ HpA); exact HPA0).
  set (kk := max k i).
  assert (EA0 : wf_exp_eq Δ (a_typ kk) A0 (a_sub A σ)) by (exact (glu_eq_typ _ _ _ _ _ _ _ _ _ _ _ HpA HPA0 HPA)).
  assert (HA0k : wf_exp Δ (a_typ kk) A0) by (eapply lift_exp; eauto; lia).
  assert (HAsk : wf_exp Δ (a_typ kk) (a_sub A σ)) by (eapply lift_exp; eauto; lia).
  assert (HN0 : wf_exp Δ A0 N0) by (eapply (pc_El_typ _ _ _ _ _ _ _ HpA); exact HEN0).
  assert (HM1s : wf_exp Δ (a_sub A σ) (a_sub M1 σ)) by (eapply wf_exp_sub; eauto).
  assert (HM2s : wf_exp Δ (a_sub A σ) (a_sub M2 σ)) by (eapply wf_exp_sub; eauto).
  (* N0 ≈ M1[σ], N0 ≈ M2[σ] *)
  assert (EN1 : wf_exp_eq Δ (a_sub A σ) N0 (a_sub M1 σ)).
  { eapply conv_eq; [|exact HAsk|exact EA0].
    eapply eq_trans; [exact HN1|]. eapply geq_rb_same; [exact Hr1|eapply geq_rb; [exact HpA|exact HE1]|exact HX1|exact HM1s|exact HA0k|exact HAsk|exact EA0]. }
  assert (EN2 : wf_exp_eq Δ (a_sub A σ) N0 (a_sub M2 σ)).
  { eapply conv_eq; [|exact HAsk|exact EA0].
    eapply eq_trans; [exact HN2|]. eapply geq_rb_same; [exact Hr2|eapply geq_rb; [exact HpA|exact HE2]|exact HX2|exact HM2s|exact HA0k|exact HAsk|exact EA0]. }
  assert (HN0s : wf_exp Δ (a_sub A σ) N0) by (eapply conv; [exact HN0|exact HAsk|exact EA0]).
  assert (HEN0' : ElA Δ (a_sub A σ) N0 n0) by (eapply pc_El_resp_typ; [exact HpA|exact HEN0|exact HAsk|exact EA0]).
  (* branch glue *)
  pose proof (geq_genv_ext0 _ _ _ _ _ _ _ _ _ _ _ _ _ Hg HA Ea HpA HPA HEN0') as G1.
  destruct (TBR _ _ _ G1) as (iR & RR & PR & ElR & bbr & br & Ebbr & HpR & Ebr & HER).
  destruct GBR as [HBbr GBR']. destruct (GBR' _ _ _ G1) as (RR' & PR' & ElR' & bbr' & Ebbr' & HpR' & HPR'). dir_det.
  assert (Ebbr2 : eval_exp B (extend_env (extend_env (extend_env ρ n0) n0) (d_refl n0)) bbr).
  { apply eqg_eval_sub_inv in Ebbr as (ρ1 & Hs1 & Eb1).
    pose proof (eqg_eval_brsub A ρ n0) as Hs2. dir_det. exact Eb1. }
  (* semantic relation between the two motive instances *)
  destruct per_ft2 as (_ & _ & Hft & _).
  destruct (Hft _ _ _ HA) as (_ & _ & HAsem). destruct (Hft _ _ _ HB) as (_ & _ & HBsem).
  pose proof (genv_env_rel _ _ _ _ Hg) as Henv.
  inversion Hrefl as [n n' Hm1n Hm2n Hnn| ]; subst.
  destruct (eqg_motive_typ Γ A B B i j ρ ρ i RA PA ElA a a m1 n0 m2 n0 (d_refl n0) (d_refl n0) HAsem HBsem Henv Ea HpA Hm1n Hm2n Hrefl)
    as (R1 & P1 & El1 & b1 & b2 & Eb1 & Eb2 & Hp12). dir_det.
  destruct (per_real _ _ _ _ _ _ Hp12) as (Htop & _ & _).
  assert (EG : wf_exp_eq Δ (a_typ (max j kBR)) (a_sub Gt σ) (a_sub Bbr (a_extend σ N0)))
    by (eapply glu_eq_typ_gen; [exact Hpb|exact HpR'|exact Htop|exact HPb|exact HPR']).
  destruct (per_left_det _ _ _ _ _ _ _ _ _ _ _ Hpb Hp12) as (_ & _ & EE1).
  destruct (per_right_det _ _ _ _ _ _ _ _ _ _ _ Hp12 HpR) as (_ & _ & EE2).
  assert (HEl : El Δ (a_sub Bbr (a_extend σ N0)) (a_sub BR (a_extend σ N0)) br) by (apply EE1, EE2; exact HER).
  exists br. split; [constructor; exact Ebr|].
  (* syntactic part *)
  set (kG := max j kBR).
  assert (Hext : wf_sub Γ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend a_id M1) M2) N)).
  { pose proof (eqrec_ext_typ Γ Γ a_id A M1 M2 N i (wf_sub_id _ HcΓ) HA) as HH. eapply HH.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; [exact HN|eapply wf_eq; eauto with syn; eapply conv; eauto with syn; apply eq_sym, typ_id_sub; auto|].
      eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; auto. }
  assert (HGs : wf_exp Δ (a_typ j) (a_sub Gt σ)) by (eapply typ_sub; [exact Hσ|eapply typ_sub; eauto]).
  assert (HGk : wf_exp Δ (a_typ kG) (a_sub Gt σ)) by (eapply lift_exp; eauto; lia).
  assert (HEr : wf_exp Δ (a_sub Gt σ) (a_sub Er σ)) by (eapply wf_exp_sub; [exact Hσ|eapply wf_eqrec; eauto]).
  eapply pc_El_resp_exp; [exact Hpb|eapply pc_El_resp_typ; [exact Hpb|exact HEl|exact HGk|apply eq_sym; exact EG]|exact HEr|].
  apply eq_sym.
  (* types *)
  assert (EEq : wf_exp_eq Δ (a_typ i) (a_sub (a_eq A M1 M2) σ) (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)))
    by (eapply wf_exp_eq_eq_sub; eauto).
  assert (HNs : wf_exp Δ (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)) (a_sub N σ)).
  { eapply conv with (i := i); [eapply wf_exp_sub; eauto|eapply wf_eq; eauto with syn|exact EEq]. }
  destruct (geq_pieces _ _ _ _ _ _ _ _ Hσ HA HM1s HM2s HNs) as (Hs1 & E1 & HX2' & E2 & HX3').
  assert (Hs3 : wf_sub Δ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ)))
    by (eapply geq_m_typ; eauto).
  assert (ETs : wf_exp_eq Δ (a_typ j) (a_sub B (a_extend (a_extend (a_extend σ (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ))) (a_sub Gt σ)).
  { apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; eauto|].
    eapply typ_eq_sub2; [eauto with syn|eapply geq_F1; eauto|exact HB]. }
  destruct (geq_genv_motive _ _ _ _ _ _ _ _ _ _ _ Hg HA Ea HpA HPA) as (_ & Gm).
  pose proof (genv_sub _ _ _ _ Gm) as Hq3.
  destruct (geq_br_typ _ _ Hσ Hq3) as (EBR & HBRq).
  assert (HBq : wf_exp (eq_motive_ctx (a_sub A σ) Δ) (a_typ j) (a_sub B (Syntax.q (Syntax.q (Syntax.q σ))))) by (eapply typ_sub; eauto).
  assert (HIdX : forall X1 X2 X3, wf_exp Δ (a_sub A σ) X1 -> wf_exp Δ (a_sub A σ) X2 -> wf_exp Δ (a_eq (a_sub A σ) X1 X2) X3 ->
    wf_exp_eq Δ (a_typ j) (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q σ)))) (a_extend (a_extend (a_extend a_id X1) X2) X3))
      (a_sub B (a_extend (a_extend (a_extend σ X1) X2) X3))).
  { intros Y1 Y2 Y3 HY1 HY2 HY3.
    assert (HAs1 : wf_exp Δ (a_sub (a_sub A σ) a_id) Y1) by (eapply conv; eauto with syn; apply eq_sym, typ_id_sub; eauto).
    assert (HAs2 : wf_exp Δ (a_sub (a_sub A σ) a_id) Y2) by (eapply conv; eauto with syn; apply eq_sym, typ_id_sub; eauto).
    assert (HAs3 : wf_exp Δ (a_eq (a_sub (a_sub A σ) a_id) Y1 Y2) Y3).
    { eapply conv; [exact HY3|eapply wf_eq; eauto with syn|]. eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; eauto. }
    pose proof (eqrec_ext_typ Δ Δ a_id (a_sub A σ) Y1 Y2 Y3 i (wf_sub_id _ Hc) HAs HAs1 HAs2 HAs3) as Hid3.
    eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hid3|exact Hq3|exact HB]|].
    eapply typ_eq_sub2; [eauto with syn|eapply geq_F2; eauto|exact HB]. }
  assert (HNr : wf_exp_eq Δ (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)) (a_sub N σ) (a_refl (a_sub A σ) N0)).
  { assert (HEqs : wf_exp Δ (a_typ kk) (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ))) by (eapply wf_eq; eauto).
    eapply eq_trans; [eapply conv_eq with (i := i); [exact HNe|eapply wf_eq; eauto|exact EEq]|].
    eapply conv_eq with (i := kk); [eapply wf_exp_eq_refl_cong; [exact EA0|apply exp_eq_refl; exact HN0]|exact HEqs|].
    eapply wf_exp_eq_eq_cong; [exact EA0| |].
    - eapply conv_eq; [exact EN1|exact HA0k|apply eq_sym; exact EA0].
    - eapply conv_eq; [exact EN2|exact HA0k|apply eq_sym; exact EA0]. }
  assert (Hrefl0 : wf_exp Δ (a_eq (a_sub A σ) N0 N0) (a_refl (a_sub A σ) N0)) by (eapply wf_refl; eauto).
  assert (ET3 : wf_exp_eq Δ (a_typ j)
     (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q σ)))) (a_extend (a_extend (a_extend a_id N0) N0) (a_refl (a_sub A σ) N0)))
     (a_sub Gt σ)).
  { eapply eq_trans; [eapply HIdX; eauto|]. eapply eq_trans; [|exact ETs].
    destruct (geq_pieces _ _ _ _ _ _ _ _ Hσ HA HN0s HN0s Hrefl0) as (Hs1' & E1' & HX2'' & E2' & HX3'').
    eapply typ_eq_sub2; [eapply geq_m_typ; eauto|eapply geq_m_cong; [| exact HA| |]|exact HB].
    - eapply wf_sub_eq_extend_cong; [apply sub_eq_refl; exact Hσ|exact HA|exact EN1].
    - eapply conv_eq; [exact EN2|eauto with syn|apply eq_sym; exact E1'].
    - eapply conv_eq with (i := i); [|eapply typ_sub with (Γ := a_sub A a_weaken :: A :: Γ); [eapply ext_typ; eauto with syn|eapply eq_motive_typ; eauto]|apply eq_sym; exact E2'].
      assert (Eqq : wf_exp_eq Δ (a_typ i) (a_eq (a_sub A σ) (a_sub M1 σ) (a_sub M2 σ)) (a_eq (a_sub A σ) N0 N0)).
      { eapply wf_exp_eq_eq_cong; [apply exp_eq_refl; exact HAs|apply eq_sym; exact EN1|apply eq_sym; exact EN2]. }
      eapply conv_eq with (i := i); [|eapply wf_eq; [exact HAs|exact HN0s|exact HN0s]|exact Eqq].
      apply eq_sym. exact HNr. }
  assert (ET2 : wf_exp_eq Δ (a_typ j)
     (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q σ)))) (a_extend (a_extend (a_extend a_id (a_sub M1 σ)) (a_sub M2 σ)) (a_sub N σ)))
     (a_sub Gt σ)).
  { eapply eq_trans; [eapply HIdX; eauto|exact ETs]. }
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_eqrec_sub; eauto|exact HGs|exact ETs]|].
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_eqrec_cong|exact HGs|exact ET2]|].
  { exact HAs. } { exact HM1s. } { exact HM2s. } { apply exp_eq_refl; exact HAs. }
  { apply eq_sym; exact EN1. } { apply eq_sym; exact EN2. } { apply exp_eq_refl; exact HBq. }
  { apply exp_eq_refl; exact HBRq. } { exact HNr. }
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_eqrec_beta; [exact HAs|exact HN0s|exact HBq|exact HBRq]|exact HGs|exact ET3]|].
  assert (Hid0 : wf_sub Δ (a_sub A σ :: Δ) (a_extend a_id N0)) by (eapply id_ext_typ; eauto).
  assert (Hq : wf_sub (a_sub A σ :: Δ) (A :: Γ) (Syntax.q σ)) by (eapply q_typ; eauto).
  destruct (geq_rho0 _ _ _ HA) as (_ & _ & Hρ0).
  assert (HBbrj : wf_exp (A :: Γ) (a_typ j) Bbr) by (eapply typ_sub; eauto).
  assert (Eqi : wf_sub_eq Δ (A :: Γ) (a_compose (Syntax.q σ) (a_extend a_id N0)) (a_extend σ N0)) by (eapply q_id_ext; eauto).
  assert (ETb : wf_exp_eq Δ (a_typ kG) (a_sub Bbr (a_compose (Syntax.q σ) (a_extend a_id N0))) (a_sub Gt σ)).
  { eapply eq_trans; [eapply lift_exp_eq; [eapply typ_eq_sub2; [eauto with syn|exact Eqi|exact HBbrj]|lia]|].
    apply eq_sym; exact EG. }
  eapply conv_eq; [|exact HGk|exact ETb].
  eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_compose; [exact Hid0|exact Hq|exact HBR]|].
  eapply wf_exp_eq_sub_cong; [apply exp_eq_refl; exact HBR|exact Eqi].
Qed.


Lemma geq_ETs : forall Δ δ, wf_sub Δ Γ δ ->
  wf_exp_eq Δ (a_typ j) (a_sub B (a_extend (a_extend (a_extend δ (a_sub M1 δ)) (a_sub M2 δ)) (a_sub N δ))) (a_sub Gt δ).
Proof.
  intros Δ δ Hσ. assert (HcΓ : wf_ctx Γ) by eauto with syn.
  assert (Hext : wf_sub Γ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend a_id M1) M2) N)).
  { pose proof (eqrec_ext_typ Γ Γ a_id A M1 M2 N i (wf_sub_id _ HcΓ) HA) as HH. eapply HH.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; [exact HN|eapply wf_eq; eauto with syn; eapply conv; eauto with syn; apply eq_sym, typ_id_sub; auto|].
      eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; auto. }
  apply eq_sym. eapply eq_trans; [eapply typ_sub_eq_compose; eauto|].
  eapply typ_eq_sub2; [eauto with syn|eapply geq_F1; eauto|exact HB].
Qed.

Lemma geq_HIdX : forall Δ δ X1 X2 X3, wf_sub Δ Γ δ ->
  wf_sub (eq_motive_ctx (a_sub A δ) Δ) (eq_motive_ctx A Γ) (Syntax.q (Syntax.q (Syntax.q δ))) ->
  wf_exp Δ (a_sub A δ) X1 -> wf_exp Δ (a_sub A δ) X2 -> wf_exp Δ (a_eq (a_sub A δ) X1 X2) X3 ->
  wf_exp_eq Δ (a_typ j) (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend (a_extend a_id X1) X2) X3))
    (a_sub B (a_extend (a_extend (a_extend δ X1) X2) X3)).
Proof.
  intros Δ δ Y1 Y2 Y3 Hσ Hq3 HY1 HY2 HY3.
  assert (Hc : wf_ctx Δ) by eauto with syn.
  assert (HAs : wf_exp Δ (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (HAs1 : wf_exp Δ (a_sub (a_sub A δ) a_id) Y1) by (eapply conv; eauto with syn; apply eq_sym, typ_id_sub; eauto).
  assert (HAs2 : wf_exp Δ (a_sub (a_sub A δ) a_id) Y2) by (eapply conv; eauto with syn; apply eq_sym, typ_id_sub; eauto).
  assert (HAs3 : wf_exp Δ (a_eq (a_sub (a_sub A δ) a_id) Y1 Y2) Y3).
  { eapply conv; [exact HY3|eapply wf_eq; eauto with syn|]. eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; eauto. }
  pose proof (eqrec_ext_typ Δ Δ a_id (a_sub A δ) Y1 Y2 Y3 i (wf_sub_id _ Hc) HAs HAs1 HAs2 HAs3) as Hid3.
  eapply eq_trans; [eapply typ_sub_eq_compose; [exact Hid3|exact Hq3|exact HB]|].
  eapply typ_eq_sub2; [eauto with syn|eapply geq_F2; eauto|exact HB].
Qed.

Lemma geq_neut_case : forall Δ σ ρ a m1 m2 bN c RA PA ElA R P El b,
  genv Γ Δ σ ρ -> eval_exp A ρ a -> per i RA PA ElA a a -> PA i Δ (a_sub A σ) ->
  ElA Δ (a_sub A σ) (a_sub M1 σ) m1 -> ElA Δ (a_sub A σ) (a_sub M2 σ) m2 ->
  per_eq RA m1 m2 (d_neut bN c) (d_neut bN c) -> glu_ne Δ (a_sub (a_eq A M1 M2) σ) (a_sub N σ) c ->
  eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) (d_neut bN c)) b -> per j R P El b b -> P j Δ (a_sub Gt σ) ->
  El Δ (a_sub Gt σ) (a_sub Er σ) (d_neut b (d_eqrec ρ a B BR m1 m2 c)).
Proof.
  intros * Hg Ea HpA HPA HE1 HE2 Hne Hgn Eb Hpb HPb.
  assert (Hσ : wf_sub Δ Γ σ) by eauto with syn.
  assert (Hm1 : RA m1 m1) by (eapply pc_El_R; [exact HpA|exact HE1]).
  assert (Hm2 : RA m2 m2) by (eapply pc_El_R; [exact HpA|exact HE2]).
  destruct per_ft2 as (_ & _ & Hft & _).
  destruct (Hft _ _ _ HA) as (_ & _ & HAsem). destruct (Hft _ _ _ HB) as (_ & _ & HBsem).
  destruct (Hft _ _ _ HBR) as (_ & _ & HBRsem).
  pose proof (genv_env_rel _ _ _ _ Hg) as Henv.
  assert (Hbot : per_bot c c) by (inversion Hne; subst; auto).
  assert (Hcb : per_bot (d_eqrec ρ a B BR m1 m2 c) (d_eqrec ρ a B BR m1 m2 c)).
  { eapply geq_per_bot; [exact HpA|exact Hm1|exact Hm2| | |exact Hbot].
    - intros x x' y y' e e' Hx Hy He. exact (eqg_motive_typ Γ A B B i j ρ ρ i RA PA ElA a a x x' y y' e e' HAsem HBsem Henv Ea HpA Hx Hy He).
    - intros x x' Hx. exact (eqg_branch Γ A B BR BR i ρ ρ i RA PA ElA a a x x' HAsem HBRsem Henv Ea HpA Hx). }
  destruct (per_glu_real _ _ _ _ _ _ Hpb) as (_ & _ & Hreal).
  assert (HcΓ : wf_ctx Γ) by eauto with syn.
  assert (Hext : wf_sub Γ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend a_id M1) M2) N)).
  { pose proof (eqrec_ext_typ Γ Γ a_id A M1 M2 N i (wf_sub_id _ HcΓ) HA) as HH. eapply HH.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; [exact HN|eapply wf_eq; eauto with syn; eapply conv; eauto with syn; apply eq_sym, typ_id_sub; auto|].
      eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; auto. }
  assert (HGt : wf_exp Γ (a_typ j) Gt) by (eapply typ_sub; eauto).
  assert (HEr0 : wf_exp Γ Gt Er) by (eapply wf_eqrec; eauto).
  eapply Hreal; [exact HPb|eapply wf_exp_sub; eauto|exact Hcb|].
  intros Δ' τ Hw.
  assert (Hτ : wf_sub Δ' Δ τ) by eauto with syn.
  assert (Hc' : wf_ctx Δ') by eauto with syn.
  set (δ := a_compose σ τ).
  assert (Hδ : wf_sub Δ' Γ δ) by (unfold δ; eauto with syn).
  pose proof (genv_mono _ _ _ _ Hg _ _ Hw) as Hg'. fold δ in Hg'.
  destruct (per_glu_real _ _ _ _ _ _ HpA) as (HrA & HrB & _).
  destruct (HrA _ _ _ HPA _ _ Hw) as (VA & RVA & EVA).
  destruct (HrB _ _ _ _ HE1 _ _ Hw) as (W1 & RW1 & EW1).
  destruct (HrB _ _ _ _ HE2 _ _ Hw) as (W2 & RW2 & EW2).
  destruct (Hgn _ _ Hw) as (VN & RVN & EVN).
  destruct (per_mono _ _ _ _ _ _ HpA) as [HPm _].
  assert (HAδ : wf_exp Δ' (a_typ i) (a_sub A δ)) by eauto with syn.
  assert (EAδ : wf_exp_eq Δ' (a_typ i) (a_sub (a_sub A σ) τ) (a_sub A δ)) by (eapply typ_sub_eq_compose; eauto).
  assert (HPAδ : PA i Δ' (a_sub A δ)) by (eapply pc_P_resp; [exact HpA|eapply HPm; eauto|exact HAδ|exact EAδ]).
  destruct (geq_genv_motive _ _ _ _ _ _ _ _ _ _ _ Hg' HA Ea HpA HPAδ) as (G1 & G3).
  destruct GB as [_ GB']. destruct (GB' _ _ _ G3) as (R3 & P3 & El3 & b3 & Eb3 & Hp3 & HP3).
  assert (Hc3 : wf_ctx (eq_motive_ctx (a_sub A δ) Δ')) by (eapply sub_ctx1; eapply genv_sub; exact G3).
  destruct (per_glu_real _ _ _ _ _ _ Hp3) as (HrB3 & _ & _).
  destruct (HrB3 _ _ _ HP3 _ _ (wk_refl _ Hc3)) as (VB & RVB & EVB).
  destruct (TBR _ _ _ G1) as (iR & RR & PR & ElR & bbr & br & Ebbr & HpR & Ebr & HER).
  assert (Ebbr2 : eval_exp B (extend_env (extend_env (extend_env ρ (d_neut a (d_var (length Δ')))) (d_neut a (d_var (length Δ'))))
                     (d_refl (d_neut a (d_var (length Δ'))))) bbr).
  { apply eqg_eval_sub_inv in Ebbr as (ρ1 & Hs1 & Eb1).
    pose proof (eqg_eval_brsub A ρ (d_neut a (d_var (length Δ')))) as Hs2. dir_det. exact Eb1. }
  assert (Hc1 : wf_ctx (a_sub A δ :: Δ')) by (eapply sub_ctx1; eapply genv_sub; exact G1).
  destruct (per_glu_real _ _ _ _ _ _ HpR) as (_ & HrBR & _).
  destruct (HrBR _ _ _ _ HER _ _ (wk_refl _ Hc1)) as (VBR & RVBR & EVBR).
  unfold eq_motive_ctx in RVB. simpl length in RVB, RVBR.
  exists (ne_eqrec VA VB VBR W1 W2 VN). split; [econstructor; eassumption|].
  simpl ne_to_exp.
  (* the equation *)
  assert (HGs : wf_exp Δ' (a_typ j) (a_sub (a_sub Gt σ) τ)) by eauto with syn.
  assert (EGδ : wf_exp_eq Δ' (a_typ j) (a_sub Gt δ) (a_sub (a_sub Gt σ) τ)) by (apply eq_sym; eapply typ_sub_eq_compose; eauto).
  pose proof (genv_sub _ _ _ _ G3) as Hq3.
  destruct (geq_br_typ _ _ Hδ Hq3) as (EBR & HBRq).
  assert (HBq : wf_exp (eq_motive_ctx (a_sub A δ) Δ') (a_typ j) (a_sub B (Syntax.q (Syntax.q (Syntax.q δ))))) by (eapply typ_sub; eauto).
  assert (HM1δ : wf_exp Δ' (a_sub A δ) (a_sub M1 δ)) by (eapply wf_exp_sub; eauto).
  assert (HM2δ : wf_exp Δ' (a_sub A δ) (a_sub M2 δ)) by (eapply wf_exp_sub; eauto).
  assert (HEqA : wf_exp Γ (a_typ i) (a_eq A M1 M2)) by (eapply wf_eq; eauto).
  assert (EEqδ : wf_exp_eq Δ' (a_typ i) (a_sub (a_eq A M1 M2) δ) (a_eq (a_sub A δ) (a_sub M1 δ) (a_sub M2 δ)))
    by (eapply wf_exp_eq_eq_sub; eauto).
  assert (HEqδ : wf_exp Δ' (a_typ i) (a_eq (a_sub A δ) (a_sub M1 δ) (a_sub M2 δ))) by (eapply wf_eq; eauto).
  assert (HNδ : wf_exp Δ' (a_eq (a_sub A δ) (a_sub M1 δ) (a_sub M2 δ)) (a_sub N δ)).
  { eapply conv with (i := i); [eapply wf_exp_sub; eauto|exact HEqδ|exact EEqδ]. }
  assert (ET2 : wf_exp_eq Δ' (a_typ j)
     (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend (a_extend a_id (a_sub M1 δ)) (a_sub M2 δ)) (a_sub N δ)))
     (a_sub (a_sub Gt σ) τ)).
  { eapply eq_trans; [eapply geq_HIdX; eauto|]. eapply eq_trans; [eapply geq_ETs; eauto|exact EGδ]. }
  assert (ETs : wf_exp_eq Δ' (a_typ j) (a_sub B (a_extend (a_extend (a_extend δ (a_sub M1 δ)) (a_sub M2 δ)) (a_sub N δ))) (a_sub (a_sub Gt σ) τ)).
  { eapply eq_trans; [eapply geq_ETs; eauto|exact EGδ]. }
  eapply eq_trans; [eapply exp_sub_eq_compose; [exact Hτ|exact Hσ|exact HGt|exact HEr0]|].
  eapply eq_trans; [eapply conv_eq; [eapply wf_exp_eq_eqrec_sub; eauto|exact HGs|exact ETs]|].
  eapply conv_eq; [eapply wf_exp_eq_eqrec_cong|exact HGs|exact ET2].
  - exact HAδ.
  - exact HM1δ.
  - exact HM2δ.
  - eapply eq_trans; [apply eq_sym; exact EAδ|exact EVA].
  - eapply conv_eq with (i := i); [|exact HAδ|exact EAδ].
    eapply eq_trans; [apply eq_sym; eapply exp_sub_eq_compose; [exact Hτ|exact Hσ|exact HA|exact HM1]|exact EW1].
  - eapply conv_eq with (i := i); [|exact HAδ|exact EAδ].
    eapply eq_trans; [apply eq_sym; eapply exp_sub_eq_compose; [exact Hτ|exact Hσ|exact HA|exact HM2]|exact EW2].
  - eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_id; exact HBq|exact EVB].
  - assert (Hq : wf_sub (a_sub A δ :: Δ') (A :: Γ) (Syntax.q δ)) by (eapply q_typ; eauto).
    destruct (geq_rho0 _ _ _ HA) as (_ & _ & Hρ0).
    destruct (geq_rho0 _ _ _ HAδ) as (_ & _ & Hρ0').
    assert (HBbrj : wf_exp (A :: Γ) (a_typ j) Bbr) by (eapply typ_sub; eauto).
    assert (HBbrq : wf_exp (a_sub A δ :: Δ') (a_typ j) (a_sub Bbr (Syntax.q δ))) by (eapply typ_sub; eauto).
    assert (HT' : wf_exp (a_sub A δ :: Δ') (a_typ j)
      (a_sub (a_sub B (Syntax.q (Syntax.q (Syntax.q δ)))) (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub (a_sub A δ) a_weaken) (a_var 0)))))
      by (eapply typ_sub; [exact Hρ0'|exact HBq]).
    assert (HBRq0 : wf_exp (a_sub A δ :: Δ') (a_sub Bbr (Syntax.q δ)) (a_sub BR (Syntax.q δ))) by (eapply wf_exp_sub; eauto).
    eapply conv_eq with (i := j); [|exact HT'|exact EBR].
    eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_id; exact HBRq0|].
    eapply conv_eq with (i := j); [exact EVBR|exact HBbrq|apply typ_id_sub; exact HBbrq].
  - eapply conv_eq with (i := i); [|exact HEqδ|eapply eq_trans; [exact (typ_sub_eq_compose _ _ _ _ _ _ _ Hτ Hσ HEqA)|exact EEqδ]].
    eapply eq_trans; [apply eq_sym; eapply exp_sub_eq_compose; [exact Hτ|exact Hσ|exact HEqA|exact HN]|exact EVN].
Qed.

End GEq.

Lemma glu_eqrec : forall Γ A M1 M2 B BR N i j,
  wf_exp Γ (a_typ i) A -> wf_exp Γ A M1 -> wf_exp Γ A M2 ->
  wf_exp (eq_motive_ctx A Γ) (a_typ j) B ->
  wf_exp (A :: Γ) (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) BR ->
  wf_exp Γ (a_eq A M1 M2) N ->
  glu_exp Γ A (a_typ i) -> glu_exp Γ M1 A -> glu_exp Γ M2 A ->
  glu_exp (eq_motive_ctx A Γ) B (a_typ j) ->
  glu_exp (A :: Γ) BR (a_sub B (a_extend (a_extend a_id (a_var 0)) (a_refl (a_sub A a_weaken) (a_var 0)))) ->
  glu_exp Γ N (a_eq A M1 M2) ->
  glu_exp Γ (a_eqrec A B BR M1 M2 N) (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)).
Proof.
  intros * HA HM1 HM2 HB HBR HN [_ TA] [_ TM1] [_ TM2] [_ TB] [[kBR GBR] TBR] [[kN GN] TN].
  pose proof (glu_typ_of_trm _ _ _ HA TA) as GA.
  pose proof (glu_typ_of_trm _ _ _ HB TB) as GB.
  assert (Hc : wf_ctx Γ) by eauto with syn.
  assert (Hext : wf_sub Γ (eq_motive_ctx A Γ) (a_extend (a_extend (a_extend a_id M1) M2) N)).
  { pose proof (eqrec_ext_typ Γ Γ a_id A M1 M2 N i (wf_sub_id _ Hc) HA) as HH. eapply HH.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; eauto with syn. apply eq_sym, typ_id_sub; auto.
    - eapply conv; [exact HN|eapply wf_eq; eauto with syn; eapply conv; eauto with syn; apply eq_sym, typ_id_sub; auto|].
      eapply wf_exp_eq_eq_cong; eauto with syn. apply eq_sym, typ_id_sub; auto. }
  assert (HGt : wf_exp Γ (a_typ j) (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N))) by (eapply typ_sub; eauto).
  assert (Hmain : forall Δ σ ρ, genv Γ Δ σ ρ -> exists a m1 m2 n RA PA ElA R P El b,
    eval_exp A ρ a /\ per i RA PA ElA a a /\ PA i Δ (a_sub A σ) /\
    eval_exp M1 ρ m1 /\ ElA Δ (a_sub A σ) (a_sub M1 σ) m1 /\ eval_exp M2 ρ m2 /\ ElA Δ (a_sub A σ) (a_sub M2 σ) m2 /\
    eval_exp N ρ n /\ eq_El (per_eq RA m1 m2) PA ElA a m1 m2 Δ (a_sub (a_eq A M1 M2) σ) (a_sub N σ) n /\
    eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) n) b /\ per j R P El b b /\
    P j Δ (a_sub (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) σ)).
  { intros Δ σ ρ Hg.
    destruct (geq_setup _ _ _ _ _ _ _ GA TM1 TM2 GN TN _ _ _ Hg)
      as (a & m1 & m2 & n & RA & PA & ElA & Ea & HpA & HPA & Em1 & HE1 & Em2 & HE2 & En & HPN & HEN).
    destruct (geq_typ_part _ _ _ _ _ _ _ _ _ HA HM1 HM2 HB HN GB _ _ _ _ _ _ _ _ _ _ Hg Ea HpA HPA HE1 HE2 HPN HEN)
      as (R & P & El & b & Eb & Hpb & HPb).
    exists a, m1, m2, n, RA, PA, ElA, R, P, El, b. repeat (split; [eassumption|]). assumption. }
  split.
  - exists j. split; [exact HGt|]. intros Δ σ ρ Hg.
    destruct (Hmain _ _ _ Hg) as (a & m1 & m2 & n & RA & PA & ElA & R & P & El & b & Ea & HpA & HPA & Em1 & HE1 & Em2 & HE2 & En & HEN & Eb & Hpb & HPb).
    exists R, P, El, b. split; [|split; auto].
    econstructor; [eapply eqg_eval_ext3; [constructor|eauto..]|exact Eb].
  - intros Δ σ ρ Hg.
    destruct (Hmain _ _ _ Hg) as (a & m1 & m2 & n & RA & PA & ElA & R & P & El & b & Ea & HpA & HPA & Em1 & HE1 & Em2 & HE2 & En & HEN & Eb & Hpb & HPb).
    assert (EGt : eval_exp (a_sub B (a_extend (a_extend (a_extend a_id M1) M2) N)) ρ b).
    { econstructor; [eapply eqg_eval_ext3; [constructor|eauto..]|exact Eb]. }
    destruct HEN as (HNs & Hnn & k & A0 & X1 & X2 & Hbody & [(n0 & N0 & -> & HNe & HN1 & HN2 & HEN0)|(bN & c & -> & Hgn)]).
    + destruct (geq_refl_case _ _ _ _ _ _ _ _ _ _ HA HM1 HM2 HB HBR HN GBR TBR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  Hg Ea HpA HPA HE1 HE2 Hnn Hbody HNe HN1 HN2 HEN0 Eb Hpb HPb) as (r & Er & HEr).
      exists j, R, P, El, b, r. split; [exact EGt|split; [exact Hpb|split; [|exact HEr]]].
      econstructor; eauto.
    + pose proof (geq_neut_case _ _ _ _ _ _ _ _ _ HA HM1 HM2 HB HBR HN GB TBR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Hg Ea HpA HPA HE1 HE2 Hnn Hgn Eb Hpb HPb) as HEr.
      exists j, R, P, El, b, (d_neut b (d_eqrec ρ a B BR m1 m2 c)). split; [exact EGt|split; [exact Hpb|split; [|exact HEr]]].
      econstructor; eauto. constructor. exact Eb.
Qed.

(* ===================== Final_body ===================== *)
Theorem glu_ft :
  (forall Γ, wf_ctx Γ -> ctx_glu Γ) /\
  (forall Γ Δ, wf_ctx_sub Γ Δ -> forall Δ0 σ ρ, genv Γ Δ0 σ ρ -> genv Δ Δ0 σ ρ) /\
  (forall Γ A M, wf_exp Γ A M -> glu_exp Γ M A) /\
  (forall Γ Δ σ, wf_sub Γ Δ σ -> glu_sub Γ σ Δ) /\
  (forall Γ A M M', wf_exp_eq Γ A M M' -> True) /\
  (forall Γ Δ σ σ', wf_sub_eq Γ Δ σ σ' -> True) /\
  (forall Γ A A', wf_subtyp Γ A A' -> True).
Proof.
  apply (syn_mut (fun Γ _ => ctx_glu Γ) (fun Γ Δ _ => forall Δ0 σ ρ, genv Γ Δ0 σ ρ -> genv Δ Δ0 σ ρ)
                 (fun Γ A M _ => glu_exp Γ M A) (fun Γ Δ σ _ => glu_sub Γ σ Δ)
                 (fun Γ A M M' _ => True) (fun Γ Δ σ σ' _ => True) (fun Γ A A' _ => True)); intros; auto.
  - simpl; auto.
  - eapply glu_case_ctx_extend; eauto.
  - eapply glu_case_ctx_sub_extend; eauto.
  - apply glu_case_typ; auto.
  - apply glu_case_nat; auto.
  - apply glu_case_zero; auto.
  - apply glu_case_succ; auto.
  - eapply glu_natrec; eauto.
  - eapply glu_case_pi; eauto.
  - eapply glu_case_fn; eauto.
  - eapply glu_case_app; eauto.
  - eapply glu_case_sigma; eauto.
  - eapply glu_case_pair; eauto.
  - eapply glu_case_fst; eauto.
  - eapply glu_case_snd; eauto.
  - eapply glu_case_vlookup; eauto.
  - eapply glu_case_eq; eauto.
  - eapply glu_case_refl; eauto.
  - eapply glu_eqrec; eauto.
  - eapply glu_case_exp_sub; eauto.
  - eapply glu_case_exp_subtyp; eauto.
  - apply glu_case_sub_id; auto.
  - apply glu_case_sub_weaken; auto.
  - eapply glu_case_sub_compose; eauto.
  - eapply glu_case_sub_extend; eauto.
  - eapply glu_case_sub_subtyp; eauto.
Qed.

Lemma id_eta : forall Γ A k, wf_exp Γ (a_typ k) A ->
  wf_sub_eq (A :: Γ) (A :: Γ) (a_extend (a_compose a_id a_weaken) (a_var 0)) a_id.
Proof.
  intros. assert (Hc : wf_ctx (A :: Γ)) by eauto with syn.
  assert (Hw : wf_sub (A :: Γ) Γ a_weaken) by eauto with syn.
  apply wf_sub_eq_sym. eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend; apply wf_sub_id; auto|].
  eapply wf_sub_eq_extend_cong; [|exact H|].
  - eapply wf_sub_eq_trans; [eapply wf_sub_eq_id_compose_left; eauto|].
    apply wf_sub_eq_sym, wf_sub_eq_id_compose_right; auto.
  - eapply conv_eq; [eapply wf_exp_eq_sub_id; eapply var0_typ; eauto|eapply typ_sub; [eapply wf_sub_compose; [apply wf_sub_id; auto|exact Hw]|exact H]|].
    apply eq_sym. eapply eq_trans; [eapply typ_sub_compose; [apply wf_sub_id; auto|exact Hw|exact H]|].
    apply typ_id_sub. eapply typ_sub; eauto.
Qed.

Lemma init_env_exists : forall Γ, wf_ctx Γ -> ctx_glu Γ -> exists ρ, initial_env Γ ρ /\ genv Γ Γ a_id ρ.
Proof.
  induction Γ as [|A Γ IH]; intros Hc Hg.
  - exists empty_env. split; [constructor|]. simpl. apply wf_sub_id; auto.
  - pose proof Hc as Hc'. apply wf_ctx_inv in Hc' as [HcΓ _]. simpl in Hg. destruct Hg as [HgΓ [k [HA GA]]].
    destruct (IH HcΓ HgΓ) as (ρ & Hi & Hgρ).
    destruct (GA _ _ _ Hgρ) as (R & P & El & a & Ea & Hp & HP).
    exists (extend_env ρ (d_neut a (d_var (length Γ)))). split; [econstructor; eauto|].
    assert (Hw : wk (A :: Γ) a_weaken Γ) by (eapply wk_p; eauto).
    destruct (per_mono _ _ _ _ _ _ Hp) as [HPm _].
    destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & _ & Hreal).
    assert (HP' : P k Γ A) by (eapply pc_P_resp; [exact Hp|exact HP|exact HA|apply typ_id_sub; auto]).
    assert (Hv : El (A :: Γ) (a_sub A a_weaken) (a_var 0) (d_neut a (d_var (length Γ)))).
    { eapply glu_var0; eauto. eapply pc_P_typ; eauto. }
    assert (Hv' : El (A :: Γ) (a_sub (a_sub A a_id) a_weaken) (a_var 0) (d_neut a (d_var (length Γ)))).
    { eapply pc_El_resp_typ; [exact Hp|exact Hv|eapply typ_sub; [eauto with syn|eapply typ_sub; [apply wf_sub_id; auto|exact HA]]|].
      eapply typ_eq_sub1; [eauto with syn|]. apply eq_sym, typ_id_sub; auto. }
    pose proof (genv_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hgρ Hw HA Ea Hp HP Hv') as Hg'.
    eapply genv_resp; [exact Hg'|apply wf_sub_id; auto|]. eapply id_eta; eauto.
Qed.

Theorem soundness : forall {Γ M A},
    {{ Γ ⊢ M : A }} ->
    exists W, nbe Γ M A W /\ {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros Γ M A H.
  assert (Hc : wf_ctx Γ) by eauto with syn.
  destruct glu_ft as (Hctx & _ & Hexp & _).
  destruct (init_env_exists _ Hc (Hctx _ Hc)) as (ρ & Hi & Hg).
  destruct (Hexp _ _ _ H) as [_ GM].
  destruct (GM _ _ _ Hg) as (i & R & P & El & a & m & Ea & Hp & Em & HE).
  destruct (per_glu_real _ _ _ _ _ _ Hp) as (_ & Hb & _).
  destruct (Hb _ _ _ _ HE _ _ (wk_refl _ Hc)) as (W & HW & HeW).
  exists W. split; [econstructor; eauto|].
  destruct (presup_exp _ _ _ H) as [j HA].
  assert (Hid : wf_sub Γ Γ a_id) by (apply wf_sub_id; auto).
  assert (HMid : wf_exp Γ (a_sub A a_id) (a_sub M a_id)) by (eapply wf_exp_sub; eauto).
  assert (E1 : wf_exp_eq Γ (a_typ j) (a_sub (a_sub A a_id) a_id) A).
  { eapply eq_trans; [apply typ_id_sub; eapply typ_sub; eauto|]. apply typ_id_sub; auto. }
  assert (E2 : wf_exp_eq Γ (a_typ j) (a_sub A a_id) A) by (apply typ_id_sub; auto).
  eapply eq_trans; [apply eq_sym; eapply wf_exp_eq_sub_id; exact H|].
  eapply eq_trans; [apply eq_sym; eapply conv_eq; [eapply wf_exp_eq_sub_id; exact HMid|exact HA|exact E2]|].
  eapply conv_eq; [exact HeW|exact HA|exact E1].
Qed.


