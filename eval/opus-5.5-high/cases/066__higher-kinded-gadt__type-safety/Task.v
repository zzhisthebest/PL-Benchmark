Require Import Utf8.

Require Import Lang.FOmegaEq.Types Lang.FOmegaEq.Kinds Lang.FOmegaEq.Syntax Lang.FOmegaEq.OpSemantics Lang.FOmegaEq.Typing.

Import Binding.Intrinsic (Ctx, dom, extC, Build_Ctx, mtC).

Require Import Binding.Lib Binding.Env.

Import kindEqDec.

Require Import Coq.Relations.Relation_Operators Coq.Relations.Operators_Properties.

Local Open Scope syn_scope.

Require Import List.

Module SoundnessProof.

Import (coercions) Binding.Intrinsic.
Import (coercions) Binding.Set.

(* ===================== Syntactic lemmas on types ===================== *)

Local Open Scope bind_scope.

Scheme type_mut := Induction for type Sort Prop
  with constr_mut := Induction for constr Sort Prop.

Definition kUIP := DED_kind.UIP.
Definition kinj := DED_kind.inj_pairT2.

Notation TSub Δ Δ' := (@Intrinsic.Sub kind (λ κ, typ κ) IPC_typ Δ Δ').
Notation TArr Δ Δ' := (@Intrinsic.Arr kind Δ Δ').

Lemma tvar_irr {Δ : Ctx kind} κ (x y : dom Δ) p q :
  x = y → @t_var Δ κ x p = t_var κ y q.
Proof. intros ->. f_equal. apply kUIP. Qed.

Lemma sub_irr {Δ Δ' : Ctx kind} (ρ : TSub Δ Δ') u x p q :
  ρ u x p = ρ u x q.
Proof. f_equal. apply kUIP. Qed.

Ltac tmut P Q :=
  split; [apply (type_mut P Q) | apply (constr_mut P Q)].

Lemma tmap_ext_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → tmap δ₁ τ = tmap δ₂ τ) ∧
  (∀ Δ (ψ : constr Δ) Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → cmap δ₁ ψ = cmap δ₂ ψ).
Proof.
  set (P := λ Δ κ (τ : type Δ κ), ∀ Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → tmap δ₁ τ = tmap δ₂ τ).
  set (Q := λ Δ (ψ : constr Δ), ∀ Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → cmap δ₁ ψ = cmap δ₂ ψ).
  tmut P Q; subst P Q; simpl;
  intros; simpl; try (f_equal; eauto; fail).
  all: try (apply tvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Ltac tind := match goal with |- (∀ Δ κ τ, @?P Δ κ τ) ∧ (∀ Δ ψ, @?Q Δ ψ) =>
  split; [apply (type_mut P Q) | apply (constr_mut P Q)] end; simpl.

Definition tmap_ext {Δ κ} τ {Δ'} δ₁ δ₂ := proj1 tmap_ext_mut Δ κ τ Δ' δ₁ δ₂.
Definition cmap_ext {Δ} ψ {Δ'} δ₁ δ₂ := proj2 tmap_ext_mut Δ ψ Δ' δ₁ δ₂.

Lemma tmap_id_mut :
  (∀ Δ κ (τ : typ κ Δ) (δ : TArr Δ Δ), (∀ x, δ x = x) → tmap δ τ = τ) ∧
  (∀ Δ (ψ : constr Δ) (δ : TArr Δ Δ), (∀ x, δ x = x) → cmap δ ψ = ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: try (apply tvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Definition tmap_id {Δ κ} τ δ := proj1 tmap_id_mut Δ κ τ δ.
Definition cmap_id {Δ} ψ δ := proj2 tmap_id_mut Δ ψ δ.

Lemma tmap_comp_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃),
      (∀ x, δ₃ x = δ₂ (δ₁ x)) → tmap δ₂ (tmap δ₁ τ) = tmap δ₃ τ) ∧
  (∀ Δ (ψ : constr Δ) Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃),
      (∀ x, δ₃ x = δ₂ (δ₁ x)) → cmap δ₂ (cmap δ₁ ψ) = cmap δ₃ ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: try (apply tvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Definition tmap_comp {Δ κ} τ {Δ₂ Δ₃} δ₁ δ₂ δ₃ := proj1 tmap_comp_mut Δ κ τ Δ₂ Δ₃ δ₁ δ₂ δ₃.
Definition cmap_comp {Δ} ψ {Δ₂ Δ₃} δ₁ δ₂ δ₃ := proj2 tmap_comp_mut Δ ψ Δ₂ Δ₃ δ₁ δ₂ δ₃.

Lemma tbind_ext_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ' (ρ₁ ρ₂ : TSub Δ Δ'), (∀ u x p, ρ₁ u x p = ρ₂ u x p) → tbind ρ₁ τ = tbind ρ₂ τ) ∧
  (∀ Δ (ψ : constr Δ) Δ' (ρ₁ ρ₂ : TSub Δ Δ'), (∀ u x p, ρ₁ u x p = ρ₂ u x p) → cbind ρ₁ ψ = cbind ρ₂ ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: f_equal; apply H; intros u [| y] p; simpl; f_equal; auto.
Qed.

Definition tbind_ext {Δ κ} τ {Δ'} ρ₁ ρ₂ := proj1 tbind_ext_mut Δ κ τ Δ' ρ₁ ρ₂.
Definition cbind_ext {Δ} ψ {Δ'} ρ₁ ρ₂ := proj2 tbind_ext_mut Δ ψ Δ' ρ₁ ρ₂.

Ltac tv := cbv [IPC_typ Intrinsic.int_pure]; apply tvar_irr; reflexivity.

Lemma tbind_map_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ₂ Δ₃ (δ : TArr Δ Δ₂) (ρ : TSub Δ₂ Δ₃) (ρ' : TSub Δ Δ₃),
      (∀ u x p, ρ' u x p = ρ u (δ x) (eq_trans (Intrinsic.arr_hom δ x) p)) →
      tbind ρ (tmap δ τ) = tbind ρ' τ) ∧
  (∀ Δ (ψ : constr Δ) Δ₂ Δ₃ (δ : TArr Δ Δ₂) (ρ : TSub Δ₂ Δ₃) (ρ' : TSub Δ Δ₃),
      (∀ u x p, ρ' u x p = ρ u (δ x) (eq_trans (Intrinsic.arr_hom δ x) p)) →
      cbind ρ (cmap δ ψ) = cbind ρ' ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: f_equal; apply H; intros u [| y] p; simpl; [tv | f_equal; rewrite H0; apply sub_irr].
Qed.

Definition tbind_map {Δ κ} τ {Δ₂ Δ₃} δ ρ ρ' := proj1 tbind_map_mut Δ κ τ Δ₂ Δ₃ δ ρ ρ'.
Definition cbind_map {Δ} ψ {Δ₂ Δ₃} δ ρ ρ' := proj2 tbind_map_mut Δ ψ Δ₂ Δ₃ δ ρ ρ'.

Definition liftA {Δ Δ'} κ (δ : TArr Δ Δ') : TArr Δ (extC κ Δ') :=
  Intrinsic.Build_Arr kind Δ (extC κ Δ') (λ z, (VS (δ z) : dom (extC κ Δ'))) (λ z, Intrinsic.arr_hom δ z).

Lemma tmap_bind_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ₂ Δ₃ (ρ : TSub Δ Δ₂) (δ : TArr Δ₂ Δ₃) (ρ' : TSub Δ Δ₃),
      (∀ u x p, ρ' u x p = tmap δ (ρ u x p)) →
      tmap δ (tbind ρ τ) = tbind ρ' τ) ∧
  (∀ Δ (ψ : constr Δ) Δ₂ Δ₃ (ρ : TSub Δ Δ₂) (δ : TArr Δ₂ Δ₃) (ρ' : TSub Δ Δ₃),
      (∀ u x p, ρ' u x p = tmap δ (ρ u x p)) →
      cmap δ (cbind ρ ψ) = cbind ρ' ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: f_equal; apply H; intros u [| y] p; simpl; [tv |].
  all: rewrite H0; unfold shift, fmap, FMap_typ; simpl;
    unfold fmap, FMap_typ; rewrite !(tmap_comp _ _ _ (liftA κₐ δ)); reflexivity.
Qed.

Definition tmap_bind {Δ κ} τ {Δ₂ Δ₃} ρ δ ρ' := proj1 tmap_bind_mut Δ κ τ Δ₂ Δ₃ ρ δ ρ'.
Definition cmap_bind {Δ} ψ {Δ₂ Δ₃} ρ δ ρ' := proj2 tmap_bind_mut Δ ψ Δ₂ Δ₃ ρ δ ρ'.

Lemma tbind_id_mut :
  (∀ Δ κ (τ : typ κ Δ) (ρ : TSub Δ Δ), (∀ u x p, ρ u x p = t_var u x p) → tbind ρ τ = τ) ∧
  (∀ Δ (ψ : constr Δ) (ρ : TSub Δ Δ), (∀ u x p, ρ u x p = t_var u x p) → cbind ρ ψ = ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: f_equal; apply H; intros u [| y] p; simpl; [reflexivity |].
  all: rewrite H0; apply tvar_irr; reflexivity.
Qed.

Definition tbind_id {Δ κ} τ ρ := proj1 tbind_id_mut Δ κ τ ρ.
Definition cbind_id {Δ} ψ ρ := proj2 tbind_id_mut Δ ψ ρ.

Definition shiftSub {Δ Δ'} κ (ρ : TSub Δ Δ') : TSub Δ (extC κ Δ') :=
  Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, shift (ρ u x p)).

Lemma tbind_comp_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ₂ Δ₃ (ρ₁ : TSub Δ Δ₂) (ρ₂ : TSub Δ₂ Δ₃) (ρ₃ : TSub Δ Δ₃),
      (∀ u x p, ρ₃ u x p = tbind ρ₂ (ρ₁ u x p)) →
      tbind ρ₂ (tbind ρ₁ τ) = tbind ρ₃ τ) ∧
  (∀ Δ (ψ : constr Δ) Δ₂ Δ₃ (ρ₁ : TSub Δ Δ₂) (ρ₂ : TSub Δ₂ Δ₃) (ρ₃ : TSub Δ Δ₃),
      (∀ u x p, ρ₃ u x p = tbind ρ₂ (ρ₁ u x p)) →
      cbind ρ₂ (cbind ρ₁ ψ) = cbind ρ₃ ψ).
Proof.
  tind; intros; simpl; try solve [eauto | symmetry; eauto | f_equal; eauto].
  all: f_equal; apply H; intros u [| y] p; simpl; [reflexivity |].
  all: rewrite H0; unfold shift, fmap, FMap_typ; simpl;
    rewrite (tmap_bind _ _ _ (shiftSub κₐ ρ₂)) by reflexivity;
    rewrite (tbind_map _ _ _ (shiftSub κₐ ρ₂)); [reflexivity |];
    intros; simpl; f_equal; apply sub_irr.
Qed.

Definition tbind_comp {Δ κ} τ {Δ₂ Δ₃} ρ₁ ρ₂ ρ₃ := proj1 tbind_comp_mut Δ κ τ Δ₂ Δ₃ ρ₁ ρ₂ ρ₃.
Definition cbind_comp {Δ} ψ {Δ₂ Δ₃} ρ₁ ρ₂ ρ₃ := proj2 tbind_comp_mut Δ ψ Δ₂ Δ₃ ρ₁ ρ₂ ρ₃.

Definition idSub (Δ : Ctx kind) : TSub Δ Δ :=
  Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, t_var u x p).

Definition renSub {Δ Δ'} (δ : TArr Δ Δ') : TSub Δ Δ' :=
  Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, t_var u (δ x) (eq_trans (Intrinsic.arr_hom δ x) p)).

Lemma shift_subst_mut :
  (∀ Δ κ (τ : typ κ Δ) κ' (σ : typ κ' Δ), subst (shift τ) σ = τ) ∧
  (∀ Δ (ψ : constr Δ) κ' (σ : typ κ' Δ), cbind (mk_subst σ : TSub (extC κ' Δ) Δ) (shift ψ) = ψ).
Proof.
  split; intros; unfold subst, shift, fmap, bind, FMap_typ, FMap_constr, BindT.
  - rewrite (tbind_map _ _ _ (idSub Δ)); [apply tbind_id; reflexivity |].
    intros; simpl; tv.
  - rewrite (cbind_map _ _ _ (idSub Δ)); [apply cbind_id; reflexivity |].
    intros; simpl; tv.
Qed.

Definition shift_subst {Δ κ} τ {κ'} σ := proj1 shift_subst_mut Δ κ τ κ' σ.

Lemma bind_lift_shift_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ' κ' (ρ : TSub Δ Δ'), tbind (ρ ↑) (shift τ : typ κ (extC κ' Δ)) = shift (tbind ρ τ)) ∧
  (∀ Δ (ψ : constr Δ) Δ' κ' (ρ : TSub Δ Δ'), cbind (ρ ↑) (shift ψ : constr (extC κ' Δ)) = shift (cbind ρ ψ)).
Proof.
  split; intros; unfold shift, fmap, FMap_typ, FMap_constr.
  - rewrite (tbind_map _ _ _ (shiftSub κ' ρ)), (tmap_bind _ _ _ (shiftSub κ' ρ)); try reflexivity.
    intros; simpl; f_equal; apply sub_irr.
  - rewrite (cbind_map _ _ _ (shiftSub κ' ρ)), (cmap_bind _ _ _ (shiftSub κ' ρ)); try reflexivity.
    intros; simpl; f_equal; apply sub_irr.
Qed.

Definition bind_lift_shift {Δ κ} τ {Δ'} κ' ρ := proj1 bind_lift_shift_mut Δ κ τ Δ' κ' ρ.
Definition cbind_lift_shift {Δ} ψ {Δ'} κ' ρ := proj2 bind_lift_shift_mut Δ ψ Δ' κ' ρ.

Lemma map_lift_shift_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ' κ' (δ : TArr Δ Δ'), tmap (δ ↑) (shift τ : typ κ (extC κ' Δ)) = shift (tmap δ τ)) ∧
  (∀ Δ (ψ : constr Δ) Δ' κ' (δ : TArr Δ Δ'), cmap (δ ↑) (shift ψ : constr (extC κ' Δ)) = shift (cmap δ ψ)).
Proof.
  split; intros; unfold shift, fmap, FMap_typ, FMap_constr.
  - rewrite !(tmap_comp _ _ _ (liftA κ' δ)); reflexivity.
  - rewrite !(cmap_comp _ _ _ (liftA κ' δ)); reflexivity.
Qed.

Definition map_lift_shift {Δ κ} τ {Δ'} κ' δ := proj1 map_lift_shift_mut Δ κ τ Δ' κ' δ.
Definition cmap_lift_shift {Δ} ψ {Δ'} κ' δ := proj2 map_lift_shift_mut Δ ψ Δ' κ' δ.

Lemma bind_subst {Δ Δ' κ κ'} (τ : typ κ (extC κ' Δ)) (σ : typ κ' Δ) (ρ : TSub Δ Δ') :
  tbind ρ (subst τ σ) = subst (tbind (ρ ↑) τ) (tbind ρ σ).
Proof.
  unfold subst, bind, BindT.
  rewrite (tbind_comp _ _ _ (Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, tbind ρ ((mk_subst σ : TSub (extC κ' Δ) Δ) u x p)))) by reflexivity.
  rewrite (tbind_comp _ _ _ (Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, tbind ρ ((mk_subst σ : TSub (extC κ' Δ) Δ) u x p)))); [reflexivity |].
  intros u [| y] p; simpl.
  - destruct p; reflexivity.
  - symmetry; apply shift_subst.
Qed.

Lemma map_subst {Δ Δ' κ κ'} (τ : typ κ (extC κ' Δ)) (σ : typ κ' Δ) (δ : TArr Δ Δ') :
  tmap δ (subst τ σ) = subst (tmap (δ ↑) τ) (tmap δ σ).
Proof.
  unfold subst, bind, BindT.
  rewrite (tmap_bind _ _ _ (Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, tmap δ ((mk_subst σ : TSub (extC κ' Δ) Δ) u x p)))) by reflexivity.
  rewrite (tbind_map _ _ _ (Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, tmap δ ((mk_subst σ : TSub (extC κ' Δ) Δ) u x p)))); [reflexivity |].
  intros u [| y] p; simpl.
  - destruct p; reflexivity.
  - tv.
Qed.

Lemma tmap_as_bind_mut :
  (∀ Δ κ (τ : typ κ Δ) Δ' (δ : TArr Δ Δ'), tmap δ τ = tbind (renSub δ) τ) ∧
  (∀ Δ (ψ : constr Δ) Δ' (δ : TArr Δ Δ'), cmap δ ψ = cbind (renSub δ) ψ).
Proof.
  split; intros.
  - rewrite <- (tbind_id (tmap δ τ) (idSub Δ')) at 1 by reflexivity.
    apply tbind_map. reflexivity.
  - rewrite <- (cbind_id (cmap δ ψ) (idSub Δ')) at 1 by reflexivity.
    apply cbind_map. reflexivity.
Qed.

Definition tmap_as_bind {Δ κ} τ {Δ'} δ := proj1 tmap_as_bind_mut Δ κ τ Δ' δ.
Definition cmap_as_bind {Δ} ψ {Δ'} δ := proj2 tmap_as_bind_mut Δ ψ Δ' δ.


(* ===================== Constraint entailment lemmas ===================== *)

Lemma tproves_refl_mut :
  (∀ Δ κ (τ : typ κ Δ) Ψ, Ψ ⊩ (c_eq κ τ τ)) ∧ (∀ Δ (ψ : constr Δ), True).
Proof.
  tind; intros; auto; try (constructor; auto; fail).
Qed.

Definition tproves_refl {Δ κ} (τ : typ κ Δ) Ψ := proj1 tproves_refl_mut Δ κ τ Ψ.


Ltac inj_tac := first [eapply tpi_appInjR; cycle 2; eauto; fail | eapply tpi_appInjL; cycle 2; eauto; fail
  | eapply tpi_carrInjR; eauto; fail | eapply tpi_cprodInjR; eauto; fail
  | eapply tpi_cprodInjL; eauto; fail | eapply tpi_carrInjL; eauto; fail].

Lemma tproves_weaken {Δ} (Ψ : list (constr Δ)) ψ (H : Ψ ⊩ ψ) :
  ∀ Ψ', incl Ψ Ψ' → Ψ' ⊩ ψ.
Proof.
  induction H; intros Ψ' HI; [apply tpi_ax; auto | ..]; try (econstructor; eauto; fail); try inj_tac.
  apply tpi_lam. apply IHtproves_i. intros x Hx.
  apply in_map_iff in Hx as (y & <- & Hy). apply in_map; auto.
Qed.
Lemma tctd_bind {Δ κ} (σ : typ κ Δ) {κ'} (c : tctor κ') (H : tctd σ c) :
  ∀ Δ' (ρ : TSub Δ Δ'), tctd (tbind ρ σ) c.
Proof.
  induction H; intros; simpl; constructor; auto.
Qed.

Lemma map_shift_bind {Δ Δ'} κ (ρ : TSub Δ Δ') (Ψ : list (constr Δ)) :
  map (cbind (ρ ↑)) (map shift Ψ : list (constr (extC κ Δ))) = map shift (map (cbind ρ) Ψ).
Proof.
  rewrite !map_map. apply map_ext. intros. apply cbind_lift_shift.
Qed.

Lemma tproves_subst {Δ} (Ψ : list (constr Δ)) ψ (H : Ψ ⊩ ψ) :
  ∀ Δ' (ρ : TSub Δ Δ'), map (cbind ρ) Ψ ⊩ cbind ρ ψ.
Proof.
  induction H; intros; simpl.
  - constructor. apply in_map; auto.
  - rewrite (sub_irr ρ κ x EQ₁ EQ₂). apply tproves_refl.
  - apply tpi_lam. rewrite <- map_shift_bind. exact (IHtproves_i _ (ρ ↑)).
  - apply tpi_app; auto.
  - apply tpi_ctor.
  - apply tpi_carr; apply IHtproves_i.
  - apply tpi_cprod; apply IHtproves_i.
  - apply tpi_symm; apply IHtproves_i.
  - eapply tpi_trans; eauto.
  - cbv [IPC_typ Intrinsic.int_pure]. rewrite bind_lift_shift. apply tpi_eta.
  - rewrite bind_subst. apply tpi_beta.
  - eapply (tpi_appInjR (σ₁ := tbind ρ σ₁) (σ₂ := tbind ρ σ₂)); [eapply tctd_bind; eauto | eapply tctd_bind; eauto | apply IHtproves_i].
  - eapply (tpi_appInjL (τ₁ := tbind ρ τ₁) (τ₂ := tbind ρ τ₂)); [eapply tctd_bind; eauto | eapply tctd_bind; eauto | apply IHtproves_i].
  - eapply tpi_carrInjR; apply IHtproves_i.
  - eapply tpi_cprodInjR; apply IHtproves_i.
  - eapply tpi_cprodInjL; [apply IHtproves_i1 | apply IHtproves_i2].
  - eapply tpi_carrInjL; [apply IHtproves_i1 | apply IHtproves_i2].
Qed.

Lemma tproves_ren {Δ} (Ψ : list (constr Δ)) ψ (H : Ψ ⊩ ψ) Δ' (δ : TArr Δ Δ') :
  map (cmap δ) Ψ ⊩ cmap δ ψ.
Proof.
  rewrite cmap_as_bind. erewrite map_ext by (intros; apply cmap_as_bind).
  apply tproves_subst; auto.
Qed.

Lemma tproves_shift {Δ} (Ψ : list (constr Δ)) ψ (H : Ψ ⊩ ψ) κ :
  (map shift Ψ : list (constr (extC κ Δ))) ⊩ shift ψ.
Proof. apply tproves_ren; auto. Qed.

Lemma tproves_cut {Δ} (Ψ' : list (constr Δ)) ψ (H : Ψ' ⊩ ψ) :
  ∀ Ψ, (∀ φ, In φ Ψ' → Ψ ⊩ φ) → Ψ ⊩ ψ.
Proof.
  induction H; intros Ψ₀ HC; [apply HC; auto | ..]; try (econstructor; eauto; fail); try inj_tac.
  apply tpi_lam. apply IHtproves_i. intros φ Hφ.
    apply in_map_iff in Hφ as (y & <- & Hy). apply tproves_shift; auto.
Qed.

(* Useful derived rules *)
Lemma tproves_arr_inj {Δ} (Ψ : list (constr Δ)) a b c d :
  Ψ ⊩ (c_eq ⋆ (a →ᵗ b) (c →ᵗ d))%typ → Ψ ⊩ (c_eq ⋆ a c) ∧ Ψ ⊩ (c_eq ⋆ b d).
Proof.
  intros H; split.
  - apply (tpi_appInjR (σ₁ := t_ctor tc_arr) (σ₂ := t_ctor tc_arr) (c := tc_arr)); [constructor | constructor |].
    apply (tpi_appInjL (τ₁ := b) (τ₂ := d) (c := tc_arr)); [repeat constructor | repeat constructor | exact H].
  - apply (tpi_appInjR (σ₁ := tc_arr a) (σ₂ := tc_arr c) (c := tc_arr)); [repeat constructor | repeat constructor | exact H].
Qed.


(* ===================== Normal forms ===================== *)

Inductive ne {Δ : Ctx kind} : kind → Type :=
| ne_var κ (x : dom Δ) (EQ : Δ x = κ) : ne κ
| ne_ctor {κ} (c : tctor κ) : ne κ
| ne_app {κₐ κᵣ} (n : ne (κₐ ⇒ κᵣ)) (m : nf κₐ) : ne κᵣ
with nf {Δ : Ctx kind} : kind → Type :=
| nf_ne (n : ne ⋆) : nf ⋆
| nf_lam {κₐ κᵣ} (b : @nf (extC κₐ Δ) κᵣ) : nf (κₐ ⇒ κᵣ)
| nf_carr (ψ : nc) (τ : nf ⋆) : nf ⋆
| nf_cprod (ψ : nc) (τ : nf ⋆) : nf ⋆
with nc {Δ : Ctx kind} : Type :=
| nc_eq κ (a b : nf κ) : nc.

Arguments ne Δ κ : clear implicits.
Arguments nf Δ κ : clear implicits.
Arguments nc Δ : clear implicits.

Scheme ne_mut := Induction for ne Sort Prop
  with nf_mut := Induction for nf Sort Prop
  with nc_mut := Induction for nc Sort Prop.

Ltac nind := match goal with |- (∀ Δ κ n, @?P Δ κ n) ∧ (∀ Δ κ m, @?Q Δ κ m) ∧ (∀ Δ ψ, @?R Δ ψ) =>
  split; [apply (ne_mut P Q R) | split; [apply (nf_mut P Q R) | apply (nc_mut P Q R)]] end; simpl.

Fixpoint renNe {Δ Δ'} (δ : TArr Δ Δ') {κ} (n : ne Δ κ) : ne Δ' κ :=
  match n with
  | ne_var κ x EQ => ne_var κ (δ x) (eq_trans (Intrinsic.arr_hom δ x) EQ)
  | ne_ctor c => ne_ctor c
  | ne_app n m => ne_app (renNe δ n) (renNf δ m)
  end
with renNf {Δ Δ'} (δ : TArr Δ Δ') {κ} (m : nf Δ κ) : nf Δ' κ :=
  match m with
  | nf_ne n => nf_ne (renNe δ n)
  | nf_lam b => nf_lam (renNf (δ ↑) b)
  | nf_carr ψ τ => nf_carr (renNc δ ψ) (renNf δ τ)
  | nf_cprod ψ τ => nf_cprod (renNc δ ψ) (renNf δ τ)
  end
with renNc {Δ Δ'} (δ : TArr Δ Δ') (ψ : nc Δ) : nc Δ' :=
  match ψ with
  | nc_eq κ a b => nc_eq κ (renNf δ a) (renNf δ b)
  end.

Fixpoint embNe {Δ κ} (n : ne Δ κ) : typ κ Δ :=
  match n with
  | ne_var κ x EQ => t_var κ x EQ
  | ne_ctor c => t_ctor c
  | ne_app n m => t_app (embNe n) (embNf m)
  end
with embNf {Δ κ} (m : nf Δ κ) : typ κ Δ :=
  match m with
  | nf_ne n => embNe n
  | nf_lam b => t_lam (embNf b)
  | nf_carr ψ τ => t_carr (embNc ψ) (embNf τ)
  | nf_cprod ψ τ => t_cprod (embNc ψ) (embNf τ)
  end
with embNc {Δ} (ψ : nc Δ) : constr Δ :=
  match ψ with
  | nc_eq κ a b => c_eq κ (embNf a) (embNf b)
  end.

Lemma nvar_irr {Δ : Ctx kind} κ (x y : dom Δ) p q :
  x = y → @ne_var Δ κ x p = ne_var κ y q.
Proof. intros ->. f_equal. apply kUIP. Qed.

Lemma ren_ext_mut :
  (∀ Δ κ (n : ne Δ κ) Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → renNe δ₁ n = renNe δ₂ n) ∧
  (∀ Δ κ (n : nf Δ κ) Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → renNf δ₁ n = renNf δ₂ n) ∧
  (∀ Δ (ψ : nc Δ) Δ' (δ₁ δ₂ : TArr Δ Δ'), (∀ x, δ₁ x = δ₂ x) → renNc δ₁ ψ = renNc δ₂ ψ).
Proof.
  nind; intros; simpl; try solve [f_equal; eauto].
  all: try (apply nvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Lemma ren_id_mut :
  (∀ Δ κ (n : ne Δ κ) (δ : TArr Δ Δ), (∀ x, δ x = x) → renNe δ n = n) ∧
  (∀ Δ κ (n : nf Δ κ) (δ : TArr Δ Δ), (∀ x, δ x = x) → renNf δ n = n) ∧
  (∀ Δ (ψ : nc Δ) (δ : TArr Δ Δ), (∀ x, δ x = x) → renNc δ ψ = ψ).
Proof.
  nind; intros; simpl; try solve [f_equal; eauto].
  all: try (apply nvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Lemma ren_comp_mut :
  (∀ Δ κ (n : ne Δ κ) Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃),
      (∀ x, δ₃ x = δ₂ (δ₁ x)) → renNe δ₂ (renNe δ₁ n) = renNe δ₃ n) ∧
  (∀ Δ κ (n : nf Δ κ) Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃),
      (∀ x, δ₃ x = δ₂ (δ₁ x)) → renNf δ₂ (renNf δ₁ n) = renNf δ₃ n) ∧
  (∀ Δ (ψ : nc Δ) Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃),
      (∀ x, δ₃ x = δ₂ (δ₁ x)) → renNc δ₂ (renNc δ₁ ψ) = renNc δ₃ ψ).
Proof.
  nind; intros; simpl; try solve [f_equal; eauto].
  all: try (apply nvar_irr; auto; fail).
  all: f_equal; apply H; intros [| y]; simpl; f_equal; auto.
Qed.

Lemma emb_ren_mut :
  (∀ Δ κ (n : ne Δ κ) Δ' (δ : TArr Δ Δ'), embNe (renNe δ n) = tmap δ (embNe n)) ∧
  (∀ Δ κ (n : nf Δ κ) Δ' (δ : TArr Δ Δ'), embNf (renNf δ n) = tmap δ (embNf n)) ∧
  (∀ Δ (ψ : nc Δ) Δ' (δ : TArr Δ Δ'), embNc (renNc δ ψ) = cmap δ (embNc ψ)).
Proof.
  nind; intros; simpl; try solve [f_equal; eauto].
Qed.

Definition renNe_ext {Δ κ} n {Δ'} δ₁ δ₂ := proj1 ren_ext_mut Δ κ n Δ' δ₁ δ₂.
Definition renNf_ext {Δ κ} n {Δ'} δ₁ δ₂ := proj1 (proj2 ren_ext_mut) Δ κ n Δ' δ₁ δ₂.
Definition renNc_ext {Δ} ψ {Δ'} δ₁ δ₂ := proj2 (proj2 ren_ext_mut) Δ ψ Δ' δ₁ δ₂.
Definition renNe_id {Δ κ} n δ := proj1 ren_id_mut Δ κ n δ.
Definition renNf_id {Δ κ} n δ := proj1 (proj2 ren_id_mut) Δ κ n δ.
Definition renNc_id {Δ} ψ δ := proj2 (proj2 ren_id_mut) Δ ψ δ.
Definition renNe_comp {Δ κ} n {Δ₂ Δ₃} δ₁ δ₂ δ₃ := proj1 ren_comp_mut Δ κ n Δ₂ Δ₃ δ₁ δ₂ δ₃.
Definition renNf_comp {Δ κ} n {Δ₂ Δ₃} δ₁ δ₂ δ₃ := proj1 (proj2 ren_comp_mut) Δ κ n Δ₂ Δ₃ δ₁ δ₂ δ₃.
Definition renNc_comp {Δ} ψ {Δ₂ Δ₃} δ₁ δ₂ δ₃ := proj2 (proj2 ren_comp_mut) Δ ψ Δ₂ Δ₃ δ₁ δ₂ δ₃.
Definition embNe_ren {Δ κ} n {Δ'} δ := proj1 emb_ren_mut Δ κ n Δ' δ.
Definition embNf_ren {Δ κ} n {Δ'} δ := proj1 (proj2 emb_ren_mut) Δ κ n Δ' δ.
Definition embNc_ren {Δ} ψ {Δ'} δ := proj2 (proj2 emb_ren_mut) Δ ψ Δ' δ.

(* ===================== Semantic domain ===================== *)

Definition idA (Δ : Ctx kind) : TArr Δ Δ := Intrinsic.Build_Arr kind Δ Δ (λ x, x) (λ x, eq_refl).
Definition compA {Δ₁ Δ₂ Δ₃ : Ctx kind} (δ₂ : TArr Δ₂ Δ₃) (δ₁ : TArr Δ₁ Δ₂) : TArr Δ₁ Δ₃ :=
  Intrinsic.Build_Arr kind Δ₁ Δ₃ (λ x, δ₂ (δ₁ x))
    (λ x, eq_trans (Intrinsic.arr_hom δ₂ (δ₁ x)) (Intrinsic.arr_hom δ₁ x)).
Definition wk {Δ : Ctx kind} κ : TArr Δ (extC κ Δ) := mk_shift.

Fixpoint Sem (κ : kind) (Δ : Ctx kind) : Type :=
  match κ with
  | ⋆ => nf Δ ⋆
  | κ₁ ⇒ κ₂ => ∀ Δ', TArr Δ Δ' → Sem κ₁ Δ' → Sem κ₂ Δ'
  end.

Fixpoint renSem κ {Δ Δ'} (δ : TArr Δ Δ') : Sem κ Δ → Sem κ Δ' :=
  match κ return Sem κ Δ → Sem κ Δ' with
  | ⋆ => λ a, renNf δ a
  | κ₁ ⇒ κ₂ => λ f Δ'' δ' x, f Δ'' (compA δ' δ) x
  end.

Definition var0 {Δ} κ : ne (extC κ Δ) κ := ne_var κ (VZ : dom (extC κ Δ)) eq_refl.

Fixpoint reflect κ {Δ} : ne Δ κ → Sem κ Δ :=
  match κ return ne Δ κ → Sem κ Δ with
  | ⋆ => λ n, nf_ne n
  | κ₁ ⇒ κ₂ => λ n Δ' δ x, reflect κ₂ (ne_app (renNe δ n) (reify κ₁ x))
  end
with reify κ {Δ} : Sem κ Δ → nf Δ κ :=
  match κ return Sem κ Δ → nf Δ κ with
  | ⋆ => λ a, a
  | κ₁ ⇒ κ₂ => λ f, nf_lam (reify κ₂ (f (extC κ₁ Δ) (wk κ₁) (reflect κ₁ (var0 κ₁))))
  end.

Fixpoint CR κ {Δ} : Sem κ Δ → Sem κ Δ → Prop :=
  match κ return Sem κ Δ → Sem κ Δ → Prop with
  | ⋆ => λ a b, a = b
  | κ₁ ⇒ κ₂ => λ f g,
     (∀ Δ' (δ₁ δ₂ : TArr Δ Δ') x y, (∀ z, δ₁ z = δ₂ z) → CR κ₁ x y → CR κ₂ (f Δ' δ₁ x) (g Δ' δ₂ y)) ∧
     (∀ Δ₁ Δ₂ (δ₁ : TArr Δ Δ₁) (δ₂ : TArr Δ₁ Δ₂) (δ₃ : TArr Δ Δ₂) x y,
        (∀ z, δ₃ z = δ₂ (δ₁ z)) → CR κ₁ x y →
        CR κ₂ (renSem κ₂ δ₂ (f Δ₁ δ₁ x)) (f Δ₂ δ₃ (renSem κ₁ δ₂ y))) ∧
     (∀ Δ₁ Δ₂ (δ₁ : TArr Δ Δ₁) (δ₂ : TArr Δ₁ Δ₂) (δ₃ : TArr Δ Δ₂) x y,
        (∀ z, δ₃ z = δ₂ (δ₁ z)) → CR κ₁ x y →
        CR κ₂ (renSem κ₂ δ₂ (g Δ₁ δ₁ x)) (g Δ₂ δ₃ (renSem κ₁ δ₂ y)))
  end.

Lemma CR_sym_trans κ :
  (∀ Δ (a b : Sem κ Δ), CR κ a b → CR κ b a) ∧
  (∀ Δ (a b c : Sem κ Δ), CR κ a b → CR κ b c → CR κ a c).
Proof.
  induction κ as [| κ₁ [IHs1 IHt1] κ₂ [IHs2 IHt2]].
  - split; simpl; intros; congruence.
  - split.
    + intros Δ f g [H1 [H2 H3]]. split; [| split]; [| exact H3 | exact H2].
      intros Δ' δ₁ δ₂ x y Hδ Hxy. apply IHs2. apply H1.
      * intros; symmetry; auto.
      * apply IHs1; exact Hxy.
    + intros Δ f g h [H1 [H2 H3]] [G1 [G2 G3]]. split; [| split]; [| exact H2 | exact G3].
      intros Δ' δ₁ δ₂ x y Hδ Hxy. eapply IHt2; [apply H1; [exact Hδ | exact Hxy] |].
      apply G1; [reflexivity |]. eapply IHt1; [apply IHs1; exact Hxy | exact Hxy].
Qed.

Lemma CR_sym {κ Δ} (a b : Sem κ Δ) : CR κ a b → CR κ b a.
Proof. apply CR_sym_trans. Qed.
Lemma CR_trans {κ Δ} (a b c : Sem κ Δ) : CR κ a b → CR κ b c → CR κ a c.
Proof. apply CR_sym_trans. Qed.
Lemma CR_refl_l {κ Δ} (a b : Sem κ Δ) : CR κ a b → CR κ a a.
Proof. intros; eapply CR_trans; eauto using CR_sym. Qed.
Lemma CR_refl_r {κ Δ} (a b : Sem κ Δ) : CR κ a b → CR κ b b.
Proof. intros; eapply CR_trans; eauto using CR_sym. Qed.

Lemma renSem_CR κ : ∀ Δ Δ' (δ₁ δ₂ : TArr Δ Δ') (a b : Sem κ Δ),
  (∀ z, δ₁ z = δ₂ z) → CR κ a b → CR κ (renSem κ δ₁ a) (renSem κ δ₂ b).
Proof.
  destruct κ as [| κ₁ κ₂]; simpl.
  - intros; subst; apply renNf_ext; auto.
  - intros Δ Δ' δ₁ δ₂ f g HE (H1 & H2 & H3); split; [| split].
    + intros; apply H1; try (intros; simpl; congruence); auto.
    + intros; apply H2; try (intros; simpl; congruence); auto.
    + intros; apply H3; try (intros; simpl; congruence); auto.
Qed.

Lemma renSem_comp κ : ∀ Δ Δ₂ Δ₃ (δ₁ : TArr Δ Δ₂) (δ₂ : TArr Δ₂ Δ₃) (δ₃ : TArr Δ Δ₃) (a b : Sem κ Δ),
  (∀ z, δ₃ z = δ₂ (δ₁ z)) → CR κ a b → CR κ (renSem κ δ₂ (renSem κ δ₁ a)) (renSem κ δ₃ b).
Proof.
  destruct κ as [| κ₁ κ₂]; simpl.
  - intros; subst; apply renNf_comp; auto.
  - intros Δ Δ₂ Δ₃ δ₁ δ₂ δ₃ f g HE (H1 & H2 & H3); split; [| split].
    + intros; apply H1; try (intros; simpl; congruence); auto.
    + intros; apply H2; try (intros; simpl; congruence); auto.
    + intros; apply H3; try (intros; simpl; congruence); auto.
Qed.

Lemma renSem_id κ : ∀ Δ (δ : TArr Δ Δ) (a b : Sem κ Δ),
  (∀ z, δ z = z) → CR κ a b → CR κ (renSem κ δ a) b.
Proof.
  destruct κ as [| κ₁ κ₂]; simpl.
  - intros; subst; apply renNf_id; auto.
  - intros Δ δ f g HE (H1 & H2 & H3); split; [| split].
    + intros; apply H1; try (intros; simpl; congruence); auto.
    + intros; apply H2; try (intros; simpl; congruence); auto.
    + intros; apply H3; auto.
Qed.

Lemma RR κ :
  (∀ Δ (n : ne Δ κ), CR κ (reflect κ n) (reflect κ n)) ∧
  (∀ Δ (a b : Sem κ Δ), CR κ a b → reify κ a = reify κ b) ∧
  (∀ Δ Δ' (δ : TArr Δ Δ') (n : ne Δ κ), CR κ (renSem κ δ (reflect κ n)) (reflect κ (renNe δ n))) ∧
  (∀ Δ Δ' (δ : TArr Δ Δ') (a b : Sem κ Δ), CR κ a b → renNf δ (reify κ a) = reify κ (renSem κ δ b)).
Proof.
  induction κ as [| κ₁ [IH1a [IH2a [IH3a IH4a]]] κ₂ [IH1b [IH2b [IH3b IH4b]]]].
  - simpl; repeat split; intros; subst; reflexivity.
  - assert (H1 : ∀ Δ (n : ne Δ (κ₁ ⇒ κ₂)), CR (κ₁ ⇒ κ₂) (reflect (κ₁ ⇒ κ₂) n) (reflect (κ₁ ⇒ κ₂) n)).
    { intros Δ n. split; [| split].
      - intros Δ' δ₁ δ₂ x y Hδ Hxy; simpl.
        rewrite (renNe_ext n δ₁ δ₂ Hδ), (IH2a _ _ _ Hxy). apply IH1b.
      - intros Δ₁ Δ₂ δ₁ δ₂ δ₃ x y Hδ Hxy; simpl.
        eapply CR_trans; [apply IH3b |]. simpl.
        rewrite (renNe_comp n δ₁ δ₂ δ₃ Hδ), (IH4a _ _ δ₂ _ _ Hxy). apply IH1b.
      - intros Δ₁ Δ₂ δ₁ δ₂ δ₃ x y Hδ Hxy; simpl.
        eapply CR_trans; [apply IH3b |]. simpl.
        rewrite (renNe_comp n δ₁ δ₂ δ₃ Hδ), (IH4a _ _ δ₂ _ _ Hxy). apply IH1b. }
    split; [exact H1 | split; [| split]].
    + intros Δ f g [Hfg _]. simpl. f_equal. apply IH2b. apply Hfg; [reflexivity | apply IH1a].
    + intros Δ Δ' δ n. split; [| split].
      * intros Δ'' δ₁ δ₂ x y Hδ Hxy; simpl.
        rewrite (IH2a _ _ _ Hxy), (renNe_comp n δ (δ₂) (compA δ₁ δ)) by (intros; simpl; congruence).
        apply IH1b.
      * apply (renSem_CR (κ₁ ⇒ κ₂) _ _ δ δ _ _ (λ _, eq_refl) (H1 _ n)).
      * apply (H1 _ (renNe δ n)).
    + intros Δ Δ' δ f g Hfg. simpl. f_equal.
      rewrite (IH4b _ _ (δ ↑) _ _ (proj1 Hfg _ _ _ _ _ (λ _, eq_refl) (IH1a _ _))).
      apply IH2b.
      destruct (CR_refl_r _ _ Hfg) as [Hgg [_ Ug]].
      eapply CR_trans; [apply (Ug _ _ (wk κ₁) (δ ↑) (compA (wk κ₁) δ)); [reflexivity | apply IH1a] |].
      apply Hgg; [reflexivity |].
      eapply CR_trans; [apply IH3a |]. simpl.
      apply IH1a.
Qed.

Lemma reflect_CR {κ Δ} (n : ne Δ κ) : CR κ (reflect κ n) (reflect κ n).
Proof. apply RR. Qed.
Lemma reify_CR {κ Δ} (a b : Sem κ Δ) : CR κ a b → reify κ a = reify κ b.
Proof. apply RR. Qed.
Lemma reflect_ren {κ Δ Δ'} (δ : TArr Δ Δ') (n : ne Δ κ) :
  CR κ (renSem κ δ (reflect κ n)) (reflect κ (renNe δ n)).
Proof. apply RR. Qed.
Lemma reify_ren {κ Δ Δ'} (δ : TArr Δ Δ') (a b : Sem κ Δ) :
  CR κ a b → renNf δ (reify κ a) = reify κ (renSem κ δ b).
Proof. apply RR. Qed.

(* ===================== Evaluation ===================== *)

Definition Env (Δ Δ' : Ctx kind) := ∀ x : dom Δ, Sem (Δ x) Δ'.

Definition extEnv {Δ Δ' κ} (ρ : Env Δ Δ') (a : Sem κ Δ') : Env (extC κ Δ) Δ' :=
  λ x, match x as x return Sem (extC κ Δ x) Δ' with VZ => a | VS y => ρ y end.

Definition renEnv {Δ Δ' Δ''} (δ : TArr Δ' Δ'') (ρ : Env Δ Δ') : Env Δ Δ'' :=
  λ x, renSem _ δ (ρ x).

Definition CRenv {Δ Δ'} (ρ ρ' : Env Δ Δ') := ∀ x, CR (Δ x) (ρ x) (ρ' x).

Fixpoint eval {Δ κ} (τ : typ κ Δ) {Δ'} (ρ : Env Δ Δ') {struct τ} : Sem κ Δ' :=
  match τ in type _ κ return Sem κ Δ' with
  | t_var κ x EQ => match EQ in _ = k return Sem k Δ' with eq_refl => ρ x end
  | t_lam τ => λ Δ'' δ a, eval τ (extEnv (renEnv δ ρ) a)
  | t_app σ τ => eval σ ρ Δ' (idA Δ') (eval τ ρ)
  | t_ctor c => reflect _ (ne_ctor c)
  | t_carr ψ τ => nf_carr (evalC ψ ρ) (eval τ ρ)
  | t_cprod ψ τ => nf_cprod (evalC ψ ρ) (eval τ ρ)
  end
with evalC {Δ} (ψ : constr Δ) {Δ'} (ρ : Env Δ Δ') {struct ψ} : nc Δ' :=
  match ψ with
  | c_eq κ a b => nc_eq κ (reify κ (eval a ρ)) (reify κ (eval b ρ))
  end.

Lemma CRenv_refl_l {Δ Δ'} (ρ ρ' : Env Δ Δ') : CRenv ρ ρ' → CRenv ρ ρ.
Proof. intros H x; eapply CR_refl_l; eauto. Qed.
Lemma CRenv_refl_r {Δ Δ'} (ρ ρ' : Env Δ Δ') : CRenv ρ ρ' → CRenv ρ' ρ'.
Proof. intros H x; eapply CR_refl_r; eauto. Qed.

Lemma CRenv_ext {Δ Δ' κ} (ρ ρ' : Env Δ Δ') (a b : Sem κ Δ') :
  CRenv ρ ρ' → CR κ a b → CRenv (extEnv ρ a) (extEnv ρ' b).
Proof. intros H Hab [| x]; simpl; auto. Qed.

Lemma CRenv_ren {Δ Δ' Δ''} (δ₁ δ₂ : TArr Δ' Δ'') (ρ ρ' : Env Δ Δ') :
  (∀ z, δ₁ z = δ₂ z) → CRenv ρ ρ' → CRenv (renEnv δ₁ ρ) (renEnv δ₂ ρ').
Proof. intros Hδ H x; apply renSem_CR; auto. Qed.

Definition EvP Δ κ (τ : typ κ Δ) :=
  (∀ Δ' (ρ ρ' : Env Δ Δ'), CRenv ρ ρ' → CR κ (eval τ ρ) (eval τ ρ')) ∧
  (∀ Δ' Δ'' (ρ : Env Δ Δ') (δ : TArr Δ' Δ''), CRenv ρ ρ →
      CR κ (renSem κ δ (eval τ ρ)) (eval τ (renEnv δ ρ))).
Definition EvQ Δ (ψ : constr Δ) :=
  (∀ Δ' (ρ ρ' : Env Δ Δ'), CRenv ρ ρ' → evalC ψ ρ = evalC ψ ρ') ∧
  (∀ Δ' Δ'' (ρ : Env Δ Δ') (δ : TArr Δ' Δ''), CRenv ρ ρ →
      renNc δ (evalC ψ ρ) = evalC ψ (renEnv δ ρ)).

Lemma lam_CR {Δ κₐ κᵣ} (τ : typ κᵣ (extC κₐ Δ)) (IH : EvP _ _ τ) Δ' (ρ ρ' : Env Δ Δ') :
  CRenv ρ ρ' → CR (κₐ ⇒ κᵣ) (eval (t_lam τ) ρ) (eval (t_lam τ) ρ').
Proof.
  intros Hρ. destruct IH as [IH1 IH2].
  assert (HU : ∀ η : Env Δ Δ', CRenv η η →
    ∀ Δ₁ Δ₂ (δ₁ : TArr Δ' Δ₁) (δ₂ : TArr Δ₁ Δ₂) (δ₃ : TArr Δ' Δ₂) x y,
        (∀ z, δ₃ z = δ₂ (δ₁ z)) → CR κₐ x y →
        CR κᵣ (renSem κᵣ δ₂ (eval τ (extEnv (renEnv δ₁ η) x)))
              (eval τ (extEnv (renEnv δ₃ η) (renSem κₐ δ₂ y)))).
  { intros η Hη Δ₁ Δ₂ δ₁ δ₂ δ₃ x y Hδ Hxy.
    eapply CR_trans; [apply IH2 |].
    - apply CRenv_ext; [apply CRenv_ren; auto | eapply CR_refl_l; eauto].
    - apply IH1. intros [| z]; simpl.
      + apply renSem_CR; auto.
      + apply renSem_comp; auto. }
  split; [| split].
  - intros Δ'' δ₁ δ₂ x y Hδ Hxy. simpl. apply IH1.
    apply CRenv_ext; [apply CRenv_ren |]; auto.
  - apply HU. eapply CRenv_refl_l; eauto.
  - apply HU. eapply CRenv_refl_r; eauto.
Qed.

Lemma eval_props :
  ∀ Δ κ (τ : typ κ Δ), EvP Δ κ τ.
Proof.
  apply (type_mut EvP EvQ); unfold EvP, EvQ.
  - (* var *)
    intros Δ κ x EQ. destruct EQ. split; simpl; intros.
    + apply H.
    + apply renSem_CR; auto.
  - (* lam *)
    intros Δ κₐ κᵣ τ IH. split.
    + intros; apply lam_CR; auto.
    + intros Δ' Δ'' ρ δ Hρ.
      split; [| split].
      * intros Δ₃ δ₁ δ₂ x y Hδ Hxy. simpl. apply (proj1 IH).
        intros [| z]; simpl; auto.
        apply CR_sym. apply renSem_comp; [intros; simpl; congruence | auto].
      * pose proof (renSem_CR (κₐ ⇒ κᵣ) _ _ δ δ _ _ (λ _, eq_refl) (lam_CR τ IH _ ρ ρ Hρ)) as [_ [U _]]; exact U.
      * pose proof (lam_CR τ IH _ _ _ (CRenv_ren δ δ ρ ρ (λ _, eq_refl) Hρ)) as [_ [U _]]; exact U.
  - (* app *)
    intros Δ κₐ κᵣ σ [IHσ1 IHσ2] τ [IHτ1 IHτ2]. split.
    + intros Δ' ρ ρ' Hρ. simpl. apply (IHσ1 _ _ _ Hρ); [reflexivity |]. auto.
    + intros Δ' Δ'' ρ δ Hρ. simpl.
      destruct (IHσ1 _ _ _ Hρ) as [_ [Uσ _]].
      eapply CR_trans.
      * apply (Uσ _ _ (idA _) δ (compA (idA _) δ)); [reflexivity |].
        apply (IHτ1 _ _ _ Hρ).
      * apply (IHσ2 _ _ _ δ Hρ); [reflexivity |]. apply IHτ2; auto.
  - (* ctor *)
    intros Δ κ c. split; intros; simpl.
    + apply reflect_CR.
    + exact (reflect_ren δ (ne_ctor c)).
  - (* carr *)
    intros Δ ψ [IHψ1 IHψ2] τ [IHτ1 IHτ2]. split; intros; simpl.
    + f_equal; [apply IHψ1 | apply IHτ1]; auto.
    + f_equal; [apply IHψ2 | apply IHτ2]; auto.
  - (* cprod *)
    intros Δ ψ [IHψ1 IHψ2] τ [IHτ1 IHτ2]. split; intros; simpl.
    + f_equal; [apply IHψ1 | apply IHτ1]; auto.
    + f_equal; [apply IHψ2 | apply IHτ2]; auto.
  - (* c_eq *)
    intros Δ κ a [IHa1 IHa2] b [IHb1 IHb2]. split; intros; simpl.
    + f_equal; apply reify_CR; auto.
    + f_equal.
      * rewrite (reify_ren δ _ _ (IHa1 _ _ _ H)). apply reify_CR; auto.
      * rewrite (reify_ren δ _ _ (IHb1 _ _ _ H)). apply reify_CR; auto.
Qed.

Definition eval_CR {Δ κ} (τ : typ κ Δ) {Δ'} (ρ ρ' : Env Δ Δ') : CRenv ρ ρ' → CR κ (eval τ ρ) (eval τ ρ') :=
  proj1 (eval_props Δ κ τ) Δ' ρ ρ'.
Definition eval_ren_sem {Δ κ} (τ : typ κ Δ) {Δ' Δ''} (ρ : Env Δ Δ') (δ : TArr Δ' Δ'') :
  CRenv ρ ρ → CR κ (renSem κ δ (eval τ ρ)) (eval τ (renEnv δ ρ)) :=
  proj2 (eval_props Δ κ τ) Δ' Δ'' ρ δ.

Lemma evalC_CR {Δ} (ψ : constr Δ) {Δ'} (ρ ρ' : Env Δ Δ') : CRenv ρ ρ' → evalC ψ ρ = evalC ψ ρ'.
Proof. destruct ψ; intros; simpl; f_equal; apply reify_CR, eval_CR; auto. Qed.

Lemma lam_CR' {Δ κₐ κᵣ} (τ : typ κᵣ (extC κₐ Δ)) Δ' (ρ ρ' : Env Δ Δ') :
  CRenv ρ ρ' → CR (κₐ ⇒ κᵣ) (eval (t_lam τ) ρ) (eval (t_lam τ) ρ').
Proof. apply lam_CR, eval_props. Qed.

Lemma rew_renSem {Δ Δ'} (δ : TArr Δ Δ') k k' (e : k = k') (a : Sem k Δ) :
  eq_rect k (λ k, Sem k Δ') (renSem k δ a) k' e = renSem k' δ (eq_rect k (λ k, Sem k Δ) a k' e).
Proof. destruct e; reflexivity. Qed.

Lemma rew_CR {Δ} k k' (e : k = k') (a b : Sem k Δ) :
  CR k a b → CR k' (eq_rect k (λ k, Sem k Δ) a k' e) (eq_rect k (λ k, Sem k Δ) b k' e).
Proof. destruct e; auto. Qed.

Lemma rew_id {Δ} k (e : k = k) (a : Sem k Δ) : eq_rect k (λ k, Sem k Δ) a k e = a.
Proof. rewrite (kUIP _ _ e eq_refl). reflexivity. Qed.

Lemma eval_ren_mut :
  ∀ Δ₁ κ (τ : typ κ Δ₁) Δ₂ (δ : TArr Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
    CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eq_rect _ (λ k, Sem k Δ') (ρ (δ x)) _ (Intrinsic.arr_hom δ x))) →
    CR κ (eval (tmap δ τ) ρ) (eval τ ρ').
Proof.
  apply (type_mut
    (λ Δ₁ κ τ, ∀ Δ₂ (δ : TArr Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
      CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eq_rect _ (λ k, Sem k Δ') (ρ (δ x)) _ (Intrinsic.arr_hom δ x))) →
      CR κ (eval (tmap δ τ) ρ) (eval τ ρ'))
    (λ Δ₁ ψ, ∀ Δ₂ (δ : TArr Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
      CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eq_rect _ (λ k, Sem k Δ') (ρ (δ x)) _ (Intrinsic.arr_hom δ x))) →
      evalC (cmap δ ψ) ρ = evalC ψ ρ')).
  - intros Δ κ x EQ Δ₂ δ Δ' ρ ρ' Hρ H. destruct EQ. simpl. apply CR_sym, H.
  - intros Δ κₐ κᵣ τ IH Δ₂ δ Δ' ρ ρ' Hρ H.
    assert (Hρ' : CRenv ρ' ρ') by (intro x; eapply CR_refl_l; apply H).
    split; [| split].
    + intros Δ'' δ₁ δ₂ x y Hδ Hxy. simpl. apply IH.
      * apply CRenv_ext; [apply CRenv_ren; auto | eapply CR_refl_l; eauto].
      * intros [| z]; simpl; [apply CR_sym; auto |].
        unfold renEnv. rewrite rew_renSem. apply renSem_CR; [symmetry; auto | apply H].
    + pose proof (lam_CR' (tmap (δ ↑) τ) _ ρ ρ Hρ) as [_ [U _]]; exact U.
    + pose proof (lam_CR' τ _ ρ' ρ' Hρ') as [_ [U _]]; exact U.
  - intros Δ κₐ κᵣ σ IHσ τ IHτ Δ₂ δ Δ' ρ ρ' Hρ H. simpl.
    apply (IHσ _ _ _ _ _ Hρ H); [reflexivity |]. apply IHτ; auto.
  - intros; simpl; apply reflect_CR.
  - intros Δ ψ IHψ τ IHτ Δ₂ δ Δ' ρ ρ' Hρ H. simpl. f_equal; [apply IHψ | apply IHτ]; auto.
  - intros Δ ψ IHψ τ IHτ Δ₂ δ Δ' ρ ρ' Hρ H. simpl. f_equal; [apply IHψ | apply IHτ]; auto.
  - intros Δ κ a IHa b IHb Δ₂ δ Δ' ρ ρ' Hρ H. simpl. f_equal; apply reify_CR; auto.
Qed.

Lemma eval_shift {Δ κ κ'} (τ : typ κ Δ) {Δ'} (ρ : Env Δ Δ') (a : Sem κ' Δ') :
  CRenv ρ ρ → CR κ' a a → CR κ (eval (shift τ : typ κ (extC κ' Δ)) (extEnv ρ a)) (eval τ ρ).
Proof.
  intros Hρ Ha. apply eval_ren_mut.
  - intros [| x]; simpl; auto.
  - intros x. simpl. auto.
Qed.

Lemma eval_subst_mut :
  ∀ Δ₁ κ (τ : typ κ Δ₁) Δ₂ (s : TSub Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
    CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eval (s _ x eq_refl) ρ)) →
    CR κ (eval (tbind s τ) ρ) (eval τ ρ').
Proof.
  apply (type_mut
    (λ Δ₁ κ τ, ∀ Δ₂ (s : TSub Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
      CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eval (s _ x eq_refl) ρ)) →
      CR κ (eval (tbind s τ) ρ) (eval τ ρ'))
    (λ Δ₁ ψ, ∀ Δ₂ (s : TSub Δ₁ Δ₂) Δ' (ρ : Env Δ₂ Δ') (ρ' : Env Δ₁ Δ'),
      CRenv ρ ρ → (∀ x, CR (Δ₁ x) (ρ' x) (eval (s _ x eq_refl) ρ)) →
      evalC (cbind s ψ) ρ = evalC ψ ρ')).
  - intros Δ κ x EQ Δ₂ s Δ' ρ ρ' Hρ H. destruct EQ. simpl. apply CR_sym, H.
  - intros Δ κₐ κᵣ τ IH Δ₂ s Δ' ρ ρ' Hρ H.
    assert (Hρ' : CRenv ρ' ρ') by (intro x; eapply CR_refl_l; apply H).
    split; [| split].
    + intros Δ'' δ₁ δ₂ x y Hδ Hxy. simpl. apply IH.
      * apply CRenv_ext; [apply CRenv_ren; auto | eapply CR_refl_l; eauto].
      * intros [| z]; simpl; [apply CR_sym; auto |].
        eapply CR_trans; [apply renSem_CR; [symmetry; apply Hδ | apply H] |].
        eapply CR_trans; [apply eval_ren_sem; auto |].
        apply CR_sym. apply eval_shift; [apply CRenv_ren; auto | eapply CR_refl_l; eauto].
    + pose proof (lam_CR' (tbind (s ↑) τ) _ ρ ρ Hρ) as [_ [U _]]; exact U.
    + pose proof (lam_CR' τ _ ρ' ρ' Hρ') as [_ [U _]]; exact U.
  - intros Δ κₐ κᵣ σ IHσ τ IHτ Δ₂ s Δ' ρ ρ' Hρ H. simpl.
    apply (IHσ _ _ _ _ _ Hρ H); [reflexivity |]. apply IHτ; auto.
  - intros; simpl; apply reflect_CR.
  - intros Δ ψ IHψ τ IHτ Δ₂ s Δ' ρ ρ' Hρ H. simpl. f_equal; [apply IHψ | apply IHτ]; auto.
  - intros Δ ψ IHψ τ IHτ Δ₂ s Δ' ρ ρ' Hρ H. simpl. f_equal; [apply IHψ | apply IHτ]; auto.
  - intros Δ κ a IHa b IHb Δ₂ s Δ' ρ ρ' Hρ H. simpl. f_equal; apply reify_CR; auto.
Qed.

(* ===================== Pure βη equality ===================== *)

Inductive teq : ∀ Δ κ, typ κ Δ → typ κ Δ → Prop :=
| teq_refl Δ κ τ : teq Δ κ τ τ
| teq_sym Δ κ τ₁ τ₂ : teq Δ κ τ₁ τ₂ → teq Δ κ τ₂ τ₁
| teq_trans Δ κ τ₁ τ₂ τ₃ : teq Δ κ τ₁ τ₂ → teq Δ κ τ₂ τ₃ → teq Δ κ τ₁ τ₃
| teq_lam Δ κₐ κᵣ (τ₁ τ₂ : typ κᵣ (extC κₐ Δ)) :
    teq _ _ τ₁ τ₂ → teq Δ (κₐ ⇒ κᵣ) (t_lam τ₁) (t_lam τ₂)
| teq_app Δ κₐ κᵣ (σ₁ σ₂ : typ (κₐ ⇒ κᵣ) Δ) τ₁ τ₂ :
    teq Δ _ σ₁ σ₂ → teq Δ κₐ τ₁ τ₂ → teq Δ κᵣ (t_app σ₁ τ₁) (t_app σ₂ τ₂)
| teq_carr Δ κ a₁ a₂ b₁ b₂ τ₁ τ₂ :
    teq Δ κ a₁ a₂ → teq Δ κ b₁ b₂ → teq Δ ⋆ τ₁ τ₂ →
    teq Δ ⋆ (t_carr (c_eq κ a₁ b₁) τ₁) (t_carr (c_eq κ a₂ b₂) τ₂)
| teq_cprod Δ κ a₁ a₂ b₁ b₂ τ₁ τ₂ :
    teq Δ κ a₁ a₂ → teq Δ κ b₁ b₂ → teq Δ ⋆ τ₁ τ₂ →
    teq Δ ⋆ (t_cprod (c_eq κ a₁ b₁) τ₁) (t_cprod (c_eq κ a₂ b₂) τ₂)
| teq_beta Δ κₐ κᵣ (τ : typ κᵣ (extC κₐ Δ)) (σ : typ κₐ Δ) :
    teq Δ κᵣ (t_app (t_lam τ) σ) (subst τ σ)
| teq_eta Δ κₐ κᵣ (τ : typ (κₐ ⇒ κᵣ) Δ) :
    teq Δ _ τ (t_lam (t_app (shift τ) (t_var κₐ (VZ : dom (extC κₐ Δ)) eq_refl))).

Lemma CRenv_sym {Δ Δ'} (ρ ρ' : Env Δ Δ') : CRenv ρ ρ' → CRenv ρ' ρ.
Proof. intros H x; apply CR_sym; auto. Qed.

Theorem completeness {Δ κ} (τ₁ τ₂ : typ κ Δ) (H : teq Δ κ τ₁ τ₂) :
  ∀ Δ' (ρ ρ' : Env Δ Δ'), CRenv ρ ρ' → CR κ (eval τ₁ ρ) (eval τ₂ ρ').
Proof.
  induction H; intros Δ' ρ ρ' Hρ.
  - apply eval_CR; auto.
  - apply CR_sym, IHteq, CRenv_sym; auto.
  - eapply CR_trans; [apply IHteq1, (CRenv_refl_l _ _ Hρ) | apply IHteq2; auto].
  - split; [| split].
    + intros Δ'' δ₁ δ₂ x y Hδ Hxy. simpl. apply IHteq.
      apply CRenv_ext; [apply CRenv_ren |]; auto.
    + pose proof (lam_CR' τ₁ _ ρ ρ (CRenv_refl_l _ _ Hρ)) as [_ [U _]]; exact U.
    + pose proof (lam_CR' τ₂ _ ρ' ρ' (CRenv_refl_r _ _ Hρ)) as [_ [U _]]; exact U.
  - simpl. apply IHteq1; [auto | reflexivity |]. apply IHteq2; auto.
  - simpl. f_equal; [f_equal; apply reify_CR; [apply IHteq1 | apply IHteq2]; auto | apply IHteq3; auto].
  - simpl. f_equal; [f_equal; apply reify_CR; [apply IHteq1 | apply IHteq2]; auto | apply IHteq3; auto].
  - simpl. apply CR_sym. unfold subst, bind, BindT.
    apply eval_subst_mut; [eapply CRenv_refl_r; eauto |].
    intros [| z]; simpl.
    + apply eval_CR; auto.
    + apply renSem_id; auto.
  - assert (Hρρ := CRenv_refl_l _ _ Hρ). assert (Hρ'ρ' := CRenv_refl_r _ _ Hρ).
    split; [| split].
    + intros Δ'' δ₁ δ₂ x y Hδ Hxy. simpl.
      assert (Hyy : CR κₐ y y) by (eapply CR_refl_r; eauto).
      assert (HF : CR (κₐ ⇒ κᵣ) (renSem (κₐ ⇒ κᵣ) δ₂ (eval τ ρ'))
                       (eval (shift τ : typ _ (extC κₐ Δ)) (extEnv (renEnv δ₂ ρ') y))).
      { eapply CR_trans; [apply eval_ren_sem; auto |].
        apply CR_sym, eval_shift; auto. apply CRenv_ren; auto. }
      eapply CR_trans; [| apply HF; [reflexivity | exact Hyy]]. simpl.
      apply (proj1 (eval_CR τ _ _ Hρ)); [intros; simpl; auto | exact Hxy].
    + pose proof (eval_CR τ _ _ Hρρ) as [_ [U _]]; exact U.
    + pose proof (lam_CR' (t_app (shift τ) (t_var κₐ (VZ : dom (extC κₐ Δ)) eq_refl)) _ ρ' ρ' Hρ'ρ') as [_ [U _]]; exact U.
Qed.

Lemma teq_ren {Δ κ} (τ₁ τ₂ : typ κ Δ) (H : teq Δ κ τ₁ τ₂) :
  ∀ Δ' (δ : TArr Δ Δ'), teq Δ' κ (tmap δ τ₁) (tmap δ τ₂).
Proof.
  induction H; intros; simpl.
  - apply teq_refl.
  - apply teq_sym; auto.
  - eapply teq_trans; eauto.
  - apply teq_lam; auto.
  - apply teq_app; auto.
  - apply teq_carr; auto.
  - apply teq_cprod; auto.
  - rewrite map_subst. apply teq_beta.
  - rewrite map_lift_shift. apply teq_eta.
Qed.

Inductive ceq {Δ} : constr Δ → constr Δ → Prop :=
| ceq_eq κ a₁ a₂ b₁ b₂ : teq Δ κ a₁ a₂ → teq Δ κ b₁ b₂ → ceq (c_eq κ a₁ b₁) (c_eq κ a₂ b₂).

Lemma teq_carr' {Δ} ψ₁ ψ₂ τ₁ τ₂ : @ceq Δ ψ₁ ψ₂ → teq Δ ⋆ τ₁ τ₂ → teq Δ ⋆ (t_carr ψ₁ τ₁) (t_carr ψ₂ τ₂).
Proof. destruct 1; intros; apply teq_carr; auto. Qed.
Lemma teq_cprod' {Δ} ψ₁ ψ₂ τ₁ τ₂ : @ceq Δ ψ₁ ψ₂ → teq Δ ⋆ τ₁ τ₂ → teq Δ ⋆ (t_cprod ψ₁ τ₁) (t_cprod ψ₂ τ₂).
Proof. destruct 1; intros; apply teq_cprod; auto. Qed.

Fixpoint SR κ {Δ} : typ κ Δ → Sem κ Δ → Prop :=
  match κ return typ κ Δ → Sem κ Δ → Prop with
  | ⋆ => λ τ a, teq Δ ⋆ τ (embNf a)
  | κ₁ ⇒ κ₂ => λ τ f, ∀ Δ' (δ : TArr Δ Δ') σ a, SR κ₁ σ a → SR κ₂ (t_app (tmap δ τ) σ) (f Δ' δ a)
  end.

Lemma SR_teq κ : ∀ Δ (τ τ' : typ κ Δ) a, SR κ τ a → teq Δ κ τ τ' → SR κ τ' a.
Proof.
  induction κ as [| κ₁ IH1 κ₂ IH2]; simpl; intros.
  - eapply teq_trans; [apply teq_sym |]; eauto.
  - eapply IH2; [apply H; eauto |]. apply teq_app; [apply teq_ren; auto | apply teq_refl].
Qed.

Lemma SR_ren κ : ∀ Δ Δ' (δ : TArr Δ Δ') (τ : typ κ Δ) a, SR κ τ a → SR κ (tmap δ τ) (renSem κ δ a).
Proof.
  destruct κ as [| κ₁ κ₂]; simpl; intros.
  - rewrite embNf_ren. apply teq_ren; auto.
  - rewrite (tmap_comp _ _ _ (compA δ0 δ)) by reflexivity. apply H; auto.
Qed.

Lemma SR_RR κ :
  (∀ Δ (τ : typ κ Δ) (n : ne Δ κ), teq Δ κ τ (embNe n) → SR κ τ (reflect κ n)) ∧
  (∀ Δ (τ : typ κ Δ) a, SR κ τ a → teq Δ κ τ (embNf (reify κ a))).
Proof.
  induction κ as [| κ₁ [IHa1 IHb1] κ₂ [IHa2 IHb2]]; simpl.
  - split; intros; auto.
  - split.
    + intros Δ τ n Hτ Δ' δ σ a Hσ. apply IHa2. simpl.
      rewrite embNe_ren. apply teq_app; [apply teq_ren; auto | apply IHb1; auto].
    + intros Δ τ f Hf. eapply teq_trans; [apply teq_eta |]. apply teq_lam.
      apply IHb2. apply Hf. apply IHa1. apply teq_refl.
Qed.

Lemma reflect_SR {κ Δ} (τ : typ κ Δ) (n : ne Δ κ) : teq Δ κ τ (embNe n) → SR κ τ (reflect κ n).
Proof. apply SR_RR. Qed.
Lemma reify_SR {κ Δ} (τ : typ κ Δ) a : SR κ τ a → teq Δ κ τ (embNf (reify κ a)).
Proof. apply SR_RR. Qed.

Definition envSR {Δ Δ'} (s : TSub Δ Δ') (ρ : Env Δ Δ') := ∀ x, SR (Δ x) (s (Δ x) x eq_refl) (ρ x).

Lemma fundamental_SR :
  ∀ Δ κ (τ : typ κ Δ) Δ' (s : TSub Δ Δ') (ρ : Env Δ Δ'), envSR s ρ → SR κ (tbind s τ) (eval τ ρ).
Proof.
  apply (type_mut
    (λ Δ κ τ, ∀ Δ' (s : TSub Δ Δ') (ρ : Env Δ Δ'), envSR s ρ → SR κ (tbind s τ) (eval τ ρ))
    (λ Δ ψ, ∀ Δ' (s : TSub Δ Δ') (ρ : Env Δ Δ'), envSR s ρ → ceq (cbind s ψ) (embNc (evalC ψ ρ)))).
  - intros Δ κ x EQ Δ' s ρ H. destruct EQ. apply H.
  - intros Δ κₐ κᵣ τ IH Δ' s ρ H. simpl. intros Δ'' δ σ a Hσ.
    eapply SR_teq; [| apply teq_sym, teq_beta].
    unfold subst, bind, BindT.
    rewrite (tmap_bind _ _ _ (Intrinsic.Build_Sub _ _ _ _ _ (λ u x p, tmap (δ ↑) ((s ↑ : TSub (extC κₐ Δ) (extC κₐ Δ')) u x p)))) by reflexivity.
    rewrite (tbind_comp _ _ _ (Intrinsic.Build_Sub _ _ _ _ _
                (λ u x p, tbind (mk_subst σ : TSub (extC κₐ Δ'') Δ'') (tmap (δ ↑) ((s ↑ : TSub (extC κₐ Δ) (extC κₐ Δ')) u x p))))) by reflexivity.
    apply IH. intros [| y]; simpl; auto.
    change (SR (Δ y) (subst (tmap (δ ↑) (shift (s (Δ y) y eq_refl) : typ _ (extC κₐ Δ'))) σ)
               (renSem (Δ y) δ (ρ y))).
    rewrite map_lift_shift, shift_subst. apply SR_ren; auto.
  - intros Δ κₐ κᵣ σ IHσ τ IHτ Δ' s ρ H. simpl.
    pose proof (IHσ _ _ _ H Δ' (idA Δ') _ _ (IHτ _ _ _ H)) as HH.
    rewrite (tmap_id _ (idA Δ')) in HH by reflexivity. exact HH.
  - intros Δ κ c Δ' s ρ H. simpl. apply reflect_SR. apply teq_refl.
  - intros Δ ψ IHψ τ IHτ Δ' s ρ H. simpl. apply teq_carr'; [apply IHψ | apply IHτ]; auto.
  - intros Δ ψ IHψ τ IHτ Δ' s ρ H. simpl. apply teq_cprod'; [apply IHψ | apply IHτ]; auto.
  - intros Δ κ a IHa b IHb Δ' s ρ H. simpl. constructor; apply reify_SR; auto.
Qed.

Definition idEnv (Δ : Ctx kind) : Env Δ Δ := λ x, reflect (Δ x) (ne_var (Δ x) x eq_refl).

Definition nf_of {Δ κ} (τ : typ κ Δ) : nf Δ κ := reify κ (eval τ (idEnv Δ)).

Lemma idEnv_CR Δ : CRenv (idEnv Δ) (idEnv Δ).
Proof. intros x. apply reflect_CR. Qed.

Theorem soundness_nf {Δ κ} (τ : typ κ Δ) : teq Δ κ τ (embNf (nf_of τ)).
Proof.
  unfold nf_of. apply reify_SR.
  pose proof (fundamental_SR Δ κ τ Δ (idSub Δ) (idEnv Δ)) as H.
  rewrite tbind_id in H by reflexivity. apply H.
  intros x. apply reflect_SR. apply teq_refl.
Qed.

Theorem completeness_nf {Δ κ} (τ₁ τ₂ : typ κ Δ) : teq Δ κ τ₁ τ₂ → nf_of τ₁ = nf_of τ₂.
Proof.
  intros H. unfold nf_of. apply reify_CR. apply completeness; auto. apply idEnv_CR.
Qed.

Lemma teq_nf {Δ κ} (τ₁ τ₂ : typ κ Δ) : nf_of τ₁ = nf_of τ₂ → teq Δ κ τ₁ τ₂.
Proof.
  intros H. eapply teq_trans; [apply soundness_nf |]. rewrite H.
  apply teq_sym, soundness_nf.
Qed.

(* ===================== Consistency ===================== *)

Fixpoint ne_head {Δ κ} (n : ne Δ κ) : option {k : kind & tctor k} :=
  match n with
  | ne_var _ _ _ => None
  | ne_ctor c => Some (existT _ _ c)
  | ne_app n _ => ne_head n
  end.

Fixpoint nf_head {Δ κ} (m : nf Δ κ) : option {k : kind & tctor k} :=
  match m with
  | nf_ne n => ne_head n
  | nf_lam b => nf_head b
  | _ => None
  end.

Lemma ne_head_ren {Δ κ} (n : ne Δ κ) : ∀ Δ' (δ : TArr Δ Δ'), ne_head (renNe δ n) = ne_head n.
Proof. induction n; intros; simpl; auto. Qed.

Lemma nf_head_reflect κ : ∀ Δ (n : ne Δ κ), nf_head (reify κ (reflect κ n)) = ne_head n.
Proof.
  induction κ as [| κ₁ IH1 κ₂ IH2]; intros; simpl; auto.
  rewrite IH2. simpl. apply ne_head_ren.
Qed.

Lemma ctd_eval {Δ κ} (σ : typ κ Δ) {κ'} (c : tctor κ') (H : tctd σ c) :
  ∃ n : ne Δ κ, ne_head n = Some (existT _ _ c) ∧ CR κ (eval σ (idEnv Δ)) (reflect κ n).
Proof.
  induction H as [κ c | κ κₐ κ' σ τ c H IH].
  - exists (ne_ctor c); split; [reflexivity | apply reflect_CR].
  - destruct IH as (n & Hn & HCR).
    exists (ne_app n (nf_of τ)). split; [simpl; auto |].
    simpl. eapply CR_trans; [apply HCR; [reflexivity | apply eval_CR, idEnv_CR] |].
    simpl. rewrite (renNe_id n (idA Δ)) by reflexivity. apply reflect_CR.
Qed.

(* Injectivity of renaming *)
Definition nf_body {Δ κₐ κᵣ} (m : nf Δ (κₐ ⇒ κᵣ)) : nf (extC κₐ Δ) κᵣ :=
  match m in nf _ k return match k with κₐ ⇒ κᵣ => nf (extC κₐ Δ) κᵣ | ⋆ => unit end with
  | nf_lam b => b
  | _ => tt
  end.

Combined Scheme nenfnc_mut from ne_mut, nf_mut, nc_mut.

Ltac kinjs := repeat match goal with Hx : existT _ _ _ = existT _ _ _ |- _ => apply kinj in Hx end.
Lemma ren_inj_mut : ∀ Δ,
  (∀ κ (n : ne Δ κ) Δ' (δ : TArr Δ Δ') n', (∀ x y, δ x = δ y → x = y) → renNe δ n = renNe δ n' → n = n') ∧
  (∀ κ (n : nf Δ κ) Δ' (δ : TArr Δ Δ') n', (∀ x y, δ x = δ y → x = y) → renNf δ n = renNf δ n' → n = n') ∧
  (∀ (ψ : nc Δ) Δ' (δ : TArr Δ Δ') ψ', (∀ x y, δ x = δ y → x = y) → renNc δ ψ = renNc δ ψ' → ψ = ψ').
Proof.
  match goal with |- ∀ Δ, (∀ κ n, @?P Δ κ n) ∧ (∀ κ m, @?Q Δ κ m) ∧ (∀ ψ, @?R Δ ψ) =>
    apply (nenfnc_mut P Q R) end.
  - intros Δ κ x EQ Δ' δ n' Hδ H. destruct n'; simpl in H; try discriminate.
    injection H as H1. apply nvar_irr. auto.
  - intros Δ κ c Δ' δ n' Hδ H. destruct n'; simpl in H; try discriminate.
    injection H as H1. apply kinj in H1. subst. reflexivity.
  - intros Δ κₐ κᵣ n IHn m IHm Δ' δ n' Hδ H. destruct n'; simpl in H; try discriminate.
    injection H; intros; subst; kinjs; f_equal; eauto.
  - intros Δ n IHn Δ' δ n' Hδ H.
    refine (match n' as n'' in nf _ k return (match k return nf Δ k → Prop with
        | ⋆ => λ n', renNf δ (nf_ne n) = renNf δ n' → nf_ne n = n' | _ => λ _, True end) n'' with
      | nf_ne n' => _ | nf_lam _ => I | nf_carr _ _ => _ | nf_cprod _ _ => _ end H);
      simpl; intros HH; try discriminate.
    injection HH as HH. f_equal; eauto.
  - intros Δ κₐ κᵣ b IHb Δ' δ n' Hδ H.
    assert (n' = nf_lam (nf_body n')) as E.
    { refine (match n' as n'' in nf _ k return (match k return nf Δ k → Prop with
        | κa ⇒ κr => λ n', n' = nf_lam (nf_body n') | ⋆ => λ _, True end) n'' with
      | nf_lam _ => eq_refl | _ => I end). }
    rewrite E in H; rewrite E. simpl in H. apply (f_equal nf_body) in H. simpl in H.
    f_equal. eapply IHb; [| exact H].
    intros [| x] [| y]; simpl; intros E2; try discriminate; auto.
    injection E2 as E2. f_equal; auto.
  - intros Δ ψ IHψ τ IHτ Δ' δ n' Hδ H.
    refine (match n' as n'' in nf _ k return (match k return nf Δ k → Prop with
        | ⋆ => λ n', renNf δ (nf_carr ψ τ) = renNf δ n' → nf_carr ψ τ = n' | _ => λ _, True end) n'' with
      | nf_ne n' => _ | nf_lam _ => I | nf_carr _ _ => _ | nf_cprod _ _ => _ end H);
      simpl; intros HH; try discriminate.
    injection HH as HH1 HH2. f_equal; eauto.
  - intros Δ ψ IHψ τ IHτ Δ' δ n' Hδ H.
    refine (match n' as n'' in nf _ k return (match k return nf Δ k → Prop with
        | ⋆ => λ n', renNf δ (nf_cprod ψ τ) = renNf δ n' → nf_cprod ψ τ = n' | _ => λ _, True end) n'' with
      | nf_ne n' => _ | nf_lam _ => I | nf_carr _ _ => _ | nf_cprod _ _ => _ end H);
      simpl; intros HH; try discriminate.
    injection HH as HH1 HH2. f_equal; eauto.
  - intros Δ κ a IHa b IHb Δ' δ ψ' Hδ H. destruct ψ'; simpl in H.
    injection H; intros; subst; kinjs; f_equal; eauto.
Qed.

Lemma renNe_inj {Δ κ} (n n' : ne Δ κ) {Δ'} (δ : TArr Δ Δ') :
  (∀ x y, δ x = δ y → x = y) → renNe δ n = renNe δ n' → n = n'.
Proof. apply ren_inj_mut. Qed.

Lemma reflect_inj κ : ∀ Δ (n₁ n₂ : ne Δ κ), reify κ (reflect κ n₁) = reify κ (reflect κ n₂) → n₁ = n₂.
Proof.
  induction κ as [| κ₁ IH1 κ₂ IH2]; simpl; intros Δ n₁ n₂ H.
  - injection H; auto.
  - apply (f_equal nf_body) in H. simpl in H. apply IH2 in H.
    injection H; intros; kinjs.
    eapply renNe_inj; [| eassumption].
    intros x y E. injection E; auto.
Qed.

Lemma app_nf {Δ κₐ κᵣ} (σ : typ (κₐ ⇒ κᵣ) Δ) (n : ne Δ (κₐ ⇒ κᵣ)) τ :
  CR (κₐ ⇒ κᵣ) (eval σ (idEnv Δ)) (reflect (κₐ ⇒ κᵣ) n) →
  nf_of (t_app σ τ) = reify κᵣ (reflect κᵣ (ne_app n (nf_of τ))).
Proof.
  intros HCR. unfold nf_of. simpl. apply reify_CR.
  eapply CR_trans; [apply HCR; [reflexivity | apply eval_CR, idEnv_CR] |].
  simpl. rewrite (renNe_id n (idA Δ)) by reflexivity. apply reflect_CR.
Qed.

Lemma ctd_nf {Δ κ} (σ : typ κ Δ) {κ'} (c : tctor κ') (H : tctd σ c) :
  nf_head (nf_of σ) = Some (existT _ _ c).
Proof.
  destruct (ctd_eval σ c H) as (n & Hn & HCR).
  unfold nf_of. rewrite (reify_CR _ _ HCR), nf_head_reflect. auto.
Qed.

Lemma app_inj_nf {Δ κₐ κᵣ} (σ₁ σ₂ : typ (κₐ ⇒ κᵣ) Δ) τ₁ τ₂ {κ₁ κ₂} (c₁ : tctor κ₁) (c₂ : tctor κ₂) :
  tctd σ₁ c₁ → tctd σ₂ c₂ → nf_of (t_app σ₁ τ₁) = nf_of (t_app σ₂ τ₂) →
  nf_of σ₁ = nf_of σ₂ ∧ nf_of τ₁ = nf_of τ₂.
Proof.
  intros H1 H2 H.
  destruct (ctd_eval σ₁ c₁ H1) as (n₁ & _ & HCR1).
  destruct (ctd_eval σ₂ c₂ H2) as (n₂ & _ & HCR2).
  rewrite (app_nf _ _ _ HCR1), (app_nf _ _ _ HCR2) in H.
  apply reflect_inj in H. injection H; intros; kinjs. subst.
  split; auto. unfold nf_of. rewrite (reify_CR _ _ HCR1), (reify_CR _ _ HCR2). reflexivity.
Qed.

Definition CInv {Δ} (ψ : constr Δ) : Prop :=
  match ψ with c_eq κ a b => teq Δ κ a b end.

Theorem nil_inv {Δ} (Ψ : list (constr Δ)) ψ (H : Ψ ⊩ ψ) : Ψ = nil → CInv ψ.
Proof.
  induction H; intros HΨ; simpl.
  - subst. destruct HIn.
  - rewrite (kUIP _ _ EQ₁ EQ₂). apply teq_refl.
  - apply teq_lam. apply IHtproves_i. subst. reflexivity.
  - apply teq_app; [apply IHtproves_i1 | apply IHtproves_i2]; auto.
  - apply teq_refl.
  - destruct ψ. apply teq_carr; [apply teq_refl | apply teq_refl | apply IHtproves_i; auto].
  - destruct ψ. apply teq_cprod; [apply teq_refl | apply teq_refl | apply IHtproves_i; auto].
  - apply teq_sym; apply IHtproves_i; auto.
  - eapply teq_trans; [apply IHtproves_i1 | apply IHtproves_i2]; auto.
  - apply teq_eta.
  - apply teq_beta.
  - apply teq_nf. apply completeness_nf in IHtproves_i; auto.
    exact (proj2 (app_inj_nf σ₁ σ₂ τ₁ τ₂ c c HI₁ HI₂ IHtproves_i)).
  - apply teq_nf. apply completeness_nf in IHtproves_i; auto.
    exact (proj1 (app_inj_nf σ₁ σ₂ τ₁ τ₂ c c HI₁ HI₂ IHtproves_i)).
  - apply teq_nf. apply completeness_nf in IHtproves_i; auto.
    unfold nf_of in *. simpl in *. injection IHtproves_i; auto.
  - apply teq_nf. apply completeness_nf in IHtproves_i; auto.
    unfold nf_of in *. simpl in *. injection IHtproves_i; auto.
  - specialize (IHtproves_i1 HΨ). specialize (IHtproves_i2 HΨ).
    apply completeness_nf in IHtproves_i1.
    unfold nf_of in *. simpl in *. injection IHtproves_i1 as E _.
    destruct ψ₁ as [κ₁ a₁ b₁], ψ₂ as [κ₂ a₂ b₂]. simpl in *.
    injection E; intros; subst; kinjs.
    apply completeness_nf in IHtproves_i2. apply teq_nf. unfold nf_of in *. congruence.
  - specialize (IHtproves_i1 HΨ). specialize (IHtproves_i2 HΨ).
    apply completeness_nf in IHtproves_i1.
    unfold nf_of in *. simpl in *. injection IHtproves_i1 as E _.
    destruct ψ₁ as [κ₁ a₁ b₁], ψ₂ as [κ₂ a₂ b₂]. simpl in *.
    injection E; intros; subst; kinjs.
    apply completeness_nf in IHtproves_i2. apply teq_nf. unfold nf_of in *. congruence.
Qed.

Lemma nil_teq {Δ κ} (τ₁ τ₂ : typ κ Δ) : nil ⊩ c_eq κ τ₁ τ₂ → nf_of τ₁ = nf_of τ₂.
Proof. intros H. apply completeness_nf. apply (nil_inv _ _ H eq_refl). Qed.

Lemma some_inj {A} (x y : A) : Some x = Some y → x = y.
Proof. intros E; injection E; auto. Qed.

Lemma nil_ctd {Δ κ} (τ₁ τ₂ : typ κ Δ) {κ₁ κ₂} (c₁ : tctor κ₁) (c₂ : tctor κ₂) :
  nil ⊩ c_eq κ τ₁ τ₂ → tctd τ₁ c₁ → tctd τ₂ c₂ → existT _ κ₁ c₁ = existT _ κ₂ c₂.
Proof.
  intros H H1 H2. apply nil_teq in H.
  apply ctd_nf in H1, H2. rewrite H in H1. rewrite H1 in H2. apply some_inj in H2. exact H2.
Qed.

Lemma nil_carr_ctd {Δ} ψ τ σ {κ} (c : tctor κ) :
  nil ⊩ c_eq ⋆ (t_carr ψ τ) σ → @tctd Δ ⋆ σ κ c → False.
Proof.
  intros H H1. apply nil_teq in H. apply ctd_nf in H1. rewrite <- H in H1.
  unfold nf_of in H1. simpl in H1. discriminate.
Qed.

Lemma nil_cprod_ctd {Δ} ψ τ σ {κ} (c : tctor κ) :
  nil ⊩ c_eq ⋆ (t_cprod ψ τ) σ → @tctd Δ ⋆ σ κ c → False.
Proof.
  intros H H1. apply nil_teq in H. apply ctd_nf in H1. rewrite <- H in H1.
  unfold nf_of in H1. simpl in H1. discriminate.
Qed.

Lemma nil_carr_cprod {Δ} ψ₁ τ₁ ψ₂ τ₂ :
  nil ⊩ c_eq ⋆ (t_carr ψ₁ τ₁) (@t_cprod Δ ψ₂ τ₂) → False.
Proof.
  intros H. apply nil_teq in H. unfold nf_of in H. simpl in H. discriminate.
Qed.

Lemma cdiscr_neq {κ} (c₁ c₂ : tctor κ) : cdiscr c₁ c₂ → c₁ ≠ c₂.
Proof. destruct 1; discriminate. Qed.

Lemma cdiscrK_neq {κ₁ κ₂} (c₁ : tctor κ₁) (c₂ : tctor κ₂) :
  cdiscrK c₁ c₂ → existT _ κ₁ c₁ ≠ existT _ κ₂ c₂.
Proof.
  intros H E. assert (κ₁ = κ₂) by (apply (f_equal (@projT1 _ _)) in E; auto). subst.
  apply kinj in E. subst. unfold cdiscrK in H.
  destruct (eq_dec κ₂ κ₂) as [e | n]; [| auto].
  rewrite (kUIP _ _ e eq_refl) in H. simpl in H. eapply cdiscr_neq; eauto.
Qed.

Theorem nil_consistent {Δ} (ψ : constr Δ) : nil ⊩ ψ → tdiscr ψ → False.
Proof.
  intros H HD. destruct HD.
  - eapply cdiscrK_neq; [eassumption |]. eapply nil_ctd; eauto.
  - eapply nil_carr_ctd; eauto.
  - eapply nil_carr_ctd; [apply tpi_symm |]; eauto.
  - eapply nil_cprod_ctd; eauto.
  - eapply nil_cprod_ctd; [apply tpi_symm |]; eauto.
  - eapply nil_carr_cprod; eauto.
  - eapply nil_carr_cprod. apply tpi_symm. eauto.
Qed.


(* ===================== Typing metatheory ===================== *)

Scheme typing_expr_mut := Minimality for typing_expr Sort Prop
  with typing_val_mut := Minimality for typing_val Sort Prop.
Combined Scheme typing_mut from typing_expr_mut, typing_val_mut.

Ltac typ_ind := match goal with |- ∀ V Δ Ψ Γ, (∀ e τ, _ → @?P V Δ Ψ Γ e τ) ∧ (∀ v τ, _ → @?Q V Δ Ψ Γ v τ) =>
  apply (typing_mut P Q) end.

(* Term renaming *)
Lemma ren_hyp_ext {V W : Set} {Δ} (f : Binding.Set.Arr V W) (Γ : V → typ ⋆ Δ) (Γ' : W → typ ⋆ Δ) τ :
  (∀ x, Γ' (f x) = Γ x) → ∀ x, (Γ' ▹ τ) ((f ↑) x) = (Γ ▹ τ) x.
Proof. intros H [| x]; simpl; auto. Qed.

Lemma ren_hyp_shift {V W : Set} {Δ} κ (f : Binding.Set.Arr V W) (Γ : V → typ ⋆ Δ) (Γ' : W → typ ⋆ Δ) :
  (∀ x, Γ' (f x) = Γ x) → ∀ x, (shift • Γ' : W → typ ⋆ (extC κ Δ)) (f x) = (shift • Γ) x.
Proof. intros H x; simpl; rewrite H; auto. Qed.

Hint Resolve ren_hyp_ext ren_hyp_shift : typ_hints.

Lemma typing_ren_mut : ∀ V Δ Ψ Γ,
  (∀ (e : expr V) τ, Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ →
     ∀ W (f : Binding.Set.Arr V W) (Γ' : W → typ ⋆ Δ), (∀ x, Γ' (f x) = Γ x) → Δ ∣ Ψ ∣ Γ' ⊢ₑ emap f e : τ) ∧
  (∀ (v : value V) τ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ →
     ∀ W (f : Binding.Set.Arr V W) (Γ' : W → typ ⋆ Δ), (∀ x, Γ' (f x) = Γ x) → Δ ∣ Ψ ∣ Γ' ⊢ᵥ vmap f v : τ).
Proof.
  typ_ind; intros; simpl; try solve [econstructor; eauto with typ_hints].
  apply T_var; rewrite H; auto.
Qed.

Lemma typing_ren_v {V W : Set} {Δ Ψ} (Γ : V → typ ⋆ Δ) (v : value V) τ (f : Binding.Set.Arr V W) (Γ' : W → typ ⋆ Δ) :
  Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → (∀ x, Γ' (f x) = Γ x) → Δ ∣ Ψ ∣ Γ' ⊢ᵥ vmap f v : τ.
Proof. intros; eapply typing_ren_mut; eauto. Qed.

(* Type substitution *)
Lemma tsub_hyp_ext {V : Set} {Δ Δ'} (ρ : TSub Δ Δ') (Γ : V → typ ⋆ Δ) (Γ' : V → typ ⋆ Δ') τ :
  (∀ x, Γ' x = tbind ρ (Γ x)) → ∀ x, (Γ' ▹ tbind ρ τ) x = tbind ρ ((Γ ▹ τ) x).
Proof. intros H [| x]; simpl; auto. Qed.

Lemma tsub_hyp_shift {V : Set} {Δ Δ'} κ (ρ : TSub Δ Δ') (Γ : V → typ ⋆ Δ) (Γ' : V → typ ⋆ Δ') :
  (∀ x, Γ' x = tbind ρ (Γ x)) →
  ∀ x, (shift • Γ' : V → typ ⋆ (extC κ Δ')) x = tbind (ρ ↑) ((shift • Γ : V → typ ⋆ (extC κ Δ)) x).
Proof. intros H x; simpl. rewrite H, bind_lift_shift. reflexivity. Qed.

Lemma tsub_hyp_Ψ {Δ Δ'} κ (ρ : TSub Δ Δ') (Ψ : list (constr Δ)) Ψ' :
  Ψ' = map (cbind ρ) Ψ → (map shift Ψ' : list (constr (extC κ Δ'))) = map (cbind (ρ ↑)) (map shift Ψ).
Proof. intros ->. symmetry. apply map_shift_bind. Qed.

Lemma tdiscr_bind {Δ} (ψ : constr Δ) : tdiscr ψ → ∀ Δ' (ρ : TSub Δ Δ'), tdiscr (cbind ρ ψ).
Proof.
  destruct 1; intros; simpl.
  - eapply td_ctd; eauto using tctd_bind.
  - eapply td_carr_ctd; eauto using tctd_bind.
  - eapply td_ctd_carr; eauto using tctd_bind.
  - eapply td_cprod_ctd; eauto using tctd_bind.
  - eapply td_ctd_cprod; eauto using tctd_bind.
  - eapply td_carr_cprod.
  - eapply td_cprod_carr.
Qed.

Lemma rel_app_bind {Δ κ} (A B : typ κ Δ) κ₂ σ₁ σ₂ :
  rel_app κ A B κ₂ σ₁ σ₂ → ∀ Δ' (ρ : TSub Δ Δ'), rel_app κ (tbind ρ A) (tbind ρ B) κ₂ (tbind ρ σ₁) (tbind ρ σ₂).
Proof. induction 1; intros; simpl; constructor; auto. Qed.

Lemma rel_app_rec_bind {Δ Δ' κ} (τ : typ κ (extC κ Δ)) (ρ : TSub Δ Δ') σ₁ σ₂ :
  rel_app κ (rec_type Δ κ τ) (subst τ (rec_type Δ κ τ)) ⋆ σ₁ σ₂ →
  rel_app κ (rec_type Δ' κ (tbind (ρ ↑) τ)) (subst (tbind (ρ ↑) τ) (rec_type Δ' κ (tbind (ρ ↑) τ))) ⋆
          (tbind ρ σ₁) (tbind ρ σ₂).
Proof.
  intros H. pose proof (rel_app_bind _ _ _ _ _ H Δ' ρ) as H'. rewrite bind_subst in H'. exact H'.
Qed.

Hint Resolve tsub_hyp_ext tsub_hyp_shift tsub_hyp_Ψ tdiscr_bind rel_app_rec_bind : typ_hints.

Lemma typing_tsub_mut : ∀ V Δ Ψ Γ,
  (∀ (e : expr V) τ, Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ →
     ∀ Δ' (ρ : TSub Δ Δ') Ψ' (Γ' : V → typ ⋆ Δ'), Ψ' = map (cbind ρ) Ψ → (∀ x, Γ' x = tbind ρ (Γ x)) →
       Δ' ∣ Ψ' ∣ Γ' ⊢ₑ e : tbind ρ τ) ∧
  (∀ (v : value V) τ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ →
     ∀ Δ' (ρ : TSub Δ Δ') Ψ' (Γ' : V → typ ⋆ Δ'), Ψ' = map (cbind ρ) Ψ → (∀ x, Γ' x = tbind ρ (Γ x)) →
       Δ' ∣ Ψ' ∣ Γ' ⊢ᵥ v : tbind ρ τ).
Proof.
  typ_ind; intros; simpl; try solve [econstructor; eauto with typ_hints].
  all: subst; simpl in *; try solve [econstructor; eauto with typ_hints].
  - eapply T_congE; [exact (tproves_subst _ _ H _ ρ) | eauto].
  - rewrite bind_subst. apply T_tapp. eauto.
  - eapply T_unpack; [eauto |]. rewrite <- bind_lift_shift.
    eapply H2; [apply tsub_hyp_Ψ; reflexivity |].
    intros [| x]; simpl; [reflexivity |]. rewrite H4, bind_lift_shift. reflexivity.
  - eapply T_cabort; [exact (tproves_subst _ _ H _ ρ) | apply tdiscr_bind; auto].
  - eapply T_capp; [exact (tproves_subst _ _ H _ ρ) | eauto].
  - eapply T_congV; [exact (tproves_subst _ _ H _ ρ) | eauto].
  - apply (T_pack _ _ _ κ (τ' := tbind ρ τ')). rewrite <- bind_subst. eauto.
  - eapply T_withC; [eauto | exact (tproves_subst _ _ H1 _ ρ)].
  - apply T_rec. eapply H0; [reflexivity |]. intros [| [| x]]; simpl; auto.
Qed.

Lemma typing_tsub_e {V : Set} {Δ Ψ} {Γ : V → typ ⋆ Δ} (e : expr V) τ {Δ'} (ρ : TSub Δ Δ') (Γ' : V → typ ⋆ Δ') :
  Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ → (∀ x, Γ' x = tbind ρ (Γ x)) → Δ' ∣ map (cbind ρ) Ψ ∣ Γ' ⊢ₑ e : tbind ρ τ.
Proof. intros; eapply typing_tsub_mut; eauto. Qed.

Lemma typing_shift_v {V : Set} {Δ Ψ} {Γ : V → typ ⋆ Δ} (v : value V) τ κ :
  Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → extC κ Δ ∣ map shift Ψ ∣ shift • Γ ⊢ᵥ v : shift τ.
Proof.
  intros H.
  assert (E : ∀ (t : typ ⋆ Δ), (shift t : typ ⋆ (extC κ Δ)) = tbind (renSub (mk_shift : TArr Δ (extC κ Δ))) t)
    by (intros; apply tmap_as_bind).
  rewrite E.
  replace (map shift Ψ) with (map (cbind (renSub (mk_shift : TArr Δ (extC κ Δ)))) Ψ).
  - eapply typing_tsub_mut; eauto; intros x; simpl; apply E.
  - apply map_ext. intros. symmetry. apply cmap_as_bind.
Qed.

(* Weakening of constraints *)
Lemma incl_map_shift {Δ} κ (Ψ Ψ' : list (constr Δ)) :
  incl Ψ Ψ' → incl (map shift Ψ : list (constr (extC κ Δ))) (map shift Ψ').
Proof. intros H x Hx. apply in_map_iff in Hx as (y & <- & Hy). apply in_map; auto. Qed.

Lemma incl_cons_both {A} (a : A) l l' : incl l l' → incl (a :: l) (a :: l').
Proof. intros H x [-> | Hx]; [left | right]; auto. Qed.

Hint Resolve incl_map_shift incl_cons_both tproves_weaken : typ_hints.

Lemma typing_weaken_mut : ∀ V Δ Ψ Γ,
  (∀ (e : expr V) τ, Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ → ∀ Ψ', incl Ψ Ψ' → Δ ∣ Ψ' ∣ Γ ⊢ₑ e : τ) ∧
  (∀ (v : value V) τ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → ∀ Ψ', incl Ψ Ψ' → Δ ∣ Ψ' ∣ Γ ⊢ᵥ v : τ).
Proof.
  typ_ind; intros; simpl; try solve [econstructor; eauto with typ_hints].
Qed.

Lemma typing_weaken_v {V : Set} {Δ Ψ} {Γ : V → typ ⋆ Δ} (v : value V) τ Ψ' :
  Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → incl Ψ Ψ' → Δ ∣ Ψ' ∣ Γ ⊢ᵥ v : τ.
Proof. intros; eapply typing_weaken_mut; eauto. Qed.

(* Cut for constraints *)
Lemma cut_hyp_shift {Δ} κ (Ψ Ψ₀ : list (constr Δ)) :
  (∀ φ, In φ Ψ → Ψ₀ ⊩ φ) → ∀ φ, In φ (map shift Ψ : list (constr (extC κ Δ))) → map shift Ψ₀ ⊩ φ.
Proof. intros H φ Hφ. apply in_map_iff in Hφ as (y & <- & Hy). apply tproves_shift; auto. Qed.

Lemma cut_hyp_cons {Δ} φ (Ψ Ψ₀ : list (constr Δ)) :
  (∀ φ, In φ Ψ → Ψ₀ ⊩ φ) → ∀ φ', In φ' (φ :: Ψ) → (φ :: Ψ₀) ⊩ φ'.
Proof.
  intros H φ' [<- | Hφ]; [apply tpi_ax; left; auto |].
  eapply tproves_weaken; [apply H; auto |]. intros x Hx; right; auto.
Qed.

Lemma tproves_cut' {Δ} (Ψ Ψ₀ : list (constr Δ)) ψ : (∀ φ, In φ Ψ → Ψ₀ ⊩ φ) → Ψ ⊩ ψ → Ψ₀ ⊩ ψ.
Proof. intros; eapply tproves_cut; eauto. Qed.

Hint Resolve cut_hyp_shift cut_hyp_cons tproves_cut' : typ_hints.

Lemma typing_cut_mut : ∀ V Δ Ψ Γ,
  (∀ (e : expr V) τ, Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ → ∀ Ψ₀, (∀ φ, In φ Ψ → Ψ₀ ⊩ φ) → Δ ∣ Ψ₀ ∣ Γ ⊢ₑ e : τ) ∧
  (∀ (v : value V) τ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → ∀ Ψ₀, (∀ φ, In φ Ψ → Ψ₀ ⊩ φ) → Δ ∣ Ψ₀ ∣ Γ ⊢ᵥ v : τ).
Proof.
  typ_ind; intros; simpl; try solve [econstructor; eauto with typ_hints].
Qed.

Lemma typing_cut_e {V : Set} {Δ Ψ} {Γ : V → typ ⋆ Δ} (e : expr V) τ φ :
  Δ ∣ φ :: Ψ ∣ Γ ⊢ₑ e : τ → Ψ ⊩ φ → Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ.
Proof.
  intros H Hφ. eapply typing_cut_mut; eauto.
  intros φ' [<- | Hφ']; auto. apply tpi_ax; auto.
Qed.

(* Term substitution *)
Lemma sub_hyp_ext {V W : Set} {Δ Ψ} (f : Binding.Set.Sub V W) (Γ : V → typ ⋆ Δ) (Γ' : W → typ ⋆ Δ) τ :
  (∀ x, Δ ∣ Ψ ∣ Γ' ⊢ᵥ f x : Γ x) → ∀ x, Δ ∣ Ψ ∣ Γ' ▹ τ ⊢ᵥ (f ↑) x : (Γ ▹ τ) x.
Proof.
  intros H [| x]; simpl.
  - apply T_var; reflexivity.
  - eapply typing_ren_v; [apply H | reflexivity].
Qed.

Lemma sub_hyp_shift {V W : Set} {Δ Ψ} κ (f : Binding.Set.Sub V W) (Γ : V → typ ⋆ Δ) (Γ' : W → typ ⋆ Δ) :
  (∀ x, Δ ∣ Ψ ∣ Γ' ⊢ᵥ f x : Γ x) →
  ∀ x, extC κ Δ ∣ map shift Ψ ∣ shift • Γ' ⊢ᵥ f x : (shift • Γ) x.
Proof. intros H x. apply typing_shift_v; auto. Qed.

Lemma sub_hyp_cons {V W : Set} {Δ Ψ} φ (f : Binding.Set.Sub V W) (Γ : V → typ ⋆ Δ) (Γ' : W → typ ⋆ Δ) :
  (∀ x, Δ ∣ Ψ ∣ Γ' ⊢ᵥ f x : Γ x) → ∀ x, Δ ∣ φ :: Ψ ∣ Γ' ⊢ᵥ f x : Γ x.
Proof. intros H x. eapply typing_weaken_v; eauto. intros y Hy; right; auto. Qed.

Hint Resolve sub_hyp_ext sub_hyp_shift sub_hyp_cons : typ_hints.

Lemma typing_subst_mut : ∀ V Δ Ψ Γ,
  (∀ (e : expr V) τ, Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ →
     ∀ W (f : Binding.Set.Sub V W) (Γ' : W → typ ⋆ Δ), (∀ x, Δ ∣ Ψ ∣ Γ' ⊢ᵥ f x : Γ x) → Δ ∣ Ψ ∣ Γ' ⊢ₑ ebind f e : τ) ∧
  (∀ (v : value V) τ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ →
     ∀ W (f : Binding.Set.Sub V W) (Γ' : W → typ ⋆ Δ), (∀ x, Δ ∣ Ψ ∣ Γ' ⊢ᵥ f x : Γ x) → Δ ∣ Ψ ∣ Γ' ⊢ᵥ vbind f v : τ).
Proof.
  typ_ind; intros; simpl; try solve [econstructor; eauto with typ_hints].
  match goal with EQ : _ x = τ |- _ => rewrite <- EQ end. auto.
Qed.


(* ===================== Inversion ===================== *)

Definition VInv {V : Set} {Δ} (Ψ : list (constr Δ)) (Γ : V → typ ⋆ Δ) (v : value V) (τ : typ ⋆ Δ) : Prop :=
  match v with
  | v_var x => True
  | v_unit => Ψ ⊩ c_eq ⋆ (t_ctor tc_unit) τ
  | v_lam e => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ▹ τ₁ ⊢ₑ e : τ₂ ∧ Ψ ⊩ c_eq ⋆ (τ₁ →ᵗ τ₂)%typ τ
  | v_pair v₁ v₂ => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ⊢ᵥ v₁ : τ₁ ∧ Δ ∣ Ψ ∣ Γ ⊢ᵥ v₂ : τ₂ ∧ Ψ ⊩ c_eq ⋆ (τ₁ × τ₂)%typ τ
  | v_inj L v => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ₁ ∧ Ψ ⊩ c_eq ⋆ (τ₁ + τ₂)%typ τ
  | v_inj R v => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ₂ ∧ Ψ ⊩ c_eq ⋆ (τ₁ + τ₂)%typ τ
  | v_tlam e => ∃ κ τ', extC κ Δ ∣ map shift Ψ ∣ shift • Γ ⊢ₑ e : τ' ∧ Ψ ⊩ c_eq ⋆ (∀ᵗ κ, τ')%typ τ
  | v_pack v => ∃ κ τ' σ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : subst τ' σ ∧ Ψ ⊩ c_eq ⋆ (∃ᵗ κ, τ')%typ τ
  | v_roll v => ∃ κ τ' σ₁ σ₂, rel_app κ (rec_type Δ κ τ') (subst τ' (rec_type Δ κ τ')) ⋆ σ₁ σ₂ ∧
                  Δ ∣ Ψ ∣ Γ ⊢ᵥ v : σ₂ ∧ Ψ ⊩ c_eq ⋆ σ₁ τ
  | v_lamC e => ∃ φ τ', Δ ∣ φ :: Ψ ∣ Γ ⊢ₑ e : τ' ∧ Ψ ⊩ c_eq ⋆ (φ →ᶜ τ')%typ τ
  | v_withC v => ∃ φ τ', Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ' ∧ Ψ ⊩ φ ∧ Ψ ⊩ c_eq ⋆ (φ ×ᶜ τ')%typ τ
  | v_fix e => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ▹ (τ₁ →ᵗ τ₂)%typ ▹ τ₁ ⊢ₑ e : τ₂ ∧ Ψ ⊩ c_eq ⋆ (τ₁ →ᵗ τ₂)%typ τ
  end.

Lemma val_inv {V : Set} {Δ Ψ} (Γ : V → typ ⋆ Δ) v τ : Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ → VInv Ψ Γ v τ.
Proof.
  induction 1; simpl; try (repeat eexists; eauto; apply tproves_refl).
  destruct v as [| | | | [] | | | | | |]; simpl in *; auto;
    repeat match goal with H : ∃ _, _ |- _ => destruct H end;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end;
    try (eapply tpi_trans; eauto; fail);
    try solve [repeat eexists; eauto; eapply tpi_trans; eauto].
  exists x, x0. split; [assumption | split; [assumption | eapply tpi_trans; [exact H3 | exact H]]].
Qed.

Definition EInv {V : Set} {Δ} (Ψ : list (constr Δ)) (Γ : V → typ ⋆ Δ) (e : expr V) (τ : typ ⋆ Δ) : Prop :=
  match e with
  | e_val v => Δ ∣ Ψ ∣ Γ ⊢ᵥ v : τ
  | e_bind e₁ e₂ => ∃ τ₁, Δ ∣ Ψ ∣ Γ ⊢ₑ e₁ : τ₁ ∧ Δ ∣ Ψ ∣ Γ ▹ τ₁ ⊢ₑ e₂ : τ
  | e_app v₁ v₂ => ∃ τ₁, Δ ∣ Ψ ∣ Γ ⊢ᵥ v₁ : (τ₁ →ᵗ τ)%typ ∧ Δ ∣ Ψ ∣ Γ ⊢ᵥ v₂ : τ₁
  | e_tapp v => ∃ κ τ' σ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (∀ᵗ κ, τ')%typ ∧ Ψ ⊩ c_eq ⋆ (subst τ' σ) τ
  | e_proj L v => ∃ τ₂, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (τ × τ₂)%typ
  | e_proj R v => ∃ τ₁, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (τ₁ × τ)%typ
  | e_abort v => Δ ∣ Ψ ∣ Γ ⊢ᵥ v : t_ctor tc_void
  | e_case v e₁ e₂ => ∃ τ₁ τ₂, Δ ∣ Ψ ∣ Γ ▹ τ₁ ⊢ₑ e₁ : τ ∧ Δ ∣ Ψ ∣ Γ ▹ τ₂ ⊢ₑ e₂ : τ ∧
                        Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (τ₁ + τ₂)%typ
  | e_unpack v e => ∃ κ τ₀, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (∃ᵗ κ, τ₀)%typ ∧
                      extC κ Δ ∣ map shift Ψ ∣ shift • Γ ▹ τ₀ ⊢ₑ e : shift τ
  | e_unroll v => ∃ κ τ₀ σ₁ σ₂, rel_app κ (rec_type Δ κ τ₀) (subst τ₀ (rec_type Δ κ τ₀)) ⋆ σ₁ σ₂ ∧
                    Δ ∣ Ψ ∣ Γ ⊢ᵥ v : σ₁ ∧ Ψ ⊩ c_eq ⋆ σ₂ τ
  | e_cabort => ∃ ψ, Ψ ⊩ ψ ∧ tdiscr ψ
  | e_capp v => ∃ φ, Ψ ⊩ φ ∧ Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (φ →ᶜ τ)%typ
  | e_lwith v e => ∃ φ σ, Δ ∣ Ψ ∣ Γ ⊢ᵥ v : (φ ×ᶜ σ)%typ ∧ Δ ∣ φ :: Ψ ∣ Γ ▹ σ ⊢ₑ e : τ
  end.

Lemma bin_cong {Δ} (Ψ : list (constr Δ)) (c : tctor (⋆ ⇒ ⋆ ⇒ ⋆)) a b a' b' :
  Ψ ⊩ c_eq ⋆ a a' → Ψ ⊩ c_eq ⋆ b b' → Ψ ⊩ c_eq ⋆ (t_ctor c a b) (t_ctor c a' b').
Proof. intros; apply tpi_app; [apply tpi_app; [apply tpi_ctor |] |]; auto. Qed.

Lemma exp_inv {V : Set} {Δ Ψ} (Γ : V → typ ⋆ Δ) e τ : Δ ∣ Ψ ∣ Γ ⊢ₑ e : τ → EInv Ψ Γ e τ.
Proof.
  induction 1; simpl; try solve [repeat eexists; eauto; apply tproves_refl].
  - destruct e as [ | | | | [] | | | | | | |]; simpl in *;
      repeat match goal with H : ∃ _, _ |- _ => destruct H end;
      repeat match goal with H : _ ∧ _ |- _ => destruct H end.
    + eapply T_congV; eauto.
    + eexists; split; eauto. eapply T_congE; eauto.
    + eexists; split; eauto. eapply T_congV; [| eauto]. apply bin_cong; auto. apply tproves_refl.
    + do 3 eexists; split; eauto. eapply tpi_trans; eauto.
    + eexists. eapply T_congV; [| eauto]. apply bin_cong; auto. apply tproves_refl.
    + eexists. eapply T_congV; [| eauto]. apply bin_cong; auto. apply tproves_refl.
    + auto.
    + do 2 eexists; split; [| split]; eauto; eapply T_congE; eauto.
    + do 2 eexists; split; eauto. eapply T_congE; [| eauto]. apply (tproves_shift _ (c_eq ⋆ τ τ')); auto.
    + do 4 eexists; split; [| split]; eauto. eapply tpi_trans; eauto.
    + eexists; eauto.
    + eexists; split; eauto. eapply T_congV; [| eauto]. apply tpi_carr; auto.
    + do 2 eexists; split; eauto. eapply T_congE; eauto.
      eapply tproves_weaken; eauto. intros y Hy; right; auto.
Qed.

(* ===================== Canonical forms ===================== *)

Definition vclass {V : Set} (v : value V) : nat :=
  match v with
  | v_var _ => 100 | v_unit => 0 | v_lam _ => 1 | v_fix _ => 1 | v_pair _ _ => 2 | v_inj _ _ => 3
  | v_tlam _ => 4 | v_pack _ => 5 | v_roll _ => 6 | v_lamC _ => 7 | v_withC _ => 8
  end.

Definition cclass {κ} (c : tctor κ) : nat :=
  match c with
  | tc_unit => 0 | tc_void => 10 | tc_arr => 1 | tc_prod => 2 | tc_sum => 3
  | tc_all _ => 4 | tc_xist _ => 5 | tc_rec _ => 6
  end.

Definition sclass (s : {k : kind & tctor k}) : nat := cclass (projT2 s).

Lemma rel_app_ctd {Δ κ} (A B : typ κ Δ) κ₂ σ₁ σ₂ {kc} (c : tctor kc) :
  rel_app κ A B κ₂ σ₁ σ₂ → tctd A c → tctd σ₁ c.
Proof. induction 1; intros; auto; constructor; auto. Qed.

Lemma rec_ctd {Δ κ} (τ : typ κ (extC κ Δ)) κ₂ σ₁ σ₂ :
  rel_app κ (rec_type Δ κ τ) (subst τ (rec_type Δ κ τ)) κ₂ σ₁ σ₂ → tctd σ₁ (tc_rec κ).
Proof. intros H. eapply rel_app_ctd; eauto. repeat constructor. Qed.

Ltac ctd_class H Hc :=
  let E := fresh in
  pose proof (nil_ctd _ _ _ _ H ltac:(repeat constructor) Hc) as E;
  apply (f_equal sclass) in E; simpl in E; exact E.

Lemma canon_ctd {Δ} (Γ : ∅ → typ ⋆ Δ) v τ {κ} (c : tctor κ) :
  Δ ∣ nil ∣ Γ ⊢ᵥ v : τ → tctd τ c → vclass v = cclass c.
Proof.
  intros H Hc. apply val_inv in H.
  destruct v as [x | | | | [] | | | | | |]; simpl in *;
    repeat match goal with H : ∃ _, _ |- _ => destruct H end;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end.
  - destruct x.
  - ctd_class H Hc.
  - ctd_class H0 Hc.
  - ctd_class H1 Hc.
  - ctd_class H0 Hc.
  - ctd_class H0 Hc.
  - ctd_class H0 Hc.
  - ctd_class H0 Hc.
  - pose proof (nil_ctd _ _ _ _ H1 (rec_ctd _ _ _ _ H) Hc) as E.
    apply (f_equal sclass) in E; simpl in E; exact E.
  - exfalso; eapply nil_carr_ctd; eauto.
  - exfalso; eapply nil_cprod_ctd; eauto.
  - ctd_class H0 Hc.
Qed.

Lemma canon_carr {Δ} (Γ : ∅ → typ ⋆ Δ) v φ τ :
  Δ ∣ nil ∣ Γ ⊢ᵥ v : (φ →ᶜ τ)%typ → vclass v = 7.
Proof.
  intros H. apply val_inv in H.
  destruct v as [x | | | | [] | | | | | |]; simpl in *;
    repeat match goal with H : ∃ _, _ |- _ => destruct H end;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end; auto.
  all: try (exfalso; eapply nil_carr_ctd; [apply tpi_symm; eassumption | repeat constructor]; fail).
  - destruct x.
  - exfalso; eapply nil_carr_ctd; [apply tpi_symm; eassumption | eapply rec_ctd; eauto].
  - exfalso; eapply nil_carr_cprod; apply tpi_symm; eassumption.
Qed.

Lemma canon_cprod {Δ} (Γ : ∅ → typ ⋆ Δ) v φ τ :
  Δ ∣ nil ∣ Γ ⊢ᵥ v : (φ ×ᶜ τ)%typ → vclass v = 8.
Proof.
  intros H. apply val_inv in H.
  destruct v as [x | | | | [] | | | | | |]; simpl in *;
    repeat match goal with H : ∃ _, _ |- _ => destruct H end;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end; auto.
  all: try (exfalso; eapply nil_cprod_ctd; [apply tpi_symm; eassumption | repeat constructor]; fail).
  - destruct x.
  - exfalso; eapply nil_cprod_ctd; [apply tpi_symm; eassumption | eapply rec_ctd; eauto].
  - exfalso; eapply nil_carr_cprod; eassumption.
Qed.

(* ===================== Progress ===================== *)

Theorem progress {Δ} (Γ : ∅ → typ ⋆ Δ) (e : expr ∅) τ :
  Δ ∣ nil ∣ Γ ⊢ₑ e : τ → (∃ v, e = e_val v) ∨ (∃ e', e ↦ e').
Proof.
  revert e τ. fix IH 1. intros e τ H.
  destruct e as [v | e₁ e₂ | v₁ v₂ | v | [] v | v | v e₁ e₂ | v e | v | | v | v e];
    apply exp_inv in H; simpl in H;
    repeat match goal with H : ∃ _, _ |- _ => destruct H end;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end.
  - left; eauto.
  - right. destruct (IH _ _ H) as [[v ->] | [e' He']].
    + eexists; apply BindE.
    + eexists; apply BindE'; eauto.
  - right. pose proof (canon_ctd _ _ _ tc_arr H ltac:(repeat constructor)) as E.
    destruct v₁; simpl in E; try discriminate; eexists; constructor.
  - right. pose proof (canon_ctd _ _ _ (tc_all x) H ltac:(repeat constructor)) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - right. pose proof (canon_ctd _ _ _ tc_prod H ltac:(repeat constructor)) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - right. pose proof (canon_ctd _ _ _ tc_prod H ltac:(repeat constructor)) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - exfalso. pose proof (canon_ctd _ _ _ tc_void H ltac:(repeat constructor)) as E.
    destruct v; simpl in E; discriminate.
  - right. pose proof (canon_ctd _ _ _ tc_sum H1 ltac:(repeat constructor)) as E.
    destruct v; simpl in E; try discriminate. destruct a; eexists; constructor.
  - right. pose proof (canon_ctd _ _ _ (tc_xist x) H ltac:(repeat constructor)) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - right. pose proof (canon_ctd _ _ _ (tc_rec x) H0 (rec_ctd _ _ _ _ H)) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - exfalso. eapply nil_consistent; eauto.
  - right. pose proof (canon_carr _ _ _ _ H0) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
  - right. pose proof (canon_cprod _ _ _ _ H) as E.
    destruct v; simpl in E; try discriminate; eexists; constructor.
Qed.

(* ===================== Preservation ===================== *)

Lemma typing_subst1 {V : Set} {Δ Ψ} (Γ : V → typ ⋆ Δ) σ (e : expr (inc V)) τ v :
  Δ ∣ Ψ ∣ Γ ▹ σ ⊢ₑ e : τ → Δ ∣ Ψ ∣ Γ ⊢ᵥ v : σ → Δ ∣ Ψ ∣ Γ ⊢ₑ subst (Inc := inc) e v : τ.
Proof.
  intros He Hv. eapply typing_subst_mut; [exact He |].
  intros [| x]; simpl; auto. apply T_var. reflexivity.
Qed.

Lemma bin_inj {Δ} (Ψ : list (constr Δ)) (c : tctor (⋆ ⇒ ⋆ ⇒ ⋆)) a b a' b' :
  Ψ ⊩ c_eq ⋆ (t_ctor c a b) (t_ctor c a' b') → Ψ ⊩ c_eq ⋆ a a' ∧ Ψ ⊩ c_eq ⋆ b b'.
Proof.
  intros H; split.
  - apply (tpi_appInjR (σ₁ := t_ctor c) (σ₂ := t_ctor c) (c := c)); [constructor | constructor |].
    apply (tpi_appInjL (τ₁ := b) (τ₂ := b') (c := c)); [repeat constructor | repeat constructor | exact H].
  - apply (tpi_appInjR (σ₁ := t_ctor c a) (σ₂ := t_ctor c a') (c := c)); [repeat constructor | repeat constructor | exact H].
Qed.

Lemma quant_inj {Δ κ} (Ψ : list (constr Δ)) (c : tctor ((κ ⇒ ⋆) ⇒ ⋆)) (τ₁ τ₂ : typ ⋆ (extC κ Δ)) σ :
  Ψ ⊩ c_eq ⋆ (t_ctor c (t_lam τ₁)) (t_ctor c (t_lam τ₂)) → Ψ ⊩ c_eq ⋆ (subst τ₁ σ) (subst τ₂ σ).
Proof.
  intros H.
  assert (H' : Ψ ⊩ c_eq _ (t_lam τ₁) (t_lam τ₂))
    by (apply (tpi_appInjR (σ₁ := t_ctor c) (σ₂ := t_ctor c) (c := c)); [constructor | constructor | exact H]).
  eapply tpi_trans; [apply tpi_symm, tpi_beta |].
  eapply tpi_trans; [| apply tpi_beta].
  apply tpi_app; [exact H' | apply tproves_refl].
Qed.

Lemma nil_kind_eq {Δ} {k₁ k₂} (A : typ k₁ Δ) (B : typ k₂ Δ) {κ} τ₁ τ₂ (c₁ : tctor (k₁ ⇒ κ)) (c₂ : tctor (k₂ ⇒ κ)) :
  nil ⊩ c_eq κ (t_app (t_ctor c₁) A) (t_app (t_ctor c₂) B) → τ₁ = t_app (t_ctor c₁) A → τ₂ = t_app (t_ctor c₂) B →
  existT _ (k₁ ⇒ κ) c₁ = existT _ (k₂ ⇒ κ) c₂.
Proof. intros H -> ->. eapply nil_ctd; eauto; repeat constructor. Qed.

Fixpoint arrows (ks : list kind) (k : kind) : kind :=
  match ks with nil => k | a :: ks => a ⇒ arrows ks k end.

Fixpoint ksize (k : kind) : nat :=
  match k with ⋆ => 1 | a ⇒ b => S (ksize a + ksize b) end.

Lemma arrows_size ks k : ksize k <= ksize (arrows ks k).
Proof. induction ks; simpl; auto. apply le_S. eapply PeanoNat.Nat.le_trans; [exact IHks |].
  apply PeanoNat.Nat.le_add_l. Qed.

Lemma arrows_neq ks a k : arrows ks (a ⇒ k) ≠ k.
Proof.
  intros E. pose proof (arrows_size ks (a ⇒ k)) as H. rewrite E in H. simpl in H.
  apply (PeanoNat.Nat.nle_succ_diag_l (ksize k)).
  eapply PeanoNat.Nat.le_trans; [| exact H]. apply le_n_S, PeanoNat.Nat.le_add_l.
Qed.

Lemma arrows_snoc ks a r : arrows (ks ++ a :: nil) r = arrows ks (a ⇒ r).
Proof. induction ks; simpl; congruence. Qed.

Lemma arrows_inj ks : ∀ ks' a a' k, arrows ks (a ⇒ k) = arrows ks' (a' ⇒ k) → a = a'.
Proof.
  induction ks as [| b ks IH]; intros [| b' ks'] a a' k H; simpl in H.
  - injection H; auto.
  - injection H as _ H. exfalso. apply (arrows_neq ks' a' k). auto.
  - injection H as _ H. exfalso. apply (arrows_neq ks a k). auto.
  - injection H as _ H. eauto.
Qed.

Lemma rel_app_arrows {Δ κ} (A B : typ κ Δ) k σ₁ σ₂ : rel_app κ A B k σ₁ σ₂ → ∃ ks, κ = arrows ks k.
Proof.
  induction 1 as [| κa κr τ₁ τ₂ τ H (ks & E)].
  - exists nil; reflexivity.
  - exists (ks ++ κa :: nil). rewrite arrows_snoc. auto.
Qed.

Lemma rel_app_cases {Δ κ} (A B : typ κ Δ) k σ₁ σ₂ :
  rel_app κ A B k σ₁ σ₂ →
  (existT (λ k, typ k Δ) k σ₁ = existT _ κ A ∧ existT (λ k, typ k Δ) k σ₂ = existT _ κ B) ∨
  (∃ κa τ₁ τ₂ τ, rel_app κ A B (κa ⇒ k) τ₁ τ₂ ∧ σ₁ = t_app τ₁ τ ∧ σ₂ = t_app τ₂ τ).
Proof. destruct 1; [left; auto | right; do 4 eexists; eauto]. Qed.

Lemma rel_app_unroll {Δ κ} (A B A' B' : typ κ Δ) (Ψ : list (constr Δ)) {kc} (c : tctor kc) :
  tctd A c → tctd A' c → (Ψ ⊩ c_eq κ A A' → Ψ ⊩ c_eq κ B B') →
  ∀ k σ₁ σ₂, rel_app κ A B k σ₁ σ₂ → ∀ σ₁' σ₂', rel_app κ A' B' k σ₁' σ₂' →
    Ψ ⊩ c_eq k σ₁ σ₁' → Ψ ⊩ c_eq k σ₂ σ₂'.
Proof.
  intros HA HA' HAB. induction 1 as [| κa κr τ₁ τ₂ τ H1 IH]; intros σ₁' σ₂' H2 Heq.
  - destruct (rel_app_cases _ _ _ _ _ H2) as [[E1 E2] | (κa & τ₁ & τ₂ & τ & H & -> & ->)].
    + apply kinj in E1, E2. subst. auto.
    + exfalso. destruct (rel_app_arrows _ _ _ _ _ H) as [ks E]. eapply arrows_neq; eauto.
  - destruct (rel_app_cases _ _ _ _ _ H2) as [[E1 E2] | (κa' & τ₁' & τ₂' & τ' & H & -> & ->)].
    + exfalso. apply (f_equal (@projT1 _ _)) in E1. simpl in E1. subst κr.
      destruct (rel_app_arrows _ _ _ _ _ H1) as [ks E]. eapply arrows_neq; eauto.
    + assert (κa = κa') as <-.
      { destruct (rel_app_arrows _ _ _ _ _ H1) as [ks E], (rel_app_arrows _ _ _ _ _ H) as [ks' E'].
        eapply arrows_inj. rewrite <- E, <- E'. reflexivity. }
      apply tpi_app.
      * apply (IH τ₁'); auto.
        apply (tpi_appInjL (τ₁ := τ) (τ₂ := τ') (c := c)); [eapply rel_app_ctd; eauto | eapply rel_app_ctd; eauto | exact Heq].
      * apply (tpi_appInjR (σ₁ := τ₁) (σ₂ := τ₁') (c := c)); [eapply rel_app_ctd; eauto | eapply rel_app_ctd; eauto | exact Heq].
Qed.

Ltac destr_all :=
  repeat match goal with H : ∃ _, _ |- _ => destruct H end;
  repeat match goal with H : _ ∧ _ |- _ => destruct H end.

Lemma kind_arr_inj1 a b a' b' : (a ⇒ b) = (a' ⇒ b') → a = a'.
Proof. intros E; injection E; auto. Qed.

Theorem preservation {Δ} (Γ : ∅ → typ ⋆ Δ) (e e' : expr ∅) (Hs : e ↦ e') :
  ∀ τ, Δ ∣ nil ∣ Γ ⊢ₑ e : τ → Δ ∣ nil ∣ Γ ⊢ₑ e' : τ.
Proof.
  induction Hs; intros τ Ht; apply exp_inv in Ht; simpl in Ht; destr_all.
  - (* LamBetaRec *)
    apply val_inv in H. simpl in H. destr_all.
    destruct (bin_inj _ tc_arr _ _ _ _ H1) as [Ha Hb].
    eapply T_congE; [exact Hb |].
    eapply typing_subst1.
    + eapply typing_subst1; [exact H |].
      eapply T_congV; [apply tpi_symm; exact Ha |].
      eapply typing_ren_v; [exact H0 | reflexivity].
    + apply T_rec. exact H.
  - (* LamBetaE *)
    apply val_inv in H. simpl in H. destr_all.
    destruct (bin_inj _ tc_arr _ _ _ _ H1) as [Ha Hb].
    eapply T_congE; [exact Hb |].
    eapply typing_subst1; [exact H |].
    eapply T_congV; [apply tpi_symm; exact Ha | exact H0].
  - (* LamBetaT *)
    apply val_inv in H. simpl in H. destr_all.
    pose proof (nil_ctd _ _ _ _ H1 ltac:(repeat constructor) ltac:(repeat constructor)) as E.
    apply (f_equal (@projT1 _ _)) in E. simpl in E. apply kind_arr_inj1, kind_arr_inj1 in E. subst.
    pose proof (quant_inj nil (tc_all x) _ _ x1 H1) as Hq.
    eapply T_congE; [exact H0 |]. eapply T_congE; [exact Hq |].
    exact (typing_tsub_e _ _ (mk_subst x1 : TSub (extC x Δ) Δ) Γ H (λ y, match y with end)).
  - (* LamBetaC *)
    apply val_inv in H0. simpl in H0. destr_all.
    eapply T_congE; [eapply tpi_carrInjR; exact H1 |].
    eapply typing_cut_e; [exact H0 |].
    eapply tpi_carrInjL; [apply tpi_symm; exact H1 | exact H].
  - (* ProjLE *)
    apply val_inv in H. simpl in H. destr_all.
    destruct (bin_inj _ tc_prod _ _ _ _ H1) as [Ha Hb].
    apply T_val. eapply T_congV; eauto.
  - (* ProjRE *)
    apply val_inv in H. simpl in H. destr_all.
    destruct (bin_inj _ tc_prod _ _ _ _ H1) as [Ha Hb].
    apply T_val. eapply T_congV; eauto.
  - (* CaseLE *)
    apply val_inv in H1. simpl in H1. destr_all.
    destruct (bin_inj _ tc_sum _ _ _ _ H2) as [Ha Hb].
    eapply typing_subst1; [exact H |]. eapply T_congV; eauto.
  - (* CaseRE *)
    apply val_inv in H1. simpl in H1. destr_all.
    destruct (bin_inj _ tc_sum _ _ _ _ H2) as [Ha Hb].
    eapply typing_subst1; [exact H0 |]. eapply T_congV; eauto.
  - (* UnpackE *)
    apply val_inv in H. simpl in H. destr_all.
    pose proof (nil_ctd _ _ _ _ H1 ltac:(repeat constructor) ltac:(repeat constructor)) as E.
    apply (f_equal (@projT1 _ _)) in E. simpl in E. apply kind_arr_inj1, kind_arr_inj1 in E. subst.
    pose proof (quant_inj nil (tc_xist x) _ _ x3 H1) as Hq.
    pose proof (typing_tsub_e _ _ (mk_subst x3 : TSub (extC x Δ) Δ) (Γ ▹ subst x0 x3) H0) as H2.
    change (tbind (mk_subst x3 : TSub (extC x Δ) Δ) (shift τ)) with (subst (shift τ : typ ⋆ (extC x Δ)) x3) in H2.
    rewrite shift_subst in H2. simpl in H2.
    eapply typing_subst1; [apply H2 |].
    + intros [| []]; reflexivity.
    + eapply T_congV; eauto.
  - (* UnrollE *)
    apply val_inv in H0. simpl in H0. destr_all.
    pose proof (nil_ctd _ _ _ _ H3 (rec_ctd _ _ _ _ H0) (rec_ctd _ _ _ _ H)) as E.
    apply (f_equal (@projT1 _ _)) in E. simpl in E. apply kind_arr_inj1, kind_arr_inj1 in E. subst.
    apply T_val. eapply T_congV; [eapply tpi_trans; [| exact H1] | exact H2].
    match type of H0 with rel_app _ ?A ?B _ _ _ => match type of H with rel_app _ ?A' ?B' _ _ _ =>
      eapply (rel_app_unroll A B A' B' nil (tc_rec _)); [repeat constructor | repeat constructor | | exact H0 | exact H | exact H3] end end.
    intros HR.
    assert (HL : nil ⊩ c_eq _ (t_lam x4) (t_lam x0)).
    { apply (tpi_appInjR (σ₁ := t_ctor (tc_rec x)) (σ₂ := t_ctor (tc_rec x)) (c := tc_rec x));
        [constructor | constructor | exact HR]. }
    eapply tpi_trans; [apply tpi_symm, tpi_beta |].
    eapply tpi_trans; [| apply tpi_beta].
    apply tpi_app; [exact HL | exact HR].
  - (* WithE *)
    apply val_inv in H. simpl in H. destr_all.
    eapply typing_subst1.
    + eapply typing_cut_e; [exact H0 |].
      eapply tpi_cprodInjL; [exact H2 | exact H1].
    + eapply T_congV; [eapply tpi_cprodInjR; exact H2 | exact H].
  - (* BindE *)
    apply exp_inv in H. simpl in H.
    eapply typing_subst1; eauto.
  - (* BindE' *)
    eapply T_bind; eauto.
Qed.

Theorem soundness_gen e τ (HT : mtC ∣ nil ∣ □ ⊢ₑ e : τ) : safe e.
Proof.
  intros e' Hs. induction Hs as [e | e e₁ e₂ Hstep Hs IH].
  - eapply progress; eauto.
  - apply IH. eapply preservation; eauto.
Qed.

End SoundnessProof.

Theorem soundness e τ (HT : mtC ∣ nil ∣ □ ⊢ₑ e : τ) :
  safe e.
Proof.
  exact (SoundnessProof.soundness_gen e τ HT).
Qed.
