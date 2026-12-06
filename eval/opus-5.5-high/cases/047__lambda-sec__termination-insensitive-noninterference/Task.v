From stdpp Require Import relations.
From stdpp Require Import gmap.

From logrel_ifc.lambda_sec Require Export lang typing.

From logrel_ifc.lambda_sec Require Import lattice.

(* ---- part A ---- *)

Section types_infra.
Context `{SecurityLattice label}.

Global Instance SL_label_term : SubstLemmas label_term.
Proof. split.
- intros xi s; induction s; simpl; f_equal; auto.
- intros s; induction s; simpl; f_equal; auto.
- reflexivity.
- intros sg tau s; induction s; simpl; f_equal; auto.
Qed.

Global Instance Subst_type : Subst type := subst_type.
Arguments Subst_type /.
Global Instance Rename_sectype : Rename sectype := rename_sectype.
Arguments Rename_sectype /.
Arguments Rename_type /.

Scheme type_mut := Induction for type Sort Prop
with sectype_mut := Induction for sectype Sort Prop.
Combined Scheme type_sectype_mut from type_mut, sectype_mut.

Ltac mut_ind P Q :=
  apply (@type_sectype_mut _ _ P Q); intros; simpl; f_equal; eauto.

Implicit Types (t : type) (τ : sectype) (s : var → type) (θ : var → label_term).

Lemma lsubst_id_both :
  (∀ t, t.|[ids : var → label_term] = t) ∧ (∀ τ, τ.|[ids : var → label_term] = τ).
Proof.
  mut_ind (λ t, t.|[ids : var → label_term] = t) (λ τ, τ.|[ids : var → label_term] = τ);
    try (by asimpl); rewrite ?up_id; auto.
Qed.
Lemma lsubst_id_t t : t.|[ids : var → label_term] = t. Proof. apply lsubst_id_both. Qed.
Lemma lsubst_id_s τ : τ.|[ids : var → label_term] = τ. Proof. apply lsubst_id_both. Qed.

Lemma lsubst_comp_both :
  (∀ t θ1 θ2, t.|[θ1].|[θ2] = t.|[θ1 >> θ2]) ∧ (∀ τ θ1 θ2, τ.|[θ1].|[θ2] = τ.|[θ1 >> θ2]).
Proof.
  mut_ind (λ t, ∀ θ1 θ2, t.|[θ1].|[θ2] = t.|[θ1 >> θ2]) (λ τ, ∀ θ1 θ2, τ.|[θ1].|[θ2] = τ.|[θ1 >> θ2]);
   try (by asimpl); try (rewrite H0; by asimpl).
Qed.
Lemma lsubst_comp_t t θ1 θ2 : t.|[θ1].|[θ2] = t.|[θ1 >> θ2]. Proof. apply lsubst_comp_both. Qed.
Lemma lsubst_comp_s τ θ1 θ2 : τ.|[θ1].|[θ2] = τ.|[θ1 >> θ2]. Proof. apply lsubst_comp_both. Qed.

Lemma rename_comp_both :
  (∀ t ξ ζ, rename ξ (rename ζ t) = rename (ζ >>> ξ) t) ∧
  (∀ τ ξ ζ, rename ξ (rename ζ τ) = rename (ζ >>> ξ) τ).
Proof.
  mut_ind (λ t, ∀ ξ ζ, rename ξ (rename ζ t) = rename (ζ >>> ξ) t)
          (λ τ, ∀ ξ ζ, rename ξ (rename ζ τ) = rename (ζ >>> ξ) τ);
  try (rewrite H0; f_equal; f_ext; intros []; reflexivity).
Qed.
Lemma rename_comp_t t ξ ζ : rename ξ (rename ζ t) = rename (ζ >>> ξ) t. Proof. apply rename_comp_both. Qed.
Lemma rename_comp_s τ ξ ζ : rename ξ (rename ζ τ) = rename (ζ >>> ξ) τ. Proof. apply rename_comp_both. Qed.

Lemma rename_lsubst_both :
  (∀ t ξ θ, rename ξ (t.|[θ]) = (rename ξ t).|[θ]) ∧
  (∀ τ ξ θ, rename ξ (τ.|[θ]) = (rename ξ τ).|[θ]).
Proof.
  mut_ind (λ t, ∀ ξ θ, rename ξ (t.|[θ]) = (rename ξ t).|[θ])
          (λ τ, ∀ ξ θ, rename ξ (τ.|[θ]) = (rename ξ τ).|[θ]).
Qed.
Lemma rename_lsubst_t t ξ θ : rename ξ (t.|[θ]) = (rename ξ t).|[θ]. Proof. apply rename_lsubst_both. Qed.
Lemma rename_lsubst_s τ ξ θ : rename ξ (τ.|[θ]) = (rename ξ τ).|[θ]. Proof. apply rename_lsubst_both. Qed.

Lemma rename_subst_both :
  (∀ t ξ, rename ξ t = t.[ren ξ]) ∧ (∀ τ ξ, rename ξ τ = τ.|[ren ξ]).
Proof.
  mut_ind (λ t, ∀ ξ, rename ξ t = t.[ren ξ]) (λ τ, ∀ ξ, rename ξ τ = τ.|[ren ξ]).
  all: try (rewrite H0; f_equal; f_ext; intros []; reflexivity).
Qed.
Lemma rename_subst_t t ξ : rename ξ t = t.[ren ξ]. Proof. apply rename_subst_both. Qed.
Lemma rename_subst_s τ ξ : rename ξ τ = τ.|[ren ξ]. Proof. apply rename_subst_both. Qed.


Lemma subst_rename_both :
  (∀ t ξ s, (rename ξ t).[s] = t.[ξ >>> s]) ∧ (∀ τ ξ s, (rename ξ τ).|[s] = τ.|[ξ >>> s]).
Proof.
  mut_ind (λ t, ∀ ξ s, (rename ξ t).[s] = t.[ξ >>> s])
          (λ τ, ∀ ξ s, (rename ξ τ).|[s] = τ.|[ξ >>> s]);
  try (rewrite H0; f_equal; f_ext; intros []; reflexivity).
Qed.
Lemma subst_rename_t t ξ s : (rename ξ t).[s] = t.[ξ >>> s]. Proof. apply subst_rename_both. Qed.
Lemma subst_rename_s τ ξ s : (rename ξ τ).|[s] = τ.|[ξ >>> s]. Proof. apply subst_rename_both. Qed.

Lemma rename_subst'_both :
  (∀ t ξ s, rename ξ (t.[s]) = t.[s >>> rename ξ]) ∧ (∀ τ ξ s, rename ξ (τ.|[s]) = τ.|[s >>> rename ξ]).
Proof.
  mut_ind (λ t, ∀ ξ s, rename ξ (t.[s]) = t.[s >>> rename ξ])
          (λ τ, ∀ ξ s, rename ξ (τ.|[s]) = τ.|[s >>> rename ξ]).
  - rewrite H0; f_equal; f_ext; intros []; [reflexivity|].
    simpl. unfold up; simpl. rewrite !rename_comp_t. reflexivity.
  - rewrite H0; f_equal; f_ext; intros x. simpl. by rewrite rename_lsubst_t.
  - rewrite H0; f_equal; f_ext; intros []; [reflexivity|].
    simpl. unfold up; simpl. rewrite !rename_comp_t. reflexivity.
  - rewrite H0; f_equal; f_ext; intros []; [reflexivity|].
    simpl. unfold up; simpl. rewrite !rename_comp_t. reflexivity.
Qed.
Lemma rename_subst'_t t ξ s : rename ξ (t.[s]) = t.[s >>> rename ξ]. Proof. apply rename_subst'_both. Qed.
Lemma rename_subst'_s τ ξ s : rename ξ (τ.|[s]) = τ.|[s >>> rename ξ]. Proof. apply rename_subst'_both. Qed.


Lemma subst_lsubst_both :
  (∀ t s θ, (t.[s]).|[θ] = (t.|[θ]).[s >>| θ]) ∧ (∀ τ s θ, (τ.|[s]).|[θ] = (τ.|[θ]).|[s >>| θ]).
Proof.
  mut_ind (λ t, ∀ s θ, (t.[s]).|[θ] = (t.|[θ]).[s >>| θ])
          (λ τ, ∀ s θ, (τ.|[s]).|[θ] = (τ.|[θ]).|[s >>| θ]).
  all: try (rewrite H0; f_equal; f_ext; intros []; [reflexivity|];
    simpl; unfold up; simpl; by rewrite rename_lsubst_t).
  all: (rewrite H0; f_equal; f_ext; intros x; simpl; rewrite !lsubst_comp_t; f_equal; autosubst).
Qed.
Lemma subst_lsubst_t t s θ : (t.[s]).|[θ] = (t.|[θ]).[s >>| θ]. Proof. apply subst_lsubst_both. Qed.
Lemma subst_lsubst_s τ s θ : (τ.|[s]).|[θ] = (τ.|[θ]).|[s >>| θ]. Proof. apply subst_lsubst_both. Qed.

Lemma subst_comp_both :
  (∀ t s1 s2, t.[s1].[s2] = t.[s1 >> s2]) ∧ (∀ τ s1 s2, τ.|[s1].|[s2] = τ.|[s1 >> s2]).
Proof.
  mut_ind (λ t, ∀ s1 s2, t.[s1].[s2] = t.[s1 >> s2])
          (λ τ, ∀ s1 s2, τ.|[s1].|[s2] = τ.|[s1 >> s2]).
  all: try (rewrite H0; f_equal; f_ext; intros []; [reflexivity|];
    simpl; unfold up; simpl; rewrite subst_rename_t, rename_subst'_t; reflexivity).
  all: (rewrite H0; f_equal; f_ext; intros x; simpl; by rewrite subst_lsubst_t).
Qed.
Lemma subst_comp_t t s1 s2 : t.[s1].[s2] = t.[s1 >> s2]. Proof. apply subst_comp_both. Qed.
Lemma subst_comp_s τ s1 s2 : τ.|[s1].|[s2] = τ.|[s1 >> s2]. Proof. apply subst_comp_both. Qed.

Lemma subst_id_both :
  (∀ t, t.[ids] = t) ∧ (∀ τ, τ.|[ids : var → type] = τ).
Proof.
  mut_ind (λ t, t.[ids] = t) (λ τ, τ.|[ids : var → type] = τ).
  all: try (match goal with |- context [up _] => idtac end;
            replace (up ids) with (ids : var → type); [auto|f_ext; intros []; reflexivity]).
  all: replace (ids >>| ren (+1)) with (ids : var → type); [auto|f_ext; intros []; reflexivity].
Qed.
Lemma subst_id_t t : t.[ids] = t. Proof. apply subst_id_both. Qed.
Lemma subst_id_s τ : τ.|[ids : var → type] = τ. Proof. apply subst_id_both. Qed.

End types_infra.

(* ---- part B ---- *)

Section labels.
Context `{SecurityLattice label}.
Implicit Types a b c : label.
Existing Instance join_proper.
Existing Instance lat_equiv_equiv.

Lemma ord_refl a : a ⊑ a.
Proof. unfold order. apply join_idempotent. Qed.
Lemma ord_trans a b c : a ⊑ b → b ⊑ c → a ⊑ c.
Proof.
  unfold order; intros Hab Hbc.
  rewrite <- Hbc. rewrite (join_associative a b c). rewrite Hab. reflexivity.
Qed.
Lemma ord_join_l a b : a ⊑ a ⊔ b.
Proof. unfold order. rewrite (join_associative a a b). rewrite (join_idempotent a). reflexivity. Qed.
Lemma ord_join_r a b : b ⊑ a ⊔ b.
Proof. unfold order. rewrite (join_commutative a b). apply ord_join_l. Qed.
Lemma ord_join_lub a b c : a ⊑ c → b ⊑ c → a ⊔ b ⊑ c.
Proof.
  unfold order; intros Ha Hb.
  rewrite <- (join_associative a b c). rewrite Hb. exact Ha.
Qed.
Lemma ord_bot a : ⊥ ⊑ a.
Proof. unfold order. apply bot_left_id. Qed.
Lemma ord_top a : a ⊑ ⊤.
Proof. unfold order. apply top_right_absorb. Qed.

Fixpoint lsem (ρ : var → label) (l : label_term) : label :=
  match l with
  | LVar x => ρ x
  | LJoin l1 l2 => lsem ρ l1 ⊔ lsem ρ l2
  | LLabel a => a
  end.

Definition lflows (l1 l2 : label_term) := ∀ ρ, lsem ρ l1 ⊑ lsem ρ l2.
Definition high (l : label_term) := ∀ ρ, ¬ (lsem ρ l ⊑ ζ).

Lemma flowsto_lflows l1 l2 : l1 ⊑ₛ l2 → lflows l1 l2.
Proof.
  induction 1; intros ρ; simpl.
  - apply ord_refl.
  - eapply ord_trans; eauto.
  - apply ord_bot.
  - apply ord_top.
  - done.
  - apply ord_join_lub; auto.
Qed.

Lemma lflows_refl l : lflows l l.
Proof. intros ρ; apply ord_refl. Qed.
Lemma lflows_trans l1 l2 l3 : lflows l1 l2 → lflows l2 l3 → lflows l1 l3.
Proof. intros ?? ρ; eapply ord_trans; eauto. Qed.
Lemma lflows_join_l l1 l2 : lflows l1 (l1 ⊔ₛ l2).
Proof. intros ρ; apply ord_join_l. Qed.
Lemma lflows_join_r l1 l2 : lflows l2 (l1 ⊔ₛ l2).
Proof. intros ρ; apply ord_join_r. Qed.

Lemma high_mono l1 l2 : high l1 → lflows l1 l2 → high l2.
Proof. intros Hh Hf ρ Hle. apply (Hh ρ). eapply ord_trans; eauto. Qed.
Lemma high_flowsto l1 l2 : high l1 → l1 ⊑ₛ l2 → high l2.
Proof. intros; eapply high_mono; eauto using flowsto_lflows. Qed.

Lemma flowsto_lsubst l1 l2 (θ : var → label_term) : l1 ⊑ₛ l2 → l1.[θ] ⊑ₛ l2.[θ].
Proof. induction 1; simpl; try by econstructor. Qed.

Definition slab (τ : sectype) : label_term := match τ with TSec ℓ _ => ℓ end.

Lemma type_flowsto_slab τ ℓ : type_flowsto τ ℓ ↔ ℓ ⊑ₛ slab τ.
Proof. destruct τ; reflexivity. Qed.


Scheme subtype_mut := Minimality for subtype Sort Prop
with secsubtype_mut := Minimality for secsubtype Sort Prop.
Combined Scheme sub_mut from subtype_mut, secsubtype_mut.

Implicit Types (t : type) (τ : sectype) (s : var → type) (θ : var → label_term).

Lemma secsub_refl τ : τ <:ₛ τ.
Proof. destruct τ; constructor; constructor. Qed.
Lemma secsub_trans τ1 τ2 τ3 : τ1 <:ₛ τ2 → τ2 <:ₛ τ3 → τ1 <:ₛ τ3.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst.
  constructor; [eapply FTrans|eapply TSubTrans]; eauto.
Qed.

Lemma up_inst s t : up s >> (t .: ids) = t .: s.
Proof.
  f_ext; intros []; [reflexivity|]. simpl. unfold up; simpl.
  rewrite subst_rename_t. apply subst_id_t.
Qed.

Lemma inst_subst_s τ t s : (τ.|[t .: ids]).|[s] = (τ.|[up s]).|[t.[s] .: ids].
Proof.
  rewrite !subst_comp_s, up_inst. f_equal. f_ext; intros []; reflexivity.
Qed.

Lemma inst_lsubst_s τ t θ : (τ.|[t .: ids]).|[θ] = (τ.|[θ]).|[t.|[θ] .: ids].
Proof.
  rewrite subst_lsubst_s. f_equal. f_ext; intros []; reflexivity.
Qed.

Lemma sub_subst_both :
  (∀ t1 t2, t1 <: t2 → ∀ s, t1.[s] <: t2.[s]) ∧
  (∀ τ1 τ2, τ1 <:ₛ τ2 → ∀ s, τ1.|[s] <:ₛ τ2.|[s]).
Proof.
  apply sub_mut; intros; simpl; try (econstructor; eauto; fail).
  constructor. specialize (H1 s). rewrite !inst_subst_s in H1. exact H1.
Qed.
Lemma secsub_subst τ1 τ2 s : τ1 <:ₛ τ2 → τ1.|[s] <:ₛ τ2.|[s].
Proof. intros; by apply sub_subst_both. Qed.

Lemma sub_lsubst_both :
  (∀ t1 t2, t1 <: t2 → ∀ θ, t1.|[θ] <: t2.|[θ]) ∧
  (∀ τ1 τ2, τ1 <:ₛ τ2 → ∀ θ, τ1.|[θ] <:ₛ τ2.|[θ]).
Proof.
  apply sub_mut; intros; simpl; try (econstructor; eauto using flowsto_lsubst; fail).
  constructor. specialize (H1 θ). rewrite !inst_lsubst_s in H1. exact H1.
Qed.
Lemma secsub_lsubst τ1 τ2 θ : τ1 <:ₛ τ2 → τ1.|[θ] <:ₛ τ2.|[θ].
Proof. intros; by apply sub_lsubst_both. Qed.

End labels.

(* ---- part C ---- *)

Section rel.
Context `{SecurityLattice label}.

Notation htyping := (gmap loc sectype).
Definition lrel := loc → loc → sectype → Prop.
Definition Ldiag (S : htyping) : lrel := λ l1 l2 τ, l1 = l2 ∧ S !! l1 = Some τ.

Inductive R : htyping → htyping → lrel → list sectype → label_term → expr → expr → sectype → Prop :=
  | R_Unit S1 S2 L Γ pc : R S1 S2 L Γ pc Unit Unit (TUnit @ ⊥ₛ)
  | R_Bool S1 S2 L Γ pc b : R S1 S2 L Γ pc (Bool b) (Bool b) (TBool @ ⊥ₛ)
  | R_Nat S1 S2 L Γ pc n : R S1 S2 L Γ pc (Nat n) (Nat n) (TNat @ ⊥ₛ)
  | R_Var S1 S2 L Γ pc x τ : Γ !! x = Some τ → R S1 S2 L Γ pc (Var x) (Var x) τ
  | R_Lam S1 S2 L Γ pc e1 e2 ℓₑ τ1 τ2 :
      R S1 S2 L (τ1 :: Γ) ℓₑ e1 e2 τ2 →
      R S1 S2 L Γ pc (Lam e1) (Lam e2) (TArrow ℓₑ τ1 τ2 @ ⊥ₛ)
  | R_BinOp S1 S2 L Γ pc op a1 a2 b1 b2 ℓ1 ℓ2 :
      R S1 S2 L Γ pc a1 a2 (TNat @ ℓ1) →
      R S1 S2 L Γ pc b1 b2 (TNat @ ℓ2) →
      R S1 S2 L Γ pc (BinOp op a1 b1) (BinOp op a2 b2) (binop_type op @ (ℓ1 ⊔ₛ ℓ2))
  | R_App S1 S2 L Γ pc a1 a2 b1 b2 τ1 τ2 ℓ ℓₑ :
      R S1 S2 L Γ pc a1 a2 (TArrow ℓₑ τ1 τ2 @ ℓ) →
      R S1 S2 L Γ pc b1 b2 τ1 →
      type_flowsto τ2 ℓ →
      pc ⊔ₛ ℓ ⊑ₛ ℓₑ →
      R S1 S2 L Γ pc (App a1 b1) (App a2 b2) τ2
  | R_LetIn S1 S2 L Γ pc a1 a2 b1 b2 τ1 τ2 :
      R S1 S2 L Γ pc a1 a2 τ1 →
      R S1 S2 L (τ1 :: Γ) pc b1 b2 τ2 →
      R S1 S2 L Γ pc (LetIn a1 b1) (LetIn a2 b2) τ2
  | R_Seq S1 S2 L Γ pc a1 a2 b1 b2 τ1 τ2 :
      R S1 S2 L Γ pc a1 a2 τ1 →
      R S1 S2 L Γ pc b1 b2 τ2 →
      R S1 S2 L Γ pc (Seq a1 b1) (Seq a2 b2) τ2
  | R_TLam S1 S2 L Γ pc e1 e2 τ ℓₑ :
      (∀ t', R S1 S2 L Γ ℓₑ e1 e2 τ.|[t' .: ids]) →
      R S1 S2 L Γ pc (TLam e1) (TLam e2) (TForall ℓₑ τ @ ⊥ₛ)
  | R_TApp S1 S2 L Γ pc e1 e2 τ t' ℓ ℓₑ :
      pc ⊔ₛ ℓ ⊑ₛ ℓₑ →
      type_flowsto τ.|[t' .: ids] ℓ →
      R S1 S2 L Γ pc e1 e2 (TForall ℓₑ τ @ ℓ) →
      R S1 S2 L Γ pc (TApp e1) (TApp e2) τ.|[t' .: ids]
  | R_TLLam S1 S2 L Γ pc e1 e2 τ ℓₑ :
      (∀ l', R S1 S2 L Γ ℓₑ.[l' .: ids] e1 e2 τ.|[l' .: ids]) →
      R S1 S2 L Γ pc (TLLam e1) (TLLam e2) (TLForall ℓₑ τ @ ⊥ₛ)
  | R_TLApp S1 S2 L Γ pc e1 e2 τ ℓ l' ℓₑ :
      pc ⊔ₛ ℓ ⊑ₛ ℓₑ.[l' .: ids] →
      type_flowsto τ.|[l' .: ids] ℓ →
      R S1 S2 L Γ pc e1 e2 (TLForall ℓₑ τ @ ℓ) →
      R S1 S2 L Γ pc (TLApp e1) (TLApp e2) τ.|[l' .: ids]
  | R_If S1 S2 L Γ pc g1 g2 a1 a2 b1 b2 τ ℓ :
      R S1 S2 L Γ pc g1 g2 (TBool @ ℓ) →
      R S1 S2 L Γ (pc ⊔ₛ ℓ) a1 a2 τ →
      R S1 S2 L Γ (pc ⊔ₛ ℓ) b1 b2 τ →
      type_flowsto τ ℓ →
      R S1 S2 L Γ pc (If g1 a1 b1) (If g2 a2 b2) τ
  | R_Pair S1 S2 L Γ pc a1 a2 b1 b2 τ1 τ2 :
      R S1 S2 L Γ pc a1 a2 τ1 →
      R S1 S2 L Γ pc b1 b2 τ2 →
      R S1 S2 L Γ pc (Pair a1 b1) (Pair a2 b2) (TProd τ1 τ2 @ ⊥ₛ)
  | R_Proj1 S1 S2 L Γ pc e1 e2 τ1 τ2 ℓ :
      R S1 S2 L Γ pc e1 e2 (TProd τ1 τ2 @ ℓ) →
      type_flowsto τ1 ℓ →
      R S1 S2 L Γ pc (Proj1 e1) (Proj1 e2) τ1
  | R_Proj2 S1 S2 L Γ pc e1 e2 τ1 τ2 ℓ :
      R S1 S2 L Γ pc e1 e2 (TProd τ1 τ2 @ ℓ) →
      type_flowsto τ2 ℓ →
      R S1 S2 L Γ pc (Proj2 e1) (Proj2 e2) τ2
  | R_InjL S1 S2 L Γ pc e1 e2 τ1 τ2 :
      R S1 S2 L Γ pc e1 e2 τ1 →
      R S1 S2 L Γ pc (InjL e1) (InjL e2) (TSum τ1 τ2 @ ⊥ₛ)
  | R_InjR S1 S2 L Γ pc e1 e2 τ1 τ2 :
      R S1 S2 L Γ pc e1 e2 τ2 →
      R S1 S2 L Γ pc (InjR e1) (InjR e2) (TSum τ1 τ2 @ ⊥ₛ)
  | R_Case S1 S2 L Γ pc g1 g2 a1 a2 b1 b2 τ1 τ2 τ ℓ :
      R S1 S2 L Γ pc g1 g2 (TSum τ1 τ2 @ ℓ) →
      R S1 S2 L (τ1 :: Γ) (pc ⊔ₛ ℓ) a1 a2 τ →
      R S1 S2 L (τ2 :: Γ) (pc ⊔ₛ ℓ) b1 b2 τ →
      type_flowsto τ ℓ →
      R S1 S2 L Γ pc (Case g1 a1 b1) (Case g2 a2 b2) τ
  | R_Alloc S1 S2 L Γ pc e1 e2 τ :
      R S1 S2 L Γ pc e1 e2 τ →
      type_flowsto τ pc →
      R S1 S2 L Γ pc (Alloc e1) (Alloc e2) (TRef τ @ ⊥ₛ)
  | R_Store S1 S2 L Γ pc a1 a2 b1 b2 τ ℓ :
      R S1 S2 L Γ pc a1 a2 (TRef τ @ ℓ) →
      R S1 S2 L Γ pc b1 b2 τ →
      type_flowsto τ (pc ⊔ₛ ℓ) →
      R S1 S2 L Γ pc (Store a1 b1) (Store a2 b2) (TUnit @ ⊥ₛ)
  | R_Load S1 S2 L Γ pc e1 e2 τ τ' ℓ :
      R S1 S2 L Γ pc e1 e2 (TRef τ @ ℓ) →
      τ <:ₛ τ' →
      type_flowsto τ' ℓ →
      R S1 S2 L Γ pc (Load e1) (Load e2) τ'
  | R_Pack S1 S2 L Γ pc e1 e2 τ t :
      R S1 S2 L Γ pc e1 e2 τ.|[t .: ids] →
      R S1 S2 L Γ pc (Pack e1) (Pack e2) (TExist τ @ ⊥ₛ)
  | R_Unpack S1 S2 L Γ pc a1 a2 b1 b2 τ1 τ2 ℓ :
      type_flowsto τ2 ℓ →
      R S1 S2 L Γ pc a1 a2 (TExist τ1 @ ℓ) →
      (∀ t, R S1 S2 L (τ1.|[t .: ids] :: Γ) (pc ⊔ₛ ℓ) b1 b2 τ2) →
      R S1 S2 L Γ pc (Unpack a1 b1) (Unpack a2 b2) τ2
  | R_Fold S1 S2 L Γ pc e1 e2 τ :
      R S1 S2 L Γ pc e1 e2 τ.|[TRec τ .: ids] →
      R S1 S2 L Γ pc (Fold e1) (Fold e2) (TRec τ @ ⊥ₛ)
  | R_Unfold S1 S2 L Γ pc e1 e2 τ ℓ :
      type_flowsto τ.|[TRec τ .: ids] ℓ →
      R S1 S2 L Γ pc e1 e2 (TRec τ @ ℓ) →
      R S1 S2 L Γ pc (Unfold e1) (Unfold e2) τ.|[TRec τ .: ids]
  | R_Loc S1 S2 L Γ pc l1 l2 τ :
      L l1 l2 τ →
      R S1 S2 L Γ pc (Loc l1) (Loc l2) (TRef τ @ ⊥ₛ)
  | R_Sub S1 S2 L Γ pc pc' e1 e2 τ τ' :
      R S1 S2 L Γ pc' e1 e2 τ' →
      lflows pc pc' →
      τ' <:ₛ τ →
      R S1 S2 L Γ pc e1 e2 τ
  | R_High S1 S2 L Γ pc pc' e1 e2 τ :
      high pc' → high (slab τ) →
      R S1 S1 (Ldiag S1) Γ pc' e1 e1 τ →
      R S2 S2 (Ldiag S2) Γ pc' e2 e2 τ →
      R S1 S2 L Γ pc e1 e2 τ.

(** * Embedding of the original type system *)

Implicit Types (t : type) (τ : sectype) (s : var → type) (θ : var → label_term).

Definition tsub θ s τ := τ.|[θ].|[s].

Lemma tsub_flowsto θ s τ ℓ : type_flowsto τ ℓ → type_flowsto (tsub θ s τ) ℓ.[θ].
Proof. destruct τ; simpl. apply flowsto_lsubst. Qed.

Lemma tsub_secsub θ s τ1 τ2 : τ1 <:ₛ τ2 → tsub θ s τ1 <:ₛ tsub θ s τ2.
Proof. intros; unfold tsub; apply secsub_subst, secsub_lsubst; auto. Qed.

Lemma tsub_shift θ s t τ : tsub θ (t .: s) (τ.|[ren (+1) : var → type]) = tsub θ s τ.
Proof.
  unfold tsub. rewrite subst_lsubst_s.
  replace (ren (+1) >>| θ) with (ren (+1) : var → type) by (f_ext; intros; reflexivity).
  rewrite subst_comp_s. f_equal.
Qed.

Lemma tsub_lshift θ s l τ : tsub (l .: θ) s (τ.|[ren (+1) : var → label_term]) = tsub θ s τ.
Proof.
  unfold tsub. rewrite lsubst_comp_s. do 2 f_equal.
Qed.

Lemma tsub_inst θ s t τ :
  tsub θ s (τ.|[t .: ids]) = (τ.|[θ].|[up s]).|[(t.|[θ].[s]) .: ids].
Proof.
  unfold tsub. rewrite inst_lsubst_s, inst_subst_s. reflexivity.
Qed.

Lemma tsub_inst_body θ s t τ :
  tsub θ (t .: s) τ = (τ.|[θ].|[up s]).|[t .: ids].
Proof.
  unfold tsub. rewrite (subst_comp_s _ (up s)), up_inst. reflexivity.
Qed.

Lemma lbody_inst θ s l τ :
  ((τ.|[up θ]).|[s >>| ren (+1)]).|[l .: ids] = tsub (l .: θ) s τ.
Proof.
  unfold tsub. rewrite subst_lsubst_s, lsubst_comp_s.
  replace (up θ >> l .: ids) with (l .: θ) by autosubst.
  f_equal. f_ext; intros x; simpl. rewrite lsubst_comp_t.
  replace (ren (+1) >> l .: ids) with (ids : var → label_term) by autosubst.
  apply lsubst_id_t.
Qed.


Lemma tsub_linst θ s l τ : tsub θ s (τ.|[l .: ids]) = tsub (l.[θ] .: θ) s τ.
Proof. unfold tsub. rewrite lsubst_comp_s. do 2 f_equal. autosubst. Qed.

Lemma fmap_tsub_shift θ s t (Γ : list sectype) :
  tsub θ (t .: s) <$> (hsubst_sectype (ren (+1)) <$> Γ) = tsub θ s <$> Γ.
Proof.
  rewrite <- list_fmap_compose. apply list_fmap_ext; intros i x _.
  apply (tsub_shift θ s t x).
Qed.

Lemma fmap_tsub_lshift θ s l (Γ : list sectype) :
  tsub (l .: θ) s <$> (hsubst_label_sectype (ren (+1)) <$> Γ) = tsub θ s <$> Γ.
Proof.
  rewrite <- list_fmap_compose. apply list_fmap_ext; intros i x _.
  apply (tsub_lshift θ s l x).
Qed.

Lemma embed Γ pc e τ : Γ # pc ⊢ₜ e : τ → ∀ S1 S2 L θ s,
  R S1 S2 L (tsub θ s <$> Γ) pc.[θ] e e (tsub θ s τ).
Proof.
  induction 1; intros S1 S2 L θ s.
  - constructor.
  - constructor.
  - constructor.
  - constructor. apply list_lookup_fmap_Some. eauto.
  - constructor. apply (IHtyped S1 S2 L θ s).
  - replace (tsub θ s (binop_type op @ (ℓ1 ⊔ₛ ℓ2))) with (binop_type op @ (ℓ1.[θ] ⊔ₛ ℓ2.[θ]))
      by (destruct op; reflexivity).
    econstructor; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)].
  - eapply R_App; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)| |].
    + by apply tsub_flowsto.
    + by match goal with Hf : flowsto _ _ |- _ => apply (flowsto_lsubst _ _ θ) in Hf end.
  - eapply R_LetIn; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)].
  - eapply R_Seq; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)].
  - change (tsub θ s (TForall ℓₑ τ @ ⊥ₛ)) with (TForall ℓₑ.[θ] (τ.|[θ].|[up s]) @ ⊥ₛ).
    apply R_TLam; intros t'. rewrite <- tsub_inst_body.
    rewrite <- (fmap_tsub_shift θ s t'). apply IHtyped.
  - rewrite tsub_inst. eapply R_TApp.
    + by match goal with Hf : flowsto _ _ |- _ => apply (flowsto_lsubst _ _ θ) in Hf end.
    + rewrite <- tsub_inst. by apply tsub_flowsto.
    + apply (IHtyped S1 S2 L θ s).
  - change (tsub θ s (TLForall ℓₑ τ @ ⊥ₛ)) with
      (TLForall ℓₑ.[up θ] ((τ.|[up θ]).|[s >>| ren (+1)]) @ ⊥ₛ).
    apply R_TLLam; intros l'. rewrite lbody_inst.
    replace (ℓₑ.[up θ].[l' .: ids]) with (ℓₑ.[l' .: θ]) by autosubst.
    rewrite <- (fmap_tsub_lshift θ s l'). apply IHtyped.
  - rewrite tsub_linst, <- lbody_inst. eapply R_TLApp; [| |apply (IHtyped S1 S2 L θ s)].
    + match goal with Hf : flowsto _ _ |- _ => apply (flowsto_lsubst _ _ θ) in Hf end.
      replace (ℓₑ.[up θ].[ℓ'.[θ] .: ids]) with (ℓₑ.[ℓ' .: ids].[θ]) by autosubst. assumption.
    + rewrite lbody_inst, <- tsub_linst. by apply tsub_flowsto.
  - eapply R_If; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)
                 |apply (IHtyped3 S1 S2 L θ s)|by apply tsub_flowsto].
  - eapply R_Pair; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)].
  - eapply R_Proj1; [apply (IHtyped S1 S2 L θ s)|by apply tsub_flowsto].
  - eapply R_Proj2; [apply (IHtyped S1 S2 L θ s)|by apply tsub_flowsto].
  - eapply R_InjL; apply (IHtyped S1 S2 L θ s).
  - eapply R_InjR; apply (IHtyped S1 S2 L θ s).
  - eapply R_Case; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)
                   |apply (IHtyped3 S1 S2 L θ s)|by apply tsub_flowsto].
  - eapply R_Alloc; [apply (IHtyped S1 S2 L θ s)|by apply tsub_flowsto].
  - eapply R_Store; [apply (IHtyped1 S1 S2 L θ s)|apply (IHtyped2 S1 S2 L θ s)|].
    match goal with Hf : type_flowsto _ _ |- _ => by apply (tsub_flowsto θ s) in Hf end.
  - eapply R_Load; [apply (IHtyped S1 S2 L θ s)|by apply tsub_secsub|by apply tsub_flowsto].
  - change (tsub θ s (TExist τ @ ⊥ₛ)) with (TExist (τ.|[θ].|[up s]) @ ⊥ₛ).
    eapply R_Pack. rewrite <- tsub_inst. apply (IHtyped S1 S2 L θ s).
  - eapply R_Unpack; [by apply tsub_flowsto|apply (IHtyped1 S1 S2 L θ s)|].
    intros t. rewrite <- tsub_inst_body, <- (tsub_shift θ s t τ2), <- (fmap_tsub_shift θ s t).
    apply (IHtyped2 S1 S2 L θ (t .: s)).
  - change (tsub θ s (TRec τ @ ⊥ₛ)) with (TRec (τ.|[θ].|[up s]) @ ⊥ₛ).
    eapply R_Fold. change (TRec (τ.|[θ].|[up s])) with ((TRec τ).|[θ].[s]).
    rewrite <- tsub_inst. apply (IHtyped S1 S2 L θ s).
  - rewrite tsub_inst.
    change ((TRec τ).|[θ].[s]) with (TRec (τ.|[θ].|[up s])).
    eapply R_Unfold; [|apply (IHtyped S1 S2 L θ s)].
    change (TRec (τ.|[θ].|[up s])) with ((TRec τ).|[θ].[s]).
    rewrite <- tsub_inst. by apply tsub_flowsto.
  - eapply R_Sub; [apply (IHtyped S1 S2 L θ s)| |by apply tsub_secsub].
    apply flowsto_lflows, flowsto_lsubst; auto.
Qed.

End rel.
Notation htyping := (gmap loc sectype).

(* ---- part D ---- *)

Global Instance SubstLemmas_expr : SubstLemmas expr.
Proof. derive. Qed.

Section meta.
Context `{SecurityLattice label}.
Implicit Types (t : type) (τ : sectype) (s : var → type) (θ : var → label_term).

Definition Lsub (L L' : lrel) := ∀ a b τ, L a b τ → L' a b τ.
Definition Lcompat (S1 S2 : htyping) (L : lrel) :=
  ∀ a b τ, L a b τ → S1 !! a = Some τ ∧ S2 !! b = Some τ.

Lemma Ldiag_mono (S S' : htyping) : S ⊆ S' → Lsub (Ldiag S) (Ldiag S').
Proof. intros HS a b τ [-> Ha]. split; [done|]. eapply lookup_weaken; eauto. Qed.

Lemma Ldiag_compat (S : htyping) : Lcompat S S (Ldiag S).
Proof. intros a b τ [-> Ha]; auto. Qed.

Ltac R_cases := try (eapply R_High; eauto; fail); econstructor; eauto.

Lemma R_mono S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ →
  ∀ S1' S2' L', S1 ⊆ S1' → S2 ⊆ S2' → Lsub L L' → R S1' S2' L' Γ pc e1 e2 τ.
Proof.
  induction 1; intros S1' S2' L' HS1 HS2 HL.
  all: try (eapply R_High; [| |eapply IHR1|eapply IHR2]; eauto using Ldiag_mono; fail).
  all: econstructor; eauto.
  all: try (intros; eauto; fail).
  all: try (apply HL; auto).
Qed.

Lemma R_proj1 S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Lcompat S1 S2 L →
  R S1 S1 (Ldiag S1) Γ pc e1 e1 τ.
Proof.
  induction 1; intros Hc.
  all: try (eapply R_High; [| |eassumption|eassumption]; eauto; fail).
  all: try (econstructor; eauto; intros; eauto; fail).
  all: eapply R_Loc; split; [done|]; match goal with HL : ?LL _ _ _ |- _ => by apply (Hc _ _ _ HL) end.
Qed.

Lemma R_proj2 S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Lcompat S1 S2 L →
  R S2 S2 (Ldiag S2) Γ pc e2 e2 τ.
Proof.
  induction 1; intros Hc.
  all: try (eapply R_High; [| |eassumption|eassumption]; eauto; fail).
  all: try (econstructor; eauto; intros; eauto; fail).
  all: eapply R_Loc; split; [done|]; match goal with HL : ?LL _ _ _ |- _ => by apply (Hc _ _ _ HL) end.
Qed.
Lemma R_val_pc S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → is_Some (to_val e1) →
  ∀ pc', R S1 S2 L Γ pc' e1 e2 τ.
Proof.
  induction 1; intros Hv pc''; simpl in Hv; try (destruct Hv; discriminate).
  all: try (econstructor; eauto; fail).
  - destruct (to_val a1) eqn:?, (to_val b1) eqn:?; simpl in Hv; try (destruct Hv; discriminate).
    econstructor; eauto.
  - apply fmap_is_Some in Hv. econstructor; eauto.
  - apply fmap_is_Some in Hv. econstructor; eauto.
  - destruct (to_val e1) eqn:?; simpl in Hv; try (destruct Hv; discriminate).
    econstructor; eauto.
  - destruct (to_val e1) eqn:?; simpl in Hv; try (destruct Hv; discriminate).
    econstructor; eauto.
  - eapply R_Sub; [eapply IHR; eauto|apply lflows_refl|eauto].
  - eapply R_High; [| |eassumption|eassumption]; eauto.
Qed.

Lemma R_rename S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ →
  ∀ Δ ξ, (∀ x τx, Γ !! x = Some τx → Δ !! ξ x = Some τx) →
  R S1 S2 L Δ pc e1.[ren ξ] e2.[ren ξ] τ.
Proof.
  induction 1; intros Δ ξ Hξ; simpl.
  all: try (eapply R_High; [| |eapply IHR1|eapply IHR2]; eauto; fail).
  all: try (replace (up (ren ξ)) with (ren (upren ξ) : var → expr) by autosubst).
  all: econstructor; eauto.
  all: try (intros; eapply IHR; intros [|x] ?; simpl; eauto; fail).
  all: try (eapply IHR2; intros [|x] ?; simpl; eauto; fail).
  all: try (eapply IHR3; intros [|x] ?; simpl; eauto; fail).
  all: try (intros; match goal with IH : ∀ t (Δ : list sectype) (ξ : var → var), _ |- _ => eapply IH end; intros [|x] ?; simpl; eauto; fail).
Qed.


Lemma up_ok S1 S2 L Γ Δ σ1 σ2 τ1 :
  (∀ x τx, Γ !! x = Some τx → ∀ pc', R S1 S2 L Δ pc' (σ1 x) (σ2 x) τx) →
  ∀ x τx, (τ1 :: Γ) !! x = Some τx → ∀ pc', R S1 S2 L (τ1 :: Δ) pc' (up σ1 x) (up σ2 x) τx.
Proof.
  intros Hσ [|x] τx Hx pc'; simpl in Hx.
  - simplify_eq. constructor. reflexivity.
  - unfold up; simpl. rewrite !rename_subst. eapply R_rename; eauto.
Qed.

Lemma R_subst S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Lcompat S1 S2 L →
  ∀ Δ σ1 σ2, (∀ x τx, Γ !! x = Some τx → ∀ pc', R S1 S2 L Δ pc' (σ1 x) (σ2 x) τx) →
  R S1 S2 L Δ pc e1.[σ1] e2.[σ2] τ.
Proof.
  induction 1; intros Hc Δ σ1 σ2 Hσ; simpl.
  all: try (eapply R_High; [| |eapply IHR1|eapply IHR2]; eauto using Ldiag_compat;
            intros; [eapply R_proj1|eapply R_proj2]; eauto; fail).
  all: try (by eapply Hσ).
  all: econstructor; eauto.
  all: try (intros; eapply IHR; eauto using up_ok; fail).
  all: try (eapply IHR2; eauto using up_ok; fail).
  all: try (eapply IHR3; eauto using up_ok; fail).
  all: try (intros; match goal with IH : ∀ t, Lcompat _ _ _ → _ |- _ => eapply IH end; eauto using up_ok; fail).
Qed.

(** * Subtyping inversion *)

Definition sub_shape (t1 t2 : type) : Prop :=
  match t1, t2 with
  | TUnit, TUnit | TBool, TBool | TNat, TNat => True
  | TVar x, TVar y => x = y
  | TRef τ1, TRef τ2 => τ1 = τ2
  | TArrow e1 a1 b1, TArrow e2 a2 b2 => a2 <:ₛ a1 ∧ b1 <:ₛ b2 ∧ e2 ⊑ₛ e1
  | TProd a1 b1, TProd a2 b2 => a1 <:ₛ a2 ∧ b1 <:ₛ b2
  | TSum a1 b1, TSum a2 b2 => a1 <:ₛ a2 ∧ b1 <:ₛ b2
  | TForall e1 a1, TForall e2 a2 => e2 ⊑ₛ e1 ∧ a1 <:ₛ a2
  | TLForall e1 a1, TLForall e2 a2 => e2 ⊑ₛ e1 ∧ a1 <:ₛ a2
  | TExist a1, TExist a2 => a1 = a2
  | TRec a1, TRec a2 => a1.|[TRec a1 .: ids] <:ₛ a2.|[TRec a2 .: ids]
  | _, _ => False
  end.

Lemma sub_shape_refl t : sub_shape t t.
Proof. destruct t; simpl; repeat split; auto using secsub_refl; constructor. Qed.

Lemma sub_shape_trans t1 t2 t3 : sub_shape t1 t2 → sub_shape t2 t3 → sub_shape t1 t3.
Proof.
  destruct t1, t2; simpl; try tauto; destruct t3; simpl; try tauto;
    intros; repeat match goal with Hc : _ ∧ _ |- _ => destruct Hc end;
    subst; repeat split; eauto using secsub_trans, FTrans.
Qed.

Lemma subtype_shape t1 t2 : t1 <: t2 → sub_shape t1 t2.
Proof.
  induction 1; simpl; eauto using sub_shape_refl, sub_shape_trans.
Qed.

Lemma secsub_inv t1 ℓ1 t2 ℓ2 : t1 @ ℓ1 <:ₛ t2 @ ℓ2 → ℓ1 ⊑ₛ ℓ2 ∧ sub_shape t1 t2.
Proof. inversion 1; subst; split; auto using subtype_shape. Qed.

(** * Canonical forms of related values *)

Definition VR (S1 S2 : htyping) (L : lrel) (Γ : list sectype) (v1 v2 : expr) (τ : sectype) : Prop :=
  match τ with
  | t @ ℓ =>
    match t with
    | TUnit => v1 = Unit ∧ v2 = Unit
    | TBool => ∃ b, v1 = Bool b ∧ v2 = Bool b
    | TNat => ∃ n, v1 = Nat n ∧ v2 = Nat n
    | TVar _ => False
    | TRef τ' => ∃ l1 l2, v1 = Loc l1 ∧ v2 = Loc l2 ∧ L l1 l2 τ'
    | TArrow ℓₑ τ1 τ2 => ∃ b1 b2 ℓₑ' τ1' τ2', v1 = Lam b1 ∧ v2 = Lam b2 ∧
        R S1 S2 L (τ1' :: Γ) ℓₑ' b1 b2 τ2' ∧ τ1 <:ₛ τ1' ∧ τ2' <:ₛ τ2 ∧ ℓₑ ⊑ₛ ℓₑ'
    | TProd τ1 τ2 => ∃ a1 b1 a2 b2 pc0 τ1' τ2', v1 = Pair a1 b1 ∧ v2 = Pair a2 b2 ∧
        R S1 S2 L Γ pc0 a1 a2 τ1' ∧ R S1 S2 L Γ pc0 b1 b2 τ2' ∧ τ1' <:ₛ τ1 ∧ τ2' <:ₛ τ2
    | TSum τ1 τ2 =>
        (∃ a1 a2 pc0 τ1', v1 = InjL a1 ∧ v2 = InjL a2 ∧ R S1 S2 L Γ pc0 a1 a2 τ1' ∧ τ1' <:ₛ τ1) ∨
        (∃ a1 a2 pc0 τ2', v1 = InjR a1 ∧ v2 = InjR a2 ∧ R S1 S2 L Γ pc0 a1 a2 τ2' ∧ τ2' <:ₛ τ2)
    | TForall ℓₑ τ' => ∃ b1 b2 ℓₑ' τ'', v1 = TLam b1 ∧ v2 = TLam b2 ∧
        (∀ t', R S1 S2 L Γ ℓₑ' b1 b2 τ''.|[t' .: ids]) ∧ τ'' <:ₛ τ' ∧ ℓₑ ⊑ₛ ℓₑ'
    | TLForall ℓₑ τ' => ∃ b1 b2 ℓₑ' τ'', v1 = TLLam b1 ∧ v2 = TLLam b2 ∧
        (∀ l', R S1 S2 L Γ ℓₑ'.[l' .: ids] b1 b2 τ''.|[l' .: ids]) ∧ τ'' <:ₛ τ' ∧ ℓₑ ⊑ₛ ℓₑ'
    | TExist τ' => ∃ a1 a2 pc0 t, v1 = Pack a1 ∧ v2 = Pack a2 ∧ R S1 S2 L Γ pc0 a1 a2 τ'.|[t .: ids]
    | TRec τ' => ∃ a1 a2 pc0, v1 = Fold a1 ∧ v2 = Fold a2 ∧ R S1 S2 L Γ pc0 a1 a2 τ'.|[TRec τ' .: ids]
    end
  end.

Ltac destr_hyps := repeat match goal with
  | Hc : ∃ _, _ |- _ => destruct Hc
  | Hc : _ ∧ _ |- _ => destruct Hc
  end.

Lemma VR_sub S1 S2 L Γ v1 v2 τ τ' : VR S1 S2 L Γ v1 v2 τ' → τ' <:ₛ τ → VR S1 S2 L Γ v1 v2 τ.
Proof.
  destruct τ' as [ℓ' t'], τ as [ℓ t]. intros HV [_ Hs]%secsub_inv.
  destruct t', t; simpl in *; try tauto; subst; auto.
  all: try destruct HV as [HV|HV]; destr_hyps; subst.
  all: try (left; repeat eexists; repeat split; eauto using secsub_trans, FTrans; fail).
  all: try (right; repeat eexists; repeat split; eauto using secsub_trans, FTrans; fail).
  all: try (repeat eexists; repeat split; eauto using secsub_trans, FTrans, secsub_subst; fail).
  all: try (repeat eexists; eapply R_Sub; eauto using lflows_refl; fail).
Qed.

Lemma high_secsub τ τ' : high (slab τ') → τ' <:ₛ τ → high (slab τ).
Proof.
  destruct τ, τ'; intros Hh [Hf _]%secsub_inv. simpl in *. eapply high_flowsto; eauto.
Qed.

Lemma val_inv S1 S2 L Γ pc v1 v2 τ : R S1 S2 L Γ pc v1 v2 τ →
  is_Some (to_val v1) → is_Some (to_val v2) →
  VR S1 S2 L Γ v1 v2 τ ∨
  (high (slab τ) ∧ VR S1 S1 (Ldiag S1) Γ v1 v1 τ ∧ VR S2 S2 (Ldiag S2) Γ v2 v2 τ).
Proof.
  induction 1; intros Hv1 Hv2; simpl in Hv1; try (destruct Hv1; discriminate).
  all: try (left; simpl; repeat eexists; eauto using secsub_refl, FRefl; fail).
  all: try (left; simpl; left; repeat eexists; eauto using secsub_refl, FRefl; fail).
  all: try (left; simpl; right; repeat eexists; eauto using secsub_refl, FRefl; fail).
  - destruct IHR as [HV|(Hh&HV1&HV2)]; auto.
    + left; eapply VR_sub; eauto.
    + right; repeat split; eauto using VR_sub, high_secsub.
  - right; split; [auto|].
    destruct IHR1 as [?|(?&?&?)]; destruct IHR2 as [?|(?&?&?)]; auto.
Qed.

End meta.

(* ---- part E ---- *)

Lemma to_of_val v : to_val (# v) = Some v.
Proof. induction v; simpl; rewrite ?IHv, ?IHv1, ?IHv2; reflexivity. Qed.

Lemma of_to_val e v : to_val e = Some v → # v = e.
Proof.
  revert v; induction e; intros v' Hv; simpl in Hv; try discriminate; simplify_option_eq;
    simpl; f_equal; auto.
Qed.

Lemma fill_item_val Ki e : is_Some (to_val (fill_item Ki e)) → is_Some (to_val e).
Proof.
  destruct Ki; simpl; intros [v Hv]; simplify_option_eq; eauto.
Qed.

Lemma fill_val K e : is_Some (to_val (fill K e)) → is_Some (to_val e).
Proof.
  revert e; induction K as [|Ki K IH]; intros e Hv; simpl in *; auto.
  apply IH in Hv. by apply fill_item_val in Hv.
Qed.

Lemma head_step_not_val e σ e' σ' : head_step e σ [] e' σ' [] → to_val e = None.
Proof. inversion 1; reflexivity. Qed.

Lemma val_stuck e σ e' σ' : is_Some (to_val e) → prim_step e σ [] e' σ' [] → False.
Proof.
  intros Hv [K e1 e2 -> -> Hh].
  apply fill_val in Hv. apply head_step_not_val in Hh. destruct Hv; congruence.
Qed.

Lemma fill_app K1 K2 e : fill (K1 ++ K2) e = fill K2 (fill K1 e).
Proof. unfold fill. by rewrite foldl_app. Qed.

Lemma prim_step_inv e σ e' σ' : prim_step e σ [] e' σ' [] →
  head_step e σ [] e' σ' [] ∨
  ∃ Ki e0 e0', e = fill_item Ki e0 ∧ e' = fill_item Ki e0' ∧ prim_step e0 σ [] e0' σ' [].
Proof.
  intros [K e1 e2 -> -> Hh]. induction K as [|Ki K _] using rev_ind.
  - by left.
  - right. exists Ki, (fill K e1), (fill K e2). rewrite !fill_app. simpl.
    repeat split; auto. econstructor; eauto.
Qed.

Lemma prim_step_ctx Ki e0 σ e0' σ' : prim_step e0 σ [] e0' σ' [] →
  prim_step (fill_item Ki e0) σ [] (fill_item Ki e0') σ' [].
Proof.
  intros [K e1 e2 -> -> Hh]. apply (Ectx_step _ _ _ _ _ _ (K ++ [Ki]) e1 e2); auto;
    by rewrite fill_app.
Qed.

Lemma head_prim e σ e' σ' : head_step e σ [] e' σ' [] → prim_step e σ [] e' σ' [].
Proof. intros. apply (Ectx_step _ _ _ _ _ _ [] e e'); auto. Qed.

Lemma head_ctx_step_val Ki e σ e' σ' :
  head_step (fill_item Ki e) σ [] e' σ' [] → is_Some (to_val e).
Proof.
  destruct Ki; simpl; inversion 1; subst; simpl; eauto; try by rewrite to_of_val.
  all: repeat match goal with Hx : to_val _ = Some _ |- _ => rewrite Hx; clear Hx end; simpl; eauto.
Qed.

Lemma of_val_inj v1 v2 : # v1 = # v2 → v1 = v2.
Proof. intros Heq. apply (f_equal to_val) in Heq. rewrite !to_of_val in Heq. congruence. Qed.

Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
  to_val e1 = None → to_val e2 = None →
  fill_item Ki1 e1 = fill_item Ki2 e2 → Ki1 = Ki2.
Proof.
  destruct Ki1, Ki2; simpl; intros H1 H2 Heq; inversion Heq; subst; auto;
    try (rewrite to_of_val in H1; discriminate);
    try (rewrite to_of_val in H2; discriminate).
  all: f_equal; apply of_val_inj; auto.
Qed.

Lemma fill_item_inj Ki e1 e2 : fill_item Ki e1 = fill_item Ki e2 → e1 = e2.
Proof. destruct Ki; simpl; intros Heq; inversion Heq; auto. Qed.

Lemma step_fill_item Ki e0 σ e' σ' : to_val e0 = None → prim_step (fill_item Ki e0) σ [] e' σ' [] →
  ∃ e0', e' = fill_item Ki e0' ∧ prim_step e0 σ [] e0' σ' [].
Proof.
  intros Hnv Hs. destruct (prim_step_inv _ _ _ _ Hs) as [Hh|(Ki' & e1 & e1' & Heq & -> & Hs')].
  - apply head_ctx_step_val in Hh. destruct Hh; congruence.
  - assert (to_val e1 = None) as Hnv'.
    { destruct (to_val e1) eqn:?; auto. exfalso; eapply val_stuck; eauto. }
    pose proof (fill_item_no_val_inj _ _ _ _ Hnv Hnv' Heq) as ->.
    apply fill_item_inj in Heq as ->. eauto.
Qed.

Lemma step_head e σ e' σ' : (∀ Ki e0, e = fill_item Ki e0 → is_Some (to_val e0)) →
  prim_step e σ [] e' σ' [] → head_step e σ [] e' σ' [].
Proof.
  intros Hv Hs. destruct (prim_step_inv _ _ _ _ Hs) as [Hh|(Ki & e0 & e0' & -> & -> & Hs')]; auto.
  exfalso. eapply val_stuck; [apply (Hv Ki e0)|]; eauto.
Qed.

(* ---- part F ---- *)

Section heaps.
Context `{SecurityLattice label}.
Implicit Types (S : htyping) (σ : gmap loc val).

Definition heap_typed S σ :=
  (∀ l, is_Some (S !! l) ↔ is_Some (σ !! l)) ∧
  (∀ l τ v, S !! l = Some τ → σ !! l = Some v → ∀ pc, R S S (Ldiag S) [] pc (# v) (# v) τ).
Definition Lbij (L : lrel) :=
  (∀ a b b' τ τ', L a b τ → L a b' τ' → b = b') ∧ (∀ a a' b τ τ', L a b τ → L a' b τ' → a = a').
Definition heapR S1 S2 L σ1 σ2 :=
  heap_typed S1 σ1 ∧ heap_typed S2 σ2 ∧ Lcompat S1 S2 L ∧ Lbij L ∧
  (∀ l1 l2 τ v1 v2, L l1 l2 τ → σ1 !! l1 = Some v1 → σ2 !! l2 = Some v2 →
     ∀ pc, R S1 S2 L [] pc (# v1) (# v2) τ).
Definition confined S σ σ' :=
  ∀ l τ, S !! l = Some τ → σ' !! l = σ !! l ∨ high (slab τ).
Definition Lext (L : lrel) l1 l2 τ : lrel := λ a b t, L a b t ∨ (a = l1 ∧ b = l2 ∧ t = τ).

Lemma Lsub_refl L : Lsub L L.
Proof. intros ???; auto. Qed.
Lemma Lsub_trans L1 L2 L3 : Lsub L1 L2 → Lsub L2 L3 → Lsub L1 L3.
Proof. intros H1 H2 ???; auto. Qed.
Lemma Lsub_ext L l1 l2 τ : Lsub L (Lext L l1 l2 τ).
Proof. intros ???; left; auto. Qed.
Lemma htyping_refl S : S ⊆ S.
Proof. reflexivity. Qed.
Lemma htyping_trans S1 S2 S3 : S1 ⊆ S2 → S2 ⊆ S3 → S1 ⊆ S3.
Proof. intros; etrans; eauto. Qed.

Lemma confined_refl S σ : confined S σ σ.
Proof. intros ???; auto. Qed.

Lemma heap_typed_none S σ l : heap_typed S σ → σ !! l = None → S !! l = None.
Proof.
  intros [Hd _] Hl. destruct (S !! l) eqn:HS; auto.
  destruct (proj1 (Hd l)) as [? Hx]; [eauto|congruence].
Qed.

Lemma confined_alloc S σ l v : heap_typed S σ → σ !! l = None → confined S σ (<[l:=v]> σ).
Proof.
  intros Ht Hl l' τ Hl'. left. destruct (decide (l = l')) as [->|Hne].
  - apply (heap_typed_none _ _ _ Ht) in Hl. congruence.
  - by rewrite lookup_insert_ne.
Qed.

Lemma confined_store S σ l v τ : S !! l = Some τ → high (slab τ) → confined S σ (<[l:=v]> σ).
Proof.
  intros Hl Hh l' τ' Hl'. destruct (decide (l = l')) as [->|Hne].
  - right. rewrite Hl in Hl'. by simplify_eq.
  - left. by rewrite lookup_insert_ne.
Qed.

Lemma heap_typed_alloc S σ l v τ : heap_typed S σ → σ !! l = None →
  (∀ pc, R S S (Ldiag S) [] pc (# v) (# v) τ) →
  heap_typed (<[l:=τ]> S) (<[l:=v]> σ) ∧ S ⊆ <[l:=τ]> S.
Proof.
  intros Ht Hl Hv. pose proof (heap_typed_none _ _ _ Ht Hl) as HSl.
  assert (S ⊆ <[l:=τ]> S) as Hsub by (by apply insert_subseteq).
  destruct Ht as [Hd Ht]. split; [split|done].
  - intros l'. destruct (decide (l = l')) as [->|Hne].
    + rewrite !lookup_insert_eq. split; eauto.
    + rewrite !lookup_insert_ne; auto.
  - intros l' τ' v' Hl1 Hl2 pc. destruct (decide (l = l')) as [->|Hne].
    + rewrite lookup_insert_eq in Hl1; rewrite lookup_insert_eq in Hl2. simplify_eq.
      eapply R_mono; eauto using Ldiag_mono.
    + rewrite lookup_insert_ne in Hl1 by auto; rewrite lookup_insert_ne in Hl2 by auto.
      eapply R_mono; eauto using Ldiag_mono.
Qed.

Lemma heap_typed_store S σ l v τ : heap_typed S σ → S !! l = Some τ →
  (∀ pc, R S S (Ldiag S) [] pc (# v) (# v) τ) → heap_typed S (<[l:=v]> σ).
Proof.
  intros [Hd Ht] Hl Hv. split.
  - intros l'. destruct (decide (l = l')) as [->|Hne].
    + rewrite lookup_insert_eq. split; eauto.
    + rewrite lookup_insert_ne; auto.
  - intros l' τ' v' Hl1 Hl2 pc. destruct (decide (l = l')) as [->|Hne].
    + rewrite lookup_insert_eq in Hl2. simplify_eq. auto.
    + rewrite lookup_insert_ne in Hl2; eauto.
Qed.

Lemma heapR_diag S σ : heap_typed S σ → heapR S S (Ldiag S) σ σ.
Proof.
  intros Ht. split; [done|split; [done|split; [apply Ldiag_compat|split]]].
  - split; intros ????? [-> _] [-> _]; done.
  - intros l1 l2 τ v1 v2 [-> Hl] Hv1 Hv2 pc. rewrite Hv1 in Hv2; simplify_eq. by eapply Ht.
Qed.

Lemma heapR_left S1 S2 L σ1 σ2 S1' σ1' : heapR S1 S2 L σ1 σ2 → S1 ⊆ S1' →
  heap_typed S1' σ1' → confined S1 σ1 σ1' → heapR S1' S2 L σ1' σ2.
Proof.
  intros (Ht1 & Ht2 & Hc & Hb & Hrel) HS Ht1' Hconf.
  split; [done|split;[done|split;[|split;[done|]]]].
  - intros a b τ HL. destruct (Hc _ _ _ HL). split; auto. eapply lookup_weaken; eauto.
  - intros l1 l2 τ v1 v2 HL Hv1 Hv2 pc. destruct (Hc _ _ _ HL) as [HS1 HS2].
    destruct (Hconf _ _ HS1) as [Heq|Hh].
    + rewrite Heq in Hv1. eapply R_mono; [eapply Hrel; eauto|done|reflexivity|apply Lsub_refl].
    + eapply (R_High _ _ _ _ _ (slab τ)); auto.
      * eapply (proj2 Ht1'); eauto. eapply lookup_weaken; eauto.
      * eapply (proj2 Ht2); eauto.
Qed.

Lemma heapR_right S1 S2 L σ1 σ2 S2' σ2' : heapR S1 S2 L σ1 σ2 → S2 ⊆ S2' →
  heap_typed S2' σ2' → confined S2 σ2 σ2' → heapR S1 S2' L σ1 σ2'.
Proof.
  intros (Ht1 & Ht2 & Hc & Hb & Hrel) HS Ht2' Hconf.
  split; [done|split;[done|split;[|split;[done|]]]].
  - intros a b τ HL. destruct (Hc _ _ _ HL). split; auto. eapply lookup_weaken; eauto.
  - intros l1 l2 τ v1 v2 HL Hv1 Hv2 pc. destruct (Hc _ _ _ HL) as [HS1 HS2].
    destruct (Hconf _ _ HS2) as [Heq|Hh].
    + rewrite Heq in Hv2. eapply R_mono; [eapply Hrel; eauto|reflexivity|done|apply Lsub_refl].
    + eapply (R_High _ _ _ _ _ (slab τ)); auto.
      * eapply (proj2 Ht1); eauto.
      * eapply (proj2 Ht2'); eauto. eapply lookup_weaken; eauto.
Qed.

Lemma heapR_alloc S1 S2 L σ1 σ2 l1 l2 v1 v2 τ : heapR S1 S2 L σ1 σ2 →
  σ1 !! l1 = None → σ2 !! l2 = None → (∀ pc, R S1 S2 L [] pc (# v1) (# v2) τ) →
  heapR (<[l1:=τ]> S1) (<[l2:=τ]> S2) (Lext L l1 l2 τ) (<[l1:=v1]> σ1) (<[l2:=v2]> σ2) ∧
  S1 ⊆ <[l1:=τ]> S1 ∧ S2 ⊆ <[l2:=τ]> S2.
Proof.
  intros (Ht1 & Ht2 & Hc & [Hb1 Hb2] & Hrel) Hl1 Hl2 Hv.
  pose proof (heap_typed_none _ _ _ Ht1 Hl1) as HS1.
  pose proof (heap_typed_none _ _ _ Ht2 Hl2) as HS2.
  destruct (heap_typed_alloc S1 σ1 l1 v1 τ) as [Ht1' Hsub1]; auto.
  { intros pc. eapply R_proj1; eauto. }
  destruct (heap_typed_alloc S2 σ2 l2 v2 τ) as [Ht2' Hsub2]; auto.
  { intros pc. eapply R_proj2; eauto. }
  split; [|done]. split; [done|split;[done|split;[|split;[split|]]]].
  - intros a b t [HL|(->&->&->)].
    + destruct (Hc _ _ _ HL). split; eapply lookup_weaken; eauto.
    + by rewrite !lookup_insert_eq.
  - intros a b b' t t' [HL|(->&->&->)] [HL'|(?&->&->)]; eauto.
    + subst. destruct (Hc _ _ _ HL). congruence.
    + destruct (Hc _ _ _ HL'). congruence.
  - intros a a' b t t' [HL|(->&->&->)] [HL'|(->&?&->)]; eauto.
    + subst. destruct (Hc _ _ _ HL). congruence.
    + destruct (Hc _ _ _ HL'). congruence.
  - intros a b t w1 w2 [HL|(->&->&->)] Hw1 Hw2 pc.
    + destruct (Hc _ _ _ HL) as [Ha Hb].
      rewrite lookup_insert_ne in Hw1 by congruence.
      rewrite lookup_insert_ne in Hw2 by congruence.
      eapply R_mono; [eapply Hrel; eauto|done|done|apply Lsub_ext].
    + rewrite lookup_insert_eq in Hw1; rewrite lookup_insert_eq in Hw2. simplify_eq.
      eapply R_mono; [eapply Hv|done|done|apply Lsub_ext].
Qed.

Lemma heapR_store_low S1 S2 L σ1 σ2 l1 l2 v1 v2 τ : heapR S1 S2 L σ1 σ2 →
  L l1 l2 τ → (∀ pc, R S1 S2 L [] pc (# v1) (# v2) τ) →
  heapR S1 S2 L (<[l1:=v1]> σ1) (<[l2:=v2]> σ2).
Proof.
  intros (Ht1 & Ht2 & Hc & [Hb1 Hb2] & Hrel) HL Hv.
  destruct (Hc _ _ _ HL) as [HS1 HS2].
  split; [|split; [|split;[done|split;[split;done|]]]].
  - eapply heap_typed_store; eauto. intros; eapply R_proj1; eauto.
  - eapply heap_typed_store; eauto. intros; eapply R_proj2; eauto.
  - intros a b t w1 w2 HL' Hw1 Hw2 pc.
    destruct (Hc _ _ _ HL') as [Ha Hb].
    destruct (decide (a = l1)) as [->|Hne].
    + pose proof (Hb1 _ _ _ _ _ HL HL') as <-. rewrite lookup_insert_eq in Hw1; rewrite lookup_insert_eq in Hw2.
      simplify_eq. auto.
    + assert (b ≠ l2) by (intros ->; apply Hne; eapply Hb2; eauto).
      rewrite lookup_insert_ne in Hw1 by congruence.
      rewrite lookup_insert_ne in Hw2 by congruence. eauto.
Qed.

Lemma heapR_store_high S1 S2 L σ1 σ2 l1 l2 v1 v2 τ : heapR S1 S2 L σ1 σ2 →
  S1 !! l1 = Some τ → S2 !! l2 = Some τ → high (slab τ) →
  (∀ pc, R S1 S1 (Ldiag S1) [] pc (# v1) (# v1) τ) →
  (∀ pc, R S2 S2 (Ldiag S2) [] pc (# v2) (# v2) τ) →
  heapR S1 S2 L (<[l1:=v1]> σ1) (<[l2:=v2]> σ2).
Proof.
  intros HR Hl1 Hl2 Hh Hv1 Hv2.
  eapply heapR_right; [eapply heapR_left; [exact HR|reflexivity| |]| reflexivity | |].
  - eapply heap_typed_store; eauto. apply HR.
  - eapply confined_store; eauto.
  - eapply heap_typed_store; eauto. apply HR.
  - eapply confined_store; eauto.
Qed.

End heaps.

(* ---- part G ---- *)

Section head.
Context `{SecurityLattice label}.
Implicit Types (S : htyping) (σ : gmap loc val).

Lemma high_tf ℓ τ : high ℓ → type_flowsto τ ℓ → high (slab τ).
Proof. intros Hh Hf%type_flowsto_slab. eapply high_flowsto; eauto. Qed.

Lemma lflows_pc_join pc ℓ ℓₑ : pc ⊔ₛ ℓ ⊑ₛ ℓₑ → lflows pc ℓₑ.
Proof. intros Hf. eapply lflows_trans; [apply lflows_join_l|by apply flowsto_lflows]. Qed.

Lemma high_join ℓ pc ℓₑ : high ℓ → pc ⊔ₛ ℓ ⊑ₛ ℓₑ → high ℓₑ.
Proof.
  intros Hh Hf. eapply high_mono; [exact Hh|].
  eapply lflows_trans; [apply lflows_join_r|by apply flowsto_lflows].
Qed.

Lemma high_join_r ℓ pc : high ℓ → high (pc ⊔ₛ ℓ).
Proof. intros Hh. eapply high_mono; [exact Hh|apply lflows_join_r]. Qed.

Lemma val_some e v : to_val e = Some v → is_Some (to_val e).
Proof. eauto. Qed.

Lemma R_valpc S1 S2 L Γ pc e1 e2 τ v pc' :
  R S1 S2 L Γ pc e1 e2 τ → to_val e1 = Some v → R S1 S2 L Γ pc' e1 e2 τ.
Proof. intros HR Hv. eapply R_val_pc; eauto. Qed.

Lemma binop_R S1 S2 L Γ pc op n m ℓ :
  R S1 S2 L Γ pc (# binop_eval op n m) (# binop_eval op n m) (binop_type op @ ℓ).
Proof.
  destruct op; simpl; (eapply R_Sub; [constructor|apply lflows_refl|constructor; [constructor|constructor]]).
Qed.

(** Builders: given the canonical form of the eliminated value(s), build the
    relation for the reducts at a suitable pc. *)

Lemma app_build S1 S2 L b1 b2 w1 w2 ℓₑ τ1 τ2 ℓ0 pc' :
  Lcompat S1 S2 L → VR S1 S2 L [] (Lam b1) (Lam b2) (TArrow ℓₑ τ1 τ2 @ ℓ0) →
  (∀ pc, R S1 S2 L [] pc w1 w2 τ1) → lflows pc' ℓₑ →
  R S1 S2 L [] pc' b1.[w1 .: ids] b2.[w2 .: ids] τ2.
Proof.
  intros Hc (b1' & b2' & ℓₑ' & τ1' & τ2' & Heq1 & Heq2 & Hb & Hs1 & Hs2 & Hf) Hw Hpc.
  simplify_eq.
  eapply R_Sub; [eapply R_subst; [exact Hb|exact Hc|]| |exact Hs2].
  - intros [|x] τx Hx pc''; simpl in Hx; [|discriminate]. simplify_eq.
    eapply R_Sub; [apply Hw|apply lflows_refl|exact Hs1].
  - eapply lflows_trans; [exact Hpc|by apply flowsto_lflows].
Qed.

Lemma tapp_build S1 S2 L b1 b2 ℓₑ τ ℓ0 pc' t' :
  VR S1 S2 L [] (TLam b1) (TLam b2) (TForall ℓₑ τ @ ℓ0) → lflows pc' ℓₑ →
  R S1 S2 L [] pc' b1 b2 τ.|[t' .: ids].
Proof.
  intros (b1' & b2' & ℓₑ' & τ' & Heq1 & Heq2 & Hb & Hs & Hf) Hpc. simplify_eq.
  eapply R_Sub; [apply Hb| |by apply secsub_subst].
  eapply lflows_trans; [exact Hpc|by apply flowsto_lflows].
Qed.

Lemma tlapp_build S1 S2 L b1 b2 ℓₑ τ ℓ0 pc' l' :
  VR S1 S2 L [] (TLLam b1) (TLLam b2) (TLForall ℓₑ τ @ ℓ0) → lflows pc' ℓₑ.[l' .: ids] →
  R S1 S2 L [] pc' b1 b2 τ.|[l' .: ids].
Proof.
  intros (b1' & b2' & ℓₑ' & τ' & Heq1 & Heq2 & Hb & Hs & Hf) Hpc. simplify_eq.
  eapply R_Sub; [apply Hb| |by apply secsub_lsubst].
  eapply lflows_trans; [exact Hpc|]. by apply flowsto_lflows, flowsto_lsubst.
Qed.

Lemma case_build S1 S2 L g1 g2 a1 a2 b1 b2 e1' e2' τ1 τ2 τ ℓ0 pc' σ1 σ2 σ1' σ2' :
  Lcompat S1 S2 L → VR S1 S2 L [] g1 g2 (TSum τ1 τ2 @ ℓ0) →
  R S1 S2 L [τ1] pc' a1 a2 τ → R S1 S2 L [τ2] pc' b1 b2 τ →
  head_step (Case g1 a1 b1) σ1 [] e1' σ1' [] → head_step (Case g2 a2 b2) σ2 [] e2' σ2' [] →
  R S1 S2 L [] pc' e1' e2' τ.
Proof.
  intros Hc HV Ha Hb Hs1 Hs2.
  destruct HV as [(w1 & w2 & pc0 & τ1' & -> & -> & Hw & Hsub)|(w1 & w2 & pc0 & τ2' & -> & -> & Hw & Hsub)];
    inversion Hs1; subst; inversion Hs2; subst.
  - eapply R_subst; [exact Ha|exact Hc|].
    intros [|x] τx Hx pc''; simpl in Hx; [|discriminate]. simplify_eq.
    eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|exact Hsub].
  - eapply R_subst; [exact Hb|exact Hc|].
    intros [|x] τx Hx pc''; simpl in Hx; [|discriminate]. simplify_eq.
    eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|exact Hsub].
Qed.

Lemma unpack_build S1 S2 L w1 w2 b1 b2 τ1 τ2 ℓ0 pc' :
  Lcompat S1 S2 L → VR S1 S2 L [] (Pack w1) (Pack w2) (TExist τ1 @ ℓ0) →
  is_Some (to_val w1) →
  (∀ t, R S1 S2 L [τ1.|[t .: ids]] pc' b1 b2 τ2) →
  R S1 S2 L [] pc' b1.[w1 .: ids] b2.[w2 .: ids] τ2.
Proof.
  intros Hc (a1 & a2 & pc0 & t & Heq1 & Heq2 & Hw) Hv Hb. simplify_eq.
  eapply R_subst; [apply (Hb t)|exact Hc|].
  intros [|x] τx Hx pc''; simpl in Hx; [|discriminate]. simplify_eq.
  eapply R_val_pc; eauto.
Qed.

Lemma VR_ref_diag S Γ e1 e2 τ ℓ :
  VR S S (Ldiag S) Γ e1 e2 (TRef τ @ ℓ) → ∃ l, e1 = Loc l ∧ e2 = Loc l ∧ S !! l = Some τ.
Proof. intros (l1 & l2 & -> & -> & -> & Hl). eauto. Qed.


Definition BothOK S1 S2 L pc τ e1' e2' σ1' σ2' :=
  ∃ S1' S2' L', S1 ⊆ S1' ∧ S2 ⊆ S2' ∧ Lsub L L' ∧
    R S1' S2' L' [] pc e1' e2' τ ∧ heapR S1' S2' L' σ1' σ2'.

Lemma BothOK_same S1 S2 L pc τ e1' e2' σ1 σ2 :
  R S1 S2 L [] pc e1' e2' τ → heapR S1 S2 L σ1 σ2 → BothOK S1 S2 L pc τ e1' e2' σ1 σ2.
Proof. intros. exists S1, S2, L. split; [reflexivity|split;[reflexivity|split;[apply Lsub_refl|split; auto]]]. Qed.

Ltac solve_isval := simpl; repeat match goal with Hx : to_val _ = Some _ |- _ => rewrite Hx; clear Hx end; simpl; eauto.

Ltac vinv HR := destruct (val_inv _ _ _ _ _ _ _ _ HR) as [?HV|(?Hhi & ?HV1 & ?HV2)];
  [solve_isval|solve_isval| |].

Lemma head_pair S1 S2 L pc e1 e2 τ σ1 σ2 e1' σ1' e2' σ2' :
  R S1 S2 L [] pc e1 e2 τ → heapR S1 S2 L σ1 σ2 →
  head_step e1 σ1 [] e1' σ1' [] → head_step e2 σ2 [] e2' σ2' [] →
  BothOK S1 S2 L pc τ e1' e2' σ1' σ2' ∧
  (high pc → confined S1 σ1 σ1' ∧ confined S2 σ2 σ2').
Proof.
  intros HR. remember [] as Γ eqn:HΓ.
  revert σ1 σ2 e1' σ1' e2' σ2'.
  induction HR; intros σ1 σ2 e1' σ1' e2' σ2' Hh Hs1 Hs2; subst Γ;
    try (inversion Hs1; fail).
  all: assert (Hc : Lcompat S1 S2 L) by apply Hh.
  - (* BinOp *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR1; [vinv HR2|].
    + destruct HV as (? & [=] & [=]); destruct HV0 as (? & [=] & [=]); subst. apply binop_R.
    + eapply (R_High _ _ _ _ _ (ℓ1 ⊔ₛ ℓ2)); try apply binop_R;
        eapply high_mono; eauto using lflows_join_r.
    + eapply (R_High _ _ _ _ _ (ℓ1 ⊔ₛ ℓ2)); try apply binop_R;
        eapply high_mono; eauto using lflows_join_l.
  - (* App *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR1.
    + eapply app_build; eauto using lflows_pc_join. intros; eapply R_valpc; eauto.
    + eapply (R_High _ _ _ _ _ ℓₑ); [eapply high_join; eauto|eapply high_tf; eauto| |].
      * eapply app_build; eauto using Ldiag_compat, lflows_refl.
        intros; eapply R_valpc; [eapply R_proj1|]; eauto.
      * eapply app_build; eauto using Ldiag_compat, lflows_refl.
        intros; eapply R_valpc; [eapply R_proj2|]; eauto.
  - (* LetIn *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    eapply R_subst; [exact HR2|exact Hc|].
    intros [|x] τx Hx pc''; simpl in Hx; [|discriminate]. simplify_eq.
    eapply R_valpc; eauto.
  - (* Seq *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. by apply BothOK_same.
  - (* TApp *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR.
    + eapply tapp_build; eauto using lflows_pc_join.
    + eapply (R_High _ _ _ _ _ ℓₑ); [eapply high_join; eauto|eapply high_tf; eauto| |];
        eapply tapp_build; eauto using lflows_refl.
  - (* TLApp *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR.
    + eapply tlapp_build; eauto using lflows_pc_join.
    + eapply (R_High _ _ _ _ _ (ℓₑ.[l' .: ids])); [eapply high_join; eauto|eapply high_tf; eauto| |];
        eapply tlapp_build; eauto using lflows_refl.
  - (* If *)
    assert (σ1' = σ1 ∧ σ2' = σ2) as [-> ->] by (inversion Hs1; inversion Hs2; subst; auto).
    split; [|intros; split; apply confined_refl].
    assert (Hg : ∃ bb1 bb2, g1 = Bool bb1 ∧ g2 = Bool bb2) by (inversion Hs1; inversion Hs2; eauto).
    destruct Hg as (bb1 & bb2 & -> & ->).
    vinv HR1.
    + destruct HV as (b & [=] & [=]); subst.
      inversion Hs1; subst; inversion Hs2; subst; apply BothOK_same; auto;
        (eapply R_Sub; [eauto|apply lflows_join_l|apply secsub_refl]).
    + inversion Hs1; subst; inversion Hs2; subst; apply BothOK_same; auto;
      (eapply (R_High _ _ _ _ _ (pc ⊔ₛ ℓ));
        [apply high_join_r; eauto|eapply high_tf; eauto|eapply R_proj1|eapply R_proj2]; eauto).
  - (* Proj1 *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    repeat match goal with Hx : to_val ?e = Some ?v |- context [of_val ?v] => rewrite (of_to_val e v Hx) end.
    vinv HR.
    + destruct HV as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha & Hb & Hs & _). subst.
      eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|exact Hs].
    + destruct HV1 as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha & Hb & Hs & _).
      destruct HV2 as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha' & Hb' & Hs' & _). subst.
      eapply (R_High _ _ _ _ _ ℓ); [auto|eapply high_tf; eauto| |];
        (eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|eauto]).
  - (* Proj2 *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    repeat match goal with Hx : to_val ?e = Some ?v |- context [of_val ?v] => rewrite (of_to_val e v Hx) end.
    vinv HR.
    + destruct HV as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha & Hb & _ & Hs). subst.
      eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|exact Hs].
    + destruct HV1 as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha & Hb & _ & Hs).
      destruct HV2 as (? & ? & ? & ? & ? & ? & ? & [=] & [=] & Ha' & Hb' & _ & Hs'). subst.
      eapply (R_High _ _ _ _ _ ℓ); [auto|eapply high_tf; eauto| |];
        (eapply R_Sub; [eapply R_valpc; eauto|apply lflows_refl|eauto]).
  - (* Case *)
    split; [|intros; inversion Hs1; inversion Hs2; subst; split; apply confined_refl].
    assert (σ1' = σ1 ∧ σ2' = σ2) as [-> ->] by (inversion Hs1; inversion Hs2; subst; auto).
    apply BothOK_same; [|done].
    assert (is_Some (to_val g1) ∧ is_Some (to_val g2)) as [Hg1 Hg2].
    { split; [apply (head_ctx_step_val (CaseCtx a1 b1) _ _ _ _ Hs1)
             |apply (head_ctx_step_val (CaseCtx a2 b2) _ _ _ _ Hs2)]. }
    destruct (val_inv _ _ _ _ _ _ _ _ HR1 Hg1 Hg2) as [HV|(Hhi & HV1 & HV2)].
    + eapply R_Sub; [eapply case_build; eauto|apply lflows_join_l|apply secsub_refl].
    + eapply (R_High _ _ _ _ _ (pc ⊔ₛ ℓ)); [apply high_join_r; eauto|eapply high_tf; eauto| |].
      * eapply case_build; eauto using Ldiag_compat, R_proj1.
      * eapply case_build; eauto using Ldiag_compat, R_proj2.
  - (* Alloc *)
    inversion Hs1; subst; inversion Hs2; subst.
    destruct (heapR_alloc S1 S2 L σ1 σ2 l l0 v v0 τ) as (Hh' & Hsub1 & Hsub2); auto.
    { intros pc'. rewrite (of_to_val e1 v), (of_to_val e2 v0) by done. eapply R_valpc; eauto. }
    split.
    + exists (<[l:=τ]> S1), (<[l0:=τ]> S2), (Lext L l l0 τ).
      split; [done|split;[done|split;[apply Lsub_ext|split; [|exact Hh']]]].
      apply R_Loc. right; auto.
    + intros _. split; eapply confined_alloc; eauto; apply Hh.
  - (* Store *)
    inversion Hs1; subst; inversion Hs2; subst.
    assert (Hv1 : ∀ pc', R S1 S2 L [] pc' (# v) (# v0) τ).
    { intros pc'. rewrite (of_to_val b1 v), (of_to_val b2 v0) by done. eapply R_valpc; eauto. }
    vinv HR1.
    + destruct HV as (l1 & l2 & [=] & [=] & HL). subst.
      destruct (Hc _ _ _ HL) as [HS1 HS2].
      split.
      * apply BothOK_same; [constructor|]. eapply heapR_store_low; eauto.
      * intros Hpc. assert (high (slab τ)) by (eapply high_tf; [|eauto]; by apply high_mono with pc; [|apply lflows_join_l]).
        split; eapply confined_store; eauto.
    + apply VR_ref_diag in HV1 as (l1 & [=] & _ & HS1).
      apply VR_ref_diag in HV2 as (l2 & [=] & _ & HS2). subst.
      assert (high (slab τ)) by (eapply high_tf; [|eauto]; by apply high_join_r).
      split.
      * apply BothOK_same; [constructor|]. eapply heapR_store_high; eauto.
        -- intros; eapply R_proj1; eauto.
        -- intros; eapply R_proj2; eauto.
      * intros _. split; eapply confined_store; eauto.
  - (* Load *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR.
    + destruct HV as (l1 & l2 & [=] & [=] & HL). subst.
      eapply R_Sub; [eapply Hh; eauto|apply lflows_refl|done].
    + apply VR_ref_diag in HV1 as (l1 & [=] & _ & HS1).
      apply VR_ref_diag in HV2 as (l2 & [=] & _ & HS2). subst.
      eapply (R_High _ _ _ _ _ ℓ); [auto|eapply high_tf; eauto| |];
        (eapply R_Sub; [|apply lflows_refl|eauto]).
      * eapply (proj2 (proj1 Hh)); eauto.
      * eapply (proj2 (proj1 (proj2 Hh))); eauto.
  - (* Unpack *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR.
    + eapply R_Sub; [eapply unpack_build; eauto|apply lflows_join_l|apply secsub_refl].
    + eapply (R_High _ _ _ _ _ (pc ⊔ₛ ℓ)); [apply high_join_r; eauto|eapply high_tf; eauto| |].
      * eapply unpack_build; eauto using Ldiag_compat. intros; eapply R_proj1; eauto.
      * eapply unpack_build; eauto using Ldiag_compat. intros; eapply R_proj2; eauto.
  - (* Unfold *)
    inversion Hs1; subst; inversion Hs2; subst.
    split; [|intros; split; apply confined_refl]. apply BothOK_same; [|done].
    vinv HR.
    + destruct HV as (? & ? & ? & [=] & [=] & Ha). subst. eapply R_valpc; eauto.
    + destruct HV1 as (? & ? & ? & [=] & [=] & Ha).
      destruct HV2 as (? & ? & ? & [=] & [=] & Ha'). subst.
      eapply (R_High _ _ _ _ _ ℓ); [auto|eapply high_tf; eauto| |]; eapply R_valpc; eauto.
  - (* Sub *)
    destruct (IHHR eq_refl _ _ _ _ _ _ Hh Hs1 Hs2) as [(S1' & S2' & L' & ? & ? & ? & HR' & Hh') Hconf].
    split.
    + exists S1', S2', L'. split; [done|split;[done|split;[done|split;[eapply R_Sub; eauto|done]]]].
    + intros Hpc. apply Hconf. eapply high_mono; eauto.
  - (* High *)
    pose proof Hh as (Ht1 & Ht2 & Hc' & Hb & Hrel).
    destruct (IHHR1 eq_refl _ _ _ _ _ _ (heapR_diag _ _ Ht1) Hs1 Hs1)
      as [(S1a & S1b & L1 & Hsa & _ & _ & HR1' & Hh1) Hconf1].
    destruct (IHHR2 eq_refl _ _ _ _ _ _ (heapR_diag _ _ Ht2) Hs2 Hs2)
      as [(S2a & S2b & L2 & _ & Hsb & _ & HR2' & Hh2) Hconf2].
    destruct (Hconf1 H0) as [Hc1 _]. destruct (Hconf2 H0) as [_ Hc2].
    split.
    + exists S1a, S2b, L. split; [done|split;[done|split;[apply Lsub_refl|split]]].
      * eapply (R_High _ _ _ _ _ pc'); auto.
        -- eapply R_proj1; eauto. apply Hh1.
        -- eapply R_proj2; eauto. apply Hh2.
      * eapply heapR_right; [eapply heapR_left; [exact Hh|exact Hsa|apply Hh1|exact Hc1]
                            |exact Hsb|apply Hh2|exact Hc2].
    + intros _. split; auto.
Qed.

End head.

(* ---- part H ---- *)

Section steps.
Context `{SecurityLattice label}.
Implicit Types (S : htyping) (σ : gmap loc val).

Ltac solve_isval := simpl; rewrite ?to_of_val;
  repeat match goal with Hx : to_val _ = Some _ |- _ => rewrite Hx; clear Hx end; simpl; eauto.

Lemma unary_step_gen S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ →
  S2 = S1 → L = Ldiag S1 → e2 = e1 → Γ = [] →
  ∀ σ e' σ', heap_typed S1 σ → prim_step e1 σ [] e' σ' [] →
  ∃ S', S1 ⊆ S' ∧ R S' S' (Ldiag S') [] pc e' e' τ ∧ heap_typed S' σ' ∧
        (high pc → confined S1 σ σ').
Proof.
  induction 1; intros HS HL He HΓ σ e' σ' Ht Hs; subst; simplify_eq.
  all: try (exfalso; eapply val_stuck; [|exact Hs]; solve_isval; fail).
  all: try (match goal with Hx : [] !! _ = Some _ |- _ => discriminate Hx end).
  (* Sub *)
  all: try (destruct (IHR eq_refl eq_refl eq_refl eq_refl _ _ _ Ht Hs) as (S' & Hsub & HR' & Ht' & Hconf);
    exists S'; split; [done|split; [eapply R_Sub; eauto|split; [done|]]];
    intros Hpc; apply Hconf; eapply high_mono; eauto; fail).
  (* High *)
  all: try (destruct (IHR1 eq_refl eq_refl eq_refl eq_refl _ _ _ Ht Hs) as (S' & Hsub & HR' & Ht' & Hconf);
    exists S'; split; [done|split; [eapply (R_High _ _ _ _ _ pc'); eauto|split; [done|]]];
    intros _; auto; fail).
  all: destruct (prim_step_inv _ _ _ _ Hs) as [Hd|(Ki & c & c' & Heq & -> & Hst)].
  (* head steps *)
  all: try (match goal with |- context [R _ _ _ _ ?pc _ _ ?τ] =>
      match goal with Hd : head_step ?e _ _ _ _ _ |- _ =>
        assert (HRn : R S1 S1 (Ldiag S1) [] pc e e τ) by (econstructor; eauto);
        destruct (head_pair _ _ _ _ _ _ _ _ _ _ _ _ _ HRn (heapR_diag _ _ Ht) Hd Hd)
          as [(S1a & S1b & L1 & Hsa & _ & _ & HR1' & Hh1) Hconf1];
        exists S1a; split; [done|split; [eapply R_proj1; [exact HR1'|apply Hh1]|split; [apply Hh1|]]];
        intros Hpc; apply Hconf1; auto
      end end; fail).
  (* context steps *)
  all: destruct Ki; simpl in Heq; simplify_eq.
  all: match goal with
  | IH : _ = _ → _ = _ → _ = _ → _ = _ → ∀ σ e' σ', heap_typed _ σ → prim_step ?c σ [] e' σ' [] → _,
    Hst : prim_step ?c _ [] _ _ [] |- _ =>
    destruct (IH eq_refl eq_refl eq_refl eq_refl _ _ _ Ht Hst) as (S' & Hsub & HR' & Ht' & Hconf);
    exists S'; split; [done|split; [econstructor; eauto using R_mono, Ldiag_mono|split; [done|exact Hconf]]]
  end.
Qed.

Lemma unary_step S pc e τ σ e' σ' :
  R S S (Ldiag S) [] pc e e τ → heap_typed S σ → prim_step e σ [] e' σ' [] →
  ∃ S', S ⊆ S' ∧ R S' S' (Ldiag S') [] pc e' e' τ ∧ heap_typed S' σ' ∧ (high pc → confined S σ σ').
Proof. intros HR. eapply unary_step_gen; eauto. Qed.


Definition LeftOK S1 S2 L pc τ e1' e2 σ1' σ2 :=
  ∃ S1', S1 ⊆ S1' ∧ R S1' S2 L [] pc e1' e2 τ ∧ heapR S1' S2 L σ1' σ2.
Definition RightOK S1 S2 L pc τ e1 e2' σ1 σ2' :=
  ∃ S2', S2 ⊆ S2' ∧ R S1 S2' L [] pc e1 e2' τ ∧ heapR S1 S2' L σ1 σ2'.

Ltac val_children Hv :=
  simpl in Hv;
  repeat match type of Hv with
  | context [to_val ?x] => let E := fresh "Ev" in destruct (to_val x) eqn:E; simpl in Hv
  end;
  try (destruct Hv; discriminate).

Lemma step_val_left_gen S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Γ = [] →
  is_Some (to_val e1) → ∀ σ1 σ2 e2' σ2', heapR S1 S2 L σ1 σ2 → prim_step e2 σ2 [] e2' σ2' [] →
  RightOK S1 S2 L pc τ e1 e2' σ1 σ2'.
Proof.
  induction 1; intros HΓ Hv σ1 σ2 e2' σ2' Hh Hs; subst.
  all: try (exfalso; eapply val_stuck; [|exact Hs]; solve_isval; fail).
  all: try (match goal with Hx : [] !! _ = Some _ |- _ => discriminate Hx end).
  all: try (simpl in Hv; destruct Hv; discriminate).
  (* Sub *)
  all: try (destruct (IHR eq_refl Hv _ _ _ _ Hh Hs) as (S' & Hsub & HR' & Hh');
    exists S'; split; [done|split; [eapply R_Sub; eauto|done]]; fail).
  (* High *)
  all: try (pose proof Hh as (Ht1 & Ht2 & _);
    match goal with Hs0 : prim_step ?x _ _ _ _ _, HRu : R ?Sa ?Sa (Ldiag ?Sa) _ _ ?x ?x _, Ht0 : heap_typed ?Sa _ |- _ =>
      destruct (unary_step _ _ _ _ _ _ _ HRu Ht0 Hs0) as (S' & Hsub & HR' & Ht' & Hconf) end;
    exists S'; split; [done|split; [eapply (R_High _ _ _ _ _ pc'); eauto
                                   |eapply heapR_right; eauto]]; fail).
  all: val_children Hv.
  all: destruct (prim_step_inv _ _ _ _ Hs) as [Hd|(Ki & c & c' & Heq & -> & Hst)];
    [inversion Hd|].
  all: destruct Ki; simpl in Heq; simplify_eq.
  all: match goal with
  | IH : [] = [] → is_Some _ → ∀ σ1 σ2 e2' σ2', _ → prim_step ?c σ2 [] e2' σ2' [] → _,
    Hst : prim_step ?c _ [] _ _ [] |- _ =>
    destruct (IH eq_refl ltac:(eauto) _ _ _ _ Hh Hst) as (S' & Hsub & HR' & Hh');
    exists S'; split; [done|split; [econstructor; eauto using R_mono, htyping_refl, Lsub_refl|exact Hh']]
  end.
Qed.

Lemma step_val_right_gen S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Γ = [] →
  is_Some (to_val e2) → ∀ σ1 σ2 e1' σ1', heapR S1 S2 L σ1 σ2 → prim_step e1 σ1 [] e1' σ1' [] →
  LeftOK S1 S2 L pc τ e1' e2 σ1' σ2.
Proof.
  induction 1; intros HΓ Hv σ1 σ2 e1' σ1' Hh Hs; subst.
  all: try (exfalso; eapply val_stuck; [|exact Hs]; solve_isval; fail).
  all: try (match goal with Hx : [] !! _ = Some _ |- _ => discriminate Hx end).
  all: try (simpl in Hv; destruct Hv; discriminate).
  (* Sub *)
  all: try (destruct (IHR eq_refl Hv _ _ _ _ Hh Hs) as (S' & Hsub & HR' & Hh');
    exists S'; split; [done|split; [eapply R_Sub; eauto|done]]; fail).
  (* High *)
  all: try (pose proof Hh as (Ht1 & Ht2 & _);
    match goal with Hs0 : prim_step ?x _ _ _ _ _, HRu : R ?Sa ?Sa (Ldiag ?Sa) _ _ ?x ?x _, Ht0 : heap_typed ?Sa _ |- _ =>
      destruct (unary_step _ _ _ _ _ _ _ HRu Ht0 Hs0) as (S' & Hsub & HR' & Ht' & Hconf) end;
    exists S'; split; [done|split; [eapply (R_High _ _ _ _ _ pc'); eauto
                                   |eapply heapR_left; eauto]]; fail).
  all: val_children Hv.
  all: destruct (prim_step_inv _ _ _ _ Hs) as [Hd|(Ki & c & c' & Heq & -> & Hst)];
    [inversion Hd|].
  all: destruct Ki; simpl in Heq; simplify_eq.
  all: match goal with
  | IH : [] = [] → is_Some _ → ∀ σ1 σ2 e1' σ1', _ → prim_step ?c σ1 [] e1' σ1' [] → _,
    Hst : prim_step ?c _ [] _ _ [] |- _ =>
    destruct (IH eq_refl ltac:(eauto) _ _ _ _ Hh Hst) as (S' & Hsub & HR' & Hh');
    exists S'; split; [done|split; [econstructor; eauto using R_mono, htyping_refl, Lsub_refl|exact Hh']]
  end.
Qed.

Definition Tri S1 S2 L pc τ e1 e2 e1' e2' σ1 σ2 σ1' σ2' :=
  LeftOK S1 S2 L pc τ e1' e2 σ1' σ2 ∨ RightOK S1 S2 L pc τ e1 e2' σ1 σ2' ∨
  BothOK S1 S2 L pc τ e1' e2' σ1' σ2'.

Ltac rebuild_node := simpl; econstructor; eauto using R_mono, htyping_refl, Lsub_refl.

Ltac finish_left := match goal with
  | Hc : LeftOK _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hc as (S1' & Hsub & HR' & Hh');
      left; exists S1'; split; [done|split; [rebuild_node|exact Hh']]
  | Hc : RightOK _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hc as (S2' & Hsub & HR' & Hh');
      right; left; exists S2'; split; [done|split; [rebuild_node|exact Hh']]
  | Hc : BothOK _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hc as (S1' & S2' & L' & Hs1' & Hs2' & HL' & HR' & Hh');
      right; right; exists S1', S2', L';
      split; [done|split;[done|split;[done|split;[rebuild_node|exact Hh']]]]
  end.

Ltac dispatch Hh :=
  first
  [ match goal with
    | IH : [] = [] → ∀ σ1 σ2 e1' σ1' e2' σ2', _ → prim_step ?x1 σ1 [] e1' σ1' [] →
             prim_step ?x2 σ2 [] e2' σ2' [] → _,
      Hst1 : prim_step ?x1 _ [] _ _ [], Hst2 : prim_step ?x2 _ [] _ _ [] |- _ =>
      destruct (IH eq_refl _ _ _ _ _ _ Hh Hst1 Hst2) as [?Hc|[?Hc|?Hc]]; finish_left
    end
  | match goal with
    | HRc : R _ _ _ _ _ ?x1 ?x2 _, Hst1 : prim_step ?x1 _ [] _ _ [] |- _ =>
      pose proof (step_val_right_gen _ _ _ _ _ _ _ _ HRc eq_refl ltac:(solve_isval) _ _ _ _ Hh Hst1)
        as ?Hc; finish_left
    end
  | match goal with
    | HRc : R _ _ _ _ _ ?x1 ?x2 _, Hst2 : prim_step ?x2 _ [] _ _ [] |- _ =>
      pose proof (step_val_left_gen _ _ _ _ _ _ _ _ HRc eq_refl ltac:(solve_isval) _ _ _ _ Hh Hst2)
        as ?Hc; finish_left
    end ].

Lemma step_pair_gen S1 S2 L Γ pc e1 e2 τ : R S1 S2 L Γ pc e1 e2 τ → Γ = [] →
  ∀ σ1 σ2 e1' σ1' e2' σ2', heapR S1 S2 L σ1 σ2 →
  prim_step e1 σ1 [] e1' σ1' [] → prim_step e2 σ2 [] e2' σ2' [] →
  Tri S1 S2 L pc τ e1 e2 e1' e2' σ1 σ2 σ1' σ2'.
Proof.
  induction 1; intros HΓ σ1 σ2 e1' σ1' e2' σ2' Hh Hs1 Hs2; subst.
  all: try (exfalso; eapply val_stuck; [|exact Hs1]; solve_isval; fail).
  all: try (match goal with Hx : [] !! _ = Some _ |- _ => discriminate Hx end).
  (* Sub *)
  all: try (destruct (IHR eq_refl _ _ _ _ _ _ Hh Hs1 Hs2)
      as [(S1' & Hsub & HR' & Hh')|[(S2' & Hsub & HR' & Hh')|(S1' & S2' & L' & Hs1' & Hs2' & HL' & HR' & Hh')]];
    [left; exists S1'; split; [done|split; [eapply R_Sub; eauto|done]]
    |right; left; exists S2'; split; [done|split; [eapply R_Sub; eauto|done]]
    |right; right; exists S1', S2', L'; split; [done|split;[done|split;[done|split;[eapply R_Sub; eauto|done]]]]];
    fail).
  (* High *)
  all: try (left; pose proof Hh as (Ht1 & Ht2 & _);
    match goal with HRu : R ?Sa ?Sa (Ldiag ?Sa) _ _ ?x ?x _, Ht0 : heap_typed ?Sa _ |- _ =>
      destruct (unary_step _ _ _ _ _ _ _ HRu Ht0 Hs1) as (S' & Hsub & HR' & Ht' & Hconf) end;
    exists S'; split; [done|split; [eapply (R_High _ _ _ _ _ pc'); eauto
                                   |eapply heapR_left; eauto]]; fail).
  all: destruct (prim_step_inv _ _ _ _ Hs1) as [Hd1|(Ki1 & c1 & c1' & Heq1 & -> & Hst1)];
       destruct (prim_step_inv _ _ _ _ Hs2) as [Hd2|(Ki2 & c2 & c2' & Heq2 & -> & Hst2)].
  (* head / head *)
  all: try (match goal with Hd1 : head_step ?x1 _ _ _ _ _, Hd2 : head_step ?x2 _ _ _ _ _ |- _ =>
        assert (HRn : R S1 S2 L [] pc x1 x2 _) by (econstructor; eauto);
        right; right; exact (proj1 (head_pair _ _ _ _ _ _ _ _ _ _ _ _ _ HRn Hh Hd1 Hd2))
      end; fail).
  (* head / ctx *)
  all: try (inversion Hd1; subst; destruct Ki2; simpl in Heq2; simplify_eq; dispatch Hh; fail).
  (* ctx / head *)
  all: try (inversion Hd2; subst; destruct Ki1; simpl in Heq1; simplify_eq; dispatch Hh; fail).
  (* ctx / ctx *)
  all: destruct Ki1; simpl in Heq1; simplify_eq; destruct Ki2; simpl in Heq2; simplify_eq; dispatch Hh.
Qed.

End steps.

(* ---- part I ---- *)

Section sim.
Context `{SecurityLattice label}.

Lemma step_val_left S1 S2 L pc τ e1 e2 σ1 σ2 e2' σ2' :
  R S1 S2 L [] pc e1 e2 τ → is_Some (to_val e1) → heapR S1 S2 L σ1 σ2 →
  prim_step e2 σ2 [] e2' σ2' [] → RightOK S1 S2 L pc τ e1 e2' σ1 σ2'.
Proof. intros. eapply step_val_left_gen; eauto. Qed.

Lemma step_val_right S1 S2 L pc τ e1 e2 σ1 σ2 e1' σ1' :
  R S1 S2 L [] pc e1 e2 τ → is_Some (to_val e2) → heapR S1 S2 L σ1 σ2 →
  prim_step e1 σ1 [] e1' σ1' [] → LeftOK S1 S2 L pc τ e1' e2 σ1' σ2.
Proof. intros. eapply step_val_right_gen; eauto. Qed.

Lemma nsteps_S_inv {A} (Rel : relation A) n x z :
  nsteps Rel (S n) x z → ∃ y, Rel x y ∧ nsteps Rel n y z.
Proof. inversion 1; eauto. Qed.

Lemma sim n : ∀ n1 n2, n1 + n2 ≤ n → ∀ S1 S2 L pc τ e1 e2 (σ1 σ2 : state) w1 w2 σ1f σ2f,
  R S1 S2 L [] pc e1 e2 τ → heapR S1 S2 L σ1 σ2 →
  nsteps pstep n1 (e1, σ1) (# w1, σ1f) → nsteps pstep n2 (e2, σ2) (# w2, σ2f) →
  ∃ S1' S2' L', R S1' S2' L' [] pc (# w1) (# w2) τ.
Proof.
  induction n as [|n IH]; intros n1 n2 Hle S1 S2 L pc τ e1 e2 σ1 σ2 w1 w2 σ1f σ2f HR Hh Hr1 Hr2.
  - assert (n1 = 0) as -> by lia. assert (n2 = 0) as -> by lia.
    inversion Hr1; inversion Hr2; subst. eauto.
  - destruct n1 as [|n1], n2 as [|n2].
    + inversion Hr1; inversion Hr2; subst. eauto.
    + inversion Hr1; subst.
      apply nsteps_S_inv in Hr2 as ([e2' σ2'] & Hs2 & Hr2). simpl in Hs2.
      destruct (step_val_left _ _ _ _ _ _ _ _ _ _ _ HR ltac:(rewrite to_of_val; eauto) Hh Hs2)
        as (S2' & _ & HR' & Hh').
      eapply (IH 0 n2); eauto. lia.
    + inversion Hr2; subst.
      apply nsteps_S_inv in Hr1 as ([e1' σ1'] & Hs1 & Hr1). simpl in Hs1.
      destruct (step_val_right _ _ _ _ _ _ _ _ _ _ _ HR ltac:(rewrite to_of_val; eauto) Hh Hs1)
        as (S1' & _ & HR' & Hh').
      eapply (IH n1 0); eauto. lia.
    + pose proof Hr1 as Hr1s; pose proof Hr2 as Hr2s.
      apply nsteps_S_inv in Hr1 as ([e1' σ1'] & Hs1 & Hr1'). simpl in Hs1.
      apply nsteps_S_inv in Hr2 as ([e2' σ2'] & Hs2 & Hr2'). simpl in Hs2.
      destruct (step_pair_gen _ _ _ _ _ _ _ _ HR eq_refl _ _ _ _ _ _ Hh Hs1 Hs2)
        as [(S1' & _ & HR' & Hh')|[(S2' & _ & HR' & Hh')|(S1' & S2' & L' & _ & _ & _ & HR' & Hh')]].
      * eapply (IH n1 (S n2)); [lia|exact HR'|exact Hh'|exact Hr1'|exact Hr2s].
      * eapply (IH (S n1) n2); [lia|exact HR'|exact Hh'|exact Hr1s|exact Hr2'].
      * eapply (IH n1 n2); eauto. lia.
Qed.

Lemma tsub_ids τ : tsub ids ids τ = τ.
Proof. unfold tsub. rewrite lsubst_id_s. apply subst_id_s. Qed.

Lemma bool_low S1 S2 L pc w1 w2 ℓ :
  R S1 S2 L [] pc (# w1) (# w2) (TBool @ ℓ) → ¬ high ℓ → w1 = w2.
Proof.
  intros HR Hnh.
  destruct (val_inv _ _ _ _ _ _ _ _ HR) as [HV|(Hh & _)]; [rewrite to_of_val; eauto|rewrite to_of_val; eauto| |].
  - destruct HV as (b & Hb1 & Hb2). rewrite <- Hb2 in Hb1. by apply of_val_inj.
  - by exfalso.
Qed.

End sim.

Section soundness.

Context `{SecurityLattice label}.

Theorem soundness_tini (e : expr) v1 v2 v1' v2' ℓ ℓ' :
    ℓ' ⋢ ζ →
    ℓ  ⊑ ζ →
    [TBool @ (LLabel ℓ')] # (LLabel ℓ) ⊢ₜ e : TBool @ (LLabel ℓ) →
    [] # (LLabel ℓ) ⊢ₜ #v1 : TBool @ (LLabel ℓ') →
    [] # (LLabel ℓ) ⊢ₜ #v2 : TBool @ (LLabel ℓ') →
    ((∃ σ1, rtc pstep (e.[# v1/], ∅) (# v1', σ1)) ∧
     (∃ σ2, rtc pstep (e.[# v2/], ∅) (# v2', σ2))) →
    v1' = v2'.
Proof.
  intros Hℓ' Hℓ He Hv1 Hv2 [[σ1 Hr1] [σ2 Hr2]].
  set (L0 := (λ _ _ _, False) : lrel).
  pose proof (embed _ _ _ _ He ∅ ∅ L0 ids ids) as HRe. simpl in HRe.
  pose proof (embed _ _ _ _ Hv1 ∅ ∅ (Ldiag ∅) ids ids) as HR1. simpl in HR1.
  pose proof (embed _ _ _ _ Hv2 ∅ ∅ (Ldiag ∅) ids ids) as HR2. simpl in HR2.
  assert (Hhigh : high (LLabel ℓ')) by (intros ρ; exact Hℓ').
  assert (Hrel : ∀ pc, R ∅ ∅ L0 [] pc (# v1) (# v2) (TBool @ LLabel ℓ')).
  { intros pc. eapply (R_High _ _ _ _ _ (LLabel ℓ')); [done|done| |];
      (eapply R_val_pc; [|rewrite to_of_val; eauto]); eauto. }
  assert (HRs : R ∅ ∅ L0 [] (LLabel ℓ) e.[# v1 .: ids] e.[# v2 .: ids] (TBool @ LLabel ℓ)).
  { eapply R_subst; [exact HRe| |].
    - intros ??? [].
    - intros [|x] τx Hx pc; simpl in Hx; [|discriminate]. simplify_eq. apply Hrel. }
  assert (Hh : heapR ∅ ∅ L0 ∅ ∅).
  { assert (heap_typed ∅ ∅).
    { split; [intros l; rewrite !lookup_empty; split; intros [? ?]; discriminate|].
      intros l τ v Hl. by rewrite lookup_empty in Hl. }
    split; [done|split;[done|split;[intros ??? []|split;[split; intros ????? []|]]]].
    intros ????? []. }
  apply rtc_nsteps in Hr1 as [n1 Hr1]. apply rtc_nsteps in Hr2 as [n2 Hr2].
  destruct (sim (n1 + n2) n1 n2 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ HRs Hh Hr1 Hr2)
    as (S1' & S2' & L' & HR').
  eapply bool_low; [exact HR'|].
  intros Hh'. apply (Hh' (λ _, ℓ)). exact Hℓ.
Qed.

End soundness.
