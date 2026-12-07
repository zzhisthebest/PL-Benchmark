From Stdlib Require Import PeanoNat Lia Wf_nat.
Require Import Syntax Algo.
Require Import Coq.Arith.Arith Coq.micromega.Lia.


Lemma Typ_eq_dec : forall (A B : Typ), ({A = B} + {A <> B}).
Proof. decide equality; apply Nat.eq_dec. Qed.
Lemma Env_eq_dec : forall (a b : Env), ({a = b} + {a <> b}).
Proof. decide equality; apply Typ_eq_dec. Qed.

Lemma punchIn_inj : forall k x y, punchIn k x = punchIn k y -> x = y.
Proof.
  intros k x y. unfold punchIn.
  destruct (k <=? x) eqn:H1; destruct (k <=? y) eqn:H2;
    [apply Nat.leb_le in H1; apply Nat.leb_le in H2
    |apply Nat.leb_le in H1; apply Nat.leb_gt in H2
    |apply Nat.leb_gt in H1; apply Nat.leb_le in H2
    |apply Nat.leb_gt in H1; apply Nat.leb_gt in H2]; lia.
Qed.

Lemma ty_shift_inj : forall A B k, ty_shift A k = ty_shift B k -> A = B.
Proof.
  induction A; destruct B; intros k H; simpl in H; try discriminate; auto.
  - injection H as H. apply punchIn_inj in H. congruence.
  - injection H as H1 H2. f_equal; eauto.
  - injection H as H1. f_equal; eauto.
Qed.

Definition punchOut (k x : nat) : nat := if k <? x then x - 1 else x.

Fixpoint ty_unshift (A : Typ) (k : nat) : Typ :=
  match A with
  | Int => Int
  | TVar X => TVar (punchOut k X)
  | Arr A B => Arr (ty_unshift A k) (ty_unshift B k)
  | All A => All (ty_unshift A (S k))
  end.

Lemma punchOut_punchIn : forall k x, punchOut k (punchIn k x) = x.
Proof.
  intros. unfold punchOut, punchIn.
  destruct (k <=? x) eqn:H1.
  - apply Nat.leb_le in H1. destruct (k <? S x) eqn:H2.
    + simpl. lia.
    + apply Nat.ltb_ge in H2. lia.
  - apply Nat.leb_gt in H1. destruct (k <? x) eqn:H2.
    + apply Nat.ltb_lt in H2. lia.
    + reflexivity.
Qed.

Lemma ty_unshift_shift : forall A k, ty_unshift (ty_shift A k) k = A.
Proof.
  induction A; intros k; simpl; try rewrite punchOut_punchIn; try rewrite IHA1; try rewrite IHA2;
    try rewrite IHA; auto.
Qed.

Lemma ty_shift_dec : forall A' k, {A | ty_shift A k = A'} + {~ exists A, ty_shift A k = A'}.
Proof.
  intros A' k.
  destruct (Typ_eq_dec (ty_shift (ty_unshift A' k) k) A') as [e|n].
  - left. exists (ty_unshift A' k). exact e.
  - right. intros [A e]. apply n. subst A'. rewrite ty_unshift_shift. reflexivity.
Qed.

Lemma lookupTy_dec : forall Δ x, {lookupTy Δ x} + {~ lookupTy Δ x}.
Proof.
  induction Δ; intros x.
  - right. intro H. inversion H.
  - destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + left. constructor.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
Qed.

Lemma lookupEx_dec : forall Δ x, {lookupEx Δ x} + {~ lookupEx Δ x}.
Proof.
  induction Δ; intros x.
  - right. intro H. inversion H.
  - destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + left. constructor.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
Qed.

Lemma lookupExTy'_dec : forall Δ x, {lookupExTy' Δ x} + {~ lookupExTy' Δ x}.
Proof.
  induction Δ; intros x.
  - right. intro H. inversion H.
  - destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + right. intro H. inversion H.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - destruct x.
    + left. constructor.
    + destruct (IHΔ x) as [h|h]; [left; constructor; auto | right; intro H; inversion H; subst; auto].
  - right. intro H. inversion H.
Qed.

Lemma lookupExTy_dec : forall Δ x, {A | lookupExTy Δ x A} + {forall A, ~ lookupExTy Δ x A}.
Proof.
  induction Δ; intros x.
  - right. intros A H. inversion H.
  - destruct (IHΔ x) as [[A h]|h]; [left; exists A; constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct x.
    + right. intros A H. inversion H.
    + destruct (IHΔ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct x.
    + right. intros A H. inversion H.
    + destruct (IHΔ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct x.
    + left. exists (ty_shift t 0). constructor.
    + destruct (IHΔ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - right. intros A H. inversion H.
Qed.

Lemma lookupExTy_fun : forall Δ x A A', lookupExTy Δ x A -> lookupExTy Δ x A' -> A = A'.
Proof.
  intros Δ x A A' H. revert A'.
  induction H; intros A'' H2; inversion H2; subst; auto;
    try (f_equal; eauto).
Qed.

Lemma lookupTm_dec : forall Γ x, {A | lookupTm Γ x A} + {forall A, ~ lookupTm Γ x A}.
Proof.
  induction Γ; intros x.
  - right. intros A H. inversion H.
  - destruct x.
    + left. exists t. constructor.
    + destruct (IHΓ x) as [[A h]|h]; [left; exists A; constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct (IHΓ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct (IHΓ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - destruct (IHΓ x) as [[A h]|h]; [left; exists (ty_shift A 0); constructor; auto | right; intros A H; inversion H; subst; eapply h; eauto].
  - right. intros A H. inversion H.
Qed.

Lemma lookupTm_fun : forall Γ x A A', lookupTm Γ x A -> lookupTm Γ x A' -> A = A'.
Proof.
  intros Δ x A A' H. revert A'.
  induction H; intros A'' H2; inversion H2; subst; auto;
    try (f_equal; eauto).
Qed.

Lemma lookupTy_lookupEx_excl : forall Δ x, lookupTy Δ x -> lookupEx Δ x -> False.
Proof.
  intros Δ x H. induction H; intros H2; inversion H2; subst; eauto.
Qed.
Lemma lookupTy_lookupExTy'_excl : forall Δ x, lookupTy Δ x -> lookupExTy' Δ x -> False.
Proof.
  intros Δ x H. induction H; intros H2; inversion H2; subst; eauto.
Qed.
Lemma lookupEx_lookupExTy'_excl : forall Δ x, lookupEx Δ x -> lookupExTy' Δ x -> False.
Proof.
  intros Δ x H. induction H; intros H2; inversion H2; subst; eauto.
Qed.
Lemma lookupExTy_lookupExTy' : forall Δ x A, lookupExTy Δ x A -> lookupExTy' Δ x.
Proof.
  intros Δ x A H. induction H; constructor; auto.
Qed.
Lemma lookupExTy'_lookupExTy : forall Δ x, lookupExTy' Δ x -> exists A, lookupExTy Δ x A.
Proof.
  intros Δ x H. induction H.
  - eexists. constructor.
  - destruct IHlookupExTy' as [C h]. eexists. constructor. eauto.
  - destruct IHlookupExTy' as [C h]. eexists. constructor. eauto.
  - destruct IHlookupExTy' as [C h]. eexists. constructor. eauto.
  - destruct IHlookupExTy' as [C h]. eexists. constructor. eauto.
Qed.

Lemma RegularTyp_dec : forall Γ A, {RegularTyp Γ A} + {~ RegularTyp Γ A}.
Proof.
  intros Γ A. revert Γ. induction A; intros Γ.
  - left. constructor.
  - destruct (lookupTy_dec Γ n) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct (IHA1 Γ) as [h1|h1]; [|right; intro H; inversion H; auto].
    destruct (IHA2 Γ) as [h2|h2]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct (IHA (TyCons Γ)) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
Qed.

Lemma TRegular_dec : forall Γ, {TRegular Γ} + {~ TRegular Γ}.
Proof.
  induction Γ.
  - left. constructor.
  - destruct IHΓ as [h|h]; [|right; intro H; inversion H; auto].
    destruct (RegularTyp_dec Γ t) as [h2|h2]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct IHΓ as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct IHΓ as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct IHΓ as [h|h]; [|right; intro H; inversion H; auto].
    destruct (RegularTyp_dec Γ t) as [h2|h2]; [left; constructor; auto | right; intro H; inversion H; auto].
  - right. intro H. inversion H.
Qed.

Lemma SRegular_dec : forall Γ, {SRegular Γ} + {~ SRegular Γ}.
Proof.
  induction Γ.
  - right. intro H. inversion H.
  - right. intro H. inversion H.
  - destruct IHΓ as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct IHΓ as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct IHΓ as [h|h]; [|right; intro H; inversion H; auto].
    destruct (RegularTyp_dec Γ t) as [h2|h2]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct (TRegular_dec Γ) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
Qed.

Lemma substEnv_lookupEx : forall A x Δ Ψ, substEnv A x Δ Ψ -> lookupEx Δ x.
Proof.
  intros A x Δ Ψ H. induction H; constructor; auto.
Qed.

Lemma substEnv_fun : forall A x Δ Ψ Ψ', substEnv A x Δ Ψ -> substEnv A x Δ Ψ' -> Ψ = Ψ'.
Proof.
  intros A x Δ Ψ Ψ' H. revert Ψ'.
  induction H; intros Ψ' H2; inversion H2; subst;
    repeat match goal with E : ty_shift _ _ = ty_shift _ _ |- _ => apply ty_shift_inj in E; subst end;
    try reflexivity; f_equal; eauto.
Qed.

Ltac se_neg :=
  intros [Ψ H]; inversion H; subst;
  repeat match goal with E : ty_shift _ _ = ty_shift _ _ |- _ => apply ty_shift_inj in E; subst end;
  repeat match goal with
         | NE : ~ exists A, ty_shift A _ = ty_shift ?B _ |- _ => apply NE; exists B; reflexivity
         end;
  try solve [auto | eauto].

Lemma substEnv_dec : forall A x Δ, {Ψ | substEnv A x Δ Ψ} + {~ exists Ψ, substEnv A x Δ Ψ}.
Proof.
  intros A' x Δ. revert A' x. induction Δ; intros A' x.
  - right. intros [Ψ H]. inversion H.
  - right. intros [Ψ H]. inversion H.
  - destruct x.
    + destruct (ty_shift_dec A' 0) as [[A e]|ne]; [|right; se_neg].
      destruct (RegularTyp_dec Δ A) as [r|r]; [|right; se_neg].
      destruct (SRegular_dec Δ) as [s|s]; [|right; se_neg].
      left. exists (ExTyCons Δ A). constructor; auto.
    + destruct (ty_shift_dec A' 0) as [[A e]|ne]; [|right; se_neg].
      destruct (IHΔ A x) as [[Ψ h]|h]; [left; exists (ExCons Ψ); econstructor; eauto
        | right; se_neg].
  - destruct x.
    + right. intros [Ψ H]. inversion H.
    + destruct (ty_shift_dec A' 0) as [[A e]|ne]; [|right; se_neg].
      destruct (IHΔ A x) as [[Ψ h]|h]; [left; exists (TyCons Ψ); econstructor; eauto
        | right; se_neg].
  - destruct x.
    + right. intros [Ψ H]. inversion H.
    + destruct (ty_shift_dec A' 0) as [[A e]|ne]; [|right; se_neg].
      destruct (RegularTyp_dec Δ t) as [r|r]; [|right; se_neg].
      destruct (IHΔ A x) as [[Ψ h]|h]; [left; exists (ExTyCons Ψ t); econstructor; eauto
        | right; se_neg].
  - right. intros [Ψ H]. inversion H.
Qed.

Lemma open_dec : forall Δ A, {open Δ A} + {~ open Δ A}.
Proof.
  intros Δ A. revert Δ. induction A; intros Δ.
  - right. intro H. inversion H.
  - destruct (lookupEx_dec Δ n) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct (IHA1 Δ) as [h1|h1]; [left; constructor; auto|].
    destruct (IHA2 Δ) as [h2|h2]; [left; apply o_arr_r; auto | right; intro H; inversion H; auto].
  - destruct (IHA (TyCons Δ)) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
Qed.

Lemma close_dec : forall Δ A, {close Δ A} + {~ close Δ A}.
Proof.
  intros Δ A. revert Δ. induction A; intros Δ.
  - left. constructor.
  - destruct (lookupTy_dec Δ n) as [h|h]; [left; constructor; auto|].
    destruct (lookupExTy'_dec Δ n) as [h'|h']; [left; apply c_var_exty; auto | right; intro H; inversion H; auto].
  - destruct (IHA1 Δ) as [h1|h1]; [|right; intro H; inversion H; auto].
    destruct (IHA2 Δ) as [h2|h2]; [left; constructor; auto | right; intro H; inversion H; auto].
  - destruct (IHA (TyCons Δ)) as [h|h]; [left; constructor; auto | right; intro H; inversion H; auto].
Qed.

Lemma open_close_excl : forall Δ A, open Δ A -> close Δ A -> False.
Proof.
  intros Δ A H. induction H; intros H2; inversion H2; subst; eauto.
  - eapply lookupTy_lookupEx_excl; eauto.
  - eapply lookupEx_lookupExTy'_excl; eauto.
Qed.

Lemma grd_typ_fun : forall Δ A A1 A2, grd_typ Δ A A1 -> grd_typ Δ A A2 -> A1 = A2.
Proof.
  intros Δ A A1 A2 H. revert A2.
  induction H; intros A2 H2; inversion H2; subst; auto.
  - eapply lookupExTy_fun; eauto.
  - exfalso. eapply lookupTy_lookupExTy'_excl; eauto. eapply lookupExTy_lookupExTy'; eauto.
  - exfalso. eapply lookupTy_lookupExTy'_excl; eauto. eapply lookupExTy_lookupExTy'; eauto.
  - f_equal; eauto.
  - f_equal. eauto.
Qed.

Lemma grd_typ_dec : forall Δ A, {A' | grd_typ Δ A A'} + {~ exists A', grd_typ Δ A A'}.
Proof.
  intros Δ A. revert Δ. induction A; intros Δ.
  - left. exists Int. constructor.
  - destruct (lookupExTy_dec Δ n) as [[B h]|h]; [left; exists B; constructor; auto|].
    destruct (lookupTy_dec Δ n) as [h'|h']; [left; exists (TVar n); apply grd_var_ty; auto
      | right; intros [B H]; inversion H; subst; [eapply h; eauto | apply h'; auto]].
  - destruct (IHA1 Δ) as [[B1 h1]|h1]; [|right; intros [B H]; inversion H; subst; apply h1; eauto].
    destruct (IHA2 Δ) as [[B2 h2]|h2]; [left; exists (Arr B1 B2); constructor; auto
      | right; intros [B H]; inversion H; subst; apply h2; eauto].
  - destruct (IHA (TyCons Δ)) as [[B h]|h]; [left; exists (All B); constructor; auto
      | right; intros [B H]; inversion H; subst; apply h; eauto].
Qed.


Ltac excl :=
  exfalso;
  eauto using lookupTy_lookupEx_excl, lookupTy_lookupExTy'_excl, lookupEx_lookupExTy'_excl, substEnv_lookupEx, lookupExTy_lookupExTy'.

Lemma sub_det : forall Δ A p B Ω, sub Δ A p B Ω -> forall Ω', sub Δ A p B Ω' -> Ω = Ω'.
Proof.
  induction 1; intros Ω' H'; inversion H'; subst; try reflexivity.
  all: try (match goal with H1 : substEnv ?A ?x ?D ?P |- _ =>
         match goal with H2 : substEnv A x D ?Q |- _ => eapply substEnv_fun; [exact H1|exact H2] end end).
  all: try (match goal with H1 : lookupExTy ?D ?x ?A |- _ =>
         match goal with H2 : lookupExTy D x ?B |- _ =>  reflexivity end end).
  all: try (exfalso; eauto using lookupTy_lookupEx_excl, lookupTy_lookupExTy'_excl, lookupEx_lookupExTy'_excl, substEnv_lookupEx, lookupExTy_lookupExTy'; fail).
  - match goal with H8 : sub _ _ _ _ ?O0 |- _ => assert (Ω = O0) by (eapply IHsub1; exact H8); subst end.
    eapply IHsub2; eassumption.
  - match goal with H8 : sub _ _ _ _ _ |- _ => apply IHsub in H8 end. congruence.
Qed.

Fixpoint tsize (A : Typ) : nat :=
  match A with
  | Int => 1
  | TVar _ => 1
  | Arr A B => S (tsize A + tsize B)
  | All A => S (tsize A)
  end.

Ltac inv_neg H := right; intros [? H]; inversion H; subst.

Lemma dec_var_l : forall Δ x B, {Ω | sub Δ (TVar x) Pos B Ω} + {~ exists Ω, sub Δ (TVar x) Pos B Ω}.
Proof.
  intros Δ x B.
  destruct (lookupTy_dec Δ x) as [Hl|Hl].
  - destruct B as [|y|B1 B2|B1];
      try (right; intros [Ω H]; inversion H; subst; exfalso; eauto using lookupTy_lookupEx_excl, lookupTy_lookupExTy'_excl, substEnv_lookupEx, lookupExTy_lookupExTy'; fail).
    destruct (Nat.eq_dec y x) as [->|Hne].
    + destruct (SRegular_dec Δ) as [Hr|Hr].
      * left. exists Δ. now apply s_var_ty.
      * right. intros [Ω H]. inversion H; subst.
        -- contradiction.
        -- exfalso; eauto using lookupTy_lookupEx_excl, substEnv_lookupEx.
        -- exfalso; eauto using lookupTy_lookupExTy'_excl, lookupExTy_lookupExTy'.
    + right. intros [Ω H]. inversion H; subst; try congruence.
      * exfalso; eauto using lookupTy_lookupEx_excl, substEnv_lookupEx.
      * exfalso; eauto using lookupTy_lookupExTy'_excl, lookupExTy_lookupExTy'.
  - destruct (substEnv_dec B x Δ) as [[Ψ Hs]|Hs].
    + left. exists Ψ. now apply s_ex_l.
    + destruct (lookupExTy_dec Δ x) as [[A0 Ha]|Ha].
      * destruct (Typ_eq_dec A0 B) as [->|Hne]; [destruct (SRegular_dec Δ) as [Hr|Hr]|].
        -- left. exists Δ. now apply s_exty_l.
        -- right. intros [Ω H]. inversion H; subst;
           first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Hr; assumption ] ].
        -- right. intros [Ω H]. inversion H; subst;
           first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Hne; eapply lookupExTy_fun; eassumption ] ].
      * right. intros [Ω H]. inversion H; subst;
        first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Ha; eassumption ] ].
Qed.

Lemma dec_var_r : forall Δ A y, {Ω | sub Δ A Neg (TVar y) Ω} + {~ exists Ω, sub Δ A Neg (TVar y) Ω}.
Proof.
  intros Δ A y.
  destruct (lookupTy_dec Δ y) as [Hl|Hl].
  - destruct A as [|x|A1 A2|A1];
      try (right; intros [Ω H]; inversion H; subst; exfalso; eauto using lookupTy_lookupEx_excl, lookupTy_lookupExTy'_excl, substEnv_lookupEx, lookupExTy_lookupExTy'; fail).
    destruct (Nat.eq_dec x y) as [->|Hne].
    + destruct (SRegular_dec Δ) as [Hr|Hr].
      * left. exists Δ. now apply s_var_ty.
      * right. intros [Ω H]. inversion H; subst.
        -- contradiction.
        -- exfalso; eauto using lookupTy_lookupEx_excl, substEnv_lookupEx.
        -- exfalso; eauto using lookupTy_lookupExTy'_excl, lookupExTy_lookupExTy'.
    + right. intros [Ω H]. inversion H; subst; try congruence.
      * exfalso; eauto using lookupTy_lookupEx_excl, substEnv_lookupEx.
      * exfalso; eauto using lookupTy_lookupExTy'_excl, lookupExTy_lookupExTy'.
  - destruct (substEnv_dec A y Δ) as [[Ψ Hs]|Hs].
    + left. exists Ψ. now apply s_ex_r.
    + destruct (lookupExTy_dec Δ y) as [[A0 Ha]|Ha].
      * destruct (Typ_eq_dec A0 A) as [->|Hne]; [destruct (SRegular_dec Δ) as [Hr|Hr]|].
        -- left. exists Δ. now apply s_exty_r.
        -- right. intros [Ω H]. inversion H; subst;
           first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Hr; assumption ] ].
        -- right. intros [Ω H]. inversion H; subst;
           first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Hne; eapply lookupExTy_fun; eassumption ] ].
      * right. intros [Ω H]. inversion H; subst;
        first [ solve [ eapply Hl; eassumption ] | solve [ eapply Hs; eexists; eassumption ] | solve [ eapply Ha; eassumption ] ].
Qed.

Ltac arr_neg H1 H2 :=
  right; intros [Ω H]; inversion H; subst;
  match goal with Ha : (sub _ _ (neg _) _ ?O) |- _ =>
  match goal with Hb : (sub ?O _ _ _ _) |- _ =>
    let E := fresh in pose proof (sub_det _ _ _ _ _ H1 _ Ha) as E; eapply H2; eexists; rewrite E; exact Hb end end.

Lemma dec_sub_aux : forall n Δ A p B, tsize A + tsize B < n ->
  {Ω | sub Δ A p B Ω} + {~ exists Ω, sub Δ A p B Ω}.
Proof.
  induction n as [|n IH]; [intros; lia|].
  intros Δ A p B Hn.
  destruct p.
  - (* Pos *)
    destruct A as [|x|A1 A2|A1].
    + destruct B as [|y|B1 B2|B1];
        try (right; intros [Ω H]; inversion H; fail).
      destruct (SRegular_dec Δ) as [Hr|Hr].
      * left; exists Δ; now apply s_int.
      * right; intros [Ω H]; inversion H; subst; contradiction.
    + apply dec_var_l.
    + destruct B as [|y|B1 B2|B1];
        try (right; intros [Ω H]; inversion H; fail).
      simpl in Hn.
      destruct (IH Δ B1 Neg A1) as [[Ω1 H1]|H1]; [lia| |].
      * destruct (IH Ω1 A2 Pos B2) as [[Ω2 H2]|H2]; [lia| |].
        -- left; exists Ω2. eapply s_arr; eassumption.
        -- arr_neg H1 H2.
      * right; intros [Ω H]; inversion H; subst. apply H1; eauto.
    + destruct B as [|y|B1 B2|B1];
        try (right; intros [Ω H]; inversion H; fail).
      simpl in Hn.
      destruct (IH (TyCons Δ) A1 Pos B1) as [[Ω1 H1]|H1]; [lia| |].
      * destruct Ω1 as [|E1 T1|E2|Ψ|E3 T3|E4];
          try (right; intros [Ω H]; inversion H; subst;
               match goal with H8 : sub _ _ _ _ _ |- _ => let E := fresh in assert (E := sub_det _ _ _ _ _ H1 _ H8); discriminate E end).
        left; exists Ψ. now apply s_all.
      * right; intros [Ω H]; inversion H; subst. apply H1; eauto.
  - (* Neg *)
    destruct B as [|y|B1 B2|B1].
    + destruct A as [|x|A1 A2|A1];
        try (first [ right; intros [Ω H]; inversion H; fail | apply dec_var_r ]).
      * destruct (SRegular_dec Δ) as [Hr|Hr].
        -- left; exists Δ; now apply s_int.
        -- right; intros [Ω H]; inversion H; subst; contradiction.
    + apply dec_var_r.
    + destruct A as [|x|A1 A2|A1];
        try (right; intros [Ω H]; inversion H; fail).
      simpl in Hn.
      destruct (IH Δ B1 Pos A1) as [[Ω1 H1]|H1]; [lia| |].
      * destruct (IH Ω1 A2 Neg B2) as [[Ω2 H2]|H2]; [lia| |].
        -- left; exists Ω2. eapply s_arr; eassumption.
        -- arr_neg H1 H2.
      * right; intros [Ω H]; inversion H; subst. apply H1; eauto.
    + destruct A as [|x|A1 A2|A1];
        try (right; intros [Ω H]; inversion H; fail).
      simpl in Hn.
      destruct (IH (TyCons Δ) A1 Neg B1) as [[Ω1 H1]|H1]; [lia| |].
      * destruct Ω1 as [|E1 T1|E2|Ψ|E3 T3|E4];
          try (right; intros [Ω H]; inversion H; subst;
               match goal with H8 : sub _ _ _ _ _ |- _ => let E := fresh in assert (E := sub_det _ _ _ _ _ H1 _ H8); discriminate E end).
        left; exists Ψ. now apply s_all.
      * right; intros [Ω H]; inversion H; subst. apply H1; eauto.
Qed.

Theorem dec_sub : forall Δ A p B,
  {Ω | sub Δ A p B Ω} + {~ exists Ω, sub Δ A p B Ω}.
Proof.
  intros. eapply dec_sub_aux. apply Nat.lt_succ_diag_r.
Qed.


Scheme ty_ind' := Induction for ty Sort Prop
with sub_ctx_ind' := Induction for sub_ctx Sort Prop
with infs_ind' := Induction for infs Sort Prop.
Combined Scheme ty_mutind from ty_ind', sub_ctx_ind', infs_ind'.

Ltac ne_empty :=
  match goal with H : NonEmpty CtxEmpty |- _ => inversion H end.

Ltac apply_sc IHs E1 E2 :=
  match goal with H : sub_ctx _ _ _ _ _ |- _ =>
    let H' := fresh in pose proof (IHs _ _ H) as H'; destruct H' as [E1 E2]; clear H end.

Lemma ty_sc_det :
 (forall Γ Σ e A, ty Γ Σ e A -> forall A', ty Γ Σ e A' -> A = A') /\
 (forall Δ A Σ Ψ B, sub_ctx Δ A Σ Ψ B -> forall Ψ' B', sub_ctx Δ A Σ Ψ' B' -> Ψ = Ψ' /\ B = B') /\
 (forall Γ Σ A, infs Γ Σ A -> forall A', infs Γ Σ A' -> A = A').
Proof.
  apply ty_mutind with
    (P := fun Γ Σ e A _ => forall A', ty Γ Σ e A' -> A = A')
    (P0 := fun Δ A Σ Ψ B _ => forall Ψ' B', sub_ctx Δ A Σ Ψ' B' -> Ψ = Ψ' /\ B = B')
    (P1 := fun Γ Σ A _ => forall A', infs Γ Σ A' -> A = A').
  - (* lit *) intros Γ n t A' H'. inversion H'; subst; try ne_empty; reflexivity.
  - (* var *) intros Γ x A t l A' H'. inversion H'; subst; try ne_empty. eapply lookupTm_fun; eassumption.
  - (* ann *) intros Γ e A B t IH A' H'. inversion H'; subst; try ne_empty; reflexivity.
  - (* app *) intros Γ Σ e1 e2 A B t IH A' H'. clear t. inversion H'; subst; try contradiction; clear H'.
    match goal with Hx : ty _ _ _ _ |- _ => apply IH in Hx end. congruence.
  - (* lam1 *) intros Γ A B C e t IH A' H'. clear t. inversion H'; subst; try contradiction; clear H'.
    match goal with Hx : ty _ _ _ _ |- _ => apply IH in Hx end. congruence.
  - (* lam2 *) intros Γ Σ A B e e2 t IH1 t0 IH2 A' H'. clear t t0. inversion H'; subst; try contradiction; clear H'.
    match goal with Hx : ty _ CtxEmpty _ _ |- _ => pose proof (IH1 _ Hx); subst; clear Hx end.
    match goal with Hx : ty _ _ _ _ |- _ => apply IH2 in Hx end. congruence.
  - (* sub *) intros Γ Σ g A B t IH n g0 s IHs A' H'. clear t. inversion H'; subst; try ne_empty; try (simpl in g0; contradiction); clear H'.
    + clear s. match goal with Hx : ty _ CtxEmpty _ _ |- _ => pose proof (IH _ Hx); subst; clear Hx end.
      apply_sc IHs E1 E2; congruence.
    + inversion s; subst. reflexivity.
  - (* tabs *) intros Γ e A t IH A' H'. clear t. inversion H'; subst; try ne_empty; clear H'.
    match goal with Hx : ty _ _ _ _ |- _ => apply IH in Hx end. congruence.
  - (* tapp *) intros Γ Σ e A B B' t IH e0 A' H'. clear t. inversion H'; subst; try contradiction; clear H'.
    match goal with Hx : ty _ _ _ _ |- _ => apply IH in Hx; inversion Hx end. congruence.
  - (* tabs_ty *) intros Γ e A B t IH A' H'. clear t. inversion H'; subst; clear H'.
    all: first [ reflexivity | match goal with H : sub_ctx _ _ _ _ _ |- _ => inversion H; subst; reflexivity end ].
  - (* s_empty *) intros Δ A A' s c g Ψ' B' H'. inversion H'; subst. split; [reflexivity|]. eapply grd_typ_fun; eassumption.
  - (* s_typ *) intros Δ A B Ψ s Ψ' B' H'. inversion H'; subst. split; [|reflexivity]. eapply sub_det; eassumption.
  - (* s_trm_c *) intros Δ A B Σ Ψ e A' A'' D c g t IHt s IHs Ψ' B' H'. clear t IHt s. inversion H'; subst; clear H'.
    + eapply grd_typ_fun in g; [|eassumption]. subst.
      apply_sc IHs E1 E2; subst. split; reflexivity.
    + exfalso; eauto using open_close_excl.
  - (* s_trm_o *) intros Δ A B e Σ Ψ C D Ω o t IHt s s0 IHs0 Ψ' B' H'. clear t s0. inversion H'; subst; clear H'.
    + exfalso; eauto using open_close_excl.
    + match goal with Hx : ty _ _ _ _ |- _ => apply IHt in Hx end. subst.
      eapply sub_det in s; [|eassumption]. subst.
      apply_sc IHs0 E1 E2; subst. split; reflexivity.
  - (* s_alll *) intros Δ A e Σ Ψ B C D s IHs Ψ' B' H'. clear s. inversion H'; subst; clear H'.
    + apply_sc IHs E1 E2.
      inversion E1; subst. inversion E2. apply ty_shift_inj in H0. apply ty_shift_inj in H1. subst. split; reflexivity.
    + apply_sc IHs E1 E2. discriminate E1.
  - (* s_alll_no *) intros Δ A e Σ Ψ C D s IHs Ψ' B' H'. clear s. inversion H'; subst; clear H'.
    + apply_sc IHs E1 E2. discriminate E1.
    + apply_sc IHs E1 E2.
      inversion E1; subst. inversion E2. apply ty_shift_inj in H0. apply ty_shift_inj in H1. subst. split; reflexivity.
  - (* s_tapp *) intros Δ A B Σ Ψ C s IHs Ψ' B' H'. clear s. inversion H'; subst; clear H'.
    apply_sc IHs E1 E2.
    inversion E1; subst. subst. split; reflexivity.
  - (* s_svar_trm *) intros Δ x e Σ A B C l s IHs Ψ' B' H'. clear s. inversion H'; subst; clear H'.
    + eapply lookupExTy_fun in l; [|eassumption]. subst.
      apply_sc IHs E1 E2. split; assumption.
    + exfalso; eauto using lookupExTy_lookupExTy', substEnv_lookupEx, lookupEx_lookupExTy'_excl.
  - (* s_svar_tapp *) intros Δ x Σ A B C l s IHs Ψ' B' H'. clear s. inversion H'; subst; clear H'.
    eapply lookupExTy_fun in l; [|eassumption]. subst.
    apply_sc IHs E1 E2. split; assumption.
  - (* s_evar_infers *) intros Δ x e Σ Ψ A i IHi s Ψ' B' H'. clear i. inversion H'; subst; clear H'.
    + exfalso; eauto using lookupExTy_lookupExTy', substEnv_lookupEx, lookupEx_lookupExTy'_excl.
    + match goal with Hx : infs _ _ _ |- _ => apply IHi in Hx end. subst.
      eapply substEnv_fun in s; [|eassumption]. subst. split; reflexivity.
  - (* infs_z *) intros Γ A t r A' H'. inversion H'; subst; reflexivity.
  - (* infs_s *) intros Γ e Σ A B t IHt i IHi A' H'. clear t i. inversion H'; subst; clear H'.
    match goal with Hx : ty _ _ _ _ |- _ => apply IHt in Hx end.
    match goal with Hx : infs _ _ _ |- _ => apply IHi in Hx end. subst. reflexivity.
Qed.


Fixpoint tmsize (e : Trm) : nat :=
  match e with
  | Lit _ => 1
  | Var _ => 1
  | Lam e => S (tmsize e)
  | App a b => S (S (tmsize a + tmsize b))
  | Ann e _ => S (S (tmsize e))
  | TLam e => S (tmsize e)
  | TApp e _ => S (S (tmsize e))
  end.

Fixpoint ctxsize (Σ : Context) : nat :=
  match Σ with
  | CtxEmpty => 0
  | CtxTyp _ => 1
  | CtxTrm e Σ => S (tmsize e + ctxsize Σ)
  | CtxTApp _ Σ => S (ctxsize Σ)
  end.

Lemma tmsize_pos : forall e, 1 <= tmsize e.
Proof. destruct e; simpl; lia. Qed.

Lemma tmsize_ty_shift_tm : forall e k, tmsize (ty_shift_tm e k) = tmsize e.
Proof. induction e; intros; simpl; auto. Qed.

Lemma tmsize_tm_shift : forall e k, tmsize (tm_shift e k) = tmsize e.
Proof. induction e; intros; simpl; auto. Qed.

Lemma ctxsize_ty_shift_ctx : forall Σ k, ctxsize (ty_shift_ctx Σ k) = ctxsize Σ.
Proof. induction Σ; intros; simpl; auto; rewrite tmsize_ty_shift_tm; auto. Qed.

Lemma ctxsize_tm_shift_ctx : forall Σ k, ctxsize (tm_shift_ctx Σ k) = ctxsize Σ.
Proof. induction Σ; intros; simpl; auto; try rewrite tmsize_tm_shift; auto. Qed.

Lemma ctxsize_nonempty : forall Σ, NonEmpty Σ -> 1 <= ctxsize Σ.
Proof. intros Σ H; destruct H; simpl; lia. Qed.

Fixpoint tlen (Δ : Env) : nat :=
  match Δ with
  | EnvEmpty => 0
  | TmCons Δ _ => tlen Δ
  | ExCons Δ => S (tlen Δ)
  | TyCons Δ => S (tlen Δ)
  | ExTyCons Δ _ => S (tlen Δ)
  | SepCons Δ => tlen Δ
  end.

Fixpoint fvall (P : nat -> Prop) (c : nat) (A : Typ) : Prop :=
  match A with
  | Int => True
  | TVar X => X < c \/ P (X - c)
  | Arr A B => fvall P c A /\ fvall P c B
  | All A => fvall P (S c) A
  end.

Lemma fvall_mono : forall (P Q : nat -> Prop), (forall y, P y -> Q y) ->
  forall A c, fvall P c A -> fvall Q c A.
Proof.
  intros P Q H A; induction A; intros c; simpl; auto.
  - intros [?|?]; auto.
  - intros [? ?]; split; auto.
Qed.

Lemma fvall_true : forall (P : nat -> Prop), (forall y, P y) -> forall A c, fvall P c A.
Proof.
  intros P H A; induction A; intros c; simpl; auto.
Qed.

Lemma fvall_shift : forall (P : nat -> Prop) A c,
  fvall (fun y => P (S y)) c A -> fvall P c (ty_shift A c).
Proof.
  intros P A; induction A as [|X|A1 IH1 A2 IH2|A IH]; intros c; simpl; auto.
  - intros [H|H].
    + unfold punchIn. destruct (c <=? X) eqn:E.
      * apply Nat.leb_le in E. lia.
      * left. apply Nat.leb_gt in E. exact E.
    + unfold punchIn. destruct (c <=? X) eqn:E.
      * right. replace (S X - c) with (S (X - c)).  exact H.
        apply Nat.leb_le in E. lia.
      * left. apply Nat.leb_gt in E. exact E.
  - intros [? ?]; split; auto.
Qed.

Lemma fvall_bump : forall (P P' : nat -> Prop), P' 0 -> (forall z, P z -> P' (S z)) ->
  forall A c, fvall P (S c) A -> fvall P' c A.
Proof.
  intros P P' H0 H1 A; induction A as [|X|A1 IH1 A2 IH2|A IH]; intros c; simpl; auto.
  - intros [H|H].
    + destruct (Nat.lt_ge_cases X c) as [Hc|Hc]; [left; exact Hc|right].
      replace (X - c) with 0 by lia. exact H0.
    + destruct (Nat.lt_ge_cases X c) as [Hc|Hc]; [left; exact Hc|right].
      destruct (Nat.eq_dec X c) as [->|Hne].
      * replace (c - c) with 0 by lia. exact H0.
      * replace (X - c) with (S (X - S c)) by lia. apply H1. exact H.
  - intros [? ?]; split; auto.
Qed.

Lemma lookupExTy_fv : forall Δ x A, lookupExTy Δ x A -> fvall (fun y => x < y) 0 A.
Proof.
  intros Δ x A H; induction H.
  - apply fvall_shift. apply fvall_true. intros y; lia.
  - apply fvall_shift. eapply fvall_mono; [|exact IHlookupExTy]. intros y Hy; cbv beta in *; lia.
  - apply fvall_shift. eapply fvall_mono; [|exact IHlookupExTy]. intros y Hy; cbv beta in *; lia.
  - apply fvall_shift. eapply fvall_mono; [|exact IHlookupExTy]. intros y Hy; cbv beta in *; lia.
  - exact IHlookupExTy.
Qed.

Lemma lookupExTy'_lt : forall Δ y, lookupExTy' Δ y -> y < tlen Δ.
Proof.
  intros Δ y H; induction H; simpl; lia.
Qed.

Definition bnd (Δ : Env) (r : nat) (A : Typ) : Prop :=
  fvall (fun y => lookupExTy' Δ y -> tlen Δ - y <= r) 0 A.

Lemma bnd_top : forall Δ A, bnd Δ (tlen Δ) A.
Proof.
  intros. apply fvall_true. intros y _. lia.
Qed.

Lemma bnd_peel : forall Δ r A, bnd Δ r (All A) -> bnd (ExCons Δ) r A.
Proof.
  intros Δ r A H. unfold bnd in *. simpl in H.
  eapply fvall_bump; [| |exact H].
  - intros Hl. inversion Hl.
  - intros z Hz Hl. inversion Hl; subst; clear Hl. match goal with Hx : lookupExTy' _ _ |- _ => specialize (Hz Hx) end. simpl. lia.
Qed.

Lemma bnd_expand : forall Δ r x A0, bnd Δ r (TVar x) -> lookupExTy Δ x A0 ->
  1 <= r /\ bnd Δ (r - 1) A0.
Proof.
  intros Δ r x A0 Hb Hl.
  pose proof (lookupExTy_lookupExTy' _ _ _ Hl) as Hl'.
  pose proof (lookupExTy'_lt _ _ Hl') as Hlt.
  unfold bnd in Hb. simpl in Hb. destruct Hb as [Hb|Hb]; [lia|].
  rewrite Nat.sub_0_r in Hb. specialize (Hb Hl').
  split; [lia|].
  unfold bnd. eapply fvall_mono; [|eapply lookupExTy_fv; exact Hl].
  intros y Hy Hl2. cbv beta in *. pose proof (lookupExTy'_lt _ _ Hl2). lia.
Qed.


Definition DecTy (Γ : Env) (Σ : Context) (e : Trm) : Type :=
  ({A | ty Γ Σ e A} + {~ exists A, ty Γ Σ e A}).
Definition DecInfs (Γ : Env) (Σ : Context) : Type :=
  ({A | infs Γ Σ A} + {~ exists A, infs Γ Σ A}).
Definition DecSC (Δ : Env) (A : Typ) (Σ : Context) : Type :=
  ({Ψ : Env & {B : Typ | sub_ctx Δ A Σ Ψ B}} + {~ exists Ψ B, sub_ctx Δ A Σ Ψ B}).

Lemma ty_det : forall Γ Σ e A A', ty Γ Σ e A -> ty Γ Σ e A' -> A = A'.
Proof. intros. eapply (proj1 ty_sc_det); eassumption. Qed.
Lemma sc_det : forall Δ A Σ Ψ B Ψ' B', sub_ctx Δ A Σ Ψ B -> sub_ctx Δ A Σ Ψ' B' -> Ψ = Ψ' /\ B = B'.
Proof. intros. eapply (proj1 (proj2 ty_sc_det)); eassumption. Qed.
Lemma infs_det : forall Γ Σ A A', infs Γ Σ A -> infs Γ Σ A' -> A = A'.
Proof. intros. eapply (proj2 (proj2 ty_sc_det)); eassumption. Qed.

Definition HT (n : nat) : Type :=
  forall Γ Σ e, tmsize e + ctxsize Σ < n -> DecTy Γ Σ e.

Lemma dec_infs : forall n, HT n -> forall Σ Γ, ctxsize Σ < n -> DecInfs Γ Σ.
Proof.
  intros n HTn Σ; induction Σ as [|A|e Σ IH|A Σ IH]; intros Γ Hn.
  - right. intros [A H]. inversion H.
  - destruct (TRegular_dec Γ) as [Ht|Ht].
    + destruct (RegularTyp_dec Γ A) as [Hr|Hr].
      * left. exists A. now apply infs_z.
      * right. intros [A' H]. inversion H; subst. contradiction.
    + right. intros [A' H]. inversion H; subst. contradiction.
  - simpl in Hn. pose proof (tmsize_pos e).
    destruct (HTn Γ CtxEmpty e) as [[A1 H1]|H1]; [simpl; lia| |].
    + destruct (IH Γ) as [[B1 H2]|H2]; [lia| |].
      * left. exists (Arr A1 B1). now apply infs_s.
      * right. intros [A' Hd]. inversion Hd; subst.
        match goal with Hx : ty _ _ _ _ |- _ => pose proof (ty_det _ _ _ _ _ H1 Hx) as E; subst end.
        apply H2. eexists. eassumption.
    + right. intros [A' Hd]. inversion Hd; subst. apply H1. eauto.
  - right. intros [A' H]. inversion H.
Qed.


Lemma all_step : forall Δ A1 e Σ0 Ψ' T',
  sub_ctx (ExCons Δ) A1 ([ty_shift_tm e 0 ]↝ ty_shift_ctx Σ0 0) Ψ' T' ->
  DecSC Δ (All A1) (CtxTrm e Σ0).
Proof.
  intros Δ A1 e Σ0 Ψ' T' Hsc.
  assert (Hneg : forall Ψ B, sub_ctx Δ (All A1) (CtxTrm e Σ0) Ψ B ->
    (exists Ψ0 B0 C D, Ψ' = ExTyCons Ψ0 B0 /\ T' = Arr (ty_shift C 0) (ty_shift D 0) /\ Ψ = Ψ0 /\ B = Arr C D) \/
    (exists C D, Ψ' = ExCons Ψ /\ T' = Arr (ty_shift C 0) (ty_shift D 0) /\ B = Arr C D)).
  { intros Ψ B H. inversion H; subst.
    - left. match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2] end.
      eauto 10.
    - right. match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2] end.
      eauto 10. }
  destruct Ψ' as [|a1 a2|a3|a4|a5 a6|a7];
    try (right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?)]; discriminate).
  - (* ExCons *)
    destruct T' as [|x|C' D'|C'];
      try (right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; discriminate).
    destruct (ty_shift_dec C' 0) as [[C HC]|HC]; [|right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; try discriminate;
       apply HC; match goal with Hx : Arr _ _ = Arr _ _ |- _ => injection Hx; intros; eauto end].
    destruct (ty_shift_dec D' 0) as [[D HD]|HD]; [|right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; try discriminate;
       apply HD; match goal with Hx : Arr _ _ = Arr _ _ |- _ => injection Hx; intros; eauto end].
    subst. left. exists a3. exists (Arr C D). eapply s_alll_no. exact Hsc.
  - (* ExTyCons *)
    destruct T' as [|x|C' D'|C'];
      try (right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; discriminate).
    destruct (ty_shift_dec C' 0) as [[C HC]|HC]; [|right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; try discriminate;
       apply HC; match goal with Hx : Arr _ _ = Arr _ _ |- _ => injection Hx; intros; eauto end].
    destruct (ty_shift_dec D' 0) as [[D HD]|HD]; [|right; intros [Ψ [B H]]; apply Hneg in H; destruct H as [(?&?&?&?&?&?&?&?)|(?&?&?&?&?)]; try discriminate;
       apply HD; match goal with Hx : Arr _ _ = Arr _ _ |- _ => injection Hx; intros; eauto end].
    subst. left. exists a5. exists (Arr C D). eapply s_alll. exact Hsc.
Qed.

Lemma tapp_step : forall Δ A1 B0 Σ0 Ψ' C',
  sub_ctx (ExTyCons Δ B0) A1 (ty_shift_ctx Σ0 0) Ψ' C' ->
  DecSC Δ (All A1) (CtxTApp B0 Σ0).
Proof.
  intros Δ A1 B0 Σ0 Ψ' C' Hsc.
  destruct Ψ' as [|a1 a2|a3|a4|a5 a6|a7];
    try (right; intros [Ψ [B H]]; inversion H; subst;
         match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2]; discriminate E1 end).
  destruct (Typ_eq_dec a6 B0) as [->|Hne].
  - left. exists a5. exists (All C'). apply s_tapp. exact Hsc.
  - right. intros [Ψ [B H]]; inversion H; subst.
    match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2]; injection E1; intros; subst; apply Hne; reflexivity end.
Qed.

Lemma svar_trm_step : forall Δ x A0 e Σ0 Ψ' T',
  lookupExTy Δ x A0 ->
  sub_ctx Δ A0 (CtxTrm e Σ0) Ψ' T' ->
  DecSC Δ (TVar x) (CtxTrm e Σ0).
Proof.
  intros Δ x A0 e Σ0 Ψ' T' Hl Hsc.
  assert (Hneg : forall Ψ B, sub_ctx Δ (TVar x) (CtxTrm e Σ0) Ψ B -> Ψ' = Δ /\ T' = B /\ Ψ = Δ /\ exists B1 C1, B = Arr B1 C1).
  { intros Ψ B H. inversion H; subst.
    - match goal with Hx : lookupExTy _ _ _ |- _ => pose proof (lookupExTy_fun _ _ _ _ Hl Hx) as E; subst end.
      match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2] end.
      subst. repeat split; eauto.
    - exfalso. eauto using lookupExTy_lookupExTy', substEnv_lookupEx, lookupEx_lookupExTy'_excl. }
  destruct (Env_eq_dec Ψ' Δ) as [->|Hne]; [|right; intros [Ψ [B H]]; apply Hneg in H; intuition].
  destruct T' as [|y|B1 C1|B1]; try (right; intros [Ψ [B H]]; apply Hneg in H; destruct H as (?&?&?&?&?&?); subst; discriminate).
  left. exists Δ. exists (Arr B1 C1). eapply s_svar_trm; eassumption.
Qed.

Lemma svar_tapp_step : forall Δ x A0 B0 Σ0 Ψ' T',
  lookupExTy Δ x A0 ->
  sub_ctx Δ A0 (CtxTApp B0 Σ0) Ψ' T' ->
  DecSC Δ (TVar x) (CtxTApp B0 Σ0).
Proof.
  intros Δ x A0 B0 Σ0 Ψ' T' Hl Hsc.
  assert (Hneg : forall Ψ B, sub_ctx Δ (TVar x) (CtxTApp B0 Σ0) Ψ B -> Ψ' = Δ /\ T' = B /\ Ψ = Δ /\ exists C1, B = All C1).
  { intros Ψ B H. inversion H; subst.
    match goal with Hx : lookupExTy _ _ _ |- _ => pose proof (lookupExTy_fun _ _ _ _ Hl Hx) as E; subst end.
    match goal with Hx : sub_ctx _ _ _ _ _ |- _ => pose proof (sc_det _ _ _ _ _ _ _ Hsc Hx) as [E1 E2] end.
    subst. repeat split; eauto. }
  destruct (Env_eq_dec Ψ' Δ) as [->|Hne]; [|right; intros [Ψ [B H]]; apply Hneg in H; intuition].
  destruct T' as [|y|B1 C1|B1]; try (right; intros [Ψ [B H]]; apply Hneg in H; destruct H as (?&?&?&?&?); subst; discriminate).
  left. exists Δ. exists (All B1). eapply s_svar_tapp; eassumption.
Qed.


Lemma dec_sc : forall n, HT n ->
  forall m r s Δ A Σ, ctxsize Σ = m -> m < n -> bnd Δ r A -> tsize A <= s -> DecSC Δ A Σ.
Proof.
  intros n HTn m. induction m as [m IHm] using lt_wf_rect.
  intros r. induction r as [r IHr] using lt_wf_rect.
  intros s. induction s as [s IHs] using lt_wf_rect.
  intros Δ A Σ Hm Hmn Hb Hs.
  assert (Hm0 := Hm).
  destruct Σ as [|B0|e Σ0|B0 Σ0].
  - (* empty *)
    destruct (SRegular_dec Δ) as [Hr|Hr]; [|right; intros [Ψ [B H]]; inversion H; subst; contradiction].
    destruct (close_dec Δ A) as [Hc|Hc]; [|right; intros [Ψ [B H]]; inversion H; subst; contradiction].
    destruct (grd_typ_dec Δ A) as [[A' Hg]|Hg]; [|right; intros [Ψ [B H]]; inversion H; subst; apply Hg; eauto].
    left. exists Δ. exists A'. apply s_empty; assumption.
  - (* typ *)
    destruct (dec_sub Δ A Pos B0) as [[Ω Hs']|Hs'].
    + left. exists Ω. exists B0. apply s_typ; assumption.
    + right. intros [Ψ [B H]]; inversion H; subst. apply Hs'. eauto.
  - (* trm *)
    simpl in Hm. pose proof (tmsize_pos e) as Hpos.
    assert (HΣ0 : ctxsize Σ0 < m) by lia.
    destruct A as [|x|A1 B1|A1].
    + right. intros [Ψ [B H]]. inversion H.
    + (* TVar *)
      destruct (lookupExTy_dec Δ x) as [[A0 Hl]|Hl].
      * destruct (bnd_expand _ _ _ _ Hb Hl) as [Hr1 Hb'].
        destruct (IHr (r-1) ltac:(lia) (tsize A0) Δ A0 (CtxTrm e Σ0) Hm0 Hmn Hb' (le_n _)) as [[Ψ' [T' Hsc]]|Hsc].
        -- eapply svar_trm_step; eassumption.
        -- right. intros [Ψ [B H]]; inversion H; subst.
           ++ match goal with Hx : lookupExTy _ _ _ |- _ => pose proof (lookupExTy_fun _ _ _ _ Hl Hx) as E; subst end.
              apply Hsc. eauto.
           ++ exfalso. eauto using lookupExTy_lookupExTy', substEnv_lookupEx, lookupEx_lookupExTy'_excl.
      * destruct (dec_infs n HTn (CtxTrm e Σ0) Δ ltac:(simpl; lia)) as [[A Hi]|Hi].
        -- destruct (substEnv_dec A x Δ) as [[Ψ Hse]|Hse].
           ++ left. exists Ψ. exists A. eapply s_evar_infers; eassumption.
           ++ right. intros [Ψ [B H]]; inversion H; subst.
              ** eapply Hl; eassumption.
              ** match goal with Hx : infs _ _ _ |- _ => pose proof (infs_det _ _ _ _ Hi Hx) as E; subst end.
                 apply Hse. eauto.
        -- right. intros [Ψ [B H]]; inversion H; subst.
           ++ eapply Hl; eassumption.
           ++ apply Hi. eauto.
    + (* Arr *)
      assert (Hrec : forall Δ' , DecSC Δ' B1 Σ0).
      { intros Δ'. eapply (IHm (ctxsize Σ0) HΣ0 (tlen Δ') (tsize B1) Δ' B1 Σ0 eq_refl); [lia|apply bnd_top|lia]. }
      destruct (close_dec Δ A1) as [Hc|Hc].
      * destruct (grd_typ_dec Δ A1) as [[A' Hg]|Hg].
        -- destruct (HTn (rm_sep Δ) (CtxTyp A') e) as [[A'' Ht]|Ht]; [simpl; lia| |].
           ++ destruct (Hrec Δ) as [[Ψ [D Hsc]]|Hsc].
              ** left. exists Ψ. exists (Arr A' D). eapply s_trm_c; eassumption.
              ** right. intros [Ψ [B H]]; inversion H; subst.
                 --- apply Hsc. eauto.
                 --- exfalso; eauto using open_close_excl.
           ++ right. intros [Ψ [B H]]; inversion H; subst.
              --- eapply grd_typ_fun in Hg; [|eassumption]. subst. apply Ht. eauto.
              --- exfalso; eauto using open_close_excl.
        -- right. intros [Ψ [B H]]; inversion H; subst.
           --- apply Hg. eauto.
           --- exfalso; eauto using open_close_excl.
      * destruct (open_dec Δ A1) as [Ho|Ho].
        -- destruct (HTn (rm_sep Δ) CtxEmpty e) as [[C Ht]|Ht]; [simpl; lia| |].
           ++ destruct (dec_sub Δ C Neg A1) as [[Ω Hs']|Hs'].
              ** destruct (Hrec Ω) as [[Ψ [D Hsc]]|Hsc].
                 --- left. exists Ψ. exists (Arr C D). eapply s_trm_o; eassumption.
                 --- right. intros [Ψ [B H]]; inversion H; subst.
                     +++ contradiction.
                     +++ match goal with Hx : ty _ _ _ _ |- _ => pose proof (ty_det _ _ _ _ _ Ht Hx) as E; subst end.
                         match goal with Hx : sub _ _ _ _ _ |- _ => pose proof (sub_det _ _ _ _ _ Hs' _ Hx) as E; subst end.
                         apply Hsc. eauto.
              ** right. intros [Ψ [B H]]; inversion H; subst.
                 --- contradiction.
                 --- match goal with Hx : ty _ _ _ _ |- _ => pose proof (ty_det _ _ _ _ _ Ht Hx) as E; subst end.
                     apply Hs'. eauto.
           ++ right. intros [Ψ [B H]]; inversion H; subst.
              --- contradiction.
              --- apply Ht. eauto.
        -- right. intros [Ψ [B H]]; inversion H; subst; contradiction.
    + (* All *)
      simpl in Hs.
      assert (Hm' : ctxsize ([ty_shift_tm e 0 ]↝ ty_shift_ctx Σ0 0) = m).
      { simpl. rewrite tmsize_ty_shift_tm, ctxsize_ty_shift_ctx. exact Hm. }
      destruct (IHs (tsize A1) ltac:(lia) (ExCons Δ) A1 ([ty_shift_tm e 0 ]↝ ty_shift_ctx Σ0 0) Hm' Hmn (bnd_peel _ _ _ Hb) (le_n _))
        as [[Ψ' [T' Hsc]]|Hsc].
      * eapply all_step. exact Hsc.
      * right. intros [Ψ [B H]]; inversion H; subst; apply Hsc; eauto.
  - (* tapp *)
    simpl in Hm.
    assert (HΣ0 : ctxsize Σ0 < m) by lia.
    destruct A as [|x|A1 B1|A1].
    + right. intros [Ψ [B H]]. inversion H.
    + destruct (lookupExTy_dec Δ x) as [[A0 Hl]|Hl].
      * destruct (bnd_expand _ _ _ _ Hb Hl) as [Hr1 Hb'].
        destruct (IHr (r-1) ltac:(lia) (tsize A0) Δ A0 (CtxTApp B0 Σ0) Hm0 Hmn Hb' (le_n _)) as [[Ψ' [T' Hsc]]|Hsc].
        -- eapply svar_tapp_step; eassumption.
        -- right. intros [Ψ [B H]]; inversion H; subst.
           match goal with Hx : lookupExTy _ _ _ |- _ => pose proof (lookupExTy_fun _ _ _ _ Hl Hx) as E; subst end.
           apply Hsc. eauto.
      * right. intros [Ψ [B H]]; inversion H; subst. eapply Hl; eassumption.
    + right. intros [Ψ [B H]]. inversion H.
    + simpl in Hs.
      assert (Hm' : ctxsize (ty_shift_ctx Σ0 0) = ctxsize Σ0) by apply ctxsize_ty_shift_ctx.
      destruct (IHm (ctxsize Σ0) HΣ0 (tlen (ExTyCons Δ B0)) (tsize A1) (ExTyCons Δ B0) A1 (ty_shift_ctx Σ0 0) Hm' ltac:(lia) (bnd_top _ _) (le_n _))
        as [[Ψ' [T' Hsc]]|Hsc].
      * eapply tapp_step. exact Hsc.
      * right. intros [Ψ [B H]]; inversion H; subst; apply Hsc; eauto.
Qed.


Ltac gc_false := match goal with H : GenericConsumer _ |- _ => simpl in H; contradiction end.


Lemma sub_route : forall Γ Σ g, GenericConsumer g -> NonEmpty Σ ->
  DecTy Γ CtxEmpty g -> (forall A, DecSC (SepCons Γ) A Σ) ->
  ({B | ty Γ Σ g B} + {~ exists A B, ty Γ CtxEmpty g A /\ sub_ctx (SepCons Γ) A Σ (SepCons Γ) B}).
Proof.
  intros Γ Σ g Hg Hne Hty Hsc.
  destruct Hty as [[A Ht]|Ht].
  - destruct (Hsc A) as [[Ψ [B Hs]]|Hs].
    + destruct (Env_eq_dec Ψ (SepCons Γ)) as [->|Hne'].
      * left. exists B. eapply ty_sub; eassumption.
      * right. intros [A1 [B1 [H1 H2]]]. pose proof (ty_det _ _ _ _ _ Ht H1) as E; subst.
        pose proof (sc_det _ _ _ _ _ _ _ Hs H2) as [E1 E2]. apply Hne'. exact E1.
    + right. intros [A1 [B1 [H1 H2]]]. pose proof (ty_det _ _ _ _ _ Ht H1) as E; subst.
      apply Hs. eauto.
  - right. intros [A1 [B1 [H1 H2]]]. apply Ht. eauto.
Qed.

Ltac gen_case G ne :=
  destruct (G ne I) as [[B Hb]|Hb]; [left; exists B; exact Hb | right; intros [B H]; inversion H; subst; apply Hb; eauto].

Lemma dec_ty_aux : forall n, HT n.
Proof.
  intros n. induction n as [n IHn] using lt_wf_rect.
  intros Γ Σ e Hn.
  pose proof (tmsize_pos e) as Hpos.
  assert (Hμ : HT (tmsize e + ctxsize Σ)) by (apply IHn; exact Hn).
  (* generic route *)
  assert (Hgen : forall g, g = e -> GenericConsumer e -> NonEmpty Σ ->
     ({B | ty Γ Σ e B} + {~ exists A B, ty Γ CtxEmpty e A /\ sub_ctx (SepCons Γ) A Σ (SepCons Γ) B})).
  { intros g _ Hg Hne. apply sub_route; auto.
    - apply Hμ. pose proof (ctxsize_nonempty _ Hne). simpl. lia.
    - intros A. eapply dec_sc with (n := tmsize e + ctxsize Σ); [exact Hμ|reflexivity|lia|apply bnd_top|apply le_n]. }
  clear Hn.
  assert (Hmu : forall Γ' Σ' e', tmsize e' + ctxsize Σ' < tmsize e + ctxsize Σ -> DecTy Γ' Σ' e') by exact Hμ.
  clear Hμ.
  assert (Hgen' : NonEmpty Σ -> GenericConsumer e ->
     ({B | ty Γ Σ e B} + {~ exists A B, ty Γ CtxEmpty e A /\ sub_ctx (SepCons Γ) A Σ (SepCons Γ) B})).
  { intros Hne Hg. exact (Hgen e eq_refl Hg Hne). }
  clear Hgen.
  destruct e as [k|x|e0|e1 e2|e0 T|e0|e0 T].
  - (* Lit *)
    destruct Σ as [|T|e' Σ0|T Σ0].
    + destruct (TRegular_dec Γ) as [Ht|Ht].
      * left. exists Int. now apply ty_lit.
      * right. intros [A H]. inversion H; subst; first [contradiction | ne_empty].
    + gen_case Hgen' (ne_τ T).
    + gen_case Hgen' (ne_app e' Σ0).
    + gen_case Hgen' (ne_tapp T Σ0).
  - (* Var *)
    destruct Σ as [|T|e' Σ0|T Σ0].
    + destruct (TRegular_dec Γ) as [Ht|Ht].
      * destruct (lookupTm_dec Γ x) as [[A Hl]|Hl].
        -- left. exists A. now apply ty_var.
        -- right. intros [A H]. inversion H; subst; first [ne_empty | eapply Hl; eassumption].
      * right. intros [A H]. inversion H; subst; first [contradiction | ne_empty].
    + gen_case Hgen' (ne_τ T).
    + gen_case Hgen' (ne_app e' Σ0).
    + gen_case Hgen' (ne_tapp T Σ0).
  - (* Lam *)
    destruct Σ as [|T|e2 Σ0|T Σ0].
    + right. intros [A H]. inversion H; subst; gc_false.
    + destruct T as [|y|A B|A];
        try (right; intros [A' H]; inversion H; subst; gc_false).
      destruct (Hmu (TmCons Γ A) (CtxTyp B) e0) as [[C Ht]|Ht]; [simpl; lia| |].
      * left. exists (Arr A C). now apply ty_lam1.
      * right. intros [A' H]. inversion H; subst; first [gc_false | (apply Ht; eauto)].
    + destruct (Hmu Γ CtxEmpty e2) as [[A Ht]|Ht]; [simpl; lia| |].
      * destruct (Hmu (TmCons Γ A) (tm_shift_ctx Σ0 0) e0) as [[B Hb]|Hb];
          [simpl; rewrite ctxsize_tm_shift_ctx; lia| |].
        -- left. exists (Arr A B). eapply ty_lam2; eassumption.
        -- right. intros [A' H]. inversion H; subst; first [gc_false | idtac].
           match goal with Hx : ty _ CtxEmpty _ _ |- _ => pose proof (ty_det _ _ _ _ _ Ht Hx) as E; subst end.
           apply Hb. eauto.
      * right. intros [A' H]. inversion H; subst; first [gc_false | (apply Ht; eauto)].
    + right. intros [A H]. inversion H; subst; gc_false.
  - (* App *)
    destruct (Hmu Γ (CtxTrm e2 Σ) e1) as [[A0 Ht]|Ht]; [simpl; lia| |].
    + destruct A0 as [|y|A B|A];
        try (right; intros [A' H]; inversion H; subst; first [gc_false |
             (match goal with Hx : ty _ _ _ _ |- _ => pose proof (ty_det _ _ _ _ _ Ht Hx) as E; discriminate E end)]).
      left. exists B. now apply ty_app with (A := A).
    + right. intros [A' H]. inversion H; subst; first [gc_false | (apply Ht; eauto)].
  - (* Ann *)
    destruct Σ as [|T0|e' Σ0|T0 Σ0].
    + destruct (Hmu Γ (CtxTyp T) e0) as [[B Ht]|Ht]; [simpl; lia| |].
      * left. exists T. eapply ty_ann; eassumption.
      * right. intros [A H]. inversion H; subst; first [ne_empty | apply Ht; eauto].
    + gen_case Hgen' (ne_τ T0).
    + gen_case Hgen' (ne_app e' Σ0).
    + gen_case Hgen' (ne_tapp T0 Σ0).
  - (* TLam *)
    destruct Σ as [|T|e' Σ0|T Σ0].
    + destruct (Hmu (TyCons Γ) CtxEmpty e0) as [[A Ht]|Ht]; [simpl; lia| |].
      * left. exists (All A). now apply ty_tabs.
      * right. intros [A H]. inversion H; subst; first [ne_empty | apply Ht; eauto].
    + destruct T as [|y|Ta Tb|A1].
      1: gen_case Hgen' (ne_τ Int).
      1: gen_case Hgen' (ne_τ (TVar y)).
      1: gen_case Hgen' (ne_τ (Arr Ta Tb)).
      destruct (Hmu (TyCons Γ) (CtxTyp A1) e0) as [[B Ht]|Ht]; [simpl; lia| |].
      * left. exists (All A1). eapply ty_tabs_ty; eassumption.
      * destruct (Hgen' (ne_τ (All A1)) I) as [[B Hb]|Hb].
        -- left. exists B. exact Hb.
        -- right. intros [B H]. inversion H; subst.
           ++ apply Hb. eauto.
           ++ apply Ht. eauto.
    + gen_case Hgen' (ne_app e' Σ0).
    + gen_case Hgen' (ne_tapp T Σ0).
  - (* TApp *)
    destruct (Hmu Γ (CtxTApp T Σ) e0) as [[A0 Ht]|Ht]; [simpl; lia| |].
    + destruct A0 as [|y|A B|A];
        try (right; intros [A' H]; inversion H; subst; first [gc_false |
             (match goal with Hx : ty _ _ _ _ |- _ => pose proof (ty_det _ _ _ _ _ Ht Hx) as E; discriminate E end)]).
      left. exists (subst A 0 T). eapply ty_tapp; [exact Ht|reflexivity].
    + right. intros [A' H]. inversion H; subst; first [gc_false | (apply Ht; eauto)].
Qed.

Theorem dec_ty : forall Γ Σ e,
  {A | ty Γ Σ e A} + {~ exists A, ty Γ Σ e A}.
Proof.
  intros Γ Σ e.
  eapply (dec_ty_aux (S (tmsize e + ctxsize Σ))). apply Nat.lt_succ_diag_r.
Qed.
