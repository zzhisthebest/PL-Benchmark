From Coq Require Import Lia Arith List Relations.

From Mctt.Core Require Import Base.

From Mctt.Core.Semantic Require Export NbE.

Import Domain_Notations.

Generalizable All Variables.

Open Scope mctt_scope.


Definition rel := domain -> domain -> Prop.
Definition rel_incl (R R' : rel) := forall a b, R a b -> R' a b.
Definition rel_iff (R R' : rel) := forall a b, R a b <-> R' a b.

Definition per_bot (m m' : domain_ne) : Prop :=
  forall s, exists L, {{ Rne m in s ↘ L }} /\ {{ Rne m' in s ↘ L }}.

Definition per_top (m m' : domain_nf) : Prop :=
  forall s, exists L, {{ Rnf m in s ↘ L }} /\ {{ Rnf m' in s ↘ L }}.

Definition per_top_typ (m m' : domain) : Prop :=
  forall s, exists L, {{ Rtyp m in s ↘ L }} /\ {{ Rtyp m' in s ↘ L }}.

Inductive per_nat : rel :=
| per_nat_zero : per_nat d_zero d_zero
| per_nat_succ : forall m m', per_nat m m' -> per_nat (d_succ m) (d_succ m')
| per_nat_neut : forall a b m m', per_bot m m' -> per_nat (d_neut a m) (d_neut b m').

Inductive per_ne : rel :=
| per_ne_intro : forall a b m m', per_bot m m' -> per_ne (d_neut a m) (d_neut b m').

Inductive per_eq (inR : rel) (m1 m2 : domain) : rel :=
| per_eq_refl : forall m m', inR m m' -> inR m1 m -> inR m2 m -> per_eq inR m1 m2 (d_refl m) (d_refl m')
| per_eq_neut : forall a b e e', per_bot e e' -> per_eq inR m1 m2 (d_neut a e) (d_neut b e').

Section PUE.

Variable U : nat -> rel.

Inductive pue_core (i : nat) : rel -> domain -> domain -> Prop :=
| pue_univ : forall j R,
    j < i ->
    rel_iff R (U j) ->
    pue_core i R (d_univ j) (d_univ j)
| pue_nat : forall R,
    rel_iff R per_nat ->
    pue_core i R d_nat d_nat
| pue_neut : forall R a a' e e',
    per_bot e e' ->
    rel_iff R per_ne ->
    pue_core i R (d_neut a e) (d_neut a' e')
| pue_pi : forall R a a' B B' ρ ρ' inR (outR : domain -> domain -> rel),
    pue_core i inR a a' ->
    (forall c c', inR c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }}) ->
    (forall c c' b b', inR c c' -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> pue_core i (outR b b') b b') ->
    (forall f f', R f f' <-> forall c c', inR c c' ->
       exists r r' b b', {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                         {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ outR b b' r r') ->
    pue_core i R (d_pi a ρ B) (d_pi a' ρ' B')
| pue_sigma : forall R a a' B B' ρ ρ' inR (outR : domain -> domain -> rel),
    pue_core i inR a a' ->
    (forall c c', inR c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }}) ->
    (forall c c' b b', inR c c' -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> pue_core i (outR b b') b b') ->
    (forall p p', R p p' <->
       exists x x' y y' b b', {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
                              inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ outR b b' y y') ->
    pue_core i R (d_sigma a ρ B) (d_sigma a' ρ' B')
| pue_eq : forall R a a' m1 m2 m1' m2' inR,
    pue_core i inR a a' ->
    inR m1 m1' ->
    inR m2 m2' ->
    rel_iff R (per_eq inR m1 m2) ->
    pue_core i R (d_eq a m1 m2) (d_eq a' m1' m2').

End PUE.

Fixpoint Univ (i : nat) : nat -> rel :=
  match i with
  | 0 => fun _ _ _ => False
  | S i' => fun j a b =>
      if Nat.eq_dec j i' then exists R, pue_core (Univ i') i' R a b else Univ i' j a b
  end.

Definition pue (i : nat) := pue_core (Univ i) i.

Definition per_univ (j : nat) : rel := fun a b => exists R, pue j R a b.

(** ** Semantic contexts and judgments *)

Fixpoint ctx_rel (Γ : ctx) : env -> env -> Prop :=
  match Γ with
  | nil => fun _ _ => True
  | A :: Γ' => fun ρ ρ' =>
      ctx_rel Γ' (drop_env ρ) (drop_env ρ') /\
      exists i a a' R, {{ ⟦ A ⟧ ^(drop_env ρ) ↘ a }} /\ {{ ⟦ A ⟧ ^(drop_env ρ') ↘ a' }} /\ pue i R a a' /\ R (ρ 0) (ρ' 0)
  end.

Fixpoint ctx_ok (Γ : ctx) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ' =>
      ctx_ok Γ' /\
      exists i, forall ρ ρ', ctx_rel Γ' ρ ρ' ->
        exists a a' R, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A ⟧ ρ' ↘ a' }} /\ pue i R a a'
  end.

Definition rel_typ (i : nat) (A : typ) (ρ : env) (A' : typ) (ρ' : env) (R : rel) : Prop :=
  exists a a', {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ pue i R a a'.

Definition rel_exp (M : exp) (ρ : env) (M' : exp) (ρ' : env) (R : rel) : Prop :=
  exists m m', {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ' ↘ m' }} /\ R m m'.

Definition sem_ctx (Γ : ctx) : Prop := ctx_ok Γ.

Definition sem_ctx_sub (Γ Δ : ctx) : Prop :=
  ctx_ok Γ /\ ctx_ok Δ /\ forall ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Δ ρ ρ'.

Definition sem_exp_eq (Γ : ctx) (M M' : exp) (A : typ) : Prop :=
  ctx_ok Γ /\
  exists i, forall ρ ρ', ctx_rel Γ ρ ρ' -> exists R, rel_typ i A ρ A ρ' R /\ rel_exp M ρ M' ρ' R.

Definition sem_sub_eq (Γ : ctx) (σ σ' : sub) (Δ : ctx) : Prop :=
  ctx_ok Γ /\ ctx_ok Δ /\
  forall ρ ρ', ctx_rel Γ ρ ρ' -> exists ρσ ρ'σ', {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ σ' ⟧s ρ' ↘ ρ'σ' }} /\ ctx_rel Δ ρσ ρ'σ'.

Definition sem_subtyp (Γ : ctx) (A A' : typ) : Prop :=
  ctx_ok Γ /\
  forall ρ, ctx_rel Γ ρ ρ ->
    exists a a' R R' j, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ ↘ a' }} /\ pue j R a a /\ pue j R' a' a' /\ rel_incl R R'.


Notation "⊨ Γ" := (sem_ctx Γ) (in custom judg at level 80, Γ custom exp) : type_scope.
Notation "⊨ Γ ⊆ Γ'" := (sem_ctx_sub Γ Γ') (in custom judg at level 80, Γ custom exp, Γ' custom exp) : type_scope.
Notation "Γ ⊨ M ≈ M' : A" := (sem_exp_eq Γ M M' A) (in custom judg at level 80, Γ custom exp, M custom exp, M' custom exp, A custom exp) : type_scope.
Notation "Γ ⊨ M : A" := (sem_exp_eq Γ M M A) (in custom judg at level 80, Γ custom exp, M custom exp, A custom exp) : type_scope.
Notation "Γ ⊨s σ : Δ" := (sem_sub_eq Γ σ σ Δ) (in custom judg at level 80, Γ custom exp, σ custom exp, Δ custom exp) : type_scope.
Notation "Γ ⊨s σ ≈ σ' : Δ" := (sem_sub_eq Γ σ σ' Δ) (in custom judg at level 80, Γ custom exp, σ custom exp, σ' custom exp, Δ custom exp) : type_scope.
Notation "Γ ⊨ A ⊆ A'" := (sem_subtyp Γ A A') (in custom judg at level 80, Γ custom exp, A custom exp, A' custom exp) : type_scope.


Scheme s1_eval_exp_mut_ind := Induction for eval_exp Sort Prop
with s1_eval_natrec_mut_ind := Induction for eval_natrec Sort Prop
with s1_eval_app_mut_ind := Induction for eval_app Sort Prop
with s1_eval_snd_mut_ind := Induction for eval_snd Sort Prop
with s1_eval_eqrec_mut_ind := Induction for eval_eqrec Sort Prop
with s1_eval_sub_mut_ind := Induction for eval_sub Sort Prop.
Combined Scheme s1_eval_mut_ind from
  s1_eval_exp_mut_ind, s1_eval_natrec_mut_ind, s1_eval_app_mut_ind,
  s1_eval_snd_mut_ind, s1_eval_eqrec_mut_ind, s1_eval_sub_mut_ind.

Lemma eval_fst_det : `( {{ π₁ m ↘ r }} -> {{ π₁ m ↘ r' }} -> r = r' ).
Proof.
  intros * H1 H2; inversion H1; subst; inversion H2; subst; reflexivity.
Qed.

Lemma s1_eval_det_all :
  (forall M ρ m, eval_exp M ρ m -> forall m', eval_exp M ρ m' -> m = m') /\
  (forall A MZ MS m ρ r, eval_natrec A MZ MS m ρ r -> forall r', eval_natrec A MZ MS m ρ r' -> r = r') /\
  (forall m n r, eval_app m n r -> forall r', eval_app m n r' -> r = r') /\
  (forall m r, eval_snd m r -> forall r', eval_snd m r' -> r = r') /\
  (forall a B BR m1 m2 n ρ r, eval_eqrec a B BR m1 m2 n ρ r -> forall r', eval_eqrec a B BR m1 m2 n ρ r' -> r = r') /\
  (forall σ ρ ρ', eval_sub σ ρ ρ' -> forall ρ'', eval_sub σ ρ ρ'' -> ρ' = ρ'').
Proof.
  apply s1_eval_mut_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat match goal with
    | IH : forall x, _ -> _ = x, H : _ |- _ =>
        let E := fresh "E" in pose proof (IH _ H) as E; clear IH; try subst
    | H1 : eval_fst ?m ?r, H2 : eval_fst ?m ?r' |- _ =>
        let E := fresh "E" in pose proof (eval_fst_det _ _ _ H1 H2) as E; clear H2; try subst
    end; try reflexivity.
Qed.

Lemma eval_exp_det : `( {{ ⟦ M ⟧ ρ ↘ m }} -> {{ ⟦ M ⟧ ρ ↘ m' }} -> m = m' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (H & _). exact (H _ _ _ H1 _ H2).
Qed.

Lemma eval_natrec_det : `( {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r }} ->
                           {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r' }} -> r = r' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (_ & H & _). exact (H _ _ _ _ _ _ H1 _ H2).
Qed.

Lemma eval_app_det : `( {{ $| m & n |↘ r }} -> {{ $| m & n |↘ r' }} -> r = r' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (_ & _ & H & _). exact (H _ _ _ H1 _ H2).
Qed.

Lemma eval_snd_det : `( {{ π₂ m ↘ r }} -> {{ π₂ m ↘ r' }} -> r = r' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (_ & _ & _ & H & _). exact (H _ _ H1 _ H2).
Qed.

Lemma eval_eqrec_det : `( {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r }} ->
                          {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r' }} -> r = r' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (_ & _ & _ & _ & H & _). exact (H _ _ _ _ _ _ _ _ H1 _ H2).
Qed.

Lemma eval_sub_det : `( {{ ⟦ σ ⟧s ρ ↘ ρ' }} -> {{ ⟦ σ ⟧s ρ ↘ ρ'' }} -> ρ' = ρ'' ).
Proof.
  intros * H1 H2. destruct s1_eval_det_all as (_ & _ & _ & _ & _ & H). exact (H _ _ _ H1 _ H2).
Qed.

Scheme s1_read_nf_mut_ind := Induction for read_nf Sort Prop
with s1_read_ne_mut_ind := Induction for read_ne Sort Prop
with s1_read_typ_mut_ind := Induction for read_typ Sort Prop.
Combined Scheme s1_read_mut_ind from
  s1_read_nf_mut_ind, s1_read_ne_mut_ind, s1_read_typ_mut_ind.

Ltac s1_eval_unify :=
  once (multimatch goal with
  | H1 : eval_exp ?M ?r ?a, H2 : eval_exp ?M ?r ?a' |- _ =>
      assert_fails (constr_eq a a');
      pose proof (eval_exp_det _ _ _ _ H1 H2) as E; clear H2; subst
  | H1 : eval_app ?m ?n ?a, H2 : eval_app ?m ?n ?a' |- _ =>
      assert_fails (constr_eq a a');
      pose proof (eval_app_det _ _ _ _ H1 H2) as E; clear H2; subst
  | H1 : eval_fst ?m ?a, H2 : eval_fst ?m ?a' |- _ =>
      assert_fails (constr_eq a a');
      pose proof (eval_fst_det _ _ _ H1 H2) as E; clear H2; subst
  | H1 : eval_snd ?m ?a, H2 : eval_snd ?m ?a' |- _ =>
      assert_fails (constr_eq a a');
      pose proof (eval_snd_det _ _ _ H1 H2) as E; clear H2; subst
  end).

Lemma s1_read_det_all :
  (forall s m M, read_nf s m M -> forall M', read_nf s m M' -> M = M') /\
  (forall s m M, read_ne s m M -> forall M', read_ne s m M' -> M = M') /\
  (forall s m M, read_typ s m M -> forall M', read_typ s m M' -> M = M').
Proof.
  apply s1_read_mut_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat s1_eval_unify;
    repeat match goal with
    | IH : forall x, _ -> _ = x, H : _ |- _ =>
        let E := fresh "E" in pose proof (IH _ H) as E; clear IH; try subst
    end; try reflexivity.
Qed.

Lemma read_nf_det : `( {{ Rnf m in s ↘ M }} -> {{ Rnf m in s ↘ M' }} -> M = M' ).
Proof.
  intros * H1 H2. destruct s1_read_det_all as (H & _). exact (H _ _ _ H1 _ H2).
Qed.

Lemma read_ne_det : `( {{ Rne m in s ↘ M }} -> {{ Rne m in s ↘ M' }} -> M = M' ).
Proof.
  intros * H1 H2. destruct s1_read_det_all as (_ & H & _). exact (H _ _ _ H1 _ H2).
Qed.

Lemma read_typ_det : `( {{ Rtyp m in s ↘ M }} -> {{ Rtyp m in s ↘ M' }} -> M = M' ).
Proof.
  intros * H1 H2. destruct s1_read_det_all as (_ & _ & H). exact (H _ _ _ H1 _ H2).
Qed.

Lemma per_bot_sym : forall m m', per_bot m m' -> per_bot m' m.
Proof.
  intros m m' H s. destruct (H s) as (L & H1 & H2). eauto.
Qed.

Lemma per_bot_trans : forall m m' m'', per_bot m m' -> per_bot m' m'' -> per_bot m m''.
Proof.
  intros m m' m'' H H' s.
  destruct (H s) as (L & H1 & H2). destruct (H' s) as (L' & H1' & H2').
  assert (L = L') by (eapply read_ne_det; eauto). subst. eauto.
Qed.

Lemma per_bot_var : forall n, per_bot (d_var n) (d_var n).
Proof.
  intros n s. eexists. split; apply read_ne_var.
Qed.

Lemma per_bot_app : forall m m' n n', per_bot m m' -> per_top n n' -> per_bot (d_app m n) (d_app m' n').
Proof.
  intros m m' n n' H H' s.
  destruct (H s) as (L & H1 & H2). destruct (H' s) as (L' & H1' & H2').
  eexists. split; apply read_ne_app; eassumption.
Qed.

Lemma per_bot_fst : forall m m', per_bot m m' -> per_bot (d_fst m) (d_fst m').
Proof.
  intros m m' H s. destruct (H s) as (L & H1 & H2).
  eexists. split; apply read_ne_fst; eassumption.
Qed.

Lemma per_bot_snd : forall m m', per_bot m m' -> per_bot (d_snd m) (d_snd m').
Proof.
  intros m m' H s. destruct (H s) as (L & H1 & H2).
  eexists. split; apply read_ne_snd; eassumption.
Qed.

Lemma per_nat_sym : forall m m', per_nat m m' -> per_nat m' m.
Proof.
  intros m m' H. induction H.
  - constructor.
  - constructor; assumption.
  - constructor. apply per_bot_sym. assumption.
Qed.

Lemma per_nat_trans : forall m m' m'', per_nat m m' -> per_nat m' m'' -> per_nat m m''.
Proof.
  intros m m' m'' H. revert m''. induction H; intros m'' H'; inversion H'; subst.
  - constructor.
  - constructor. eauto.
  - constructor. eapply per_bot_trans; eassumption.
Qed.



(** ** [rel_iff] is an equivalence *)

Lemma s2_iff_refl : forall R, rel_iff R R.
Proof. intros R a b; tauto. Qed.

Lemma s2_iff_sym : forall R R', rel_iff R R' -> rel_iff R' R.
Proof. intros R R' H a b; symmetry; apply H. Qed.

Lemma s2_iff_trans : forall R R' R'', rel_iff R R' -> rel_iff R' R'' -> rel_iff R R''.
Proof. intros R R' R'' H1 H2 a b; rewrite (H1 a b); apply H2. Qed.

(** ** [Univ] versus [per_univ] *)

Lemma s2_Univ_per_univ : forall i j, j < i -> rel_iff (Univ i j) (per_univ j).
Proof.
  induction i as [|i IH]; intros j Hj a b.
  - lia.
  - simpl. destruct (Nat.eq_dec j i) as [->|Hne].
    + unfold per_univ, pue. tauto.
    + rewrite (IH j ltac:(lia) a b). tauto.
Qed.

(** ** [pue_iff] *)

Lemma pue_iff : forall i R R' a a', pue i R a a' -> rel_iff R R' -> pue i R' a a'.
Proof.
  intros i R R' a a' H Hiff.
  unfold pue in *.
  destruct H.
  - apply pue_univ; auto. eapply s2_iff_trans; [apply s2_iff_sym; eauto|auto].
  - apply pue_nat. eapply s2_iff_trans; [apply s2_iff_sym; eauto|auto].
  - eapply pue_neut; eauto. eapply s2_iff_trans; [apply s2_iff_sym; eauto|auto].
  - eapply pue_pi with (inR := inR) (outR := outR); eauto.
    intros f f'. rewrite <- (Hiff f f'). auto.
  - eapply pue_sigma with (inR := inR) (outR := outR); eauto.
    intros f f'. rewrite <- (Hiff f f'). auto.
  - eapply pue_eq; eauto. eapply s2_iff_trans; [apply s2_iff_sym; eauto|auto].
Qed.

(** ** The invariants *)

Definition s2_inv (i : nat) (R : rel) (a a' : domain) : Prop :=
  pue i R a a' /\
  (forall m n, R m n -> R n m) /\
  (forall m n o, R m n -> R n o -> R m o) /\
  pue i R a' a /\
  (forall R' a'', pue i R' a a'' -> rel_iff R R' /\ pue i R a' a'') /\
  (forall R' a'', pue i R' a'' a' -> rel_iff R R' /\ pue i R a'' a).

Lemma s2_inv_pue : forall i R a a', s2_inv i R a a' -> pue i R a a'.
Proof. intros * (H & _); auto. Qed.

Lemma s2_inv_sym : forall i R a a', s2_inv i R a a' -> forall m n, R m n -> R n m.
Proof. intros * (_ & H & _); auto. Qed.

Lemma s2_inv_trans : forall i R a a', s2_inv i R a a' -> forall m n o, R m n -> R n o -> R m o.
Proof. intros * (_ & _ & H & _); auto. Qed.

Lemma s2_inv_swap : forall i R a a', s2_inv i R a a' -> pue i R a' a.
Proof. intros * (_ & _ & _ & H & _); auto. Qed.

Lemma s2_inv_U1 : forall i R a a', s2_inv i R a a' ->
  forall R' a'', pue i R' a a'' -> rel_iff R R' /\ pue i R a' a''.
Proof. intros * (_ & _ & _ & _ & H & _); auto. Qed.

Lemma s2_inv_U2 : forall i R a a', s2_inv i R a a' ->
  forall R' a'', pue i R' a'' a' -> rel_iff R R' /\ pue i R a'' a.
Proof. intros * (_ & _ & _ & _ & _ & H); auto. Qed.

(** ** Families of codomains (shared by Pi and Sigma) *)

Definition s2_F (ρ : env) (B : exp) (ρ' : env) (B' : exp) (outR : domain -> domain -> rel)
  (c c' : domain) : rel :=
  fun r r' => exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ outR b b' r r'.

Definition s2_H2 (inR : rel) (ρ : env) (B : exp) (ρ' : env) (B' : exp) : Prop :=
  forall c c', inR c c' -> exists b b', {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }}.

Definition s2_H3 (i : nat) (inR : rel) (outR : domain -> domain -> rel)
  (ρ : env) (B : exp) (ρ' : env) (B' : exp) : Prop :=
  forall c c' b b', inR c c' -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> pue i (outR b b') b b'.

Definition s2_H3I (i : nat) (inR : rel) (outR : domain -> domain -> rel)
  (ρ : env) (B : exp) (ρ' : env) (B' : exp) : Prop :=
  forall c c' b b', inR c c' -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> s2_inv i (outR b b') b b'.

Lemma s2_H3I_H3 : forall i inR outR ρ B ρ' B', s2_H3I i inR outR ρ B ρ' B' -> s2_H3 i inR outR ρ B ρ' B'.
Proof. intros * H c c' b b' Hin E E'. eapply s2_inv_pue; eauto. Qed.

Lemma s2_inR_l : forall (inR : rel),
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  forall c c', inR c c' -> inR c c.
Proof. intros inR Hs Ht c c' H. eapply Ht; [exact H|apply Hs; exact H]. Qed.

Lemma s2_inR_r : forall (inR : rel),
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  forall c c', inR c c' -> inR c' c'.
Proof. intros inR Hs Ht c c' H. eapply Ht; [apply Hs; exact H|exact H]. Qed.

Lemma s2_F_sym0 : forall i inR outR ρ B ρ' B' c c' r r',
  s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  s2_F ρ B ρ' B' outR c c' r r' -> s2_F ρ B ρ' B' outR c c' r' r.
Proof.
  intros * H3 Hin (b & b' & E & E' & O).
  exists b, b'. repeat split; auto.
  eapply s2_inv_sym; [eapply H3; eauto|exact O].
Qed.

Lemma s2_F_trans0 : forall i inR outR ρ B ρ' B' c c' r r' r'',
  s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  s2_F ρ B ρ' B' outR c c' r r' -> s2_F ρ B ρ' B' outR c c' r' r'' ->
  s2_F ρ B ρ' B' outR c c' r r''.
Proof.
  intros * H3 Hin (b & b' & E & E' & O) (b0 & b0' & E0 & E0' & O0).
  pose proof (eval_exp_det _ _ _ _ E E0) as ->.
  pose proof (eval_exp_det _ _ _ _ E' E0') as ->.
  exists b0, b0'. repeat split; auto.
  eapply s2_inv_trans; [eapply H3; eauto|exact O|exact O0].
Qed.

Lemma s2_F_left : forall i inR1 inR2 out1 out2 ρ B ρ1 B1 ρ2 B2 c c1' c2',
  s2_H2 inR1 ρ B ρ1 B1 -> s2_H2 inR2 ρ B ρ2 B2 ->
  s2_H3I i inR1 out1 ρ B ρ1 B1 -> s2_H3 i inR2 out2 ρ B ρ2 B2 ->
  inR1 c c1' -> inR2 c c2' ->
  rel_iff (s2_F ρ B ρ1 B1 out1 c c1') (s2_F ρ B ρ2 B2 out2 c c2').
Proof.
  intros * Ha1 Ha2 H31 H32 Hin1 Hin2 r r'. split.
  - intros (b & b1 & E & E1 & O).
    destruct (Ha2 _ _ Hin2) as (b0 & b2 & E0 & E2).
    pose proof (eval_exp_det _ _ _ _ E E0) as ->.
    exists b0, b2. repeat split; auto.
    destruct (s2_inv_U1 _ _ _ _ (H31 _ _ _ _ Hin1 E E1) _ _ (H32 _ _ _ _ Hin2 E0 E2)) as (Hi & _).
    apply Hi; auto.
  - intros (b & b2 & E & E2 & O).
    destruct (Ha1 _ _ Hin1) as (b0 & b1 & E0 & E1).
    pose proof (eval_exp_det _ _ _ _ E E0) as ->.
    exists b0, b1. repeat split; auto.
    destruct (s2_inv_U1 _ _ _ _ (H31 _ _ _ _ Hin1 E0 E1) _ _ (H32 _ _ _ _ Hin2 E0 E2)) as (Hi & _).
    apply Hi; auto.
Qed.

Lemma s2_F_right : forall i inR1 inR2 out1 out2 ρ B ρ1 B1 ρ2 B2 c1 c2 c',
  s2_H2 inR1 ρ1 B1 ρ B -> s2_H2 inR2 ρ2 B2 ρ B ->
  s2_H3I i inR1 out1 ρ1 B1 ρ B -> s2_H3 i inR2 out2 ρ2 B2 ρ B ->
  inR1 c1 c' -> inR2 c2 c' ->
  rel_iff (s2_F ρ1 B1 ρ B out1 c1 c') (s2_F ρ2 B2 ρ B out2 c2 c').
Proof.
  intros * Ha1 Ha2 H31 H32 Hin1 Hin2 r r'. split.
  - intros (b1 & b & E1 & E & O).
    destruct (Ha2 _ _ Hin2) as (b2 & b0 & E2 & E0).
    pose proof (eval_exp_det _ _ _ _ E E0) as ->.
    exists b2, b0. repeat split; auto.
    destruct (s2_inv_U2 _ _ _ _ (H31 _ _ _ _ Hin1 E1 E) _ _ (H32 _ _ _ _ Hin2 E2 E0)) as (Hi & _).
    apply Hi; auto.
  - intros (b2 & b & E2 & E & O).
    destruct (Ha1 _ _ Hin1) as (b1 & b0 & E1 & E0).
    pose proof (eval_exp_det _ _ _ _ E E0) as ->.
    exists b1, b0. repeat split; auto.
    destruct (s2_inv_U2 _ _ _ _ (H31 _ _ _ _ Hin1 E1 E0) _ _ (H32 _ _ _ _ Hin2 E2 E0)) as (Hi & _).
    apply Hi; auto.
Qed.

Lemma s2_F_diagL : forall i inR outR ρ B ρ' B' c c',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  rel_iff (s2_F ρ B ρ' B' outR c c') (s2_F ρ B ρ' B' outR c c).
Proof.
  intros * Hs Ht H2 H3 Hin.
  eapply s2_F_left; eauto using s2_H3I_H3.
Qed.

Lemma s2_F_diagR : forall i inR outR ρ B ρ' B' c c',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  rel_iff (s2_F ρ B ρ' B' outR c c') (s2_F ρ B ρ' B' outR c' c').
Proof.
  intros * Hs Ht H2 H3 Hin.
  eapply s2_F_right; eauto using s2_H3I_H3.
Qed.

Lemma s2_F_comm : forall i inR outR ρ B ρ' B' c c',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  rel_iff (s2_F ρ B ρ' B' outR c c') (s2_F ρ B ρ' B' outR c' c).
Proof.
  intros * Hs Ht H2 H3 Hin.
  eapply s2_iff_trans; [eapply s2_F_diagR; eauto|].
  apply s2_iff_sym. eapply s2_F_diagL; eauto.
Qed.

Lemma s2_F_swap : forall i inR outR ρ B ρ' B' c c' r r',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' -> inR c c' ->
  s2_F ρ B ρ' B' outR c c' r r' -> s2_F ρ B ρ' B' outR c' c r' r.
Proof.
  intros * Hs Ht H2 H3 Hin HF.
  apply (s2_F_comm _ _ _ _ _ _ _ _ _ Hs Ht H2 H3 Hin).
  eapply s2_F_sym0; eauto.
Qed.

Lemma s2_F_tr : forall i inR outR ρ B ρ' B' c c' c'' r r' r'',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' -> inR c c' -> inR c' c'' ->
  s2_F ρ B ρ' B' outR c c' r r' -> s2_F ρ B ρ' B' outR c' c'' r' r'' ->
  s2_F ρ B ρ' B' outR c c'' r r''.
Proof.
  intros * Hs Ht H2 H3 Hin Hin' H1 H1'.
  assert (Hin'' : inR c c'') by (eapply Ht; eauto).
  (* all of them are equivalent to the diagonal at c' *)
  assert (Ea : rel_iff (s2_F ρ B ρ' B' outR c c'') (s2_F ρ B ρ' B' outR c c)).
  { eapply s2_F_diagL; eauto. }
  assert (Eb : rel_iff (s2_F ρ B ρ' B' outR c c') (s2_F ρ B ρ' B' outR c c)).
  { eapply s2_F_diagL; eauto. }
  assert (Ec : rel_iff (s2_F ρ B ρ' B' outR c c') (s2_F ρ B ρ' B' outR c' c')).
  { eapply s2_F_diagR; eauto. }
  assert (Ed : rel_iff (s2_F ρ B ρ' B' outR c' c'') (s2_F ρ B ρ' B' outR c' c')).
  { eapply s2_F_diagL; eauto. }
  apply (proj2 (Ea _ _)). apply (proj1 (Eb _ _)). apply (proj2 (Ec _ _)).
  eapply s2_F_trans0 with (c := c') (r' := r'); [exact H3| eapply s2_inR_r; [exact Hs|exact Ht|exact Hin]| |].
  - apply (proj1 (Ec _ _)); auto.
  - apply (proj1 (Ed _ _)); auto.
Qed.

(** swapping the two sides of a family *)
Lemma s2_fam_swap : forall i inR out ρ B ρ' B',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR out ρ B ρ' B' ->
  s2_H2 inR ρ' B' ρ B /\
  s2_H3 i inR (fun x y => out y x) ρ' B' ρ B /\
  (forall c c', inR c c' ->
     rel_iff (s2_F ρ' B' ρ B (fun x y => out y x) c c') (s2_F ρ B ρ' B' out c c')).
Proof.
  intros * Hs Ht H2 H3. refine (conj _ (conj _ _)).
  - intros c c' Hin. destruct (H2 c' c (Hs _ _ Hin)) as (b & b' & E & E').
    exists b', b; auto.
  - intros c c' b' b Hin E' E.
    apply s2_inv_swap. eapply H3; [apply Hs; exact Hin|exact E|exact E'].
  - intros c c' Hin r r'. split.
    + intros (b' & b & E' & E & O).
      apply (s2_F_comm _ _ _ _ _ _ _ _ _ Hs Ht H2 H3 Hin).
      exists b, b'. repeat split; auto.
    + intros HF.
      apply (s2_F_comm _ _ _ _ _ _ _ _ _ Hs Ht H2 H3 Hin) in HF.
      destruct HF as (b & b' & E & E' & O).
      exists b', b. repeat split; auto.
Qed.

(** two families with the same left type *)
Lemma s2_fam_U1 : forall i inR inR2 out1 out2 ρ B ρ' B' ρ2 B2,
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  rel_iff inR inR2 ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR out1 ρ B ρ' B' ->
  s2_H2 inR2 ρ B ρ2 B2 -> s2_H3 i inR2 out2 ρ B ρ2 B2 ->
  exists out3,
    s2_H2 inR ρ' B' ρ2 B2 /\
    s2_H3 i inR out3 ρ' B' ρ2 B2 /\
    (forall c c', inR c c' ->
       rel_iff (s2_F ρ' B' ρ2 B2 out3 c c') (s2_F ρ B ρ' B' out1 c c')) /\
    (forall c c', inR c c' ->
       rel_iff (s2_F ρ B ρ' B' out1 c c') (s2_F ρ B ρ2 B2 out2 c c')).
Proof.
  intros * Hs Ht Hiff H2 H3 H2' H3'.
  assert (Hl : forall c c', inR c c' -> inR c c) by (intros; eapply s2_inR_l; eauto).
  assert (Hr : forall c c', inR c c' -> inR c' c') by (intros; eapply s2_inR_r; eauto).
  set (out3 := fun (x y : domain) (r r' : domain) =>
    exists c b, inR c c /\ {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c ↘ x }} /\ out1 b x r r').
  (* uniqueness *)
  assert (uniq : forall c b b' y, inR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c ↘ b' }} ->
                 rel_iff (out3 b' y) (out1 b b')).
  { intros c b b' y Hc E E' r r'. split.
    - intros (c1 & b1 & Hc1 & E1 & E1' & O).
      destruct (s2_inv_U2 _ _ _ _ (H3 _ _ _ _ Hc E E') _ _ (s2_H3I_H3 _ _ _ _ _ _ _ H3 _ _ _ _ Hc1 E1 E1')) as (Hi & _).
      apply Hi; auto.
    - intros O. exists c, b. repeat split; auto. }
  exists out3. refine (conj _ (conj _ (conj _ _))).
  - intros c c' Hin.
    destruct (H2 c c (s2_inR_l _ Hs Ht _ _ Hin)) as (b & b' & E & E').
    destruct (H2' c c' ((proj1 (Hiff _ _)) Hin)) as (b0 & b2 & E0 & E2).
    exists b', b2; auto.
  - intros c c' b' b2 Hin E' E2.
    destruct (H2 c c (s2_inR_l _ Hs Ht _ _ Hin)) as (b & b0 & E & E0).
    pose proof (eval_exp_det _ _ _ _ E' E0) as ->.
    destruct (s2_inv_U1 _ _ _ _ (H3 _ _ _ _ (s2_inR_l _ Hs Ht _ _ Hin) E E0) _ _
                (H3' c c' b b2 ((proj1 (Hiff _ _)) Hin) E E2)) as (_ & Hp).
    eapply pue_iff; [exact Hp|].
    apply s2_iff_sym. eapply uniq; eauto.
  - intros c c' Hin.
    eapply s2_iff_trans; [|apply s2_iff_sym; eapply s2_F_diagL; eauto].
    intros r r'. split.
    + intros (b' & b2 & E' & E2 & O).
      destruct (H2 c c (s2_inR_l _ Hs Ht _ _ Hin)) as (b & b0 & E & E0).
      pose proof (eval_exp_det _ _ _ _ E' E0) as ->.
      exists b, b0. repeat split; auto.
      apply (uniq c b b0 b2); eauto.
    + intros (b & b' & E & E' & O).
      destruct (H2' c c' ((proj1 (Hiff _ _)) Hin)) as (b0 & b2 & E0 & E2).
      exists b', b2. repeat split; auto.
      apply (uniq c b b' b2); eauto.
  - intros c c' Hin.
    eapply s2_F_left; eauto using s2_H3I_H3.
    apply (proj1 (Hiff _ _)); auto.
Qed.

(** two families with the same right type *)
Lemma s2_fam_U2 : forall i inR inR2 out1 out2 ρ B ρ' B' ρ2 B2,
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  rel_iff inR inR2 ->
  s2_H2 inR ρ B ρ' B' -> s2_H3I i inR out1 ρ B ρ' B' ->
  s2_H2 inR2 ρ2 B2 ρ' B' -> s2_H3 i inR2 out2 ρ2 B2 ρ' B' ->
  exists out3,
    s2_H2 inR ρ2 B2 ρ B /\
    s2_H3 i inR out3 ρ2 B2 ρ B /\
    (forall c c', inR c c' ->
       rel_iff (s2_F ρ2 B2 ρ B out3 c c') (s2_F ρ B ρ' B' out1 c c')) /\
    (forall c c', inR c c' ->
       rel_iff (s2_F ρ B ρ' B' out1 c c') (s2_F ρ2 B2 ρ' B' out2 c c')).
Proof.
  intros * Hs Ht Hiff H2 H3 H2' H3'.
  assert (Hl : forall c c', inR c c' -> inR c c) by (intros; eapply s2_inR_l; eauto).
  assert (Hr : forall c c', inR c c' -> inR c' c') by (intros; eapply s2_inR_r; eauto).
  set (out3 := fun (x y : domain) (r r' : domain) =>
    exists c b', inR c c /\ {{ ⟦ B ⟧ ρ ↦ c ↘ y }} /\ {{ ⟦ B' ⟧ ρ' ↦ c ↘ b' }} /\ out1 y b' r r').
  assert (uniq : forall c b b' x, inR c c -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c ↘ b' }} ->
                 rel_iff (out3 x b) (out1 b b')).
  { intros c b b' x Hc E E' r r'. split.
    - intros (c1 & b1 & Hc1 & E1 & E1' & O).
      destruct (s2_inv_U1 _ _ _ _ (H3 _ _ _ _ Hc E E') _ _ (s2_H3I_H3 _ _ _ _ _ _ _ H3 _ _ _ _ Hc1 E1 E1')) as (Hi & _).
      apply Hi; auto.
    - intros O. exists c, b'. repeat split; auto. }
  exists out3. refine (conj _ (conj _ (conj _ _))).
  - intros c c' Hin.
    destruct (H2' c c' ((proj1 (Hiff _ _)) Hin)) as (b2 & b0 & E2 & E0).
    destruct (H2 c' c' (Hr _ _ Hin)) as (b & b' & E & E').
    exists b2, b; auto.
  - intros c c' b2 b Hin E2 E.
    destruct (H2 c' c' (Hr _ _ Hin)) as (b0 & b' & E0 & E').
    pose proof (eval_exp_det _ _ _ _ E E0) as ->.
    destruct (H2' c c' ((proj1 (Hiff _ _)) Hin)) as (b2' & b'' & E2' & E'').
    pose proof (eval_exp_det _ _ _ _ E2 E2') as ->.
    pose proof (eval_exp_det _ _ _ _ E' E'') as ->.
    destruct (s2_inv_U2 _ _ _ _ (H3 _ _ _ _ (Hr _ _ Hin) E E'') _ _
                (H3' c c' b2' b'' ((proj1 (Hiff _ _)) Hin) E2' E'')) as (_ & Hp).
    eapply pue_iff; [exact Hp|].
    apply s2_iff_sym. apply (uniq c' b0 b'' b2'); eauto.
  - intros c c' Hin.
    eapply s2_iff_trans; [|apply s2_iff_sym; eapply s2_F_diagR; eauto].
    intros r r'. split.
    + intros (b2 & b & E2 & E & O).
      destruct (H2 c' c' (Hr _ _ Hin)) as (b0 & b' & E0 & E').
      pose proof (eval_exp_det _ _ _ _ E E0) as ->.
      exists b0, b'. repeat split; auto.
      apply (uniq c' b0 b' b2); eauto.
    + intros (b & b' & E & E' & O).
      destruct (H2' c c' ((proj1 (Hiff _ _)) Hin)) as (b2 & b0 & E2 & E0).
      exists b2, b. repeat split; auto.
      apply (uniq c' b b' b2); eauto.
  - intros c c' Hin.
    eapply s2_iff_trans; [eapply s2_F_diagR; eauto|].
    eapply s2_F_right with (c1 := c') (c2 := c); eauto using s2_H3I_H3.
    apply (proj1 (Hiff _ _)); auto.
Qed.

(** ** A generic binder (instantiated by Pi and Sigma) *)

Definition s2_binder_ok (i : nat) (K : domain -> env -> exp -> domain)
  (C : rel -> (domain -> domain -> rel) -> rel) : Prop :=
  (* congruence *)
  (forall inR inR2 (F F2 : domain -> domain -> rel),
     rel_iff inR inR2 -> (forall c c', inR c c' -> rel_iff (F c c') (F2 c c')) ->
     rel_iff (C inR F) (C inR2 F2)) /\
  (* symmetry *)
  (forall inR (F : domain -> domain -> rel),
     (forall m n, inR m n -> inR n m) ->
     (forall c c' r r', inR c c' -> F c c' r r' -> F c' c r' r) ->
     forall f f', C inR F f f' -> C inR F f' f) /\
  (* transitivity *)
  (forall inR (F : domain -> domain -> rel),
     (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
     (forall c c' c'' r r' r'', inR c c' -> inR c' c'' -> F c c' r r' -> F c' c'' r' r'' -> F c c'' r r'') ->
     forall f f' f'', C inR F f f' -> C inR F f' f'' -> C inR F f f'') /\
  (* constructor *)
  (forall R a a' B B' ρ ρ' inR (outR : domain -> domain -> rel),
     pue i inR a a' -> s2_H2 inR ρ B ρ' B' -> s2_H3 i inR outR ρ B ρ' B' ->
     rel_iff R (C inR (s2_F ρ B ρ' B' outR)) ->
     pue i R (K a ρ B) (K a' ρ' B')) /\
  (* left inversion *)
  (forall R a ρ B X, pue i R (K a ρ B) X ->
     exists a2 ρ2 B2 inR (outR : domain -> domain -> rel),
       X = K a2 ρ2 B2 /\ pue i inR a a2 /\ s2_H2 inR ρ B ρ2 B2 /\ s2_H3 i inR outR ρ B ρ2 B2 /\
       rel_iff R (C inR (s2_F ρ B ρ2 B2 outR))) /\
  (* right inversion *)
  (forall R a' ρ' B' X, pue i R X (K a' ρ' B') ->
     exists a2 ρ2 B2 inR (outR : domain -> domain -> rel),
       X = K a2 ρ2 B2 /\ pue i inR a2 a' /\ s2_H2 inR ρ2 B2 ρ' B' /\ s2_H3 i inR outR ρ2 B2 ρ' B' /\
       rel_iff R (C inR (s2_F ρ2 B2 ρ' B' outR))).

Lemma s2_binder : forall i K C, s2_binder_ok i K C ->
  forall R a a' B B' ρ ρ' inR (outR : domain -> domain -> rel),
    s2_inv i inR a a' -> s2_H2 inR ρ B ρ' B' -> s2_H3I i inR outR ρ B ρ' B' ->
    rel_iff R (C inR (s2_F ρ B ρ' B' outR)) ->
    s2_inv i R (K a ρ B) (K a' ρ' B').
Proof.
  intros i K C (Ccong & Csym & Ctrans & Ccon & Cinvl & Cinvr) R a a' B B' ρ ρ' inR outR Hinv H2 H3 HR.
  assert (Hs : forall m n, inR m n -> inR n m) by (eapply s2_inv_sym; eauto).
  assert (Ht : forall m n o, inR m n -> inR n o -> inR m o) by (eapply s2_inv_trans; eauto).
  assert (Hpue : pue i R (K a ρ B) (K a' ρ' B')).
  { eapply Ccon; eauto using s2_inv_pue, s2_H3I_H3. }
  refine (conj Hpue (conj _ (conj _ (conj _ (conj _ _))))).
  - intros m n Hmn.
    apply (proj2 (HR _ _)). apply (Csym inR _ Hs).
    + intros c c' r r' Hin HF. eapply s2_F_swap; eauto.
    + apply (proj1 (HR _ _)); auto.
  - intros m n o Hmn Hno.
    apply (proj2 (HR _ _)). apply (Ctrans inR _ Hs Ht) with (f' := n).
    + intros c c' c'' r r' r'' Hin Hin' HF HF'. eapply s2_F_tr; eauto.
    + apply (proj1 (HR _ _)); auto.
    + apply (proj1 (HR _ _)); auto.
  - destruct (s2_fam_swap _ _ _ _ _ _ _ Hs Ht H2 H3) as (H2s & H3s & Fs).
    eapply Ccon; [eapply s2_inv_swap; exact Hinv|exact H2s|exact H3s|].
    eapply s2_iff_trans; [exact HR|].
    apply Ccong; [apply s2_iff_refl|].
    intros c c' Hin. apply s2_iff_sym. apply Fs; auto.
  - intros R' X Hp.
    destruct (Cinvl _ _ _ _ _ Hp) as (a2 & ρ2 & B2 & inR2 & out2 & -> & Hp1 & H2' & H3' & HR').
    destruct (s2_inv_U1 _ _ _ _ Hinv _ _ Hp1) as (Hiff & Hp2).
    destruct (s2_fam_U1 _ _ _ _ _ _ _ _ _ _ _ Hs Ht Hiff H2 H3 H2' H3')
      as (out3 & H2'' & H3'' & F3 & F12).
    assert (Hc : rel_iff (C inR (s2_F ρ B ρ' B' outR)) (C inR2 (s2_F ρ B ρ2 B2 out2))).
    { apply Ccong; auto. }
    split.
    + eapply s2_iff_trans; [exact HR|].
      eapply s2_iff_trans; [exact Hc|].
      apply s2_iff_sym; exact HR'.
    + eapply Ccon; [exact Hp2|exact H2''|exact H3''|].
      eapply s2_iff_trans; [exact HR|].
      apply Ccong; [apply s2_iff_refl|].
      intros c c' Hin. apply s2_iff_sym. apply F3; auto.
  - intros R' X Hp.
    destruct (Cinvr _ _ _ _ _ Hp) as (a2 & ρ2 & B2 & inR2 & out2 & -> & Hp1 & H2' & H3' & HR').
    destruct (s2_inv_U2 _ _ _ _ Hinv _ _ Hp1) as (Hiff & Hp2).
    destruct (s2_fam_U2 _ _ _ _ _ _ _ _ _ _ _ Hs Ht Hiff H2 H3 H2' H3')
      as (out3 & H2'' & H3'' & F3 & F12).
    assert (Hc : rel_iff (C inR (s2_F ρ B ρ' B' outR)) (C inR2 (s2_F ρ2 B2 ρ' B' out2))).
    { apply Ccong; auto. }
    split.
    + eapply s2_iff_trans; [exact HR|].
      eapply s2_iff_trans; [exact Hc|].
      apply s2_iff_sym; exact HR'.
    + eapply Ccon; [exact Hp2|exact H2''|exact H3''|].
      eapply s2_iff_trans; [exact HR|].
      apply Ccong; [apply s2_iff_refl|].
      intros c c' Hin. apply s2_iff_sym. apply F3; auto.
Qed.

(** ** Pi *)

Definition s2_Cpi (inR : rel) (F : domain -> domain -> rel) : rel :=
  fun f f' => forall c c', inR c c' ->
    exists r r', {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\ F c c' r r'.

Lemma s2_pi_ok : forall i, s2_binder_ok i d_pi s2_Cpi.
Proof.
  intros i. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros inR inR2 F F2 Hi HF f f'. unfold s2_Cpi. split; intros H c c' Hin.
    + destruct (H c c' (proj2 (Hi _ _) Hin)) as (r & r' & A & A' & O).
      exists r, r'. repeat split; auto. apply (proj1 (HF c c' (proj2 (Hi _ _) Hin) _ _)) in O.
      auto.
    + destruct (H c c' (proj1 (Hi _ _) Hin)) as (r & r' & A & A' & O).
      exists r, r'. repeat split; auto. apply (proj2 (HF c c' Hin _ _)) in O.
      auto.
  - intros inR F Hs Hf f f' H c c' Hin. unfold s2_Cpi in *.
    destruct (H c' c (Hs _ _ Hin)) as (r & r' & A & A' & O).
    exists r', r. refine (conj A' (conj A _)). eapply Hf; [apply Hs; exact Hin|exact O].

  - intros inR F Hs Ht Hf f f' f'' H1 H2 c c' Hin. unfold s2_Cpi in *.
    assert (Hcc : inR c c) by (eapply Ht; [exact Hin|apply Hs; exact Hin]).
    destruct (H1 c c Hcc) as (r1 & r1' & A1 & A1' & O1).
    destruct (H2 c c' Hin) as (r2 & r2' & A2 & A2' & O2).
    pose proof (eval_app_det _ _ _ _ A1' A2) as ->.
    exists r1, r2'. repeat split; auto.
    eapply Hf; [exact Hcc|exact Hin|exact O1|exact O2].
  - intros R a a' B B' ρ ρ' inR outR H1 H2 H3 HR.
    unfold pue in *.
    eapply pue_pi with (inR := inR) (outR := outR); [exact H1|exact H2|exact H3|].
    intros f f'. rewrite (HR f f'). unfold s2_Cpi, s2_F. split; intros H c c' Hin.
    + destruct (H c c' Hin) as (r & r' & A & A' & b & b' & E & E' & O).
      exists r, r', b, b'. exact (conj A (conj A' (conj E (conj E' O)))).
    + destruct (H c c' Hin) as (r & r' & b & b' & A & A' & E & E' & O).
      exists r, r'. refine (conj A (conj A' _)). exists b, b'. exact (conj E (conj E' O)).
  - intros R a ρ B X Hp. unfold pue in Hp.
    inversion Hp; subst.
    exists a', ρ', B', inR, outR. refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    + assumption.
    + assumption.
    + assumption.
    + intros f f'. rewrite (H7 f f'). unfold s2_Cpi, s2_F. split; intros HH c c' Hin.
      * destruct (HH c c' Hin) as (r & r' & b & b' & A & A' & E & E' & O).
        exists r, r'. refine (conj A (conj A' _)). exists b, b'. exact (conj E (conj E' O)).
      * destruct (HH c c' Hin) as (r & r' & A & A' & b & b' & E & E' & O).
        exists r, r', b, b'. exact (conj A (conj A' (conj E (conj E' O)))).
  - intros R a' ρ' B' X Hp. unfold pue in Hp.
    inversion Hp; subst.
    exists a, ρ, B, inR, outR. refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    + assumption.
    + assumption.
    + assumption.
    + intros f f'. rewrite (H7 f f'). unfold s2_Cpi, s2_F. split; intros HH c c' Hin.
      * destruct (HH c c' Hin) as (r & r' & b & b' & A & A' & E & E' & O).
        exists r, r'. refine (conj A (conj A' _)). exists b, b'. exact (conj E (conj E' O)).
      * destruct (HH c c' Hin) as (r & r' & A & A' & b & b' & E & E' & O).
        exists r, r', b, b'. exact (conj A (conj A' (conj E (conj E' O)))).
Qed.

(** ** Sigma *)

Definition s2_Csig (inR : rel) (F : domain -> domain -> rel) : rel :=
  fun p p' => exists x x' y y',
    {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
    inR x x' /\ F x x' y y'.

Lemma s2_sigma_ok : forall i, s2_binder_ok i d_sigma s2_Csig.
Proof.
  intros i. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros inR inR2 F F2 Hi HF f f'. unfold s2_Csig. split.
    + intros (x & x' & y & y' & P & P' & Q & Q' & Hin & O).
      exists x, x', y, y'. repeat split; auto.
      * apply (proj1 (Hi _ _)); auto.
      * apply (proj1 (HF x x' Hin _ _)); auto.
    + intros (x & x' & y & y' & P & P' & Q & Q' & Hin & O).
      exists x, x', y, y'. repeat split; auto.
      * apply (proj2 (Hi _ _)); auto.
      * apply (proj2 (HF x x' (proj2 (Hi _ _) Hin) _ _)); auto.
  - intros inR F Hs Hf f f' H. unfold s2_Csig in *.
    destruct H as (x & x' & y & y' & P & P' & Q & Q' & Hin & O).
    exists x', x, y', y. refine (conj P' (conj P (conj Q' (conj Q (conj _ _))))).
    + apply Hs; auto.
    + eapply Hf; eauto.
  - intros inR F Hs Ht Hf f f' f'' H1 H2. unfold s2_Csig in *.
    destruct H1 as (x & x' & y & y' & P & P' & Q & Q' & Hin & O).
    destruct H2 as (x1 & x'' & y1 & y'' & P1 & P1' & Q1 & Q1' & Hin1 & O1).
    pose proof (eval_fst_det _ _ _ P' P1) as ->.
    pose proof (eval_snd_det _ _ _ Q' Q1) as ->.
    exists x, x'', y, y''. repeat split; auto.
    + eapply Ht; eauto.
    + eapply Hf; eauto.
  - intros R a a' B B' ρ ρ' inR outR H1 H2 H3 HR.
    unfold pue in *.
    eapply pue_sigma with (inR := inR) (outR := outR); [exact H1|exact H2|exact H3|].
    intros f f'. rewrite (HR f f'). unfold s2_Csig, s2_F. split.
    + intros (x & x' & y & y' & P & P' & Q & Q' & Hin & b & b' & E & E' & O).
      exists x, x', y, y', b, b'. exact (conj P (conj P' (conj Q (conj Q' (conj Hin (conj E (conj E' O))))))).
    + intros (x & x' & y & y' & b & b' & P & P' & Q & Q' & Hin & E & E' & O).
      exists x, x', y, y'. refine (conj P (conj P' (conj Q (conj Q' (conj Hin _))))). exists b, b'. exact (conj E (conj E' O)).
  - intros R a ρ B X Hp. unfold pue in Hp.
    inversion Hp; subst.
    exists a', ρ', B', inR, outR. refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    + assumption.
    + assumption.
    + assumption.
    + intros f f'. rewrite (H7 f f'). unfold s2_Csig, s2_F. split.
      * intros (x & x' & y & y' & b & b' & P & P' & Q & Q' & Hin & E & E' & O).
        exists x, x', y, y'. refine (conj P (conj P' (conj Q (conj Q' (conj Hin _))))). exists b, b'. exact (conj E (conj E' O)).
      * intros (x & x' & y & y' & P & P' & Q & Q' & Hin & b & b' & E & E' & O).
        exists x, x', y, y', b, b'. exact (conj P (conj P' (conj Q (conj Q' (conj Hin (conj E (conj E' O))))))).
  - intros R a' ρ' B' X Hp. unfold pue in Hp.
    inversion Hp; subst.
    exists a, ρ, B, inR, outR. refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    + assumption.
    + assumption.
    + assumption.
    + intros f f'. rewrite (H7 f f'). unfold s2_Csig, s2_F. split.
      * intros (x & x' & y & y' & b & b' & P & P' & Q & Q' & Hin & E & E' & O).
        exists x, x', y, y'. refine (conj P (conj P' (conj Q (conj Q' (conj Hin _))))). exists b, b'. exact (conj E (conj E' O)).
      * intros (x & x' & y & y' & P & P' & Q & Q' & Hin & b & b' & E & E' & O).
        exists x, x', y, y', b, b'. exact (conj P (conj P' (conj Q (conj Q' (conj Hin (conj E (conj E' O))))))).
Qed.

(** ** Characterisations of the binders in the form used by the generic lemma *)

Lemma s2_pi_char : forall R inR outR ρ B ρ' B',
  (forall f f', R f f' <-> forall c c', inR c c' ->
       exists r r' b b', {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                         {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ outR b b' r r') ->
  rel_iff R (s2_Cpi inR (s2_F ρ B ρ' B' outR)).
Proof.
  intros * H f f'. rewrite (H f f'). unfold s2_Cpi, s2_F. split; intros HH c c' Hin.
  - destruct (HH c c' Hin) as (r & r' & b & b' & A & A' & E & E' & O).
    exists r, r'. refine (conj A (conj A' _)). exists b, b'. exact (conj E (conj E' O)).
  - destruct (HH c c' Hin) as (r & r' & A & A' & b & b' & E & E' & O).
    exists r, r', b, b'. exact (conj A (conj A' (conj E (conj E' O)))).
Qed.

Lemma s2_sigma_char : forall R inR outR ρ B ρ' B',
  (forall p p', R p p' <->
       exists x x' y y' b b', {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
                              inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ outR b b' y y') ->
  rel_iff R (s2_Csig inR (s2_F ρ B ρ' B' outR)).
Proof.
  intros * H f f'. rewrite (H f f'). unfold s2_Csig, s2_F. split.
  - intros (x & x' & y & y' & b & b' & P & P' & Q & Q' & Hin & E & E' & O).
    exists x, x', y, y'. refine (conj P (conj P' (conj Q (conj Q' (conj Hin _))))). exists b, b'.
    exact (conj E (conj E' O)).
  - intros (x & x' & y & y' & P & P' & Q & Q' & Hin & b & b' & E & E' & O).
    exists x, x', y, y', b, b'. exact (conj P (conj P' (conj Q (conj Q' (conj Hin (conj E (conj E' O))))))).
Qed.

(** ** Universes, nat, neutrals, equality *)

Definition s2_main_at (i : nat) : Prop :=
  forall R a a', pue i R a a' -> s2_inv i R a a'.

Lemma s2_per_univ_sym : forall j, s2_main_at j -> forall a b, per_univ j a b -> per_univ j b a.
Proof.
  intros j IH a b (R & H). exists R. eapply s2_inv_swap. apply IH; exact H.
Qed.

Lemma s2_per_univ_trans : forall j, s2_main_at j ->
  forall a b c, per_univ j a b -> per_univ j b c -> per_univ j a c.
Proof.
  intros j IH a b c (R0 & H0) (R1 & H1).
  assert (H0' : pue j R0 b a) by (eapply s2_inv_swap; apply IH; exact H0).
  destruct (s2_inv_U1 _ _ _ _ (IH _ _ _ H1) _ _ H0') as (_ & Hca).
  apply s2_per_univ_sym; [exact IH|]. exists R1. exact Hca.
Qed.

Lemma s2_univ_case : forall i R j,
  (forall m, m < i -> s2_main_at m) -> j < i -> rel_iff R (Univ i j) ->
  s2_inv i R (d_univ j) (d_univ j).
Proof.
  intros i R j IH Hj HR.
  assert (Hu : rel_iff R (per_univ j)).
  { eapply s2_iff_trans; [exact HR|]. apply s2_Univ_per_univ; auto. }
  assert (Hpue : pue i R (d_univ j) (d_univ j)).
  { unfold pue. apply pue_univ; auto. }
  refine (conj Hpue (conj _ (conj _ (conj Hpue (conj _ _))))).
  - intros m n H. apply (proj2 (Hu _ _)). apply s2_per_univ_sym; [apply IH; auto|].
    apply (proj1 (Hu _ _)); auto.
  - intros m n o H1 H2. apply (proj2 (Hu _ _)). eapply s2_per_univ_trans; [apply IH; auto| |].
    + apply (proj1 (Hu _ _)); exact H1.
    + apply (proj1 (Hu _ _)); exact H2.
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split; [|exact Hpue].
    eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split; [|exact Hpue].
    eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
Qed.

Lemma s2_nat_case : forall i R, rel_iff R per_nat -> s2_inv i R d_nat d_nat.
Proof.
  intros i R HR.
  assert (Hpue : pue i R d_nat d_nat) by (unfold pue; apply pue_nat; auto).
  refine (conj Hpue (conj _ (conj _ (conj Hpue (conj _ _))))).
  - intros m n H. apply (proj2 (HR _ _)). apply per_nat_sym. apply (proj1 (HR _ _)); auto.
  - intros m n o H1 H2. apply (proj2 (HR _ _)). eapply per_nat_trans; apply (proj1 (HR _ _)); eauto.
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split; [|exact Hpue].
    eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split; [|exact Hpue].
    eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
Qed.

Lemma s2_per_ne_sym : forall m n, per_ne m n -> per_ne n m.
Proof. intros m n H. inversion H; subst. constructor. apply per_bot_sym; auto. Qed.

Lemma s2_per_ne_trans : forall m n o, per_ne m n -> per_ne n o -> per_ne m o.
Proof.
  intros m n o H1 H2. inversion H1; subst. inversion H2; subst.
  constructor. eapply per_bot_trans; eauto.
Qed.

Lemma s2_neut_case : forall i R a a' e e', per_bot e e' -> rel_iff R per_ne ->
  s2_inv i R (d_neut a e) (d_neut a' e').
Proof.
  intros i R a a' e e' Hb HR.
  assert (Hpue : pue i R (d_neut a e) (d_neut a' e')) by (unfold pue; eapply pue_neut; eauto).
  refine (conj Hpue (conj _ (conj _ (conj _ (conj _ _))))).
  - intros m n H. apply (proj2 (HR _ _)). apply s2_per_ne_sym. apply (proj1 (HR _ _)); auto.
  - intros m n o H1 H2. apply (proj2 (HR _ _)). eapply s2_per_ne_trans; apply (proj1 (HR _ _)); eauto.
  - unfold pue. eapply pue_neut; [apply per_bot_sym; exact Hb|exact HR].
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split.
    + eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
    + unfold pue. eapply pue_neut; [|exact HR].
      eapply per_bot_trans; [apply per_bot_sym; exact Hb|assumption].
  - intros R' X Hp. unfold pue in Hp. inversion Hp; subst.
    split.
    + eapply s2_iff_trans; [exact HR|]. apply s2_iff_sym; assumption.
    + unfold pue. eapply pue_neut; [|exact HR].
      eapply per_bot_trans with (m' := e'); [assumption|apply per_bot_sym; exact Hb].
Qed.

(** equality types *)

Lemma s2_per_eq_sym : forall inR m1 m2,
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  forall x y, per_eq inR m1 m2 x y -> per_eq inR m1 m2 y x.
Proof.
  intros inR m1 m2 Hs Ht x y H. inversion H; subst.
  - apply per_eq_refl.
    + apply Hs; exact H0.
    + eapply Ht; [exact H1|exact H0].
    + eapply Ht; [exact H2|exact H0].
  - apply per_eq_neut. apply per_bot_sym; auto.
Qed.

Lemma s2_per_eq_trans : forall inR m1 m2,
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  forall x y z, per_eq inR m1 m2 x y -> per_eq inR m1 m2 y z -> per_eq inR m1 m2 x z.
Proof.
  intros inR m1 m2 Hs Ht x y z H H'. inversion H; subst; inversion H'; subst.
  - apply per_eq_refl; auto. eapply Ht; eauto.
  - apply per_eq_neut. eapply per_bot_trans; eauto.
Qed.

Lemma s2_per_eq_cong : forall inR m1 m2 m1' m2',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  inR m1 m1' -> inR m2 m2' ->
  forall x y, per_eq inR m1 m2 x y -> per_eq inR m1' m2' x y.
Proof.
  intros inR m1 m2 m1' m2' Hs Ht H1 H2 x y H. inversion H; subst.
  - apply per_eq_refl; auto.
    + eapply Ht; [apply Hs; exact H1|]. auto.
    + eapply Ht; [apply Hs; exact H2|]. auto.
  - apply per_eq_neut; auto.
Qed.

Lemma s2_per_eq_iff : forall inR inR2 m1 m2, rel_iff inR inR2 ->
  rel_iff (per_eq inR m1 m2) (per_eq inR2 m1 m2).
Proof.
  intros inR inR2 m1 m2 Hi x y. split; intros H; inversion H; subst.
  - apply per_eq_refl; apply (proj1 (Hi _ _)); auto.
  - apply per_eq_neut; auto.
  - apply per_eq_refl; apply (proj2 (Hi _ _)); auto.
  - apply per_eq_neut; auto.
Qed.

Lemma s2_per_eq_iff' : forall inR m1 m2 m1' m2',
  (forall m n, inR m n -> inR n m) -> (forall m n o, inR m n -> inR n o -> inR m o) ->
  inR m1 m1' -> inR m2 m2' ->
  rel_iff (per_eq inR m1 m2) (per_eq inR m1' m2').
Proof.
  intros inR m1 m2 m1' m2' Hs Ht H1 H2 x y. split; intros H.
  - eapply s2_per_eq_cong; eauto.
  - eapply s2_per_eq_cong with (m1 := m1') (m2 := m2'); eauto.
Qed.

Lemma s2_eq_invl : forall i R a m1 m2 X, pue i R (d_eq a m1 m2) X ->
  exists a2 m1' m2' inR, X = d_eq a2 m1' m2' /\ pue i inR a a2 /\ inR m1 m1' /\ inR m2 m2' /\
    rel_iff R (per_eq inR m1 m2).
Proof.
  intros * Hp. unfold pue in Hp. inversion Hp; subst.
  eexists _, _, _, _. refine (conj eq_refl (conj _ (conj _ (conj _ _)))); eassumption.
Qed.

Lemma s2_eq_invr : forall i R a' m1' m2' X, pue i R X (d_eq a' m1' m2') ->
  exists a2 m1 m2 inR, X = d_eq a2 m1 m2 /\ pue i inR a2 a' /\ inR m1 m1' /\ inR m2 m2' /\
    rel_iff R (per_eq inR m1 m2).
Proof.
  intros * Hp. unfold pue in Hp. inversion Hp; subst.
  eexists _, _, _, _. refine (conj eq_refl (conj _ (conj _ (conj _ _)))); eassumption.
Qed.

Lemma s2_eq_case : forall i R a a' m1 m2 m1' m2' inR,
  s2_inv i inR a a' -> inR m1 m1' -> inR m2 m2' -> rel_iff R (per_eq inR m1 m2) ->
  s2_inv i R (d_eq a m1 m2) (d_eq a' m1' m2').
Proof.
  intros i R a a' m1 m2 m1' m2' inR Hinv H1 H2 HR.
  assert (Hs : forall m n, inR m n -> inR n m) by (eapply s2_inv_sym; eauto).
  assert (Ht : forall m n o, inR m n -> inR n o -> inR m o) by (eapply s2_inv_trans; eauto).
  assert (Hpue : pue i R (d_eq a m1 m2) (d_eq a' m1' m2')).
  { unfold pue. eapply pue_eq with (inR := inR); [apply s2_inv_pue; exact Hinv|exact H1|exact H2|exact HR]. }
  refine (conj Hpue (conj _ (conj _ (conj _ (conj _ _))))).
  - intros m n H. apply (proj2 (HR _ _)). eapply s2_per_eq_sym; auto. apply (proj1 (HR _ _)); auto.
  - intros m n o H H'. apply (proj2 (HR _ _)). eapply s2_per_eq_trans; auto; apply (proj1 (HR _ _)); eauto.
  - unfold pue. eapply pue_eq with (inR := inR); [eapply s2_inv_swap; exact Hinv|apply Hs; exact H1|apply Hs; exact H2|].
    eapply s2_iff_trans; [exact HR|]. apply s2_per_eq_iff'; auto.
  - intros R' X Hp. destruct (s2_eq_invl _ _ _ _ _ _ Hp) as (a2 & m1'' & m2'' & inR2 & -> & Hp1 & H1' & H2' & HR').
    destruct (s2_inv_U1 _ _ _ _ Hinv _ _ Hp1) as (Hiff & Hp2).
    assert (H1'' : inR m1 m1'') by (apply (proj2 (Hiff _ _)); auto).
    assert (H2'' : inR m2 m2'') by (apply (proj2 (Hiff _ _)); auto).
    split.
    + eapply s2_iff_trans; [exact HR|].
      eapply s2_iff_trans; [apply s2_per_eq_iff; exact Hiff|].
      apply s2_iff_sym; exact HR'.
    + unfold pue. eapply pue_eq with (inR := inR); [exact Hp2| | |].
      * eapply Ht; [apply Hs; exact H1|exact H1''].
      * eapply Ht; [apply Hs; exact H2|exact H2''].
      * eapply s2_iff_trans; [exact HR|]. apply s2_per_eq_iff'; auto.
  - intros R' X Hp. destruct (s2_eq_invr _ _ _ _ _ _ Hp) as (a2 & m1'' & m2'' & inR2 & -> & Hp1 & H1' & H2' & HR').
    destruct (s2_inv_U2 _ _ _ _ Hinv _ _ Hp1) as (Hiff & Hp2).
    assert (H1'' : inR m1'' m1') by (apply (proj2 (Hiff _ _)); auto).
    assert (H2'' : inR m2'' m2') by (apply (proj2 (Hiff _ _)); auto).
    assert (G1 : inR m1'' m1) by (eapply Ht; [exact H1''|apply Hs; exact H1]).
    assert (G2 : inR m2'' m2) by (eapply Ht; [exact H2''|apply Hs; exact H2]).
    split.
    + eapply s2_iff_trans; [exact HR|].
      eapply s2_iff_trans; [apply s2_per_eq_iff'; [exact Hs|exact Ht|apply Hs; exact G1|apply Hs; exact G2]|].
      eapply s2_iff_trans; [apply s2_per_eq_iff; exact Hiff|].
      apply s2_iff_sym; exact HR'.
    + unfold pue. eapply pue_eq with (inR := inR); [exact Hp2|exact G1|exact G2|].
      eapply s2_iff_trans; [exact HR|]. apply s2_per_eq_iff'; auto.
Qed.

(** ** The main theorem *)

Theorem s2_main : forall i, s2_main_at i.
Proof.
  intros i. induction i as [i IH] using lt_wf_ind.
  intros R a a' H. unfold pue in H.
  induction H as [j R Hj HR | R HR | R a a' e e' Hb HR | R a a' B B' ρ ρ' inR outR H1 IH1 H2 H3 IH3 H4 | R a a' B B' ρ ρ' inR outR H1 IH1 H2 H3 IH3 H4 | R a a' m1 m2 m1' m2' inR H1 IH1 H2 H3 HR].
  - eapply s2_univ_case; eauto.
  - apply s2_nat_case; auto.
  - apply s2_neut_case; auto.
  - eapply s2_binder; [exact (s2_pi_ok i)| exact IH1| exact H2| exact IH3|].
    apply s2_pi_char; assumption.
  - eapply s2_binder; [exact (s2_sigma_ok i)| exact IH1| exact H2| exact IH3|].
    apply s2_sigma_char; assumption.
  - eapply s2_eq_case; eauto.
Qed.

(** ** The exported lemmas *)

Lemma pue_R_sym : forall i R a a' m n, pue i R a a' -> R m n -> R n m.
Proof. intros i R a a' m n H. eapply s2_inv_sym. apply s2_main. exact H. Qed.

Lemma pue_R_trans : forall i R a a' m n o, pue i R a a' -> R m n -> R n o -> R m o.
Proof. intros i R a a' m n o H. eapply s2_inv_trans. apply s2_main. exact H. Qed.

Lemma pue_sym : forall i R a a', pue i R a a' -> pue i R a' a.
Proof. intros i R a a' H. eapply s2_inv_swap. apply s2_main. exact H. Qed.

Lemma pue_left_irrel : forall i R R' a a' a'', pue i R a a' -> pue i R' a a'' -> rel_iff R R' /\ pue i R a' a''.
Proof. intros i R R' a a' a'' H H'. eapply s2_inv_U1; [apply s2_main; exact H|exact H']. Qed.

Lemma pue_right_irrel : forall i R R' a a' a'', pue i R a a'' -> pue i R' a' a'' -> rel_iff R R' /\ pue i R a a'.
Proof.
  intros i R R' a a' a'' H H'.
  destruct (s2_inv_U2 _ _ _ _ (s2_main _ _ _ _ H) _ _ H') as (Hiff & Hp).
  split; [exact Hiff|]. apply pue_sym; exact Hp.
Qed.

Lemma pue_trans : forall i R R' a a' a'', pue i R a a' -> pue i R' a' a'' -> pue i R a a'' /\ rel_iff R R'.
Proof.
  intros i R R' a a' a'' H H'.
  destruct (pue_left_irrel i R R' a' a a'' (pue_sym _ _ _ _ H) H') as (Hiff & Hp).
  split; auto.
Qed.

Lemma pue_refl_l : forall i R a a', pue i R a a' -> pue i R a a.
Proof. intros i R a a' H. destruct (pue_trans i R R a a' a H (pue_sym _ _ _ _ H)); auto. Qed.

Lemma pue_refl_r : forall i R a a', pue i R a a' -> pue i R a' a'.
Proof. intros i R a a' H. destruct (pue_trans i R R a' a a' (pue_sym _ _ _ _ H) H); auto. Qed.

Lemma pue_cumu : forall i j R a a', i <= j -> pue i R a a' -> pue j R a a'.
Proof.
  intros i j R a a' Hij H. unfold pue in *.
  induction H as [k R Hk HR | R HR | R a a' e e' Hb HR
                 | R a a' B B' ρ ρ' inR outR H1 IH1 H2 H3 IH3 H4
                 | R a a' B B' ρ ρ' inR outR H1 IH1 H2 H3 IH3 H4
                 | R a a' m1 m2 m1' m2' inR H1 IH1 H2 H3 HR].
  - apply pue_univ; [lia|].
    eapply s2_iff_trans; [exact HR|].
    eapply s2_iff_trans; [apply s2_Univ_per_univ; exact Hk|].
    apply s2_iff_sym. apply s2_Univ_per_univ. lia.
  - apply pue_nat; auto.
  - eapply pue_neut; eauto.
  - eapply pue_pi with (inR := inR) (outR := outR); eauto.
  - eapply pue_sigma with (inR := inR) (outR := outR); eauto.
  - eapply pue_eq with (inR := inR); eauto.
Qed.



(** ** Easy part: universes, nat, neutrals, eq *)

Lemma s3_Univ_per_univ : forall i j a b, j < i -> (Univ i j a b <-> per_univ j a b).
Proof.
  induction i as [|i IH]; intros j a b Hlt; [lia|].
  simpl. destruct (Nat.eq_dec j i) as [->|Hne].
  - unfold per_univ, pue. tauto.
  - rewrite IH by lia. tauto.
Qed.

Lemma per_univ_cumu : forall i j a a', i <= j -> per_univ i a a' -> per_univ j a a'.
Proof.
  intros i j a a' Hle (R & H). exists R. eapply pue_cumu; eauto.
Qed.

Lemma pue_univ_intro : forall i j, j < i -> pue i (per_univ j) (d_univ j) (d_univ j).
Proof.
  intros i j Hlt. unfold pue. apply pue_univ; [exact Hlt|].
  intros a b. symmetry. apply s3_Univ_per_univ. exact Hlt.
Qed.

Lemma pue_univ_inv : forall i R j x, pue i R (d_univ j) x -> x = d_univ j /\ j < i /\ rel_iff R (per_univ j).
Proof.
  intros i R j x H. unfold pue in H. inversion H; subst.
  split; [reflexivity|]. split; [assumption|].
  intros x0 y0. match goal with [ Hr : rel_iff R (Univ i j) |- _ ] => rewrite (Hr x0 y0) end. apply s3_Univ_per_univ. assumption.
Qed.

Lemma pue_nat_intro : forall i, pue i per_nat d_nat d_nat.
Proof.
  intros i. unfold pue. apply pue_nat. intros x0 y0. tauto.
Qed.

Lemma pue_nat_inv : forall i R x, pue i R d_nat x -> x = d_nat /\ rel_iff R per_nat.
Proof.
  intros i R x H. unfold pue in H. inversion H; subst. auto.
Qed.

Lemma pue_neut_intro : forall i a a' e e', per_bot e e' -> pue i per_ne (d_neut a e) (d_neut a' e').
Proof.
  intros i a a' e e' H. unfold pue. apply pue_neut; auto. intros x y. tauto.
Qed.

Lemma pue_neut_inv : forall i R a e x, pue i R (d_neut a e) x ->
  exists a' e', x = d_neut a' e' /\ per_bot e e' /\ rel_iff R per_ne.
Proof.
  intros i R a e x H. unfold pue in H. inversion H; subst.
  eexists _, _. eauto.
Qed.

Lemma pue_eq_intro : forall i a a' m1 m2 m1' m2' inR,
  pue i inR a a' -> inR m1 m1' -> inR m2 m2' ->
  exists R, pue i R (d_eq a m1 m2) (d_eq a' m1' m2') /\ rel_iff R (per_eq inR m1 m2).
Proof.
  intros i a a' m1 m2 m1' m2' inR H H1 H2.
  exists (per_eq inR m1 m2). split.
  - unfold pue in *. eapply pue_eq; eauto. intros x y. tauto.
  - intros x y. tauto.
Qed.

Lemma pue_eq_inv : forall i R a m1 m2 x, pue i R (d_eq a m1 m2) x ->
  exists a' m1' m2' inR, x = d_eq a' m1' m2' /\ pue i inR a a' /\ inR m1 m1' /\ inR m2 m2' /\ rel_iff R (per_eq inR m1 m2).
Proof.
  intros i R a m1 m2 x H. unfold pue in H. inversion H; subst.
  eexists _, _, _, _. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. assumption.
Qed.

(** ** Pi *)

Lemma pue_pi_inv : forall i R a B ρ x, pue i R (d_pi a ρ B) x ->
  exists a' B' ρ' inR, x = d_pi a' ρ' B' /\
    pue i inR a a' /\
    (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') /\
    (forall f f', R f f' <-> forall c c', inR c c' ->
       exists r r' b b' R0, {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                            {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b' /\ R0 r r').
Proof.
  intros i R a B ρ x H. unfold pue in H. inversion H; subst.
  match goal with
  | [ H1 : pue_core _ _ ?inR _ _, H2 : forall c c', inR c c' -> exists b b', _,
      H3 : forall c c' b b', inR c c' -> _ -> _ -> pue_core _ _ (?outR b b') b b',
      H4 : forall f f', _ <-> _ |- _ ] => rename H1 into Hin; rename H2 into Hev; rename H3 into Hout; rename H4 into HR; set (inR0 := inR) in *
  end.
  eexists _, _, _, inR0. split; [reflexivity|]. split; [exact Hin|]. split.
  - intros c c' Hc. destruct (Hev c c' Hc) as (b & b' & Hb & Hb'). 
    exists b, b', (outR b b'). repeat split; try assumption. eapply Hout; eassumption.
  - intros f f'. rewrite HR. split.
    + intros Hf c c' Hc. destruct (Hf c c' Hc) as (r & r' & b & b' & Hr & Hr' & Hb & Hb' & HO).
      exists r, r', b, b', (outR b b'). repeat split; try assumption. eapply Hout; eassumption.
    + intros Hf c c' Hc. destruct (Hf c c' Hc) as (r & r' & b & b' & R0 & Hr & Hr' & Hb & Hb' & HP & HO).
      exists r, r', b, b'. repeat split; eauto.
      pose proof (Hout _ _ _ _ Hc Hb Hb') as HP'.
      destruct (pue_left_irrel _ _ _ _ _ _ HP' HP) as [Hiff _].
      apply Hiff. exact HO.
Qed.

Definition s3_out (i : nat) (b b' : domain) : rel :=
  fun r r' => exists R0, pue i R0 b b' /\ R0 r r'.

Lemma s3_out_iff : forall i R0 b b', pue i R0 b b' -> rel_iff (s3_out i b b') R0.
Proof.
  intros i R0 b b' H r r'. split.
  - intros (R1 & H1 & H2). destruct (pue_left_irrel _ _ _ _ _ _ H1 H) as [Hi _]. apply Hi. exact H2.
  - intros H2. exists R0. split; assumption.
Qed.

Lemma s3_out_pue : forall i R0 b b', pue i R0 b b' -> pue i (s3_out i b b') b b'.
Proof.
  intros i R0 b b' H. eapply pue_iff; [exact H|].
  intros r r'. symmetry. apply s3_out_iff. exact H.
Qed.

(** Given the family hypothesis, the codomain derivations for any evaluations. *)
Lemma s3_family_out : forall i inR B B' ρ ρ',
  (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') ->
  forall c c' b b', inR c c' -> {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} -> pue i (s3_out i b b') b b'.
Proof.
  intros i inR B B' ρ ρ' H c c' b b' Hc Hb Hb'.
  destruct (H c c' Hc) as (b0 & b0' & R0 & Hb0 & Hb0' & HP).
  pose proof (eval_exp_det _ _ _ _ Hb Hb0) as ->.
  pose proof (eval_exp_det _ _ _ _ Hb' Hb0') as ->.
  exact (s3_out_pue _ _ _ _ HP).
Qed.

Definition s3_Rpi (i : nat) (inR : rel) (B B' : typ) (ρ ρ' : env) : rel := fun f f' => forall c c', inR c c' ->
       exists r r' b b' R0, {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                            {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b' /\ R0 r r'.

Lemma pue_pi_intro : forall i a a' B B' ρ ρ' inR,
  pue i inR a a' ->
  (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') ->
  exists R, pue i R (d_pi a ρ B) (d_pi a' ρ' B') /\
    (forall f f', R f f' <-> forall c c', inR c c' ->
       exists r r' b b' R0, {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                            {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b' /\ R0 r r').
Proof.
  intros i a a' B B' ρ ρ' inR Hin Hfam.
  exists (s3_Rpi i inR B B' ρ ρ'). split; [|intros f f'; reflexivity].
  unfold pue in *. eapply pue_pi with (inR := inR) (outR := s3_out i); eauto.
  - intros c c' Hc. destruct (Hfam c c' Hc) as (b & b' & R0 & Hb & Hb' & _). eauto.
  - intros c c' b b' Hc Hb Hb'. exact (s3_family_out _ _ _ _ _ _ Hfam _ _ _ _ Hc Hb Hb').
  - intros f f'. split.
    + intros Hf c c' Hc. destruct (Hf c c' Hc) as (r & r' & b & b' & R0 & Hr & Hr' & Hb & Hb' & HP & HR).
      exists r, r', b, b'. repeat split; auto. exists R0. split; assumption.
    + intros Hf c c' Hc. destruct (Hf c c' Hc) as (r & r' & b & b' & Hr & Hr' & Hb & Hb' & (R0 & HP & HR)).
      exists r, r', b, b', R0. repeat split; auto.
Qed.

(** ** Sigma *)

Lemma pue_sigma_inv : forall i R a B ρ x, pue i R (d_sigma a ρ B) x ->
  exists a' B' ρ' inR, x = d_sigma a' ρ' B' /\
    pue i inR a a' /\
    (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') /\
    (forall p p', R p p' <-> exists x x' y y' b b' R0,
       {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
       inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ pue i R0 b b' /\ R0 y y').
Proof.
  intros i R a B ρ x H. unfold pue in H. inversion H; subst.
  match goal with
  | [ H1 : pue_core _ _ ?inR _ _, H2 : forall c c', inR c c' -> exists b b', _,
      H3 : forall c c' b b', inR c c' -> _ -> _ -> pue_core _ _ (?outR b b') b b',
      H4 : forall f f', _ <-> _ |- _ ] => rename H1 into Hin; rename H2 into Hev; rename H3 into Hout; rename H4 into HR; set (inR0 := inR) in *
  end.
  eexists _, _, _, inR0. split; [reflexivity|]. split; [exact Hin|]. split.
  - intros c c' Hc. destruct (Hev c c' Hc) as (b & b' & Hb & Hb'). 
    exists b, b', (outR b b'). repeat split; try assumption. eapply Hout; eassumption.
  - intros f f'. rewrite HR. split.
    + intros (x & x' & y & y' & b & b' & Hx & Hx' & Hy & Hy' & Hin' & Hb & Hb' & HO).
      exists x, x', y, y', b, b', (outR b b'). repeat split; try assumption. eapply Hout; eassumption.
    + intros (x & x' & y & y' & b & b' & R0 & Hx & Hx' & Hy & Hy' & Hin' & Hb & Hb' & HP & HO).
      exists x, x', y, y', b, b'. repeat split; try assumption.
      pose proof (Hout _ _ _ _ Hin' Hb Hb') as HP'.
      destruct (pue_left_irrel _ _ _ _ _ _ HP' HP) as [Hiff _].
      apply Hiff. exact HO.
Qed.

Definition s3_Rsigma (i : nat) (inR : rel) (B B' : typ) (ρ ρ' : env) : rel := fun p p' => exists x x' y y' b b' R0,
       {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
       inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ pue i R0 b b' /\ R0 y y'.

Lemma pue_sigma_intro : forall i a a' B B' ρ ρ' inR,
  pue i inR a a' ->
  (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') ->
  exists R, pue i R (d_sigma a ρ B) (d_sigma a' ρ' B') /\
    (forall p p', R p p' <-> exists x x' y y' b b' R0,
       {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
       inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ pue i R0 b b' /\ R0 y y').
Proof.
  intros i a a' B B' ρ ρ' inR Hin Hfam.
  exists (s3_Rsigma i inR B B' ρ ρ'). split; [|intros f f'; reflexivity].
  unfold pue in *. eapply pue_sigma with (inR := inR) (outR := s3_out i); eauto.
  - intros c c' Hc. destruct (Hfam c c' Hc) as (b & b' & R0 & Hb & Hb' & _). eauto.
  - intros c c' b b' Hc Hb Hb'. exact (s3_family_out _ _ _ _ _ _ Hfam _ _ _ _ Hc Hb Hb').
  - intros p p'. split.
    + intros (x & x' & y & y' & b & b' & R0 & Hx & Hx' & Hy & Hy' & Hin' & Hb & Hb' & HP & HR).
      exists x, x', y, y', b, b'. repeat split; auto. exists R0. split; assumption.
    + intros (x & x' & y & y' & b & b' & Hx & Hx' & Hy & Hy' & Hin' & Hb & Hb' & (R0 & HP & HR)).
      exists x, x', y, y', b, b', R0. repeat split; auto.
Qed.

(** ** Realizability *)

Definition s3_real (i : nat) (R : rel) (a a' : domain) : Prop :=
  per_top_typ a a' /\
  (forall e e', per_bot e e' -> R (d_neut a e) (d_neut a' e')) /\
  (forall m m', R m m' -> per_top (d_dom a m) (d_dom a' m')).

Lemma s3_real_nat_top : forall m m', per_nat m m' -> per_top (d_dom d_nat m) (d_dom d_nat m').
Proof.
  intros m m' H. induction H; intros s.
  - exists nf_zero. split; constructor.
  - destruct (IHper_nat s) as (W & H1 & H2). exists (nf_succ W). split; constructor; assumption.
  - destruct (H s) as (L & H1 & H2). exists (nf_neut L). split; constructor; assumption.
Qed.

Lemma s3_real_core : forall i, (forall j, j < i -> forall R a a', pue j R a a' -> s3_real j R a a') ->
  forall R a a', pue i R a a' -> s3_real i R a a'.
Proof.
  intros i IHi R a a' H. unfold pue in H.
  induction H as
    [ j R Hj HR
    | R HR
    | R a a' e e' Hbot HR
    | R a a' B B' ρ ρ' inR outR Hin IHin Hev Hout IHout HR
    | R a a' B B' ρ ρ' inR outR Hin IHin Hev Hout IHout HR
    | R a a' m1 m2 m1' m2' inR Hin IHin H1 H2 HR ];
    unfold s3_real in *.
  - (* univ *)
    assert (Hj' : forall x y, R x y <-> per_univ j x y).
    { intros x y. rewrite (HR x y). apply s3_Univ_per_univ. exact Hj. }
    repeat split.
    + intros s. exists (nf_typ j). split; constructor.
    + intros e e' Hbot. apply Hj'. exists per_ne. apply pue_neut_intro. exact Hbot.
    + intros m m' Hm. generalize (proj1 (Hj' _ _) Hm); clear Hm; intro Hm.
      destruct Hm as (R0 & HP).
      destruct (IHi j Hj _ _ _ HP) as (Hty & _ & _).
      intros s. destruct (Hty s) as (A & HA & HA').
      exists A. split; constructor; assumption.
  - (* nat *)
    repeat split.
    + intros s. exists nf_nat. split; constructor.
    + intros e e' Hbot. apply HR. constructor. exact Hbot.
    + intros m m' Hm. generalize (proj1 (HR _ _) Hm); clear Hm; intro Hm. apply s3_real_nat_top. exact Hm.
  - (* neut *)
    repeat split.
    + intros s. destruct (Hbot s) as (L & H1 & H2). exists (nf_neut L). split; constructor; assumption.
    + intros x y Hxy. apply HR. constructor. exact Hxy.
    + intros m m' Hm. generalize (proj1 (HR _ _) Hm); clear Hm; intro Hm. destruct Hm as [a1 b1 m1 m1' Hm].
      intros s. destruct (Hm s) as (L & H1 & H2). exists (nf_neut L). split; constructor; assumption.
  - (* pi *)
    destruct IHin as (Hin_t & Hin_b & Hin_top).
    assert (Hvar : forall s, inR (d_neut a (d_var s)) (d_neut a' (d_var s))).
    { intros s. apply Hin_b. apply per_bot_var. }
    repeat split.
    + intros s. destruct (Hin_t s) as (A & HA & HA').
      destruct (Hev _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHout _ _ _ _ (Hvar s) Hb Hb') as (Hout_t & _ & _).
      destruct (Hout_t (S s)) as (B1 & HB & HB').
      exists (nf_pi A B1). split; econstructor; eauto.
    + intros e e' Hbot. apply HR. intros c c' Hc.
      destruct (Hev _ _ Hc) as (b & b' & Hb & Hb').
      destruct (IHout _ _ _ _ Hc Hb Hb') as (_ & Hout_b & _).
      exists (d_neut b (d_app e (d_dom a c))), (d_neut b' (d_app e' (d_dom a' c'))), b, b'. repeat split.
      * constructor. exact Hb.
      * constructor. exact Hb'.
      * exact Hb.
      * exact Hb'.
      * apply Hout_b. apply per_bot_app; [exact Hbot|]. apply Hin_top. exact Hc.
    + intros f f' Hf s. generalize (proj1 (HR _ _) Hf); clear Hf; intro Hf.
      destruct (Hin_t s) as (A & HA & HA').
      destruct (Hf _ _ (Hvar s)) as (r & r' & b & b' & Hr & Hr' & Hb & Hb' & HO).
      destruct (IHout _ _ _ _ (Hvar s) Hb Hb') as (_ & _ & Hout_top).
      destruct (Hout_top _ _ HO (S s)) as (W & HW & HW').
      exists (nf_fn A W). split; econstructor; eauto.
  - (* sigma *)
    destruct IHin as (Hin_t & Hin_b & Hin_top).
    assert (Hvar : forall s, inR (d_neut a (d_var s)) (d_neut a' (d_var s))).
    { intros s. apply Hin_b. apply per_bot_var. }
    repeat split.
    + intros s. destruct (Hin_t s) as (A & HA & HA').
      destruct (Hev _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHout _ _ _ _ (Hvar s) Hb Hb') as (Hout_t & _ & _).
      destruct (Hout_t (S s)) as (B1 & HB & HB').
      exists (nf_sigma A B1). split; econstructor; eauto.
    + intros e e' Hbot. apply HR.
      assert (Hfst : inR (d_neut a (d_fst e)) (d_neut a' (d_fst e'))).
      { apply Hin_b. apply per_bot_fst. exact Hbot. }
      destruct (Hev _ _ Hfst) as (b & b' & Hb & Hb').
      destruct (IHout _ _ _ _ Hfst Hb Hb') as (_ & Hout_b & _).
      exists (d_neut a (d_fst e)), (d_neut a' (d_fst e')), (d_neut b (d_snd e)), (d_neut b' (d_snd e')), b, b'. repeat split.
      * constructor.
      * constructor.
      * constructor. exact Hb.
      * constructor. exact Hb'.
      * exact Hfst.
      * exact Hb.
      * exact Hb'.
      * apply Hout_b. apply per_bot_snd. exact Hbot.
    + intros p p' Hp s. generalize (proj1 (HR _ _) Hp); clear Hp; intro Hp.
      destruct Hp as (x & x' & y & y' & b & b' & Hx & Hx' & Hy & Hy' & Hxx & Hb & Hb' & HO).
      destruct (Hin_t s) as (A & HA & HA').
      destruct (Hev _ _ (Hvar s)) as (bv & bv' & Hbv & Hbv').
      destruct (IHout _ _ _ _ (Hvar s) Hbv Hbv') as (Hout_t & _ & _).
      destruct (Hout_t (S s)) as (B1 & HB & HB').
      destruct (Hin_top _ _ Hxx s) as (M & HM & HM').
      destruct (IHout _ _ _ _ Hxx Hb Hb') as (_ & _ & Hout_top).
      destruct (Hout_top _ _ HO s) as (N & HN & HN').
      exists (nf_pair M A N B1). split; econstructor; eauto.
  - (* eq *)
    destruct IHin as (Hin_t & Hin_b & Hin_top).
    repeat split.
    + intros s. destruct (Hin_t s) as (A & HA & HA').
      destruct (Hin_top _ _ H1 s) as (M1 & HM1 & HM1').
      destruct (Hin_top _ _ H2 s) as (M2 & HM2 & HM2').
      exists (nf_eq A M1 M2). split; constructor; assumption.
    + intros e e' Hbot. apply HR. constructor. exact Hbot.
    + intros m m' Hm. generalize (proj1 (HR _ _) Hm); clear Hm; intro Hm. destruct Hm as [m0 m0' Hm0 Hm1 Hm2 | a1 b1 e e' Hbot].
      * intros s. destruct (Hin_t s) as (A & HA & HA').
        destruct (Hin_top _ _ Hm0 s) as (M & HM & HM').
        exists (nf_refl A M). split; constructor; assumption.
      * intros s. destruct (Hbot s) as (L & HL & HL'). exists (nf_neut L). split; constructor; assumption.
Qed.

Lemma s3_real_all : forall i R a a', pue i R a a' -> s3_real i R a a'.
Proof.
  induction i as [i IH] using lt_wf_ind. intros R a a' H.
  eapply s3_real_core; [|exact H]. intros j Hj. apply IH. exact Hj.
Qed.

Lemma pue_realize_bot : forall i R a a' e e', pue i R a a' -> per_bot e e' -> R (d_neut a e) (d_neut a' e').
Proof.
  intros i R a a' e e' H Hb. destruct (s3_real_all _ _ _ _ H) as (_ & H2 & _). auto.
Qed.

Lemma pue_realize_top : forall i R a a' m m', pue i R a a' -> R m m' -> per_top (d_dom a m) (d_dom a' m').
Proof.
  intros i R a a' m m' H Hm. destruct (s3_real_all _ _ _ _ H) as (_ & _ & H3). auto.
Qed.

Lemma pue_realize_typ : forall i R a a', pue i R a a' -> per_top_typ a a'.
Proof.
  intros i R a a' H. destruct (s3_real_all _ _ _ _ H) as (H1 & _ & _). auto.
Qed.

(** ** S4: semantic contexts *)

Lemma ctx_rel_sym : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ.
Proof.
  induction Γ as [|A Γ IH]; intros ρ ρ' H; [exact I|].
  simpl in H. destruct H as [H1 [i [a [a' [R [Ha [Ha' [Hpue HR]]]]]]]].
  simpl. split; [apply IH; auto|].
  exists i, a', a, R. repeat split; auto using pue_sym.
  eapply pue_R_sym; eauto.
Qed.

Lemma ctx_rel_trans : forall Γ ρ ρ' ρ'', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ'' -> ctx_rel Γ ρ ρ''.
Proof.
  induction Γ as [|A Γ IH]; intros ρ ρ' ρ'' H1 H2; [exact I|].
  simpl in H1, H2.
  destruct H1 as [H1 [i1 [a1 [a1' [R1 [Ha1 [Ha1' [Hp1 HR1]]]]]]]].
  destruct H2 as [H2 [i2 [a2 [a2' [R2 [Ha2 [Ha2' [Hp2 HR2]]]]]]]].
  simpl. split; [eapply IH; eauto|].
  assert (a1' = a2) by (eapply eval_exp_det; eauto). subst a2.
  exists (Nat.max i1 i2), a1, a2', R1.
  assert (Hp1' : pue (Nat.max i1 i2) R1 a1 a1') by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (Hp2' : pue (Nat.max i1 i2) R2 a1' a2') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_trans _ _ _ _ _ _ Hp1' Hp2') as [Hp3 Hiff].
  repeat split; auto.
  eapply pue_R_trans; eauto. apply Hiff. auto.
Qed.

Lemma ctx_rel_refl_l : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ ρ.
Proof. intros. eapply ctx_rel_trans; eauto using ctx_rel_sym. Qed.

Lemma ctx_rel_refl_r : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ'.
Proof. intros. eapply ctx_rel_trans; eauto using ctx_rel_sym. Qed.

Lemma ctx_rel_extend : forall Γ A ρ ρ' c c' i a a' R,
  ctx_rel Γ ρ ρ' ->
  {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A ⟧ ρ' ↘ a' }} -> pue i R a a' -> R c c' ->
  ctx_rel (A :: Γ) d{{{ ρ ↦ c }}} d{{{ ρ' ↦ c' }}}.
Proof.
  intros. simpl. split; [auto|].
  exists i, a, a', R. repeat split; auto.
Qed.

Lemma ctx_rel_extend_inv : forall Γ A ρ ρ',
  ctx_rel (A :: Γ) ρ ρ' ->
  ctx_rel Γ (drop_env ρ) (drop_env ρ') /\
  exists i a a' R, {{ ⟦ A ⟧ ^(drop_env ρ) ↘ a }} /\ {{ ⟦ A ⟧ ^(drop_env ρ') ↘ a' }} /\ pue i R a a' /\ R (ρ 0) (ρ' 0).
Proof. intros. exact H. Qed.

Lemma ctx_rel_ok_extend : forall Γ A, ctx_ok (A :: Γ) -> ctx_ok Γ.
Proof. intros ? ? [? _]. auto. Qed.

Lemma ctx_lookup_sem : forall Γ x A ρ ρ',
  {{ #x : A ∈ Γ }} -> ctx_rel Γ ρ ρ' ->
  exists i R, rel_typ i A ρ A ρ' R /\ R (ρ x) (ρ' x).
Proof.
  intros Γ x A ρ ρ' Hl. revert ρ ρ'.
  induction Hl; intros ρ ρ' Hr; simpl in Hr.
  - destruct Hr as [Hr [i [a [a' [R [Ha [Ha' [Hp HR]]]]]]]].
    exists i, R. split; [|exact HR].
    exists a, a'. repeat split; auto.
    + econstructor; [apply eval_sub_weaken | auto].
    + econstructor; [apply eval_sub_weaken | auto].
  - destruct Hr as [Hr _].
    destruct (IHHl _ _ Hr) as [i [R [[a [a' [Ha [Ha' Hp]]]] HR]]].
    exists i, R. split; [|exact HR].
    exists a, a'. repeat split; auto.
    + econstructor; [apply eval_sub_weaken | auto].
    + econstructor; [apply eval_sub_weaken | auto].
Qed.

Lemma ctx_lookup_sem_uniform : forall Γ x A,
  {{ #x : A ∈ Γ }} -> ctx_ok Γ ->
  exists i, forall ρ ρ', ctx_rel Γ ρ ρ' -> exists R, rel_typ i A ρ A ρ' R /\ R (ρ x) (ρ' x).
Proof.
  intros Γ x A Hl. induction Hl; intros Hok.
  - destruct Hok as [Hok1 [i Hi]]. exists i. intros ρ ρ' Hr. simpl in Hr.
    destruct Hr as [Hr [i' [a [a' [R [Ha [Ha' [Hp HR]]]]]]]].
    destruct (Hi _ _ Hr) as (a1 & a1' & R1 & Ha1 & Ha1' & Hp1).
    assert (a1 = a) by (eapply eval_exp_det; eauto). subst a1.
    assert (a1' = a') by (eapply eval_exp_det; eauto). subst a1'.
    exists R1. split.
    + exists a, a'. repeat split; auto.
      * econstructor; [apply eval_sub_weaken | auto].
      * econstructor; [apply eval_sub_weaken | auto].
    + assert (Hp2 : pue (Nat.max i i') R a a') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
      assert (Hp3 : pue (Nat.max i i') R1 a a') by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
      destruct (pue_left_irrel _ _ _ _ _ _ Hp2 Hp3) as [Hiff _]. apply Hiff. exact HR.
  - destruct Hok as [Hok1 _]. destruct (IHHl Hok1) as [i Hi]. exists i.
    intros ρ ρ' Hr. simpl in Hr. destruct Hr as [Hr _].
    destruct (Hi _ _ Hr) as [R [[a [a' [Ha [Ha' Hp]]]] HR]].
    exists R. split; [|exact HR].
    exists a, a'. repeat split; auto.
    + econstructor; [apply eval_sub_weaken | auto].
    + econstructor; [apply eval_sub_weaken | auto].
Qed.

Lemma sem_typ_inv : forall Γ A A' i,
  {{ Γ ⊨ A ≈ A' : Type@i }} ->
  ctx_ok Γ /\ forall ρ ρ', ctx_rel Γ ρ ρ' -> exists R, rel_typ i A ρ A' ρ' R.
Proof.
  intros Γ A A' i [Hok [k H]]. split; [auto|].
  intros ρ ρ' Hr. destruct (H _ _ Hr) as [R [[u [u' [Hu [Hu' Hpu]]]] [a [a' [Ha [Ha' HR]]]]]].
  inversion Hu; subst. inversion Hu'; subst.
  destruct (pue_univ_inv _ _ _ _ Hpu) as [_ [_ Hiff]].
  apply Hiff in HR. destruct HR as [R0 HR0].
  exists R0, a, a'. repeat split; auto.
Qed.

Lemma sem_typ_intro : forall Γ A A' i,
  ctx_ok Γ ->
  (forall ρ ρ', ctx_rel Γ ρ ρ' -> exists R, rel_typ i A ρ A' ρ' R) ->
  {{ Γ ⊨ A ≈ A' : Type@i }}.
Proof.
  intros Γ A A' i Hok H. split; [auto|]. exists (S i).
  intros ρ ρ' Hr. destruct (H _ _ Hr) as [R0 [a [a' [Ha [Ha' Hp]]]]].
  exists (per_univ i). split.
  - exists (d_univ i), (d_univ i). split; [constructor | split; [constructor | apply pue_univ_intro; lia]].
  - exists a, a'. repeat split; auto. exists R0. auto.
Qed.

(** ** Structural properties of semantic judgments *)

Lemma sem_exp_eq_sym : forall Γ M M' A, {{ Γ ⊨ M ≈ M' : A }} -> {{ Γ ⊨ M' ≈ M : A }}.
Proof.
  intros Γ M M' A [Hok [i H]]. split; [auto|]. exists i.
  intros ρ ρ' Hr. destruct (H ρ' ρ (ctx_rel_sym _ _ _ Hr)) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  exists R. split.
  - exists a', a. repeat split; auto using pue_sym.
  - exists m', m. repeat split; auto. eapply pue_R_sym; eauto.
Qed.

Lemma sem_exp_eq_trans : forall Γ M M' M'' A, {{ Γ ⊨ M ≈ M' : A }} -> {{ Γ ⊨ M' ≈ M'' : A }} -> {{ Γ ⊨ M ≈ M'' : A }}.
Proof.
  intros Γ M M' M'' A [Hok [i1 H1]] [_ [i2 H2]]. split; [auto|].
  set (j := Nat.max i1 i2). exists j.
  intros ρ ρ' Hr.
  destruct (H1 ρ ρ' Hr) as (R1 & (a1 & a1' & Ha1 & Ha1' & Hp1) & (m1 & m1' & Hm1 & Hm1' & HR1)).
  destruct (H2 ρ' ρ' (ctx_rel_refl_r _ _ _ Hr)) as (R2 & (a2 & a2' & Ha2 & Ha2' & Hp2) & (m2 & m2' & Hm2 & Hm2' & HR2)).
  assert (a1' = a2) by (eapply eval_exp_det; eauto). subst a2.
  assert (a2' = a1') by (eapply eval_exp_det; eauto). subst a2'.
  assert (m1' = m2) by (eapply eval_exp_det; eauto). subst m2.
  assert (Hp1' : pue j R1 a1 a1') by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (Hp2' : pue j R2 a1' a1') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_trans _ _ _ _ _ _ Hp1' Hp2') as [_ Hiff].
  exists R1. split.
  - exists a1, a1'. repeat split; auto.
  - exists m1, m2'. repeat split; auto. eapply pue_R_trans; [exact Hp1' | exact HR1 | apply Hiff; auto].
Qed.

Lemma sem_exp_eq_refl_l : forall Γ M M' A, {{ Γ ⊨ M ≈ M' : A }} -> {{ Γ ⊨ M ≈ M : A }}.
Proof. intros. eapply sem_exp_eq_trans; eauto using sem_exp_eq_sym. Qed.

Lemma sem_exp_eq_refl_r : forall Γ M M' A, {{ Γ ⊨ M ≈ M' : A }} -> {{ Γ ⊨ M' ≈ M' : A }}.
Proof. intros. eapply sem_exp_eq_trans; eauto using sem_exp_eq_sym. Qed.

Lemma sem_sub_eq_sym : forall Γ σ σ' Δ, {{ Γ ⊨s σ ≈ σ' : Δ }} -> {{ Γ ⊨s σ' ≈ σ : Δ }}.
Proof.
  intros Γ σ σ' Δ [Hok [Hok' H]]. split; [auto|split; [auto|]].
  intros ρ ρ' Hr. destruct (H ρ' ρ (ctx_rel_sym _ _ _ Hr)) as [a [b [Ha [Hb Hab]]]].
  exists b, a. repeat split; auto using ctx_rel_sym.
Qed.

Lemma sem_sub_eq_trans : forall Γ σ σ' σ'' Δ, {{ Γ ⊨s σ ≈ σ' : Δ }} -> {{ Γ ⊨s σ' ≈ σ'' : Δ }} -> {{ Γ ⊨s σ ≈ σ'' : Δ }}.
Proof.
  intros Γ σ σ' σ'' Δ [Hok [Hok' H1]] [_ [_ H2]]. split; [auto|split; [auto|]].
  intros ρ ρ' Hr.
  destruct (H1 ρ ρ' Hr) as [a1 [b1 [Ha1 [Hb1 Hab1]]]].
  destruct (H2 ρ' ρ' (ctx_rel_refl_r _ _ _ Hr)) as [a2 [b2 [Ha2 [Hb2 Hab2]]]].
  assert (b1 = a2) by (eapply eval_sub_det; eauto). subst a2.
  exists a1, b2. repeat split; auto. eapply ctx_rel_trans; eauto.
Qed.

Lemma sem_sub_eq_refl_l : forall Γ σ σ' Δ, {{ Γ ⊨s σ ≈ σ' : Δ }} -> {{ Γ ⊨s σ ≈ σ : Δ }}.
Proof. intros. eapply sem_sub_eq_trans; eauto using sem_sub_eq_sym. Qed.

Lemma sem_sub_eq_refl_r : forall Γ σ σ' Δ, {{ Γ ⊨s σ ≈ σ' : Δ }} -> {{ Γ ⊨s σ' ≈ σ' : Δ }}.
Proof. intros. eapply sem_sub_eq_trans; eauto using sem_sub_eq_sym. Qed.


(** ** Helpers *)

Lemma r0a_eval_sub_inv : `( {{ ⟦ M[σ] ⟧ ρ ↘ m }} -> exists ρ', {{ ⟦ σ ⟧s ρ ↘ ρ' }} /\ {{ ⟦ M ⟧ ρ' ↘ m }} ).
Proof. intros * H. inversion H; subst. eauto. Qed.

Lemma r0a_eval_extend_inv : `( {{ ⟦ σ ,, M ⟧s ρ ↘ e }} ->
  exists ρσ m, e = d{{{ ρσ ↦ m }}} /\ {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ M ⟧ ρ ↘ m }} ).
Proof. intros * H. inversion H; subst. eauto. Qed.

Lemma r0a_left_iff : forall i j R R' a a1 a2,
  pue i R a a1 -> pue j R' a a2 -> rel_iff R R'.
Proof.
  intros i j R R' a a1 a2 H1 H2.
  assert (H1' : pue (Nat.max i j) R a a1) by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (H2' : pue (Nat.max i j) R' a a2) by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ H1' H2') as [Hiff _]. exact Hiff.
Qed.

Lemma r0a_rel_iff_sym : forall R R', rel_iff R R' -> rel_iff R' R.
Proof. intros R R' H a b. symmetry. apply H. Qed.

(** Judgment for M, M' at env pairs (e1,e2) and (e1,e3): types evaluated at e1 and e3 *)
Lemma r0a_exp_aux : forall Δ M M' A,
  {{ Δ ⊨ M ≈ M' : A }} -> exists i, forall e1 e2 e3, ctx_rel Δ e1 e2 -> ctx_rel Δ e1 e3 ->
  exists R a a3 m m2, {{ ⟦ A ⟧ e1 ↘ a }} /\ {{ ⟦ A ⟧ e3 ↘ a3 }} /\ pue i R a a3 /\
                      {{ ⟦ M ⟧ e1 ↘ m }} /\ {{ ⟦ M' ⟧ e2 ↘ m2 }} /\ R m m2.
Proof.
  intros Δ M M' A [_ [i H]]. exists i. intros e1 e2 e3 H12 H13.
  destruct (H _ _ H12) as (R1 & (a & a2 & Ha & Ha2 & Hp1) & (m & m2 & Hm & Hm2 & HR1)).
  destruct (H _ _ H13) as (R2 & (a' & a3 & Ha' & Ha3 & Hp2) & _).
  assert (a' = a) by (eapply eval_exp_det; eauto). subst a'.
  exists R2, a, a3, m, m2.
  repeat split; auto.
  apply (r0a_left_iff _ _ _ _ _ _ _ Hp1 Hp2). auto.
Qed.

(** ** Rules *)

Lemma sem_wf_ctx_empty : {{ ⊨ ⋅ }}.
Proof. exact I. Qed.

Lemma sem_wf_ctx_extend : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨ A : Type@i }} ->
     {{ ⊨ Γ, A }} ).
Proof.
  intros * Hok HA. destruct (sem_typ_inv _ _ _ _ HA) as [_ H].
  split; [exact Hok|]. exists i. intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (R & a & a' & Ha & Ha' & Hp).
  exists a, a', R. auto.
Qed.

Lemma sem_wf_ctx_sub_empty : {{ ⊨ ⋅ ⊆ ⋅ }}.
Proof. split; [exact I|]. split; [exact I|]. intros; exact I. Qed.

Lemma sem_wf_typ : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨ Type@i : Type@(S i) }} ).
Proof.
  intros * Hok. split; [exact Hok|]. exists (S (S i)). intros ρ ρ' Hr.
  exists (per_univ (S i)). split.
  - exists (d_univ (S i)), (d_univ (S i)).
    split; [constructor|]. split; [constructor|]. apply pue_univ_intro; lia.
  - exists (d_univ i), (d_univ i).
    split; [constructor|]. split; [constructor|].
    exists (per_univ i). apply pue_univ_intro; lia.
Qed.

Lemma sem_wf_vlookup : `( {{ ⊨ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊨ #x : A }} ).
Proof.
  intros * Hok Hl. split; [exact Hok|].
  destruct (ctx_lookup_sem_uniform _ _ _ Hl Hok) as (i & H). exists i. intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (R & Ht & HR).
  exists R. split; [exact Ht|].
  exists (ρ x), (ρ' x). split; [constructor|]. split; [constructor|exact HR].
Qed.

Lemma sem_wf_exp_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ M : A }} ->
     {{ Γ ⊨ M[σ] : A[σ] }} ).
Proof.
  intros * [Hok [Hok' Hs]] [_ [i HM]]. split; [exact Hok|]. exists i. intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrσ).
  destruct (HM _ _ Hrσ) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  exists R. split.
  - exists a, a'. split; [econstructor; eauto|]. split; [econstructor; eauto|exact Hp].
  - exists m, m'. split; [econstructor; eauto|]. split; [econstructor; eauto|exact HR].
Qed.

Lemma sem_wf_sub_id : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨s Id : Γ }} ).
Proof.
  intros * Hok. split; [exact Hok|]. split; [exact Hok|]. intros ρ ρ' Hr.
  exists ρ, ρ'. split; [constructor|]. split; [constructor|exact Hr].
Qed.

Lemma sem_wf_sub_weaken : `( {{ ⊨ Γ, A }} ->
     {{ Γ, A ⊨s Wk : Γ }} ).
Proof.
  intros * Hok. split; [exact Hok|]. split; [apply Hok|]. intros ρ ρ' Hr.
  exists (drop_env ρ), (drop_env ρ'). split; [constructor|]. split; [constructor|].
  exact (proj1 Hr).
Qed.

Lemma sem_wf_sub_compose : `( {{ Γ1 ⊨s σ2 : Γ2 }} ->
     {{ Γ2 ⊨s σ1 : Γ3 }} ->
     {{ Γ1 ⊨s σ1∘σ2 : Γ3 }} ).
Proof.
  intros * [Hok [Hok2 H2]] [_ [Hok3 H1]]. split; [exact Hok|]. split; [exact Hok3|].
  intros ρ ρ' Hr.
  destruct (H2 _ _ Hr) as (a & a' & Ha & Ha' & Hra).
  destruct (H1 _ _ Hra) as (b & b' & Hb & Hb' & Hrb).
  exists b, b'. split; [econstructor; eauto|]. split; [econstructor; eauto|exact Hrb].
Qed.

Lemma sem_wf_sub_eq_extend_cong : `( {{ Γ ⊨s σ ≈ σ' : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : A[σ] }} ->
     {{ Γ ⊨s σ,,M ≈ σ',,M' : Δ, A }} ).
Proof.
  intros * Hσ HA HM.
  destruct Hσ as [Hok [Hokd Hs]].
  split; [exact Hok|]. split; [eapply sem_wf_ctx_extend; eauto|].
  destruct HM as [_ [j HM]].
  destruct (sem_typ_inv _ _ _ _ HA) as [_ HA'].
  intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ' & Hσ1 & Hσ2 & Hrel).
  destruct (HM _ _ Hr) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  destruct (r0a_eval_sub_inv _ _ _ _ Ha) as (e & He & Ha1).
  destruct (r0a_eval_sub_inv _ _ _ _ Ha') as (e' & He' & Ha1').
  assert (e = ρσ) by (eapply eval_sub_det; eauto). subst e.
  destruct (HA' _ _ Hrel) as (R0 & a0 & a0' & Ha0 & Ha0' & Hp0).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  exists d{{{ ρσ ↦ m }}}, d{{{ ρ'σ' ↦ m' }}}.
  split; [constructor; auto|]. split; [constructor; auto|].
  eapply ctx_rel_extend; eauto.
  apply (r0a_left_iff _ _ _ _ _ _ _ Hp Hp0). auto.
Qed.

Lemma sem_wf_sub_extend : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A[σ] }} ->
     {{ Γ ⊨s σ,,M : Δ, A }} ).
Proof. intros. eapply sem_wf_sub_eq_extend_cong; eauto. Qed.

Lemma sem_wf_exp_eq_typ_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Γ ⊨ Type@i[σ] ≈ Type@i : Type@(S i) }} ).
Proof.
  intros * [Hok [Hok' Hs]]. split; [exact Hok|]. exists (S (S i)). intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrσ).
  exists (per_univ (S i)). split.
  - exists (d_univ (S i)), (d_univ (S i)).
    split; [constructor|]. split; [constructor|]. apply pue_univ_intro; lia.
  - exists (d_univ i), (d_univ i).
    split; [econstructor; [exact Hσ|constructor]|]. split; [constructor|].
    exists (per_univ i). apply pue_univ_intro; lia.
Qed.

Lemma sem_wf_exp_eq_var : `( {{ ⊨ Γ }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ ⊨ #x ≈ #x : A }} ).
Proof. intros. eapply sem_wf_vlookup; eauto. Qed.

Lemma sem_wf_exp_eq_var_0_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A[σ] }} ->
     {{ Γ ⊨ #0[σ,,M] ≈ M : A[σ] }} ).
Proof.
  intros * [Hok [Hok' Hs]] HA [_ [j HM]]. split; [exact Hok|]. exists j. intros ρ ρ' Hr.
  destruct (HM _ _ Hr) as (R & Ht & (m & m' & Hm & Hm' & HR)).
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrσ).
  exists R. split; [exact Ht|].
  exists m, m'.
  assert (Hs1 : {{ ⟦ σ,,M ⟧s ρ ↘ ρσ ↦ m }}) by (constructor; auto).
  split; [|split; [exact Hm'|exact HR]].
  eapply eval_exp_sub; [exact Hs1|].
  apply (eval_exp_var 0 d{{{ ρσ ↦ m }}}).
Qed.

Lemma sem_wf_exp_eq_var_S_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A[σ] }} ->
     {{ #x : B ∈ Δ }} ->
     {{ Γ ⊨ #(S x)[σ,,M] ≈ #x[σ] : B[σ] }} ).
Proof.
  intros * [Hok [Hok' Hs]] HA [_ [j HM]] Hl. split; [exact Hok|].
  destruct (ctx_lookup_sem_uniform _ _ _ Hl Hok') as (k & Hk). exists k. intros ρ ρ' Hr.
  destruct (HM _ _ Hr) as (R & Ht & (m & m' & Hm & Hm' & HR)).
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrσ).
  destruct (Hk _ _ Hrσ) as (R0 & (b & b' & Hb & Hb' & Hp) & HR0).
  exists R0. split.
  - exists b, b'. split; [econstructor; eauto|]. split; [econstructor; eauto|exact Hp].
  - exists (ρσ x), (ρ'σ x). split.
    + assert (Hs1 : {{ ⟦ σ,,M ⟧s ρ ↘ ρσ ↦ m }}) by (constructor; auto).
      eapply eval_exp_sub; [exact Hs1|]. apply (eval_exp_var (S x) d{{{ ρσ ↦ m }}}).
    + split; [econstructor; eauto; apply eval_exp_var|exact HR0].
Qed.

Lemma sem_wf_exp_eq_var_weaken : `( {{ ⊨ Γ, B }} ->
     {{ #x : A ∈ Γ }} ->
     {{ Γ, B ⊨ #x[Wk] ≈ #(S x) : A[Wk] }} ).
Proof.
  intros * Hok Hl. split; [exact Hok|].
  destruct (ctx_lookup_sem_uniform _ _ _ Hl (proj1 Hok)) as (k & Hk). exists k. intros ρ ρ' Hr.
  destruct (Hk _ _ (proj1 Hr)) as (R & (a & a' & Ha & Ha' & Hp) & HR).
  exists R. split.
  - exists a, a'. split; [econstructor; [constructor|exact Ha]|].
    split; [econstructor; [constructor|exact Ha']|exact Hp].
  - exists (ρ (S x)), (ρ' (S x)). split.
    + econstructor; [constructor|]. exact (eval_exp_var x (drop_env ρ)).
    + split; [exact (eval_exp_var (S x) ρ')|exact HR].
Qed.

Lemma sem_wf_exp_eq_sub_cong : `( {{ Δ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨s σ ≈ σ' : Δ }} ->
     {{ Γ ⊨ M[σ] ≈ M'[σ'] : A[σ] }} ).
Proof.
  intros * HM Hσ.
  pose proof (sem_sub_eq_refl_l _ _ _ _ Hσ) as Hσl.
  destruct (r0a_exp_aux _ _ _ _ HM) as (i & Haux).
  destruct Hσ as [Hok [Hok' Hs]]. destruct Hσl as [_ [_ Hsl]].
  split; [exact Hok|]. exists i. intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ' & Hσ1 & Hσ2 & Hrel).
  destruct (Hsl _ _ Hr) as (ρσ0 & ρ'σ & Hσ0 & Hσ3 & Hrel2).
  assert (ρσ0 = ρσ) by (eapply eval_sub_det; eauto). subst ρσ0.
  destruct (Haux _ _ _ Hrel Hrel2) as (R & a & a3 & m & m2 & Ha & Ha3 & Hp & Hm & Hm2 & HR).
  exists R. split.
  - exists a, a3. split; [econstructor; eauto|]. split; [econstructor; eauto|exact Hp].
  - exists m, m2. split; [econstructor; eauto|]. split; [econstructor; eauto|exact HR].
Qed.

Lemma sem_wf_exp_eq_sub_id : `( {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ M[Id] ≈ M : A }} ).
Proof.
  intros * [Hok [i H]]. split; [exact Hok|]. exists i. intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (R & Ht & (m & m' & Hm & Hm' & HR)).
  exists R. split; [exact Ht|].
  exists m, m'. split; [econstructor; [constructor|exact Hm]|]. auto.
Qed.

Lemma sem_wf_exp_eq_sub_compose : `( {{ Γ ⊨s τ : Γ' }} ->
     {{ Γ' ⊨s σ : Γ'' }} ->
     {{ Γ'' ⊨ M : A }} ->
     {{ Γ ⊨ M[σ∘τ] ≈ M[σ][τ] : A[σ∘τ] }} ).
Proof.
  intros * [Hok [Hok' Ht]] [_ [Hok'' Hs]] [_ [i HM]]. split; [exact Hok|]. exists i. intros ρ ρ' Hr.
  destruct (Ht _ _ Hr) as (ρτ & ρ'τ & Hτ & Hτ' & Hrτ).
  destruct (Hs _ _ Hrτ) as (ρτσ & ρ'τσ & Hσ & Hσ' & Hrσ).
  destruct (HM _ _ Hrσ) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  exists R. split.
  - exists a, a'. split; [econstructor; [econstructor; eauto|eauto]|].
    split; [econstructor; [econstructor; eauto|eauto]|exact Hp].
  - exists m, m'. split; [econstructor; [econstructor; eauto|eauto]|].
    split; [econstructor; [exact Hτ'|econstructor; eauto]|exact HR].
Qed.

Lemma sem_wf_exp_eq_sym : `( {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ M' ≈ M : A }} ).
Proof. intros. apply sem_exp_eq_sym; auto. Qed.

Lemma sem_wf_exp_eq_trans : `( {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ M' ≈ M'' : A }} ->
     {{ Γ ⊨ M ≈ M'' : A }} ).
Proof. intros. eapply sem_exp_eq_trans; eauto. Qed.

Lemma sem_wf_sub_eq_id : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨s Id ≈ Id : Γ }} ).
Proof. intros. apply sem_wf_sub_id; auto. Qed.

Lemma sem_wf_sub_eq_weaken : `( {{ ⊨ Γ, A }} ->
     {{ Γ, A ⊨s Wk ≈ Wk : Γ }} ).
Proof. intros. apply sem_wf_sub_weaken; auto. Qed.

Lemma sem_wf_sub_eq_compose_cong : `( {{ Γ ⊨s τ ≈ τ' : Γ' }} ->
     {{ Γ' ⊨s σ ≈ σ' : Γ'' }} ->
     {{ Γ ⊨s σ∘τ ≈ σ'∘τ' : Γ'' }} ).
Proof.
  intros * [Hok [Hok' Ht]] [_ [Hok'' Hs]]. split; [exact Hok|]. split; [exact Hok''|].
  intros ρ ρ' Hr.
  destruct (Ht _ _ Hr) as (a & a' & Ha & Ha' & Hra).
  destruct (Hs _ _ Hra) as (b & b' & Hb & Hb' & Hrb).
  exists b, b'. split; [econstructor; eauto|]. split; [econstructor; eauto|exact Hrb].
Qed.

Lemma sem_wf_sub_eq_id_compose_right : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Γ ⊨s Id∘σ ≈ σ : Δ }} ).
Proof.
  intros * [Hok [Hok' Hs]]. split; [exact Hok|]. split; [exact Hok'|]. intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (a & a' & Ha & Ha' & Hra).
  exists a, a'. split; [econstructor; [exact Ha|constructor]|]. auto.
Qed.

Lemma sem_wf_sub_eq_id_compose_left : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Γ ⊨s σ∘Id ≈ σ : Δ }} ).
Proof.
  intros * [Hok [Hok' Hs]]. split; [exact Hok|]. split; [exact Hok'|]. intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (a & a' & Ha & Ha' & Hra).
  exists a, a'. split; [econstructor; [constructor|exact Ha]|]. auto.
Qed.

Lemma sem_wf_sub_eq_compose_assoc : `( {{ Γ' ⊨s σ : Γ }} ->
     {{ Γ'' ⊨s σ' : Γ' }} ->
     {{ Γ''' ⊨s σ'' : Γ'' }} ->
     {{ Γ''' ⊨s (σ∘σ')∘σ'' ≈ σ∘(σ'∘σ'') : Γ }} ).
Proof.
  intros * [_ [Hok Hs]] [_ [_ Hs']] [Hok''' [_ Hs'']]. split; [exact Hok'''|]. split; [exact Hok|].
  intros ρ ρ' Hr.
  destruct (Hs'' _ _ Hr) as (a & a' & Ha & Ha' & Hra).
  destruct (Hs' _ _ Hra) as (b & b' & Hb & Hb' & Hrb).
  destruct (Hs _ _ Hrb) as (c & c' & Hc & Hc' & Hrc).
  exists c, c'. split; [econstructor; [exact Ha|econstructor; eauto]|].
  split; [econstructor; [econstructor; eauto|eauto]|exact Hrc].
Qed.

Lemma sem_wf_sub_eq_extend_compose : `( {{ Γ' ⊨s σ : Γ'' }} ->
     {{ Γ'' ⊨ A : Type@i }} ->
     {{ Γ' ⊨ M : A[σ] }} ->
     {{ Γ ⊨s τ : Γ' }} ->
     {{ Γ ⊨s (σ,,M)∘τ ≈ (σ∘τ),,M[τ] : Γ'', A }} ).
Proof.
  intros * Hσ HA HM Hτ.
  pose proof (sem_wf_sub_extend _ _ _ _ _ _ Hσ HA HM) as Hext.
  destruct Hext as [Hok1 [Hok2 He]].
  destruct Hτ as [Hok [Hok' Ht]].
  split; [exact Hok|]. split; [exact Hok2|].
  intros ρ ρ' Hr.
  destruct (Ht _ _ Hr) as (ρτ & ρ'τ & Hτ1 & Hτ2 & Hrτ).
  destruct (He _ _ Hrτ) as (e & e' & He1 & He2 & Hre).
  destruct (r0a_eval_extend_inv _ _ _ _ He2) as (ρ'τσ & m' & -> & Hσ2 & Hm2).
  exists e, d{{{ ρ'τσ ↦ m' }}}. split; [econstructor; eauto|].
  split; [|exact Hre].
  constructor; [econstructor; eauto|econstructor; eauto].
Qed.

Lemma sem_wf_sub_eq_p_extend : `( {{ Γ' ⊨s σ : Γ }} ->
     {{ Γ ⊨ A : Type@i }} ->
     {{ Γ' ⊨ M : A[σ] }} ->
     {{ Γ' ⊨s Wk∘(σ,,M) ≈ σ : Γ }} ).
Proof.
  intros * [Hok [Hok' Hs]] HA [_ [j HM]]. split; [exact Hok|]. split; [exact Hok'|].
  intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrσ).
  destruct (HM _ _ Hr) as (R & Ht & (m & m' & Hm & Hm' & HR)).
  exists ρσ, ρ'σ. split; [|split; [exact Hσ'|exact Hrσ]].
  econstructor; [constructor; eauto|]. apply eval_sub_weaken.
Qed.

Lemma sem_wf_sub_eq_extend : `( {{ Γ' ⊨s σ : Γ, A }} ->
     {{ Γ' ⊨s σ ≈ (Wk∘σ),,#0[σ] : Γ, A }} ).
Proof.
  intros * [Hok [Hok' Hs]]. split; [exact Hok|]. split; [exact Hok'|].
  intros ρ ρ' Hr.
  destruct (Hs _ _ Hr) as (e & e' & He & He' & Hre).
  exists e, d{{{ ^(drop_env e') ↦ ^(e' 0) }}}. split; [exact He|]. split.
  - constructor; [econstructor; [exact He'|constructor]|].
    econstructor; [exact He'|apply eval_exp_var].
  - exact Hre.
Qed.

Lemma sem_wf_sub_eq_sym : `( {{ Γ ⊨s σ ≈ σ' : Δ }} ->
     {{ Γ ⊨s σ' ≈ σ : Δ }} ).
Proof. intros. apply sem_sub_eq_sym; auto. Qed.

Lemma sem_wf_sub_eq_trans : `( {{ Γ ⊨s σ ≈ σ' : Δ }} ->
     {{ Γ ⊨s σ' ≈ σ'' : Δ }} ->
     {{ Γ ⊨s σ ≈ σ'' : Δ }} ).
Proof. intros. eapply sem_sub_eq_trans; eauto. Qed.


Lemma r0b_transport : forall i1 i2 j R R' Rd Rd' a a1 b b1,
  pue i1 R a a1 -> pue i2 R' b b1 -> pue j Rd a a -> pue j Rd' b b ->
  rel_incl Rd Rd' -> rel_incl R R'.
Proof.
  intros i1 i2 j R R' Rd Rd' a a1 b b1 H1 H2 H3 H4 Hinc.
  assert (H1' : pue (Nat.max (Nat.max i1 i2) j) R a a1) by (eapply pue_cumu; [|exact H1]; lia).
  assert (H2' : pue (Nat.max (Nat.max i1 i2) j) R' b b1) by (eapply pue_cumu; [|exact H2]; lia).
  assert (H3' : pue (Nat.max (Nat.max i1 i2) j) Rd a a) by (eapply pue_cumu; [|exact H3]; lia).
  assert (H4' : pue (Nat.max (Nat.max i1 i2) j) Rd' b b) by (eapply pue_cumu; [|exact H4]; lia).
  destruct (pue_left_irrel _ _ _ _ _ _ H1' H3') as [E1 _].
  destruct (pue_left_irrel _ _ _ _ _ _ H2' H4') as [E2 _].
  intros x y Hxy. apply E2. apply Hinc. apply E1. exact Hxy.
Qed.

Lemma r0b_exp_eq_subtyp : forall Γ M M' A A' i,
  {{ Γ ⊨ M ≈ M' : A }} -> {{ Γ ⊨ A' : Type@i }} -> {{ Γ ⊨ A ⊆ A' }} -> {{ Γ ⊨ M ≈ M' : A' }}.
Proof.
  intros Γ M M' A A' i [Hok [i0 H]] HA' [_ Hs].
  split; [auto|]. exists i.
  intros ρ ρ' Hr.
  destruct (H ρ ρ' Hr) as (R & (a & a2 & Ha & Ha2 & Hp) & (m & m' & Hm & Hm' & HR)).
  destruct (sem_typ_inv _ _ _ _ HA') as [_ Hty].
  destruct (Hty ρ ρ' Hr) as (R' & b & b1 & Hb & Hb1 & Hpb).
  destruct (Hs ρ (ctx_rel_refl_l _ _ _ Hr)) as (a0 & b0 & Rd & Rd' & j & Ha0 & Hb0 & Hd & Hd' & Hinc).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
  exists R'. split.
  - exists b, b1. auto.
  - exists m, m'. repeat split; auto.
    eapply (r0b_transport _ _ _ _ _ _ _ _ _ _ _ Hp Hpb Hd Hd' Hinc); eauto.
Qed.

Lemma sem_wf_exp_eq_subtyp : `( {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ A' : Type@i }} ->
     {{ Γ ⊨ A ⊆ A' }} ->
     {{ Γ ⊨ M ≈ M' : A' }} ).
Proof. intros. eapply r0b_exp_eq_subtyp; eauto. Qed.

Lemma sem_wf_exp_subtyp : `( {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ A' : Type@i }} ->
     {{ Γ ⊨ A ⊆ A' }} ->
     {{ Γ ⊨ M : A' }} ).
Proof. intros. eapply r0b_exp_eq_subtyp; eauto. Qed.

Lemma sem_wf_sub_eq_subtyp : `( {{ Γ ⊨s σ ≈ σ' : Δ }} ->
     {{ ⊨ Δ' }} ->
     {{ ⊨ Δ ⊆ Δ' }} ->
     {{ Γ ⊨s σ ≈ σ' : Δ' }} ).
Proof.
  intros Γ σ σ' Δ Δ' [Hok [_ H]] Hok' [_ [_ Hsub]].
  split; [auto|split; [exact Hok'|]].
  intros ρ ρ' Hr. destruct (H ρ ρ' Hr) as (a & b & Ha & Hb & Hab).
  exists a, b. auto.
Qed.

Lemma sem_wf_sub_subtyp : `( {{ Γ ⊨s σ : Δ }} ->
     {{ ⊨ Δ' }} ->
     {{ ⊨ Δ ⊆ Δ' }} ->
     {{ Γ ⊨s σ : Δ' }} ).
Proof. intros. eapply sem_wf_sub_eq_subtyp; eauto. Qed.

Lemma sem_wf_subtyp_refl : `( {{ Γ ⊨ M' : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : Type@i }} ->
     {{ Γ ⊨ M ⊆ M' }} ).
Proof.
  intros Γ M' i M _ H.
  destruct (sem_typ_inv _ _ _ _ H) as [Hok Hty].
  split; [auto|].
  intros ρ Hr. destruct (Hty ρ ρ Hr) as (R & a & a' & Ha & Ha' & Hp).
  exists a, a', R, R, i. repeat split; auto.
  - eapply pue_refl_l; eauto.
  - eapply pue_refl_r; eauto.
  - intros x y Hxy. exact Hxy.
Qed.

Lemma sem_wf_subtyp_trans : `( {{ Γ ⊨ M ⊆ M' }} ->
     {{ Γ ⊨ M' ⊆ M'' }} ->
     {{ Γ ⊨ M ⊆ M'' }} ).
Proof.
  intros Γ M M' M'' [Hok H1] [_ H2].
  split; [auto|].
  intros ρ Hr.
  destruct (H1 ρ Hr) as (a & a1 & R & R1 & j1 & Ha & Ha1 & Hp & Hp1 & Hi1).
  destruct (H2 ρ Hr) as (a1' & a2 & R1' & R2 & j2 & Ha1' & Ha2 & Hp1' & Hp2 & Hi2).
  assert (a1' = a1) by (eapply eval_exp_det; eauto). subst a1'.
  assert (Hp' : pue (Nat.max j1 j2) R a a) by (eapply pue_cumu; [|exact Hp]; lia).
  assert (Hp1c : pue (Nat.max j1 j2) R1 a1 a1) by (eapply pue_cumu; [|exact Hp1]; lia).
  assert (Hp1'c : pue (Nat.max j1 j2) R1' a1 a1) by (eapply pue_cumu; [|exact Hp1']; lia).
  assert (Hp2c : pue (Nat.max j1 j2) R2 a2 a2) by (eapply pue_cumu; [|exact Hp2]; lia).
  destruct (pue_left_irrel _ _ _ _ _ _ Hp1c Hp1'c) as [E _].
  exists a, a2, R, R2, (Nat.max j1 j2). repeat split; auto.
  intros x y Hxy. apply Hi2. apply E. apply Hi1. exact Hxy.
Qed.

Lemma sem_wf_subtyp_univ : `( {{ ⊨ Γ }} ->
     i < j ->
     {{ Γ ⊨ Type@i ⊆ Type@j }} ).
Proof.
  intros Γ i j Hok Hij.
  split; [exact Hok|].
  intros ρ _.
  exists (d_univ i), (d_univ j), (per_univ i), (per_univ j), (S j).
  repeat split.
  - constructor.
  - constructor.
  - apply pue_univ_intro. lia.
  - apply pue_univ_intro. lia.
  - intros a b H. exact (per_univ_cumu i j a b (Nat.lt_le_incl _ _ Hij) H).
Qed.

Lemma sem_wf_ctx_sub_extend : `( {{ ⊨ Γ ⊆ Δ }} ->
     {{ Γ ⊨ A : Type@i }} ->
     {{ Δ ⊨ A' : Type@i }} ->
     {{ Γ ⊨ A ⊆ A' }} ->
     {{ ⊨ Γ, A ⊆ Δ, A' }} ).
Proof.
  intros Γ Δ A i A' [HokΓ [HokΔ Hsub1]] HA HA' Hsub.
  destruct (sem_typ_inv _ _ _ _ HA) as [_ HtyA].
  destruct (sem_typ_inv _ _ _ _ HA') as [_ HtyA'].
  destruct Hsub as [_ Hs].
  split; [|split].
  - simpl. split; [exact HokΓ|]. exists i.
    intros ρ ρ' Hr. destruct (HtyA ρ ρ' Hr) as (R & a & a' & Ha & Ha' & Hp).
    exists a, a', R. auto.
  - simpl. split; [exact HokΔ|]. exists i.
    intros ρ ρ' Hr. destruct (HtyA' ρ ρ' Hr) as (R & a & a' & Ha & Ha' & Hp).
    exists a, a', R. auto.
  - intros ρ ρ' Hr. simpl in Hr |- *.
    destruct Hr as (Hr & i1 & a & a1 & R & Ha & Ha1 & Hp & HR).
    split; [apply Hsub1; auto|].
    destruct (HtyA' _ _ (Hsub1 _ _ Hr)) as (R' & b & b1 & Hb & Hb1 & Hpb).
    destruct (Hs _ (ctx_rel_refl_l _ _ _ Hr)) as (a0 & b0 & Rd & Rd' & j & Ha0 & Hb0 & Hd & Hd' & Hinc).
    assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
    assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
    exists i, b, b1, R'. repeat split; auto.
    eapply (r0b_transport _ _ _ _ _ _ _ _ _ _ _ Hp Hpb Hd Hd' Hinc); eauto.
Qed.

Lemma r0b_pi_setup : forall Γ A A' B B' i ρ,
  {{ Γ ⊨ A ≈ A' : Type@i }} ->
  {{ Γ, A ⊨ B : Type@i }} ->
  {{ Γ, A' ⊨ B' : Type@i }} ->
  {{ Γ, A' ⊨ B ⊆ B' }} ->
  ctx_rel Γ ρ ρ ->
  exists a a' R3, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ ↘ a' }} /\ pue i R3 a a /\ pue i R3 a' a' /\
    (forall c c', R3 c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B ⟧ ρ ↦ c' ↘ b' }} /\ pue i R0 b b') /\
    (forall c c', R3 c c' -> exists b b' R0, {{ ⟦ B' ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ ↦ c' ↘ b' }} /\ pue i R0 b b') /\
    (forall c c' b b' R0 b2 b2' R0', R3 c c' ->
       {{ ⟦ B ⟧ ρ ↦ c ↘ b }} -> {{ ⟦ B ⟧ ρ ↦ c' ↘ b' }} -> pue i R0 b b' ->
       {{ ⟦ B' ⟧ ρ ↦ c ↘ b2 }} -> {{ ⟦ B' ⟧ ρ ↦ c' ↘ b2' }} -> pue i R0' b2 b2' ->
       rel_incl R0 R0').
Proof.
  intros Γ A A' B B' i ρ HAA HB HB' Hsub Hr.
  destruct (sem_typ_inv _ _ _ _ HAA) as [_ HA].
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HtyB].
  destruct (sem_typ_inv _ _ _ _ HB') as [_ HtyB'].
  destruct Hsub as [_ Hs].
  destruct (HA ρ ρ Hr) as (R3 & a & a' & Ha & Ha' & Hp).
  assert (Hpl : pue i R3 a a) by (eapply pue_refl_l; eauto).
  assert (Hpr : pue i R3 a' a') by (eapply pue_refl_r; eauto).
  exists a, a', R3. repeat split; auto.
  - intros c c' Hc.
    destruct (HtyB (extend_env ρ c) (extend_env ρ c') (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hr Ha Ha Hpl Hc)) as (R0 & b & b' & Hb & Hb' & Hpb).
    exists b, b', R0. auto.
  - intros c c' Hc.
    destruct (HtyB' (extend_env ρ c) (extend_env ρ c') (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hr Ha' Ha' Hpr Hc)) as (R0 & b & b' & Hb & Hb' & Hpb).
    exists b, b', R0. auto.
  - intros c c' b b' R0 b2 b2' R0' Hc Hb Hb' Hpb Hb2 Hb2' Hpb2.
    assert (Hc' : R3 c' c) by (eapply pue_R_sym; eauto).
    assert (Hcc : R3 c c) by (eapply pue_R_trans; eauto).
    destruct (Hs (extend_env ρ c) (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hr Ha' Ha' Hpr Hcc))
      as (b0 & b0' & Rd & Rd' & j & Hb0 & Hb0' & Hd & Hd' & Hinc).
    assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
    assert (b0' = b2) by (eapply eval_exp_det; eauto). subst b0'.
    eapply (r0b_transport _ _ _ _ _ _ _ _ _ _ _ Hpb Hpb2 Hd Hd' Hinc); eauto.
Qed.

Lemma sem_wf_subtyp_pi : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A' : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ, A' ⊨ B' : Type@i }} ->
     {{ Γ, A' ⊨ B ⊆ B' }} ->
     {{ Γ ⊨ Π A B ⊆ Π A' B' }} ).
Proof.
  intros Γ A i A' B B' H1 H2 H3 H4 H5 H6.
  destruct H1 as [Hok _].
  split; [exact Hok|].
  intros ρ Hr.
  destruct (r0b_pi_setup _ _ _ _ _ _ _ H3 H4 H5 H6 Hr)
    as (a & a' & R3 & Ha & Ha' & Hp & Hp' & Hcod & Hcod' & Hinc).
  destruct (pue_pi_intro i a a B B ρ ρ R3 Hp Hcod) as (Rp & Hpp & HRp).
  destruct (pue_pi_intro i a' a' B' B' ρ ρ R3 Hp' Hcod') as (Rp' & Hpp' & HRp').
  exists (d_pi a ρ B), (d_pi a' ρ B'), Rp, Rp', i.
  repeat split; auto.
  - constructor; auto.
  - constructor; auto.
  - intros f f' Hf. apply (proj2 (HRp' f f')). intros c c' Hc.
    destruct (proj1 (HRp f f') Hf c c' Hc) as (r & r' & b & b' & R0 & Hr1 & Hr2 & Hb & Hb' & HR0 & HR0r).
    destruct (Hcod' c c' Hc) as (b2 & b2' & R0' & Hb2 & Hb2' & HR0').
    exists r, r', b2, b2', R0'. repeat split; auto.
    eapply (Hinc c c' b b' R0 b2 b2' R0'); eauto.
Qed.

Lemma sem_wf_subtyp_sigma : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A' : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ, A' ⊨ B' : Type@i }} ->
     {{ Γ, A' ⊨ B ⊆ B' }} ->
     {{ Γ ⊨ Σ A B ⊆ Σ A' B' }} ).
Proof.
  intros Γ A i A' B B' H1 H2 H3 H4 H5 H6.
  destruct H1 as [Hok _].
  split; [exact Hok|].
  intros ρ Hr.
  destruct (r0b_pi_setup _ _ _ _ _ _ _ H3 H4 H5 H6 Hr)
    as (a & a' & R3 & Ha & Ha' & Hp & Hp' & Hcod & Hcod' & Hinc).
  destruct (pue_sigma_intro i a a B B ρ ρ R3 Hp Hcod) as (Rp & Hpp & HRp).
  destruct (pue_sigma_intro i a' a' B' B' ρ ρ R3 Hp' Hcod') as (Rp' & Hpp' & HRp').
  exists (d_sigma a ρ B), (d_sigma a' ρ B'), Rp, Rp', i.
  repeat split; auto.
  - constructor; auto.
  - constructor; auto.
  - intros f f' Hf. apply (proj2 (HRp' f f')).
    apply (proj1 (HRp f f')) in Hf.
    destruct Hf as (x & x' & y & y' & b & b' & R0 & Hx & Hx' & Hy & Hy' & Hxx & Hb & Hb' & HR0 & HR0y).
    destruct (Hcod' x x' Hxx) as (b2 & b2' & R0' & Hb2 & Hb2' & HR0').
    exists x, x', y, y', b2, b2', R0'. repeat split; auto.
    eapply (Hinc x x' b b' R0 b2 b2' R0'); eauto.
Qed.



Definition nat_HA (i : nat) (A A' : typ) (ρ ρ' : env) : Prop :=
  forall m m', per_nat m m' ->
    exists R a a', {{ ⟦ A ⟧ ρ ↦ m ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↦ m' ↘ a' }} /\ pue i R a a'.

Definition nat_HZ (i : nat) (A A' MZ MZ' : exp) (ρ ρ' : env) : Prop :=
  exists R a a' mz mz', {{ ⟦ A ⟧ ρ ↦ zero ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↦ zero ↘ a' }} /\ pue i R a a' /\
    {{ ⟦ MZ ⟧ ρ ↘ mz }} /\ {{ ⟦ MZ' ⟧ ρ' ↘ mz' }} /\ R mz mz'.

Definition nat_HS (i : nat) (A A' MS MS' : exp) (ρ ρ' : env) : Prop :=
  forall m m' a a' R r r', per_nat m m' ->
    {{ ⟦ A ⟧ ρ ↦ m ↘ a }} -> {{ ⟦ A' ⟧ ρ' ↦ m' ↘ a' }} -> pue i R a a' -> R r r' ->
    exists ms ms' b b' R', {{ ⟦ MS ⟧ ρ ↦ m ↦ r ↘ ms }} /\ {{ ⟦ MS' ⟧ ρ' ↦ m' ↦ r' ↘ ms' }} /\
      {{ ⟦ A ⟧ ρ ↦ succ m ↘ b }} /\ {{ ⟦ A' ⟧ ρ' ↦ succ m' ↘ b' }} /\ pue i R' b b' /\ R' ms ms'.

Lemma nat_per_bot_natrec : forall i A A' MZ MZ' MS MS' ρ ρ' mz mz' e e',
  nat_HA i A A' ρ ρ' -> nat_HZ i A A' MZ MZ' ρ ρ' -> nat_HS i A A' MS MS' ρ ρ' ->
  {{ ⟦ MZ ⟧ ρ ↘ mz }} -> {{ ⟦ MZ' ⟧ ρ' ↘ mz' }} ->
  per_bot e e' ->
  per_bot (d_natrec ρ A mz MS e) (d_natrec ρ' A' mz' MS' e').
Proof.
  intros i A A' MZ MZ' MS MS' ρ ρ' mz mz' e e' HA HZ HS Hmz Hmz' Hb s.
  destruct (Hb s) as (L & HL & HL').
  assert (Hv : per_nat (d_neut d_nat (d_var s)) (d_neut d_nat (d_var s)))
    by (apply per_nat_neut; apply per_bot_var).
  destruct (HA _ _ Hv) as (Rs & bs & bs' & Hbs & Hbs' & Hpbs).
  destruct (pue_realize_typ _ _ _ _ Hpbs (S s)) as (B' & HB & HB').
  destruct HZ as (Rz & az & az' & mz0 & mz0' & Haz & Haz' & Hpz & Hmz0 & Hmz0' & HRz).
  assert (mz0 = mz) by (eapply eval_exp_det; eauto). subst mz0.
  assert (mz0' = mz') by (eapply eval_exp_det; eauto). subst mz0'.
  destruct (pue_realize_top _ _ _ _ _ _ Hpz HRz s) as (MZ0 & HM0 & HM0').
  assert (HR : Rs (d_neut bs (d_var (S s))) (d_neut bs' (d_var (S s))))
    by (eapply pue_realize_bot; [exact Hpbs | apply per_bot_var]).
  destruct (HS _ _ _ _ _ _ _ Hv Hbs Hbs' Hpbs HR) as (ms & ms' & b & b' & R' & Hms & Hms' & Hb1 & Hb1' & Hp1 & HR1).
  destruct (HA _ _ (per_nat_succ _ _ Hv)) as (Rs2 & bs2 & bs2' & Hbs2 & Hbs2' & Hpbs2).
  destruct (pue_realize_top _ _ _ _ _ _ Hp1 HR1 (S (S s))) as (MS0 & HMS0 & HMS0').
  eexists. split.
  - eapply read_ne_natrec; [exact Hbs | exact HB | exact Haz | exact HM0 | exact Hb1 | exact Hms | exact HMS0 | exact HL].
  - eapply read_ne_natrec; [exact Hbs' | exact HB' | exact Haz' | exact HM0' | exact Hb1' | exact Hms' | exact HMS0' | exact HL'].
Qed.

Lemma nat_rec_main : forall i A A' MZ MZ' MS MS' ρ ρ',
  nat_HA i A A' ρ ρ' -> nat_HZ i A A' MZ MZ' ρ ρ' -> nat_HS i A A' MS MS' ρ ρ' ->
  forall m m', per_nat m m' ->
    exists r r' a a' R,
      {{ rec m ⟦return A | zero -> MZ | succ -> MS end⟧ ρ ↘ r }} /\
      {{ rec m' ⟦return A' | zero -> MZ' | succ -> MS' end⟧ ρ' ↘ r' }} /\
      {{ ⟦ A ⟧ ρ ↦ m ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↦ m' ↘ a' }} /\ pue i R a a' /\ R r r'.
Proof.
  intros i A A' MZ MZ' MS MS' ρ ρ' HA HZ HS m m' Hm.
  induction Hm as [| m m' Hm IH | a b m m' Hb].
  - destruct HZ as (R & a & a' & mz & mz' & Ha & Ha' & Hp & Hmz & Hmz' & HR).
    exists mz, mz', a, a', R. repeat split; auto; constructor; auto.
  - destruct IH as (r & r' & a & a' & R & Hr & Hr' & Ha & Ha' & Hp & HR).
    destruct (HS _ _ _ _ _ _ _ Hm Ha Ha' Hp HR) as (ms & ms' & b & b' & R' & Hms & Hms' & Hb & Hb' & Hp' & HR').
    exists ms, ms', b, b', R'. repeat split; auto; eapply eval_natrec_succ; eauto.
  - destruct (HA _ _ (per_nat_neut a b m m' Hb)) as (R & a0 & a0' & Ha & Ha' & Hp).
    destruct HZ as (Rz & az & az' & mz & mz' & Haz & Haz' & Hpz & Hmz & Hmz' & HRz).
    exists (d_neut a0 (d_natrec ρ A mz MS m)), (d_neut a0' (d_natrec ρ' A' mz' MS' m')), a0, a0', R.
    repeat split; auto.
    + eapply eval_natrec_neut; eauto.
    + eapply eval_natrec_neut; eauto.
    + eapply pue_realize_bot; [exact Hp|].
      eapply nat_per_bot_natrec; try eassumption.
      exists Rz, az, az', mz, mz'. repeat split; auto.
Qed.

(** evaluation helpers *)

Lemma nat_inv_sub : forall M σ ρ m, {{ ⟦ M[σ] ⟧ ρ ↘ m }} ->
  exists ρσ, {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ M ⟧ ρσ ↘ m }}.
Proof. intros M σ ρ m H. inversion H; subst. eauto. Qed.

Lemma nat_inv_id : forall ρ ρ1, {{ ⟦ Id ⟧s ρ ↘ ρ1 }} -> ρ1 = ρ.
Proof. intros ρ ρ1 H. inversion H; subst. reflexivity. Qed.

Lemma nat_inv_wk : forall ρ ρ1, {{ ⟦ Wk ⟧s ρ ↘ ρ1 }} -> ρ1 = drop_env ρ.
Proof. intros ρ ρ1 H. inversion H; subst. reflexivity. Qed.

Lemma nat_inv_ext : forall σ M ρ ρ1, {{ ⟦ σ,,M ⟧s ρ ↘ ρ1 }} ->
  exists ρσ m, ρ1 = extend_env ρσ m /\ {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ M ⟧ ρ ↘ m }}.
Proof. intros σ M ρ ρ1 H. inversion H; subst. eauto. Qed.

Lemma nat_inv_comp : forall σ τ ρ ρ1, {{ ⟦ σ∘τ ⟧s ρ ↘ ρ1 }} ->
  exists ρτ, {{ ⟦ τ ⟧s ρ ↘ ρτ }} /\ {{ ⟦ σ ⟧s ρτ ↘ ρ1 }}.
Proof. intros σ τ ρ ρ1 H. inversion H; subst. eauto. Qed.

Lemma nat_eval_q : forall σ ρ ρσ c, {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ q σ ⟧s ρ ↦ c ↘ ρσ ↦ c }}.
Proof.
  intros σ ρ ρσ c H. simpl.
  econstructor.
  - econstructor; [apply eval_sub_weaken | exact H].
  - apply eval_exp_var.
Qed.

Lemma nat_eval_sub_iff : forall σ ρ ρσ M m, {{ ⟦ σ ⟧s ρ ↘ ρσ }} ->
  ({{ ⟦ M[σ] ⟧ ρ ↘ m }} <-> {{ ⟦ M ⟧ ρσ ↘ m }}).
Proof.
  intros σ ρ ρσ M m H. split; intros H'.
  - destruct (nat_inv_sub _ _ _ _ H') as (ρ1 & H1 & H2).
    assert (ρ1 = ρσ) by (eapply eval_sub_det; eassumption). subst. auto.
  - econstructor; eauto.
Qed.

Lemma nat_eval_q_sub_iff : forall τ ρ ρτ M c m, {{ ⟦ τ ⟧s ρ ↘ ρτ }} ->
  ({{ ⟦ M[q τ] ⟧ ρ ↦ c ↘ m }} <-> {{ ⟦ M ⟧ ρτ ↦ c ↘ m }}).
Proof.
  intros τ ρ ρτ M c m H. split; intros H'.
  - destruct (nat_inv_sub _ _ _ _ H') as (ρ1 & H1 & H2).
    assert (ρ1 = extend_env ρτ c) by (eapply eval_sub_det; [exact H1 | apply nat_eval_q; exact H]). subst. auto.
  - econstructor; [apply nat_eval_q; exact H | auto].
Qed.

Lemma nat_eval_qq_sub_iff : forall σ ρ ρσ M c d m, {{ ⟦ σ ⟧s ρ ↘ ρσ }} ->
  ({{ ⟦ M[q (q σ)] ⟧ ρ ↦ c ↦ d ↘ m }} <-> {{ ⟦ M ⟧ ρσ ↦ c ↦ d ↘ m }}).
Proof.
  intros σ ρ ρσ M c d m H.
  apply nat_eval_q_sub_iff. apply nat_eval_q. exact H.
Qed.

Lemma nat_eval_idext_iff : forall ρ A M a,
  ({{ ⟦ A[Id,,M] ⟧ ρ ↘ a }} <-> exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ A ⟧ ρ ↦ m ↘ a }}).
Proof.
  intros ρ A M a. split; intros H.
  - destruct (nat_inv_sub _ _ _ _ H) as (ρ1 & H1 & H2).
    destruct (nat_inv_ext _ _ _ _ H1) as (ρσ & m & E & H3 & H4). subst.
    apply nat_inv_id in H3. subst. eauto.
  - destruct H as (m & Hm & Ha).
    econstructor; [|exact Ha].
    econstructor; [apply eval_sub_id | exact Hm].
Qed.

Lemma nat_eval_idext2_iff : forall ρ N M1 M2 a,
  ({{ ⟦ N[Id,,M1,,M2] ⟧ ρ ↘ a }} <-> exists m1 m2, {{ ⟦ M1 ⟧ ρ ↘ m1 }} /\ {{ ⟦ M2 ⟧ ρ ↘ m2 }} /\ {{ ⟦ N ⟧ ρ ↦ m1 ↦ m2 ↘ a }}).
Proof.
  intros ρ N M1 M2 a. split; intros H.
  - destruct (nat_inv_sub _ _ _ _ H) as (ρ1 & H1 & H2).
    destruct (nat_inv_ext _ _ _ _ H1) as (ρσ & m2 & E & H3 & H4). subst.
    destruct (nat_inv_ext _ _ _ _ H3) as (ρσ' & m1 & E & H5 & H6). subst.
    apply nat_inv_id in H5. subst. do 2 eexists. repeat split; eassumption.
  - destruct H as (m1 & m2 & Hm1 & Hm2 & Ha).
    econstructor; [|exact Ha].
    econstructor; [econstructor; [apply eval_sub_id | exact Hm1] | exact Hm2].
Qed.

Lemma nat_eval_wkwk_iff : forall ρ m r A b,
  ({{ ⟦ A[Wk∘Wk,,succ #1] ⟧ ρ ↦ m ↦ r ↘ b }} <-> {{ ⟦ A ⟧ ρ ↦ succ m ↘ b }}).
Proof.
  intros ρ m r A b. split; intros H.
  - destruct (nat_inv_sub _ _ _ _ H) as (ρ1 & H1 & H2).
    destruct (nat_inv_ext _ _ _ _ H1) as (ρσ & m1 & E & H3 & H4). subst.
    destruct (nat_inv_comp _ _ _ _ H3) as (ρ2 & H5 & H6).
    apply nat_inv_wk in H5. apply nat_inv_wk in H6. subst.
    inversion H4; subst.
    match goal with [ H5 : eval_exp (a_var _) _ _ |- _ ] => inversion H5; subst end.
    simpl in *. exact H2.
  - econstructor; [|exact H].
    econstructor.
    + econstructor; apply eval_sub_weaken.
    + do 2 econstructor.
Qed.

(** relation uniqueness *)

Lemma nat_lirr : forall i j R R' a a1 a2,
  pue i R a a1 -> pue j R' a a2 -> rel_iff R R'.
Proof.
  intros i j R R' a a1 a2 H1 H2.
  assert (H1' : pue (Nat.max i j) R a a1) by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (H2' : pue (Nat.max i j) R' a a2) by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ H1' H2') as [? _]. auto.
Qed.

Lemma nat_ctx_ext : forall Γ ρ ρ' m m',
  ctx_rel Γ ρ ρ' -> per_nat m m' -> ctx_rel (a_nat :: Γ) d{{{ ρ ↦ m }}} d{{{ ρ' ↦ m' }}}.
Proof.
  intros. eapply ctx_rel_extend with (i := 0) (R := per_nat); eauto.
  - constructor.
  - constructor.
  - apply pue_nat_intro.
Qed.

Lemma nat_get_nat : forall Γ M M' ρ ρ',
  sem_exp_eq Γ M M' a_nat -> ctx_rel Γ ρ ρ' ->
  exists m m', {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ' ↘ m' }} /\ per_nat m m'.
Proof.
  intros Γ M M' ρ ρ' [_ [i0 H]] Hr.
  destruct (H ρ ρ' Hr) as (Rn & (a & a' & Ha & Ha' & Hpn) & (m & m' & Hm & Hm' & HRn)).
  inversion Ha; subst. inversion Ha'; subst.
  destruct (pue_nat_inv _ _ _ Hpn) as [_ Hiff].
  exists m, m'. repeat split; auto. apply Hiff. auto.
Qed.

Lemma nat_get_HA : forall Γ A A' i ρ ρ',
  ctx_rel Γ ρ ρ' -> sem_exp_eq (a_nat :: Γ) A A' (a_typ i) -> nat_HA i A A' ρ ρ'.
Proof.
  intros Γ A A' i ρ ρ' Hr H m m' Hm.
  destruct (sem_typ_inv _ _ _ _ H) as [_ H1].
  destruct (H1 _ _ (nat_ctx_ext _ _ _ _ _ Hr Hm)) as (R & a & a' & Ha & Ha' & Hp).
  exists R, a, a'. auto.
Qed.

Lemma nat_get_HZ : forall Γ A A' i MZ MZ' ρ ρ',
  ctx_rel Γ ρ ρ' -> nat_HA i A A' ρ ρ' ->
  sem_exp_eq Γ MZ MZ' {{{ A[Id,,zero] }}} -> nat_HZ i A A' MZ MZ' ρ ρ'.
Proof.
  intros Γ A A' i MZ MZ' ρ ρ' Hr HA [_ [i0 H]].
  destruct (H ρ ρ' Hr) as (R & (a & a'' & Ha & Ha'' & Hp) & (mz & mz' & Hmz & Hmz' & HR)).
  apply nat_eval_idext_iff in Ha. destruct Ha as (m & Hm & Ha). inversion Hm; subst.
  apply nat_eval_idext_iff in Ha''. destruct Ha'' as (m' & Hm' & Ha''). inversion Hm'; subst.
  destruct (HA _ _ per_nat_zero) as (R1 & a1 & a1' & Ha1 & Ha1' & Hp1).
  assert (a1 = a) by (eapply eval_exp_det; eauto). subst a1.
  assert (Hiff := nat_lirr _ _ _ _ _ _ _ Hp Hp1).
  exists R1, a, a1', mz, mz'. repeat split; auto. apply Hiff. auto.
Qed.

Lemma nat_get_HS : forall Γ A A' i MS MS' ρ ρ',
  ctx_rel Γ ρ ρ' -> nat_HA i A A ρ ρ' -> nat_HA i A A' ρ ρ' ->
  sem_exp_eq (A :: a_nat :: Γ) MS MS' {{{ A[Wk∘Wk,,succ #1] }}} ->
  nat_HS i A A' MS MS' ρ ρ'.
Proof.
  intros Γ A A' i MS MS' ρ ρ' Hr HAA HAA' [_ [i1 H]] m m' a a' R r r' Hm Ha Ha' Hp HR.
  destruct (HAA _ _ Hm) as (R0 & a0 & a0'' & Ha0 & Ha0'' & Hp0).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  assert (Hiff := nat_lirr _ _ _ _ _ _ _ Hp Hp0).
  assert (Hctx : ctx_rel (A :: a_nat :: Γ) d{{{ ρ ↦ m ↦ r }}} d{{{ ρ' ↦ m' ↦ r' }}}).
  { eapply ctx_rel_extend with (i := i) (R := R0); eauto.
    - apply nat_ctx_ext; auto.
    - apply Hiff. auto. }
  destruct (H _ _ Hctx) as (R1 & (b & b'' & Hb & Hb'' & Hp1) & (ms & ms' & Hms & Hms' & HR1)).
  apply nat_eval_wkwk_iff in Hb. apply nat_eval_wkwk_iff in Hb''.
  destruct (HAA' _ _ (per_nat_succ _ _ Hm)) as (R2 & b2 & b2' & Hb2 & Hb2' & Hp2).
  assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
  assert (Hiff2 := nat_lirr _ _ _ _ _ _ _ Hp1 Hp2).
  exists ms, ms', b, b2', R2. repeat split; auto. apply Hiff2. auto.
Qed.

(** Transport to substituted right-hand side *)

Lemma nat_HA_sub : forall i A A1 σ ρl ρ' ρ'σ,
  nat_HA i A A1 ρl ρ'σ -> {{ ⟦ σ ⟧s ρ' ↘ ρ'σ }} -> nat_HA i A {{{ A1[q σ] }}} ρl ρ'.
Proof.
  intros i A A1 σ ρl ρ' ρ'σ H Hs m m' Hm.
  destruct (H _ _ Hm) as (R & a & a1 & Ha & Ha1 & Hp).
  exists R, a, a1. repeat split; auto. apply (proj2 (nat_eval_q_sub_iff _ _ _ _ _ _ Hs)); auto.
Qed.

Lemma nat_HZ_sub : forall i A A1 MZ MZ1 σ ρl ρ' ρ'σ,
  nat_HZ i A A1 MZ MZ1 ρl ρ'σ -> {{ ⟦ σ ⟧s ρ' ↘ ρ'σ }} ->
  nat_HZ i A {{{ A1[q σ] }}} MZ {{{ MZ1[σ] }}} ρl ρ'.
Proof.
  intros i A A1 MZ MZ1 σ ρl ρ' ρ'σ H Hs.
  destruct H as (R & a & a1 & mz & mz1 & Ha & Ha1 & Hp & Hmz & Hmz1 & HR).
  exists R, a, a1, mz, mz1. repeat split; auto.
  - apply (proj2 (nat_eval_q_sub_iff _ _ _ _ _ _ Hs)); auto.
  - apply (proj2 (nat_eval_sub_iff _ _ _ _ _ Hs)); auto.
Qed.

Lemma nat_HS_sub : forall i A A1 MS MS1 σ ρl ρ' ρ'σ,
  nat_HS i A A1 MS MS1 ρl ρ'σ -> {{ ⟦ σ ⟧s ρ' ↘ ρ'σ }} ->
  nat_HS i A {{{ A1[q σ] }}} MS {{{ MS1[q (q σ)] }}} ρl ρ'.
Proof.
  intros i A A1 MS MS1 σ ρl ρ' ρ'σ H Hs m m' a a' R r r' Hm Ha Ha' Hp HR.
  apply (proj1 (nat_eval_q_sub_iff _ _ _ _ _ _ Hs)) in Ha'.
  destruct (H _ _ _ _ _ _ _ Hm Ha Ha' Hp HR) as (ms & ms1 & b & b1 & R' & Hms & Hms1 & Hb & Hb1 & Hp' & HR').
  exists ms, ms1, b, b1, R'. repeat split; auto.
  - apply (proj2 (nat_eval_qq_sub_iff _ _ _ _ _ _ _ Hs)); auto.
  - apply (proj2 (nat_eval_q_sub_iff _ _ _ _ _ _ Hs)); auto.
Qed.

Lemma nat_rel_typ_nat : forall ρ ρ', rel_typ 0 a_nat ρ a_nat ρ' per_nat.
Proof. intros. exists d_nat, d_nat. split; [constructor|split; [constructor|apply pue_nat_intro]]. Qed.

(** The rules *)

Lemma sem_wf_nat : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨ ℕ : Type@0 }} ).
Proof.
  intros Γ H. apply sem_typ_intro; [exact H|].
  intros ρ ρ' _. exists per_nat.
  apply nat_rel_typ_nat.
Qed.

Lemma sem_wf_zero : `( {{ ⊨ Γ }} ->
     {{ Γ ⊨ zero : ℕ }} ).
Proof.
  intros Γ H. split; [exact H|].
  exists 0. intros ρ ρ' _. exists per_nat. split.
  - apply nat_rel_typ_nat.
  - exists d_zero, d_zero. repeat split; try constructor.
Qed.

Lemma sem_wf_exp_eq_succ_cong : `( {{ Γ ⊨ M ≈ M' : ℕ }} ->
     {{ Γ ⊨ succ M ≈ succ M' : ℕ }} ).
Proof.
  intros Γ M M' H. split; [apply H|].
  exists 0. intros ρ ρ' Hr. destruct (nat_get_nat _ _ _ _ _ H Hr) as (m & m' & Hm & Hm' & Hn).
  exists per_nat. split.
  - apply nat_rel_typ_nat.
  - exists (d_succ m), (d_succ m'). repeat split; try constructor; auto.
Qed.

Lemma sem_wf_succ : `( {{ Γ ⊨ M : ℕ }} ->
     {{ Γ ⊨ succ M : ℕ }} ).
Proof. intros Γ M H. apply sem_wf_exp_eq_succ_cong. exact H. Qed.

Lemma sem_wf_exp_eq_nat_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Γ ⊨ ℕ[σ] ≈ ℕ : Type@0 }} ).
Proof.
  intros Γ σ Δ [Hok [_ Hs]]. apply sem_typ_intro; [exact Hok|].
  intros ρ ρ' Hr. destruct (Hs _ _ Hr) as (ρσ & ρ'σ & H1 & H2 & H3).
  exists per_nat. exists d_nat, d_nat. repeat split.
  - econstructor; [exact H1 | constructor].
  - constructor.
  - apply pue_nat_intro.
Qed.

Lemma sem_wf_exp_eq_zero_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Γ ⊨ zero[σ] ≈ zero : ℕ }} ).
Proof.
  intros Γ σ Δ [Hok [_ Hs]]. split; [exact Hok|].
  exists 0. intros ρ ρ' Hr. destruct (Hs _ _ Hr) as (ρσ & ρ'σ & H1 & H2 & H3).
  exists per_nat. split.
  - apply nat_rel_typ_nat.
  - exists d_zero, d_zero. repeat split; try constructor.
    econstructor; [exact H1 | constructor].
Qed.

Lemma sem_wf_exp_eq_succ_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ M : ℕ }} ->
     {{ Γ ⊨ (succ M)[σ] ≈ succ (M[σ]) : ℕ }} ).
Proof.
  intros Γ σ Δ M [Hok [_ Hs]] HM. split; [exact Hok|]. exists 0.
  intros ρ ρ' Hr. destruct (Hs _ _ Hr) as (ρσ & ρ'σ & H1 & H2 & H3).
  destruct (nat_get_nat _ _ _ _ _ HM H3) as (m & m' & Hm & Hm' & Hn).
  exists per_nat. split.
  - apply nat_rel_typ_nat.
  - exists (d_succ m), (d_succ m'). repeat split; auto.
    + econstructor; [exact H1 | constructor; exact Hm].
    + constructor. econstructor; [exact H2 | exact Hm'].
    + constructor. auto.
Qed.

Lemma sem_wf_exp_eq_natrec_cong : `( {{ Γ, ℕ ⊨ A : Type@i }} ->
     {{ Γ, ℕ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ ⊨ MZ ≈ MZ' : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊨ MS ≈ MS' : A[Wk∘Wk,,succ #1] }} ->
     {{ Γ ⊨ M ≈ M' : ℕ }} ->
     {{ Γ ⊨ rec M return A | zero -> MZ | succ -> MS end ≈ rec M' return A' | zero -> MZ' | succ -> MS' end : A[Id,,M] }} ).
Proof.
  intros Γ A i A' MZ MZ' MS MS' M M' hA hAA' hZ hS hM.
  split; [apply hM|]. exists i.
  intros ρ ρ' Hr.
  destruct (nat_get_nat _ _ _ _ _ hM Hr) as (m & m' & Hm & Hm' & Hn).
  pose proof (HAA := nat_get_HA _ _ _ _ _ _ Hr hA).
  pose proof (HA := nat_get_HA _ _ _ _ _ _ Hr hAA').
  pose proof (HZ := nat_get_HZ _ _ _ _ _ _ _ _ Hr HA hZ).
  pose proof (HS := nat_get_HS _ _ _ _ _ _ _ _ Hr HAA HA hS).
  destruct (nat_rec_main _ _ _ _ _ _ _ _ _ HA HZ HS _ _ Hn) as (r & r' & a1 & a1' & R & Hr1 & Hr1' & Ha1 & Ha1' & Hp1 & HR1).
  destruct (nat_get_nat _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ hM) Hr) as (m1 & m'' & Hm1 & Hm'' & Hn1).
  assert (m1 = m) by (eapply eval_exp_det; eauto). subst m1.
  destruct (HAA _ _ Hn1) as (R0 & a0 & a0'' & Ha0 & Ha0'' & Hp0).
  assert (a0 = a1) by (eapply eval_exp_det; eauto). subst a0.
  assert (Hiff := nat_lirr _ _ _ _ _ _ _ Hp1 Hp0).
  exists R0. split.
  - exists a1, a0''.
    split; [apply nat_eval_idext_iff; eauto|].
    split; [apply nat_eval_idext_iff; eauto|exact Hp0].
  - exists r, r'. repeat split.
    + econstructor; eauto.
    + econstructor; eauto.
    + apply Hiff. auto.
Qed.

Lemma sem_wf_natrec : `( {{ Γ, ℕ ⊨ A : Type@i }} ->
     {{ Γ ⊨ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊨ MS : A[Wk∘Wk,,succ #1] }} ->
     {{ Γ ⊨ M : ℕ }} ->
     {{ Γ ⊨ rec M return A | zero -> MZ | succ -> MS end : A[Id,,M] }} ).
Proof.
  intros Γ A i MZ MS M hA hZ hS hM.
  eapply sem_wf_exp_eq_natrec_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_nat_beta_zero : `( {{ Γ, ℕ ⊨ A : Type@i }} ->
     {{ Γ ⊨ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊨ MS : A[Wk∘Wk,,succ #1] }} ->
     {{ Γ ⊨ rec zero return A | zero -> MZ | succ -> MS end ≈ MZ : A[Id,,zero] }} ).
Proof.
  intros Γ A i MZ MS hA hZ hS.
  split; [apply hZ|].
  destruct hZ as [_ [i0 H]]. exists i0.
  intros ρ ρ' Hr.
  destruct (H ρ ρ' Hr) as (R & Htyp & (mz & mz' & Hmz & Hmz' & HR)).
  exists R. split; [exact Htyp|].
  exists mz, mz'. repeat split; auto.
  eapply eval_exp_natrec; [constructor | constructor; exact Hmz].
Qed.

Lemma sem_wf_exp_eq_nat_beta_succ : `( {{ Γ, ℕ ⊨ A : Type@i }} ->
     {{ Γ ⊨ MZ : A[Id,,zero] }} ->
     {{ Γ, ℕ, A ⊨ MS : A[Wk∘Wk,,succ #1] }} ->
     {{ Γ ⊨ M : ℕ }} ->
     {{ Γ ⊨ rec succ M return A | zero -> MZ | succ -> MS end ≈ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] : A[Id,,succ M] }} ).
Proof.
  intros Γ A i MZ MS M hA hZ hS hM.
  split; [apply hM|]. exists i.
  intros ρ ρ' Hr.
  destruct (nat_get_nat _ _ _ _ _ hM Hr) as (m & m' & Hm & Hm' & Hn).
  pose proof (HA := nat_get_HA _ _ _ _ _ _ Hr hA).
  pose proof (HZ := nat_get_HZ _ _ _ _ _ _ _ _ Hr HA hZ).
  pose proof (HS := nat_get_HS _ _ _ _ _ _ _ _ Hr HA HA hS).
  destruct (nat_rec_main _ _ _ _ _ _ _ _ _ HA HZ HS _ _ Hn) as (r & r' & a1 & a1' & R & Hr1 & Hr1' & Ha1 & Ha1' & Hp1 & HR1).
  destruct (HS _ _ _ _ _ _ _ Hn Ha1 Ha1' Hp1 HR1) as (ms & ms' & b & b' & R' & Hms & Hms' & Hb & Hb' & Hp' & HR').
  exists R'. split.
  - exists b, b'. repeat split; auto.
    + apply nat_eval_idext_iff. exists (d_succ m). split; [constructor; auto | auto].
    + apply nat_eval_idext_iff. exists (d_succ m'). split; [constructor; auto | auto].
  - exists ms, ms'. repeat split; auto.
    + eapply eval_exp_natrec; [constructor; exact Hm|].
      eapply eval_natrec_succ; eauto.
    + apply nat_eval_idext2_iff. exists m', r'. repeat split; auto.
      eapply eval_exp_natrec; eauto.
Qed.

Lemma sem_wf_exp_eq_natrec_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ, ℕ ⊨ A : Type@i }} ->
     {{ Δ ⊨ MZ : A[Id,,zero] }} ->
     {{ Δ, ℕ, A ⊨ MS : A[Wk∘Wk,,succ #1] }} ->
     {{ Δ ⊨ M : ℕ }} ->
     {{ Γ ⊨ rec M return A | zero -> MZ | succ -> MS end[σ] ≈ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }} ).
Proof.
  intros Γ σ Δ A i MZ MS M [Hok [_ Hs]] hA hZ hS hM.
  split; [exact Hok|]. exists i.
  intros ρ ρ' Hr. destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hσ & Hσ' & Hrel).
  destruct (nat_get_nat _ _ _ _ _ hM Hrel) as (m & m' & Hm & Hm' & Hn).
  pose proof (HA := nat_get_HA _ _ _ _ _ _ Hrel hA).
  pose proof (HZ := nat_get_HZ _ _ _ _ _ _ _ _ Hrel HA hZ).
  pose proof (HS := nat_get_HS _ _ _ _ _ _ _ _ Hrel HA HA hS).
  pose proof (HA' := nat_HA_sub _ _ _ _ _ _ _ HA Hσ').
  pose proof (HZ' := nat_HZ_sub _ _ _ _ _ _ _ _ _ HZ Hσ').
  pose proof (HS' := nat_HS_sub _ _ _ _ _ _ _ _ _ HS Hσ').
  destruct (nat_rec_main _ _ _ _ _ _ _ _ _ HA' HZ' HS' _ _ Hn) as (r & r' & a1 & a1' & R & Hr1 & Hr1' & Ha1 & Ha1' & Hp1 & HR1).
  destruct (HA _ _ Hn) as (R0 & a0 & a0'' & Ha0 & Ha0'' & Hp0).
  assert (a0 = a1) by (eapply eval_exp_det; eauto). subst a0.
  assert (Hiff := nat_lirr _ _ _ _ _ _ _ Hp1 Hp0).
  exists R0. split.
  - exists a1, a0''. repeat split; auto.
    + econstructor; [|exact Ha1]. econstructor; [exact Hσ|]. eapply nat_eval_sub_iff; eauto.
    + econstructor; [|exact Ha0'']. econstructor; [exact Hσ'|]. eapply nat_eval_sub_iff; eauto.
  - exists r, r'. repeat split.
    + econstructor; [exact Hσ|]. eapply eval_exp_natrec; eauto.
    + eapply eval_exp_natrec; [eapply nat_eval_sub_iff; eauto | exact Hr1'].
    + apply Hiff. auto.
Qed.


(** ** Helpers for Pi-types (prefix [pi_]) *)

Lemma pi_eval_q : forall σ ρ ρσ c,
  {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ q σ ⟧s ρ ↦ c ↘ ρσ ↦ c }}.
Proof.
  intros σ ρ ρσ c H. cbn.
  econstructor.
  - eapply eval_sub_compose; [apply eval_sub_weaken | exact H].
  - apply eval_exp_var.
Qed.

Lemma pi_eval_subst_intro : forall B N ρ n b,
  {{ ⟦ N ⟧ ρ ↘ n }} -> {{ ⟦ B ⟧ ρ ↦ n ↘ b }} -> {{ ⟦ B[Id,,N] ⟧ ρ ↘ b }}.
Proof.
  intros. econstructor; [|exact H0]. econstructor; [apply eval_sub_id | exact H].
Qed.

Lemma pi_eval_subst_inv : forall B N ρ b,
  {{ ⟦ B[Id,,N] ⟧ ρ ↘ b }} -> exists n, {{ ⟦ N ⟧ ρ ↘ n }} /\ {{ ⟦ B ⟧ ρ ↦ n ↘ b }}.
Proof.
  intros B N ρ b H. inversion H; subst.
  match goal with H1 : eval_sub _ _ _ |- _ => inversion H1; subst end.
  match goal with H2 : eval_sub a_id _ _ |- _ => inversion H2; subst end.
  eexists; split; eauto.
Qed.

Lemma pi_eval_pi_inv : forall A B ρ x,
  {{ ⟦ Π A B ⟧ ρ ↘ x }} -> exists a, {{ ⟦ A ⟧ ρ ↘ a }} /\ x = d_pi a ρ B.
Proof.
  intros A B ρ x H. inversion H; subst. eexists; split; eauto.
Qed.

Lemma pi_eval_app_inv : forall M N ρ r,
  {{ ⟦ M N ⟧ ρ ↘ r }} -> exists m n, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ N ⟧ ρ ↘ n }} /\ {{ $| m & n |↘ r }}.
Proof.
  intros M N ρ r H. inversion H; subst. eexists; eexists; eauto.
Qed.

(** relations for the same pair of types are extensionally equal, at any levels *)
Lemma pi_irrel : forall i j R R' a a',
  pue i R a a' -> pue j R' a a' -> rel_iff R R'.
Proof.
  intros i j R R' a a' H1 H2.
  assert (H1' : pue (Nat.max i j) R a a') by (eapply pue_cumu; [apply Nat.le_max_l | exact H1]).
  assert (H2' : pue (Nat.max i j) R' a a') by (eapply pue_cumu; [apply Nat.le_max_r | exact H2]).
  destruct (pue_left_irrel _ _ _ _ _ _ H1' H2') as [H _]. exact H.
Qed.

Lemma pi_irrel_R : forall i j R R' a a' c c',
  pue i R a a' -> pue j R' a a' -> R c c' -> R' c c'.
Proof.
  intros i j R R' a a' c c' H1 H2 H3. apply (pi_irrel _ _ _ _ _ _ H1 H2). exact H3.
Qed.

Lemma pi_eval_pi_intro : forall A B ρ a,
  {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ Π A B ⟧ ρ ↘ ^(d_pi a ρ B) }}.
Proof. intros. constructor; auto. Qed.

(** domain part of a Pi formation *)
Lemma pi_dom : forall Γ A A' i,
  {{ Γ ⊨ A : Type@i }} -> {{ Γ ⊨ A ≈ A' : Type@i }} ->
  forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists a a' inR, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ pue i inR a a' /\
    (forall c c', inR c c' -> ctx_rel (A :: Γ) d{{{ ρ ↦ c }}} d{{{ ρ' ↦ c' }}}).
Proof.
  intros Γ A A' i HA HAA' ρ ρ' Hr.
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H0].
  destruct (sem_typ_inv _ _ _ _ HAA') as [_ H1].
  destruct (H0 _ _ Hr) as (R0 & a0 & a0' & Ha0 & Ha0' & Hp0).
  destruct (H1 _ _ Hr) as (R1 & a & a' & Ha & Ha' & Hp1).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  exists a, a', R1. split; [exact Ha|]. split; [exact Ha'|]. split; [exact Hp1|].
  intros x x' Hc. eapply ctx_rel_extend; [exact Hr | exact Ha0 | exact Ha0' | exact Hp0 |].
  destruct (pue_left_irrel _ _ _ _ _ _ Hp0 Hp1) as [Hi _]. apply Hi. exact Hc.
Qed.

Lemma pi_form : forall Γ A A' B B' i,
  {{ Γ ⊨ A : Type@i }} -> {{ Γ ⊨ A ≈ A' : Type@i }} -> {{ Γ, A ⊨ B ≈ B' : Type@i }} ->
  forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists a a' R, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ pue i R (d_pi a ρ B) (d_pi a' ρ' B').
Proof.
  intros Γ A A' B B' i HA HAA' HB ρ ρ' Hr.
  destruct (pi_dom _ _ _ _ HA HAA' _ _ Hr) as (a & a' & inR & Ha & Ha' & Hp & Hext).
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct (pue_pi_intro i a a' B B' ρ ρ' inR Hp) as (R & HR & _).
  - intros c c' Hc. destruct (HB' _ _ (Hext _ _ Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
    exists b, b', R0. auto.
  - exists a, a', R. auto.
Qed.

Lemma sem_wf_exp_eq_pi_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ B ≈ B' : Type@i }} ->
     {{ Γ ⊨ Π A B ≈ Π A' B' : Type@i }} ).
Proof.
  intros Γ A i A' B B' HA HAA' HB.
  assert (Hok : ctx_ok Γ) by (destruct HA as [Hok _]; exact Hok).
  apply sem_typ_intro; [exact Hok|].
  intros ρ ρ' Hr. destruct (pi_form _ _ _ _ _ _ HA HAA' HB _ _ Hr) as (a & a' & R & Ha & Ha' & Hp).
  exists R, (d_pi a ρ B), (d_pi a' ρ' B'). repeat split; auto using pi_eval_pi_intro.
Qed.

Lemma sem_wf_pi : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ Π A B : Type@i }} ).
Proof.
  intros. eapply sem_wf_exp_eq_pi_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_pi_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ (Π A B)[σ] ≈ Π A[σ] B[q σ] : Type@i }} ).
Proof.
  intros Γ σ Δ A i B Hσ HA HB.
  destruct Hσ as (Hok & HokΔ & Hσ).
  apply sem_typ_intro; [exact Hok|].
  intros ρ ρ' Hr.
  destruct (Hσ _ _ Hr) as (ρσ & ρ'σ & Hs & Hs' & Hrσ).
  destruct (sem_typ_inv _ _ _ _ HA) as [_ HA'].
  destruct (HA' _ _ Hrσ) as (inR & a & a' & Ha & Ha' & Hp).
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct (pue_pi_intro i a a' B {{{ B[q σ] }}} ρσ ρ' inR Hp) as (R & HR & _).
  - intros c c' Hc.
    destruct (HB' _ _ (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hrσ Ha Ha' Hp Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
    exists b, b', R0. repeat split; auto.
    econstructor; [apply pi_eval_q; exact Hs' | exact Hb'].
  - exists R, (d_pi a ρσ B), (d_pi a' ρ' {{{ B[q σ] }}}). repeat split; auto.
    + econstructor; [exact Hs | apply pi_eval_pi_intro; exact Ha].
    + apply pi_eval_pi_intro. econstructor; [exact Hs' | exact Ha'].
Qed.

Lemma pi_inv_ext : forall Γ A B M M',
  {{ Γ ⊨ M ≈ M' : Π A B }} ->
  exists j, forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists a a2 inR R m m',
    {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A ⟧ ρ' ↘ a2 }} /\ pue j inR a a2 /\
    pue j R (d_pi a ρ B) (d_pi a2 ρ' B) /\
    (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B ⟧ ρ' ↦ c' ↘ b' }} /\ pue j R0 b b') /\
    (forall f f', R f f' <-> forall c c', inR c c' ->
       exists r r' b b' R0, {{ $| f & c |↘ r }} /\ {{ $| f' & c' |↘ r' }} /\
                            {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B ⟧ ρ' ↦ c' ↘ b' }} /\ pue j R0 b b' /\ R0 r r') /\
    {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ' ↘ m' }} /\ R m m'.
Proof.
  intros Γ A B M M' [Hok [j H]]. exists j. intros ρ ρ' Hr.
  destruct (H _ _ Hr) as (R & (pa & pa' & Hpa & Hpa' & Hp) & (m & m' & Hm & Hm' & HR)).
  apply pi_eval_pi_inv in Hpa as (a & Ha & ->).
  apply pi_eval_pi_inv in Hpa' as (a2 & Ha2 & ->).
  destruct (pue_pi_inv _ _ _ _ _ _ Hp) as (a' & B' & ρ'' & inR & Heq & Hin & Hcod & Hchar).
  inversion Heq; subst.
  exists a, a', inR, R, m, m'. exact (conj Ha (conj Ha2 (conj Hin (conj Hp (conj Hcod (conj Hchar (conj Hm (conj Hm' HR)))))))).
Qed.

(** the type of a well-typed term lives in some universe *)
Lemma pi_typ_of_exp : forall Γ M M' B,
  {{ Γ ⊨ M ≈ M' : B }} -> exists j, {{ Γ ⊨ B : Type@j }}.
Proof.
  intros Γ M M' B [Hok [j H]]. exists j.
  apply sem_typ_intro; [exact Hok|].
  intros ρ ρ' Hr. destruct (H _ _ Hr) as (R & Hty & _). exists R. exact Hty.
Qed.

Lemma sem_wf_exp_eq_app_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : Π A B }} ->
     {{ Γ ⊨ N ≈ N' : A }} ->
     {{ Γ ⊨ M N ≈ M' N' : B[Id,,N] }} ).
Proof.
  intros Γ A i B M M' N N' HA HB HM HN.
  assert (Hok : ctx_ok Γ) by (destruct HA as [Hok _]; exact Hok).
  split; [exact Hok|].
  destruct (pi_inv_ext _ _ _ _ _ HM) as [j Hj].
  pose proof HN as HNc. destruct HN as [_ [k HN0]].
  destruct (sem_exp_eq_refl_l _ _ _ _ HNc) as [_ [k2 HN1]].
  exists j.
  intros ρ ρ' Hr.
  destruct (Hj _ _ Hr) as
    (a & a2 & inR & R & m & m' & Ha & Ha2 & Hin & Hp & Hcod & Hchar & Hm & Hm' & HR).
  destruct (HN0 _ _ Hr) as (RA & (a1 & a1' & Ha1 & Ha1' & Hp1) & (n & n' & Hn & Hn' & HRn)).
  assert (a1 = a) by (eapply eval_exp_det; eauto). subst a1.
  assert (a1' = a2) by (eapply eval_exp_det; eauto). subst a1'.
  destruct (HN1 _ _ Hr) as (RA2 & (a3 & a3' & Ha3 & Ha3' & Hp3) & (n3 & n2 & Hn3 & Hn2 & HRn2)).
  assert (a3 = a) by (eapply eval_exp_det; eauto). subst a3.
  assert (a3' = a2) by (eapply eval_exp_det; eauto). subst a3'.
  assert (n3 = n) by (eapply eval_exp_det; eauto). subst n3.
  assert (Hin1 : inR n n') by exact (pi_irrel_R _ _ _ _ _ _ _ _ Hp1 Hin HRn).
  assert (Hin2 : inR n n2) by exact (pi_irrel_R _ _ _ _ _ _ _ _ Hp3 Hin HRn2).
  destruct ((proj1 (Hchar _ _) HR) _ _ Hin1) as (r & r' & b & b' & R0 & Hr1 & Hr2 & Hb & Hb' & Hp0 & HR0).
  destruct (Hcod _ _ Hin2) as (b0 & b2 & R1 & Hb0 & Hb2 & Hp1').
  assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
  destruct (pue_left_irrel _ _ _ _ _ _ Hp1' Hp0) as [Hiff _].
  exists R1. split.
  - exists b, b2. split; [eapply pi_eval_subst_intro; eauto | split; [eapply pi_eval_subst_intro; eauto | exact Hp1']].
  - exists r, r'. repeat split.
    + eapply eval_exp_app; eauto.
    + eapply eval_exp_app; eauto.
    + apply Hiff. exact HR0.
Qed.

Lemma sem_wf_app : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : Π A B }} ->
     {{ Γ ⊨ N : A }} ->
     {{ Γ ⊨ M N : B[Id,,N] }} ).
Proof.
  intros. eapply sem_wf_exp_eq_app_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_app_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Δ ⊨ M : Π A B }} ->
     {{ Δ ⊨ N : A }} ->
     {{ Γ ⊨ (M N)[σ] ≈ M[σ] N[σ] : B[σ,,N[σ]] }} ).
Proof.
  intros Γ σ Δ A i B M N Hσ HA HB HM HN.
  pose proof (sem_wf_app _ _ _ _ _ _ HA HB HM HN) as HApp.
  destruct Hσ as (Hok & HokΔ & Hσ).
  split; [exact Hok|].
  destruct HApp as [_ [i' HApp]]. exists i'.
  intros ρ ρ' Hr.
  destruct (Hσ _ _ Hr) as (ρσ & ρ'σ & Hs & Hs' & Hrσ).
  destruct (HApp _ _ Hrσ) as (R & (b & b2 & Hb & Hb2 & Hp) & (r & r' & Hr1 & Hr2 & HR)).
  destruct (pi_eval_subst_inv _ _ _ _ Hb) as (n & Hn & Hbn).
  destruct (pi_eval_subst_inv _ _ _ _ Hb2) as (n2 & Hn2 & Hb2n).
  destruct (pi_eval_app_inv _ _ _ _ Hr2) as (m' & n' & Hm' & Hn' & Happ').
  assert (n' = n2) by (eapply eval_exp_det; eauto). subst n'.
  exists R. split.
  - exists b, b2. split; [|split; [|exact Hp]].
    + eapply eval_exp_sub; [eapply eval_sub_extend; [exact Hs | eapply eval_exp_sub; eauto] | exact Hbn].
    + eapply eval_exp_sub; [eapply eval_sub_extend; [exact Hs' | eapply eval_exp_sub; eauto] | exact Hb2n].
  - exists r, r'. split; [|split; [|exact HR]].
    + eapply eval_exp_sub; eauto.
    + eapply eval_exp_app; [eapply eval_exp_sub; eauto | eapply eval_exp_sub; eauto | exact Happ'].
Qed.

Lemma sem_wf_exp_eq_pi_beta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ, A ⊨ M : B }} ->
     {{ Γ ⊨ N : A }} ->
     {{ Γ ⊨ (λ A M) N ≈ M[Id,,N] : B[Id,,N] }} ).
Proof.
  intros Γ A i B M N HA HB HM HN.
  assert (Hok : ctx_ok Γ) by (destruct HA as [Hok _]; exact Hok).
  split; [exact Hok|]. exists i.
  intros ρ ρ' Hr.
  destruct HN as [_ [k HN0]].
  destruct (HN0 _ _ Hr) as (RA & (a & a2 & Ha & Ha2 & Hp1) & (n & n2 & Hn & Hn2 & HRn)).
  assert (Hext := ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hr Ha Ha2 Hp1 HRn).
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct (HB' _ _ Hext) as (RB & b & b2 & Hb & Hb2 & HpB).
  destruct HM as [_ [i2 HM0]].
  destruct (HM0 _ _ Hext) as (R2 & (b0 & b20 & Hb0 & Hb20 & Hp2) & (m & m2 & Hm & Hm2 & HR2)).
  assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
  assert (b20 = b2) by (eapply eval_exp_det; eauto). subst b20.
  exists RB. split.
  - exists b, b2. split; [|split; [|exact HpB]];
      eapply pi_eval_subst_intro; eauto.
  - exists m, m2. split; [|split].
    + eapply eval_exp_app; [apply eval_exp_fn | exact Hn | apply eval_app_fn; exact Hm].
    + eapply eval_exp_sub; [eapply eval_sub_extend; [apply eval_sub_id | exact Hn2] | exact Hm2].
    + eapply pi_irrel_R; [exact Hp2 | exact HpB | exact HR2].
Qed.

Lemma sem_wf_exp_eq_pi_eta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : Π A B }} ->
     {{ Γ ⊨ M ≈ λ A (M[Wk] #0) : Π A B }} ).
Proof.
  intros Γ A i B M HA HB HM.
  assert (Hok : ctx_ok Γ) by (destruct HA as [Hok _]; exact Hok).
  split; [exact Hok|].
  destruct (pi_inv_ext _ _ _ _ _ HM) as [j Hj]. exists j.
  intros ρ ρ' Hr.
  destruct (Hj _ _ Hr) as
    (a & a2 & inR & R & m & m2 & Ha & Ha2 & Hin & Hp & Hcod & Hchar & Hm & Hm2 & HR).
  exists R. split.
  - exists (d_pi a ρ B), (d_pi a2 ρ' B). split; [|split; [|exact Hp]];
      apply pi_eval_pi_intro; auto.
  - exists m, (d_fn ρ' {{{ M[Wk] #0 }}}). split; [exact Hm|split; [apply eval_exp_fn|]].
    apply (proj2 (Hchar _ _)). intros c c' Hc.
    destruct ((proj1 (Hchar _ _) HR) _ _ Hc) as (r & r2 & b & b' & R0 & Hr1 & Hr2 & Hb & Hb' & Hp0 & HR0).
    exists r, r2, b, b', R0. repeat split; auto.
    apply eval_app_fn. eapply eval_exp_app.
    + eapply eval_exp_sub; [apply eval_sub_weaken | exact Hm2].
    + apply eval_exp_var.
    + exact Hr2.
Qed.

(** [fn] rules, with an explicit universe level [j] for [B] *)

Lemma pi_fn_cong_aux : forall Γ A i B j M M' A',
  {{ Γ ⊨ A : Type@i }} ->
  {{ Γ, A ⊨ B : Type@j }} ->
  {{ Γ, A ⊨ M ≈ M' : B }} ->
  {{ Γ ⊨ λ A M ≈ λ A' M' : Π A B }}.
Proof.
  intros Γ A i B j M M' A' HA HB HM.
  assert (Hok : ctx_ok Γ) by (destruct HA as [Hok _]; exact Hok).
  split; [exact Hok|]. exists (Nat.max i j).
  intros ρ ρ' Hr.
  destruct (pi_dom _ _ _ _ HA HA _ _ Hr) as (a & a2 & inR & Ha & Ha2 & Hp & Hext).
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct HM as [_ [i2 HM0]].
  assert (Hp' : pue (Nat.max i j) inR a a2) by (eapply pue_cumu; [apply Nat.le_max_l | exact Hp]).
  destruct (pue_pi_intro (Nat.max i j) a a2 B B ρ ρ' inR Hp') as (R & HR & Hchar).
  - intros c c' Hc. destruct (HB' _ _ (Hext _ _ Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
    exists b, b', R0. split; [exact Hb|split; [exact Hb'|]].
    eapply pue_cumu; [apply Nat.le_max_r | exact Hp0].
  - exists R. split.
    + exists (d_pi a ρ B), (d_pi a2 ρ' B). split; [|split; [|exact HR]];
        apply pi_eval_pi_intro; auto.
    + exists (d_fn ρ M), (d_fn ρ' M'). split; [apply eval_exp_fn|split; [apply eval_exp_fn|]].
      apply (proj2 (Hchar _ _)). intros c c' Hc.
      destruct (HM0 _ _ (Hext _ _ Hc)) as (R2 & (b0 & b20 & Hb0 & Hb20 & Hp2) & (m & m2 & Hm & Hm2 & HR2)).
      destruct (HB' _ _ (Hext _ _ Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
      assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
      assert (b20 = b') by (eapply eval_exp_det; eauto). subst b20.
      exists m, m2, b, b', R0. repeat split; auto.
      * apply eval_app_fn; exact Hm.
      * apply eval_app_fn; exact Hm2.
      * eapply pue_cumu; [apply Nat.le_max_r | exact Hp0].
      * eapply pi_irrel_R; [exact Hp2 | exact Hp0 | exact HR2].
Qed.

Lemma pi_fn_sub_aux : forall Γ σ Δ A i B j M,
  {{ Γ ⊨s σ : Δ }} ->
  {{ Δ ⊨ A : Type@i }} ->
  {{ Δ, A ⊨ B : Type@j }} ->
  {{ Δ, A ⊨ M : B }} ->
  {{ Γ ⊨ (λ A M)[σ] ≈ λ A[σ] M[q σ] : (Π A B)[σ] }}.
Proof.
  intros Γ σ Δ A i B j M Hσ HA HB HM.
  destruct Hσ as (Hok & HokΔ & Hσ).
  split; [exact Hok|]. exists (Nat.max i j).
  intros ρ ρ' Hr.
  destruct (Hσ _ _ Hr) as (ρσ & ρ'σ & Hs & Hs' & Hrσ).
  destruct (pi_dom _ _ _ _ HA HA _ _ Hrσ) as (a & a2 & inR & Ha & Ha2 & Hp & Hext).
  destruct (sem_typ_inv _ _ _ _ HB) as [_ HB'].
  destruct HM as [_ [i2 HM0]].
  assert (Hp' : pue (Nat.max i j) inR a a2) by (eapply pue_cumu; [apply Nat.le_max_l | exact Hp]).
  destruct (pue_pi_intro (Nat.max i j) a a2 B B ρσ ρ'σ inR Hp') as (R & HR & Hchar).
  - intros c c' Hc. destruct (HB' _ _ (Hext _ _ Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
    exists b, b', R0. split; [exact Hb|split; [exact Hb'|]].
    eapply pue_cumu; [apply Nat.le_max_r | exact Hp0].
  - exists R. split.
    + exists (d_pi a ρσ B), (d_pi a2 ρ'σ B). split; [|split; [|exact HR]];
        eapply eval_exp_sub; [exact Hs | apply pi_eval_pi_intro; auto | exact Hs' | apply pi_eval_pi_intro; auto].
    + exists (d_fn ρσ M), (d_fn ρ' {{{ M[q σ] }}}). split; [|split].
      * eapply eval_exp_sub; [exact Hs | apply eval_exp_fn].
      * apply eval_exp_fn.
      * apply (proj2 (Hchar _ _)). intros c c' Hc.
        destruct (HM0 _ _ (Hext _ _ Hc)) as (R2 & (b0 & b20 & Hb0 & Hb20 & Hp2) & (m & m2 & Hm & Hm2 & HR2)).
        destruct (HB' _ _ (Hext _ _ Hc)) as (R0 & b & b' & Hb & Hb' & Hp0).
        assert (b0 = b) by (eapply eval_exp_det; eauto). subst b0.
        assert (b20 = b') by (eapply eval_exp_det; eauto). subst b20.
        exists m, m2, b, b', R0. repeat split; auto.
        -- apply eval_app_fn; exact Hm.
        -- apply eval_app_fn. eapply eval_exp_sub; [apply pi_eval_q; exact Hs' | exact Hm2].
        -- eapply pue_cumu; [apply Nat.le_max_r | exact Hp0].
        -- eapply pi_irrel_R; [exact Hp2 | exact Hp0 | exact HR2].
Qed.

Lemma sem_wf_exp_eq_fn_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ M ≈ M' : B }} ->
     {{ Γ ⊨ λ A M ≈ λ A' M' : Π A B }} ).
Proof.
  intros Γ A i A' M M' B HA HAA' HM.
  destruct (pi_typ_of_exp _ _ _ _ HM) as [j HB].
  eapply pi_fn_cong_aux; eauto.
Qed.

Lemma sem_wf_fn : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ M : B }} ->
     {{ Γ ⊨ λ A M : Π A B }} ).
Proof.
  intros. eapply sem_wf_exp_eq_fn_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_fn_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ M : B }} ->
     {{ Γ ⊨ (λ A M)[σ] ≈ λ A[σ] M[q σ] : (Π A B)[σ] }} ).
Proof.
  intros Γ σ Δ A i M B Hσ HA HM.
  destruct (pi_typ_of_exp _ _ _ _ HM) as [j HB].
  eapply pi_fn_sub_aux; eauto.
Qed.


Lemma sig_inv_sub : forall M σ ρ m, {{ ⟦ M[σ] ⟧ ρ ↘ m }} ->
  exists ρσ, {{ ⟦ σ ⟧s ρ ↘ ρσ }} /\ {{ ⟦ M ⟧ ρσ ↘ m }}.
Proof. intros M σ ρ m H. inversion H; subst. eauto. Qed.

Lemma sig_inv_fst : forall M ρ r, {{ ⟦ fst M ⟧ ρ ↘ r }} ->
  exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ π₁ m ↘ r }}.
Proof. intros M ρ r H. inversion H; subst. eauto. Qed.

Lemma sig_inv_snd : forall M ρ r, {{ ⟦ snd M ⟧ ρ ↘ r }} ->
  exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ π₂ m ↘ r }}.
Proof. intros M ρ r H. inversion H; subst. eauto. Qed.

Lemma sig_inv_pair : forall M A N B ρ x, {{ ⟦ ⟨ M : A ; N : B ⟩ ⟧ ρ ↘ x }} ->
  exists m n, x = d_pair m n /\ {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ N ⟧ ρ ↘ n }}.
Proof. intros M A N B ρ x H. inversion H; subst. eauto. Qed.

Lemma sig_inv_sigma : forall A B ρ x, {{ ⟦ Σ A B ⟧ ρ ↘ x }} ->
  exists a, {{ ⟦ A ⟧ ρ ↘ a }} /\ x = d_sigma a ρ B.
Proof. intros A B ρ x H. inversion H; subst. eauto. Qed.

Lemma sig_eval_inst : forall B M ρ m b, {{ ⟦ M ⟧ ρ ↘ m }} -> {{ ⟦ B ⟧ ρ ↦ m ↘ b }} ->
  {{ ⟦ B[Id,,M] ⟧ ρ ↘ b }}.
Proof.
  intros. eapply eval_exp_sub; [|eassumption].
  apply eval_sub_extend; [apply eval_sub_id | assumption].
Qed.

Lemma sig_inv_inst : forall B M ρ b, {{ ⟦ B[Id,,M] ⟧ ρ ↘ b }} ->
  exists m, {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ B ⟧ ρ ↦ m ↘ b }}.
Proof.
  intros B M ρ b H. inversion H; subst.
  repeat match goal with Hs : eval_sub _ _ _ |- _ => inversion Hs; subst; clear Hs end.
  eauto.
Qed.

Lemma sig_eval_q : forall σ ρ ρσ c, {{ ⟦ σ ⟧s ρ ↘ ρσ }} ->
  {{ ⟦ q σ ⟧s ρ ↦ c ↘ ρσ ↦ c }}.
Proof.
  intros. simpl. apply eval_sub_extend.
  - eapply eval_sub_compose; [apply eval_sub_weaken | simpl; assumption].
  - apply eval_exp_var.
Qed.

Lemma sig_iff_l : forall i j R R' a a1 a2, pue i R a a1 -> pue j R' a a2 -> rel_iff R R'.
Proof.
  intros i j R R' a a1 a2 H1 H2.
  assert (H1' : pue (Nat.max i j) R a a1) by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (H2' : pue (Nat.max i j) R' a a2) by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ H1' H2') as [? _]. auto.
Qed.

Lemma sig_inv : forall j R a ρ B a' ρ' B',
  pue j R (d_sigma a ρ B) (d_sigma a' ρ' B') ->
  exists inR, pue j inR a a' /\
    (forall p p', R p p' <-> exists x x' y y' b b' R0,
       {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
       inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ pue j R0 b b' /\ R0 y y').
Proof.
  intros j R a ρ B a' ρ' B' H.
  destruct (pue_sigma_inv _ _ _ _ _ _ H) as (a1 & B1 & ρ1 & inR & Heq & Hin & _ & Hchar).
  inversion Heq; subst. eauto.
Qed.

Lemma sig_formation : forall Γ A A' B B' i,
  {{ Γ ⊨ A ≈ A' : Type@i }} -> {{ Γ ⊨ A : Type@i }} -> {{ Γ, A ⊨ B ≈ B' : Type@i }} ->
  forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists a a' inR R, {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\ pue i inR a a' /\
    (forall c c', inR c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b') /\
    pue i R (d_sigma a ρ B) (d_sigma a' ρ' B') /\
    (forall p p', R p p' <-> exists x x' y y' b b' R0,
       {{ π₁ p ↘ x }} /\ {{ π₁ p' ↘ x' }} /\ {{ π₂ p ↘ y }} /\ {{ π₂ p' ↘ y' }} /\
       inR x x' /\ {{ ⟦ B ⟧ ρ ↦ x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↘ b' }} /\ pue i R0 b b' /\ R0 y y').
Proof.
  intros Γ A A' B B' i HAA' HA HB ρ ρ' Hr.
  destruct (sem_typ_inv _ _ _ _ HAA') as [_ H1].
  destruct (H1 _ _ Hr) as (R1 & a & a' & Ha & Ha' & Hp1).
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H2].
  destruct (H2 _ _ Hr) as (R2 & a2 & a2' & Ha2 & Ha2' & Hp2).
  assert (a2 = a) by (eapply eval_exp_det; eauto). subst a2.
  destruct (pue_left_irrel _ _ _ _ _ _ Hp2 Hp1) as [Hiff _].
  destruct (sem_typ_inv _ _ _ _ HB) as [_ H3].
  assert (Hcod : forall c c', R1 c c' -> exists b b' R0, {{ ⟦ B ⟧ ρ ↦ c ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b').
  { intros c c' Hc.
    assert (Hr' : ctx_rel (A :: Γ) d{{{ ρ ↦ c }}} d{{{ ρ' ↦ c' }}}).
    { eapply ctx_rel_extend; [exact Hr | exact Ha | exact Ha2' | exact Hp2 | apply Hiff; exact Hc]. }
    destruct (H3 _ _ Hr') as (R0 & b & b' & Hb & Hb' & Hp0).
    exists b, b', R0. auto. }
  destruct (pue_sigma_intro _ _ _ _ _ _ _ _ Hp1 Hcod) as (R & HR & Hchar).
  exists a, a', R1, R. refine (conj Ha (conj Ha' (conj Hp1 (conj Hcod (conj HR Hchar))))).
Qed.

Lemma sem_wf_exp_eq_sigma_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ B ≈ B' : Type@i }} ->
     {{ Γ ⊨ Σ A B ≈ Σ A' B' : Type@i }} ).
Proof.
  intros Γ A i A' B B' HA HAA' HB.
  apply sem_typ_intro.
  - exact (proj1 (sem_typ_inv _ _ _ _ HA)).
  - intros ρ ρ' Hr.
    destruct (sig_formation _ _ _ _ _ _ HAA' HA HB _ _ Hr) as (a & a' & inR & R & Ha & Ha' & _ & _ & HR & _).
    exists R, (d_sigma a ρ B), (d_sigma a' ρ' B'). repeat split; auto.
    + constructor; auto.
    + constructor; auto.
Qed.

Lemma sem_wf_sigma : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ Σ A B : Type@i }} ).
Proof.
  intros. eapply sem_wf_exp_eq_sigma_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_pair_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ, A ⊨ B ≈ B' : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ N ≈ N' : B[Id,,M] }} ->
     {{ Γ ⊨ ⟨ M : A ; N : B ⟩ ≈ ⟨ M' : A' ; N' : B' ⟩ : Σ A B }} ).
Proof.
  intros Γ A i A' B B' M M' N N' HA HAA' HB HM HN.
  destruct HM as [_ [j HM]]. destruct HN as [_ [l HN]].
  split; [exact (proj1 (sem_typ_inv _ _ _ _ HA))|]. exists i.
  intros ρ ρ' Hr.
  pose proof (sem_exp_eq_refl_l _ _ _ _ HB) as HB0.
  destruct (sig_formation _ _ _ _ _ _ HA HA HB0 _ _ Hr)
    as (a & a' & inR & R & Ha & Ha' & Hin & Hcod & HR & Hchar).
  destruct (HM ρ ρ' Hr) as (RM & (a1 & a1' & Ha1 & Ha1' & HpM) & (m & m' & Hm & Hm' & HRM)).
  assert (a1 = a) by (eapply eval_exp_det; eauto). subst a1.
  assert (a1' = a') by (eapply eval_exp_det; eauto). subst a1'.
  assert (Hinm : inR m m').
  { exact (proj1 (sig_iff_l _ _ _ _ _ _ _ HpM Hin m m') HRM). }
  destruct (HN ρ ρ' Hr) as (RN & (bn & bn' & Hbn & Hbn' & HpN) & (n & n' & Hn & Hn' & HRN)).
  apply sig_inv_inst in Hbn as (m1 & Hm1 & Hbn).
  assert (m1 = m) by (eapply eval_exp_det; eauto). subst m1.
  destruct (Hcod _ _ Hinm) as (b & b'' & RB & Hb & Hb'' & HpB).
  assert (b = bn) by (eapply eval_exp_det; eauto). subst b.
  assert (HRB : RB n n').
  { exact (proj1 (sig_iff_l _ _ _ _ _ _ _ HpN HpB n n') HRN). }
  exists R. split.
  - exists (d_sigma a ρ B), (d_sigma a' ρ' B). repeat split; auto; constructor; auto.
  - exists (d_pair m n), (d_pair m' n'). repeat split.
    + constructor; auto.
    + constructor; auto.
    + apply Hchar. exists m, m', n, n', bn, b'', RB.
      repeat split; auto; constructor.
Qed.

Lemma sem_wf_pair : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ N : B[Id,,M] }} ->
     {{ Γ ⊨ ⟨ M : A ; N : B ⟩ : Σ A B }} ).
Proof.
  intros. eapply sem_wf_exp_eq_pair_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_fst_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : Σ A B }} ->
     {{ Γ ⊨ fst M ≈ fst M' : A }} ).
Proof.
  intros Γ A i B M M' HA HB [Hok [j HM]].
  split; [exact Hok|]. exists j.
  intros ρ ρ' Hr.
  destruct (HM ρ ρ' Hr) as (R & (s & s' & Hs & Hs' & Hp) & (m & m' & Hm & Hm' & HR)).
  apply sig_inv_sigma in Hs as (a & Ha & ->).
  apply sig_inv_sigma in Hs' as (a' & Ha' & ->).
  destruct (sig_inv _ _ _ _ _ _ _ _ Hp) as (inR & Hin & Hchar).
  destruct (proj1 (Hchar _ _) HR) as (x & x' & y & y' & b & b' & R0 & H1 & H2 & H3 & H4 & Hx & Hb & Hb' & Hp0 & Hy).
  exists inR. split.
  - exists a, a'. auto.
  - exists x, x'. repeat split; auto; eapply eval_exp_fst; eauto.
Qed.

Lemma sem_wf_fst : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : Σ A B }} ->
     {{ Γ ⊨ fst M : A }} ).
Proof.
  intros. eapply sem_wf_exp_eq_fst_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_snd_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : Σ A B }} ->
     {{ Γ ⊨ snd M ≈ snd M' : B[Id,,fst M] }} ).
Proof.
  intros Γ A i B M M' HA HB HM.
  pose proof (sem_exp_eq_refl_l _ _ _ _ HM) as HM0.
  destruct HM as [Hok [j1 HM]], HM0 as [_ [j2 HM0]].
  split; [exact Hok|]. exists j2.
  intros ρ ρ' Hr.
  destruct (HM ρ ρ' Hr) as (R1 & (s & s' & Hs & Hs' & Hp1) & (m & m' & Hm & Hm' & HR1)).
  destruct (HM0 ρ ρ' Hr) as (R2 & (t & t' & Ht & Ht' & Hp2) & (m0 & m0' & Hm0 & Hm0' & HR2)).
  assert (t = s) by (eapply eval_exp_det; eauto). subst t.
  assert (t' = s') by (eapply eval_exp_det; eauto). subst t'.
  assert (m0 = m) by (eapply eval_exp_det; eauto). subst m0.
  apply sig_inv_sigma in Hs as (a & Ha & ->).
  apply sig_inv_sigma in Hs' as (a' & Ha' & ->).
  destruct (sig_inv _ _ _ _ _ _ _ _ Hp1) as (inR1 & Hin1 & Hchar1).
  destruct (sig_inv _ _ _ _ _ _ _ _ Hp2) as (inR2 & Hin2 & Hchar2).
  destruct (proj1 (Hchar1 _ _) HR1) as (x & x' & y & y' & b & b' & R0 & H1 & H2 & H3 & H4 & Hx & Hb & Hb' & Hp0 & Hy).
  destruct (proj1 (Hchar2 _ _) HR2) as (x2 & x2' & y2 & y2' & b2 & b2' & R0' & H1' & H2' & H3' & H4' & Hx2 & Hb2 & Hb2' & Hp0' & Hy2).
  assert (x2 = x) by (eapply eval_fst_det; eauto). subst x2.
  assert (b2 = b) by (eapply eval_exp_det; eauto). subst b2.
  assert (Hiff : rel_iff R0 R0') by (eapply sig_iff_l; eauto).
  exists R0'. split.
  - exists b, b2'. repeat split; auto.
    + eapply sig_eval_inst; [|eauto]. eapply eval_exp_fst; eauto.
    + eapply sig_eval_inst; [|eauto]. eapply eval_exp_fst; eauto.
  - exists y, y'. repeat split.
    + eapply eval_exp_snd; eauto.
    + eapply eval_exp_snd; eauto.
    + apply Hiff. exact Hy.
Qed.

Lemma sem_wf_snd : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : Σ A B }} ->
     {{ Γ ⊨ snd M : B[Id,,fst M] }} ).
Proof.
  intros. eapply sem_wf_exp_eq_snd_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_fst_beta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ N : B[Id,,M] }} ->
     {{ Γ ⊨ fst (⟨ M : A ; N : B⟩) ≈ M : A }} ).
Proof.
  intros Γ A i B M N HA HB [Hok [j HM]] [_ [l HN]].
  split; [exact Hok|]. exists j.
  intros ρ ρ' Hr.
  destruct (HM ρ ρ' Hr) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  destruct (HN ρ ρ' Hr) as (RN & _ & (n & n' & Hn & Hn' & _)).
  exists R. split.
  - exists a, a'. auto.
  - exists m, m'. repeat split; auto.
    eapply eval_exp_fst; [eapply eval_exp_pair; [exact Hm | exact Hn] | apply eval_fst_pair].
Qed.

Lemma sem_wf_exp_eq_snd_beta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ N : B[Id,,M] }} ->
     {{ Γ ⊨ snd ⟨ M : A ; N : B ⟩ ≈ N : B[Id,,M] }} ).
Proof.
  intros Γ A i B M N HA HB [Hok [j HM]] [_ [l HN]].
  split; [exact Hok|]. exists l.
  intros ρ ρ' Hr.
  destruct (HM ρ ρ' Hr) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  destruct (HN ρ ρ' Hr) as (RN & Hty & (n & n' & Hn & Hn' & HRN)).
  exists RN. split; [exact Hty|].
  exists n, n'. repeat split; auto.
  eapply eval_exp_snd; [eapply eval_exp_pair; [exact Hm | exact Hn] | apply eval_snd_pair].
Qed.

Lemma sem_wf_exp_eq_sigma_eta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ M : Σ A B }} ->
     {{ Γ ⊨ M ≈ ⟨ fst M : A ; snd M : B ⟩ : Σ A B }} ).
Proof.
  intros Γ A i B M HA HB [Hok [j HM]].
  split; [exact Hok|]. exists j.
  intros ρ ρ' Hr.
  destruct (HM ρ ρ' Hr) as (R & Hty & (m & m' & Hm & Hm' & HR)).
  destruct Hty as (s & s' & Hs & Hs' & Hp).
  exists R. split; [exists s, s'; auto|].
  apply sig_inv_sigma in Hs as (a & Ha & ->).
  apply sig_inv_sigma in Hs' as (a' & Ha' & ->).
  destruct (pue_sigma_inv _ _ _ _ _ _ Hp) as (a1 & B1 & ρ1 & inR & Heq & Hin & _ & Hchar).
  assert (HR' := HR).
  destruct (proj1 (Hchar _ _) HR) as (x & x' & y & y' & b & b' & R0 & H1 & H2 & H3 & H4 & Hx & Hb & Hb' & Hp0 & Hy).
  exists m, (d_pair x' y'). repeat split; auto.
  - constructor; [eapply eval_exp_fst | eapply eval_exp_snd]; eauto.
  - apply Hchar. exists x, x', y, y', b, b', R0.
    repeat split; auto; constructor.
Qed.

Lemma sem_wf_exp_eq_sigma_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Γ ⊨ (Σ A B)[σ] ≈ Σ A[σ] B[q σ] : Type@i }} ).
Proof.
  intros Γ σ Δ A i B Hσ HA HB.
  destruct Hσ as (Hok & HokΔ & Hs).
  apply sem_typ_intro; [exact Hok|].
  intros ρ ρ' Hr.
  destruct (Hs ρ ρ' Hr) as (ρσ & ρ'σ & H1 & H2 & Hrel).
  destruct (sig_formation _ _ _ _ _ _ HA HA HB _ _ Hrel)
    as (a & a' & inR & R & Ha & Ha' & Hin & Hcod & HR & Hchar).
  assert (Hcod' : forall c c', inR c c' -> exists b b' R0,
            {{ ⟦ B ⟧ ρσ ↦ c ↘ b }} /\ {{ ⟦ B[q σ] ⟧ ρ' ↦ c' ↘ b' }} /\ pue i R0 b b').
  { intros c c' Hc. destruct (Hcod _ _ Hc) as (b & b' & R0 & Hb & Hb' & Hp).
    exists b, b', R0. repeat split; auto.
    eapply eval_exp_sub; [apply sig_eval_q; exact H2 | exact Hb']. }
  destruct (pue_sigma_intro _ _ _ _ _ _ _ _ Hin Hcod') as (R' & HR' & _).
  exists R', (d_sigma a ρσ B), (d_sigma a' ρ' {{{ B[q σ] }}}).
  refine (conj _ (conj _ HR')).
  - eapply eval_exp_sub; [exact H1|]. apply eval_exp_sigma. exact Ha.
  - apply eval_exp_sigma. eapply eval_exp_sub; [exact H2 | exact Ha'].
Qed.

Lemma sig_sub_gen : forall Γ Δ σ M N A TA TL TR,
  {{ Γ ⊨s σ : Δ }} -> {{ Δ ⊨ M ≈ N : A }} ->
  (forall ρσ ρ x, {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ A ⟧ ρσ ↘ x }} -> {{ ⟦ TA ⟧ ρ ↘ x }}) ->
  (forall ρσ ρ x, {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ M ⟧ ρσ ↘ x }} -> {{ ⟦ TL ⟧ ρ ↘ x }}) ->
  (forall ρσ ρ x, {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ N ⟧ ρσ ↘ x }} -> {{ ⟦ TR ⟧ ρ ↘ x }}) ->
  {{ Γ ⊨ TL ≈ TR : TA }}.
Proof.
  intros Γ Δ σ M N A TA TL TR [Hok [_ Hs]] [_ [i HM]] HTA HTL HTR.
  split; [exact Hok|]. exists i.
  intros ρ ρ' Hr.
  destruct (Hs ρ ρ' Hr) as (ρσ & ρ'σ & H1 & H2 & Hrel).
  destruct (HM _ _ Hrel) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  exists R. split.
  - exists a, a'. repeat split; eauto.
  - exists m, m'. repeat split; eauto.
Qed.

Lemma sem_wf_exp_eq_pair_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Δ ⊨ M : A }} ->
     {{ Δ ⊨ N : B[Id,,M] }} ->
     {{ Γ ⊨ ⟨ M : A ; N : B ⟩[σ] ≈ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : (Σ A B)[σ] }} ).
Proof.
  intros Γ σ Δ A i B M N Hσ HA HB HM HN.
  eapply sig_sub_gen; [exact Hσ | eapply sem_wf_pair; eassumption | | | ].
  - intros. eapply eval_exp_sub; eassumption.
  - intros. eapply eval_exp_sub; eassumption.
  - intros ρσ ρ x Hs Hx. apply sig_inv_pair in Hx as (m & n & -> & Hm & Hn).
    apply eval_exp_pair; eapply eval_exp_sub; eassumption.
Qed.

Lemma sem_wf_exp_eq_fst_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Δ ⊨ M : Σ A B }} ->
     {{ Γ ⊨ (fst M)[σ] ≈ fst (M[σ]) : A[σ] }} ).
Proof.
  intros Γ σ Δ A i B M Hσ HA HB HM.
  eapply sig_sub_gen; [exact Hσ | eapply sem_wf_fst; eassumption | | | ].
  - intros. eapply eval_exp_sub; eassumption.
  - intros. eapply eval_exp_sub; eassumption.
  - intros ρσ ρ x Hs Hx. apply sig_inv_fst in Hx as (m & Hm & Hx).
    eapply eval_exp_fst; [|exact Hx]. eapply eval_exp_sub; eassumption.
Qed.

Lemma sem_wf_exp_eq_snd_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ, A ⊨ B : Type@i }} ->
     {{ Δ ⊨ M : Σ A B }} ->
     {{ Γ ⊨ (snd M)[σ] ≈ snd (M[σ]) : B[σ,,fst (M[σ])] }} ).
Proof.
  intros Γ σ Δ A i B M Hσ HA HB HM.
  eapply sig_sub_gen; [exact Hσ | eapply sem_wf_snd; eassumption | | | ].
  - intros ρσ ρ x Hs Hx. apply sig_inv_inst in Hx as (f & Hf & Hx).
    apply sig_inv_fst in Hf as (m & Hm & Hf).
    eapply eval_exp_sub; [|exact Hx].
    apply eval_sub_extend; [exact Hs|].
    eapply eval_exp_fst; [|exact Hf]. eapply eval_exp_sub; eassumption.
  - intros. eapply eval_exp_sub; eassumption.
  - intros ρσ ρ x Hs Hx. apply sig_inv_snd in Hx as (m & Hm & Hx).
    eapply eval_exp_snd; [|exact Hx]. eapply eval_exp_sub; eassumption.
Qed.


Lemma eq_per_eq_iff : forall R R' x y n n', rel_iff R R' -> per_eq R x y n n' -> per_eq R' x y n n'.
Proof.
  intros R R' x y n n' Hiff H. destruct H.
  - constructor; apply Hiff; auto.
  - constructor; auto.
Qed.

Lemma eq_inv_Eq : forall A M N ρ d, {{ ⟦ Eq A M N ⟧ ρ ↘ d }} ->
  exists a m n, d = d_eq a m n /\ {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ N ⟧ ρ ↘ n }}.
Proof.
  intros A M N ρ d H. inversion H; subst.
  eexists _, _, _. eauto.
Qed.

Lemma eq_inv_refl : forall A M ρ d, {{ ⟦ refl A M ⟧ ρ ↘ d }} ->
  exists m, d = d_refl m /\ {{ ⟦ M ⟧ ρ ↘ m }}.
Proof.
  intros A M ρ d H. inversion H; subst. eexists. eauto.
Qed.

Lemma eq_eval_q : forall σ ρ ρσ c, {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ q σ ⟧s ρ ↦ c ↘ ρσ ↦ c }}.
Proof.
  intros. simpl. constructor.
  - eapply eval_sub_compose; [apply eval_sub_weaken | auto].
  - apply eval_exp_var.
Qed.

Definition eq_HB (inR : rel) (j : nat) (ρ ρ' : env) (B B' : exp) : Prop :=
  forall x x' y y' n n', inR x x' -> inR y y' -> per_eq inR x y n n' ->
    exists b b' R, {{ ⟦ B ⟧ ρ ↦ x ↦ y ↦ n ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↦ y' ↦ n' ↘ b' }} /\ pue j R b b'.

Definition eq_HBR (inR : rel) (j : nat) (ρ ρ' : env) (B B' BR BR' : exp) : Prop :=
  forall x x', inR x x' ->
    exists b b' R br br', {{ ⟦ B ⟧ ρ ↦ x ↦ x ↦ refl x ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ x' ↦ x' ↦ refl x' ↘ b' }} /\
      pue j R b b' /\ {{ ⟦ BR ⟧ ρ ↦ x ↘ br }} /\ {{ ⟦ BR' ⟧ ρ' ↦ x' ↘ br' }} /\ R br br'.

Lemma eq_neut_bot : forall i j inR a a' m1 m1' m2 m2' ρ ρ' B B' BR BR' e e',
  pue i inR a a' -> inR m1 m1' -> inR m2 m2' ->
  eq_HB inR j ρ ρ' B B' -> eq_HBR inR j ρ ρ' B B' BR BR' ->
  per_bot e e' ->
  per_bot (d_eqrec ρ a B BR m1 m2 e) (d_eqrec ρ' a' B' BR' m1' m2' e').
Proof.
  intros i j inR a a' m1 m1' m2 m2' ρ ρ' B B' BR BR' e e' Ha Hm1 Hm2 HB HBR Hbot s.
  destruct (pue_realize_typ _ _ _ _ Ha s) as (A0 & HA0 & HA0').
  destruct (pue_realize_top _ _ _ _ _ _ Ha Hm1 s) as (M1 & HM1 & HM1').
  destruct (pue_realize_top _ _ _ _ _ _ Ha Hm2 s) as (M2 & HM2 & HM2').
  assert (Hx : inR (d_neut a (d_var s)) (d_neut a' (d_var s))) by (eapply pue_realize_bot; eauto using per_bot_var).
  assert (Hy : inR (d_neut a (d_var (S s))) (d_neut a' (d_var (S s)))) by (eapply pue_realize_bot; eauto using per_bot_var).
  assert (Hn : per_eq inR (d_neut a (d_var s)) (d_neut a (d_var (S s)))
                 (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s))))
                 (d_neut (d_eq a' (d_neut a' (d_var s)) (d_neut a' (d_var (S s)))) (d_var (S (S s)))))
    by (constructor; apply per_bot_var).
  destruct (HB _ _ _ _ _ _ Hx Hy Hn) as (b & b' & R & Hb & Hb' & Hpb).
  destruct (pue_realize_typ _ _ _ _ Hpb (S (S (S s)))) as (B0 & HB0 & HB0').
  destruct (HBR _ _ Hx) as (b0 & b0' & R0 & br & br' & Hb0 & Hb0' & Hpb0 & Hbr & Hbr' & HR0).
  destruct (pue_realize_top _ _ _ _ _ _ Hpb0 HR0 (S s)) as (BR0 & HBR0 & HBR0').
  destruct (Hbot s) as (N & HN & HN').
  exists (ne_eqrec A0 B0 BR0 M1 M2 N). split.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma eq_inR_refl : forall i inR a a' m m', pue i inR a a' -> inR m m' -> inR m m /\ inR m' m' /\ inR m' m.
Proof.
  intros i inR a a' m m' Hp H.
  assert (inR m' m) by (eapply pue_R_sym; eauto).
  repeat split; auto; eapply pue_R_trans; eauto.
Qed.

Lemma eq_main : forall i j inR a a' m1 m1' m2 m2' ρ ρ' B B' BR BR',
  pue i inR a a' -> inR m1 m1' -> inR m2 m2' ->
  eq_HB inR j ρ ρ' B B' -> eq_HBR inR j ρ ρ' B B' BR BR' ->
  forall n n', per_eq inR m1 m2 n n' ->
  exists r r' b b' R,
    {{ eqrec n as Eq a m1 m2 ⟦return B | refl -> BR end⟧ ρ ↘ r }} /\
    {{ eqrec n' as Eq a' m1' m2' ⟦return B' | refl -> BR' end⟧ ρ' ↘ r' }} /\
    {{ ⟦ B ⟧ ρ ↦ m1 ↦ m2 ↦ n ↘ b }} /\ {{ ⟦ B' ⟧ ρ' ↦ m1' ↦ m2' ↦ n' ↘ b' }} /\
    pue j R b b' /\ R r r'.
Proof.
  intros i j inR a a' m1 m1' m2 m2' ρ ρ' B B' BR BR' Ha Hm1 Hm2 HB HBR n n' Hn.
  destruct Hn as [k k' Hk Hk1 Hk2 | c c' e e' Hbot].
  - (* refl *)
    destruct (eq_inR_refl _ _ _ _ _ _ Ha Hk) as (Hkk & Hk'k' & Hk'k).
    assert (Hm1' : inR m1' k') by (eapply pue_R_trans; [exact Ha | eapply pue_R_sym; [exact Ha | exact Hm1] | eapply pue_R_trans; [exact Ha | exact Hk1 | exact Hk]]).
    assert (Hm2' : inR m2' k') by (eapply pue_R_trans; [exact Ha | eapply pue_R_sym; [exact Ha | exact Hm2] | eapply pue_R_trans; [exact Ha | exact Hk2 | exact Hk]]).
    assert (Hpe : per_eq inR m1 m2 (d_refl k) (d_refl k')) by (constructor; auto).
    destruct (HB _ _ _ _ _ _ Hm1 Hm2 Hpe) as (b & b' & R3 & Hb & Hb' & Hp3).
    assert (Hpe1 : per_eq inR m1 m2 (d_refl k) (d_refl k)) by (constructor; auto).
    destruct (HB _ _ _ _ _ _ Hk1 Hk2 Hpe1) as (b1 & bX & R1 & Hb1 & HbX & Hp1).
    assert (Hpe2 : per_eq inR k k (d_refl k) (d_refl k)) by (constructor; auto).
    destruct (HB _ _ _ _ _ _ Hkk Hkk Hpe2) as (b0 & bX2 & R2 & Hb0 & HbX2 & Hp2).
    destruct (HBR _ _ Hk) as (b0' & b0'' & R0 & br & br' & Hb0' & Hb0'' & Hp0 & Hbr & Hbr' & HR0).
    assert (b1 = b) by (eapply eval_exp_det; eauto). subst b1.
    assert (bX2 = bX) by (eapply eval_exp_det; eauto). subst bX2.
    assert (b0' = b0) by (eapply eval_exp_det; eauto). subst b0'.
    (* R1 <-> R3 *)
    destruct (pue_left_irrel _ _ _ _ _ _ Hp1 Hp3) as [E13 _].
    (* R1 <-> R2 *)
    destruct (pue_trans _ _ _ _ _ _ Hp1 (pue_sym _ _ _ _ Hp2)) as [_ E12].
    (* R2 <-> R0 *)
    destruct (pue_left_irrel _ _ _ _ _ _ Hp2 Hp0) as [E20 _].
    exists br, br', b, b', R3. repeat split; auto.
    + constructor; auto.
    + constructor; auto.
    + apply E13. apply E12. apply E20. auto.
  - (* neutral *)
    destruct (HB _ _ _ _ _ _ Hm1 Hm2 (per_eq_neut inR m1 m2 c c' e e' Hbot)) as (b & b' & R & Hb & Hb' & Hp).
    exists (d_neut b (d_eqrec ρ a B BR m1 m2 e)), (d_neut b' (d_eqrec ρ' a' B' BR' m1' m2' e')), b, b', R.
    repeat split; auto.
    + constructor. auto.
    + constructor. auto.
    + eapply pue_realize_bot; [exact Hp |]. eapply eq_neut_bot; eauto.
Qed.

Lemma eq_elem : forall Γ A M M' i R ρ ρ' a a2,
  {{ Γ ⊨ M ≈ M' : A }} -> ctx_rel Γ ρ ρ' -> {{ ⟦ A ⟧ ρ ↘ a }} -> pue i R a a2 ->
  exists m m', {{ ⟦ M ⟧ ρ ↘ m }} /\ {{ ⟦ M' ⟧ ρ' ↘ m' }} /\ R m m'.
Proof.
  intros Γ A M M' i R ρ ρ' a a2 [_ [k H]] Hr Ha Hp.
  destruct (H _ _ Hr) as (R' & (a0 & a0' & Ha0 & Ha0' & Hp0) & (m & m' & Hm & Hm' & HR)).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  set (l := Nat.max i k).
  assert (Hp1 : pue l R a a2) by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (Hp2 : pue l R' a a0') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ Hp1 Hp2) as [Hiff _].
  exists m, m'. repeat split; auto. apply Hiff. auto.
Qed.

Lemma eq_ctx3 : forall Γ A ρ ρ' a a1 i R x x' y y' n n',
  ctx_rel Γ ρ ρ' -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A ⟧ ρ' ↘ a1 }} -> pue i R a a1 ->
  R x x' -> R y y' -> per_eq R x y n n' ->
  ctx_rel {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} d{{{ ρ ↦ x ↦ y ↦ n }}} d{{{ ρ' ↦ x' ↦ y' ↦ n' }}}.
Proof.
  intros Γ A ρ ρ' a a1 i R x x' y y' n n' Hr Ha Ha1 Hp Hx Hy Hn.
  assert (H1 : ctx_rel (A :: Γ) d{{{ ρ ↦ x }}} d{{{ ρ' ↦ x' }}}) by (eapply ctx_rel_extend; eauto).
  assert (H2 : ctx_rel (a_sub A a_weaken :: A :: Γ) d{{{ ρ ↦ x ↦ y }}} d{{{ ρ' ↦ x' ↦ y' }}}).
  { refine (ctx_rel_extend _ _ _ _ _ _ _ a a1 _ H1 _ _ Hp Hy).
    all: (econstructor; [apply eval_sub_weaken | eauto]). }
  destruct (pue_eq_intro _ _ _ _ _ _ _ _ Hp Hx Hy) as (Req & Hpeq & Hiff).
  refine (ctx_rel_extend _ _ _ _ _ _ _ (d_eq a x y) (d_eq a1 x' y') _ H2 _ _ Hpeq (proj2 (Hiff _ _) Hn)).
  - constructor.
    + econstructor; [eapply eval_sub_compose; apply eval_sub_weaken | exact Ha].
    + apply eval_exp_var.
    + apply eval_exp_var.
  - constructor.
    + econstructor; [eapply eval_sub_compose; apply eval_sub_weaken | exact Ha1].
    + apply eval_exp_var.
    + apply eval_exp_var.
Qed.

Lemma eq_hypB : forall Γ A B B' j ρ ρ' a a1 i R,
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B ≈ B' : Type@j }} ->
  ctx_rel Γ ρ ρ' -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A ⟧ ρ' ↘ a1 }} -> pue i R a a1 ->
  eq_HB R j ρ ρ' B B'.
Proof.
  intros Γ A B B' j ρ ρ' a a1 i R HB Hr Ha Ha1 Hp x x' y y' n n' Hx Hy Hn.
  destruct (sem_typ_inv _ _ _ _ HB) as [_ H].
  destruct (H _ _ (eq_ctx3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Ha Ha1 Hp Hx Hy Hn)) as (R' & b & b' & Hb & Hb' & Hpb).
  exists b, b', R'. auto.
Qed.

Lemma eq_inv_BI : forall A B ρ b,
  {{ ⟦ B[Id,,#0,,refl A[Wk] #0] ⟧ ρ ↘ b }} -> {{ ⟦ B ⟧ ρ ↦ ^(ρ 0) ↦ refl ^(ρ 0) ↘ b }}.
Proof.
  intros A B ρ b H. inversion H; subst; clear H.
  repeat match goal with
    | H : eval_sub (a_extend _ _) _ _ |- _ => inversion H; subst; clear H
    | H : eval_sub a_id _ _ |- _ => inversion H; subst; clear H
    | H : eval_exp (a_var _) _ _ |- _ => inversion H; subst; clear H
    | H : eval_exp (a_refl _ _) _ _ |- _ => inversion H; subst; clear H
  end.
  assumption.
Qed.

Lemma eq_hypBR : forall Γ A B B' BR BR' j ρ ρ' a a1 i R,
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B ≈ B' : Type@j }} ->
  {{ Γ, A ⊨ BR ≈ BR' : B[Id,,#0,,refl A[Wk] #0] }} ->
  ctx_rel Γ ρ ρ' -> {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ A ⟧ ρ' ↘ a1 }} -> pue i R a a1 ->
  eq_HBR R j ρ ρ' B B' BR BR'.
Proof.
  intros Γ A B B' BR BR' j ρ ρ' a a1 i R HB HBR Hr Ha Ha1 Hp x x' Hx.
  assert (H1 : ctx_rel (A :: Γ) d{{{ ρ ↦ x }}} d{{{ ρ' ↦ x' }}}) by (eapply ctx_rel_extend; eauto).
  destruct HBR as [_ [k H]].
  destruct (H _ _ H1) as (R2 & (bb & bb' & Hbb & Hbb' & Hp2) & (br & br' & Hbr & Hbr' & HR2)).
  apply eq_inv_BI in Hbb. apply eq_inv_BI in Hbb'.
  destruct (eq_inR_refl _ _ _ _ _ _ Hp Hx) as (Hxx & _).
  assert (Hpe : per_eq R x x (d_refl x) (d_refl x')) by (constructor; auto).
  destruct (eq_hypB _ _ _ _ _ _ _ _ _ _ _ HB Hr Ha Ha1 Hp x x' x x' _ _ Hx Hx Hpe) as (b & b' & R3 & Hb & Hb' & Hp3).
  assert (b = bb) by (eapply eval_exp_det; eauto). subst b.
  set (l := Nat.max j k).
  assert (Hp3' : pue l R3 bb b') by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (Hp2' : pue l R2 bb bb') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ Hp3' Hp2') as [Hiff _].
  exists bb, b', R3, br, br'. repeat split; auto.
  apply Hiff. auto.
Qed.

Lemma eq_eval_B3 : forall σ M1 M2 N B ρ ρσ m1 m2 n b,
  {{ ⟦ σ ⟧s ρ ↘ ρσ }} -> {{ ⟦ M1 ⟧ ρ ↘ m1 }} -> {{ ⟦ M2 ⟧ ρ ↘ m2 }} -> {{ ⟦ N ⟧ ρ ↘ n }} ->
  {{ ⟦ B ⟧ ρσ ↦ m1 ↦ m2 ↦ n ↘ b }} ->
  {{ ⟦ B[σ,,M1,,M2,,N] ⟧ ρ ↘ b }}.
Proof.
  intros. econstructor; [|eauto].
  repeat econstructor; eauto.
Qed.

Lemma eq_elem_eq : forall Δ A M1 M2 N N' i R ρ ρ' a a2 m1 m2,
  {{ Δ ⊨ N ≈ N' : Eq A M1 M2 }} -> ctx_rel Δ ρ ρ' ->
  {{ ⟦ A ⟧ ρ ↘ a }} -> {{ ⟦ M1 ⟧ ρ ↘ m1 }} -> {{ ⟦ M2 ⟧ ρ ↘ m2 }} -> pue i R a a2 ->
  exists n n', {{ ⟦ N ⟧ ρ ↘ n }} /\ {{ ⟦ N' ⟧ ρ' ↘ n' }} /\ per_eq R m1 m2 n n'.
Proof.
  intros Δ A M1 M2 N N' i R ρ ρ' a a2 m1 m2 [_ [k H]] Hr Ha Hm1 Hm2 Hp.
  destruct (H _ _ Hr) as (R3 & (e1 & e2 & He1 & He2 & Hp3) & (n & n' & Hn & Hn' & HR3)).
  apply eq_inv_Eq in He1. destruct He1 as (a0 & m10 & m20 & -> & Ha0 & Hm10 & Hm20).
  assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
  assert (m10 = m1) by (eapply eval_exp_det; eauto). subst m10.
  assert (m20 = m2) by (eapply eval_exp_det; eauto). subst m20.
  destruct (pue_eq_inv _ _ _ _ _ _ Hp3) as (a'' & m1'' & m2'' & inR3 & _ & Hpi & _ & _ & Hiff3).
  set (l := Nat.max i k).
  assert (Hp1 : pue l R a a2) by (eapply pue_cumu; [apply Nat.le_max_l | eauto]).
  assert (Hp2 : pue l inR3 a a'') by (eapply pue_cumu; [apply Nat.le_max_r | eauto]).
  destruct (pue_left_irrel _ _ _ _ _ _ Hp1 Hp2) as [Hiff _].
  exists n, n'. repeat split; auto.
  apply (eq_per_eq_iff inR3 R); [intros u v; symmetry; apply Hiff|].
  apply Hiff3. auto.
Qed.

Lemma eq_setup : forall Δ A A' M1 M1' M2 M2' B B' BR BR' N N' i j ρ ρ',
  {{ Δ ⊨ A ≈ A' : Type@i }} ->
  {{ Δ ⊨ M1 ≈ M1' : A }} -> {{ Δ ⊨ M2 ≈ M2' : A }} ->
  {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B ≈ B' : Type@j }} ->
  {{ Δ, A ⊨ BR ≈ BR' : B[Id,,#0,,refl A[Wk] #0] }} ->
  {{ Δ ⊨ N ≈ N' : Eq A M1 M2 }} ->
  ctx_rel Δ ρ ρ' ->
  exists inR a a' m1 m1' m2 m2' n n' m1x m2x nx b b'' R4,
    pue i inR a a' /\ {{ ⟦ A ⟧ ρ ↘ a }} /\ {{ ⟦ A' ⟧ ρ' ↘ a' }} /\
    {{ ⟦ M1 ⟧ ρ ↘ m1 }} /\ {{ ⟦ M1' ⟧ ρ' ↘ m1' }} /\ {{ ⟦ M2 ⟧ ρ ↘ m2 }} /\ {{ ⟦ M2' ⟧ ρ' ↘ m2' }} /\
    {{ ⟦ N ⟧ ρ ↘ n }} /\ {{ ⟦ N' ⟧ ρ' ↘ n' }} /\
    inR m1 m1' /\ inR m2 m2' /\ per_eq inR m1 m2 n n' /\
    eq_HB inR j ρ ρ' B B' /\ eq_HBR inR j ρ ρ' B B' BR BR' /\
    {{ ⟦ M1 ⟧ ρ' ↘ m1x }} /\ {{ ⟦ M2 ⟧ ρ' ↘ m2x }} /\ {{ ⟦ N ⟧ ρ' ↘ nx }} /\
    {{ ⟦ B ⟧ ρ ↦ m1 ↦ m2 ↦ n ↘ b }} /\ {{ ⟦ B ⟧ ρ' ↦ m1x ↦ m2x ↦ nx ↘ b'' }} /\ pue j R4 b b''.
Proof.
  intros Δ A A' M1 M1' M2 M2' B B' BR BR' N N' i j ρ ρ' HA HM1 HM2 HB HBR HN Hr.
  destruct (sem_typ_inv _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HA)) as [_ H0].
  destruct (H0 _ _ Hr) as (R0 & a & a1 & Ha & Ha1 & Hp0).
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H1].
  destruct (H1 _ _ Hr) as (R1 & a_ & a' & Ha_ & Ha' & Hp1).
  assert (a_ = a) by (eapply eval_exp_det; eauto). subst a_.
  destruct (pue_left_irrel _ _ _ _ _ _ Hp0 Hp1) as [Hiff01 _].
  assert (Hp0' : pue i R0 a a') by (eapply pue_iff; [exact Hp1 | intros u v; symmetry; apply Hiff01]).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM1 Hr Ha Hp0) as (m1 & m1' & Hm1 & Hm1' & Hr1).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM2 Hr Ha Hp0) as (m2 & m2' & Hm2 & Hm2' & Hr2).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HM1) Hr Ha Hp0) as (m1_ & m1x & Hm1_ & Hm1x & Hr1x).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HM2) Hr Ha Hp0) as (m2_ & m2x & Hm2_ & Hm2x & Hr2x).
  assert (m1_ = m1) by (eapply eval_exp_det; eauto). subst m1_.
  assert (m2_ = m2) by (eapply eval_exp_det; eauto). subst m2_.
  destruct (eq_elem_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ HN Hr Ha Hm1 Hm2 Hp0) as (n & n' & Hn & Hn' & Hpn).
  destruct (eq_elem_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HN) Hr Ha Hm1 Hm2 Hp0)
    as (n_ & nx & Hn_ & Hnx & Hpnx).
  assert (n_ = n) by (eapply eval_exp_det; eauto). subst n_.
  pose proof (eq_hypB _ _ _ _ _ _ _ _ _ _ _ HB Hr Ha Ha1 Hp0) as HB0.
  pose proof (eq_hypBR _ _ _ _ _ _ _ _ _ _ _ _ _ HB HBR Hr Ha Ha1 Hp0) as HBR0.
  pose proof (eq_hypB _ _ _ _ _ _ _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HB) Hr Ha Ha1 Hp0) as HB1.
  destruct (HB1 _ _ _ _ _ _ Hr1x Hr2x Hpnx) as (b & b'' & R4 & Hb & Hb'' & Hp4).
  exists R0, a, a', m1, m1', m2, m2', n, n', m1x, m2x, nx, b, b'', R4.
  repeat split; auto.
Qed.

Lemma sem_wf_exp_eq_eqrec_cong : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M1 : A }} ->
     {{ Γ ⊨ M2 : A }} ->
     {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ ⊨ M1 ≈ M1' : A }} ->
     {{ Γ ⊨ M2 ≈ M2' : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B ≈ B' : Type@j }} ->
     {{ Γ, A ⊨ BR ≈ BR' : B[Id,,#0,,refl A[Wk] #0] }} ->
     {{ Γ ⊨ N ≈ N' : Eq A M1 M2 }} ->
     {{ Γ ⊨ eqrec N as Eq A M1 M2 return B | refl -> BR end
          ≈ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end
         : B[Id,,M1,,M2,,N] }} ).
Proof.
  intros Γ A i M1 M2 A' M1' M2' B B' j BR BR' N N' _ _ _ HA' HM1' HM2' HB HBR HN.
  split; [exact (proj1 HA')|].
  exists j.
  intros ρ ρ' Hr.
  destruct (eq_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA' HM1' HM2' HB HBR HN Hr) as
    (inR & a & a' & m1 & m1' & m2 & m2' & n & n' & m1x & m2x & nx & b0 & b'' & R4 &
     Hp & Ha & Ha' & Hm1 & Hm1' & Hm2 & Hm2' & Hn & Hn' & Hr1 & Hr2 & Hrn & HBh & HBRh &
     Hm1x & Hm2x & Hnx & Hb0 & Hb'' & Hp4).
  destruct (eq_main _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hr1 Hr2 HBh HBRh _ _ Hrn)
    as (r & r' & b & b' & R & Her & Her' & Hb & Hb' & Hpb & HRr).
  assert (b = b0) by (eapply eval_exp_det; eauto). subst b0.
  destruct (pue_left_irrel _ _ _ _ _ _ Hpb Hp4) as [Hiff _].
  exists R. split.
  - exists b, b''. repeat split.
    + eapply eq_eval_B3; [apply eval_sub_id | | | | exact Hb0]; auto.
    + eapply eq_eval_B3; [apply eval_sub_id | | | | exact Hb'']; auto.
    + eapply pue_iff; [exact Hp4 | intros u v; symmetry; apply Hiff].
  - exists r, r'. repeat split; auto.
    + econstructor; eauto.
    + econstructor; eauto.
Qed.

Lemma sem_wf_eqrec : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M1 : A }} ->
     {{ Γ ⊨ M2 : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B : Type@j }} ->
     {{ Γ, A ⊨ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
     {{ Γ ⊨ N : Eq A M1 M2 }} ->
     {{ Γ ⊨ eqrec N as Eq A M1 M2 return B | refl -> BR end : B[Id,,M1,,M2,,N] }} ).
Proof.
  intros Γ A i M1 M2 B j BR N HA HM1 HM2 HB HBR HN.
  eapply sem_exp_eq_refl_l.
  eapply sem_wf_exp_eq_eqrec_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_eqrec_beta : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B : Type@j }} ->
     {{ Γ, A ⊨ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
     {{ Γ ⊨ eqrec refl A M as Eq A M M return B | refl -> BR end
          ≈ BR[Id,,M]
         : B[Id,,M,,M,,refl A M] }} ).
Proof.
  intros Γ A i M B j BR HA HM HB HBR.
  split; [exact (proj1 HA)|].
  destruct HBR as [_ [k HBR]]. exists k.
  intros ρ ρ' Hr.
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H0].
  destruct (H0 _ _ Hr) as (R0 & a & a1 & Ha & Ha1 & Hp0).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM Hr Ha Hp0) as (m & m' & Hm & Hm' & Hrm).
  assert (H1 : ctx_rel (A :: Γ) d{{{ ρ ↦ m }}} d{{{ ρ' ↦ m' }}}) by (eapply ctx_rel_extend; eauto).
  destruct (HBR _ _ H1) as (R2 & (bb & bb' & Hbb & Hbb' & Hp2) & (br & br' & Hbr & Hbr' & HR2)).
  apply eq_inv_BI in Hbb. apply eq_inv_BI in Hbb'.
  exists R2. split.
  - exists bb, bb'. repeat split; auto.
    + eapply eq_eval_B3; [apply eval_sub_id | exact Hm | exact Hm | | exact Hbb].
      constructor. exact Hm.
    + eapply eq_eval_B3; [apply eval_sub_id | exact Hm' | exact Hm' | | exact Hbb'].
      constructor. exact Hm'.
  - exists br, br'. repeat split; auto.
    + econstructor; [exact Ha | exact Hm | exact Hm | | ].
      * constructor. exact Hm.
      * constructor. exact Hbr.
    + econstructor; [apply eval_sub_extend; [apply eval_sub_id | exact Hm'] | exact Hbr'].
Qed.

Lemma sem_wf_exp_eq_eq_cong : `( {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ N ≈ N' : A }} ->
     {{ Γ ⊨ Eq A M N ≈ Eq A' M' N' : Type@i }}).
Proof.
  intros Γ A A' i M M' N N' HA HM HN.
  apply sem_typ_intro; [exact (proj1 HA)|].
  intros ρ ρ' Hr.
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H1].
  destruct (H1 _ _ Hr) as (R1 & a & a' & Ha & Ha' & Hp1).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM Hr Ha Hp1) as (m & m' & Hm & Hm' & Hrm).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HN Hr Ha Hp1) as (n & n' & Hn & Hn' & Hrn).
  destruct (pue_eq_intro _ _ _ _ _ _ _ _ Hp1 Hrm Hrn) as (R & Hp & _).
  exists R, (d_eq a m n), (d_eq a' m' n'). repeat split; auto; constructor; auto.
Qed.

Lemma sem_wf_eq : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ N : A }} ->
     {{ Γ ⊨ Eq A M N : Type@i }}).
Proof.
  intros. eapply sem_wf_exp_eq_eq_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_refl_cong : `( {{ Γ ⊨ A ≈ A' : Type@i }} ->
     {{ Γ ⊨ M ≈ M' : A }} ->
     {{ Γ ⊨ refl A M ≈ refl A' M' : Eq A M M }}).
Proof.
  intros Γ A A' i M M' HA HM.
  split; [exact (proj1 HA)|].
  exists i.
  intros ρ ρ' Hr.
  destruct (sem_typ_inv _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HA)) as [_ H0].
  destruct (H0 _ _ Hr) as (R0 & a & a1 & Ha & Ha1 & Hp0).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM Hr Ha Hp0) as (m & m' & Hm & Hm' & Hrm).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ (sem_exp_eq_refl_l _ _ _ _ HM) Hr Ha Hp0) as (m_ & mx & Hm_ & Hmx & Hrmx).
  assert (m_ = m) by (eapply eval_exp_det; eauto). subst m_.
  destruct (pue_eq_intro _ _ _ _ _ _ _ _ Hp0 Hrmx Hrmx) as (R & Hp & Hiff).
  destruct (eq_inR_refl _ _ _ _ _ _ Hp0 Hrm) as (Hmm & _).
  exists R. split.
  - exists (d_eq a m m), (d_eq a1 mx mx). repeat split; auto; constructor; auto.
  - exists (d_refl m), (d_refl m'). repeat split.
    + constructor. exact Hm.
    + constructor. exact Hm'.
    + apply Hiff. constructor; auto.
Qed.

Lemma sem_wf_refl : `( {{ Γ ⊨ A : Type@i }} ->
     {{ Γ ⊨ M : A }} ->
     {{ Γ ⊨ refl A M : Eq A M M }}).
Proof.
  intros. eapply sem_wf_exp_eq_refl_cong; eauto.
Qed.

Lemma sem_wf_exp_eq_refl_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ ⊨ M : A }} ->
     {{ Γ ⊨ (refl A M)[σ] ≈ refl A[σ] M[σ] : (Eq A M M)[σ] }} ).
Proof.
  intros Γ σ Δ A i M Hs HA HM.
  split; [exact (proj1 Hs)|].
  exists i.
  intros ρ ρ' Hr.
  destruct Hs as (_ & _ & Hs).
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hs1 & Hs2 & Hrel).
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H0].
  destruct (H0 _ _ Hrel) as (R0 & a & a1 & Ha & Ha1 & Hp0).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM Hrel Ha Hp0) as (m & m' & Hm & Hm' & Hrm).
  destruct (pue_eq_intro _ _ _ _ _ _ _ _ Hp0 Hrm Hrm) as (R & Hp & Hiff).
  destruct (eq_inR_refl _ _ _ _ _ _ Hp0 Hrm) as (Hmm & _).
  exists R. split.
  - exists (d_eq a m m), (d_eq a1 m' m'). repeat split; auto.
    + econstructor; [exact Hs1 |]. constructor; auto.
    + econstructor; [exact Hs2 |]. constructor; auto.
  - exists (d_refl m), (d_refl m'). repeat split.
    + econstructor; [exact Hs1 |]. constructor. exact Hm.
    + constructor. econstructor; eauto.
    + apply Hiff. constructor; auto.
Qed.

Lemma sem_wf_exp_eq_eq_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ ⊨ M : A }} ->
     {{ Δ ⊨ N : A }} ->
     {{ Γ ⊨ (Eq A M N)[σ] ≈ Eq A[σ] M[σ] N[σ] : Type@i }} ).
Proof.
  intros Γ σ Δ A i M N Hs HA HM HN.
  apply sem_typ_intro; [exact (proj1 Hs)|].
  intros ρ ρ' Hr.
  destruct Hs as (_ & _ & Hs).
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hs1 & Hs2 & Hrel).
  destruct (sem_typ_inv _ _ _ _ HA) as [_ H0].
  destruct (H0 _ _ Hrel) as (R0 & a & a1 & Ha & Ha1 & Hp0).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HM Hrel Ha Hp0) as (m & m' & Hm & Hm' & Hrm).
  destruct (eq_elem _ _ _ _ _ _ _ _ _ _ HN Hrel Ha Hp0) as (n & n' & Hn & Hn' & Hrn).
  destruct (pue_eq_intro _ _ _ _ _ _ _ _ Hp0 Hrm Hrn) as (R & Hp & Hiff).
  exists R, (d_eq a m n), (d_eq a1 m' n'). repeat split; auto.
  - econstructor; [exact Hs1 |]. constructor; auto.
  - constructor; econstructor; eauto.
Qed.

Lemma eq_HB_sub : forall inR j σ ρ ρ' ρ'σ B,
  {{ ⟦ σ ⟧s ρ' ↘ ρ'σ }} -> eq_HB inR j ρ ρ'σ B B ->
  eq_HB inR j ρ ρ' B {{{ B[q (q (q σ))] }}}.
Proof.
  intros inR j σ ρ ρ' ρ'σ B Hs H x x' y y' n n' Hx Hy Hn.
  destruct (H _ _ _ _ _ _ Hx Hy Hn) as (b & b' & R & Hb & Hb' & Hp).
  exists b, b', R. repeat split; auto.
  econstructor; [|exact Hb'].
  apply eq_eval_q. apply eq_eval_q. apply eq_eval_q. exact Hs.
Qed.

Lemma eq_HBR_sub : forall inR j σ ρ ρ' ρ'σ B BR,
  {{ ⟦ σ ⟧s ρ' ↘ ρ'σ }} -> eq_HBR inR j ρ ρ'σ B B BR BR ->
  eq_HBR inR j ρ ρ' B {{{ B[q (q (q σ))] }}} BR {{{ BR[q σ] }}}.
Proof.
  intros inR j σ ρ ρ' ρ'σ B BR Hs H x x' Hx.
  destruct (H _ _ Hx) as (b & b' & R & br & br' & Hb & Hb' & Hp & Hbr & Hbr' & HR).
  exists b, b', R, br, br'. repeat split; auto.
  - econstructor; [|exact Hb'].
    apply eq_eval_q. apply eq_eval_q. apply eq_eval_q. exact Hs.
  - econstructor; [|exact Hbr'].
    apply eq_eval_q. exact Hs.
Qed.

Lemma sem_wf_exp_eq_eqrec_sub : `( {{ Γ ⊨s σ : Δ }} ->
     {{ Δ ⊨ A : Type@i }} ->
     {{ Δ ⊨ M1 : A }} ->
     {{ Δ ⊨ M2 : A }} ->
     {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊨ B : Type@j }} ->
     {{ Δ, A ⊨ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
     {{ Δ ⊨ N : Eq A M1 M2 }} ->
     {{ Γ ⊨ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ]
          ≈ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
         : B[σ,,M1[σ],,M2[σ],,N[σ]] }} ).
Proof.
  intros Γ σ Δ A i M1 M2 B j BR N Hs HA HM1 HM2 HB HBR HN.
  split; [exact (proj1 Hs)|].
  exists j.
  intros ρ ρ' Hr.
  destruct Hs as (_ & _ & Hs).
  destruct (Hs _ _ Hr) as (ρσ & ρ'σ & Hs1 & Hs2 & Hrel).
  destruct (eq_setup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA HM1 HM2 HB HBR HN Hrel) as
    (inR & a & a' & m1 & m1' & m2 & m2' & n & n' & m1x & m2x & nx & b0 & b'' & R4 &
     Hp & Ha & Ha' & Hm1 & Hm1' & Hm2 & Hm2' & Hn & Hn' & Hr1 & Hr2 & Hrn & HBh & HBRh &
     Hm1x & Hm2x & Hnx & Hb0 & Hb'' & Hp4).
  pose proof (eq_HB_sub _ _ _ _ _ _ _ Hs2 HBh) as HBh'.
  pose proof (eq_HBR_sub _ _ _ _ _ _ _ _ Hs2 HBRh) as HBRh'.
  destruct (eq_main _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hr1 Hr2 HBh' HBRh' _ _ Hrn)
    as (r & r' & b & b' & R & Her & Her' & Hb & Hb' & Hpb & HRr).
  assert (b = b0) by (eapply eval_exp_det; eauto). subst b0.
  destruct (pue_left_irrel _ _ _ _ _ _ Hpb Hp4) as [Hiff _].
  exists R. split.
  - exists b, b''. repeat split.
    + eapply eq_eval_B3; [exact Hs1 | | | | exact Hb]; econstructor; eauto.
    + eapply eq_eval_B3; [exact Hs2 | | | | exact Hb'']; econstructor; eauto.
    + eapply pue_iff; [exact Hp4 | intros u v; symmetry; apply Hiff].
  - exists r, r'. repeat split; auto.
    + econstructor; [exact Hs1 |].
      econstructor; eauto.
    + econstructor; [| | | | exact Her'].
      * econstructor; [exact Hs2 | exact Ha'].
      * econstructor; [exact Hs2 | exact Hm1'].
      * econstructor; [exact Hs2 | exact Hm2'].
      * econstructor; [exact Hs2 | exact Hn'].
Qed.

(** ** Fundamental theorem *)

Scheme wf_ctx_mut_ind := Induction for wf_ctx Sort Prop
with wf_ctx_sub_mut_ind := Induction for wf_ctx_sub Sort Prop
with wf_exp_mut_ind := Induction for wf_exp Sort Prop
with wf_sub_mut_ind := Induction for wf_sub Sort Prop
with wf_exp_eq_mut_ind := Induction for wf_exp_eq Sort Prop
with wf_sub_eq_mut_ind := Induction for wf_sub_eq Sort Prop
with wf_subtyp_mut_ind := Induction for wf_subtyp Sort Prop.

Combined Scheme wf_mut_ind from
  wf_ctx_mut_ind, wf_ctx_sub_mut_ind, wf_exp_mut_ind, wf_sub_mut_ind,
  wf_exp_eq_mut_ind, wf_sub_eq_mut_ind, wf_subtyp_mut_ind.

Theorem fundamental :
  (forall Γ, {{ ⊢ Γ }} -> {{ ⊨ Γ }}) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> {{ ⊨ Γ ⊆ Δ }}) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> {{ Γ ⊨ M : A }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊨s σ : Δ }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊨ M ≈ M' : A }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊨s σ ≈ σ' : Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> {{ Γ ⊨ A ⊆ A' }}).
Proof.
  apply (wf_mut_ind (fun Γ _ => {{ ⊨ Γ }}) (fun Γ Δ _ => {{ ⊨ Γ ⊆ Δ }}) (fun Γ A M _ => {{ Γ ⊨ M : A }}) (fun Γ Δ σ _ => {{ Γ ⊨s σ : Δ }}) (fun Γ A M M' _ => {{ Γ ⊨ M ≈ M' : A }}) (fun Γ Δ σ σ' _ => {{ Γ ⊨s σ ≈ σ' : Δ }}) (fun Γ A A' _ => {{ Γ ⊨ A ⊆ A' }}));
  [ intros; eapply sem_wf_ctx_empty; eauto
  | intros; eapply sem_wf_ctx_extend; eauto
  | intros; eapply sem_wf_ctx_sub_empty; eauto
  | intros; eapply sem_wf_ctx_sub_extend; eauto
  | intros; eapply sem_wf_typ; eauto
  | intros; eapply sem_wf_nat; eauto
  | intros; eapply sem_wf_zero; eauto
  | intros; eapply sem_wf_succ; eauto
  | intros; eapply sem_wf_natrec; eauto
  | intros; eapply sem_wf_pi; eauto
  | intros; eapply sem_wf_fn; eauto
  | intros; eapply sem_wf_app; eauto
  | intros; eapply sem_wf_sigma; eauto
  | intros; eapply sem_wf_pair; eauto
  | intros; eapply sem_wf_fst; eauto
  | intros; eapply sem_wf_snd; eauto
  | intros; eapply sem_wf_vlookup; eauto
  | intros; eapply sem_wf_eq; eauto
  | intros; eapply sem_wf_refl; eauto
  | intros; eapply sem_wf_eqrec; eauto
  | intros; eapply sem_wf_exp_sub; eauto
  | intros; eapply sem_wf_exp_subtyp; eauto
  | intros; eapply sem_wf_sub_id; eauto
  | intros; eapply sem_wf_sub_weaken; eauto
  | intros; eapply sem_wf_sub_compose; eauto
  | intros; eapply sem_wf_sub_extend; eauto
  | intros; eapply sem_wf_sub_subtyp; eauto
  | intros; eapply sem_wf_exp_eq_typ_sub; eauto
  | intros; eapply sem_wf_exp_eq_nat_sub; eauto
  | intros; eapply sem_wf_exp_eq_zero_sub; eauto
  | intros; eapply sem_wf_exp_eq_succ_sub; eauto
  | intros; eapply sem_wf_exp_eq_succ_cong; eauto
  | intros; eapply sem_wf_exp_eq_natrec_cong; eauto
  | intros; eapply sem_wf_exp_eq_natrec_sub; eauto
  | intros; eapply sem_wf_exp_eq_nat_beta_zero; eauto
  | intros; eapply sem_wf_exp_eq_nat_beta_succ; eauto
  | intros; eapply sem_wf_exp_eq_pi_sub; eauto
  | intros; eapply sem_wf_exp_eq_pi_cong; eauto
  | intros; eapply sem_wf_exp_eq_fn_cong; eauto
  | intros; eapply sem_wf_exp_eq_fn_sub; eauto
  | intros; eapply sem_wf_exp_eq_app_cong; eauto
  | intros; eapply sem_wf_exp_eq_app_sub; eauto
  | intros; eapply sem_wf_exp_eq_pi_beta; eauto
  | intros; eapply sem_wf_exp_eq_pi_eta; eauto
  | intros; eapply sem_wf_exp_eq_sigma_sub; eauto
  | intros; eapply sem_wf_exp_eq_sigma_cong; eauto
  | intros; eapply sem_wf_exp_eq_pair_cong; eauto
  | intros; eapply sem_wf_exp_eq_pair_sub; eauto
  | intros; eapply sem_wf_exp_eq_fst_cong; eauto
  | intros; eapply sem_wf_exp_eq_fst_sub; eauto
  | intros; eapply sem_wf_exp_eq_snd_cong; eauto
  | intros; eapply sem_wf_exp_eq_snd_sub; eauto
  | intros; eapply sem_wf_exp_eq_fst_beta; eauto
  | intros; eapply sem_wf_exp_eq_snd_beta; eauto
  | intros; eapply sem_wf_exp_eq_sigma_eta; eauto
  | intros; eapply sem_wf_exp_eq_eq_sub; eauto
  | intros; eapply sem_wf_exp_eq_refl_sub; eauto
  | intros; eapply sem_wf_exp_eq_eqrec_sub; eauto
  | intros; eapply sem_wf_exp_eq_eq_cong; eauto
  | intros; eapply sem_wf_exp_eq_refl_cong; eauto
  | intros; eapply sem_wf_exp_eq_eqrec_cong; eauto
  | intros; eapply sem_wf_exp_eq_eqrec_beta; eauto
  | intros; eapply sem_wf_exp_eq_var; eauto
  | intros; eapply sem_wf_exp_eq_var_0_sub; eauto
  | intros; eapply sem_wf_exp_eq_var_S_sub; eauto
  | intros; eapply sem_wf_exp_eq_var_weaken; eauto
  | intros; eapply sem_wf_exp_eq_sub_cong; eauto
  | intros; eapply sem_wf_exp_eq_sub_id; eauto
  | intros; eapply sem_wf_exp_eq_sub_compose; eauto
  | intros; eapply sem_wf_exp_eq_subtyp; eauto
  | intros; eapply sem_wf_exp_eq_sym; eauto
  | intros; eapply sem_wf_exp_eq_trans; eauto
  | intros; eapply sem_wf_sub_eq_id; eauto
  | intros; eapply sem_wf_sub_eq_weaken; eauto
  | intros; eapply sem_wf_sub_eq_compose_cong; eauto
  | intros; eapply sem_wf_sub_eq_extend_cong; eauto
  | intros; eapply sem_wf_sub_eq_id_compose_right; eauto
  | intros; eapply sem_wf_sub_eq_id_compose_left; eauto
  | intros; eapply sem_wf_sub_eq_compose_assoc; eauto
  | intros; eapply sem_wf_sub_eq_extend_compose; eauto
  | intros; eapply sem_wf_sub_eq_p_extend; eauto
  | intros; eapply sem_wf_sub_eq_extend; eauto
  | intros; eapply sem_wf_sub_eq_sym; eauto
  | intros; eapply sem_wf_sub_eq_trans; eauto
  | intros; eapply sem_wf_sub_eq_subtyp; eauto
  | intros; eapply sem_wf_subtyp_refl; eauto
  | intros; eapply sem_wf_subtyp_trans; eauto
  | intros; eapply sem_wf_subtyp_univ; eauto
  | intros; eapply sem_wf_subtyp_pi; eauto
  | intros; eapply sem_wf_subtyp_sigma; eauto
  ].
Qed.

(** ** Initial environments *)

Lemma initial_env_ctx_rel : forall Γ ρ,
  ctx_ok Γ -> initial_env Γ ρ -> ctx_rel Γ ρ ρ.
Proof.
  intros Γ ρ Hok Hinit. induction Hinit.
  - exact I.
  - destruct Hok as [Hok1 Hok2].
    specialize (IHHinit Hok1). simpl. split; [exact IHHinit|].
    destruct Hok2 as [i Hok2]. destruct (Hok2 _ _ IHHinit) as (a0 & a' & R & Ha0 & Ha' & Hp).
    assert (a0 = a) by (eapply eval_exp_det; eauto). subst a0.
    assert (a' = a) by (eapply eval_exp_det; eauto). subst a'.
    exists i, a, a, R. repeat split; auto.
    simpl. eapply pue_realize_bot; [exact Hp | apply per_bot_var].
Qed.

Theorem completeness : forall {Γ M M' A},
  {{ Γ ⊢ M ≈ M' : A }} ->
  exists W, nbe Γ M A W /\ nbe Γ M' A W.
Proof.
  intros Γ M M' A H.
  destruct fundamental as (_ & _ & _ & _ & Hfund & _).
  destruct (Hfund _ _ _ _ H) as [Hok [i0 Hsem]].
  (* obtain an initial environment *)
  assert (Hinit : exists ρ, initial_env Γ ρ).
  { clear - Hok. induction Γ as [|B Γ IH].
    - exists empty_env. constructor.
    - destruct Hok as [Hok1 Hok2]. destruct (IH Hok1) as [ρ Hρ].
      pose proof (initial_env_ctx_rel _ _ Hok1 Hρ) as Hr.
      destruct Hok2 as [i Hok2]. destruct (Hok2 _ _ Hr) as (a & a' & R & Ha & _).
      eexists. econstructor; eauto. }
  destruct Hinit as [ρ Hρ].
  pose proof (initial_env_ctx_rel _ _ Hok Hρ) as Hr.
  destruct (Hsem _ _ Hr) as (R & (a & a' & Ha & Ha' & Hp) & (m & m' & Hm & Hm' & HR)).
  destruct (pue_realize_top _ _ _ _ _ _ Hp HR (length Γ)) as (W & HW & HW').
  exists W. split.
  - econstructor; [exact Hρ | exact Ha | exact Hm | exact HW].
  - econstructor; [exact Hρ | exact Ha' | exact Hm' | exact HW'].
Qed.
