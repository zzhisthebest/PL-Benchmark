From Mctt.Algorithmic.Typing Require Import Definitions.

From Mctt.Core Require Import Base.

From Mctt.Frontend Require Import Elaborator.

Import Domain_Notations.

From Stdlib Require Import Lia PeanoNat List Relations Morphisms RelationClasses Setoid.
From Stdlib Require Import Lia PeanoNat List Relations Wf_nat.
From Stdlib Require Import Lia PeanoNat List Relations.
From Stdlib Require Import Lia PeanoNat List.


Generalizable All Variables.

Scheme wf_ctx_mut_ind := Induction for wf_ctx Sort Prop
with wf_ctx_sub_mut_ind := Induction for wf_ctx_sub Sort Prop
with wf_exp_mut_ind := Induction for wf_exp Sort Prop
with wf_sub_mut_ind := Induction for wf_sub Sort Prop
with wf_exp_eq_mut_ind := Induction for wf_exp_eq Sort Prop
with wf_sub_eq_mut_ind := Induction for wf_sub_eq Sort Prop
with wf_subtyp_mut_ind := Induction for wf_subtyp Sort Prop.

Combined Scheme syntactic_wf_mut_ind from wf_ctx_mut_ind, wf_ctx_sub_mut_ind, wf_exp_mut_ind, wf_sub_mut_ind, wf_exp_eq_mut_ind, wf_sub_eq_mut_ind, wf_subtyp_mut_ind.

Scheme eval_exp_mut_ind := Induction for eval_exp Sort Prop
with eval_natrec_mut_ind := Induction for eval_natrec Sort Prop
with eval_app_mut_ind := Induction for eval_app Sort Prop
with eval_snd_mut_ind := Induction for eval_snd Sort Prop
with eval_eqrec_mut_ind := Induction for eval_eqrec Sort Prop
with eval_sub_mut_ind := Induction for eval_sub Sort Prop.

Combined Scheme eval_mut_ind from eval_exp_mut_ind, eval_natrec_mut_ind, eval_app_mut_ind, eval_snd_mut_ind, eval_eqrec_mut_ind, eval_sub_mut_ind.

Scheme read_nf_mut_ind := Induction for read_nf Sort Prop
with read_ne_mut_ind := Induction for read_ne Sort Prop
with read_typ_mut_ind := Induction for read_typ Sort Prop.

Combined Scheme read_mut_ind from read_nf_mut_ind, read_ne_mut_ind, read_typ_mut_ind.

(* ===== Sem.v ===== *)

Module Sem.

(** * Determinism *)

Lemma eval_fst_det_aux : forall m r1 r2, eval_fst m r1 -> eval_fst m r2 -> r1 = r2.
Proof. intros * H1 H2; inversion H1; subst; inversion H2; subst; reflexivity. Qed.

Lemma eval_det_all :
  (forall M ρ m1, eval_exp M ρ m1 -> forall m2, eval_exp M ρ m2 -> m1 = m2) /\
  (forall A MZ MS m ρ r1, eval_natrec A MZ MS m ρ r1 -> forall r2, eval_natrec A MZ MS m ρ r2 -> r1 = r2) /\
  (forall m n r1, eval_app m n r1 -> forall r2, eval_app m n r2 -> r1 = r2) /\
  (forall m r1, eval_snd m r1 -> forall r2, eval_snd m r2 -> r1 = r2) /\
  (forall a B BR m1 m2 n ρ r1, eval_eqrec a B BR m1 m2 n ρ r1 -> forall r2, eval_eqrec a B BR m1 m2 n ρ r2 -> r1 = r2) /\
  (forall σ ρ ρ1, eval_sub σ ρ ρ1 -> forall ρ2, eval_sub σ ρ ρ2 -> ρ1 = ρ2).
Proof.
  apply eval_mut_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end; try reflexivity;
    repeat match goal with
    | H : eval_fst ?m ?r1, H' : eval_fst ?m ?r2 |- _ =>
        let e := fresh in pose proof (eval_fst_det_aux _ _ _ H H') as e; clear H'; subst
    | H : forall _ : _, _ -> _ = _, H' : _ |- _ =>
        let e := fresh in pose proof (H _ H') as e; clear H; subst
    end; try reflexivity; try congruence.
Qed.

Lemma eval_exp_det : forall M ρ m1 m2, eval_exp M ρ m1 -> eval_exp M ρ m2 -> m1 = m2.
Proof. intros; eapply (proj1 eval_det_all); eauto. Qed.
Lemma eval_natrec_det : forall A MZ MS m ρ r1 r2, eval_natrec A MZ MS m ρ r1 -> eval_natrec A MZ MS m ρ r2 -> r1 = r2.
Proof. intros; eapply (proj1 (proj2 eval_det_all)); eauto. Qed.
Lemma eval_app_det : forall m n r1 r2, eval_app m n r1 -> eval_app m n r2 -> r1 = r2.
Proof. intros; eapply (proj1 (proj2 (proj2 eval_det_all))); eauto. Qed.
Lemma eval_fst_det : forall m r1 r2, eval_fst m r1 -> eval_fst m r2 -> r1 = r2.
Proof. exact eval_fst_det_aux. Qed.
Lemma eval_snd_det : forall m r1 r2, eval_snd m r1 -> eval_snd m r2 -> r1 = r2.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 eval_det_all)))); eauto. Qed.
Lemma eval_eqrec_det : forall a B BR m1 m2 n ρ r1 r2, eval_eqrec a B BR m1 m2 n ρ r1 -> eval_eqrec a B BR m1 m2 n ρ r2 -> r1 = r2.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 (proj2 eval_det_all))))); eauto. Qed.
Lemma eval_sub_det : forall σ ρ ρ1 ρ2, eval_sub σ ρ ρ1 -> eval_sub σ ρ ρ2 -> ρ1 = ρ2.
Proof. intros; eapply (proj2 (proj2 (proj2 (proj2 (proj2 eval_det_all))))); eauto. Qed.

Lemma read_det_all :
  (forall s m W1, read_nf s m W1 -> forall W2, read_nf s m W2 -> W1 = W2) /\
  (forall s m W1, read_ne s m W1 -> forall W2, read_ne s m W2 -> W1 = W2) /\
  (forall s m W1, read_typ s m W1 -> forall W2, read_typ s m W2 -> W1 = W2).
Proof.
  apply read_mut_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end; try reflexivity;
    repeat match goal with
    | H : eval_fst ?m ?r1, H' : eval_fst ?m ?r2 |- _ =>
        let e := fresh in pose proof (eval_fst_det _ _ _ H H') as e; clear H'; subst
    | H : eval_exp ?M ?ρ ?r1, H' : eval_exp ?M ?ρ ?r2 |- _ =>
        let e := fresh in pose proof (eval_exp_det _ _ _ _ H H') as e; clear H'; subst
    | H : eval_app ?M ?ρ ?r1, H' : eval_app ?M ?ρ ?r2 |- _ =>
        let e := fresh in pose proof (eval_app_det _ _ _ _ H H') as e; clear H'; subst
    | H : eval_snd ?M ?r1, H' : eval_snd ?M ?r2 |- _ =>
        let e := fresh in pose proof (eval_snd_det _ _ _ H H') as e; clear H'; subst
    | H : forall _ : _, _ -> _ = _, H' : _ |- _ =>
        let e := fresh in pose proof (H _ H') as e; clear H; subst
    end; try reflexivity; try congruence.
Qed.

Lemma read_nf_det : forall s m W1 W2, read_nf s m W1 -> read_nf s m W2 -> W1 = W2.
Proof. intros; eapply (proj1 read_det_all); eauto. Qed.
Lemma read_ne_det : forall s m W1 W2, read_ne s m W1 -> read_ne s m W2 -> W1 = W2.
Proof. intros; eapply (proj1 (proj2 read_det_all)); eauto. Qed.
Lemma read_typ_det : forall s m W1 W2, read_typ s m W1 -> read_typ s m W2 -> W1 = W2.
Proof. intros; eapply (proj2 (proj2 read_det_all)); eauto. Qed.
Lemma initial_env_det : forall Γ ρ1 ρ2, initial_env Γ ρ1 -> initial_env Γ ρ2 -> ρ1 = ρ2.
Proof.
  intros Γ ρ1 ρ2 H1; revert ρ2; induction H1; intros ρ2 H2; inversion H2; subst; auto.
  match goal with H : initial_env _ _ |- _ => pose proof (IHinitial_env _ H); subst end.
  match goal with H : eval_exp _ _ _, H' : eval_exp _ _ _ |- _ => pose proof (eval_exp_det _ _ _ _ H H'); subst end; reflexivity.
Qed.
Ltac sem_det_rw :=
  repeat match goal with
  | H : eval_exp ?M ?ρ ?r1, H' : eval_exp ?M ?ρ ?r2 |- _ =>
      let e := fresh in pose proof (eval_exp_det _ _ _ _ H H') as e; clear H'; subst
  | H : initial_env ?Γ ?r1, H' : initial_env ?Γ ?r2 |- _ =>
      let e := fresh in pose proof (initial_env_det _ _ _ H H') as e; clear H'; subst
  end.

Lemma nbe_det : forall Γ M A W1 W2, nbe Γ M A W1 -> nbe Γ M A W2 -> W1 = W2.
Proof.
  intros * H1 H2; inversion H1; inversion H2; subst; sem_det_rw; eapply read_nf_det; eauto.
Qed.
Lemma nbe_ty_det : forall Γ A W1 W2, nbe_ty Γ A W1 -> nbe_ty Γ A W2 -> W1 = W2.
Proof.
  intros * H1 H2; inversion H1; inversion H2; subst; sem_det_rw; eapply read_typ_det; eauto.
Qed.

(** * PER model *)

Definition rel_iff (R R' : relation domain) : Prop := forall x y, R x y <-> R' x y.

Definition per_bot : relation domain_ne :=
  fun m n => forall s, exists L, read_ne s m L /\ read_ne s n L.
Definition per_top : relation domain_nf :=
  fun m n => forall s, exists L, read_nf s m L /\ read_nf s n L.
Definition per_top_typ : relation domain :=
  fun a b => forall s, exists C, read_typ s a C /\ read_typ s b C.

Inductive per_nat : relation domain :=
| per_nat_zero : per_nat d_zero d_zero
| per_nat_succ : forall m n, per_nat m n -> per_nat (d_succ m) (d_succ n)
| per_nat_neut : forall a a' m n, per_bot m n -> per_nat (d_neut a m) (d_neut a' n).

Inductive per_ne : relation domain :=
| per_ne_neut : forall a a' m m', per_bot m m' -> per_ne (d_neut a m) (d_neut a' m').

(** Elements of [Eq a m1 m2] (element relation of [a] is [Ra]); only the left-hand
    endpoints are used. *)
Inductive per_eq (Ra : relation domain) (m1 m2 : domain) : relation domain :=
| per_eq_refl : forall n n', Ra m1 n -> Ra m2 n -> Ra n n' -> per_eq Ra m1 m2 (d_refl n) (d_refl n')
| per_eq_neut : forall a a' v v', per_bot v v' -> per_eq Ra m1 m2 (d_neut a v) (d_neut a' v').

Definition rel_mod_app (f c f' c' : domain) (R : relation domain) : Prop :=
  exists r r', eval_app f c r /\ eval_app f' c' r' /\ R r r'.

Definition rel_mod_proj (p p' : domain) (Rin : relation domain) (Rout : domain -> domain -> relation domain) : Prop :=
  exists x x' y y', eval_fst p x /\ eval_fst p' x' /\ eval_snd p y /\ eval_snd p' y' /\ Rin x x' /\ Rout x x' y y'.

Inductive per_univ_elem_core (i : nat) (U : nat -> relation domain) : domain -> domain -> relation domain -> Prop :=
| puec_univ : forall j R,
    j < i ->
    rel_iff R (U j) ->
    per_univ_elem_core i U (d_univ j) (d_univ j) R
| puec_nat : forall R,
    rel_iff R per_nat ->
    per_univ_elem_core i U d_nat d_nat R
| puec_pi : forall a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem_core i U a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem_core i U b b' (Rout c c')) ->
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')) ->
    per_univ_elem_core i U (d_pi a ρ B) (d_pi a' ρ' B') R
| puec_sigma : forall a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem_core i U a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem_core i U b b' (Rout c c')) ->
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout) ->
    per_univ_elem_core i U (d_sigma a ρ B) (d_sigma a' ρ' B') R
| puec_eq : forall a m1 m2 a' m1' m2' Ra R,
    per_univ_elem_core i U a a' Ra ->
    Ra m1 m1' ->
    Ra m2 m2' ->
    rel_iff R (per_eq Ra m1 m2) ->
    per_univ_elem_core i U (d_eq a m1 m2) (d_eq a' m1' m2') R
| puec_neut : forall a b a' b' R,
    per_bot b b' ->
    rel_iff R per_ne ->
    per_univ_elem_core i U (d_neut a b) (d_neut a' b') R.

(** [per_U i j] is the element relation of [𝕌@j], meaningful for [j < i]. *)
Fixpoint per_U (i : nat) : nat -> relation domain :=
  match i with
  | 0 => fun _ _ _ => False
  | S i' => fun j => if Nat.eqb j i' then (fun a b => exists R, per_univ_elem_core i' (per_U i') a b R) else per_U i' j
  end.

Definition per_univ_elem (i : nat) : domain -> domain -> relation domain -> Prop :=
  per_univ_elem_core i (per_U i).

Definition per_univ (i : nat) : relation domain := fun a b => exists R, per_univ_elem i a b R.

Lemma per_U_spec : forall i j, j < i -> per_U i j = per_univ j.
Proof.
  induction i; intros j Hj; [lia|]. simpl.
  destruct (Nat.eqb_spec j i).
  - subst; reflexivity.
  - apply IHi; lia.
Qed.


(** Convenient induction principle with [per_univ j] in the universe case. *)
Lemma per_univ_elem_ind' : forall i (P : domain -> domain -> relation domain -> Prop),
  (forall j R, j < i -> rel_iff R (per_univ j) -> P (d_univ j) (d_univ j) R) ->
  (forall R, rel_iff R per_nat -> P d_nat d_nat R) ->
  (forall a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem i a a' Rin -> P a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  P b b' (Rout c c')) ->
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')) ->
    P (d_pi a ρ B) (d_pi a' ρ' B') R) ->
  (forall a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem i a a' Rin -> P a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  P b b' (Rout c c')) ->
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout) ->
    P (d_sigma a ρ B) (d_sigma a' ρ' B') R) ->
  (forall a m1 m2 a' m1' m2' Ra R,
    per_univ_elem i a a' Ra -> P a a' Ra ->
    Ra m1 m1' -> Ra m2 m2' ->
    rel_iff R (per_eq Ra m1 m2) ->
    P (d_eq a m1 m2) (d_eq a' m1' m2') R) ->
  (forall a b a' b' R, per_bot b b' -> rel_iff R per_ne -> P (d_neut a b) (d_neut a' b') R) ->
  forall a b R, per_univ_elem i a b R -> P a b R.
Proof.
  intros i P Hu Hn Hp Hs He Hne a b R H.
  unfold per_univ_elem in H. induction H.
  - apply Hu; auto. rewrite <- (per_U_spec i j); auto.
  - apply Hn; auto.
  - eapply Hp; eauto.
  - eapply Hs; eauto.
  - eapply He; eauto.
  - eapply Hne; eauto.
Qed.


(** Constructor-style lemmas *)
Lemma rel_iff_refl : forall R, rel_iff R R.
Proof. unfold rel_iff; tauto. Qed.
Lemma rel_iff_sym : forall R R', rel_iff R R' -> rel_iff R' R.
Proof. unfold rel_iff; intros; rewrite H; tauto. Qed.
Lemma rel_iff_trans : forall R R' R'', rel_iff R R' -> rel_iff R' R'' -> rel_iff R R''.
Proof. unfold rel_iff; intros; rewrite H, H0; tauto. Qed.

Ltac sem_fold :=
  repeat match goal with
  | H : context [per_univ_elem_core ?i (per_U ?i)] |- _ => change (per_univ_elem_core i (per_U i)) with (per_univ_elem i) in H
  end.

(** inversion of a [per_univ_elem] hypothesis *)
Ltac sem_inv H :=
  unfold per_univ_elem in H; inversion H; subst; clear H; sem_fold;
  repeat match goal with
  | Hl : ?j < ?i, Hr : rel_iff _ (per_U ?i ?j) |- _ => rewrite (per_U_spec _ _ Hl) in Hr
  end.

Lemma mk_pue_univ : forall i j R, j < i -> rel_iff R (per_univ j) -> per_univ_elem i (d_univ j) (d_univ j) R.
Proof. intros. unfold per_univ_elem. constructor; auto. rewrite per_U_spec; auto. Qed.
Lemma mk_pue_nat : forall i R, rel_iff R per_nat -> per_univ_elem i d_nat d_nat R.
Proof. intros. unfold per_univ_elem. constructor; auto. Qed.
Lemma mk_pue_pi : forall i a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem i a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) ->
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')) ->
    per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R.
Proof. intros. unfold per_univ_elem. econstructor; eauto. Qed.
Lemma mk_pue_sigma : forall i a ρ B a' ρ' B' Rin (Rout : domain -> domain -> relation domain) R,
    per_univ_elem i a a' Rin ->
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) ->
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout) ->
    per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R.
Proof. intros. unfold per_univ_elem. econstructor; eauto. Qed.
Lemma mk_pue_eq : forall i a m1 m2 a' m1' m2' Ra R,
    per_univ_elem i a a' Ra -> Ra m1 m1' -> Ra m2 m2' -> rel_iff R (per_eq Ra m1 m2) ->
    per_univ_elem i (d_eq a m1 m2) (d_eq a' m1' m2') R.
Proof. intros. unfold per_univ_elem. econstructor; eauto. Qed.
Lemma mk_pue_neut : forall i a b a' b' R, per_bot b b' -> rel_iff R per_ne -> per_univ_elem i (d_neut a b) (d_neut a' b') R.
Proof. intros. unfold per_univ_elem. econstructor; eauto. Qed.

Lemma rel_mod_app_iff : forall f c f' c' R R', rel_iff R R' -> rel_mod_app f c f' c' R -> rel_mod_app f c f' c' R'.
Proof. unfold rel_mod_app, rel_iff; intros; destruct H0 as (r & r' & ? & ? & ?); exists r, r'; firstorder. Qed.

Lemma pi_char_change : forall (R Rin Rin' : relation domain) (Rout Rout' : domain -> domain -> relation domain),
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')) ->
    rel_iff Rin Rin' ->
    (forall c c', Rin c c' -> rel_iff (Rout c c') (Rout' c c')) ->
    forall f f', R f f' <-> forall c c', Rin' c c' -> rel_mod_app f c f' c' (Rout' c c').
Proof.
  intros * HR Hin Hout f f'. rewrite HR. split; intros Hf c c' Hc.
  - assert (Rin c c') by (apply Hin; auto). eapply rel_mod_app_iff; eauto.
  - eapply rel_mod_app_iff; [apply rel_iff_sym; eauto|]. apply Hf, Hin; auto.
Qed.

Lemma sigma_char_change : forall (R Rin Rin' : relation domain) (Rout Rout' : domain -> domain -> relation domain),
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout) ->
    rel_iff Rin Rin' ->
    (forall c c', Rin c c' -> rel_iff (Rout c c') (Rout' c c')) ->
    forall p p', R p p' <-> rel_mod_proj p p' Rin' Rout'.
Proof.
  intros * HR Hin Hout p p'. rewrite HR. unfold rel_mod_proj. split; intros (x & x' & y & y' & ? & ? & ? & ? & Hx & Hy).
  - exists x, x', y, y'; repeat split; auto; [apply Hin; auto | apply Hout; auto].
  - assert (Rin x x') by (apply Hin; auto). exists x, x', y, y'; repeat split; auto. apply Hout; auto.
Qed.

Lemma per_eq_iff_rel : forall Ra Ra' m1 m2, rel_iff Ra Ra' -> rel_iff (per_eq Ra m1 m2) (per_eq Ra' m1 m2).
Proof.
  unfold rel_iff; intros; split; intros Hx; destruct Hx; constructor; auto; apply H; auto.
Qed.

Lemma pi_rel_iff : forall (R R' Rin Rin' : relation domain) (Rout Rout' : domain -> domain -> relation domain),
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')) ->
    (forall f f', R' f f' <-> forall c c', Rin' c c' -> rel_mod_app f c f' c' (Rout' c c')) ->
    rel_iff Rin Rin' ->
    (forall c c', Rin c c' -> rel_iff (Rout c c') (Rout' c c')) ->
    rel_iff R R'.
Proof. intros * HR HR' Hin Hout f f'. rewrite HR'. eapply pi_char_change; eauto. Qed.

Lemma sigma_rel_iff : forall (R R' Rin Rin' : relation domain) (Rout Rout' : domain -> domain -> relation domain),
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout) ->
    (forall p p', R' p p' <-> rel_mod_proj p p' Rin' Rout') ->
    rel_iff Rin Rin' ->
    (forall c c', Rin c c' -> rel_iff (Rout c c') (Rout' c c')) ->
    rel_iff R R'.
Proof. intros * HR HR' Hin Hout p p'. rewrite HR'. eapply sigma_char_change; eauto. Qed.

Lemma per_univ_elem_univ : forall i j, j < i -> per_univ_elem i (d_univ j) (d_univ j) (per_univ j).
Proof.
  intros. unfold per_univ_elem. constructor; auto.
  rewrite per_U_spec by auto. intros x y; tauto.
Qed.


(** ** PER lemmas *)
Lemma per_univ_elem_resp : forall i a b R R', per_univ_elem i a b R -> rel_iff R R' -> per_univ_elem i a b R'.
Proof.
  intros i a b R R' H HRR. unfold per_univ_elem in *.
  destruct H; [econstructor 1|econstructor 2|econstructor 3|econstructor 4|econstructor 5|econstructor 6];
    eauto; unfold rel_iff in *; intros; rewrite <- HRR; auto.
Qed.

Lemma per_univ_elem_cumu : forall i i' a b R, per_univ_elem i a b R -> i <= i' -> per_univ_elem i' a b R.
Proof.
  intros i i' a b R H. revert i'. induction H using per_univ_elem_ind'; intros i' Hle.
  - apply mk_pue_univ; auto; lia.
  - apply mk_pue_nat; auto.
  - eapply mk_pue_pi; eauto.
  - eapply mk_pue_sigma; eauto.
  - eapply mk_pue_eq; eauto.
  - eapply mk_pue_neut; eauto.
Qed.

Lemma per_univ_elem_left_det : forall i i' a b b' R R', per_univ_elem i a b R -> per_univ_elem i' a b' R' -> rel_iff R R'.
Proof.
  intros i i' a b b' R R' H. revert i' b' R'.
  induction H using per_univ_elem_ind'; intros i' b0 R0 H'; sem_inv H'.
  - eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
  - eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
  - (* pi *)
    match goal with
    | Hd' : per_univ_elem _ a _ ?Rin2 |- _ => pose proof (IHper_univ_elem _ _ _ Hd') as Hin
    end.
    eapply pi_rel_iff; eauto.
    intros c c' Hc. destruct (H0 _ _ Hc) as (b & b' & Hb & Hb').
    assert (Hc' : Rin0 c c') by (apply Hin; auto).
    match goal with
    | Htot : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
    end.
    assert (b2 = b) by (eapply eval_exp_det; eauto); subst. eauto.
  - (* sigma *)
    match goal with
    | Hd' : per_univ_elem _ a _ ?Rin2 |- _ => pose proof (IHper_univ_elem _ _ _ Hd') as Hin
    end.
    eapply sigma_rel_iff; eauto.
    intros c c' Hc. destruct (H0 _ _ Hc) as (b & b' & Hb & Hb').
    assert (Hc' : Rin0 c c') by (apply Hin; auto).
    match goal with
    | Htot : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
    end.
    assert (b2 = b) by (eapply eval_exp_det; eauto); subst. eauto.
  - (* eq *)
    match goal with
    | Hd' : per_univ_elem _ a _ ?Ra2 |- _ => pose proof (IHper_univ_elem _ _ _ Hd') as Hin
    end.
    eapply rel_iff_trans; [eauto|]. eapply rel_iff_trans; [apply per_eq_iff_rel; eauto|].
    apply rel_iff_sym; auto.
  - eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
Qed.

Lemma sem_per_bot_sym : forall m n, per_bot m n -> per_bot n m.
Proof. unfold per_bot; intros m n H s; destruct (H s) as (L & ? & ?); eauto. Qed.
Lemma sem_per_bot_trans : forall m n o, per_bot m n -> per_bot n o -> per_bot m o.
Proof.
  unfold per_bot; intros m n o H H' s; destruct (H s) as (L & ? & ?); destruct (H' s) as (L' & ? & ?).
  assert (L = L') by (eapply read_ne_det; eauto); subst; eauto.
Qed.
Lemma sem_per_nat_sym : forall m n, per_nat m n -> per_nat n m.
Proof. induction 1; constructor; auto using sem_per_bot_sym. Qed.
Lemma sem_per_nat_trans : forall m n o, per_nat m n -> per_nat n o -> per_nat m o.
Proof.
  intros m n o H; revert o; induction H; intros o H'; inversion H'; subst; constructor; eauto using sem_per_bot_trans.
Qed.
Lemma sem_per_ne_sym : forall m n, per_ne m n -> per_ne n m.
Proof. destruct 1; constructor; auto using sem_per_bot_sym. Qed.
Lemma sem_per_ne_trans : forall m n o, per_ne m n -> per_ne n o -> per_ne m o.
Proof. destruct 1; intros H'; inversion H'; subst; constructor; eauto using sem_per_bot_trans. Qed.

Lemma per_eq_ends_iff : forall (Ra : relation domain) m1 m2 n1 n2,
    (forall x y, Ra x y -> Ra y x) -> (forall x y z, Ra x y -> Ra y z -> Ra x z) ->
    Ra m1 n1 -> Ra m2 n2 -> rel_iff (per_eq Ra m1 m2) (per_eq Ra n1 n2).
Proof.
  intros * Hs Ht H1 H2 x y; split; intros Hx; destruct Hx; constructor; eauto.
Qed.

Lemma sem_pue_eq_inv_r : forall i a a' m1' m2' R, per_univ_elem i a (d_eq a' m1' m2') R ->
    exists a2 n1 n2 Ra2, a = d_eq a2 n1 n2 /\ per_univ_elem i a2 a' Ra2 /\ Ra2 n1 m1' /\ Ra2 n2 m2' /\
                    rel_iff R (per_eq Ra2 n1 n2).
Proof. intros. sem_inv H. do 4 eexists; split; [reflexivity|split; [eassumption|split; [eassumption|split; eassumption]]]. Qed.
Lemma sem_pue_eq_inv_l : forall i a' m1' m2' c R, per_univ_elem i (d_eq a' m1' m2') c R ->
    exists a2 n1 n2 Ra2, c = d_eq a2 n1 n2 /\ per_univ_elem i a' a2 Ra2 /\ Ra2 m1' n1 /\ Ra2 m2' n2 /\
                    rel_iff R (per_eq Ra2 m1' m2').
Proof. intros. sem_inv H. do 4 eexists; split; [reflexivity|split; [eassumption|split; [eassumption|split; eassumption]]]. Qed.

Definition sem_Q (i : nat) (a b : domain) (R : relation domain) : Prop :=
  (forall x y, R x y -> R y x) /\
  (forall x y z, R x y -> R y z -> R x z) /\
  per_univ_elem i b a R /\
  (forall i' a' R', per_univ_elem i' a' b R' -> rel_iff R R') /\
  (forall i' c R', per_univ_elem i' b c R' -> per_univ_elem i a c R).

Lemma sem_Q_step : forall i, (forall j, j < i -> forall a b R, per_univ_elem j a b R -> sem_Q j a b R) ->
    forall a b R, per_univ_elem i a b R -> sem_Q i a b R.
Proof.
  intros i IHl.
  apply (per_univ_elem_ind' i (sem_Q i));
    [intros j R Hj HR | intros R HR
    | intros a ρ B a' ρ' B' Rin Rout R Hd IHd Htot Hcod IHcod HR
    | intros a ρ B a' ρ' B' Rin Rout R Hd IHd Htot Hcod IHcod HR
    | intros a m1 m2 a' m1' m2' Ra R Hd IHd H1 H2 HR | intros a b a' b' R Hb HR].
  - (* univ *)
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR in Hxy. apply HR. destruct Hxy as (R0 & H0).
      exists R0. apply (IHl j Hj _ _ _ H0).
    + intros x y z Hxy Hyz. apply HR in Hxy, Hyz. apply HR. destruct Hxy as (R0 & H0). destruct Hyz as (R1 & H1).
      exists R0. eapply (IHl j Hj _ _ _ H0); eauto.
    + apply mk_pue_univ; auto.
    + intros i' a' R' H'. sem_inv H'. eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
    + intros i' c R' H'. sem_inv H'. apply mk_pue_univ; auto.
  - (* nat *)
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR; apply HR in Hxy. apply sem_per_nat_sym; auto.
    + intros x y z Hxy Hyz. apply HR; apply HR in Hxy, Hyz. eapply sem_per_nat_trans; eauto.
    + apply mk_pue_nat; auto.
    + intros i' a' R' H'. sem_inv H'. eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
    + intros i' c R' H'. sem_inv H'. apply mk_pue_nat; auto.
  - (* pi *)
    destruct IHd as (Rin_sym & Rin_trans & Hd_sym & Hd_rdet & Hd_trans).
    assert (Rin_refl_l : forall c c', Rin c c' -> Rin c c) by (intros c c' Hc; exact (Rin_trans _ _ _ Hc (Rin_sym _ _ Hc))).
    assert (Rin_refl_r : forall c c', Rin c c' -> Rin c' c') by (intros c c' Hc; exact (Rin_trans _ _ _ (Rin_sym _ _ Hc) Hc)).
    assert (HevB : forall c c', Rin c c' -> exists b, eval_exp B (extend_env ρ c) b)
      by (intros c c' Hc; destruct (Htot _ _ Hc) as (b & ? & ? & ?); eauto).
    assert (HevB' : forall c c', Rin c c' -> exists b', eval_exp B' (extend_env ρ' c') b')
      by (intros c c' Hc; destruct (Htot _ _ Hc) as (? & b' & ? & ?); eauto).
    assert (Hout : forall c c' d d', Rin c c' -> Rin d d' -> Rin c d -> rel_iff (Rout c c') (Rout d d')).
    { intros c c' d d' Hcc Hdd Hcd.
      destruct (HevB _ _ Hcc) as (bc & Hbc). destruct (HevB _ _ Hdd) as (bd & Hbd).
      destruct (HevB' _ _ Hcc) as (b'c' & Hb'c'). destruct (HevB' _ _ Hcd) as (b'd & Hb'd).
      destruct (HevB' _ _ Hdd) as (b'd' & Hb'd').
      assert (Hd_d : Rin d d) by exact (Rin_refl_l _ _ Hdd).
      eapply rel_iff_trans; [eapply per_univ_elem_left_det; [apply (Hcod c c' bc b'c'); auto | apply (Hcod c d bc b'd); auto]|].
      eapply rel_iff_trans.
      { destruct (IHcod c d bc b'd Hcd Hbc Hb'd) as (_ & _ & _ & Hr & _). eapply Hr. apply (Hcod d d bd b'd); auto. }
      eapply per_univ_elem_left_det; [apply (Hcod d d bd b'd); auto | apply (Hcod d d' bd b'd'); auto]. }
    split; [|split; [|split; [|split]]].
    + intros f f' Hf. rewrite HR in Hf |- *. intros c c' Hc.
      assert (Hc' : Rin c' c) by auto.
      destruct (Hf c' c Hc') as (r & r' & Ha & Ha' & Hr).
      exists r', r. split; [auto|split; [auto|]].
      destruct (HevB _ _ Hc') as (bc' & ?). destruct (HevB' _ _ Hc') as (b'c & ?).
      destruct (IHcod c' c bc' b'c Hc' ltac:(auto) ltac:(auto)) as (Hs & _).
      apply (Hout c' c c c'); auto.
    + intros f f' f'' Hf Hf'. rewrite HR in Hf, Hf' |- *. intros c c' Hc.
      destruct (Hf c c (Rin_refl_l _ _ Hc)) as (r1 & r1' & Ha1 & Ha1' & Hr1).
      destruct (Hf' c c' Hc) as (r2 & r2' & Ha2 & Ha2' & Hr2).
      assert (r2 = r1') by (eapply eval_app_det; eauto); subst.
      exists r1, r2'. split; [auto|split; [auto|]].
      destruct (HevB _ _ Hc) as (bc & ?). destruct (HevB' _ _ Hc) as (b'c' & ?).
      destruct (IHcod c c' bc b'c' Hc ltac:(auto) ltac:(auto)) as (_ & Ht & _).
      eapply Ht; [|eauto]. apply (Hout c c c c' (Rin_refl_l _ _ Hc) Hc (Rin_refl_l _ _ Hc)); auto.
    + eapply mk_pue_pi with (Rout := fun c c' => Rout c' c); [exact Hd_sym| | |].
      * intros c c' Hc. destruct (HevB' _ _ (Rin_sym _ _ Hc)) as (b1 & ?).
        destruct (HevB _ _ (Rin_sym _ _ Hc)) as (b2 & ?). eauto.
      * intros c c' b b' Hc Hb Hb'.
        destruct (IHcod c' c b' b (Rin_sym _ _ Hc) Hb' Hb) as (_ & _ & Hs & _). auto.
      * eapply pi_char_change; [exact HR|apply rel_iff_refl|].
        intros c c' Hc. apply Hout; auto.
    + intros i' a1 R' H'. sem_inv H'.
      match goal with
      | Hd' : per_univ_elem _ _ a' ?Rin2 |- _ => pose proof (Hd_rdet _ _ _ Hd') as Hin
      end.
      eapply pi_rel_iff; eauto.
      intros c c' Hc.
      destruct (HevB _ _ Hc) as (bc & Hbc). destruct (HevB' _ _ Hc) as (b'c' & Hb'c').
      assert (Hc' : Rin0 c c') by (apply Hin; auto).
      match goal with
      | Htot2 : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot2 _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
      end.
      assert (b3 = b'c') by (eapply eval_exp_det; eauto); subst.
      destruct (IHcod c c' bc b'c' Hc Hbc Hb'c') as (_ & _ & _ & Hr & _). eapply Hr; eauto.
    + intros i' c0 R' H'. sem_inv H'.
      match goal with
      | Hd' : per_univ_elem _ a' _ ?Rin2 |- _ =>
          pose proof (Hd_trans _ _ _ Hd') as Hd2; pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Hd_sym Hd') as Hin
      end.
      eapply mk_pue_pi; [exact Hd2| | |exact HR].
      * intros c c' Hc. destruct (HevB _ _ Hc) as (bc & ?).
        assert (Hc' : Rin0 c' c') by (apply Hin; exact (Rin_refl_r _ _ Hc)).
        match goal with
        | Htot2 : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot2 _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
        end. eauto.
      * intros c c' b b2 Hc Hb Hb2.
        destruct (HevB' _ _ Hc) as (b' & Hb').
        assert (Hc' : Rin0 c' c') by (apply Hin; exact (Rin_refl_r _ _ Hc)).
        destruct (IHcod c c' b b' Hc Hb Hb') as (_ & _ & _ & _ & Htr).
        eapply Htr; eauto.
  - (* sigma *)
    destruct IHd as (Rin_sym & Rin_trans & Hd_sym & Hd_rdet & Hd_trans).
    assert (Rin_refl_l : forall c c', Rin c c' -> Rin c c) by (intros c c' Hc; exact (Rin_trans _ _ _ Hc (Rin_sym _ _ Hc))).
    assert (Rin_refl_r : forall c c', Rin c c' -> Rin c' c') by (intros c c' Hc; exact (Rin_trans _ _ _ (Rin_sym _ _ Hc) Hc)).
    assert (HevB : forall c c', Rin c c' -> exists b, eval_exp B (extend_env ρ c) b)
      by (intros c c' Hc; destruct (Htot _ _ Hc) as (b & ? & ? & ?); eauto).
    assert (HevB' : forall c c', Rin c c' -> exists b', eval_exp B' (extend_env ρ' c') b')
      by (intros c c' Hc; destruct (Htot _ _ Hc) as (? & b' & ? & ?); eauto).
    assert (Hout : forall c c' d d', Rin c c' -> Rin d d' -> Rin c d -> rel_iff (Rout c c') (Rout d d')).
    { intros c c' d d' Hcc Hdd Hcd.
      destruct (HevB _ _ Hcc) as (bc & Hbc). destruct (HevB _ _ Hdd) as (bd & Hbd).
      destruct (HevB' _ _ Hcc) as (b'c' & Hb'c'). destruct (HevB' _ _ Hcd) as (b'd & Hb'd).
      destruct (HevB' _ _ Hdd) as (b'd' & Hb'd').
      assert (Hd_d : Rin d d) by exact (Rin_refl_l _ _ Hdd).
      eapply rel_iff_trans; [eapply per_univ_elem_left_det; [apply (Hcod c c' bc b'c'); auto | apply (Hcod c d bc b'd); auto]|].
      eapply rel_iff_trans.
      { destruct (IHcod c d bc b'd Hcd Hbc Hb'd) as (_ & _ & _ & Hr & _). eapply Hr. apply (Hcod d d bd b'd); auto. }
      eapply per_univ_elem_left_det; [apply (Hcod d d bd b'd); auto | apply (Hcod d d' bd b'd'); auto]. }
    split; [|split; [|split; [|split]]].
    + intros p p' Hp. rewrite HR in Hp |- *.
      destruct Hp as (x & x' & y & y' & Hx & Hx' & Hy & Hy' & Hxx & Hyy).
      exists x', x, y', y. repeat split; auto.
      destruct (HevB _ _ Hxx) as (bx & ?). destruct (HevB' _ _ Hxx) as (b'x' & ?).
      destruct (IHcod x x' bx b'x' Hxx ltac:(auto) ltac:(auto)) as (Hs & _).
      apply (Hout x x' x' x); auto.
    + intros p p' p'' Hp Hp'. rewrite HR in Hp, Hp' |- *.
      destruct Hp as (x & x' & y & y' & Hx & Hx' & Hy & Hy' & Hxx & Hyy).
      destruct Hp' as (x2 & x'' & y2 & y'' & Hx2 & Hx'' & Hy2 & Hy'' & Hxx' & Hyy').
      assert (x2 = x') by (eapply eval_fst_det; eauto); subst.
      assert (y2 = y') by (eapply eval_snd_det; eauto); subst.
      assert (Hx3 : Rin x x'') by exact (Rin_trans _ _ _ Hxx Hxx').
      exists x, x'', y, y''. repeat split; auto.
      destruct (HevB _ _ Hx3) as (bx & ?). destruct (HevB' _ _ Hx3) as (b'x & ?).
      destruct (IHcod x x'' bx b'x Hx3 ltac:(auto) ltac:(auto)) as (_ & Ht & _).
      apply Ht with y'.
      * apply (Hout x x' x x'' Hxx Hx3 (Rin_refl_l _ _ Hxx)); auto.
      * apply (Hout _ x'' x x'' Hxx' Hx3 (Rin_sym _ _ Hxx)); auto.
    + eapply mk_pue_sigma with (Rout := fun c c' => Rout c' c); [exact Hd_sym| | |].
      * intros c c' Hc. destruct (HevB' _ _ (Rin_sym _ _ Hc)) as (b1 & ?).
        destruct (HevB _ _ (Rin_sym _ _ Hc)) as (b2 & ?). eauto.
      * intros c c' b b' Hc Hb Hb'.
        destruct (IHcod c' c b' b (Rin_sym _ _ Hc) Hb' Hb) as (_ & _ & Hs & _). auto.
      * eapply sigma_char_change; [exact HR|apply rel_iff_refl|].
        intros c c' Hc. apply Hout; auto.
    + intros i' a1 R' H'. sem_inv H'.
      match goal with
      | Hd' : per_univ_elem _ _ a' ?Rin2 |- _ => pose proof (Hd_rdet _ _ _ Hd') as Hin
      end.
      eapply sigma_rel_iff; eauto.
      intros c c' Hc.
      destruct (HevB _ _ Hc) as (bc & Hbc). destruct (HevB' _ _ Hc) as (b'c' & Hb'c').
      assert (Hc' : Rin0 c c') by (apply Hin; auto).
      match goal with
      | Htot2 : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot2 _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
      end.
      assert (b3 = b'c') by (eapply eval_exp_det; eauto); subst.
      destruct (IHcod c c' bc b'c' Hc Hbc Hb'c') as (_ & _ & _ & Hr & _). eapply Hr; eauto.
    + intros i' c0 R' H'. sem_inv H'.
      match goal with
      | Hd' : per_univ_elem _ a' _ ?Rin2 |- _ =>
          pose proof (Hd_trans _ _ _ Hd') as Hd2; pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Hd_sym Hd') as Hin
      end.
      eapply mk_pue_sigma; [exact Hd2| | |exact HR].
      * intros c c' Hc. destruct (HevB _ _ Hc) as (bc & ?).
        assert (Hc' : Rin0 c' c') by (apply Hin; exact (Rin_refl_r _ _ Hc)).
        match goal with
        | Htot2 : forall c c', Rin0 c c' -> exists _ _, _ /\ _ |- _ => destruct (Htot2 _ _ Hc') as (b2 & b3 & Hb2 & Hb3)
        end. eauto.
      * intros c c' b b2 Hc Hb Hb2.
        destruct (HevB' _ _ Hc) as (b' & Hb').
        assert (Hc' : Rin0 c' c') by (apply Hin; exact (Rin_refl_r _ _ Hc)).
        destruct (IHcod c c' b b' Hc Hb Hb') as (_ & _ & _ & _ & Htr).
        eapply Htr; eauto.
  - (* eq *)
    destruct IHd as (Ra_sym & Ra_trans & Hd_sym & Hd_rdet & Hd_trans).
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR; apply HR in Hxy. destruct Hxy as [n n' Hn1 Hn2 Hn | ? ? ? ? Hb].
      * constructor; [eapply Ra_trans; [exact Hn1|exact Hn] | eapply Ra_trans; [exact Hn2|exact Hn] | apply Ra_sym; exact Hn].
      * constructor; apply sem_per_bot_sym; exact Hb.
    + intros x y z Hxy Hyz. apply HR; apply HR in Hxy, Hyz.
      destruct Hxy as [n n' Hn1 Hn2 Hn | ? ? ? ? Hb]; inversion Hyz; subst.
      * constructor; auto. eapply Ra_trans; eauto.
      * constructor. eapply sem_per_bot_trans; eauto.
    + eapply mk_pue_eq; [exact Hd_sym | exact (Ra_sym _ _ H1) | exact (Ra_sym _ _ H2) |].
      eapply rel_iff_trans; [exact HR|]. apply per_eq_ends_iff; auto.
    + intros i' a1 R' H'. apply sem_pue_eq_inv_r in H' as (a2 & n1 & n2 & Ra2 & -> & Hd' & Hn1 & Hn2 & HR').
        pose proof (Hd_rdet _ _ _ Hd') as Hin.
        assert (Ra m1 n1) by (apply Ra_trans with m1'; [exact H1| apply Ra_sym; apply (proj2 (Hin _ _)); exact Hn1]).
        assert (Ra m2 n2) by (apply Ra_trans with m2'; [exact H2| apply Ra_sym; apply (proj2 (Hin _ _)); exact Hn2]).
        eapply rel_iff_trans; [exact HR|].
        eapply rel_iff_trans; [apply per_eq_ends_iff with (n1 := n1) (n2 := n2); auto|].
        eapply rel_iff_trans; [apply per_eq_iff_rel; exact Hin|]; apply rel_iff_sym; assumption.
    + intros i' c0 R' H'. apply sem_pue_eq_inv_l in H' as (a2 & n1 & n2 & Ra2 & -> & Hd' & Hn1 & Hn2 & HR').
        pose proof (Hd_trans _ _ _ Hd') as Hd2; pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Hd_sym Hd') as Hin.
        eapply mk_pue_eq; [exact Hd2 | apply Ra_trans with m1'; [exact H1 | apply (proj2 (Hin _ _)); exact Hn1]
                          | apply Ra_trans with m2'; [exact H2|apply (proj2 (Hin _ _)); exact Hn2] | exact HR].
  - (* neut *)
    split; [|split; [|split; [|split]]].
    + intros x y Hxy. apply HR; apply HR in Hxy. apply sem_per_ne_sym; auto.
    + intros x y z Hxy Hyz. apply HR; apply HR in Hxy, Hyz. eapply sem_per_ne_trans; eauto.
    + apply mk_pue_neut; auto using sem_per_bot_sym.
    + intros i' a1 R' H'. sem_inv H'. eapply rel_iff_trans; eauto. apply rel_iff_sym; auto.
    + intros i' c R' H'. sem_inv H'. apply mk_pue_neut; eauto using sem_per_bot_trans.
Qed.

Lemma sem_Q_all : forall i a b R, per_univ_elem i a b R -> sem_Q i a b R.
Proof.
  assert (forall n i, i <= n -> forall a b R, per_univ_elem i a b R -> sem_Q i a b R).
  { induction n; intros i Hi; apply sem_Q_step; intros j Hj; apply IHn || lia; lia. }
  eauto.
Qed.

Lemma per_univ_elem_right_det : forall i i' a a' b R R', per_univ_elem i a b R -> per_univ_elem i' a' b R' -> rel_iff R R'.
Proof. intros. eapply (sem_Q_all _ _ _ _ H); eauto. Qed.

Lemma per_univ_elem_sym : forall i a b R, per_univ_elem i a b R -> per_univ_elem i b a R.
Proof. intros. apply (sem_Q_all _ _ _ _ H). Qed.

Lemma per_univ_elem_trans : forall i i' a b c R R', per_univ_elem i a b R -> per_univ_elem i' b c R' -> per_univ_elem i a c R.
Proof. intros. eapply (sem_Q_all _ _ _ _ H); eauto. Qed.

Lemma per_univ_elem_refl_l : forall i a b R, per_univ_elem i a b R -> per_univ_elem i a a R.
Proof. intros. eapply per_univ_elem_trans; eauto using per_univ_elem_sym. Qed.

Lemma per_univ_elem_refl_r : forall i a b R, per_univ_elem i a b R -> per_univ_elem i b b R.
Proof. intros. eapply per_univ_elem_refl_l, per_univ_elem_sym; eauto. Qed.

Lemma per_elem_sym : forall i a b R x y, per_univ_elem i a b R -> R x y -> R y x.
Proof. intros i a b R x y H. destruct (sem_Q_all _ _ _ _ H) as (Hs & _). auto. Qed.

Lemma per_elem_trans : forall i a b R x y z, per_univ_elem i a b R -> R x y -> R y z -> R x z.
Proof. intros i a b R x y z H. destruct (sem_Q_all _ _ _ _ H) as (_ & Ht & _). eauto. Qed.

Lemma per_elem_refl_l : forall i a b R x y, per_univ_elem i a b R -> R x y -> R x x.
Proof. intros. eapply per_elem_trans; eauto. eapply per_elem_sym; eauto. Qed.

Lemma per_elem_refl_r : forall i a b R x y, per_univ_elem i a b R -> R x y -> R y y.
Proof. intros. eapply per_elem_trans; eauto. eapply per_elem_sym; eauto. Qed.

Lemma per_univ_sym : forall i a b, per_univ i a b -> per_univ i b a.
Proof. intros i a b (R & H). exists R. apply per_univ_elem_sym; auto. Qed.

Lemma per_univ_trans : forall i a b c, per_univ i a b -> per_univ i b c -> per_univ i a c.
Proof. intros i a b c (R & H) (R2 & H2). exists R. eapply per_univ_elem_trans; eauto. Qed.

Lemma per_bot_sym : forall m n, per_bot m n -> per_bot n m.
Proof. exact sem_per_bot_sym. Qed.

Lemma per_bot_trans : forall m n o, per_bot m n -> per_bot n o -> per_bot m o.
Proof. exact sem_per_bot_trans. Qed.

Lemma per_bot_var : forall x, per_bot (d_var x) (d_var x).
Proof. intros x s. eexists; split; constructor. Qed.


(** ** Semantic subtyping *)
Inductive per_subtyp : nat -> domain -> domain -> Prop :=
| per_subtyp_neut : forall i a a' b b', per_bot b b' -> per_subtyp i (d_neut a b) (d_neut a' b')
| per_subtyp_nat : forall i, per_subtyp i d_nat d_nat
| per_subtyp_univ : forall i j j', j <= j' -> j' < i -> per_subtyp i (d_univ j) (d_univ j')
| per_subtyp_pi : forall i a ρ B a' ρ' B' Rin R R',
    per_univ_elem i a a' Rin ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> per_subtyp i b b') ->
    per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R ->
    per_univ_elem i (d_pi a' ρ' B') (d_pi a' ρ' B') R' ->
    per_subtyp i (d_pi a ρ B) (d_pi a' ρ' B')
| per_subtyp_sigma : forall i a ρ B a' ρ' B' Rin R R',
    per_univ_elem i a a' Rin ->
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' -> per_subtyp i b b') ->
    per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R ->
    per_univ_elem i (d_sigma a' ρ' B') (d_sigma a' ρ' B') R' ->
    per_subtyp i (d_sigma a ρ B) (d_sigma a' ρ' B')
| per_subtyp_eq : forall i a m1 m2 a' m1' m2' R,
    per_univ_elem i (d_eq a m1 m2) (d_eq a' m1' m2') R ->
    per_subtyp i (d_eq a m1 m2) (d_eq a' m1' m2').

Lemma sem_pue_pi_inv : forall i a ρ B a' ρ' B' R, per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R ->
    exists Rin (Rout : domain -> domain -> relation domain), per_univ_elem i a a' Rin /\
      (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
      (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                    per_univ_elem i b b' (Rout c c')) /\
      (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')).
Proof. intros. sem_inv H. do 2 eexists; split; [eassumption|split; [eassumption|split; eassumption]]. Qed.
Lemma sem_pue_sigma_inv : forall i a ρ B a' ρ' B' R, per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R ->
    exists Rin (Rout : domain -> domain -> relation domain), per_univ_elem i a a' Rin /\
      (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
      (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                    per_univ_elem i b b' (Rout c c')) /\
      (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout).
Proof. intros. sem_inv H. do 2 eexists; split; [eassumption|split; [eassumption|split; eassumption]]. Qed.

Lemma sem_per_subtyp_wf : forall i a b, per_subtyp i a b -> (exists R, per_univ_elem i a a R) /\ (exists R, per_univ_elem i b b R).
Proof.
  intros i a b H; destruct H.
  - split; eexists; apply mk_pue_neut; [eapply per_bot_trans; eauto using per_bot_sym | apply rel_iff_refl
                                       | eapply per_bot_trans; eauto using per_bot_sym | apply rel_iff_refl].
  - split; eexists; apply mk_pue_nat; apply rel_iff_refl.
  - split; eexists; apply per_univ_elem_univ; lia.
  - eauto.
  - eauto.
  - split; eexists; eauto using per_univ_elem_refl_l, per_univ_elem_refl_r.
Qed.

Lemma per_subtyp_refl : forall i a b R, per_univ_elem i a b R -> per_subtyp i a b.
Proof.
  intros i a b R H. induction H using per_univ_elem_ind'.
  - apply per_subtyp_univ; lia.
  - constructor.
  - assert (Hpi : per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R) by (eapply mk_pue_pi; eauto).
    eapply per_subtyp_pi; eauto using per_univ_elem_refl_l, per_univ_elem_refl_r.
  - assert (Hpi : per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R) by (eapply mk_pue_sigma; eauto).
    eapply per_subtyp_sigma; eauto using per_univ_elem_refl_l, per_univ_elem_refl_r.
  - eapply per_subtyp_eq. eapply mk_pue_eq; eauto.
  - constructor; auto.
Qed.

Lemma per_subtyp_trans : forall i a b c, per_subtyp i a b -> per_subtyp i b c -> per_subtyp i a c.
Proof.
  intros i a b c H; revert c; induction H; intros c0 H'; inversion H'; subst.
  - constructor; eauto using per_bot_trans.
  - constructor.
  - apply per_subtyp_univ; lia.
  - (* pi *)
    rename H0 into Hcod, H1 into IH, H2 into Hwl, H3 into Hwr, H7 into Ha2, H9 into Hcod2, H11 into Hwl2, H12 into Hwr2.
    eapply per_subtyp_pi with (Rin := Rin); [eapply per_univ_elem_trans; eauto | | exact Hwl | exact Hwr2].
    intros c c' b b'' Hc Hb Hb''.
    apply sem_pue_pi_inv in Hwl2 as (Rin1 & Rout1 & Ha1 & Htot1 & _).
    pose proof (per_univ_elem_right_det _ _ _ _ _ _ _ H Ha1) as Hin1.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha2 Ha1) as Hin2.
    assert (Hc' : Rin1 c' c') by (apply Hin1; eapply per_elem_refl_r; eauto).
    destruct (Htot1 _ _ Hc') as (b' & ? & Hb' & ?).
    eapply IH; eauto.
    eapply Hcod2; eauto. apply Hin2; auto.
  - (* sigma *)
    rename H0 into Hcod, H1 into IH, H2 into Hwl, H3 into Hwr, H7 into Ha2, H9 into Hcod2, H11 into Hwl2, H12 into Hwr2.
    eapply per_subtyp_sigma with (Rin := Rin); [eapply per_univ_elem_trans; eauto | | exact Hwl | exact Hwr2].
    intros c c' b b'' Hc Hb Hb''.
    apply sem_pue_sigma_inv in Hwl2 as (Rin1 & Rout1 & Ha1 & Htot1 & _).
    pose proof (per_univ_elem_right_det _ _ _ _ _ _ _ H Ha1) as Hin1.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha2 Ha1) as Hin2.
    assert (Hc' : Rin1 c' c') by (apply Hin1; eapply per_elem_refl_r; eauto).
    destruct (Htot1 _ _ Hc') as (b' & ? & Hb' & ?).
    eapply IH; eauto.
    eapply Hcod2; eauto. apply Hin2; auto.
  - eapply per_subtyp_eq; eapply per_univ_elem_trans; eauto.
Qed.

Lemma per_subtyp_cumu : forall i i' a b, per_subtyp i a b -> i <= i' -> per_subtyp i' a b.
Proof.
  intros i i' a b H; revert i'; induction H; intros i'' Hle.
  - constructor; auto.
  - constructor.
  - apply per_subtyp_univ; lia.
  - eapply per_subtyp_pi; eauto using per_univ_elem_cumu.
  - eapply per_subtyp_sigma; eauto using per_univ_elem_cumu.
  - eapply per_subtyp_eq; eauto using per_univ_elem_cumu.
Qed.

Lemma per_subtyp_wf_l : forall i a b, per_subtyp i a b -> exists R, per_univ_elem i a a R.
Proof. intros; apply sem_per_subtyp_wf in H; tauto. Qed.

Lemma per_subtyp_wf_r : forall i a b, per_subtyp i a b -> exists R, per_univ_elem i b b R.
Proof. intros; apply sem_per_subtyp_wf in H; tauto. Qed.

(** element inclusion along subtyping *)
Lemma per_subtyp_elem : forall i j k a a' b b' R R' x y,
    per_subtyp i a b -> per_univ_elem j a a' R -> per_univ_elem k b b' R' -> R x y -> R' x y.
Proof.
  intros i j k a a' b b' R R' x y H. revert j k a' b' R R' x y.
  induction H; intros j0 k0 a0 b0 R0 R0' x y Ha Hb Hxy.
  - sem_inv Ha. sem_inv Hb. match goal with HA : rel_iff R0 _, HB : rel_iff R0' _ |- _ => apply HB; apply HA in Hxy end; auto.
  - sem_inv Ha. sem_inv Hb. match goal with HA : rel_iff R0 _, HB : rel_iff R0' _ |- _ => apply HB; apply HA in Hxy end; auto.
  - sem_inv Ha. sem_inv Hb. match goal with HA : rel_iff R0 _, HB : rel_iff R0' _ |- _ => apply HB; apply HA in Hxy end.
    destruct Hxy as (R1 & HR1). exists R1. eapply per_univ_elem_cumu; eauto.
  - (* pi *)
    rename H0 into Hcod, H1 into IH, H2 into Hwl, H3 into Hwr.
    destruct a0; try (sem_inv Ha; fail). destruct b0; try (sem_inv Hb; fail).
    apply sem_pue_pi_inv in Ha as (Rin_a & Rout_a & Ha_d & Htot_a & Hcod_a & HR_a).
    apply sem_pue_pi_inv in Hb as (Rin_b & Rout_b & Hb_d & Htot_b & Hcod_b & HR_b).
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha_d H) as Hia.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ (per_univ_elem_sym _ _ _ _ H) Hb_d) as Hib.
    refine (proj2 (HR_b _ _) _). pose proof (proj1 (HR_a _ _) Hxy) as Hxy0; clear Hxy; rename Hxy0 into Hxy. intros c c' Hc.
    assert (Hcc : Rin c c) by (apply Hib in Hc; eapply per_elem_refl_l; eauto).
    assert (Hc_a : Rin_a c c') by (apply Hia; apply Hib in Hc; auto).
    destruct (Hxy _ _ Hc_a) as (r & r' & Hr & Hr' & Hrr).
    exists r, r'. split; [auto|split; [auto|]].
    destruct (Htot_a _ _ Hc_a) as (bc & b1 & Hbc & Hb1).
    destruct (Htot_b _ _ Hc) as (b'c & b2 & Hb'c & Hb2).
    eapply IH with (c := c) (c' := c); eauto.
  - (* sigma *)
    rename H0 into Hcod, H1 into IH, H2 into Hwl, H3 into Hwr.
    destruct a0; try (sem_inv Ha; fail). destruct b0; try (sem_inv Hb; fail).
    apply sem_pue_sigma_inv in Ha as (Rin_a & Rout_a & Ha_d & Htot_a & Hcod_a & HR_a).
    apply sem_pue_sigma_inv in Hb as (Rin_b & Rout_b & Hb_d & Htot_b & Hcod_b & HR_b).
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha_d H) as Hia.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ (per_univ_elem_sym _ _ _ _ H) Hb_d) as Hib.
    refine (proj2 (HR_b _ _) _). pose proof (proj1 (HR_a _ _) Hxy) as Hxy0; clear Hxy; rename Hxy0 into Hxy.
    destruct Hxy as (c & c' & y1 & y2 & Hf & Hf' & Hs & Hs' & Hc_a & Hyy).
    assert (Hc : Rin c c') by (apply Hia; auto).
    assert (Hcc : Rin c c) by (eapply per_elem_refl_l; eauto).
    assert (Hc_b : Rin_b c c') by (apply Hib; auto).
    exists c, c', y1, y2. repeat split; auto.
    destruct (Htot_a _ _ Hc_a) as (bc & b1 & Hbc & Hb1).
    destruct (Htot_b _ _ Hc_b) as (b'c & b2 & Hb'c & Hb2).
    eapply IH with (c := c) (c' := c); eauto.
  - (* eq *)
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha H) as H1.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ (per_univ_elem_sym _ _ _ _ H) Hb) as H2.
    apply H2, H1; auto.
Qed.


(** ** Realizability *)
Definition sem_real (a b : domain) (R : relation domain) : Prop :=
  per_top_typ a b /\
  (forall c c', per_bot c c' -> R (d_neut a c) (d_neut b c')) /\
  (forall m m', R m m' -> per_top (d_dom a m) (d_dom b m')).

Lemma sem_realize_step : forall i, (forall j, j < i -> forall a b R, per_univ_elem j a b R -> per_top_typ a b) ->
    forall a b R, per_univ_elem i a b R -> sem_real a b R.
Proof.
  intros i IHl.
  apply (per_univ_elem_ind' i sem_real);
    [intros j R Hj HR | intros R HR
    | intros a ρ B a' ρ' B' Rin Rout R Hd IHd Htot Hcod IHcod HR
    | intros a ρ B a' ρ' B' Rin Rout R Hd IHd Htot Hcod IHcod HR
    | intros a m1 m2 a' m1' m2' Ra R Hd IHd H1 H2 HR | intros a b a' b' R Hb HR].
  - split; [|split].
    + intros s; exists (nf_typ j); split; constructor.
    + intros c c' Hc. apply HR. exists per_ne. apply mk_pue_neut; [auto|apply rel_iff_refl].
    + intros m m' Hm. apply HR in Hm. destruct Hm as (R0 & H0). intros s.
      destruct (IHl j Hj _ _ _ H0 s) as (C & ? & ?). exists C; split; constructor; auto.
  - split; [|split].
    + intros s; exists nf_nat; split; constructor.
    + intros c c' Hc; apply HR; constructor; auto.
    + intros m m' Hm; apply HR in Hm. induction Hm; intros s.
      * exists nf_zero; split; constructor.
      * destruct (IHHm s) as (L & ? & ?); exists (nf_succ L); split; constructor; auto.
      * destruct (H s) as (L & ? & ?); exists (nf_neut L); split; constructor; auto.
  - destruct IHd as (Hd1 & Hd2 & Hd3).
    assert (Hvar : forall s, Rin (d_neut a (d_var s)) (d_neut a' (d_var s))) by (intros; apply Hd2, per_bot_var).
    split; [|split].
    + intros s. destruct (Hd1 s) as (A & HA & HA').
      destruct (Htot _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHcod _ _ _ _ (Hvar s) Hb Hb') as (Hc1 & _). destruct (Hc1 (S s)) as (B0 & ? & ?).
      exists (nf_pi A B0); split; econstructor; eauto.
    + intros m m' Hm. apply (proj2 (HR _ _)). intros c c' Hc.
      destruct (Htot _ _ Hc) as (b & b' & Hb & Hb').
      exists (d_neut b (d_app m (d_dom a c))), (d_neut b' (d_app m' (d_dom a' c'))).
      split; [constructor; auto|split; [constructor; auto|]].
      destruct (IHcod _ _ _ _ Hc Hb Hb') as (_ & Hc2 & _). apply Hc2.
      intros s. destruct (Hm s) as (L & ? & ?). destruct (Hd3 _ _ Hc s) as (N & ? & ?).
      exists (ne_app L N); split; constructor; auto.
    + intros f f' Hf s. pose proof (proj1 (HR _ _) Hf) as Hf'.
      destruct (Hd1 s) as (A & HA & HA').
      destruct (Hf' _ _ (Hvar s)) as (r & r' & Hr & Hr' & Hrr).
      destruct (Htot _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHcod _ _ _ _ (Hvar s) Hb Hb') as (_ & _ & Hc3). destruct (Hc3 _ _ Hrr (S s)) as (M & ? & ?).
      exists (nf_fn A M); split; econstructor; eauto.
  - destruct IHd as (Hd1 & Hd2 & Hd3).
    assert (Hvar : forall s, Rin (d_neut a (d_var s)) (d_neut a' (d_var s))) by (intros; apply Hd2, per_bot_var).
    split; [|split].
    + intros s. destruct (Hd1 s) as (A & HA & HA').
      destruct (Htot _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHcod _ _ _ _ (Hvar s) Hb Hb') as (Hc1 & _). destruct (Hc1 (S s)) as (B0 & ? & ?).
      exists (nf_sigma A B0); split; econstructor; eauto.
    + intros m m' Hm. apply (proj2 (HR _ _)). unfold rel_mod_proj.
      assert (Hx : Rin (d_neut a (d_fst m)) (d_neut a' (d_fst m'))).
      { apply Hd2; intros s; destruct (Hm s) as (L & ? & ?); exists (ne_fst L); split; constructor; auto. }
      destruct (Htot _ _ Hx) as (b & b' & Hb & Hb').
      exists (d_neut a (d_fst m)), (d_neut a' (d_fst m')), (d_neut b (d_snd m)), (d_neut b' (d_snd m')).
      split; [constructor|split; [constructor|split; [econstructor; eauto|split; [econstructor; eauto|split; [exact Hx|]]]]].
      destruct (IHcod _ _ _ _ Hx Hb Hb') as (_ & Hc2 & _). apply Hc2.
      intros s; destruct (Hm s) as (L & ? & ?); exists (ne_snd L); split; constructor; auto.
    + intros p p' Hp s. destruct (proj1 (HR _ _) Hp) as (x & x' & y & y' & Hx & Hx' & Hy & Hy' & Hxx & Hyy).
      destruct (Hd1 s) as (A & ? & ?).
      destruct (Htot _ _ (Hvar s)) as (b & b' & Hb & Hb').
      destruct (IHcod _ _ _ _ (Hvar s) Hb Hb') as (Hc1 & _ & _). destruct (Hc1 (S s)) as (B0 & ? & ?).
      destruct (Hd3 _ _ Hxx s) as (M & ? & ?).
      destruct (Htot _ _ Hxx) as (bx & bx' & Hbx & Hbx').
      destruct (IHcod _ _ _ _ Hxx Hbx Hbx') as (_ & _ & Hc3). destruct (Hc3 _ _ Hyy s) as (N & ? & ?).
      exists (nf_pair M A N B0); split; econstructor; eauto.
  - destruct IHd as (Hd1 & Hd2 & Hd3).
    split; [|split].
    + intros s. destruct (Hd1 s) as (A & ? & ?). destruct (Hd3 _ _ H1 s) as (M1 & ? & ?).
      destruct (Hd3 _ _ H2 s) as (M2 & ? & ?). exists (nf_eq A M1 M2); split; constructor; auto.
    + intros c c' Hc. apply HR. constructor; auto.
    + intros x y Hxy s. apply HR in Hxy. destruct Hxy as [n n' _ _ Hn | ? ? v v' Hv].
      * destruct (Hd1 s) as (A & ? & ?). destruct (Hd3 _ _ Hn s) as (M & ? & ?).
        exists (nf_refl A M); split; constructor; auto.
      * destruct (Hv s) as (L & ? & ?). exists (nf_neut L); split; constructor; auto.
  - split; [|split].
    + intros s. destruct (Hb s) as (L & ? & ?). exists (nf_neut L); split; constructor; auto.
    + intros c c' Hc; apply HR; constructor; auto.
    + intros m m' Hm s. apply HR in Hm. destruct Hm as [? ? v v' Hv].
      destruct (Hv s) as (L & ? & ?). exists (nf_neut L); split; constructor; auto.
Qed.

Ltac sem_rdet :=
  repeat match goal with
  | H1 : read_ne ?s ?m ?L1, H2 : read_ne ?s ?m ?L2 |- _ =>
      let e := fresh in assert (e : L1 = L2) by (eapply read_ne_det; eauto); subst; clear H2
  | H1 : read_typ ?s ?m ?L1, H2 : read_typ ?s ?m ?L2 |- _ =>
      let e := fresh in assert (e : L1 = L2) by (eapply read_typ_det; eauto); subst; clear H2
  end.

Lemma per_univ_elem_realize : forall i a b R,
    per_univ_elem i a b R ->
    per_top_typ a b /\
    (forall c c', per_bot c c' -> R (d_neut a c) (d_neut b c')) /\
    (forall m m', R m m' -> per_top (d_dom a m) (d_dom b m')).
Proof.
  assert (forall n i, i <= n -> forall a b R, per_univ_elem i a b R -> sem_real a b R).
  { induction n; intros i Hi; apply sem_realize_step; intros j Hj a b R H; (apply IHn in H; [apply H|lia]) || lia. }
  intros. eapply H; eauto.
Qed.


Lemma per_subtyp_realize : forall i a b, per_subtyp i a b ->
    forall s A B, read_typ s a A -> read_typ s b B -> alg_subtyping_nf A B.
Proof.
  induction 1; intros s A0 B0 HA HB.
  - inversion HA; inversion HB; subst. destruct (H s) as (L & HL & HL').
    sem_rdet. apply asnf_refl; simpl; auto.
  - inversion HA; inversion HB; subst. apply asnf_refl; simpl; auto.
  - inversion HA; inversion HB; subst. apply asnf_univ; auto.
  - inversion HA; inversion HB; subst.
    destruct (per_univ_elem_realize _ _ _ _ H) as (Hr1 & Hr2 & _).
    destruct (Hr1 s) as (Ax & ? & ?). sem_rdet.
    apply asnf_pi; auto.
    eapply H1; eauto. apply Hr2, per_bot_var.
  - inversion HA; inversion HB; subst.
    destruct (per_univ_elem_realize _ _ _ _ H) as (Hr1 & Hr2 & _).
    destruct (Hr1 s) as (Ax & ? & ?). sem_rdet.
    apply asnf_sigma; auto.
    eapply H1; eauto. apply Hr2, per_bot_var.
  - destruct (per_univ_elem_realize _ _ _ _ H) as (Hr1 & _).
    destruct (Hr1 s) as (C & ? & ?). sem_rdet.
    inversion HA; subst; apply asnf_refl; simpl; auto.
Qed.


End Sem.
Export Sem.

(* ===== Syn.v ===== *)

Module Syn.

Scheme syn_wf_ctx_min := Minimality for wf_ctx Sort Prop
with syn_wf_ctx_sub_min := Minimality for wf_ctx_sub Sort Prop
with syn_wf_exp_min := Minimality for wf_exp Sort Prop
with syn_wf_sub_min := Minimality for wf_sub Sort Prop
with syn_wf_exp_eq_min := Minimality for wf_exp_eq Sort Prop
with syn_wf_sub_eq_min := Minimality for wf_sub_eq Sort Prop
with syn_wf_subtyp_min := Minimality for wf_subtyp Sort Prop.

Combined Scheme syn_mut_ind from syn_wf_ctx_min, syn_wf_ctx_sub_min, syn_wf_exp_min, syn_wf_sub_min, syn_wf_exp_eq_min, syn_wf_sub_eq_min, syn_wf_subtyp_min.

#[local] Hint Constructors wf_ctx wf_ctx_sub wf_exp wf_sub wf_exp_eq wf_sub_eq wf_subtyp ctx_lookup : syn_db.

Lemma syn_ctx_inv : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros * H; inversion H; subst; eauto. Qed.

Lemma syn_ctx_inv1 : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply syn_ctx_inv in H; tauto. Qed.

#[local] Hint Resolve syn_ctx_inv1 : syn_db.

Ltac syn_destr :=
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : exists _, _ |- _ => destruct H
         end.

Lemma syn_presup_ctx_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ ⊢ Γ }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> {{ ⊢ Γ }}).
Proof.
  apply syn_mut_ind; intros; syn_destr; eauto 6 with syn_db.
Qed.


Section presup_ctx.
Lemma syn_ctx_sub_l : forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_ctx_sub_r : forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> {{ ⊢ Δ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_exp_ctx : forall Γ A M, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_sub_ctx_l : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_sub_ctx_r : forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_exp_eq_ctx : forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_sub_eq_ctx_l : forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_sub_eq_ctx_r : forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ ⊢ Δ }}.
Proof. apply syn_presup_ctx_mut. Qed.
Lemma syn_subtyp_ctx : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> {{ ⊢ Γ }}.
Proof. apply syn_presup_ctx_mut. Qed.
End presup_ctx.

Ltac syn_wfctx_at Γ :=
  first [ assumption
        | match goal with
          | H : wf_exp Γ _ _ |- _ => exact (syn_exp_ctx _ _ _ H)
          | H : wf_exp_eq Γ _ _ _ |- _ => exact (syn_exp_eq_ctx _ _ _ _ H)
          | H : wf_sub Γ _ _ |- _ => exact (syn_sub_ctx_l _ _ _ H)
          | H : wf_sub _ Γ _ |- _ => exact (syn_sub_ctx_r _ _ _ H)
          | H : wf_sub_eq Γ _ _ _ |- _ => exact (syn_sub_eq_ctx_l _ _ _ _ H)
          | H : wf_sub_eq _ Γ _ _ |- _ => exact (syn_sub_eq_ctx_r _ _ _ _ H)
          | H : wf_subtyp Γ _ _ |- _ => exact (syn_subtyp_ctx _ _ _ H)
          | H : wf_ctx_sub Γ _ |- _ => exact (syn_ctx_sub_l _ _ H)
          | H : wf_ctx_sub _ Γ |- _ => exact (syn_ctx_sub_r _ _ H)
          | H : wf_ctx (cons _ Γ) |- _ => exact (syn_ctx_inv1 _ _ H)
          end ].
Ltac syn_wfctx :=
  match goal with
  | |- wf_ctx ?Γ =>
      first [ syn_wfctx_at Γ
            | match goal with
              | H : context [cons ?A Γ] |- _ => apply (syn_ctx_inv1 Γ A); syn_wfctx_at (cons A Γ)
              end
            | match goal with
              | H : context [cons ?B (cons ?A Γ)] |- _ =>
                  apply (syn_ctx_inv1 Γ A); apply (syn_ctx_inv1 (cons A Γ) B); syn_wfctx_at (cons B (cons A Γ))
              end ]
  end.
#[local] Hint Extern 1 (wf_ctx _) => syn_wfctx : syn_db.

Lemma syn_typ : forall Γ i, {{ ⊢ Γ }} -> {{ Γ ⊢ Type@i : Type@(S i) }}.
Proof. eauto with syn_db. Qed.

Lemma syn_conv : forall Γ M A A' i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof. eauto with syn_db. Qed.

Lemma syn_eq_conv : forall Γ M M' A A' i, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. eauto with syn_db. Qed.

Lemma syn_typ_sub : forall Γ σ Δ i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ Type@i[σ] ≈ Type@i : Type@(S i) }}.
Proof. eauto with syn_db. Qed.

Lemma syn_exp_sub_typ : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] : Type@i }}.
Proof. intros. eapply syn_conv; eauto using syn_typ_sub with syn_db. Qed.

Lemma syn_exp_eq_sub_typ : forall Γ σ σ' Δ A A' i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} ->
  {{ Γ ⊢ A[σ] ≈ A'[σ'] : Type@i }}.
Proof. intros. eapply syn_eq_conv; eauto using syn_typ_sub with syn_db. Qed.

Lemma syn_sub_compose_typ : forall Γ τ Γ' σ Γ'' A i, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}.
Proof. intros. eapply syn_eq_conv; eauto using syn_typ_sub with syn_db. Qed.

Lemma syn_lift : forall Γ A i j, {{ Γ ⊢ A : Type@i }} -> i <= j -> {{ Γ ⊢ A : Type@j }}.
Proof.
  intros. destruct (Nat.eq_dec i j); subst; eauto.
  eapply wf_exp_subtyp; eauto using syn_typ with syn_db. apply wf_subtyp_univ; eauto with syn_db; lia.
Qed.

Lemma syn_lift_eq : forall Γ A A' i j, {{ Γ ⊢ A ≈ A' : Type@i }} -> i <= j -> {{ Γ ⊢ A ≈ A' : Type@j }}.
Proof.
  intros. destruct (Nat.eq_dec i j); subst; eauto.
  eapply wf_exp_eq_subtyp with (i := S j); [eassumption|apply syn_typ; eauto with syn_db|apply wf_subtyp_univ; [eauto with syn_db|lia]].
Qed.

Lemma syn_refl_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M ≈ M : A }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ : Δ }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> True) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> True) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> True).
Proof.
  apply syn_mut_ind; intros; eauto 4 with syn_db.
  - eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym|]; eapply wf_exp_eq_typ_sub; eauto with syn_db.
  - eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym|]; eapply wf_exp_eq_nat_sub; eauto with syn_db.
  - eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym|]; eapply wf_exp_eq_zero_sub; eauto with syn_db.
Qed.

Lemma syn_exp_eq_refl : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M ≈ M : A }}.
Proof. intros; apply syn_refl_mut; auto. Qed.
Lemma syn_sub_eq_refl : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ : Δ }}.
Proof. intros; apply syn_refl_mut; auto. Qed.
#[local] Hint Resolve syn_exp_eq_refl syn_sub_eq_refl : syn_db.

Lemma syn_subtyp_refl : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ⊆ A }}.
Proof. eauto with syn_db. Qed.


Lemma syn_subtyp_of_eq : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A ⊆ A' }}.
Proof. eauto with syn_db. Qed.

Lemma syn_sub_id_ext : forall Γ M A i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢s Id,,M : Γ, A }}.
Proof.
  intros. econstructor; eauto with syn_db.
  eapply syn_conv; eauto using syn_exp_sub_typ with syn_db.
Qed.

Lemma syn_sub_wk : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢s Wk : Γ }}.
Proof. eauto with syn_db. Qed.

Lemma syn_var0 : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ #0 : A[Wk] }}.
Proof. eauto with syn_db. Qed.

Lemma syn_sub_q : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof.
  intros. assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  simpl. econstructor; eauto with syn_db.
  eapply syn_conv. eapply syn_var0; eauto.
  eapply wf_exp_eq_sym. eapply syn_sub_compose_typ; eauto with syn_db.
  eapply syn_exp_sub_typ; eauto with syn_db.
Qed.

Lemma syn_sub_eq_q : forall Γ σ σ' Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ, A[σ] ⊢s q σ ≈ q σ' : Δ, A }}.
Proof.
  intros. assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  simpl. econstructor; eauto with syn_db.
  eapply syn_eq_conv. eapply wf_exp_eq_var; eauto with syn_db.
  eapply wf_exp_eq_sym. eapply syn_sub_compose_typ; eauto with syn_db.
  eapply syn_exp_sub_typ; eauto with syn_db.
Qed.

Lemma syn_subtyp_sub : forall Δ A A', {{ Δ ⊢ A ⊆ A' }} -> forall Γ σ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ A[σ] ⊆ A'[σ] }}.
Proof.
  induction 1; intros G s Hs.
  - eapply syn_subtyp_of_eq; eauto using syn_exp_sub_typ, syn_exp_eq_sub_typ with syn_db.
  - eauto with syn_db.
  - eapply wf_subtyp_trans; [eapply syn_subtyp_of_eq; [eapply syn_typ_sub; eauto|eapply syn_typ; eauto with syn_db]|].
    eapply wf_subtyp_trans; [eapply wf_subtyp_univ; eauto with syn_db|].
    eapply syn_subtyp_of_eq; [eapply wf_exp_eq_sym; eapply syn_typ_sub; eauto|].
    eapply syn_exp_sub_typ; eauto. eapply syn_typ; eauto.
  - assert {{ G ⊢ A[s] : Type@i }} by eauto using syn_exp_sub_typ.
    assert {{ G ⊢ A'[s] : Type@i }} by eauto using syn_exp_sub_typ.
    eapply wf_subtyp_trans; [eapply syn_subtyp_of_eq; [eapply wf_exp_eq_pi_sub; eauto|]|].
    { econstructor; eauto. eapply syn_exp_sub_typ; eauto using syn_sub_q. }
    eapply wf_subtyp_trans; [|eapply syn_subtyp_of_eq; [eapply wf_exp_eq_sym; eapply wf_exp_eq_pi_sub; eauto|]].
    2:{ eapply syn_exp_sub_typ; eauto. econstructor; eauto. }
    eapply wf_subtyp_pi; eauto using syn_exp_sub_typ, syn_sub_q, syn_exp_eq_sub_typ with syn_db.
  - assert {{ G ⊢ A[s] : Type@i }} by eauto using syn_exp_sub_typ.
    assert {{ G ⊢ A'[s] : Type@i }} by eauto using syn_exp_sub_typ.
    eapply wf_subtyp_trans; [eapply syn_subtyp_of_eq; [eapply wf_exp_eq_sigma_sub; eauto|]|].
    { econstructor; eauto. eapply syn_exp_sub_typ; eauto using syn_sub_q. }
    eapply wf_subtyp_trans; [|eapply syn_subtyp_of_eq; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sigma_sub; eauto|]].
    2:{ eapply syn_exp_sub_typ; eauto. econstructor; eauto. }
    eapply wf_subtyp_sigma; eauto using syn_exp_sub_typ, syn_sub_q, syn_exp_eq_sub_typ with syn_db.
Qed.

Lemma syn_eqrec_ctx_typ : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}.
Proof.
  intros.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ, A, A[Wk] ⊢s Wk∘Wk : Γ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}
    by (eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto using syn_sub_wk).
  econstructor; eauto; eapply syn_conv; eauto; econstructor; eauto with syn_db.
Qed.

Lemma syn_eqrec_vars : forall Γ A i, {{ Γ ⊢ A : Type@i }} ->
  {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }} /\ {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }} /\ {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }}.
Proof.
  intros.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ, A, A[Wk] ⊢s Wk∘Wk : Γ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}
    by (eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto using syn_sub_wk).
  repeat split; eauto; eapply syn_conv; eauto; econstructor; eauto with syn_db.
Qed.

Lemma syn_ctx_sub_ext : forall Δ Γ A i, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢ A : Type@i }} -> {{ ⊢ Δ, A ⊆ Γ, A }}.
Proof. intros. econstructor; eauto using syn_subtyp_refl. Qed.


Lemma syn_ctx_sub_ext_nat : forall Δ Γ, {{ ⊢ Δ ⊆ Γ }} -> {{ ⊢ Δ, ℕ ⊆ Γ, ℕ }}.
Proof. intros. eapply syn_ctx_sub_ext with (i := 0); eauto with syn_db. Qed.

Lemma syn_ctx_sub_ext_eqrec : forall Δ Γ A i, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ ⊢ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊆ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros. eapply syn_ctx_sub_ext; eauto using syn_eqrec_ctx_typ.
  eapply syn_ctx_sub_ext; eauto using syn_exp_sub_typ, syn_sub_wk, syn_ctx_sub_ext.
Qed.

#[local] Hint Resolve syn_ctx_sub_ext syn_ctx_sub_ext_nat syn_ctx_sub_ext_eqrec : syn_db.

Lemma syn_narrow_mut :
  (forall Γ, {{ ⊢ Γ }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> forall x A, {{ #x : A ∈ Γ }} ->
     exists A' i, {{ #x : A' ∈ Δ }} /\ {{ Δ ⊢ A' ⊆ A }} /\ {{ Δ ⊢ A : Type@i }}) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> {{ Δ ⊢ M : A }}) /\
  (forall Γ Γ' σ, {{ Γ ⊢s σ : Γ' }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> {{ Δ ⊢s σ : Γ' }}) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> {{ Δ ⊢ M ≈ M' : A }}) /\
  (forall Γ Γ' σ σ', {{ Γ ⊢s σ ≈ σ' : Γ' }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> {{ Δ ⊢s σ ≈ σ' : Γ' }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> forall Δ, {{ ⊢ Δ ⊆ Γ }} -> {{ Δ ⊢ A ⊆ A' }}).
Proof.
  apply syn_mut_ind; intros;
    try (match goal with |- forall _, _ => intros Δ0 HΔ0 end);
    try solve [econstructor; eauto 4 with syn_db].
  - (* ctx empty *)
    match goal with H : ctx_lookup _ _ nil |- _ => inversion H end.
  - (* ctx extend *)
    match goal with HΔ : wf_ctx_sub _ (cons _ _) |- _ => inversion HΔ; subst end.
    match goal with Hl : ctx_lookup _ _ (cons _ _) |- _ => inversion Hl; subst end.
    all: first [solve [do 2 eexists; repeat split; [econstructor| |];
      [ eapply syn_subtyp_sub; eauto using syn_sub_wk
      | eapply syn_exp_sub_typ; [eapply syn_sub_wk|]; eauto ] ] | idtac].
      edestruct H0 as (Ax & jx & ? & ? & ?); [eassumption|eassumption|].
      exists {{{ Ax[Wk] }}}, jx; repeat split; [econstructor; eauto| |].
      { eapply syn_subtyp_sub; eauto using syn_sub_wk. }
      { eapply syn_exp_sub_typ; [eapply syn_sub_wk|]; eauto. }
  - assert {{ ⊢ Δ, ℕ ⊆ Γ, ℕ }} by eauto with syn_db.
    assert {{ ⊢ Δ, ℕ, A ⊆ Γ, ℕ, A }} by eauto with syn_db.
    econstructor; eauto.
  - edestruct H0 as (?A1 & ?j & ? & ? & ?); [eassumption|eassumption|].
    eapply wf_exp_subtyp; eauto; econstructor; eauto with syn_db.
  - match goal with HΔ : wf_ctx_sub _ (cons _ _) |- _ => inversion HΔ; subst end.
    eapply wf_sub_subtyp; eauto with syn_db; econstructor; eauto with syn_db.
  - assert {{ ⊢ Δ, ℕ ⊆ Γ, ℕ }} by eauto with syn_db.
    assert {{ ⊢ Δ, ℕ, A ⊆ Γ, ℕ, A }} by eauto with syn_db.
    econstructor; eauto.
  - assert {{ ⊢ Δ, ℕ ⊆ Γ, ℕ }} by eauto with syn_db.
    assert {{ ⊢ Δ, ℕ, A ⊆ Γ, ℕ, A }} by eauto with syn_db.
    econstructor; eauto.
  - assert {{ ⊢ Δ, ℕ ⊆ Γ, ℕ }} by eauto with syn_db.
    assert {{ ⊢ Δ, ℕ, A ⊆ Γ, ℕ, A }} by eauto with syn_db.
    econstructor; eauto.
  - edestruct H0 as (?A1 & ?j & ? & ? & ?); [eassumption|eassumption|].
    eapply wf_exp_eq_subtyp; eauto; econstructor; eauto with syn_db.
  - match goal with HΔ : wf_ctx_sub _ (cons _ _) |- _ => inversion HΔ; subst end.
    edestruct H0 as (?A1 & ?j & Hl1 & ? & ?); [eassumption|eapply there; eassumption|].
    inversion Hl1; subst.
    eapply wf_exp_eq_subtyp; eauto; econstructor; eauto with syn_db.
  - match goal with HΔ : wf_ctx_sub _ (cons _ _) |- _ => inversion HΔ; subst end.
    eapply wf_sub_eq_subtyp; eauto with syn_db; econstructor; eauto with syn_db.
Qed.


Lemma syn_narrow_lookup : forall Γ Δ x A, {{ ⊢ Γ }} -> {{ ⊢ Δ ⊆ Γ }} -> {{ #x : A ∈ Γ }} ->
  exists A' i, {{ #x : A' ∈ Δ }} /\ {{ Δ ⊢ A' ⊆ A }} /\ {{ Δ ⊢ A : Type@i }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.
Lemma syn_narrow_exp : forall Γ Δ M A, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ M : A }} -> {{ Δ ⊢ M : A }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.
Lemma syn_narrow_exp_eq : forall Γ Δ M M' A, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ M ≈ M' : A }} -> {{ Δ ⊢ M ≈ M' : A }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.
Lemma syn_narrow_sub : forall Γ Δ σ Γ', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢s σ : Γ' }} -> {{ Δ ⊢s σ : Γ' }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.
Lemma syn_narrow_sub_eq : forall Γ Δ σ σ' Γ', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢s σ ≈ σ' : Γ' }} -> {{ Δ ⊢s σ ≈ σ' : Γ' }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.
Lemma syn_narrow_subtyp : forall Γ Δ A A', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Δ ⊢ A ⊆ A' }}.
Proof. intros. eapply syn_narrow_mut; eauto. Qed.

Lemma syn_ctx_sub_refl : forall Γ, {{ ⊢ Γ }} -> {{ ⊢ Γ ⊆ Γ }}.
Proof. induction 1; eauto with syn_db. Qed.

Lemma syn_lookup_wf : forall Γ x A, {{ ⊢ Γ }} -> {{ #x : A ∈ Γ }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof.
  intros. edestruct syn_narrow_lookup as (? & ? & ? & ? & ?); eauto using syn_ctx_sub_refl.
Qed.

Lemma syn_typ_sub_eq : forall Γ σ σ' Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }}.
Proof. intros. eapply syn_exp_eq_sub_typ; eauto with syn_db. Qed.

Lemma syn_eq_conv' : forall Γ M M' A A' i, {{ Γ ⊢ M ≈ M' : A' }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M ≈ M' : A }}.
Proof. intros. eapply syn_eq_conv; eauto. eapply wf_exp_eq_sym; eauto. Qed.
Lemma syn_conv' : forall Γ M A A' i, {{ Γ ⊢ M : A' }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }}.
Proof. intros. eapply syn_conv; eauto. eapply wf_exp_eq_sym; eauto. Qed.

(** [A[Wk][σ,,M] ≈ A[σ]] *)
Lemma syn_typ_wk_ext : forall Γ σ Δ A B M i j, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ B : Type@j }} -> {{ Γ ⊢ M : B[σ] }} ->
  {{ Γ ⊢ A[Wk][σ,,M] ≈ A[σ] : Type@i }}.
Proof.
  intros.
  assert {{ Γ ⊢s σ,,M : Δ, B }} by (econstructor; eauto).
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto using syn_sub_wk|].
  eapply syn_typ_sub_eq; eauto with syn_db.
Qed.

Lemma syn_eqrec_ext : forall Γ σ Δ A M1 M2 N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ M1 : A[σ] }} -> {{ Γ ⊢ M2 : A[σ] }} -> {{ Γ ⊢ N : Eq A[σ] M1 M2 }} ->
  {{ Γ ⊢s σ,,M1,,M2,,N : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ ⊢s σ,,M1 : Δ, A }} by (econstructor; eauto).
  assert {{ Γ ⊢ A[Wk][σ,,M1] ≈ A[σ] : Type@i }} by (eapply syn_typ_wk_ext; eauto).
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ M2 : A[Wk][σ,,M1] }} by (eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto).
  assert {{ Γ ⊢s σ,,M1,,M2 : Δ, A, A[Wk] }} by (econstructor; eauto).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  pose proof (syn_eqrec_vars _ _ _ H0) as (? & ? & ?).
  assert {{ Δ, A, A[Wk] ⊢s Wk∘Wk : Δ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Δ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  (* gather typings of #1 #0 *)
  assert {{ Γ ⊢s (Wk∘Wk)∘(σ,,M1,,M2) ≈ σ : Δ }}.
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto using syn_sub_wk with syn_db|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; eauto|eapply syn_sub_eq_refl; eauto using syn_sub_wk with syn_db]|].
    eapply wf_sub_eq_p_extend; eauto. }
  assert {{ Γ ⊢ A[Wk∘Wk][σ,,M1,,M2] ≈ A[σ] : Type@i }}.
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
    eapply syn_typ_sub_eq; eauto with syn_db. }
  assert {{ Γ ⊢ A[Wk∘Wk][σ,,M1,,M2] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ A[Wk∘Wk][σ,,M1,,M2] ≈ A[Wk][σ,,M1] : Type@i }} by (eapply wf_exp_eq_trans; eauto; eapply wf_exp_eq_sym; eauto).
  assert {{ Γ ⊢ #0[σ,,M1,,M2] ≈ M2 : A[Wk∘Wk][σ,,M1,,M2] }}.
  { eapply syn_eq_conv'; eauto. eapply wf_exp_eq_var_0_sub; eauto. }
  assert {{ Γ ⊢ #1[σ,,M1,,M2] ≈ M1 : A[Wk∘Wk][σ,,M1,,M2] }}.
  { eapply syn_eq_conv'; [|eassumption|eassumption].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_var_S_sub; eauto; econstructor|].
    eapply syn_eq_conv' with (A' := {{{ A[σ] }}}) (i := i); [eapply wf_exp_eq_var_0_sub; eauto|eauto|eauto using syn_exp_sub_typ]. }
  econstructor; eauto.
  eapply syn_conv'; eauto using syn_exp_sub_typ.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
  eapply wf_exp_eq_eq_cong; eauto.
Qed.


Lemma syn_conv_id : forall Γ M A i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A[Id] }}.
Proof.
  intros. eapply syn_conv'; eauto using syn_exp_sub_typ with syn_db.
Qed.

Lemma syn_eqrec_ext_id : forall Γ A M1 M2 N i, {{ Γ ⊢ A : Type@i }} ->
  {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros. assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  assert {{ Γ ⊢ A[Id] : Type@i }} by eauto using syn_exp_sub_typ.
  eapply syn_eqrec_ext; eauto using syn_conv_id.
  eapply syn_conv' with (A' := {{{ Eq A M1 M2 }}}) (i := i); eauto.
  - eapply wf_exp_eq_eq_cong; eauto using syn_conv_id with syn_db.
  - econstructor; eauto using syn_conv_id.
Qed.

Lemma syn_presup_exp_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> exists i, {{ Γ ⊢ A : Type@i }}) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> True) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> True) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> True) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> True).
Proof.
  apply syn_mut_ind; intros; syn_destr; eauto using syn_typ with syn_db.
  - eexists. eapply syn_exp_sub_typ; eauto. eapply syn_sub_id_ext; eauto with syn_db.
  - exists (max i x). econstructor; eapply syn_lift; eauto; lia.
  - eexists. eapply syn_exp_sub_typ; eauto. eapply syn_sub_id_ext; eauto with syn_db.
  - eexists. eapply syn_exp_sub_typ; eauto. eapply syn_sub_id_ext; eauto with syn_db.
  - eapply syn_lookup_wf; eauto.
  - eexists. eapply syn_exp_sub_typ; eauto. eapply syn_eqrec_ext_id; eauto.
  - eexists. eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_presup_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros; eapply syn_presup_exp_mut; eauto. Qed.


Lemma syn_var0_q : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢ #0 : A[σ∘Wk] }}.
Proof.
  intros. assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  eapply syn_conv. eapply syn_var0; eauto.
  eapply wf_exp_eq_sym. eapply syn_sub_compose_typ; eauto using syn_sub_wk.
  eapply syn_exp_sub_typ; eauto. econstructor; eauto using syn_sub_wk.
Qed.

Lemma syn_sub_eq_id_ext_comp : forall Γ σ Δ A M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M : A }} ->
  {{ Γ ⊢s (Id,,M)∘σ ≈ σ,,M[σ] : Δ, A }}.
Proof.
  intros.
  assert {{ Δ ⊢s Id : Δ }} by eauto with syn_db.
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto using syn_conv_id|].
  assert {{ Γ ⊢s Id∘σ : Δ }} by eauto with syn_db.
  assert {{ Γ ⊢s Id∘σ ≈ σ : Δ }} by eauto with syn_db.
  econstructor; eauto.
  eapply syn_eq_conv' with (i := i); [eapply syn_exp_eq_refl; econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply syn_typ_sub_eq; eauto.
Qed.

Lemma syn_typ_id_ext_sub : forall Γ σ Δ A B M i j, {{ Δ, A ⊢ B : Type@j }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Δ ⊢ M : A }} -> {{ Γ ⊢ B[Id,,M][σ] ≈ B[σ,,M[σ]] : Type@j }}.
Proof.
  intros.
  assert {{ Δ ⊢s Id,,M : Δ, A }} by eauto using syn_sub_id_ext.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
  eapply syn_typ_sub_eq; eauto using syn_sub_eq_id_ext_comp with syn_db.
Qed.

Lemma syn_sub_eq_q_ext : forall Γ0 ρ Γ1 τ Δ A X i, {{ Γ0 ⊢s ρ : Γ1 }} -> {{ Γ1 ⊢s τ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ0 ⊢ X : A[τ][ρ] }} -> {{ Γ0 ⊢s (q τ)∘(ρ,,X) ≈ (τ∘ρ),,X : Δ, A }}.
Proof.
  intros. simpl.
  assert {{ Γ1 ⊢ A[τ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ0 ⊢s ρ,,X : Γ1, A[τ] }} by (econstructor; eauto).
  assert {{ Γ1, A[τ] ⊢s τ∘Wk : Δ }} by (econstructor; eauto using syn_sub_wk).
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto using syn_var0_q|].
  assert {{ Γ0 ⊢s (τ∘Wk)∘(ρ,,X) : Δ }} by (econstructor; eauto).
  assert {{ Γ0 ⊢s (τ∘Wk)∘(ρ,,X) ≈ τ∘ρ : Δ }}.
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto using syn_sub_wk|].
    eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; eauto|eauto with syn_db]. }
  econstructor; eauto.
  eapply syn_eq_conv' with (i := i); [eapply wf_exp_eq_var_0_sub; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto|].
  eapply syn_sub_compose_typ; eauto.
Qed.

Lemma syn_sub_eq_q_id_ext : forall Γ σ Δ A X i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ X : A[σ] }} ->
  {{ Γ ⊢s (q σ)∘(Id,,X) ≈ σ,,X : Δ, A }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  eapply wf_sub_eq_trans; [eapply syn_sub_eq_q_ext; eauto with syn_db; eauto using syn_conv_id|].
  assert {{ Γ ⊢s σ∘Id ≈ σ : Δ }} by eauto with syn_db.
  econstructor; eauto with syn_db.
  eapply syn_exp_eq_refl. eapply syn_conv'; eauto. eapply syn_typ_sub_eq; eauto with syn_db.
  eapply syn_exp_sub_typ; eauto with syn_db.
Qed.

Lemma syn_typ_q_id_ext : forall Γ σ Δ A B X i j, {{ Δ, A ⊢ B : Type@j }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ X : A[σ] }} -> {{ Γ ⊢ B[q σ][Id,,X] ≈ B[σ,,X] : Type@j }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto using syn_sub_id_ext, syn_sub_q|].
  eapply syn_typ_sub_eq; eauto using syn_sub_eq_q_id_ext.
  econstructor; eauto using syn_sub_id_ext, syn_sub_q.
Qed.

Lemma syn_typ_ext_cong : forall Γ σ Δ A B M M' i j, {{ Δ, A ⊢ B : Type@j }} -> {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ M : A[σ] }} -> {{ Γ ⊢ M ≈ M' : A[σ] }} -> {{ Γ ⊢ B[σ,,M] ≈ B[σ,,M'] : Type@j }}.
Proof.
  intros. eapply syn_typ_sub_eq; eauto. econstructor; eauto. econstructor; eauto with syn_db.
Qed.


(** * Eqrec substitution calculus *)

Lemma syn_eqrec_eq_typ_ext : forall Γ ρ Δ A X1 X2 i, {{ Γ ⊢s ρ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ X1 : A[ρ] }} -> {{ Γ ⊢ X2 : A[ρ] }} ->
  {{ Γ ⊢ (Eq A[Wk∘Wk] #1 #0)[ρ,,X1,,X2] ≈ Eq A[ρ] X1 X2 : Type@i }}.
Proof.
  intros.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ ⊢s ρ,,X1 : Δ, A }} by (econstructor; eauto).
  assert {{ Γ ⊢ A[Wk][ρ,,X1] ≈ A[ρ] : Type@i }} by (eapply syn_typ_wk_ext; eauto).
  assert {{ Γ ⊢ A[ρ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ X2 : A[Wk][ρ,,X1] }} by (eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto).
  assert {{ Γ ⊢s ρ,,X1,,X2 : Δ, A, A[Wk] }} by (econstructor; eauto).
  pose proof (syn_eqrec_vars _ _ _ H0) as (? & ? & ?).
  assert {{ Δ, A, A[Wk] ⊢s Wk∘Wk : Δ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ ⊢s (Wk∘Wk)∘(ρ,,X1,,X2) ≈ ρ : Δ }}.
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto using syn_sub_wk with syn_db|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; eauto|eapply syn_sub_eq_refl; eauto using syn_sub_wk with syn_db]|].
    eapply wf_sub_eq_p_extend; eauto. }
  assert {{ Γ ⊢ A[Wk∘Wk][ρ,,X1,,X2] ≈ A[ρ] : Type@i }}.
  { eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
    eapply syn_typ_sub_eq; eauto with syn_db. }
  assert {{ Γ ⊢ A[Wk∘Wk][ρ,,X1,,X2] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ A[Wk∘Wk][ρ,,X1,,X2] ≈ A[Wk][ρ,,X1] : Type@i }} by (eapply wf_exp_eq_trans; eauto; eapply wf_exp_eq_sym; eauto).
  assert {{ Γ ⊢ #0[ρ,,X1,,X2] ≈ X2 : A[Wk∘Wk][ρ,,X1,,X2] }}.
  { eapply syn_eq_conv'; eauto. eapply wf_exp_eq_var_0_sub; eauto. }
  assert {{ Γ ⊢ #1[ρ,,X1,,X2] ≈ X1 : A[Wk∘Wk][ρ,,X1,,X2] }}.
  { eapply syn_eq_conv'; [|eassumption|eassumption].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_var_S_sub; eauto; econstructor|].
    eapply syn_eq_conv' with (A' := {{{ A[ρ] }}}) (i := i); [eapply wf_exp_eq_var_0_sub; eauto|eauto|eauto using syn_exp_sub_typ]. }
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
  eapply wf_exp_eq_eq_cong; eauto.
Qed.

Lemma syn_eqrec_ext_cong : forall Γ ρ ρ' Δ A X1 X2 X3 Y1 Y2 Y3 i, {{ Γ ⊢s ρ : Δ }} -> {{ Γ ⊢s ρ ≈ ρ' : Δ }} ->
  {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ X1 : A[ρ] }} -> {{ Γ ⊢ X2 : A[ρ] }} ->
  {{ Γ ⊢ X1 ≈ Y1 : A[ρ] }} -> {{ Γ ⊢ X2 ≈ Y2 : A[ρ] }} -> {{ Γ ⊢ X3 ≈ Y3 : Eq A[ρ] X1 X2 }} ->
  {{ Γ ⊢s ρ,,X1,,X2,,X3 ≈ ρ',,Y1,,Y2,,Y3 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ ⊢s ρ,,X1 : Δ, A }} by (econstructor; eauto).
  assert {{ Γ ⊢ A[Wk][ρ,,X1] ≈ A[ρ] : Type@i }} by (eapply syn_typ_wk_ext; eauto).
  assert {{ Γ ⊢ A[ρ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ X2 : A[Wk][ρ,,X1] }} by (eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto).
  assert {{ Γ ⊢s ρ,,X1,,X2 : Δ, A, A[Wk] }} by (econstructor; eauto).
  pose proof (syn_eqrec_ctx_typ _ _ _ H1).
  econstructor; eauto.
  - econstructor; eauto. econstructor; eauto.
    eapply syn_eq_conv'; eauto. eapply syn_exp_sub_typ; eauto.
  - eapply syn_eq_conv'; eauto using syn_eqrec_eq_typ_ext. eapply syn_exp_sub_typ; eauto.
Qed.

(** single extension composed, with a given simplification of the head *)
Lemma syn_ext_comp : forall Γ0 τ Γ σ σ' Δ A M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A[σ] }} ->
  {{ Γ0 ⊢s τ : Γ }} -> {{ Γ0 ⊢s σ∘τ ≈ σ' : Δ }} -> {{ Γ0 ⊢s (σ,,M)∘τ ≈ σ',,M[τ] : Δ, A }}.
Proof.
  intros. eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
  econstructor; eauto. eapply syn_exp_eq_refl.
  eapply syn_conv'; [econstructor; eauto| |]; eauto using syn_sub_compose_typ.
  eapply syn_exp_sub_typ; eauto. econstructor; eauto.
Qed.

Lemma syn_eqrec_ext_comp : forall Γ0 τ Γ ρ Δ A X1 X2 X3 i, {{ Γ ⊢s ρ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ X1 : A[ρ] }} -> {{ Γ ⊢ X2 : A[ρ] }} -> {{ Γ ⊢ X3 : Eq A[ρ] X1 X2 }} -> {{ Γ0 ⊢s τ : Γ }} ->
  {{ Γ0 ⊢s (ρ,,X1,,X2,,X3)∘τ ≈ (ρ∘τ),,X1[τ],,X2[τ],,X3[τ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ ⊢s ρ,,X1 : Δ, A }} by (econstructor; eauto).
  assert {{ Γ ⊢ A[Wk][ρ,,X1] ≈ A[ρ] : Type@i }} by (eapply syn_typ_wk_ext; eauto).
  assert {{ Γ ⊢ A[ρ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ X2 : A[Wk][ρ,,X1] }} by (eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto).
  assert {{ Γ ⊢s ρ,,X1,,X2 : Δ, A, A[Wk] }} by (econstructor; eauto).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  eapply syn_ext_comp; eauto.
  - eapply syn_conv'; eauto using syn_eqrec_eq_typ_ext. eapply syn_exp_sub_typ; eauto.
  - eapply syn_ext_comp; eauto.
    eapply syn_ext_comp; eauto with syn_db.
Qed.


Lemma syn_q_F1 : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ, A[σ] ⊢ A[σ][Wk] ≈ A[Wk][q σ] : Type@i }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢s σ∘Wk : Δ }} by (econstructor; eauto using syn_sub_wk).
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto using syn_sub_wk|].
  eapply wf_exp_eq_sym. simpl. eapply syn_typ_wk_ext; eauto using syn_var0_q.
Qed.

Lemma syn_sub_q2 : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ, A[σ], A[σ][Wk] ⊢s q (q σ) : Δ, A, A[Wk] }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢s q σ : Δ, A }} by eauto using syn_sub_q.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  pose proof (syn_q_F1 _ _ _ _ _ H H0).
  eapply syn_narrow_sub; [|eapply syn_sub_q; eauto].
  econstructor; eauto using syn_ctx_sub_refl with syn_db.
  - eapply syn_exp_sub_typ; eauto using syn_sub_wk.
  - eapply syn_exp_sub_typ; eauto.
  - eapply syn_subtyp_of_eq; eauto. eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_q_F3 : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ, A[σ], A[σ][Wk] ⊢ Eq A[σ][Wk∘Wk] #1 #0 ≈ (Eq A[Wk∘Wk] #1 #0)[q (q σ)] : Type@i }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢s q σ : Δ, A }} by eauto using syn_sub_q.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  pose proof (syn_q_F1 _ _ _ _ _ H H0).
  pose proof (syn_sub_q2 _ _ _ _ _ H H0).
  pose proof (syn_eqrec_vars _ _ _ H1) as (? & ? & ?).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  set (Γ2 := {{{ Γ, A[σ], A[σ][Wk] }}}) in *.
  assert {{ Γ2 ⊢s Wk∘Wk : Γ }} by (unfold Γ2; eauto using syn_sub_wk with syn_db).
  assert {{ Γ2 ⊢s σ∘(Wk∘Wk) : Δ }} by eauto with syn_db.
  assert {{ Γ2 ⊢ A[σ∘(Wk∘Wk)] ≈ A[σ][Wk∘Wk] : Type@i }} by (eapply syn_sub_compose_typ; eauto).
  assert {{ Γ2 ⊢ A[σ∘(Wk∘Wk)] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ2 ⊢ #1 : A[σ∘(Wk∘Wk)] }} by (eapply syn_conv'; eauto).
  assert {{ Γ2 ⊢ #0 : A[σ∘(Wk∘Wk)] }} by (eapply syn_conv'; eauto).
  assert {{ Γ2 ⊢s Wk : Γ, A[σ] }} by (unfold Γ2; eauto using syn_sub_wk).
  assert {{ Γ, A[σ] ⊢s σ∘Wk : Δ }} by (econstructor; eauto using syn_sub_wk).
  (* q σ ∘ Wk ≈ (σ∘(Wk∘Wk)),,#1 *)
  assert {{ Γ2 ⊢s (q σ)∘Wk ≈ (σ∘(Wk∘Wk)),,#1 : Δ, A }}.
  { simpl. eapply wf_sub_eq_trans; [eapply syn_ext_comp; eauto using syn_var0_q|].
    - eapply wf_sub_eq_compose_assoc; eauto using syn_sub_wk.
    - econstructor; eauto with syn_db.
      eapply syn_eq_conv'; [eapply wf_exp_eq_var_weaken; unfold Γ2; eauto with syn_db; econstructor| |eauto].
      eapply wf_exp_eq_trans; [eassumption|]. eapply syn_sub_compose_typ; eauto using syn_sub_wk. }
  assert {{ Γ2 ⊢s q (q σ) ≈ (σ∘(Wk∘Wk)),,#1,,#0 : Δ, A, A[Wk] }}.
  { simpl. econstructor; eauto.
    eapply syn_exp_eq_refl. eapply syn_conv'; [eapply syn_var0; eauto| |].
    - eapply wf_exp_eq_trans; [eapply syn_sub_compose_typ with (A := {{{ A[Wk] }}}); eauto|].
      eapply syn_exp_eq_sub_typ; eauto with syn_db.
    - eapply syn_exp_sub_typ; eauto. econstructor; eauto. }
  eapply wf_exp_eq_sym.
  eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto|].
  eapply wf_exp_eq_trans; [eapply syn_eqrec_eq_typ_ext; eauto|].
  eapply wf_exp_eq_eq_cong; eauto with syn_db.
Qed.

Lemma syn_sub_q3 : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 ⊢s q (q (q σ)) : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  pose proof (syn_q_F3 _ _ _ _ _ H H0).
  pose proof (syn_sub_q2 _ _ _ _ _ H H0).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  pose proof (syn_eqrec_ctx_typ _ _ _ H1).
  eapply syn_narrow_sub; [|eapply syn_sub_q; eauto].
  econstructor; eauto using syn_ctx_sub_refl with syn_db.
  - eapply syn_exp_sub_typ; eauto.
  - eapply syn_subtyp_of_eq; eauto. eapply syn_exp_sub_typ; eauto.
Qed.


Lemma syn_sub_eq_q3_ext : forall Γ0 ρ Γ σ Δ A X1 X2 X3 i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ0 ⊢s ρ : Γ }} -> {{ Γ0 ⊢ X1 : A[σ][ρ] }} -> {{ Γ0 ⊢ X2 : A[σ][ρ] }} -> {{ Γ0 ⊢ X3 : Eq A[σ][ρ] X1 X2 }} ->
  {{ Γ0 ⊢s (q (q (q σ)))∘(ρ,,X1,,X2,,X3) ≈ (σ∘ρ),,X1,,X2,,X3 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢s q σ : Δ, A }} by eauto using syn_sub_q.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  pose proof (syn_q_F1 _ _ _ _ _ H H0).
  pose proof (syn_sub_q2 _ _ _ _ _ H H0).
  pose proof (syn_q_F3 _ _ _ _ _ H H0).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  pose proof (syn_eqrec_ctx_typ _ _ _ H5).
  assert {{ Γ0 ⊢s ρ,,X1 : Γ, A[σ] }} by (econstructor; eauto).
  assert {{ Γ0 ⊢ A[σ][Wk][ρ,,X1] ≈ A[σ][ρ] : Type@i }} by (eapply syn_typ_wk_ext; eauto).
  assert {{ Γ0 ⊢ A[σ][ρ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ0 ⊢ X2 : A[σ][Wk][ρ,,X1] }} by (eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto).
  assert {{ Γ0 ⊢s ρ,,X1,,X2 : Γ, A[σ], A[σ][Wk] }} by (econstructor; eauto).
  assert {{ Γ0 ⊢ (Eq A[σ][Wk∘Wk] #1 #0)[ρ,,X1,,X2] ≈ Eq A[σ][ρ] X1 X2 : Type@i }} by (eapply syn_eqrec_eq_typ_ext; eauto).
  (* step 3 *)
  assert {{ Γ0 ⊢s (q σ)∘(ρ,,X1) ≈ (σ∘ρ),,X1 : Δ, A }} by (eapply syn_sub_eq_q_ext; eauto).
  (* step 2 *)
  assert {{ Γ0 ⊢ A[Wk][q σ][ρ,,X1] ≈ A[σ][ρ] : Type@i }}.
  { eapply wf_exp_eq_trans; [|eassumption]. eapply syn_exp_eq_sub_typ; eauto with syn_db; eapply wf_exp_eq_sym; eauto. }
  assert {{ Γ0 ⊢ X2 : A[Wk][q σ][ρ,,X1] }}.
  { eapply syn_conv' with (A' := {{{ A[σ][ρ] }}}) (i := i); eauto. eapply syn_exp_sub_typ; eauto; eapply syn_exp_sub_typ; eauto. }
  assert {{ Γ0 ⊢s (q (q σ))∘(ρ,,X1,,X2) ≈ ((q σ)∘(ρ,,X1)),,X2 : Δ, A, A[Wk] }} by (eapply syn_sub_eq_q_ext; eauto).
  assert {{ Γ0 ⊢s (q σ)∘(ρ,,X1) : Δ, A }} by eauto with syn_db.
  assert {{ Γ0 ⊢ X2 : A[Wk][(q σ)∘(ρ,,X1)] }}.
  { eapply syn_conv'; eauto. eapply syn_sub_compose_typ; eauto. eapply syn_exp_sub_typ; eauto. }
  assert {{ Γ0 ⊢s ((q σ)∘(ρ,,X1)),,X2 ≈ (σ∘ρ),,X1,,X2 : Δ, A, A[Wk] }} by (econstructor; eauto with syn_db).
  (* step 1 *)
  assert {{ Γ0 ⊢ (Eq A[Wk∘Wk] #1 #0)[q (q σ)][ρ,,X1,,X2] ≈ Eq A[σ][ρ] X1 X2 : Type@i }}.
  { eapply wf_exp_eq_trans; [|eassumption]. eapply syn_exp_eq_sub_typ; eauto with syn_db; eapply wf_exp_eq_sym; eauto. }
  assert {{ Γ0 ⊢ X3 : (Eq A[Wk∘Wk] #1 #0)[q (q σ)][ρ,,X1,,X2] }}.
  { eapply syn_conv'; eauto. eapply syn_exp_sub_typ; eauto; eapply syn_exp_sub_typ; eauto. }
  eapply wf_sub_eq_trans; [eapply syn_sub_eq_q_ext; eauto|].
  assert {{ Γ0 ⊢s (q (q σ))∘(ρ,,X1,,X2) : Δ, A, A[Wk] }} by eauto with syn_db.
  econstructor; eauto with syn_db.
  eapply syn_exp_eq_refl. eapply syn_conv'; eauto.
  - eapply syn_sub_compose_typ; eauto.
  - eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_eqrec_ctx_sub : forall Γ A A' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A' ≈ A : Type@i }} ->
  {{ ⊢ Γ, A', A'[Wk], Eq A'[Wk∘Wk] #1 #0 ⊆ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ ⊢ Γ, A' ⊆ Γ, A }} by (econstructor; eauto using syn_ctx_sub_refl, syn_subtyp_of_eq with syn_db).
  assert {{ Γ, A' ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A' ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ ⊢ Γ, A', A'[Wk] ⊆ Γ, A, A[Wk] }}.
  { econstructor; eauto using syn_exp_sub_typ, syn_sub_wk.
    eapply syn_subtyp_of_eq; eauto. eapply syn_exp_eq_sub_typ; eauto with syn_db. }
  pose proof (syn_eqrec_ctx_typ _ _ _ H).
  pose proof (syn_eqrec_ctx_typ _ _ _ H0).
  pose proof (syn_eqrec_vars _ _ _ H0) as (? & ? & ?).
  econstructor; eauto.
  eapply syn_subtyp_of_eq; [|eapply syn_narrow_exp; eauto].
  eapply wf_exp_eq_eq_cong; eauto with syn_db.
  eapply syn_exp_eq_sub_typ; eauto using syn_sub_wk with syn_db.
Qed.

(** [Id,,#0,,refl A[Wk] #0 ≈ Wk,,#0,,#0,,refl A[Wk] #0] in a context [Γ, A'] with [A' ≈ A] *)
Lemma syn_eqrec_refl_sub : forall Γ A A' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A' ≈ A : Type@i }} ->
  {{ Γ, A' ⊢s Wk,,#0,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} /\
  {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 ≈ Wk,,#0,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} /\
  {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ ⊢ Γ, A' ⊆ Γ, A }} by (econstructor; eauto using syn_ctx_sub_refl, syn_subtyp_of_eq with syn_db).
  assert {{ Γ, A' ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A' ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A' ⊢ #0 : A[Wk] }}.
  { eapply syn_conv; [eapply syn_var0; eauto| |eauto]. eapply syn_exp_eq_sub_typ; eauto with syn_db. }
  assert {{ Γ, A' ⊢s Wk,,#0,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
  { eapply syn_eqrec_ext; eauto with syn_db. }
  split; auto.
  assert {{ Γ, A' ⊢s Id : Γ, A }} by (eapply wf_sub_subtyp; eauto with syn_db).
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ, syn_sub_wk.
  assert {{ Γ, A' ⊢ A[Wk][Id] ≈ A[Wk] : Type@i }} by (eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto with syn_db|]; eauto with syn_db).
  assert {{ Γ, A' ⊢ A[Wk][Id] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A' ⊢ #0 : A[Wk][Id] }} by (eapply syn_conv'; eauto).
  assert {{ Γ, A' ⊢s Id ≈ Wk,,#0 : Γ, A }}.
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend; eauto|].
    assert {{ Γ, A' ⊢s Wk∘Id ≈ Wk : Γ }} by (eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply syn_sub_eq_refl; eauto|eapply wf_sub_eq_weaken; eauto with syn_db]|]; eauto with syn_db).
    econstructor; eauto with syn_db.
    eapply syn_eq_conv' with (A' := {{{ A[Wk] }}}) (i := i); [eapply wf_exp_eq_sub_id; eauto | eapply syn_typ_sub_eq; eauto with syn_db | eapply syn_exp_sub_typ; eauto with syn_db]. }
  assert {{ Γ, A' ⊢s Id,,#0 : Γ, A, A[Wk] }} by (econstructor; eauto).
  assert {{ Γ, A' ⊢s Id,,#0 ≈ Wk,,#0,,#0 : Γ, A, A[Wk] }} by (econstructor; eauto with syn_db).
  pose proof (syn_eqrec_ctx_typ _ _ _ H).
  assert {{ Γ, A' ⊢ refl A[Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[Id,,#0] }}.
  { eapply syn_conv'; [econstructor; eauto| |].
    - eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto|]. eapply syn_eqrec_eq_typ_ext; eauto.
    - eapply syn_exp_sub_typ; eauto. }
  split; econstructor; eauto with syn_db.
Qed.


(** * Presupposition cases *)

Lemma syn_ctx_sub_eq_ext : forall Γ A A' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A' : Type@i }} -> {{ Γ ⊢ A' ≈ A : Type@i }} ->
  {{ ⊢ Γ, A' ⊆ Γ, A }}.
Proof. intros. econstructor; eauto using syn_ctx_sub_refl, syn_subtyp_of_eq with syn_db. Qed.

Lemma syn_nat_eq_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ ℕ[σ] ≈ ℕ : Type@0 }}.
Proof. eauto with syn_db. Qed.

Lemma syn_from_nat : forall Γ σ Δ M, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : ℕ }} -> {{ Γ ⊢ M : ℕ[σ] }}.
Proof. intros. eapply syn_conv'; eauto using syn_nat_eq_sub. eapply syn_exp_sub_typ; eauto with syn_db. Qed.
Lemma syn_to_nat : forall Γ σ Δ M, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M : ℕ[σ] }} -> {{ Γ ⊢ M : ℕ }}.
Proof. intros. eapply syn_conv; eauto using syn_nat_eq_sub with syn_db. Qed.
Lemma syn_eq_from_nat : forall Γ σ Δ M M', {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : ℕ }} -> {{ Γ ⊢ M ≈ M' : ℕ[σ] }}.
Proof. intros. eapply syn_eq_conv'; eauto using syn_nat_eq_sub. eapply syn_exp_sub_typ; eauto with syn_db. Qed.
Lemma syn_eq_to_nat : forall Γ σ Δ M M', {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ M ≈ M' : ℕ[σ] }} -> {{ Γ ⊢ M ≈ M' : ℕ }}.
Proof. intros. eapply syn_eq_conv; eauto using syn_nat_eq_sub with syn_db. Qed.

Lemma syn_pc_typ_sub : forall Γ σ Δ i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ Type@i[σ] : Type@(S i) }}.
Proof. intros. eapply syn_exp_sub_typ; eauto. eapply syn_typ; eauto with syn_db. Qed.
Lemma syn_pc_nat_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ ℕ[σ] : Type@0 }}.
Proof. intros. eapply syn_exp_sub_typ; eauto. eauto with syn_db. Qed.
Lemma syn_pc_nat_exp_sub : forall Γ σ Δ M, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M : ℕ }} -> {{ Γ ⊢ M[σ] : ℕ }}.
Proof. intros. eapply syn_to_nat; eauto. econstructor; eauto. Qed.
Lemma syn_pc_zero_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ zero[σ] : ℕ }}.
Proof. intros. eapply syn_pc_nat_exp_sub; eauto. eauto with syn_db. Qed.

Lemma syn_succ_sub_wf : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}.
Proof.
  intros.
  assert {{ ⊢ Γ, ℕ }} by syn_wfctx.
  assert {{ ⊢ Γ }} by syn_wfctx.
  assert {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }} by eauto using syn_sub_wk with syn_db.
  assert {{ ⊢ Γ, ℕ, A }} by eauto with syn_db.
  assert {{ Γ, ℕ, A ⊢ #1 : ℕ[Wk][Wk] }} by (econstructor; eauto; econstructor; econstructor).
  assert {{ Γ, ℕ, A ⊢ ℕ[Wk][Wk] ≈ ℕ : Type@0 }}.
  { eapply wf_exp_eq_trans; [eapply syn_exp_eq_sub_typ; [eapply syn_sub_wk; eauto|eapply syn_sub_eq_refl; eapply syn_sub_wk; eauto|]|].
    - eapply syn_nat_eq_sub; eapply syn_sub_wk with (i := 0); eauto with syn_db.
    - eapply syn_nat_eq_sub; eauto using syn_sub_wk. }
  econstructor; eauto with syn_db.
  eapply syn_from_nat; eauto. econstructor.
  eapply syn_conv; eauto with syn_db.
Qed.

Lemma syn_nat1_typ : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢ #1 : ℕ }}.
Proof.
  intros.
  assert {{ ⊢ Γ, ℕ }} by syn_wfctx.
  assert {{ ⊢ Γ }} by syn_wfctx.
  assert {{ ⊢ Γ, ℕ, A }} by eauto with syn_db.
  assert {{ Γ, ℕ, A ⊢ #1 : ℕ[Wk][Wk] }} by (econstructor; eauto; econstructor; econstructor).
  assert {{ Γ, ℕ, A ⊢ ℕ[Wk][Wk] ≈ ℕ : Type@0 }}.
  { eapply wf_exp_eq_trans; [eapply syn_exp_eq_sub_typ; [eapply syn_sub_wk; eauto|eapply syn_sub_eq_refl; eapply syn_sub_wk; eauto|]|].
    - eapply syn_nat_eq_sub; eapply syn_sub_wk with (i := 0); eauto with syn_db.
    - eapply syn_nat_eq_sub; eauto using syn_sub_wk. }
  eapply syn_conv; eauto with syn_db.
Qed.

Lemma syn_nat_wk_sub : forall Γ τ Δ X, {{ Γ ⊢s τ : Δ, X }} -> {{ Γ ⊢ ℕ[Wk][τ] ≈ ℕ : Type@0 }}.
Proof.
  intros. assert {{ ⊢ Δ, X }} by syn_wfctx. assert {{ ⊢ Δ }} by syn_wfctx.
  eapply wf_exp_eq_trans; [eapply syn_exp_eq_sub_typ; eauto with syn_db; eapply syn_nat_eq_sub; eauto with syn_db|eapply syn_nat_eq_sub; eauto].
Qed.

Lemma syn_pc_natrec_cong : forall Γ A A' MZ' MS' M M' i,
  {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ ⊢ A ≈ A' : Type@i }} -> {{ Γ, ℕ ⊢ A' : Type@i }} ->
  {{ Γ ⊢ MZ' : A[Id,,zero] }} -> {{ Γ, ℕ, A ⊢ MS' : A[Wk∘Wk,,succ #1] }} -> {{ Γ ⊢ M' : ℕ }} -> {{ Γ ⊢ M : ℕ }} ->
  {{ Γ ⊢ M ≈ M' : ℕ }} ->
  {{ Γ ⊢ rec M' return A' | zero -> MZ' | succ -> MS' end : A[Id,,M] }}.
Proof.
  intros.
  assert {{ ⊢ Γ }} by syn_wfctx.
  assert {{ Γ ⊢ ℕ : Type@0 }} by eauto with syn_db.
  assert {{ ⊢ Γ, ℕ, A' ⊆ Γ, ℕ, A }} by (eapply syn_ctx_sub_eq_ext; eauto with syn_db).
  assert {{ Γ ⊢s Id,,zero : Γ, ℕ }} by (eapply syn_sub_id_ext; eauto with syn_db).
  assert {{ Γ ⊢s Id,,M : Γ, ℕ }} by (eapply syn_sub_id_ext; eauto with syn_db).
  assert {{ Γ ⊢s Id,,M' : Γ, ℕ }} by (eapply syn_sub_id_ext; eauto with syn_db).
  assert {{ Γ, ℕ, A' ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }} by eauto using syn_succ_sub_wf.
  eapply syn_conv'; [econstructor; eauto| |].
  - eapply syn_conv; eauto using syn_exp_sub_typ, syn_exp_eq_sub_typ with syn_db.
  - eapply syn_conv; [eapply syn_narrow_exp; eauto| |eauto using syn_exp_sub_typ].
    eapply syn_exp_eq_sub_typ; eauto with syn_db.
  - eapply syn_exp_eq_sub_typ; eauto. econstructor; eauto with syn_db.
    eapply syn_eq_from_nat; eauto with syn_db.
  - eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_pc_natrec_sub_lhs : forall Γ σ Δ A MZ MS M i, {{ Γ ⊢s σ : Δ }} ->
  {{ Δ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ MZ : A[Id,,zero] }} -> {{ Δ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢ M : ℕ }} ->
  {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end[σ] : A[σ,,M[σ]] }}.
Proof.
  intros. assert {{ ⊢ Δ }} by syn_wfctx.
  eapply syn_conv; [econstructor; eauto; econstructor; eauto| |].
  - eapply syn_typ_id_ext_sub; eauto with syn_db.
  - eapply syn_exp_sub_typ; eauto; econstructor; eauto with syn_db; try (eapply syn_from_nat; eauto with syn_db).
Qed.

Lemma syn_q_nat : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ, ℕ ⊢s q σ : Δ, ℕ }}.
Proof.
  intros. assert {{ ⊢ Δ }} by syn_wfctx. assert {{ ⊢ Γ }} by syn_wfctx.
  eapply syn_narrow_sub; [|eapply syn_sub_q with (i := 0); eauto with syn_db].
  eapply syn_ctx_sub_eq_ext; eauto using syn_pc_nat_sub with syn_db.
Qed.

Lemma syn_pc_natrec_sub_rhs : forall Γ σ Δ A MZ MS M i, {{ Γ ⊢s σ : Δ }} ->
  {{ Δ, ℕ ⊢ A : Type@i }} -> {{ Δ ⊢ MZ : A[Id,,zero] }} -> {{ Δ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Δ ⊢ M : ℕ }} ->
  {{ Γ ⊢ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }}.
Proof.
  intros. assert {{ ⊢ Δ }} by syn_wfctx. assert {{ ⊢ Γ }} by syn_wfctx.
  assert {{ Δ ⊢ ℕ : Type@0 }} by eauto with syn_db.
  assert {{ Γ ⊢ ℕ : Type@0 }} by eauto with syn_db.
  assert (Hq1 : {{ Γ, ℕ ⊢s q σ : Δ, ℕ }}) by eauto using syn_q_nat.
  assert {{ Γ, ℕ ⊢ A[q σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert (Hq2 : {{ Γ, ℕ, A[q σ] ⊢s q (q σ) : Δ, ℕ, A }}) by eauto using syn_sub_q.
  assert {{ Γ ⊢ M[σ] : ℕ }} by eauto using syn_pc_nat_exp_sub.
  assert {{ Γ ⊢ zero : ℕ[σ] }} by (eapply syn_from_nat; eauto with syn_db).
  assert {{ Γ ⊢ M[σ] : ℕ[σ] }} by (eapply syn_from_nat; eauto with syn_db).
  eapply syn_conv; [econstructor; eauto| |].
  - (* MZ *)
    eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto; eapply syn_sub_id_ext; eauto with syn_db].
    eapply wf_exp_eq_trans; [eapply syn_typ_id_ext_sub; eauto with syn_db|].
    eapply wf_exp_eq_trans; [|eapply wf_exp_eq_sym; eapply syn_typ_q_id_ext; eauto].
    eapply syn_typ_ext_cong; eauto using syn_pc_zero_sub, syn_from_nat.
    eapply syn_eq_from_nat; eauto with syn_db.
  - (* MS *)
    set (Γ3 := {{{ Γ, ℕ, A[q σ] }}}).
    assert {{ ⊢ Γ, ℕ }} by eauto with syn_db.
    assert (Hτ : {{ Γ3 ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}) by (unfold Γ3; eauto using syn_succ_sub_wf).
    assert (HτΔ : {{ Δ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Δ, ℕ }}) by eauto using syn_succ_sub_wf.
    assert {{ Γ3 ⊢s Wk : Γ, ℕ }} by (unfold Γ3; eauto using syn_sub_wk).
    assert {{ Γ, ℕ ⊢s Wk : Γ }} by eauto using syn_sub_wk with syn_db.
    assert {{ Γ3 ⊢s Wk∘Wk : Γ }} by eauto with syn_db.
    assert {{ Δ, ℕ ⊢s Wk : Δ }} by eauto using syn_sub_wk with syn_db.
    assert {{ Δ, ℕ, A ⊢s Wk : Δ, ℕ }} by eauto using syn_sub_wk with syn_db.
    assert {{ Δ, ℕ, A ⊢s Wk∘Wk : Δ }} by eauto with syn_db.
    assert {{ Γ, ℕ ⊢s σ∘Wk : Δ }} by eauto with syn_db.
    assert {{ Γ3 ⊢s σ∘(Wk∘Wk) : Δ }} by eauto with syn_db.
    assert {{ Γ, ℕ ⊢ #0 : ℕ[σ∘Wk] }} by (eapply syn_from_nat; eauto; eapply syn_to_nat; [|econstructor; eauto with syn_db]; eauto).
    assert (Hn1 : {{ Γ3 ⊢ #1 : ℕ }}) by (unfold Γ3; eauto using syn_nat1_typ).
    assert (HnΔ : {{ Δ, ℕ, A ⊢ #1 : ℕ }}) by eauto using syn_nat1_typ.
    assert {{ Γ3 ⊢ succ #1 : ℕ[Wk∘Wk] }} by (eapply syn_from_nat; eauto; econstructor; eauto).
    assert {{ Δ, ℕ, A ⊢ succ #1 : ℕ[Wk∘Wk] }} by (eapply syn_from_nat; eauto; econstructor; eauto).
    assert {{ Γ3 ⊢s (q σ)∘Wk : Δ, ℕ }} by eauto with syn_db.
    assert {{ Γ3 ⊢ #0 : A[(q σ)∘Wk] }} by (unfold Γ3; eapply syn_var0_q; eauto).
    assert (E2 : {{ Γ3 ⊢s Wk∘(q (q σ)) ≈ (q σ)∘Wk : Δ, ℕ }}) by (eapply wf_sub_eq_p_extend; eauto).
    assert (E3 : {{ Γ, ℕ ⊢s Wk∘(q σ) ≈ σ∘Wk : Δ }}) by (eapply wf_sub_eq_p_extend; eauto).
    assert (Ha : {{ Γ3 ⊢s (Wk∘Wk)∘(q (q σ)) ≈ σ∘(Wk∘Wk) : Δ }}).
    { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto|].
      eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [exact E2|eapply syn_sub_eq_refl; eauto]|].
      eapply wf_sub_eq_trans; [eapply wf_sub_eq_sym; eapply wf_sub_eq_compose_assoc; eauto|].
      eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply syn_sub_eq_refl; eauto|exact E3]|].
      eapply wf_sub_eq_compose_assoc; eauto. }
    assert (Hb : {{ Γ3 ⊢s (σ∘Wk)∘(Wk∘Wk,,succ #1) ≈ σ∘(Wk∘Wk) : Δ }}).
    { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto|].
      eapply wf_sub_eq_compose_cong; [|eapply syn_sub_eq_refl; eauto].
      eapply wf_sub_eq_p_extend; eauto with syn_db. }
    assert (Hc : {{ Γ3 ⊢ #1[q (q σ)] ≈ #1 : ℕ }}).
    { assert {{ Γ3 ⊢ #1[q (q σ)] ≈ #0[(q σ)∘Wk] : ℕ }}.
      { eapply syn_eq_conv; [eapply wf_exp_eq_var_S_sub with (σ := {{{ (q σ)∘Wk }}}); eauto; econstructor| |eauto with syn_db].
        eapply syn_nat_wk_sub; eauto. }
      assert {{ Γ3 ⊢ #0[(q σ)∘Wk] ≈ #0[q σ][Wk] : ℕ }}.
      { eapply syn_eq_conv; [eapply wf_exp_eq_sub_compose; eauto| |eauto with syn_db].
        - econstructor; eauto with syn_db; try econstructor.
        - eapply syn_nat_wk_sub; eauto. }
      assert {{ Γ, ℕ ⊢ #0[q σ] ≈ #0 : ℕ }} by (eapply syn_eq_to_nat; [|eapply wf_exp_eq_var_0_sub; eauto]; eauto).
      assert {{ Γ3 ⊢ #0[q σ][Wk] ≈ #0[Wk] : ℕ }} by (eapply syn_eq_to_nat; [|eapply wf_exp_eq_sub_cong; eauto with syn_db]; eauto).
      assert {{ Γ3 ⊢ #0[Wk] ≈ #1 : ℕ }}.
      { eapply syn_eq_conv; [eapply wf_exp_eq_var_weaken; [unfold Γ3; eauto with syn_db|econstructor]| |eauto with syn_db].
        eapply syn_nat_wk_sub; eauto. }
      eauto with syn_db. }
    assert (S1 : {{ Γ3 ⊢s (Wk∘Wk,,succ #1)∘(q (q σ)) ≈ (σ∘(Wk∘Wk)),,succ #1 : Δ, ℕ }}).
    { eapply wf_sub_eq_trans; [eapply syn_ext_comp with (i := 0); eauto with syn_db|].
      econstructor; eauto with syn_db.
      eapply syn_eq_from_nat; eauto.
      eapply wf_exp_eq_trans; [eapply wf_exp_eq_succ_sub; eauto|].
      econstructor; eauto. }
    assert (S2 : {{ Γ3 ⊢s (q σ)∘(Wk∘Wk,,succ #1) ≈ (σ∘(Wk∘Wk)),,succ #1 : Δ, ℕ }}).
    { simpl. eapply wf_sub_eq_trans; [eapply syn_ext_comp with (i := 0); eauto with syn_db|].
      econstructor; eauto with syn_db.
      eapply syn_eq_from_nat; eauto.
      eapply syn_eq_to_nat; [|eapply wf_exp_eq_var_0_sub; eauto with syn_db]; eauto. }
    eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
    eapply wf_exp_eq_trans; [|eapply syn_sub_compose_typ; eauto].
    eapply syn_typ_sub_eq; eauto with syn_db.
  - eapply syn_typ_q_id_ext; eauto.
  - eapply syn_exp_sub_typ; eauto. econstructor; eauto.
Qed.


Lemma syn_pc_beta_succ : forall Γ A MZ MS M i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ MZ : A[Id,,zero] }} ->
  {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> {{ Γ ⊢ M : ℕ }} ->
  {{ Γ ⊢ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] : A[Id,,succ M] }}.
Proof.
  intros.
  assert {{ ⊢ Γ }} by syn_wfctx.
  assert {{ Γ ⊢ ℕ : Type@0 }} by eauto with syn_db.
  assert {{ Γ ⊢s Id,,M : Γ, ℕ }} by (eapply syn_sub_id_ext; eauto).
  set (R := {{{ rec M return A | zero -> MZ | succ -> MS end }}}).
  assert {{ Γ ⊢ R : A[Id,,M] }} by (unfold R; econstructor; eauto).
  assert (Hs : {{ Γ ⊢s Id,,M,,R : Γ, ℕ, A }}) by (econstructor; eauto).
  assert {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }} by eauto using syn_succ_sub_wf.
  assert {{ Γ, ℕ, A ⊢ #1 : ℕ }} by eauto using syn_nat1_typ.
  assert {{ ⊢ Γ, ℕ }} by syn_wfctx.
  assert {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ, ℕ ⊢s Wk : Γ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ, ℕ, A ⊢s Wk : Γ, ℕ }} by eauto using syn_sub_wk with syn_db.
  assert {{ Γ ⊢ M : ℕ[Id] }} by (eapply syn_from_nat; eauto with syn_db).
  assert {{ Γ ⊢s (Wk∘Wk)∘(Id,,M,,R) ≈ Id : Γ }}.
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto|].
    eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_p_extend; eauto|eapply syn_sub_eq_refl; eauto]|].
    eapply wf_sub_eq_p_extend with (A := {{{ ℕ }}}); eauto with syn_db. }
  assert {{ Γ ⊢ #1[Id,,M,,R] ≈ M : ℕ }}.
  { eapply wf_exp_eq_trans; [eapply syn_eq_conv; [eapply wf_exp_eq_var_S_sub; eauto; econstructor| |eauto with syn_db]|].
    - eapply syn_nat_wk_sub; eauto.
    - eapply syn_eq_to_nat; [|eapply wf_exp_eq_var_0_sub; eauto]; eauto with syn_db. }
  assert {{ Γ ⊢s (Wk∘Wk,,succ #1)∘(Id,,M,,R) ≈ Id,,succ M : Γ, ℕ }}.
  { eapply wf_sub_eq_trans; [eapply syn_ext_comp with (i := 0); eauto|].
    - eapply syn_from_nat; eauto. econstructor; eauto.
    - econstructor; eauto with syn_db.
      eapply syn_eq_from_nat; eauto with syn_db.
      all: eapply wf_exp_eq_trans; [eapply wf_exp_eq_succ_sub; eauto|]; econstructor; eauto. }
  assert {{ Γ ⊢s Id,,succ M : Γ, ℕ }} by (eapply syn_sub_id_ext; eauto with syn_db).
  eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
  eapply syn_typ_sub_eq; eauto with syn_db.
Qed.

Lemma syn_sub_eq_id_wk : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢s Id ≈ Wk,,#0 : Γ, A }}.
Proof.
  intros.
  assert {{ ⊢ Γ, A }} by eauto with syn_db.
  assert {{ Γ, A ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A ⊢s Id : Γ, A }} by eauto with syn_db.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A ⊢s Wk∘Id ≈ Wk : Γ }} by eauto with syn_db.
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend; eauto|].
  econstructor; eauto with syn_db.
  eapply syn_eq_conv' with (A' := {{{ A[Wk] }}}) (i := i); [eapply wf_exp_eq_sub_id; eauto using syn_var0 | eapply syn_typ_sub_eq; eauto with syn_db | eapply syn_exp_sub_typ; eauto with syn_db].
Qed.

Lemma syn_pc_pi_sub_rhs : forall Γ σ Δ A B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ Π A[σ] B[q σ] : Type@i }}.
Proof. intros. econstructor; eauto using syn_exp_sub_typ, syn_sub_q. Qed.
Lemma syn_pc_sigma_sub_rhs : forall Γ σ Δ A B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ Σ A[σ] B[q σ] : Type@i }}.
Proof. intros. econstructor; eauto using syn_exp_sub_typ, syn_sub_q. Qed.
Lemma syn_pc_pi_sub_lhs : forall Γ σ Δ A B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ (Π A B)[σ] : Type@i }}.
Proof. intros. eapply syn_exp_sub_typ; eauto. econstructor; eauto. Qed.
Lemma syn_pc_sigma_sub_lhs : forall Γ σ Δ A B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ (Σ A B)[σ] : Type@i }}.
Proof. intros. eapply syn_exp_sub_typ; eauto. econstructor; eauto. Qed.
Lemma syn_pc_eq_sub_lhs : forall Γ σ Δ A M N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M : A }} -> {{ Δ ⊢ N : A }} ->
  {{ Γ ⊢ (Eq A M N)[σ] : Type@i }}.
Proof. intros. eapply syn_exp_sub_typ; eauto. econstructor; eauto. Qed.
Lemma syn_pc_eq_sub_rhs : forall Γ σ Δ A M N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M : A }} -> {{ Δ ⊢ N : A }} ->
  {{ Γ ⊢ Eq A[σ] M[σ] N[σ] : Type@i }}.
Proof. intros. econstructor; eauto using syn_exp_sub_typ; econstructor; eauto. Qed.

Lemma syn_pc_pi_cong_rhs : forall Γ A A' B' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ, A ⊢ B' : Type@i }} -> {{ Γ ⊢ Π A' B' : Type@i }}.
Proof.
  intros. econstructor; eauto. eapply syn_narrow_exp; eauto.
  eapply syn_ctx_sub_eq_ext; eauto with syn_db.
Qed.
Lemma syn_pc_sigma_cong_rhs : forall Γ A A' B' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ, A ⊢ B' : Type@i }} -> {{ Γ ⊢ Σ A' B' : Type@i }}.
Proof.
  intros. econstructor; eauto. eapply syn_narrow_exp; eauto.
  eapply syn_ctx_sub_eq_ext; eauto with syn_db.
Qed.

Lemma syn_pc_fn_cong_rhs : forall Γ A A' M' B i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ, A ⊢ M' : B }} -> {{ Γ ⊢ λ A' M' : Π A B }}.
Proof.
  intros.
  destruct (syn_presup_exp _ _ _ H2) as [j ?].
  assert {{ ⊢ Γ, A' ⊆ Γ, A }} by (eapply syn_ctx_sub_eq_ext; eauto with syn_db).
  assert {{ Γ ⊢ A : Type@(max i j) }} by (eapply syn_lift; eauto; lia).
  assert {{ Γ ⊢ A' : Type@(max i j) }} by (eapply syn_lift; eauto; lia).
  assert {{ Γ, A ⊢ B : Type@(max i j) }} by (eapply syn_lift; eauto; lia).
  assert {{ Γ, A' ⊢ B : Type@(max i j) }} by (eapply syn_narrow_exp; eauto).
  eapply wf_exp_subtyp; [econstructor; eauto; eapply syn_narrow_exp; eauto| econstructor; eauto|].
  eapply wf_subtyp_pi; eauto using syn_subtyp_refl.
  eapply wf_exp_eq_sym. eapply syn_lift_eq; eauto. lia.
Qed.

Lemma syn_pc_fn_sub_rhs : forall Γ σ Δ A M B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ M : B }} ->
  {{ Γ ⊢ λ A[σ] M[q σ] : (Π A B)[σ] }}.
Proof.
  intros.
  destruct (syn_presup_exp _ _ _ H1) as [j ?].
  assert {{ Δ ⊢ A : Type@(max i j) }} by (eapply syn_lift; eauto; lia).
  assert {{ Δ, A ⊢ B : Type@(max i j) }} by (eapply syn_lift; eauto; lia).
  eapply syn_conv'; [eapply wf_fn; [eapply syn_exp_sub_typ; eauto|econstructor; [eapply syn_sub_q; eauto|eauto]]| |].
  - eapply wf_exp_eq_pi_sub; eauto.
  - eapply syn_exp_sub_typ; eauto; econstructor; eauto.
Qed.

Lemma syn_pc_app_cong_rhs : forall Γ A B M' N N' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ M' : Π A B }} -> {{ Γ ⊢ N : A }} -> {{ Γ ⊢ N' : A }} -> {{ Γ ⊢ N ≈ N' : A }} ->
  {{ Γ ⊢ M' N' : B[Id,,N] }}.
Proof.
  intros. assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  eapply syn_conv'; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto using syn_sub_id_ext].
  eapply syn_typ_ext_cong; eauto using syn_conv_id.
  eapply syn_eq_conv'; eauto with syn_db. eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_pc_app_sub_lhs : forall Γ σ Δ A B M N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : Π A B }} -> {{ Δ ⊢ N : A }} -> {{ Γ ⊢ (M N)[σ] : B[σ,,N[σ]] }}.
Proof.
  intros. eapply syn_conv; [econstructor; eauto; econstructor; eauto| |].
  - eapply syn_typ_id_ext_sub; eauto.
  - eapply syn_exp_sub_typ; eauto. econstructor; eauto. econstructor; eauto.
Qed.

Lemma syn_pc_app_sub_rhs : forall Γ σ Δ A B M N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : Π A B }} -> {{ Δ ⊢ N : A }} -> {{ Γ ⊢ M[σ] N[σ] : B[σ,,N[σ]] }}.
Proof.
  intros.
  assert {{ Γ ⊢ N[σ] : A[σ] }} by (econstructor; eauto).
  eapply syn_conv; [econstructor; eauto using syn_exp_sub_typ, syn_sub_q| |].
  - eapply syn_conv; [econstructor; eauto| |eapply syn_pc_pi_sub_rhs; eauto].
    eapply wf_exp_eq_pi_sub; eauto.
  - eapply syn_typ_q_id_ext; eauto.
  - eapply syn_exp_sub_typ; eauto. econstructor; eauto.
Qed.

Lemma syn_pc_beta_rhs : forall Γ A M N B i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ M : B }} -> {{ Γ ⊢ N : A }} ->
  {{ Γ ⊢ M[Id,,N] : B[Id,,N] }}.
Proof. intros. econstructor; eauto using syn_sub_id_ext. Qed.

Lemma syn_pc_eta_rhs : forall Γ A B M i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} -> {{ Γ ⊢ M : Π A B }} ->
  {{ Γ ⊢ λ A (M[Wk] #0) : Π A B }}.
Proof.
  intros.
  assert {{ Γ, A ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A ⊢ #0 : A[Wk] }} by eauto using syn_var0.
  econstructor; eauto.
  eapply syn_conv; [eapply wf_app with (A := {{{ A[Wk] }}}) (B := {{{ B[q Wk] }}}) (i := i); eauto using syn_exp_sub_typ, syn_sub_q| |eauto].
  - eapply syn_conv; [econstructor; eauto| |eapply syn_pc_pi_sub_rhs; eauto].
    eapply wf_exp_eq_pi_sub; eauto.
  - eapply wf_exp_eq_trans; [eapply syn_typ_q_id_ext; eauto|].
    eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; [|eapply wf_sub_eq_sym; eapply syn_sub_eq_id_wk|]; eauto|].
    + econstructor; eauto; eapply syn_conv'; eauto; eapply syn_exp_sub_typ; eauto.
    + eauto with syn_db.
Qed.

Lemma syn_pc_pair_cong_rhs : forall Γ A A' B B' M M' N' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} ->
  {{ Γ ⊢ A' : Type@i }} -> {{ Γ, A ⊢ B ≈ B' : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} -> {{ Γ, A ⊢ B' : Type@i }} ->
  {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M' : A }} -> {{ Γ ⊢ N' : B[Id,,M] }} ->
  {{ Γ ⊢ ⟨ M' : A' ; N' : B' ⟩ : Σ A B }}.
Proof.
  intros.
  assert {{ ⊢ Γ, A' ⊆ Γ, A }} by (eapply syn_ctx_sub_eq_ext; eauto with syn_db).
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  eapply wf_exp_subtyp; [econstructor| econstructor; eauto|].
  - eauto.
  - eapply syn_narrow_exp; eauto.
  - eapply syn_conv; eauto.
  - assert {{ Γ ⊢ A[Id] : Type@i }} by eauto using syn_exp_sub_typ.
    assert {{ Γ ⊢ M ≈ M' : A[Id] }} by (eapply syn_eq_conv'; eauto with syn_db).
    assert {{ Γ ⊢s Id,,M ≈ Id,,M' : Γ, A }} by (econstructor; eauto with syn_db).
    assert {{ Γ ⊢s Id,,M : Γ, A }} by eauto using syn_sub_id_ext.
    assert {{ Γ ⊢s Id,,M' : Γ, A }} by eauto using syn_sub_id_ext.
    eapply syn_conv; [eassumption|eapply syn_exp_eq_sub_typ; eauto|eapply syn_exp_sub_typ; eauto].
  - eapply syn_subtyp_of_eq; [|econstructor; eauto].
    eapply wf_exp_eq_sym. econstructor; eauto.
Qed.

Lemma syn_pc_pair_sub_rhs : forall Γ σ Δ A B M N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : A }} -> {{ Δ ⊢ N : B[Id,,M] }} -> {{ Γ ⊢ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : (Σ A B)[σ] }}.
Proof.
  intros.
  assert {{ Γ ⊢ M[σ] : A[σ] }} by (econstructor; eauto).
  eapply syn_conv'; [econstructor; eauto using syn_exp_sub_typ, syn_sub_q| |].
  - eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto using syn_sub_id_ext, syn_sub_q, syn_exp_sub_typ].
    eapply wf_exp_eq_trans; [eapply syn_typ_id_ext_sub; eauto|].
    eapply wf_exp_eq_sym; eapply syn_typ_q_id_ext; eauto.
  - eapply wf_exp_eq_sigma_sub; eauto.
  - eapply syn_pc_sigma_sub_lhs; eauto.
Qed.

Lemma syn_pc_fst_sub_rhs : forall Γ σ Δ A B M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : Σ A B }} -> {{ Γ ⊢ fst (M[σ]) : A[σ] }}.
Proof.
  intros. econstructor; eauto using syn_exp_sub_typ, syn_sub_q.
  eapply syn_conv; [econstructor; eauto| |eapply syn_pc_sigma_sub_rhs; eauto].
  eapply wf_exp_eq_sigma_sub; eauto.
Qed.

Lemma syn_pc_snd_sub_rhs : forall Γ σ Δ A B M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : Σ A B }} -> {{ Γ ⊢ snd (M[σ]) : B[σ,,fst (M[σ])] }}.
Proof.
  intros.
  assert {{ Γ ⊢ M[σ] : Σ A[σ] B[q σ] }}.
  { eapply syn_conv; [econstructor; eauto| |eapply syn_pc_sigma_sub_rhs; eauto].
    eapply wf_exp_eq_sigma_sub; eauto. }
  assert {{ Γ ⊢ fst (M[σ]) : A[σ] }} by eauto using syn_pc_fst_sub_rhs.
  eapply syn_conv; [econstructor; eauto using syn_exp_sub_typ, syn_sub_q| |].
  - eapply syn_typ_q_id_ext; eauto.
  - eapply syn_exp_sub_typ; eauto. econstructor; eauto.
Qed.

Lemma syn_pc_snd_sub_lhs : forall Γ σ Δ A B M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ, A ⊢ B : Type@i }} ->
  {{ Δ ⊢ M : Σ A B }} -> {{ Γ ⊢ (snd M)[σ] : B[σ,,fst (M[σ])] }}.
Proof.
  intros.
  assert {{ Δ ⊢ fst M : A }} by (econstructor; eauto).
  assert {{ Γ ⊢ fst (M[σ]) : A[σ] }} by eauto using syn_pc_fst_sub_rhs.
  eapply syn_conv; [econstructor; eauto; econstructor; eauto| |].
  - eapply wf_exp_eq_trans; [eapply syn_typ_id_ext_sub; eauto|].
    eapply syn_typ_ext_cong; eauto. econstructor; eauto.
    eapply wf_exp_eq_fst_sub; eauto.
  - eapply syn_exp_sub_typ; eauto. econstructor; eauto.
Qed.

Lemma syn_pc_snd_cong_rhs : forall Γ A B M M' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ M ≈ M' : Σ A B }} -> {{ Γ ⊢ M : Σ A B }} -> {{ Γ ⊢ M' : Σ A B }} -> {{ Γ ⊢ snd M' : B[Id,,fst M] }}.
Proof.
  intros.
  assert {{ Γ ⊢ fst M : A }} by (econstructor; eauto).
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  eapply syn_conv'; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto using syn_sub_id_ext].
  eapply syn_typ_ext_cong; eauto using syn_conv_id.
  eapply syn_eq_conv'; [econstructor; eauto| eauto with syn_db| eapply syn_exp_sub_typ; eauto].
Qed.

Lemma syn_pc_snd_beta_lhs : forall Γ A B M N i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@i }} ->
  {{ Γ ⊢ M : A }} -> {{ Γ ⊢ N : B[Id,,M] }} -> {{ Γ ⊢ snd ⟨ M : A ; N : B ⟩ : B[Id,,M] }}.
Proof.
  intros.
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  assert {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : Σ A B }} by (econstructor; eauto).
  eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto using syn_sub_id_ext].
  eapply syn_typ_ext_cong; eauto using syn_conv_id.
  - eapply syn_conv_id; eauto. econstructor; eauto.
  - eapply syn_eq_conv'; [econstructor; eauto| eauto with syn_db| eapply syn_exp_sub_typ; eauto].
Qed.

Lemma syn_pc_refl_sub_rhs : forall Γ σ Δ A M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Δ ⊢ M : A }} ->
  {{ Γ ⊢ refl A[σ] M[σ] : (Eq A M M)[σ] }}.
Proof.
  intros. eapply syn_conv'; [eapply wf_refl; [eapply syn_exp_sub_typ; eauto|econstructor; eauto]| |].
  - eapply wf_exp_eq_eq_sub; eauto.
  - eapply syn_pc_eq_sub_lhs; eauto.
Qed.

Lemma syn_pc_eq_cong_rhs : forall Γ A A' M' N' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ ⊢ M' : A }} -> {{ Γ ⊢ N' : A }} -> {{ Γ ⊢ Eq A' M' N' : Type@i }}.
Proof. intros. econstructor; eauto; eapply syn_conv; eauto. Qed.

Lemma syn_pc_refl_cong_rhs : forall Γ A A' M M' i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M' : A }} -> {{ Γ ⊢ refl A' M' : Eq A M M }}.
Proof.
  intros. eapply syn_conv'; [econstructor; eauto; eapply syn_conv; eauto| |econstructor; eauto].
  econstructor; eauto.
Qed.

Lemma syn_pc_var0_sub : forall Γ σ Δ A M i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A[σ] }} ->
  {{ Γ ⊢ #0[σ,,M] : A[σ] }}.
Proof.
  intros. eapply syn_conv; [econstructor; [econstructor; eauto|eapply syn_var0; eauto]| |eapply syn_exp_sub_typ; eauto].
  eapply syn_typ_wk_ext; eauto.
Qed.

Lemma syn_pc_varS_sub : forall Γ σ Δ A M x B i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A[σ] }} ->
  {{ #x : B ∈ Δ }} -> {{ Γ ⊢ #(S x)[σ,,M] : B[σ] }}.
Proof.
  intros. destruct (syn_lookup_wf Δ x B) as [j ?]; [syn_wfctx|eauto|].
  eapply syn_conv; [econstructor; [eapply wf_sub_extend with (A := A); eauto|econstructor; [eauto with syn_db|econstructor; eauto]]| |eapply syn_exp_sub_typ; eauto].
  eapply syn_typ_wk_ext with (B := A); eauto.
Qed.

Lemma syn_pc_sub_cong_rhs : forall Γ σ σ' Δ M' A, {{ Δ ⊢ M' : A }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ' : Δ }} ->
  {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢ M'[σ'] : A[σ] }}.
Proof.
  intros. destruct (syn_presup_exp _ _ _ H) as [i ?].
  eapply syn_conv'; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply syn_typ_sub_eq; eauto.
Qed.

Lemma syn_pc_sub_id_lhs : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M[Id] : A }}.
Proof.
  intros. destruct (syn_presup_exp _ _ _ H) as [i ?].
  eapply syn_conv; [econstructor; eauto with syn_db| |eauto].
  eauto with syn_db.
Qed.

Lemma syn_pc_sub_compose_rhs : forall Γ τ Γ' σ Γ'' M A, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ M : A }} ->
  {{ Γ ⊢ M[σ][τ] : A[σ∘τ] }}.
Proof.
  intros. destruct (syn_presup_exp _ _ _ H1) as [i ?].
  eapply syn_conv'; [econstructor; eauto; econstructor; eauto| |eapply syn_exp_sub_typ; eauto with syn_db].
  eapply syn_sub_compose_typ; eauto.
Qed.

Lemma syn_pc_ext_cong_rhs : forall Γ σ σ' Δ A M' i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ' : Δ }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} ->
  {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ M' : A[σ] }} -> {{ Γ ⊢s σ',,M' : Δ, A }}.
Proof.
  intros. econstructor; eauto. eapply syn_conv; eauto. eapply syn_typ_sub_eq; eauto. eapply syn_exp_sub_typ; eauto.
Qed.

Lemma syn_pc_ext_comp_rhs : forall Γ τ Γ' σ Γ'' A M i, {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} -> {{ Γ' ⊢ M : A[σ] }} ->
  {{ Γ ⊢s τ : Γ' }} -> {{ Γ ⊢s (σ∘τ),,M[τ] : Γ'', A }}.
Proof.
  intros. econstructor; eauto with syn_db.
  eapply syn_conv'; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto with syn_db].
  eapply syn_sub_compose_typ; eauto.
Qed.

Lemma syn_pc_p_ext_lhs : forall Γ' σ Γ A M i, {{ Γ' ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ' ⊢ M : A[σ] }} ->
  {{ Γ' ⊢s Wk∘(σ,,M) : Γ }}.
Proof. intros. econstructor; [econstructor; eauto|eapply syn_sub_wk; eauto]. Qed.

Lemma syn_pc_ext_rhs : forall Γ' σ Γ A, {{ Γ' ⊢s σ : Γ, A }} -> {{ Γ' ⊢s (Wk∘σ),,#0[σ] : Γ, A }}.
Proof.
  intros. assert {{ ⊢ Γ, A }} by syn_wfctx.
  destruct (syn_ctx_inv _ _ H0) as [? [i ?]].
  assert {{ Γ, A ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  econstructor; eauto with syn_db.
  eapply syn_conv'; [econstructor; eauto using syn_var0| |eapply syn_exp_sub_typ; eauto with syn_db].
  eapply syn_sub_compose_typ; eauto.
Qed.


Lemma syn_eq_typ_sub_conv : forall Γ σ Δ A M1 M2 N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} -> {{ Γ ⊢ N : (Eq A M1 M2)[σ] }} -> {{ Γ ⊢ N : Eq A[σ] M1[σ] M2[σ] }}.
Proof.
  intros. eapply syn_conv; eauto using wf_exp_eq_eq_sub.
  econstructor; eauto using syn_exp_sub_typ; econstructor; eauto.
Qed.

Lemma syn_eqrec_id_ext_comp : forall Γ σ Δ A M1 M2 N i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢s (Id,,M1,,M2,,N)∘σ ≈ σ,,M1[σ],,M2[σ],,N[σ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Δ ⊢s Id : Δ }} by eauto with syn_db.
  assert {{ Δ ⊢ A[Id] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Δ ⊢ N : Eq A[Id] M1 M2 }}.
  { eapply syn_conv; eauto; [|econstructor; eauto using syn_conv_id].
    eapply wf_exp_eq_eq_cong; eauto using syn_conv_id with syn_db; eapply wf_exp_eq_sym; eauto with syn_db. }
  eapply wf_sub_eq_trans; [eapply syn_eqrec_ext_comp; eauto using syn_conv_id|].
  assert {{ Γ ⊢s Id∘σ : Δ }} by eauto with syn_db.
  assert {{ Γ ⊢s Id∘σ ≈ σ : Δ }} by eauto with syn_db.
  assert {{ Γ ⊢ A[σ] ≈ A[Id∘σ] : Type@i }} by (eapply wf_exp_eq_sym; eapply syn_typ_sub_eq; eauto).
  assert {{ Γ ⊢ A[Id∘σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ M1[σ] : A[Id∘σ] }} by (eapply syn_conv; [econstructor; eauto|eauto|eauto]).
  assert {{ Γ ⊢ M2[σ] : A[Id∘σ] }} by (eapply syn_conv; [econstructor; eauto|eauto|eauto]).
  assert {{ Γ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }} by (eapply syn_eq_typ_sub_conv; eauto; econstructor; eauto).
  assert {{ Γ ⊢ N[σ] : Eq A[Id∘σ] M1[σ] M2[σ] }}.
  { eapply syn_conv; [eassumption| |econstructor; eauto].
    eapply wf_exp_eq_eq_cong; eauto; eapply syn_exp_eq_refl; econstructor; eauto. }
  eapply syn_eqrec_ext_cong; eauto with syn_db.
Qed.

Lemma syn_pc_eqrec_sub_lhs : forall Γ σ Δ A M1 M2 B BR N i j, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} -> {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
  {{ Δ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ] : B[σ,,M1[σ],,M2[σ],,N[σ]] }}.
Proof.
  intros.
  assert {{ Δ ⊢s Id,,M1,,M2,,N : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by eauto using syn_eqrec_ext_id.
  assert {{ Γ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }} by (eapply syn_eq_typ_sub_conv; eauto; econstructor; eauto).
  assert {{ Γ ⊢s σ,,M1[σ],,M2[σ],,N[σ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
  { eapply syn_eqrec_ext; eauto; econstructor; eauto. }
  eapply syn_conv; [econstructor; eauto; econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
  eapply syn_typ_sub_eq; eauto using syn_eqrec_id_ext_comp with syn_db.
Qed.

(** [(refl A[Wk] #0)[τ]] *)
Lemma syn_refl_wk_sub : forall Γ0 τ Δ A i, {{ Γ0 ⊢s τ : Δ, A }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ0 ⊢ #0[τ] : A[Wk∘τ] }} /\
  {{ Γ0 ⊢ (refl A[Wk] #0)[τ] ≈ refl A[Wk][τ] #0[τ] : Eq A[Wk∘τ] #0[τ] #0[τ] }}.
Proof.
  intros.
  assert {{ Δ, A ⊢s Wk : Δ }} by eauto using syn_sub_wk.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Δ, A ⊢ #0 : A[Wk] }} by eauto using syn_var0.
  assert {{ Γ0 ⊢ A[Wk][τ] ≈ A[Wk∘τ] : Type@i }} by (eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto).
  assert {{ Γ0 ⊢ A[Wk∘τ] : Type@i }} by (eapply syn_exp_sub_typ; eauto with syn_db).
  assert {{ Γ0 ⊢ #0[τ] : A[Wk][τ] }} by (econstructor; eauto).
  split; [eapply syn_conv; eauto|].
  eapply syn_eq_conv; [eapply wf_exp_eq_refl_sub; eauto| |econstructor; eauto; eapply syn_conv; eauto].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
  eapply wf_exp_eq_eq_cong; eauto with syn_db.
Qed.

Lemma syn_sub_eq_q3_id_ext : forall Γ σ Δ A X1 X2 X3 i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Γ ⊢ X1 : A[σ] }} -> {{ Γ ⊢ X2 : A[σ] }} -> {{ Γ ⊢ X3 : Eq A[σ] X1 X2 }} ->
  {{ Γ ⊢s (q (q (q σ)))∘(Id,,X1,,X2,,X3) ≈ σ,,X1,,X2,,X3 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  assert {{ Γ ⊢ A[σ] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ A[σ][Id] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ A[σ][Id] ≈ A[σ] : Type@i }} by eauto with syn_db.
  assert {{ Γ ⊢ X1 : A[σ][Id] }} by (eapply syn_conv'; eauto).
  assert {{ Γ ⊢ X2 : A[σ][Id] }} by (eapply syn_conv'; eauto).
  assert {{ Γ ⊢ X3 : Eq A[σ][Id] X1 X2 }}.
  { eapply syn_conv'; [eassumption| |econstructor; eauto]. eapply wf_exp_eq_eq_cong; eauto with syn_db. }
  eapply wf_sub_eq_trans; [eapply syn_sub_eq_q3_ext with (i := i); eauto|].
  assert {{ Γ ⊢s σ∘Id : Δ }} by eauto with syn_db.
  assert {{ Γ ⊢s σ∘Id ≈ σ : Δ }} by eauto with syn_db.
  assert {{ Γ ⊢ A[σ∘Id] ≈ A[σ] : Type@i }} by (eapply syn_typ_sub_eq; eauto).
  assert {{ Γ ⊢ A[σ∘Id] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ X1 : A[σ∘Id] }} by (eapply syn_conv' with (A' := {{{ A[σ] }}}); eauto).
  assert {{ Γ ⊢ X2 : A[σ∘Id] }} by (eapply syn_conv' with (A' := {{{ A[σ] }}}); eauto).
  assert {{ Γ ⊢ X3 : Eq A[σ∘Id] X1 X2 }}.
  { eapply syn_conv' with (A' := {{{ Eq A[σ] X1 X2 }}}); [eassumption| |econstructor; eauto]. eapply wf_exp_eq_eq_cong; eauto with syn_db. }
  eapply syn_eqrec_ext_cong; eauto with syn_db.
Qed.

Lemma syn_pc_eqrec_sub_rhs : forall Γ σ Δ A M1 M2 B BR N i j, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
  {{ Δ ⊢ M1 : A }} -> {{ Δ ⊢ M2 : A }} -> {{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
  {{ Δ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} -> {{ Δ ⊢ N : Eq A M1 M2 }} ->
  {{ Γ ⊢ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end : B[σ,,M1[σ],,M2[σ],,N[σ]] }}.
Proof.
  intros.
  assert (HAσ : {{ Γ ⊢ A[σ] : Type@i }}) by eauto using syn_exp_sub_typ.
  assert {{ Γ ⊢ M1[σ] : A[σ] }} by (econstructor; eauto).
  assert {{ Γ ⊢ M2[σ] : A[σ] }} by (econstructor; eauto).
  assert {{ Γ ⊢ N[σ] : Eq A[σ] M1[σ] M2[σ] }} by (eapply syn_eq_typ_sub_conv; eauto; econstructor; eauto).
  pose proof (syn_sub_q3 _ _ _ _ _ H H0) as Hq3.
  assert {{ Γ ⊢s σ,,M1[σ],,M2[σ],,N[σ] : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by (eapply syn_eqrec_ext; eauto).
  assert (Hq : {{ Γ, A[σ] ⊢s q σ : Δ, A }}) by eauto using syn_sub_q.
  assert {{ ⊢ Γ, A[σ] }} by eauto with syn_db.
  assert {{ Γ, A[σ] ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Δ, A ⊢s Wk : Δ }} by eauto using syn_sub_wk.
  assert {{ Δ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢ A[σ][Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A[σ] ⊢ #0 : A[σ][Wk] }} by eauto using syn_var0.
  (* BR *)
  destruct (syn_eqrec_refl_sub _ _ _ _ H0 H0 ltac:(eauto with syn_db)) as (HW & HsW & Hs).
  destruct (syn_eqrec_refl_sub _ _ _ _ HAσ HAσ ltac:(eauto with syn_db)) as (HW' & HsW' & Hs').
  pose proof (syn_refl_wk_sub _ _ _ _ _ Hq H0) as (Hv0 & Hrs).
  assert (Ea : {{ Γ, A[σ] ⊢s Wk∘(q σ) ≈ σ∘Wk : Δ }}) by (eapply wf_sub_eq_p_extend with (A := A); eauto using syn_var0_q with syn_db).
  assert {{ Γ, A[σ] ⊢s σ∘Wk : Δ }} by eauto with syn_db.
  assert {{ Γ, A[σ] ⊢s Wk∘(q σ) : Δ }} by eauto with syn_db.
  assert {{ Γ, A[σ] ⊢ A[Wk∘(q σ)] ≈ A[σ][Wk] : Type@i }}.
  { eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto|]. eapply syn_sub_compose_typ; eauto. }
  assert {{ Γ, A[σ] ⊢ A[Wk∘(q σ)] : Type@i }} by eauto using syn_exp_sub_typ.
  assert (Eb : {{ Γ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk∘(q σ)] }}).
  { eapply syn_eq_conv'; [simpl; eapply wf_exp_eq_var_0_sub; eauto using syn_var0_q| |eauto].
    eapply syn_typ_sub_eq; eauto. }
  assert (Ec : {{ Γ, A[σ] ⊢ (refl A[Wk] #0)[q σ] ≈ refl A[σ][Wk] #0 : Eq A[Wk∘(q σ)] #0[q σ] #0[q σ] }}).
  { assert (Hc1 : {{ Γ, A[σ] ⊢ A[Wk∘(q σ)] ≈ A[Wk][q σ] : Type@i }}) by (eapply syn_sub_compose_typ; eauto).
    assert {{ Γ, A[σ] ⊢ A[Wk][q σ] : Type@i }} by (eapply syn_exp_sub_typ; eauto).
    assert {{ Γ, A[σ] ⊢ A[Wk][q σ] ≈ A[σ][Wk] : Type@i }} by (eapply wf_exp_eq_sym; eapply syn_q_F1; eauto).
    assert {{ Γ, A[σ] ⊢ #0[q σ] ≈ #0 : A[Wk][q σ] }} by (eapply syn_eq_conv; [exact Eb|exact Hc1|eauto]).
    eapply wf_exp_eq_trans; [eapply Hrs|].
    eapply syn_eq_conv'; [eapply wf_exp_eq_refl_cong; eauto| |].
    - eapply wf_exp_eq_eq_cong; eauto; eapply syn_exp_eq_refl; eauto.
    - econstructor; eauto. }
  assert (L : {{ Γ, A[σ] ⊢s (Id,,#0,,refl A[Wk] #0)∘(q σ) ≈ (σ∘Wk),,#0,,#0,,refl A[σ][Wk] #0 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply syn_sub_eq_refl; eauto|exact HsW]|].
    assert {{ Δ, A ⊢ #0 : A[Wk] }} by eauto using syn_var0.
    assert {{ Δ, A ⊢ refl A[Wk] #0 : Eq A[Wk] #0 #0 }} by (econstructor; eauto).
    eapply wf_sub_eq_trans; [eapply syn_eqrec_ext_comp with (i := i); eauto|].
    eapply syn_eqrec_ext_cong; eauto with syn_db. }
  assert (R : {{ Γ, A[σ] ⊢s (q (q (q σ)))∘(Id,,#0,,refl A[σ][Wk] #0) ≈ (σ∘Wk),,#0,,#0,,refl A[σ][Wk] #0 : Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [exact HsW'|eapply syn_sub_eq_refl; eauto]|].
    assert {{ Γ, A[σ] ⊢ refl A[σ][Wk] #0 : Eq A[σ][Wk] #0 #0 }} by (econstructor; eauto).
    eapply syn_sub_eq_q3_ext with (i := i); eauto. }
  assert {{ Γ ⊢s Id,,M1[σ],,M2[σ],,N[σ] : Γ, A[σ], A[σ][Wk], Eq A[σ][Wk∘Wk] #1 #0 }} by (eapply syn_eqrec_ext_id; eauto).
  eapply syn_conv'; [eapply wf_eqrec with (i := i) (j := j); eauto| |eapply syn_exp_sub_typ; eauto].
  - eapply syn_exp_sub_typ; eauto.
  - eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto; eapply syn_exp_sub_typ; eauto].
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
    eapply wf_exp_eq_trans; [|eapply syn_sub_compose_typ; eauto].
    eapply syn_typ_sub_eq; eauto with syn_db.
  - eapply wf_exp_eq_trans; [|eapply syn_sub_compose_typ; eauto].
    eapply syn_typ_sub_eq; eauto. eapply wf_sub_eq_sym. eapply syn_sub_eq_q3_id_ext; eauto.
Qed.


Lemma syn_pc_eqrec_cong_rhs : forall Γ A A' M1 M1' M2 M2' B B' BR' N N' i j,
  {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} ->
  {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' : Type@i }} ->
  {{ Γ ⊢ M1 ≈ M1' : A }} -> {{ Γ ⊢ M1' : A }} -> {{ Γ ⊢ M2 ≈ M2' : A }} -> {{ Γ ⊢ M2' : A }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B ≈ B' : Type@j }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} -> {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B' : Type@j }} ->
  {{ Γ, A ⊢ BR' : B[Id,,#0,,refl A[Wk] #0] }} ->
  {{ Γ ⊢ N ≈ N' : Eq A M1 M2 }} -> {{ Γ ⊢ N : Eq A M1 M2 }} -> {{ Γ ⊢ N' : Eq A M1 M2 }} ->
  {{ Γ ⊢ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end : B[Id,,M1,,M2,,N] }}.
Proof.
  intros.
  assert (HAA : {{ Γ ⊢ A' ≈ A : Type@i }}) by eauto with syn_db.
  pose proof (syn_eqrec_ctx_sub _ _ _ _ H H3 HAA) as Hcs.
  assert {{ ⊢ Γ, A' ⊆ Γ, A }} by (eapply syn_ctx_sub_eq_ext; eauto).
  assert {{ Γ ⊢ M1' : A' }} by (eapply syn_conv; eauto).
  assert {{ Γ ⊢ M2' : A' }} by (eapply syn_conv; eauto).
  assert {{ Γ ⊢ Eq A M1 M2 ≈ Eq A' M1' M2' : Type@i }} by (econstructor; eauto).
  assert {{ Γ ⊢ N' : Eq A' M1' M2' }} by (eapply syn_conv; eauto; econstructor; eauto).
  (* BR' *)
  destruct (syn_eqrec_refl_sub _ _ _ _ H H3 HAA) as (HW & HsW & Hs).
  destruct (syn_eqrec_refl_sub _ _ _ _ H3 H3 ltac:(eauto with syn_db)) as (HW' & HsW' & Hs').
  assert {{ ⊢ Γ, A }} by eauto with syn_db.
  assert {{ Γ, A' ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A' ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A' ⊢ A'[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A' ⊢ A[Wk] ≈ A'[Wk] : Type@i }} by (eapply syn_exp_eq_sub_typ; eauto with syn_db).
  assert {{ Γ, A' ⊢ #0 : A[Wk] }} by (eapply syn_conv'; eauto using syn_var0).
  pose proof (syn_eqrec_ctx_typ _ _ _ H).
  assert {{ ⊢ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by eauto with syn_db.
  assert (Hs'2 : {{ Γ, A' ⊢s Id,,#0,,refl A'[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply wf_sub_subtyp; eauto).
  assert (Hss : {{ Γ, A' ⊢s Id,,#0,,refl A[Wk] #0 ≈ Id,,#0,,refl A'[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply wf_sub_eq_trans; [exact HsW|].
    eapply wf_sub_eq_trans; [|eapply wf_sub_eq_sym; eapply wf_sub_eq_subtyp; eauto].
    eapply syn_eqrec_ext_cong; eauto with syn_db. }
  assert {{ Γ, A' ⊢ BR' : B[Id,,#0,,refl A[Wk] #0] }} by (eapply syn_narrow_exp; eauto).
  assert {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by (eapply syn_eqrec_ext_id; eauto).
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  assert {{ Γ ⊢ A[Id] : Type@i }} by eauto using syn_exp_sub_typ.
  eapply syn_conv'; [eapply wf_eqrec with (i := i) (j := j); eauto| |eapply syn_exp_sub_typ; eauto].
  - eapply syn_narrow_exp; eauto.
  - eapply syn_conv; [eauto| |eapply syn_exp_sub_typ; eauto].
    eapply syn_exp_eq_sub_typ; eauto.
  - eapply syn_exp_eq_sub_typ; eauto.
    assert {{ Γ ⊢ M1 : A[Id] }} by eauto using syn_conv_id.
    assert {{ Γ ⊢ M2 : A[Id] }} by eauto using syn_conv_id.
    eapply syn_eqrec_ext_cong; eauto with syn_db.
    all: eapply syn_eq_conv' with (A' := {{{ Eq A M1 M2 }}}); [eassumption| |econstructor; eauto]; eapply wf_exp_eq_eq_cong; eauto with syn_db.
Qed.

Lemma syn_pc_eqrec_beta_rhs : forall Γ A M B BR i j, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }} ->
  {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} -> {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
  {{ Γ ⊢ BR[Id,,M] : B[Id,,M,,M,,refl A M] }}.
Proof.
  intros.
  assert {{ Γ ⊢s Id,,M : Γ, A }} by eauto using syn_sub_id_ext.
  destruct (syn_eqrec_refl_sub _ _ _ _ H H ltac:(eauto with syn_db)) as (HW & HsW & Hs).
  assert {{ Γ ⊢ refl A M : Eq A M M }} by (econstructor; eauto).
  assert {{ Γ ⊢s Id,,M,,M,,refl A M : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by (eapply syn_eqrec_ext_id; eauto).
  assert {{ Γ, A ⊢s Wk : Γ }} by eauto using syn_sub_wk.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by eauto using syn_exp_sub_typ.
  assert {{ Γ, A ⊢ #0 : A[Wk] }} by eauto using syn_var0.
  assert {{ Γ, A ⊢ refl A[Wk] #0 : Eq A[Wk] #0 #0 }} by (econstructor; eauto).
  pose proof (syn_refl_wk_sub _ _ _ _ _ H3 H) as (Hv0 & Hrs).
  assert {{ Γ ⊢s Id : Γ }} by eauto with syn_db.
  assert (Ea : {{ Γ ⊢s Wk∘(Id,,M) ≈ Id : Γ }}) by (eapply wf_sub_eq_p_extend with (A := A); eauto using syn_conv_id).
  assert {{ Γ ⊢s Wk∘(Id,,M) : Γ }} by eauto with syn_db.
  assert (HAe : {{ Γ ⊢ A[Wk∘(Id,,M)] ≈ A : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply syn_typ_sub_eq; eauto|]. eauto with syn_db. }
  assert {{ Γ ⊢ A[Wk∘(Id,,M)] : Type@i }} by eauto using syn_exp_sub_typ.
  assert (Eb : {{ Γ ⊢ #0[Id,,M] ≈ M : A[Wk∘(Id,,M)] }}).
  { eapply syn_eq_conv'; [eapply wf_exp_eq_var_0_sub; eauto using syn_conv_id with syn_db| |eauto].
    eapply wf_exp_eq_trans; eauto. eapply wf_exp_eq_sym; eauto with syn_db. }
  assert (Ec : {{ Γ ⊢ (refl A[Wk] #0)[Id,,M] ≈ refl A M : Eq A[Wk∘(Id,,M)] #0[Id,,M] #0[Id,,M] }}).
  { assert (Hc1 : {{ Γ ⊢ A[Wk∘(Id,,M)] ≈ A[Wk][Id,,M] : Type@i }}) by (eapply syn_sub_compose_typ; eauto).
    assert {{ Γ ⊢ A[Wk][Id,,M] : Type@i }} by (eapply syn_exp_sub_typ; eauto).
    assert {{ Γ ⊢ A[Wk][Id,,M] ≈ A : Type@i }} by (eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; exact Hc1|exact HAe]).
    assert {{ Γ ⊢ #0[Id,,M] ≈ M : A[Wk][Id,,M] }} by (eapply syn_eq_conv; [exact Eb|exact Hc1|eauto]).
    eapply wf_exp_eq_trans; [eapply Hrs|].
    eapply syn_eq_conv'; [eapply wf_exp_eq_refl_cong; eauto| |].
    - eapply wf_exp_eq_eq_cong; eauto; eapply syn_exp_eq_refl; eauto.
    - econstructor; eauto. }
  eapply syn_conv; [econstructor; eauto| |eapply syn_exp_sub_typ; eauto].
  eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply syn_sub_compose_typ; eauto|].
  eapply syn_typ_sub_eq; eauto with syn_db.
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply syn_sub_eq_refl; eauto|exact HsW]|].
  eapply wf_sub_eq_trans; [eapply syn_eqrec_ext_comp with (i := i); eauto|].
  eapply syn_eqrec_ext_cong; eauto with syn_db.
Qed.


Lemma syn_presup_eq_mut :
  (forall Γ, {{ ⊢ Γ }} -> True) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> True) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> True) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> True) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ M' : A }}) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }} /\ {{ Γ ⊢s σ' : Δ }}) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ A' : Type@i }}).
Proof.
  apply syn_mut_ind; intros; syn_destr; try split; eauto 4 with syn_db.
  all: try solve [eauto 3 using syn_pc_typ_sub, syn_pc_nat_sub, syn_pc_nat_exp_sub, syn_pc_zero_sub,
    syn_pc_natrec_cong, syn_pc_natrec_sub_lhs, syn_pc_natrec_sub_rhs, syn_pc_beta_succ,
    syn_pc_pi_sub_lhs, syn_pc_pi_sub_rhs, syn_pc_pi_cong_rhs, syn_pc_fn_cong_rhs, syn_pc_fn_sub_rhs,
    syn_pc_app_cong_rhs, syn_pc_app_sub_lhs, syn_pc_app_sub_rhs, syn_pc_beta_rhs, syn_pc_eta_rhs,
    syn_pc_sigma_sub_lhs, syn_pc_sigma_sub_rhs, syn_pc_sigma_cong_rhs, syn_pc_pair_cong_rhs, syn_pc_pair_sub_rhs,
    syn_pc_fst_sub_rhs, syn_pc_snd_cong_rhs, syn_pc_snd_sub_lhs, syn_pc_snd_sub_rhs, syn_pc_snd_beta_lhs,
    syn_pc_eq_sub_lhs, syn_pc_eq_sub_rhs, syn_pc_refl_sub_rhs, syn_pc_eqrec_sub_lhs, syn_pc_eqrec_sub_rhs,
    syn_pc_eq_cong_rhs, syn_pc_refl_cong_rhs, syn_pc_eqrec_cong_rhs, syn_pc_eqrec_beta_rhs,
    syn_pc_var0_sub, syn_pc_varS_sub, syn_pc_sub_cong_rhs, syn_pc_sub_id_lhs, syn_pc_sub_compose_rhs,
    syn_pc_ext_cong_rhs, syn_pc_ext_comp_rhs, syn_pc_p_ext_lhs, syn_pc_ext_rhs].
  - eapply syn_pc_nat_exp_sub; eauto. econstructor; eauto.
  - econstructor. eapply syn_pc_nat_exp_sub; eauto.
  - match goal with
    | H1 : {{ Γ ⊢ M : Type@?a }}, H2 : {{ Γ ⊢ M'' : Type@?b }} |- _ =>
        exists (max a b); split; eapply syn_lift; eauto; lia
    end.
  - exists (S j); split; [eapply syn_lift with (i := S i); [eauto with syn_db|lia]|eauto with syn_db].
  - eexists; split; econstructor; eauto.
  - eexists; split; econstructor; eauto.
Qed.


Lemma syn_subtyp_refl_of_typed : forall Γ M T, {{ Γ ⊢ M : T }} -> {{ Γ ⊢ T ⊆ T }}.
Proof. intros. destruct (syn_presup_exp _ _ _ H) as [k ?]. eapply syn_subtyp_refl; eauto. Qed.

(** * Presuppositions *)
Lemma ctx_lookup_wf : forall Γ x A, {{ ⊢ Γ }} -> {{ #x : A ∈ Γ }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros; eapply syn_lookup_wf; eauto. Qed.
Lemma presup_ctx_sub : forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. intros; split; [eapply syn_ctx_sub_l|eapply syn_ctx_sub_r]; eauto. Qed.
Lemma presup_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros; split; [eapply syn_exp_ctx|eapply syn_presup_exp]; eauto. Qed.
Lemma presup_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. intros; split; [eapply syn_sub_ctx_l|eapply syn_sub_ctx_r]; eauto. Qed.
Lemma presup_exp_eq : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} ->
    {{ ⊢ Γ }} /\ {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ M' : A }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof.
  intros. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 syn_presup_eq_mut)))) _ _ _ _ H) as [? ?].
  repeat split; eauto using syn_exp_eq_ctx, syn_presup_exp.
Qed.
Lemma presup_sub_eq : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} ->
    {{ ⊢ Γ }} /\ {{ Γ ⊢s σ : Δ }} /\ {{ Γ ⊢s σ' : Δ }} /\ {{ ⊢ Δ }}.
Proof.
  intros. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 syn_presup_eq_mut))))) _ _ _ _ H) as [? ?].
  repeat split; eauto using syn_sub_eq_ctx_l, syn_sub_eq_ctx_r.
Qed.
Lemma presup_subtyp : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} ->
    {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ A' : Type@i }}.
Proof.
  intros. pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 syn_presup_eq_mut))))) _ _ _ H).
  split; eauto using syn_subtyp_ctx.
Qed.
Lemma wf_ctx_extend_inv : forall Γ A, {{ ⊢ Γ, A }} -> {{ ⊢ Γ }} /\ exists i, {{ Γ ⊢ A : Type@i }}.
Proof. exact syn_ctx_inv. Qed.

(** * Context subtyping (narrowing) *)
Lemma ctx_sub_refl : forall Γ, {{ ⊢ Γ }} -> {{ ⊢ Γ ⊆ Γ }}.
Proof. exact syn_ctx_sub_refl. Qed.
Lemma ctx_sub_trans : forall Γ0 Γ1 Γ2, {{ ⊢ Γ0 ⊆ Γ1 }} -> {{ ⊢ Γ1 ⊆ Γ2 }} -> {{ ⊢ Γ0 ⊆ Γ2 }}.
Proof.
  intros * H. revert Γ2. induction H; intros Γ2 H'; inversion H'; subst; eauto with syn_db.
  eapply wf_ctx_sub_extend with (i := max i i0); eauto.
  - eapply syn_lift with (i := i); eauto; lia.
  - eapply syn_lift with (i := i0); eauto; lia.
  - eapply wf_subtyp_trans; eauto. eapply syn_narrow_subtyp; eauto.
Qed.
Lemma ctx_sub_length : forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> length Γ = length Δ.
Proof. induction 1; simpl; eauto. Qed.
Lemma ctx_sub_extend_subtyp : forall Γ Δ A A' i, {{ ⊢ Γ ⊆ Δ }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Δ ⊢ A' : Type@i }} ->
    {{ ⊢ Γ, A ⊆ Δ, A' }}.
Proof.
  intros. destruct (presup_subtyp _ _ _ H0) as [? [k [? ?]]].
  eapply wf_ctx_sub_extend with (i := max k i); eauto.
  - eapply syn_lift with (i := k); eauto; lia.
  - eapply syn_lift with (i := i); eauto; lia.
Qed.
Lemma ctx_sub_extend_eq : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ ⊢ Γ, A ⊆ Γ, A' }} /\ {{ ⊢ Γ, A' ⊆ Γ, A }}.
Proof.
  intros. destruct (presup_exp_eq _ _ _ _ H) as [? [? [? ?]]].
  split; eapply syn_ctx_sub_eq_ext; eauto with syn_db.
Qed.
Lemma ctx_sub_lookup : forall Γ Δ x A, {{ ⊢ Γ ⊆ Δ }} -> {{ #x : A ∈ Δ }} ->
    exists A', {{ #x : A' ∈ Γ }} /\ {{ Γ ⊢ A' ⊆ A }}.
Proof.
  intros. edestruct syn_narrow_lookup as (A' & ? & ? & ? & ?); eauto using syn_ctx_sub_r.
Qed.
Lemma ctx_sub_exp : forall Γ Δ M A, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ M : A }} -> {{ Δ ⊢ M : A }}.
Proof. intros; eapply syn_narrow_exp; eauto. Qed.
Lemma ctx_sub_exp_eq : forall Γ Δ M M' A, {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ M ≈ M' : A }} -> {{ Δ ⊢ M ≈ M' : A }}.
Proof. intros; eapply syn_narrow_exp_eq; eauto. Qed.
Lemma ctx_sub_sub : forall Γ Δ σ Γ', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢s σ : Γ' }} -> {{ Δ ⊢s σ : Γ' }}.
Proof. intros; eapply syn_narrow_sub; eauto. Qed.
Lemma ctx_sub_sub_eq : forall Γ Δ σ σ' Γ', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢s σ ≈ σ' : Γ' }} -> {{ Δ ⊢s σ ≈ σ' : Γ' }}.
Proof. intros; eapply syn_narrow_sub_eq; eauto. Qed.
Lemma ctx_sub_subtyp : forall Γ Δ A A', {{ ⊢ Δ ⊆ Γ }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Δ ⊢ A ⊆ A' }}.
Proof. intros; eapply syn_narrow_subtyp; eauto. Qed.

(** * Basic derived rules *)
Lemma exp_eq_refl : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ M ≈ M : A }}.
Proof. exact syn_exp_eq_refl. Qed.
Lemma sub_eq_refl : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢s σ ≈ σ : Δ }}.
Proof. exact syn_sub_eq_refl. Qed.
Lemma subtyp_refl : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A ⊆ A }}.
Proof. exact syn_subtyp_refl. Qed.
Lemma subtyp_refl_eq : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A ⊆ A' }}.
Proof. intros. destruct (presup_exp_eq _ _ _ _ H) as [? [? [? ?]]]. eapply syn_subtyp_of_eq; eauto. Qed.
Lemma subtyp_univ_le : forall Γ i j, {{ ⊢ Γ }} -> i <= j -> {{ Γ ⊢ Type@i ⊆ Type@j }}.
Proof.
  intros. destruct (Nat.eq_dec i j); subst.
  - eapply syn_subtyp_refl; eapply syn_typ; eauto.
  - eapply wf_subtyp_univ; eauto; lia.
Qed.
Lemma exp_conv : forall Γ M A A' i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof. intros. destruct (presup_exp_eq _ _ _ _ H0) as [? [? [? ?]]]. eapply syn_conv; eauto. Qed.
Lemma exp_eq_conv : forall Γ M M' A A' i, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. intros. destruct (presup_exp_eq _ _ _ _ H0) as [? [? [? ?]]]. eapply syn_eq_conv; eauto. Qed.
Lemma exp_subtyp : forall Γ M A A', {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Γ ⊢ M : A' }}.
Proof. intros. destruct (presup_subtyp _ _ _ H0) as [? [k [? ?]]]. eapply wf_exp_subtyp; eauto. Qed.
Lemma exp_eq_subtyp : forall Γ M M' A A', {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ⊆ A' }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. intros. destruct (presup_subtyp _ _ _ H0) as [? [k [? ?]]]. eapply wf_exp_eq_subtyp; eauto. Qed.
Lemma exp_lift : forall Γ A i j, {{ Γ ⊢ A : Type@i }} -> i <= j -> {{ Γ ⊢ A : Type@j }}.
Proof. exact syn_lift. Qed.
Lemma exp_eq_lift : forall Γ A A' i j, {{ Γ ⊢ A ≈ A' : Type@i }} -> i <= j -> {{ Γ ⊢ A ≈ A' : Type@j }}.
Proof. exact syn_lift_eq. Qed.
Lemma typ_wf : forall Γ i, {{ ⊢ Γ }} -> {{ Γ ⊢ Type@i : Type@(S i) }}.
Proof. exact syn_typ. Qed.
Lemma typ_eq_refl : forall Γ i, {{ ⊢ Γ }} -> {{ Γ ⊢ Type@i ≈ Type@i : Type@(S i) }}.
Proof. intros; eapply syn_exp_eq_refl; eapply syn_typ; eauto. Qed.

(** * Substitutions *)
Lemma sub_id_extend : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ Γ ⊢s Id,,M : Γ, A }}.
Proof. intros. destruct (syn_presup_exp _ _ _ H) as [i ?]. eapply syn_sub_id_ext; eauto. Qed.
Lemma sub_weaken : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢s Wk : Γ }}.
Proof. exact syn_sub_wk. Qed.
Lemma sub_q : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢s q σ : Δ, A }}.
Proof. exact syn_sub_q. Qed.
Lemma sub_eq_q : forall Γ σ σ' Δ A i, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ, A[σ] ⊢s q σ ≈ q σ' : Δ, A }}.
Proof. intros. destruct (presup_sub_eq _ _ _ _ H) as [? [? [? ?]]]. eapply syn_sub_eq_q; eauto. Qed.
Lemma exp_sub_typ : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] : Type@i }}.
Proof. exact syn_exp_sub_typ. Qed.
Lemma exp_eq_sub_typ : forall Γ σ σ' Δ A A' i, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A[σ] ≈ A'[σ'] : Type@i }}.
Proof. intros. destruct (presup_sub_eq _ _ _ _ H) as [? [? [? ?]]]. eapply syn_exp_eq_sub_typ; eauto. Qed.
Lemma exp_eq_sub_compose_typ : forall Γ τ Γ' σ Γ'' A i, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}.
Proof. intros. eapply wf_exp_eq_sym. eapply syn_sub_compose_typ; eauto. Qed.
Lemma exp_eq_sub_id_typ : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A[Id] ≈ A : Type@i }}.
Proof. intros. eapply wf_exp_eq_sub_id; eauto. Qed.
Lemma subtyp_sub : forall Γ σ Δ A A', {{ Δ ⊢ A ⊆ A' }} -> {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ A[σ] ⊆ A'[σ] }}.
Proof. intros; eapply syn_subtyp_sub; eauto. Qed.

(** * Inversions *)
Lemma wf_typ_inv : forall Γ i T, {{ Γ ⊢ Type@i : T }} -> {{ Γ ⊢ Type@(S i) ⊆ T }}.
Proof.
  intros * H. remember {{{ Type@i }}} as M eqn:HM. induction H; inversion HM; subst; eauto with syn_db.
  all: eapply syn_subtyp_refl; eapply syn_typ; eauto.
Qed.
Lemma wf_nat_inv : forall Γ T, {{ Γ ⊢ ℕ : T }} -> {{ Γ ⊢ Type@0 ⊆ T }}.
Proof.
  intros * H. remember {{{ ℕ }}} as M eqn:HM. induction H; inversion HM; subst; eauto with syn_db.
  all: eapply syn_subtyp_refl; eapply syn_typ; eauto.
Qed.
Lemma wf_zero_inv : forall Γ T, {{ Γ ⊢ zero : T }} -> {{ Γ ⊢ ℕ ⊆ T }}.
Proof.
  intros * H. remember {{{ zero }}} as M eqn:HM. induction H; inversion HM; subst; eauto with syn_db.
  all: eapply syn_subtyp_refl with (i := 0); eauto with syn_db.
Qed.
Lemma wf_succ_inv : forall Γ M T, {{ Γ ⊢ succ M : T }} -> {{ Γ ⊢ M : ℕ }} /\ {{ Γ ⊢ ℕ ⊆ T }}.
Proof.
  intros * H. remember {{{ succ M }}} as M' eqn:HM. revert M HM. induction H; intros M0 HM; inversion HM; subst.
  - split; eauto. eapply syn_subtyp_refl with (i := 0). eauto with syn_db.
  - edestruct IHwf_exp1; eauto with syn_db.
Qed.
Lemma wf_natrec_inv : forall Γ A MZ MS M T, {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end : T }} ->
    exists i, {{ Γ, ℕ ⊢ A : Type@i }} /\ {{ Γ ⊢ MZ : A[Id,,zero] }} /\ {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} /\
         {{ Γ ⊢ M : ℕ }} /\ {{ Γ ⊢ A[Id,,M] ⊆ T }}.
Proof.
  intros * H. remember {{{ rec M return A | zero -> MZ | succ -> MS end }}} as M' eqn:HM. revert A MZ MS M HM.
  induction H; intros A0 MZ0 MS0 M0 HM; inversion HM; subst.
  - exists i; repeat split; eauto.
    eapply syn_subtyp_refl_of_typed; eapply wf_natrec; eauto.
  - edestruct IHwf_exp1 as (k & ? & ? & ? & ? & ?); eauto.
    exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_pi_inv : forall Γ A B T, {{ Γ ⊢ Π A B : T }} ->
    exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ Type@i ⊆ T }}.
Proof.
  intros * H. remember {{{ Π A B }}} as M eqn:HM. revert A B HM.
  induction H; intros A0 B0 HM; inversion HM; subst.
  - exists i; repeat split; eauto. eapply syn_subtyp_refl. eapply syn_typ; eauto with syn_db.
  - edestruct IHwf_exp1 as (k & ? & ? & ?); eauto. exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_fn_inv : forall Γ A M T, {{ Γ ⊢ λ A M : T }} ->
    exists i B, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ, A ⊢ M : B }} /\ {{ Γ ⊢ Π A B ⊆ T }}.
Proof.
  intros * H. remember {{{ λ A M }}} as M' eqn:HM. revert A M HM.
  induction H; intros A0 M0 HM; inversion HM; subst.
  - destruct (syn_presup_exp _ _ _ H0) as [j ?].
    exists (max i j), B; repeat split; eauto.
    + eapply syn_lift; eauto; lia.
    + eapply syn_lift; eauto; lia.
    + eapply syn_subtyp_refl with (i := max i j). econstructor; eapply syn_lift; eauto; lia.
  - edestruct IHwf_exp1 as (k & B0 & ? & ? & ? & ?); eauto. exists k, B0; repeat split; eauto with syn_db.
Qed.
Lemma wf_app_inv : forall Γ M N T, {{ Γ ⊢ M N : T }} ->
    exists i A B, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ M : Π A B }} /\ {{ Γ ⊢ N : A }} /\
             {{ Γ ⊢ B[Id,,N] ⊆ T }}.
Proof.
  intros * H. remember {{{ M N }}} as M' eqn:HM. revert M N HM.
  induction H; intros M0 N0 HM; inversion HM; subst.
  - exists i, A, B; repeat split; eauto.
    eapply syn_subtyp_refl_of_typed; eapply wf_app; eauto.
  - edestruct IHwf_exp1 as (k & A0 & B0 & ? & ? & ? & ? & ?); eauto. exists k, A0, B0; repeat split; eauto with syn_db.
Qed.
Lemma wf_sigma_inv : forall Γ A B T, {{ Γ ⊢ Σ A B : T }} ->
    exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ Type@i ⊆ T }}.
Proof.
  intros * H. remember {{{ Σ A B }}} as M eqn:HM. revert A B HM.
  induction H; intros A0 B0 HM; inversion HM; subst.
  - exists i; repeat split; eauto. eapply syn_subtyp_refl. eapply syn_typ; eauto with syn_db.
  - edestruct IHwf_exp1 as (k & ? & ? & ?); eauto. exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_pair_inv : forall Γ M A N B T, {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : T }} ->
    exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ N : B[Id,,M] }} /\
         {{ Γ ⊢ Σ A B ⊆ T }}.
Proof.
  intros * H. remember {{{ ⟨ M : A ; N : B ⟩ }}} as M' eqn:HM. revert M A N B HM.
  induction H; intros M0 A0 N0 B0 HM; inversion HM; subst.
  - exists i; repeat split; eauto. eapply syn_subtyp_refl with (i := i). econstructor; eauto.
  - edestruct IHwf_exp1 as (k & ? & ? & ? & ? & ?); eauto. exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_fst_inv : forall Γ M T, {{ Γ ⊢ fst M : T }} ->
    exists i A B, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ M : Σ A B }} /\ {{ Γ ⊢ A ⊆ T }}.
Proof.
  intros * H. remember {{{ fst M }}} as M' eqn:HM. revert M HM.
  induction H; intros M0 HM; inversion HM; subst.
  - exists i, A, B; repeat split; eauto. eapply syn_subtyp_refl; eauto.
  - edestruct IHwf_exp1 as (k & A0 & B0 & ? & ? & ? & ?); eauto. exists k, A0, B0; repeat split; eauto with syn_db.
Qed.
Lemma wf_snd_inv : forall Γ M T, {{ Γ ⊢ snd M : T }} ->
    exists i A B, {{ Γ ⊢ A : Type@i }} /\ {{ Γ, A ⊢ B : Type@i }} /\ {{ Γ ⊢ M : Σ A B }} /\ {{ Γ ⊢ B[Id,,fst M] ⊆ T }}.
Proof.
  intros * H. remember {{{ snd M }}} as M' eqn:HM. revert M HM.
  induction H; intros M0 HM; inversion HM; subst.
  - exists i, A, B; repeat split; eauto.
    eapply syn_subtyp_refl_of_typed; eapply wf_snd; eauto.
  - edestruct IHwf_exp1 as (k & A0 & B0 & ? & ? & ? & ?); eauto. exists k, A0, B0; repeat split; eauto with syn_db.
Qed.
Lemma wf_eq_inv : forall Γ A M1 M2 T, {{ Γ ⊢ Eq A M1 M2 : T }} ->
    exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ M1 : A }} /\ {{ Γ ⊢ M2 : A }} /\ {{ Γ ⊢ Type@i ⊆ T }}.
Proof.
  intros * H. remember {{{ Eq A M1 M2 }}} as M' eqn:HM. revert A M1 M2 HM.
  induction H; intros A0 M0 M3 HM; inversion HM; subst.
  - exists i; repeat split; eauto. eapply syn_subtyp_refl. eapply syn_typ; eauto with syn_db.
  - edestruct IHwf_exp1 as (k & ? & ? & ? & ?); eauto. exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_refl_inv : forall Γ A M T, {{ Γ ⊢ refl A M : T }} ->
    exists i, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ M : A }} /\ {{ Γ ⊢ Eq A M M ⊆ T }}.
Proof.
  intros * H. remember {{{ refl A M }}} as M' eqn:HM. revert A M HM.
  induction H; intros A0 M0 HM; inversion HM; subst.
  - exists i; repeat split; eauto. eapply syn_subtyp_refl with (i := i). econstructor; eauto.
  - edestruct IHwf_exp1 as (k & ? & ? & ?); eauto. exists k; repeat split; eauto with syn_db.
Qed.
Lemma wf_eqrec_inv : forall Γ A B BR M1 M2 N T, {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end : T }} ->
    exists i j, {{ Γ ⊢ A : Type@i }} /\ {{ Γ ⊢ M1 : A }} /\ {{ Γ ⊢ M2 : A }} /\
           {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} /\
           {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} /\
           {{ Γ ⊢ N : Eq A M1 M2 }} /\
           {{ Γ ⊢ B[Id,,M1,,M2,,N] ⊆ T }}.
Proof.
  intros * H. remember {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}} as M' eqn:HM. revert A B BR M1 M2 N HM.
  induction H; intros A0 B0 BR0 M0 M3 N0 HM; inversion HM; subst.
  - exists i, j; repeat split; eauto.
    eapply syn_subtyp_refl_of_typed; eapply wf_eqrec; eauto.
  - edestruct IHwf_exp1 as (k & k' & ? & ? & ? & ? & ? & ? & ?); eauto. exists k, k'; repeat split; eauto with syn_db.
Qed.
Lemma wf_var_inv : forall Γ x T, {{ Γ ⊢ #x : T }} ->
    {{ ⊢ Γ }} /\ exists A, {{ #x : A ∈ Γ }} /\ {{ Γ ⊢ A ⊆ T }}.
Proof.
  intros * H. remember {{{ #x }}} as M' eqn:HM. revert x HM.
  induction H; intros x0 HM; inversion HM; subst.
  - split; eauto. exists A; split; eauto.
    destruct (syn_lookup_wf _ _ _ H H0) as [k ?]. eapply syn_subtyp_refl; eauto.
  - edestruct IHwf_exp1 as (? & A0 & ? & ?); eauto. split; eauto. exists A0; split; eauto with syn_db.
Qed.

(** * Soundness of algorithmic subtyping on normal forms *)
Lemma alg_subtyping_nf_sound : forall Γ (W W' : nf) i j, {{ Γ ⊢ W : Type@i }} -> {{ Γ ⊢ W' : Type@j }} ->
    alg_subtyping_nf W W' -> {{ Γ ⊢ W ⊆ W' }}.
Proof.
  intros * HW HW' Hs. revert Γ i j HW HW'.
  induction Hs; intros Γ i0 j0 HW HW'; subst.
  - eapply syn_subtyp_refl; eauto.
  - eapply subtyp_univ_le; eauto using syn_exp_ctx.
  - simpl in *. subst.
    destruct (wf_pi_inv _ _ _ _ HW) as (k & ? & ? & ?).
    destruct (wf_pi_inv _ _ _ _ HW') as (k' & ? & ? & ?).
    eapply wf_subtyp_pi with (i := max k k'); try (eapply syn_lift; eauto; lia).
    + eapply syn_exp_eq_refl. eapply syn_lift; eauto; lia.
    + eapply IHHs; eauto.
  - simpl in *. subst.
    destruct (wf_sigma_inv _ _ _ _ HW) as (k & ? & ? & ?).
    destruct (wf_sigma_inv _ _ _ _ HW') as (k' & ? & ? & ?).
    eapply wf_subtyp_sigma with (i := max k k'); try (eapply syn_lift; eauto; lia).
    + eapply syn_exp_eq_refl. eapply syn_lift; eauto; lia.
    + eapply IHHs; eauto.
Qed.

End Syn.
Export Syn.

(* ===== ComplBase.v ===== *)

Module ComplBase.

(** * Semantic contexts *)
Fixpoint ctx_rel (Γ : ctx) : relation env :=
  match Γ with
  | nil => fun _ _ => True
  | A :: Γ' => fun ρ ρ' =>
      ctx_rel Γ' (drop_env ρ) (drop_env ρ') /\
      exists i a a' R, eval_exp A (drop_env ρ) a /\ eval_exp A (drop_env ρ') a' /\
                  per_univ_elem i a a' R /\ R (ρ 0) (ρ' 0)
  end.

Fixpoint ctx_valid (Γ : ctx) : Prop :=
  match Γ with
  | nil => True
  | A :: Γ' => ctx_valid Γ' /\
      exists i, forall ρ ρ', ctx_rel Γ' ρ ρ' ->
        exists a a' R, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R
  end.

(** * Semantic judgments (the universe level is uniform over environments) *)
Definition valid_exp_eq (Γ : ctx) (M M' A : exp) : Prop :=
  ctx_valid Γ /\
  exists i, forall ρ ρ', ctx_rel Γ ρ ρ' ->
    exists a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\
                   eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Definition valid_sub_eq (Γ : ctx) (σ σ' : sub) (Δ : ctx) : Prop :=
  ctx_valid Γ /\ ctx_valid Δ /\
  forall ρ ρ', ctx_rel Γ ρ ρ' ->
    exists ρσ ρσ', eval_sub σ ρ ρσ /\ eval_sub σ' ρ' ρσ' /\ ctx_rel Δ ρσ ρσ'.

Definition valid_subtyp (Γ : ctx) (A A' : exp) : Prop :=
  ctx_valid Γ /\
  forall ρ ρ', ctx_rel Γ ρ ρ' ->
    exists i a a', eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_subtyp i a a'.

Definition valid_ctx_sub (Γ Δ : ctx) : Prop :=
  ctx_valid Γ /\ ctx_valid Δ /\ forall ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Δ ρ ρ'.

(** * Basic lemmas *)

Ltac cb_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?ρ ?a, H2 : eval_exp ?M ?ρ ?b |- _ =>
      assert (a = b) by (eapply eval_exp_det; eassumption); subst b; clear H2
  | H1 : eval_sub ?M ?ρ ?a, H2 : eval_sub ?M ?ρ ?b |- _ =>
      assert (a = b) by (eapply eval_sub_det; eassumption); subst b; clear H2
  end.

Lemma cb_univ_inv : forall k j b R, per_univ_elem k (d_univ j) b R ->
    b = d_univ j /\ j < k /\ rel_iff R (per_univ j).
Proof.
  intros k j b R H. unfold per_univ_elem in H. inversion H; subst.
  rewrite per_U_spec in *; auto.
Qed.

Lemma ctx_rel_sym : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ.
Proof.
  induction Γ as [|A Γ IH]; simpl; intros ρ ρ' H; auto.
  destruct H as [Ht (i & a & a' & R & Ha & Ha' & HR & Hr)].
  split; auto.
  exists i, a', a, R; repeat split; auto.
  - eapply per_univ_elem_sym; eauto.
  - eapply per_elem_sym; eauto.
Qed.

Lemma ctx_rel_trans : forall Γ ρ ρ' ρ'', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ'' -> ctx_rel Γ ρ ρ''.
Proof.
  induction Γ as [|A Γ IH]; simpl; intros ρ ρ' ρ'' H H'; auto.
  destruct H as [Ht (i & a & a' & R & Ha & Ha' & HR & Hr)].
  destruct H' as [Ht' (i' & b & b' & R' & Hb & Hb' & HR' & Hr')].
  cb_det.
  split; eauto.
  exists i, a, b', R; repeat split; auto.
  - eapply per_univ_elem_trans; eauto.
  - eapply per_elem_trans; eauto.
    eapply (per_univ_elem_left_det _ _ _ _ _ _ _ HR' (per_univ_elem_sym _ _ _ _ HR)); eauto.
Qed.

Lemma ctx_rel_refl_l : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ ρ.
Proof.
  intros. eapply ctx_rel_trans; eauto using ctx_rel_sym.
Qed.

Lemma ctx_rel_refl_r : forall Γ ρ ρ', ctx_rel Γ ρ ρ' -> ctx_rel Γ ρ' ρ'.
Proof.
  intros. eapply ctx_rel_trans; eauto using ctx_rel_sym.
Qed.

Lemma ctx_rel_extend : forall Γ A ρ ρ' a a' i R c c',
    ctx_rel Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i a a' R -> R c c' ->
    ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof.
  intros. simpl. split; [exact H|].
  exists i, a, a', R; repeat split; assumption.
Qed.

Lemma cb_typ_inv0 : forall Γ A A' i, valid_exp_eq Γ A A' {{{ Type@i }}} ->
    forall ρ ρ', ctx_rel Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i a a' R.
Proof.
  intros Γ A A' i [_ [k H]] ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (u & u' & R & x & x' & Hu & Hu' & HR & Hm & Hm' & Hr).
  inversion Hu; subst. inversion Hu'; subst.
  apply cb_univ_inv in HR as (_ & _ & Hiff).
  apply Hiff in Hr. destruct Hr as [R' HR'].
  eauto 6.
Qed.

Lemma ctx_valid_extend : forall Γ A i, valid_exp_eq Γ A A {{{ Type@i }}} -> ctx_valid (A :: Γ).
Proof.
  intros Γ A i H. simpl. split; [apply H|].
  exists i. intros ρ ρ' Hρ. exact (cb_typ_inv0 _ _ _ _ H _ _ Hρ).
Qed.

Lemma valid_exp_eq_inv : forall Γ M M' A, valid_exp_eq Γ M M' A ->
    forall ρ ρ', ctx_rel Γ ρ ρ' ->
      exists i a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\
                       eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof.
  intros Γ M M' A [_ [i H]] ρ ρ' Hρ. exists i. apply H; auto.
Qed.

Lemma valid_exp_eq_typ_inv : forall Γ A A' i, valid_exp_eq Γ A A' {{{ Type@i }}} ->
    forall ρ ρ', ctx_rel Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i a a' R.
Proof. exact cb_typ_inv0. Qed.

Lemma valid_exp_eq_typ_intro : forall Γ A A' i, ctx_valid Γ ->
    (forall ρ ρ', ctx_rel Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A' ρ' a' /\ per_univ_elem i a a' R) ->
    valid_exp_eq Γ A A' {{{ Type@i }}}.
Proof.
  intros Γ A A' i Hv H. split; auto. exists (S i).
  intros ρ ρ' Hρ. destruct (H _ _ Hρ) as (a & a' & R & Ha & Ha' & HR).
  exists (d_univ i), (d_univ i), (per_univ i), a, a'.
  split; [constructor|]. split; [constructor|].
  split; [apply per_univ_elem_univ; auto|].
  split; [auto|]. split; [auto|]. exists R; auto.
Qed.

Lemma valid_exp_eq_sym : forall Γ M M' A, valid_exp_eq Γ M M' A -> valid_exp_eq Γ M' M A.
Proof.
  intros Γ M M' A [Hv [i H]]. split; auto. exists i.
  intros ρ ρ' Hρ. apply ctx_rel_sym in Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  exists a', a, R, m', m. repeat split; auto.
  - eapply per_univ_elem_sym; eauto.
  - eapply per_elem_sym; eauto.
Qed.

Lemma valid_exp_eq_trans : forall Γ M M' M'' A, valid_exp_eq Γ M M' A -> valid_exp_eq Γ M' M'' A -> valid_exp_eq Γ M M'' A.
Proof.
  intros Γ M M' M'' A [Hv [i H]] [_ [i' H']]. split; auto. exists i.
  intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  destruct (H' _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (b & b' & R' & n & n' & Hb & Hb' & HR' & Hn & Hn' & Hr').
  cb_det.
  exists a, a', R, m, n'. repeat split; auto.
  eapply per_elem_trans; eauto.
  eapply (per_univ_elem_right_det _ _ _ _ _ _ _ HR' HR); eauto.
Qed.

Lemma valid_exp_eq_refl_l : forall Γ M M' A, valid_exp_eq Γ M M' A -> valid_exp_eq Γ M M A.
Proof.
  intros. eapply valid_exp_eq_trans; eauto using valid_exp_eq_sym.
Qed.

Lemma valid_exp_eq_conv : forall Γ M M' A A' i, valid_exp_eq Γ M M' A -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq Γ M M' A'.
Proof.
  intros Γ M M' A A' i [Hv [k H]] HA. split; auto. exists i.
  intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (b & b' & R1 & Hb & Hb' & HR1).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (ctx_rel_refl_l _ _ _ Hρ)) as (c & c' & R2 & Hc & Hc' & HR2).
  cb_det.
  exists c', b', R2, m, m'. repeat split; auto.
  - eapply per_univ_elem_trans; [eapply per_univ_elem_sym; eauto | eauto].
  - eapply (per_univ_elem_left_det _ _ _ _ _ _ _ HR HR2); eauto.
Qed.

Lemma valid_sub_eq_sym : forall Γ σ σ' Δ, valid_sub_eq Γ σ σ' Δ -> valid_sub_eq Γ σ' σ Δ.
Proof.
  intros Γ σ σ' Δ (Hv & Hv' & H). split; [auto|]. split; [auto|].
  intros ρ ρ' Hρ. apply ctx_rel_sym in Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ2 & H1 & H2 & H12).
  exists ρ2, ρ1. repeat split; auto using ctx_rel_sym.
Qed.

Lemma valid_sub_eq_refl_l : forall Γ σ σ' Δ, valid_sub_eq Γ σ σ' Δ -> valid_sub_eq Γ σ σ Δ.
Proof.
  intros Γ σ σ' Δ (Hv & Hv' & H). split; [auto|]. split; [auto|].
  intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ2 & H1 & H2 & H12).
  destruct (H _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (ρ3 & ρ4 & H3 & H4 & H34).
  cb_det.
  exists ρ1, ρ3. repeat split; auto.
  eapply ctx_rel_trans; eauto using ctx_rel_sym.
Qed.

End ComplBase.
Export ComplBase.

(* ===== ComplPi.v ===== *)

Module ComplPi.

(** Semantic validity of the Π / Σ / Eq rules of [wf_exp_eq]. Typing premises
    [Γ ⊢ M : A] are rendered as [valid_exp_eq Γ M M A]. *)

(** * Helpers *)

Lemma cp_drop_extend : forall ρ c, drop_env (extend_env ρ c) = ρ.
Proof. reflexivity. Qed.

Lemma cp_ctx : forall Γ M M' A, valid_exp_eq Γ M M' A -> ctx_valid Γ.
Proof. intros * [? _]; auto. Qed.

Lemma cp_elim : forall Γ M M' A, valid_exp_eq Γ M M' A -> forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists i a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\
                   eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof. intros * H. exact (valid_exp_eq_inv _ _ _ _ H). Qed.

Lemma cp_elim_uniform : forall Γ M M' A, valid_exp_eq Γ M M' A -> exists i, forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\
                   eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m'.
Proof. intros * [_ H]; exact H. Qed.

Lemma cp_intro : forall Γ M M' A i, ctx_valid Γ ->
  (forall ρ ρ', ctx_rel Γ ρ ρ' ->
     exists a a' R m m', eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\
                    eval_exp M ρ m /\ eval_exp M' ρ' m' /\ R m m') ->
  valid_exp_eq Γ M M' A.
Proof.
  intros * HΓ H; split; auto. exists i; exact H.
Qed.

Lemma cp_sub_ctx : forall Γ σ σ' Δ, valid_sub_eq Γ σ σ' Δ -> ctx_valid Γ /\ ctx_valid Δ.
Proof. intros * (?&?&?); auto. Qed.

Lemma cp_sub_elim : forall Γ σ σ' Δ, valid_sub_eq Γ σ σ' Δ -> forall ρ ρ', ctx_rel Γ ρ ρ' ->
  exists ρσ ρσ', eval_sub σ ρ ρσ /\ eval_sub σ' ρ' ρσ' /\ ctx_rel Δ ρσ ρσ'.
Proof. intros * (?&?&H); eauto. Qed.

Lemma cp_eval_var0 : forall ρ c, eval_exp (a_var 0) (extend_env ρ c) c.
Proof. intros. exact (eval_exp_var 0 (extend_env ρ c)). Qed.

Lemma cp_eval_var1 : forall ρ c d, eval_exp (a_var 1) (extend_env (extend_env ρ c) d) c.
Proof. intros. exact (eval_exp_var 1 (extend_env (extend_env ρ c) d)). Qed.

Lemma cp_eval_wk : forall ρ c, eval_sub a_weaken (extend_env ρ c) ρ.
Proof. intros. exact (eval_sub_weaken (extend_env ρ c)). Qed.

Lemma cp_eval_q : forall σ ρ ρσ c, eval_sub σ ρ ρσ -> eval_sub {{{ q σ }}} (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros. simpl.
  eapply eval_sub_extend; [| apply cp_eval_var0].
  eapply eval_sub_compose; [apply cp_eval_wk | exact H].
Qed.

Lemma cp_eval_sub_q : forall σ ρ ρσ c M m, eval_sub σ ρ ρσ -> eval_exp M (extend_env ρσ c) m ->
  eval_exp {{{ M[q σ] }}} (extend_env ρ c) m.
Proof. intros. eapply eval_exp_sub; [apply cp_eval_q|]; eauto. Qed.

Lemma cp_eval_id_ext : forall ρ N n, eval_exp N ρ n -> eval_sub {{{ Id,,N }}} ρ (extend_env ρ n).
Proof. intros. econstructor; [constructor | eauto]. Qed.

Lemma cp_eval_sub_ext : forall σ ρ ρσ N n, eval_sub σ ρ ρσ -> eval_exp N ρ n -> eval_sub {{{ σ,,N }}} ρ (extend_env ρσ n).
Proof. intros. econstructor; eauto. Qed.

Lemma cp_eval_wk_typ : forall A ρ c a, eval_exp A ρ a -> eval_exp {{{ A[Wk] }}} (extend_env ρ c) a.
Proof. intros. eapply eval_exp_sub; [apply cp_eval_wk | eauto]. Qed.

Lemma cp_eval_wkwk_typ : forall A ρ c d a, eval_exp A ρ a -> eval_exp {{{ A[Wk∘Wk] }}} (extend_env (extend_env ρ c) d) a.
Proof.
  intros. eapply eval_exp_sub; [| eauto].
  eapply eval_sub_compose; apply cp_eval_wk.
Qed.

Ltac cp_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?ρ ?m1, H2 : eval_exp ?M ?ρ ?m2 |- _ =>
      let E := fresh "E" in
      pose proof (eval_exp_det _ _ _ _ H1 H2) as E; clear H2;
      first [subst m2 | subst m1 | inversion E; subst; clear E | clear E]
  | H1 : eval_sub ?M ?ρ ?m1, H2 : eval_sub ?M ?ρ ?m2 |- _ =>
      let E := fresh "E" in
      pose proof (eval_sub_det _ _ _ _ H1 H2) as E; clear H2;
      first [subst m2 | subst m1 | clear E]
  | H1 : eval_app ?M ?ρ ?m1, H2 : eval_app ?M ?ρ ?m2 |- _ =>
      let E := fresh "E" in
      pose proof (eval_app_det _ _ _ _ H1 H2) as E; clear H2;
      first [subst m2 | subst m1 | clear E]
  | H1 : eval_fst ?M ?m1, H2 : eval_fst ?M ?m2 |- _ =>
      let E := fresh "E" in
      pose proof (eval_fst_det _ _ _ H1 H2) as E; clear H2;
      first [subst m2 | subst m1 | clear E]
  | H1 : eval_snd ?M ?m1, H2 : eval_snd ?M ?m2 |- _ =>
      let E := fresh "E" in
      pose proof (eval_snd_det _ _ _ H1 H2) as E; clear H2;
      first [subst m2 | subst m1 | clear E]
  end.

(** relation equivalences *)
Lemma cp_ld : forall i i' a b b' R R' x y, per_univ_elem i a b R -> per_univ_elem i' a b' R' -> R x y -> R' x y.
Proof. intros * H H0 ?. apply (per_univ_elem_left_det _ _ _ _ _ _ _ H H0); auto. Qed.

Lemma cp_rd : forall i i' a a' b R R' x y, per_univ_elem i a b R -> per_univ_elem i' a' b R' -> R x y -> R' x y.
Proof. intros * H H0 ?. apply (per_univ_elem_right_det _ _ _ _ _ _ _ H H0); auto. Qed.

(** ** Type constructors *)
Lemma cp_per_pi : forall i a a' Rin ρ B ρ' B',
  per_univ_elem i a a' Rin ->
  (forall c c', Rin c c' -> exists b b' Rb, eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\
                                    per_univ_elem i b b' Rb) ->
  exists R, per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R.
Proof.
  intros * Ha HB.
  set (Rout := fun c c' x y => exists b b' Rb, eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\
                                    per_univ_elem i b b' Rb /\ Rb x y).
  exists (fun f f' => forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')). unfold per_univ_elem. eapply puec_pi with (Rout := Rout); [exact Ha | | | intros; reflexivity].
  - intros c c' Hc. destruct (HB _ _ Hc) as (b&b'&Rb&?&?&?); eauto.
  - intros c c' b b' Hc Hb Hb'. destruct (HB _ _ Hc) as (b0&b0'&Rb&Hb0&Hb0'&Hper).
    cp_det. eapply per_univ_elem_resp; [exact Hper|].
    intros x y; split; intros H.
    + unfold Rout; eauto 10.
    + destruct H as (b1&b1'&Rb1&?&?&?&?). cp_det. eapply cp_ld; eauto.
Qed.

Lemma cp_per_sigma : forall i a a' Rin ρ B ρ' B',
  per_univ_elem i a a' Rin ->
  (forall c c', Rin c c' -> exists b b' Rb, eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\
                                    per_univ_elem i b b' Rb) ->
  exists R, per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R.
Proof.
  intros * Ha HB.
  set (Rout := fun c c' x y => exists b b' Rb, eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b' /\
                                    per_univ_elem i b b' Rb /\ Rb x y).
  exists (fun p p' => rel_mod_proj p p' Rin Rout). unfold per_univ_elem. eapply puec_sigma with (Rout := Rout); [exact Ha | | | intros; reflexivity].
  - intros c c' Hc. destruct (HB _ _ Hc) as (b&b'&Rb&?&?&?); eauto.
  - intros c c' b b' Hc Hb Hb'. destruct (HB _ _ Hc) as (b0&b0'&Rb&Hb0&Hb0'&Hper).
    cp_det. eapply per_univ_elem_resp; [exact Hper|].
    intros x y; split; intros H.
    + unfold Rout; eauto 10.
    + destruct H as (b1&b1'&Rb1&?&?&?&?). cp_det. eapply cp_ld; eauto.
Qed.

Lemma cp_per_eq : forall i a a' Ra m1 m2 m1' m2',
  per_univ_elem i a a' Ra -> Ra m1 m1' -> Ra m2 m2' ->
  per_univ_elem i (d_eq a m1 m2) (d_eq a' m1' m2') (per_eq Ra m1 m2).
Proof. intros. unfold per_univ_elem. eapply puec_eq; eauto. intros ? ?; reflexivity. Qed.

(** ** Inversions *)
Lemma cp_pi_inv : forall i a ρ B a' ρ' B' R,
  per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R ->
  exists Rin Rout, per_univ_elem i a a' Rin /\
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) /\
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. do 2 eexists; eauto. Qed.

Lemma cp_sigma_inv : forall i a ρ B a' ρ' B' R,
  per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R ->
  exists Rin Rout, per_univ_elem i a a' Rin /\
    (forall c c', Rin c c' -> exists b b', eval_exp B (extend_env ρ c) b /\ eval_exp B' (extend_env ρ' c') b') /\
    (forall c c' b b', Rin c c' -> eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
                  per_univ_elem i b b' (Rout c c')) /\
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. do 2 eexists; eauto. Qed.

Lemma cp_eq_inv : forall i a m1 m2 a' m1' m2' R,
  per_univ_elem i (d_eq a m1 m2) (d_eq a' m1' m2') R ->
  exists Ra, per_univ_elem i a a' Ra /\ Ra m1 m1' /\ Ra m2 m2' /\ rel_iff R (per_eq Ra m1 m2).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. eexists; eauto. Qed.

(** using an element of a Π type *)
Lemma cp_pi_use : forall i a ρ B a' ρ' B' R f f' j a'' Rin' c c' b b' k b'' Rb,
  per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R -> R f f' ->
  per_univ_elem j a a'' Rin' -> Rin' c c' ->
  eval_exp B (extend_env ρ c) b -> eval_exp B' (extend_env ρ' c') b' ->
  per_univ_elem k b b'' Rb ->
  exists r r', eval_app f c r /\ eval_app f' c' r' /\ Rb r r'.
Proof.
  intros * HΠ Hf Ha Hc Hb Hb' Hk.
  destruct (cp_pi_inv _ _ _ _ _ _ _ _ HΠ) as (Rin&Rout&Hin&Hex&Hout&HR).
  assert (Rin c c') by (eapply cp_ld; [exact Ha | exact Hin | auto]).
  rewrite HR in Hf. destruct (Hf _ _ H) as (r&r'&?&?&?).
  exists r, r'; repeat split; auto.
  eapply cp_ld; [apply Hout; eauto | exact Hk | auto].
Qed.

Lemma cp_pi_intro : forall i a ρ B a' ρ' B' R f f' j a'' Rin',
  per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R ->
  per_univ_elem j a a'' Rin' ->
  (forall c c', Rin' c c' -> exists r r' b k b'' Rb, eval_app f c r /\ eval_app f' c' r' /\
        eval_exp B (extend_env ρ c) b /\ per_univ_elem k b b'' Rb /\ Rb r r') ->
  R f f'.
Proof.
  intros * HΠ Ha H.
  destruct (cp_pi_inv _ _ _ _ _ _ _ _ HΠ) as (Rin&Rout&Hin&Hex&Hout&HR).
  rewrite HR. intros c c' Hc.
  assert (Rin' c c') by (eapply cp_ld; [exact Hin | exact Ha | auto]).
  destruct (H _ _ H0) as (r&r'&b&k&b''&Rb&?&?&?&?&?).
  destruct (Hex _ _ Hc) as (b0&b0'&?&?). cp_det.
  exists r, r'; repeat split; auto.
  eapply cp_ld; [exact H4 | apply Hout; eauto | auto].
Qed.

Lemma cp_sigma_use : forall i a ρ B a' ρ' B' R p p',
  per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R -> R p p' ->
  exists x x' y y', eval_fst p x /\ eval_fst p' x' /\ eval_snd p y /\ eval_snd p' y' /\
    (forall j a'' Rin', per_univ_elem j a a'' Rin' -> Rin' x x') /\
    (forall b k b'' Rb, eval_exp B (extend_env ρ x) b -> per_univ_elem k b b'' Rb -> Rb y y').
Proof.
  intros * HΣ Hp.
  destruct (cp_sigma_inv _ _ _ _ _ _ _ _ HΣ) as (Rin&Rout&Hin&Hex&Hout&HR).
  rewrite HR in Hp. destruct Hp as (x&x'&y&y'&?&?&?&?&Hx&Hy).
  exists x, x', y, y'; repeat split; auto.
  - intros j a0 Rin0 Hj. eapply cp_ld; [exact Hin | exact Hj | exact Hx].
  - intros. destruct (Hex _ _ Hx) as (b0&b0'&?&?). cp_det.
    eapply cp_ld; [apply Hout; eauto | eauto | auto].
Qed.

Lemma cp_sigma_intro : forall i a ρ B a' ρ' B' R p p' x x' y y' j a'' Rin' b k b'' Rb,
  per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R ->
  eval_fst p x -> eval_fst p' x' -> eval_snd p y -> eval_snd p' y' ->
  per_univ_elem j a a'' Rin' -> Rin' x x' ->
  eval_exp B (extend_env ρ x) b -> per_univ_elem k b b'' Rb -> Rb y y' ->
  R p p'.
Proof.
  intros * HΣ Hx Hx' Hy Hy' Ha Hxx Hb Hk Hyy.
  destruct (cp_sigma_inv _ _ _ _ _ _ _ _ HΣ) as (Rin&Rout&Hin&Hex&Hout&HR).
  rewrite HR.
  assert (Rin x x') by (eapply cp_ld; [exact Ha | exact Hin | exact Hxx]).
  destruct (Hex _ _ H) as (b0&b0'&?&?). cp_det.
  exists x, x', y, y'; repeat split; auto.
  eapply cp_ld; [exact Hk | apply Hout; eauto | auto].
Qed.

(** context extension using a relation obtained from any per on the left type *)
Lemma cp_ctx_rel_ext : forall Γ A i ρ ρ' a j a'' R c c',
  valid_exp_eq Γ A A {{{ Type@i }}} -> ctx_rel Γ ρ ρ' ->
  eval_exp A ρ a -> per_univ_elem j a a'' R -> R c c' ->
  ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof.
  intros * HA Hρ Ha Hper Hc.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a0&a0'&Ra&?&?&HRa). cp_det.
  eapply ctx_rel_extend with (R := Ra); eauto. eapply cp_ld; [exact Hper | exact HRa | exact Hc].
Qed.

Arguments cp_pi_use {i a ρ B a' ρ' B' R f f' j a'' Rin' c c' b b' k b'' Rb}.
Arguments cp_pi_intro {i a ρ B a' ρ' B' R f f' j a'' Rin'}.
Arguments cp_sigma_use {i a ρ B a' ρ' B' R p p'}.
Arguments cp_sigma_intro {i a ρ B a' ρ' B' R p p' x x' y y' j a'' Rin' b k b'' Rb}.

Lemma cp_eval_pi_inv : forall A B ρ p, eval_exp {{{ Π A B }}} ρ p -> exists a, eval_exp A ρ a /\ p = d_pi a ρ B.
Proof. intros * H. inversion H; subst; eauto. Qed.
Lemma cp_eval_sigma_inv : forall A B ρ p, eval_exp {{{ Σ A B }}} ρ p -> exists a, eval_exp A ρ a /\ p = d_sigma a ρ B.
Proof. intros * H. inversion H; subst; eauto. Qed.
Lemma cp_eval_eq_inv : forall A M N ρ p, eval_exp {{{ Eq A M N }}} ρ p ->
  exists a m n, eval_exp A ρ a /\ eval_exp M ρ m /\ eval_exp N ρ n /\ p = d_eq a m n.
Proof. intros * H. inversion H; subst; eauto 10. Qed.

Ltac cp_same H1 H2 :=
  let E := fresh "E" in
  first [ pose proof (eval_exp_det _ _ _ _ H1 H2) as E
        | pose proof (eval_sub_det _ _ _ _ H1 H2) as E
        | pose proof (eval_app_det _ _ _ _ H1 H2) as E
        | pose proof (eval_fst_det _ _ _ H1 H2) as E
        | pose proof (eval_snd_det _ _ _ H1 H2) as E ];
  match type of E with
  | ?x = ?y => first [subst y | subst x | inversion E; subst; clear E]
  end; try clear H2.

(** type of the form [B[Id,,N]] at related environments *)
Lemma cp_typ_ext : forall Δ A B N i j ρ ρ',
  valid_exp_eq Δ A A {{{ Type@j }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
  valid_exp_eq Δ N N A -> ctx_rel Δ ρ ρ' ->
  exists n n' b b' Rb, eval_exp N ρ n /\ eval_exp N ρ' n' /\ eval_exp B (extend_env ρ n) b /\
    eval_exp B (extend_env ρ' n') b' /\ per_univ_elem i b b' Rb.
Proof.
  intros * HA HB HN Hρ.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k&a&a'&Ra&n&n'&Ha&Ha'&HRa&Hn&Hn'&Hnn).
  assert (Hρn : ctx_rel (A :: Δ) (extend_env ρ n) (extend_env ρ' n')) by (eapply cp_ctx_rel_ext; eauto).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρn) as (b&b'&Rb&Hb&Hb'&HRb).
  exists n, n', b, b', Rb; repeat split; auto.
Qed.

Lemma cp_app_core : forall Δ A B M M' N N' i ρ ρ',
  valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
  valid_exp_eq Δ M M' {{{ Π A B }}} -> valid_exp_eq Δ N N' A -> ctx_rel Δ ρ ρ' ->
  exists f f' n n' r r' b b' Rb, eval_exp M ρ f /\ eval_exp M' ρ' f' /\ eval_exp N ρ n /\ eval_exp N' ρ' n' /\
    eval_app f n r /\ eval_app f' n' r' /\ eval_exp B (extend_env ρ n) b /\ eval_exp B (extend_env ρ' n') b' /\
    per_univ_elem i b b' Rb /\ Rb r r'.
Proof.
  intros * HA HB HM HN Hρ.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k1&a&a'&Ra&n&n'&Ha&Ha'&HRa&Hn&Hn'&Hnn).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k2&p&p'&RΠ&f&f'&Hp&Hp'&HRΠ&Hf&Hf'&Hff).
  destruct (cp_eval_pi_inv _ _ _ _ Hp) as (a0&Ha0&->). cp_same Ha Ha0.
  destruct (cp_eval_pi_inv _ _ _ _ Hp') as (a1&Ha1&->). cp_same Ha' Ha1.
  assert (Hρn : ctx_rel (A :: Δ) (extend_env ρ n) (extend_env ρ' n')) by (eapply cp_ctx_rel_ext; eauto).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρn) as (b&b'&Rb&Hb&Hb'&HRb).
  destruct (cp_pi_use HRΠ Hff HRa Hnn Hb Hb' HRb) as (r&r'&?&?&?).
  exists f, f', n, n', r, r', b, b', Rb; repeat split; auto.
Qed.

(** codomain family at uniform level *)
Lemma cp_pi_typ : forall Γ A B i ρ ρ',
  valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} -> ctx_rel Γ ρ ρ' ->
  exists a a' Ra R, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' Ra /\
    per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B) R.
Proof.
  intros * HA HB Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_pi i a a' Ra ρ B ρ' B HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?). eauto 10. }
  exists a, a', Ra, R; auto.
Qed.

Lemma cp_sigma_typ : forall Γ A B i ρ ρ',
  valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} -> ctx_rel Γ ρ ρ' ->
  exists a a' Ra R, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' Ra /\
    per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B) R.
Proof.
  intros * HA HB Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_sigma i a a' Ra ρ B ρ' B HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?). eauto 10. }
  exists a, a', Ra, R; auto.
Qed.

(** ** Π *)
Lemma valid_exp_eq_pi_sub : forall Γ σ Δ A B i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ {{{ (Π A B)[σ] }}} {{{ Π A[σ] B[q σ] }}} {{{ Type@i }}}.
Proof.
  intros * Hσ HA HB.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  apply valid_exp_eq_typ_intro; auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρσ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_pi i a a' Ra ρσ B ρ' {{{ B[q σ] }}} HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Δ) (extend_env ρσ c) (extend_env ρσ' c')) by (eapply ctx_rel_extend; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?).
    exists b, b', Rb; repeat split; auto. eapply cp_eval_sub_q; eauto. }
  exists (d_pi a ρσ B), (d_pi a' ρ' {{{ B[q σ] }}}), R; repeat split; auto.
  - econstructor; eauto. econstructor; eauto.
  - econstructor. econstructor; eauto.
Qed.

Lemma valid_exp_eq_pi_cong : forall Γ A A' B B' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) B B' {{{ Type@i }}} ->
    valid_exp_eq Γ {{{ Π A B }}} {{{ Π A' B' }}} {{{ Type@i }}}.
Proof.
  intros * HA HAA' HB.
  apply valid_exp_eq_typ_intro; [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_pi i a a' Ra ρ B ρ' B' HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?).
    exists b, b', Rb; repeat split; auto. }
  exists (d_pi a ρ B), (d_pi a' ρ' B'), R; repeat split; auto; econstructor; eauto.
Qed.

(** The λ-rules need the codomain [B] at a uniform universe level; the
    following versions take that as an explicit hypothesis. *)
Definition cp_uniform_typ (Γ : ctx) (B : exp) : Prop :=
  exists k, forall ρ ρ', ctx_rel Γ ρ ρ' ->
    exists b b' Rb, eval_exp B ρ b /\ eval_exp B ρ' b' /\ per_univ_elem k b b' Rb.

Lemma cp_fn_core : forall Γ A M M' B i k,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) M M' B ->
    (forall ρ ρ', ctx_rel (A :: Γ) ρ ρ' ->
      exists b b' Rb, eval_exp B ρ b /\ eval_exp B ρ' b' /\ per_univ_elem k b b' Rb) ->
    forall ρ1 ρ1' ρ ρ' M1 M1', ctx_rel Γ ρ1 ρ1' ->
    (forall c m, eval_exp M (extend_env ρ1 c) m -> eval_exp M1 (extend_env ρ c) m) ->
    (forall c m, eval_exp M' (extend_env ρ1' c) m -> eval_exp M1' (extend_env ρ' c) m) ->
    exists a a' R, eval_exp A ρ1 a /\ eval_exp A ρ1' a' /\
      per_univ_elem (max i k) (d_pi a ρ1 B) (d_pi a' ρ1' B) R /\ R (d_fn ρ M1) (d_fn ρ' M1').
Proof.
  intros * HA HM HBu * Hρ HM1 HM1'.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  assert (HRa' : per_univ_elem (max i k) a a' Ra) by (eapply per_univ_elem_cumu; eauto; lia).
  destruct (cp_per_pi (max i k) a a' Ra ρ1 B ρ1' B HRa') as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ1 c) (extend_env ρ1' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (HBu _ _ Hρc) as (b&b'&Rb&?&?&?).
    exists b, b', Rb; repeat split; auto. eapply per_univ_elem_cumu; eauto; lia. }
  exists a, a', R; repeat split; auto.
  eapply (cp_pi_intro HR HRa').
  intros c c' Hc.
  assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ1 c) (extend_env ρ1' c')) by (eapply cp_ctx_rel_ext; eauto).
  destruct (cp_elim _ _ _ _ HM _ _ Hρc) as (k'&b&b'&Rb&m&m'&Hb&Hb'&HRb&Hm&Hm'&Hmm).
  exists m, m', b, k', b', Rb; repeat split; auto; constructor; auto.
Qed.

Lemma cp_fn_cong_uniform : forall Γ A A' M M' B i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) M M' B -> cp_uniform_typ (A :: Γ) B ->
    valid_exp_eq Γ {{{ λ A M }}} {{{ λ A' M' }}} {{{ Π A B }}}.
Proof.
  intros * HA HAA' HM [k HBu].
  eapply cp_intro with (i := max i k); [eapply cp_ctx; eauto|]. intros ρ ρ' Hρ.
  destruct (cp_fn_core _ _ _ _ _ _ _ HA HM HBu ρ ρ' ρ ρ' M M' Hρ) as (a&a'&R&Ha&Ha'&HR&Hf); auto.
  exists (d_pi a ρ B), (d_pi a' ρ' B), R, (d_fn ρ M), (d_fn ρ' M'); repeat split; auto; constructor; auto.
Qed.

Lemma cp_fn_sub_uniform : forall Γ σ Δ A M B i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) M M B ->
    cp_uniform_typ (A :: Δ) B ->
    valid_exp_eq Γ {{{ (λ A M)[σ] }}} {{{ λ A[σ] M[q σ] }}} {{{ (Π A B)[σ] }}}.
Proof.
  intros * Hσ HA HM [k HBu].
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := max i k); auto. intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (cp_fn_core _ _ _ _ _ _ _ HA HM HBu ρσ ρσ' ρσ ρ' M {{{ M[q σ] }}} Hρσ) as (a&a'&R&Ha&Ha'&HR&Hf); auto.
  { intros. eapply cp_eval_sub_q; eauto. }
  exists (d_pi a ρσ B), (d_pi a' ρσ' B), R, (d_fn ρσ M), (d_fn ρ' {{{ M[q σ] }}}); repeat split; auto.
  - econstructor; eauto. econstructor; eauto.
  - econstructor; eauto. econstructor; eauto.
  - econstructor; eauto. constructor.
  - constructor.
Qed.

Lemma cp_uniform_of_valid : forall Γ M M' B, valid_exp_eq Γ M M' B -> cp_uniform_typ Γ B.
Proof.
  intros * H. destruct (cp_elim_uniform _ _ _ _ H) as [k Hk].
  exists k. intros ρ ρ' Hρ. destruct (Hk _ _ Hρ) as (b&b'&Rb&?&?&?&?&?&?&?&?). exists b, b', Rb; repeat split; auto.
Qed.

Lemma valid_exp_eq_fn_cong : forall Γ A A' M M' B i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) M M' B ->
    valid_exp_eq Γ {{{ λ A M }}} {{{ λ A' M' }}} {{{ Π A B }}}.
Proof.
  intros * HA HAA' HM.
  eapply cp_fn_cong_uniform; eauto. eapply cp_uniform_of_valid; eauto.
Qed.

Lemma valid_exp_eq_fn_sub : forall Γ σ Δ A M B i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) M M B ->
    valid_exp_eq Γ {{{ (λ A M)[σ] }}} {{{ λ A[σ] M[q σ] }}} {{{ (Π A B)[σ] }}}.
Proof.
  intros * Hσ HA HM.
  eapply cp_fn_sub_uniform; eauto. eapply cp_uniform_of_valid; eauto.
Qed.

Lemma valid_exp_eq_app_cong : forall Γ A B M M' N N' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M' {{{ Π A B }}} -> valid_exp_eq Γ N N' A ->
    valid_exp_eq Γ {{{ M N }}} {{{ M' N' }}} {{{ B[Id,,N] }}}.
Proof.
  intros * HA HB HM HN.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_app_core _ _ _ _ _ _ _ _ _ _ HA HB HM HN Hρ)
    as (f&f'&n&n'&r&r'&b&b'&Rb&Hf&Hf'&Hn&Hn'&Hr&Hr'&Hb&Hb'&HRb&Hrr).
  destruct (cp_typ_ext _ _ _ _ _ _ _ _ HA HB (valid_exp_eq_refl_l _ _ _ _ HN) Hρ)
    as (n0&n2&b0&b2&Rb2&Hn0&Hn2&Hb0&Hb2&HRb2).
  cp_same Hn Hn0. cp_same Hb Hb0.
  exists b, b2, Rb2, r, r'; repeat split; auto.
  - eapply eval_exp_sub; [eapply cp_eval_id_ext|]; eauto.
  - eapply eval_exp_sub; [eapply cp_eval_id_ext|]; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply cp_ld; [exact HRb | exact HRb2 | exact Hrr].
Qed.

Lemma valid_exp_eq_app_sub : forall Γ σ Δ A B M N i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Δ M M {{{ Π A B }}} -> valid_exp_eq Δ N N A ->
    valid_exp_eq Γ {{{ (M N)[σ] }}} {{{ M[σ] N[σ] }}} {{{ B[σ,,N[σ]] }}}.
Proof.
  intros * Hσ HA HB HM HN.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := i); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (cp_app_core _ _ _ _ _ _ _ _ _ _ HA HB HM HN Hρσ)
    as (f&f'&n&n'&r&r'&b&b'&Rb&Hf&Hf'&Hn&Hn'&Hr&Hr'&Hb&Hb'&HRb&Hrr).
  exists b, b', Rb, r, r'; repeat split; auto.
  - eapply eval_exp_sub; [eapply cp_eval_sub_ext; [eauto | eapply eval_exp_sub; eauto] | eauto].
  - eapply eval_exp_sub; [eapply cp_eval_sub_ext; [eauto | eapply eval_exp_sub; eauto] | eauto].
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eauto; eapply eval_exp_sub; eauto.
Qed.

Lemma valid_exp_eq_pi_beta : forall Γ A B M N i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) M M B -> valid_exp_eq Γ N N A ->
    valid_exp_eq Γ {{{ (λ A M) N }}} {{{ M[Id,,N] }}} {{{ B[Id,,N] }}}.
Proof.
  intros * HA HB HM HN.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k&a&a'&Ra&n&n'&Ha&Ha'&HRa&Hn&Hn'&Hnn).
  assert (Hρn : ctx_rel (A :: Γ) (extend_env ρ n) (extend_env ρ' n')) by (eapply cp_ctx_rel_ext; eauto).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρn) as (b&b'&Rb&Hb&Hb'&HRb).
  destruct (cp_elim _ _ _ _ HM _ _ Hρn) as (k'&b0&b0'&Rb0&m&m'&Hb0&Hb0'&HRb0&Hm&Hm'&Hmm).
  cp_same Hb Hb0.
  exists b, b', Rb, m, m'; repeat split; auto.
  - eapply eval_exp_sub; [eapply cp_eval_id_ext|]; eauto.
  - eapply eval_exp_sub; [eapply cp_eval_id_ext|]; eauto.
  - econstructor; [constructor | eauto | constructor; eauto].
  - eapply eval_exp_sub; [eapply cp_eval_id_ext|]; eauto.
  - eapply cp_ld; [exact HRb0 | exact HRb | exact Hmm].
Qed.

Lemma valid_exp_eq_pi_eta : forall Γ A B M i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M {{{ Π A B }}} ->
    valid_exp_eq Γ M {{{ λ A (M[Wk] #0) }}} {{{ Π A B }}}.
Proof.
  intros * HA HB HM.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_pi_typ _ _ _ _ _ _ HA HB Hρ) as (a&a'&Ra&R&Ha&Ha'&HRa&HR).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&p&p'&RΠ&f&f'&Hp&Hp'&HRΠ&Hf&Hf'&Hff).
  destruct (cp_eval_pi_inv _ _ _ _ Hp) as (a0&Ha0&->). cp_same Ha Ha0.
  destruct (cp_eval_pi_inv _ _ _ _ Hp') as (a1&Ha1&->). cp_same Ha' Ha1.
  exists (d_pi a ρ B), (d_pi a' ρ' B), R, f, (d_fn ρ' {{{ M[Wk] #0 }}}); repeat split; auto.
  - constructor.
  - eapply cp_ld; [exact HRΠ | exact HR |].
    eapply (cp_pi_intro HRΠ HRa).
    intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&Hb&Hb'&HRb).
    destruct (cp_pi_use HRΠ Hff HRa Hc Hb Hb' HRb) as (r&r'&Hr&Hr'&Hrr).
    exists r, r', b, i, b', Rb; repeat split; auto.
    constructor. econstructor; [eapply eval_exp_sub; [apply cp_eval_wk | eauto] | apply cp_eval_var0 | eauto].
Qed.

(** ** Σ *)
Lemma cp_eval_id_ext_inv : forall B N ρ b, eval_exp {{{ B[Id,,N] }}} ρ b ->
  exists n, eval_exp N ρ n /\ eval_exp B (extend_env ρ n) b.
Proof.
  intros * H. inversion H; subst. match goal with H : eval_sub _ _ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub a_id _ _ |- _ => inversion H; subst end. eauto.
Qed.

Lemma cp_pair_core : forall Δ A B M M' N N' i ρ ρ',
  valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
  valid_exp_eq Δ M M' A -> valid_exp_eq Δ N N' {{{ B[Id,,M] }}} -> ctx_rel Δ ρ ρ' ->
  exists a a' R m m' n n', eval_exp A ρ a /\ eval_exp A ρ' a' /\
    per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B) R /\
    eval_exp M ρ m /\ eval_exp M' ρ' m' /\ eval_exp N ρ n /\ eval_exp N' ρ' n' /\
    R (d_pair m n) (d_pair m' n').
Proof.
  intros * HA HB HM HN Hρ.
  destruct (cp_sigma_typ _ _ _ _ _ _ HA HB Hρ) as (a&a'&Ra&R&Ha&Ha'&HRa&HR).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0. cp_same Ha' Ha0'.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k'&b&b'&Rb&n&n'&Hb&Hb'&HRb&Hn&Hn'&Hnn).
  destruct (cp_eval_id_ext_inv _ _ _ _ Hb) as (m0&Hm0&Hb0). cp_same Hm Hm0.
  exists a, a', R, m, m', n, n'; repeat split; auto.
  eapply (cp_sigma_intro HR); [constructor | constructor | constructor | constructor | exact HRa0 | exact Hmm
                             | exact Hb0 | exact HRb | exact Hnn].
Qed.

Lemma cp_proj_core : forall Δ A B M M' i ρ ρ',
  valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
  valid_exp_eq Δ M M' {{{ Σ A B }}} -> ctx_rel Δ ρ ρ' ->
  exists a a' Ra p p' x x' y y' b b' Rb, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' Ra /\
    eval_exp M ρ p /\ eval_exp M' ρ' p' /\ eval_fst p x /\ eval_fst p' x' /\ eval_snd p y /\ eval_snd p' y' /\
    Ra x x' /\ eval_exp B (extend_env ρ x) b /\ eval_exp B (extend_env ρ' x') b' /\ per_univ_elem i b b' Rb /\
    Rb y y'.
Proof.
  intros * HA HB HM Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&t&t'&RΣ&p&p'&Ht&Ht'&HRΣ&Hp&Hp'&Hpp).
  destruct (cp_eval_sigma_inv _ _ _ _ Ht) as (a0&Ha0&->). cp_same Ha Ha0.
  destruct (cp_eval_sigma_inv _ _ _ _ Ht') as (a1&Ha1&->). cp_same Ha' Ha1.
  destruct (cp_sigma_use HRΣ Hpp) as (x&x'&y&y'&Hx&Hx'&Hy&Hy'&Hxx&Hyy).
  assert (Hxx' : Ra x x') by (apply Hxx with (j := i) (a'' := a'); exact HRa).
  assert (Hρx : ctx_rel (A :: Δ) (extend_env ρ x) (extend_env ρ' x')) by (eapply ctx_rel_extend; eauto).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρx) as (b&b'&Rb&Hb&Hb'&HRb).
  exists a, a', Ra, p, p', x, x', y, y', b, b', Rb; repeat split; eauto; eapply Hyy; eauto.
Qed.

Lemma valid_exp_eq_sigma_sub : forall Γ σ Δ A B i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ {{{ (Σ A B)[σ] }}} {{{ Σ A[σ] B[q σ] }}} {{{ Type@i }}}.
Proof.
  intros * Hσ HA HB.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  apply valid_exp_eq_typ_intro; auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρσ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_sigma i a a' Ra ρσ B ρ' {{{ B[q σ] }}} HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Δ) (extend_env ρσ c) (extend_env ρσ' c')) by (eapply ctx_rel_extend; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?).
    exists b, b', Rb; repeat split; auto. eapply cp_eval_sub_q; eauto. }
  exists (d_sigma a ρσ B), (d_sigma a' ρ' {{{ B[q σ] }}}), R; repeat split; auto.
  - econstructor; eauto. econstructor; eauto.
  - econstructor. econstructor; eauto.
Qed.

Lemma valid_exp_eq_sigma_cong : forall Γ A A' B B' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) B B' {{{ Type@i }}} ->
    valid_exp_eq Γ {{{ Σ A B }}} {{{ Σ A' B' }}} {{{ Type@i }}}.
Proof.
  intros * HA HAA' HB.
  apply valid_exp_eq_typ_intro; [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_per_sigma i a a' Ra ρ B ρ' B' HRa) as [R HR].
  { intros c c' Hc.
    assert (Hρc : ctx_rel (A :: Γ) (extend_env ρ c) (extend_env ρ' c')) by (eapply cp_ctx_rel_ext; eauto).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HB _ _ Hρc) as (b&b'&Rb&?&?&?).
    exists b, b', Rb; repeat split; auto. }
  exists (d_sigma a ρ B), (d_sigma a' ρ' B'), R; repeat split; auto; econstructor; eauto.
Qed.

Lemma valid_exp_eq_pair_cong : forall Γ A A' B B' M M' N N' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) B B' {{{ Type@i }}} ->
    valid_exp_eq Γ M M' A -> valid_exp_eq Γ N N' {{{ B[Id,,M] }}} ->
    valid_exp_eq Γ {{{ ⟨ M : A ; N : B ⟩ }}} {{{ ⟨ M' : A' ; N' : B' ⟩ }}} {{{ Σ A B }}}.
Proof.
  intros * HA HAA' HB HM HN.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_pair_core _ _ _ _ _ _ _ _ _ _ HA (valid_exp_eq_refl_l _ _ _ _ HB) HM HN Hρ)
    as (a&a'&R&m&m'&n&n'&Ha&Ha'&HR&Hm&Hm'&Hn&Hn'&Hpp).
  exists (d_sigma a ρ B), (d_sigma a' ρ' B), R, (d_pair m n), (d_pair m' n'); repeat split; auto;
    econstructor; eauto.
Qed.

Lemma valid_exp_eq_pair_sub : forall Γ σ Δ A B M N i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Δ M M A -> valid_exp_eq Δ N N {{{ B[Id,,M] }}} ->
    valid_exp_eq Γ {{{ ⟨ M : A ; N : B ⟩[σ] }}} {{{ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ }}} {{{ (Σ A B)[σ] }}}.
Proof.
  intros * Hσ HA HB HM HN.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := i); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (cp_pair_core _ _ _ _ _ _ _ _ _ _ HA HB HM HN Hρσ)
    as (a&a'&R&m&m'&n&n'&Ha&Ha'&HR&Hm&Hm'&Hn&Hn'&Hpp).
  exists (d_sigma a ρσ B), (d_sigma a' ρσ' B), R, (d_pair m n), (d_pair m' n'); repeat split; auto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eapply eval_exp_sub; eauto.
Qed.

Lemma valid_exp_eq_fst_cong : forall Γ A B M M' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M' {{{ Σ A B }}} ->
    valid_exp_eq Γ {{{ fst M }}} {{{ fst M' }}} A.
Proof.
  intros * HA HB HM.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB HM Hρ)
    as (a&a'&Ra&p&p'&x&x'&y&y'&b&b'&Rb&Ha&Ha'&HRa&Hp&Hp'&Hx&Hx'&Hy&Hy'&Hxx&Hb&Hb'&HRb&Hyy).
  exists a, a', Ra, x, x'; repeat split; auto; econstructor; eauto.
Qed.

Lemma valid_exp_eq_fst_sub : forall Γ σ Δ A B M i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Δ M M {{{ Σ A B }}} ->
    valid_exp_eq Γ {{{ (fst M)[σ] }}} {{{ fst (M[σ]) }}} {{{ A[σ] }}}.
Proof.
  intros * Hσ HA HB HM.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := i); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB HM Hρσ)
    as (a&a'&Ra&p&p'&x&x'&y&y'&b&b'&Rb&Ha&Ha'&HRa&Hp&Hp'&Hx&Hx'&Hy&Hy'&Hxx&Hb&Hb'&HRb&Hyy).
  exists a, a', Ra, x, x'; repeat split; auto.
  - eapply eval_exp_sub; eauto.
  - eapply eval_exp_sub; eauto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eauto. eapply eval_exp_sub; eauto.
Qed.

Lemma valid_exp_eq_snd_cong : forall Γ A B M M' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M' {{{ Σ A B }}} ->
    valid_exp_eq Γ {{{ snd M }}} {{{ snd M' }}} {{{ B[Id,,fst M] }}}.
Proof.
  intros * HA HB HM.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB HM Hρ)
    as (a&a'&Ra&p&p'&x&x'&y&y'&b&b'&Rb&Ha&Ha'&HRa&Hp&Hp'&Hx&Hx'&Hy&Hy'&Hxx&Hb&Hb'&HRb&Hyy).
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB (valid_exp_eq_refl_l _ _ _ _ HM) Hρ)
    as (a2&a2'&Ra2&p2&p2'&x2&x2'&y2&y2'&b2&b2'&Rb2&Ha2&Ha2'&HRa2&Hp2&Hp2'&Hx2&Hx2'&Hy2&Hy2'&Hxx2&Hb2&Hb2'&HRb2&Hyy2).
  cp_same Hp Hp2. cp_same Hx Hx2. cp_same Hb Hb2.
  exists b, b2', Rb2, y, y'; repeat split; auto.
  - eapply eval_exp_sub; [eapply cp_eval_id_ext; econstructor; eauto | eauto].
  - eapply eval_exp_sub; [eapply cp_eval_id_ext; econstructor; eauto | eauto].
  - econstructor; eauto.
  - econstructor; eauto.
  - eapply cp_ld; [exact HRb | exact HRb2 | exact Hyy].
Qed.

Lemma valid_exp_eq_snd_sub : forall Γ σ Δ A B M i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq (A :: Δ) B B {{{ Type@i }}} ->
    valid_exp_eq Δ M M {{{ Σ A B }}} ->
    valid_exp_eq Γ {{{ (snd M)[σ] }}} {{{ snd (M[σ]) }}} {{{ B[σ,,fst (M[σ])] }}}.
Proof.
  intros * Hσ HA HB HM.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := i); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB HM Hρσ)
    as (a&a'&Ra&p&p'&x&x'&y&y'&b&b'&Rb&Ha&Ha'&HRa&Hp&Hp'&Hx&Hx'&Hy&Hy'&Hxx&Hb&Hb'&HRb&Hyy).
  exists b, b', Rb, y, y'; repeat split; auto.
  - eapply eval_exp_sub; [eapply cp_eval_sub_ext; [eauto | econstructor; [eapply eval_exp_sub|]; eauto] | eauto].
  - eapply eval_exp_sub; [eapply cp_eval_sub_ext; [eauto | econstructor; [eapply eval_exp_sub|]; eauto] | eauto].
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eauto. eapply eval_exp_sub; eauto.
Qed.

Lemma valid_exp_eq_fst_beta : forall Γ A B M N i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M A -> valid_exp_eq Γ N N {{{ B[Id,,M] }}} ->
    valid_exp_eq Γ {{{ fst ⟨ M : A ; N : B ⟩ }}} M A.
Proof.
  intros * HA HB HM HN.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0. cp_same Ha' Ha0'.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k'&b&b'&Rb&n&n'&Hb&Hb'&HRb&Hn&Hn'&Hnn).
  exists a, a', Ra, m, m'; repeat split; auto.
  - econstructor; [econstructor; eauto | constructor].
  - eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm].
Qed.

Lemma valid_exp_eq_snd_beta : forall Γ A B M N i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M A -> valid_exp_eq Γ N N {{{ B[Id,,M] }}} ->
    valid_exp_eq Γ {{{ snd ⟨ M : A ; N : B ⟩ }}} N {{{ B[Id,,M] }}}.
Proof.
  intros * HA HB HM HN.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_typ_ext _ _ _ _ _ _ _ _ HA HB HM Hρ) as (m&m'&b0&b0'&Rb0&Hm&Hm'&Hb0&Hb0'&HRb0).
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k'&b&b'&Rb&n&n'&Hb&Hb'&HRb&Hn&Hn'&Hnn).
  destruct (cp_eval_id_ext_inv _ _ _ _ Hb) as (m1&Hm1&Hb1). cp_same Hm Hm1. cp_same Hb0 Hb1.
  destruct (cp_eval_id_ext_inv _ _ _ _ Hb') as (m2&Hm2&Hb2). cp_same Hm' Hm2. cp_same Hb0' Hb2.
  exists b0, b0', Rb0, n, n'; repeat split; auto.
  - econstructor; [econstructor; eauto | constructor].
  - eapply cp_ld; [exact HRb | exact HRb0 | exact Hnn].
Qed.

Lemma valid_exp_eq_sigma_eta : forall Γ A B M i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq (A :: Γ) B B {{{ Type@i }}} ->
    valid_exp_eq Γ M M {{{ Σ A B }}} ->
    valid_exp_eq Γ M {{{ ⟨ fst M : A ; snd M : B ⟩ }}} {{{ Σ A B }}}.
Proof.
  intros * HA HB HM.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (cp_sigma_typ _ _ _ _ _ _ HA HB Hρ) as (a0&a0'&Ra0&R&Ha0&Ha0'&HRa0&HR).
  destruct (cp_proj_core _ _ _ _ _ _ _ _ HA HB HM Hρ)
    as (a&a'&Ra&p&p'&x&x'&y&y'&b&b'&Rb&Ha&Ha'&HRa&Hp&Hp'&Hx&Hx'&Hy&Hy'&Hxx&Hb&Hb'&HRb&Hyy).
  cp_same Ha Ha0. cp_same Ha' Ha0'.
  exists (d_sigma a ρ B), (d_sigma a' ρ' B), R, p, (d_pair x' y'); repeat split; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; econstructor; eauto.
  - eapply (cp_sigma_intro HR); [exact Hx | constructor | exact Hy | constructor | exact HRa | exact Hxx
                               | exact Hb | exact HRb | exact Hyy].
Qed.

(** ** Eq *)
Lemma cp_per_eq_resp : forall (R R' : relation domain) m1 m2 u v,
  (forall x y, R x y -> R' x y) -> per_eq R m1 m2 u v -> per_eq R' m1 m2 u v.
Proof. intros * HR H. destruct H; [apply per_eq_refl | apply per_eq_neut]; auto. Qed.

Lemma cp_ctx_rel_B : forall Γ A i ρ ρ' a a' Ra x x' y y' z z',
  ctx_rel Γ ρ ρ' -> eval_exp A ρ a -> eval_exp A ρ' a' -> per_univ_elem i a a' Ra ->
  Ra x x' -> Ra y y' -> per_eq Ra x y z z' ->
  ctx_rel {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}}
    (extend_env (extend_env (extend_env ρ x) y) z) (extend_env (extend_env (extend_env ρ' x') y') z').
Proof.
  intros * Hρ Ha Ha' HRa Hx Hy Hz.
  eapply ctx_rel_extend with (i := i) (R := per_eq Ra x y).
  - eapply ctx_rel_extend; [eapply ctx_rel_extend; eauto | apply cp_eval_wk_typ; eauto | apply cp_eval_wk_typ; eauto
                            | eauto | eauto].
  - econstructor; [apply cp_eval_wkwk_typ; eauto | apply cp_eval_var1 | apply cp_eval_var0].
  - econstructor; [apply cp_eval_wkwk_typ; eauto | apply cp_eval_var1 | apply cp_eval_var0].
  - apply cp_per_eq; auto.
  - auto.
Qed.

Lemma cp_eval_bbr_inv : forall A B ρ x bb,
  eval_exp {{{ B[Id,,#0,,refl A[Wk] #0] }}} (extend_env ρ x) bb ->
  eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_sub a_id _ _ |- _ => inversion H; subst; clear H end.
  repeat match goal with
         | H : eval_exp (a_var _) _ _ |- _ => inversion H; subst; clear H
         | H : eval_exp (a_refl _ _) _ _ |- _ => inversion H; subst; clear H
         end.
  auto.
Qed.

Lemma cp_eval_bbr : forall A B ρ x bb,
  eval_exp B (extend_env (extend_env (extend_env ρ x) x) (d_refl x)) bb ->
  eval_exp {{{ B[Id,,#0,,refl A[Wk] #0] }}} (extend_env ρ x) bb.
Proof.
  intros. eapply eval_exp_sub; [|eauto].
  econstructor; [econstructor; [constructor | apply cp_eval_var0] | constructor; apply cp_eval_var0].
Qed.

Lemma cp_eval_ext3 : forall σ ρ ρσ M1 M2 N m1 m2 n, eval_sub σ ρ ρσ ->
  eval_exp M1 ρ m1 -> eval_exp M2 ρ m2 -> eval_exp N ρ n ->
  eval_sub {{{ σ,,M1,,M2,,N }}} ρ (extend_env (extend_env (extend_env ρσ m1) m2) n).
Proof. intros. repeat econstructor; eauto. Qed.

Lemma cp_eqrec_core : forall i j a1 a2 Ra m11 m12 m21 m22 n1 n2 ρ1 ρ2 B1 B2 BR1 BR2,
  per_univ_elem i a1 a2 Ra ->
  Ra m11 m21 -> Ra m12 m22 -> per_eq Ra m11 m12 n1 n2 ->
  (forall x1 x2 y1 y2 z1 z2, Ra x1 x2 -> Ra y1 y2 -> per_eq Ra x1 y1 z1 z2 ->
     exists b1 b2 Rb, eval_exp B1 (extend_env (extend_env (extend_env ρ1 x1) y1) z1) b1 /\
                 eval_exp B2 (extend_env (extend_env (extend_env ρ2 x2) y2) z2) b2 /\ per_univ_elem j b1 b2 Rb) ->
  (forall x1 x2, Ra x1 x2 -> exists r1 r2 bb k bb' Rbb, eval_exp BR1 (extend_env ρ1 x1) r1 /\
     eval_exp BR2 (extend_env ρ2 x2) r2 /\
     eval_exp B1 (extend_env (extend_env (extend_env ρ1 x1) x1) (d_refl x1)) bb /\ per_univ_elem k bb bb' Rbb /\
     Rbb r1 r2) ->
  exists r1 r2 b1 b2 Rb, eval_eqrec a1 B1 BR1 m11 m12 n1 ρ1 r1 /\ eval_eqrec a2 B2 BR2 m21 m22 n2 ρ2 r2 /\
    eval_exp B1 (extend_env (extend_env (extend_env ρ1 m11) m12) n1) b1 /\
    eval_exp B2 (extend_env (extend_env (extend_env ρ2 m21) m22) n2) b2 /\
    per_univ_elem j b1 b2 Rb /\ Rb r1 r2.
Proof.
  intros * HRa H1 H2 Hn HB HBR.
  assert (Hsym : forall x y, Ra x y -> Ra y x) by (intros; eapply per_elem_sym; eauto).
  assert (Htr : forall x y z, Ra x y -> Ra y z -> Ra x z) by (intros; eapply per_elem_trans; eauto).
  assert (Hrefl : forall x y, Ra x y -> Ra x x) by (intros; eapply per_elem_refl_l; eauto).
  destruct (HB _ _ _ _ _ _ H1 H2 Hn) as (b1&b2&Rb&Hb1&Hb2&HRb).
  destruct Hn as [n0 n0' Hm1n Hm2n Hnn | c c' v v' Hv].
  - (* refl *)
    destruct (HBR _ _ Hnn) as (r1&r2&bb&k&bb'&Rbb&Hr1&Hr2&Hbb&HRbb&Hrr).
    exists r1, r2, b1, b2, Rb; repeat split; auto; try (constructor; auto).
    assert (Hx : per_eq Ra n0 n0 (d_refl n0) (d_refl n0')) by (constructor; eauto).
    destruct (HB _ _ _ _ _ _ Hnn Hnn Hx) as (bx1&bx2&Rx&Hbx1&Hbx2&HRx).
    cp_same Hbb Hbx1.
    assert (Hz : per_eq Ra m11 m12 (d_refl n0) (d_refl n0')) by (constructor; eauto).
    destruct (HB _ _ _ _ _ _ (Htr _ _ _ Hm1n Hnn) (Htr _ _ _ Hm2n Hnn) Hz) as (bz1&bz2&Rz&Hbz1&Hbz2&HRz).
    cp_same Hb1 Hbz1. cp_same Hbx2 Hbz2.
    eapply cp_ld; [exact HRz | exact HRb |].
    eapply cp_rd; [exact HRx | exact HRz |].
    eapply cp_ld; [exact HRbb | exact HRx | exact Hrr].
  - (* neutral *)
    exists (d_neut b1 (d_eqrec ρ1 a1 B1 BR1 m11 m12 v)), (d_neut b2 (d_eqrec ρ2 a2 B2 BR2 m21 m22 v')), b1, b2, Rb.
    repeat split; auto; try (constructor; auto).
    destruct (per_univ_elem_realize _ _ _ _ HRb) as (_&Hrefl_b&_).
    apply Hrefl_b.
    destruct (per_univ_elem_realize _ _ _ _ HRa) as (Htopa&Hneua&Hnfa).
    intros s.
    destruct (Htopa s) as (A0&HA1&HA2).
    destruct (Hnfa _ _ H1 s) as (M1&HM11&HM12).
    destruct (Hnfa _ _ H2 s) as (M2&HM21&HM22).
    pose proof (Hneua _ _ (per_bot_var s)) as Hxs.
    pose proof (Hneua _ _ (per_bot_var (S s))) as Hys.
    assert (Hzs : per_eq Ra (d_neut a1 (d_var s)) (d_neut a1 (d_var (S s)))
                    (d_neut (d_eq a1 (d_neut a1 (d_var s)) (d_neut a1 (d_var (S s)))) (d_var (S (S s))))
                    (d_neut (d_eq a2 (d_neut a2 (d_var s)) (d_neut a2 (d_var (S s)))) (d_var (S (S s)))))
      by (constructor; apply per_bot_var).
    destruct (HB _ _ _ _ _ _ Hxs Hys Hzs) as (bv1&bv2&Rv&Hbv1&Hbv2&HRv).
    destruct (per_univ_elem_realize _ _ _ _ HRv) as (Htopv&_&_).
    destruct (Htopv (S (S (S s)))) as (B0&HB01&HB02).
    destruct (HBR _ _ Hxs) as (r1&r2&bb&k&bb'&Rbb&Hr1&Hr2&Hbb&HRbb&Hrr).
    assert (Hq : per_eq Ra (d_neut a1 (d_var s)) (d_neut a1 (d_var s)) (d_refl (d_neut a1 (d_var s)))
                   (d_refl (d_neut a2 (d_var s)))) by (constructor; eauto).
    destruct (HB _ _ _ _ _ _ Hxs Hxs Hq) as (bq1&bq2&Rq&Hbq1&Hbq2&HRq).
    cp_same Hbb Hbq1.
    destruct (per_univ_elem_realize _ _ _ _ HRq) as (_&_&Hnfq).
    destruct (Hnfq r1 r2 (cp_ld _ _ _ _ _ _ _ _ _ HRbb HRq Hrr) (S s)) as (BR0&HBR01&HBR02).
    destruct (Hv s) as (N0&HN01&HN02).
    exists (ne_eqrec A0 B0 BR0 M1 M2 N0); split; econstructor; eauto.
Qed.

Lemma valid_exp_eq_eq_sub : forall Γ σ Δ A M N i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} ->
    valid_exp_eq Δ M M A -> valid_exp_eq Δ N N A ->
    valid_exp_eq Γ {{{ (Eq A M N)[σ] }}} {{{ Eq A[σ] M[σ] N[σ] }}} {{{ Type@i }}}.
Proof.
  intros * Hσ HA HM HN.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  apply valid_exp_eq_typ_intro; auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρσ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρσ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0.
  destruct (cp_elim _ _ _ _ HN _ _ Hρσ) as (k'&a1&a1'&Ra1&n&n'&Ha1&Ha1'&HRa1&Hn&Hn'&Hnn).
  cp_same Ha Ha1.
  exists (d_eq a m n), (d_eq a' m' n'), (per_eq Ra m n); repeat split.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eapply eval_exp_sub; eauto.
  - apply cp_per_eq; auto; [eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm] | eapply cp_ld; [exact HRa1 | exact HRa | exact Hnn]].
Qed.

Lemma valid_exp_eq_refl_sub : forall Γ σ Δ A M i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} -> valid_exp_eq Δ M M A ->
    valid_exp_eq Γ {{{ (refl A M)[σ] }}} {{{ refl A[σ] M[σ] }}} {{{ (Eq A M M)[σ] }}}.
Proof.
  intros * Hσ HA HM.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := i); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρσ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρσ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0.
  assert (Hmm' : Ra m m') by (eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm]).
  exists (d_eq a m m), (d_eq a' m' m'), (per_eq Ra m m), (d_refl m), (d_refl m'); repeat split.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - apply cp_per_eq; auto.
  - eapply eval_exp_sub; eauto. econstructor; eauto.
  - econstructor; eapply eval_exp_sub; eauto.
  - constructor; auto; eapply per_elem_refl_l; eauto.
Qed.

Lemma cp_eval_sub_q_inv : forall M σ ρ ρσ c m, eval_sub σ ρ ρσ ->
  eval_exp {{{ M[q σ] }}} (extend_env ρ c) m -> eval_exp M (extend_env ρσ c) m.
Proof.
  intros * Hs H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => pose proof (eval_sub_det _ _ _ _ H (cp_eval_q _ _ _ c Hs)) end.
  subst. auto.
Qed.

Lemma cp_eqrec_B : forall Γ A B B' j i ρ ρ' a a' Ra,
  valid_exp_eq Γ A A {{{ Type@i }}} ->
  valid_exp_eq {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B' {{{ Type@j }}} ->
  ctx_rel Γ ρ ρ' -> eval_exp A ρ a -> per_univ_elem i a a' Ra ->
  forall x1 x2 y1 y2 z1 z2, Ra x1 x2 -> Ra y1 y2 -> per_eq Ra x1 y1 z1 z2 ->
     exists b1 b2 Rb, eval_exp B (extend_env (extend_env (extend_env ρ x1) y1) z1) b1 /\
                 eval_exp B' (extend_env (extend_env (extend_env ρ' x2) y2) z2) b2 /\ per_univ_elem j b1 b2 Rb.
Proof.
  intros * HA HB Hρ Ha HRa * Hx Hy Hz.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a0&a0'&RA&Ha0&Ha0'&HRA).
  cp_same Ha Ha0.
  assert (Hc : forall u v, Ra u v -> RA u v) by (intros u v Huv; eapply cp_ld; [exact HRa | exact HRA | exact Huv]).
  eapply valid_exp_eq_typ_inv; [exact HB|].
  eapply cp_ctx_rel_B; eauto. eapply cp_per_eq_resp; eauto.
Qed.

Lemma valid_exp_eq_eqrec_sub : forall Γ σ Δ A M1 M2 B BR N i j,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} ->
    valid_exp_eq Δ M1 M1 A -> valid_exp_eq Δ M2 M2 A ->
    valid_exp_eq {{{ Δ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B {{{ Type@j }}} ->
    valid_exp_eq {{{ Δ, A }}} BR BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    valid_exp_eq Δ N N {{{ Eq A M1 M2 }}} ->
    valid_exp_eq Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ] }}}
      {{{ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end }}}
      {{{ B[σ,,M1[σ],,M2[σ],,N[σ]] }}}.
Proof.
  intros * Hσ HA HM1 HM2 HB HBR HN.
  destruct (cp_sub_ctx _ _ _ _ Hσ) as [HΓ HΔ].
  eapply cp_intro with (i := j); auto.
  intros ρ ρ' Hρ.
  destruct (cp_sub_elim _ _ _ _ Hσ _ _ Hρ) as (ρσ&ρσ'&Hs&Hs'&Hρσ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρσ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM1 _ _ Hρσ) as (k1&a1&a1'&Ra1&m1&m1'&Ha1&Ha1'&HRa1&Hm1&Hm1'&Hmm1).
  cp_same Ha Ha1.
  destruct (cp_elim _ _ _ _ HM2 _ _ Hρσ) as (k2&a2&a2'&Ra2&m2&m2'&Ha2&Ha2'&HRa2&Hm2&Hm2'&Hmm2).
  cp_same Ha Ha2.
  destruct (cp_elim _ _ _ _ HN _ _ Hρσ) as (k3&e&e'&RE&n&n'&He&He'&HRE&Hn&Hn'&Hnn).
  destruct (cp_eval_eq_inv _ _ _ _ _ He) as (a3&m13&m23&Ha3&Hm13&Hm23&->).
  cp_same Ha Ha3. cp_same Hm1 Hm13. cp_same Hm2 Hm23.
  destruct (cp_eval_eq_inv _ _ _ _ _ He') as (a4&m14&m24&Ha4&Hm14&Hm24&->).
  destruct (cp_eq_inv _ _ _ _ _ _ _ _ HRE) as (Ra5&HRa5&_&_&HRE5).
  assert (Hc : forall u v, Ra5 u v -> Ra u v) by (intros u v Huv; eapply cp_ld; [exact HRa5 | exact HRa | exact Huv]).
  assert (Hnn' : per_eq Ra m1 m2 n n') by (eapply cp_per_eq_resp; [exact Hc | apply HRE5; exact Hnn]).
  destruct (cp_eqrec_core i j a a' Ra m1 m2 m1' m2' n n' ρσ ρ' B {{{ B[q (q (q σ))] }}} BR {{{ BR[q σ] }}} HRa)
    as (r1&r2&b1&b2&Rb&Hr1&Hr2&Hb1&Hb2&HRb&Hrr); auto.
  - eapply cp_ld; [exact HRa1 | exact HRa | exact Hmm1].
  - eapply cp_ld; [exact HRa2 | exact HRa | exact Hmm2].
  - intros * Hx Hy Hz.
    destruct (cp_eqrec_B _ _ _ _ _ _ _ _ _ _ _ HA HB Hρσ Ha HRa _ _ _ _ _ _ Hx Hy Hz) as (b1&b2&Rb&?&?&?).
    exists b1, b2, Rb; repeat split; auto.
    eapply eval_exp_sub; [| eauto]. repeat apply cp_eval_q. auto.
  - intros x1 x2 Hx.
    assert (Hρx : ctx_rel (A :: Δ) (extend_env ρσ x1) (extend_env ρσ' x2)) by exact (cp_ctx_rel_ext _ _ _ _ _ _ _ _ _ _ _ HA Hρσ Ha HRa Hx).
    destruct (cp_elim _ _ _ _ HBR _ _ Hρx) as (k&bb&bb'&Rbb&r1&r2&Hbb&Hbb'&HRbb&Hr1&Hr2&Hrr).
    exists r1, r2, bb, k, bb', Rbb; repeat split; auto.
    + eapply cp_eval_sub_q; eauto.
    + eapply cp_eval_bbr_inv; eauto.
  - cp_same Ha' Ha4. cp_same Hm1' Hm14. cp_same Hm2' Hm24.
    apply (cp_eval_sub_q_inv _ _ _ _ _ _ (cp_eval_q _ _ _ _ (cp_eval_q _ _ _ _ Hs'))) in Hb2.
    exists b1, b2, Rb, r1, r2; repeat split; auto.
    + eapply eval_exp_sub; [eapply cp_eval_ext3; [eauto | eapply eval_exp_sub; eauto ..] | eauto].
    + eapply eval_exp_sub; [eapply cp_eval_ext3; [eauto | eapply eval_exp_sub; eauto ..] | eauto].
    + eapply eval_exp_sub; eauto. econstructor; eauto.
    + econstructor; eauto; eapply eval_exp_sub; eauto.
Qed.

Lemma valid_exp_eq_eq_cong : forall Γ A A' M M' N N' i,
    valid_exp_eq Γ A A' {{{ Type@i }}} -> valid_exp_eq Γ M M' A -> valid_exp_eq Γ N N' A ->
    valid_exp_eq Γ {{{ Eq A M N }}} {{{ Eq A' M' N' }}} {{{ Type@i }}}.
Proof.
  intros * HA HM HN.
  apply valid_exp_eq_typ_intro; [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k'&a1&a1'&Ra1&n&n'&Ha1&Ha1'&HRa1&Hn&Hn'&Hnn).
  cp_same Ha Ha1.
  exists (d_eq a m n), (d_eq a' m' n'), (per_eq Ra m n); repeat split.
  - econstructor; eauto.
  - econstructor; eauto.
  - apply cp_per_eq; auto; [eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm] | eapply cp_ld; [exact HRa1 | exact HRa | exact Hnn]].
Qed.

Lemma valid_exp_eq_refl_cong : forall Γ A A' M M' i,
    valid_exp_eq Γ A A' {{{ Type@i }}} -> valid_exp_eq Γ M M' A ->
    valid_exp_eq Γ {{{ refl A M }}} {{{ refl A' M' }}} {{{ Eq A M M }}}.
Proof.
  intros * HA HM.
  eapply cp_intro with (i := i); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ (valid_exp_eq_refl_l _ _ _ _ HA) _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0.
  destruct (cp_elim _ _ _ _ (valid_exp_eq_refl_l _ _ _ _ HM) _ _ Hρ)
    as (k1&a1&a1'&Ra1&m1&m1'&Ha1&Ha1'&HRa1&Hm1&Hm1'&Hmm1).
  cp_same Ha Ha1. cp_same Hm Hm1.
  assert (Hmm' : Ra m m') by (eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm]).
  assert (Hmm1' : Ra m m1') by (eapply cp_ld; eauto).
  exists (d_eq a m m), (d_eq a' m1' m1'), (per_eq Ra m m), (d_refl m), (d_refl m'); repeat split.
  - econstructor; eauto.
  - econstructor; eauto.
  - apply cp_per_eq; auto.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; auto; eapply per_elem_refl_l; eauto.
Qed.

Lemma valid_exp_eq_eqrec_cong : forall Γ A A' M1 M1' M2 M2' B B' BR BR' N N' i j,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ M1 M1 A -> valid_exp_eq Γ M2 M2 A ->
    valid_exp_eq Γ A A' {{{ Type@i }}} -> valid_exp_eq Γ M1 M1' A -> valid_exp_eq Γ M2 M2' A ->
    valid_exp_eq {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B' {{{ Type@j }}} ->
    valid_exp_eq {{{ Γ, A }}} BR BR' {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    valid_exp_eq Γ N N' {{{ Eq A M1 M2 }}} ->
    valid_exp_eq Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}}
      {{{ eqrec N' as Eq A' M1' M2' return B' | refl -> BR' end }}}
      {{{ B[Id,,M1,,M2,,N] }}}.
Proof.
  intros * HA HM1 HM2 HAA' HM1' HM2' HB HBR HN.
  eapply cp_intro with (i := j); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM1' _ _ Hρ) as (k1&a1&a1'&Ra1&m1&m1'&Ha1&Ha1'&HRa1&Hm1&Hm1'&Hmm1).
  cp_same Ha Ha1.
  destruct (cp_elim _ _ _ _ HM2' _ _ Hρ) as (k2&a2&a2'&Ra2&m2&m2'&Ha2&Ha2'&HRa2&Hm2&Hm2'&Hmm2).
  cp_same Ha Ha2.
  destruct (cp_elim _ _ _ _ HN _ _ Hρ) as (k3&e&e'&RE&n&n'&He&He'&HRE&Hn&Hn'&Hnn).
  destruct (cp_eval_eq_inv _ _ _ _ _ He) as (a3&m13&m23&Ha3&Hm13&Hm23&->).
  cp_same Ha Ha3. cp_same Hm1 Hm13. cp_same Hm2 Hm23.
  destruct (cp_eval_eq_inv _ _ _ _ _ He') as (a4&m14&m24&Ha4&Hm14&Hm24&->).
  destruct (cp_eq_inv _ _ _ _ _ _ _ _ HRE) as (Ra5&HRa5&Hm15&Hm25&HRE5).
  assert (Hc : forall u v, Ra5 u v -> Ra u v) by (intros u v Huv; eapply cp_ld; [exact HRa5 | exact HRa | exact Huv]).
  assert (Hnn' : per_eq Ra m1 m2 n n') by (eapply cp_per_eq_resp; [exact Hc | apply HRE5; exact Hnn]).
  destruct (cp_eqrec_core i j a a' Ra m1 m2 m1' m2' n n' ρ ρ' B B' BR BR' HRa)
    as (r1&r2&b1&b2&Rb&Hr1&Hr2&Hb1&Hb2&HRb&Hrr); auto.
  - eapply cp_ld; [exact HRa1 | exact HRa | exact Hmm1].
  - eapply cp_ld; [exact HRa2 | exact HRa | exact Hmm2].
  - intros * Hx Hy Hz.
    eapply cp_eqrec_B; eauto.
  - intros x1 x2 Hx.
    assert (Hρx : ctx_rel (A :: Γ) (extend_env ρ x1) (extend_env ρ' x2)) by exact (cp_ctx_rel_ext _ _ _ _ _ _ _ _ _ _ _ HA Hρ Ha HRa Hx).
    destruct (cp_elim _ _ _ _ HBR _ _ Hρx) as (k&bb&bb'&Rbb&r1&r2&Hbb&Hbb'&HRbb&Hr1&Hr2&Hrr).
    exists r1, r2, bb, k, bb', Rbb; repeat split; auto.
    eapply cp_eval_bbr_inv; eauto.
  - (* the type at ρ' is computed with the unprimed components *)
    destruct (cp_elim _ _ _ _ (valid_exp_eq_refl_l _ _ _ _ HN) _ _ Hρ)
      as (k4&e2&e2'&RE2&n2&n3&He2&He2'&HRE2&Hn2&Hn3&Hnn3).
    cp_same Hn Hn2. cp_same He He2. cp_same He' He2'.
    destruct (cp_eq_inv _ _ _ _ _ _ _ _ HRE2) as (Ra6&HRa6&_&_&HRE6).
    assert (Hnn3' : per_eq Ra m1 m2 n n3).
    { eapply cp_per_eq_resp; [intros u v Huv; eapply cp_ld; [exact HRa6 | exact HRa | exact Huv]
                             | apply HRE6; exact Hnn3]. }
    destruct (cp_eqrec_B _ _ _ _ _ _ _ _ _ _ _ HA (valid_exp_eq_refl_l _ _ _ _ HB) Hρ Ha HRa m1 m14 m2 m24 n n3
                (Hc _ _ Hm15) (Hc _ _ Hm25) Hnn3')
      as (b3&b4&R3&Hb3&Hb4&HR3).
    cp_same Hb1 Hb3.
    exists b1, b4, R3, r1, r2; repeat split; auto.
    + eapply eval_exp_sub; [eapply cp_eval_ext3; [constructor | eauto ..] | eauto].
    + eapply eval_exp_sub; [eapply cp_eval_ext3; [constructor | eauto ..] | eauto].
    + econstructor; eauto.
    + econstructor; eauto.
    + eapply cp_ld; [exact HRb | exact HR3 | exact Hrr].
Qed.

Lemma valid_exp_eq_eqrec_beta : forall Γ A M B BR i j,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ M M A ->
    valid_exp_eq {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B B {{{ Type@j }}} ->
    valid_exp_eq {{{ Γ, A }}} BR BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    valid_exp_eq Γ {{{ eqrec refl A M as Eq A M M return B | refl -> BR end }}} {{{ BR[Id,,M] }}}
      {{{ B[Id,,M,,M,,refl A M] }}}.
Proof.
  intros * HA HM HB HBR.
  eapply cp_intro with (i := j); [eapply cp_ctx; eauto|].
  intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ Hρ) as (a&a'&Ra&Ha&Ha'&HRa).
  destruct (cp_elim _ _ _ _ HM _ _ Hρ) as (k&a0&a0'&Ra0&m&m'&Ha0&Ha0'&HRa0&Hm&Hm'&Hmm).
  cp_same Ha Ha0.
  assert (Hmm' : Ra m m') by (eapply cp_ld; [exact HRa0 | exact HRa | exact Hmm]).
  assert (Hρm : ctx_rel (A :: Γ) (extend_env ρ m) (extend_env ρ' m')) by (eapply cp_ctx_rel_ext; eauto).
  destruct (cp_elim _ _ _ _ HBR _ _ Hρm) as (k'&bb&bb'&Rbb&r&r'&Hbb&Hbb'&HRbb&Hr&Hr'&Hrr).
  apply cp_eval_bbr_inv in Hbb. apply cp_eval_bbr_inv in Hbb'.
  assert (Hq : per_eq Ra m m (d_refl m) (d_refl m')) by (constructor; eauto; eapply per_elem_refl_l; eauto).
  destruct (cp_eqrec_B _ _ _ _ _ _ _ _ _ _ _ HA HB Hρ Ha HRa _ _ _ _ _ _ Hmm' Hmm' Hq) as (b1&b2&Rb&Hb1&Hb2&HRb).
  cp_same Hbb Hb1. cp_same Hbb' Hb2.
  exists bb, bb', Rb, r, r'; repeat split.
  - eapply eval_exp_sub; [eapply cp_eval_ext3; [constructor | eauto | eauto | econstructor; eauto] | eauto].
  - eapply eval_exp_sub; [eapply cp_eval_ext3; [constructor | eauto | eauto | econstructor; eauto] | eauto].
  - auto.
  - econstructor; [eauto | eauto | eauto | econstructor; eauto | constructor; eauto].
  - eapply eval_exp_sub; [eapply cp_eval_id_ext; eauto | eauto].
  - eapply cp_ld; [exact HRbb | exact HRb | exact Hrr].
Qed.

End ComplPi.
Export ComplPi.

(* ===== Compl.v ===== *)

Module Compl.

(** * Helpers *)

#[local] Hint Constructors eval_exp eval_sub eval_natrec per_nat : cpl_db.

Ltac cpl_det :=
  repeat match goal with
  | H1 : eval_exp ?M ?ρ ?a, H2 : eval_exp ?M ?ρ ?b |- _ =>
      assert (a = b) by (eapply eval_exp_det; eassumption); subst b; clear H2
  | H1 : eval_sub ?M ?ρ ?a, H2 : eval_sub ?M ?ρ ?b |- _ =>
      assert (a = b) by (eapply eval_sub_det; eassumption); subst b; clear H2
  end.

Definition cpl_el (a x y : domain) : Prop := forall j b R, per_univ_elem j a b R -> R x y.

Lemma cpl_el_intro : forall j a b R x y, per_univ_elem j a b R -> R x y -> cpl_el a x y.
Proof.
  intros j a b R x y H Hr j' b' R' H'.
  apply (per_univ_elem_left_det _ _ _ _ _ _ _ H H'); auto.
Qed.

Lemma cpl_pue_nat : forall i, per_univ_elem i d_nat d_nat per_nat.
Proof. intros. constructor. intros x y; tauto. Qed.

Lemma cpl_nat_inv : forall k b R, per_univ_elem k d_nat b R -> b = d_nat /\ rel_iff R per_nat.
Proof. intros k b R H. unfold per_univ_elem in H. inversion H; subst; auto. Qed.

Lemma cpl_valid_nat_intro : forall Γ M M', ctx_valid Γ ->
    (forall ρ ρ', ctx_rel Γ ρ ρ' -> exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ per_nat m m') ->
    valid_exp_eq Γ M M' a_nat.
Proof.
  intros Γ M M' Hv H. split; auto. exists 0. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (m & m' & ? & ? & ?).
  exists d_nat, d_nat, per_nat, m, m'. repeat split; auto with cpl_db.
  apply cpl_pue_nat.
Qed.

Lemma cpl_valid_nat_inv : forall Γ M M', valid_exp_eq Γ M M' a_nat ->
    forall ρ ρ', ctx_rel Γ ρ ρ' -> exists m m', eval_exp M ρ m /\ eval_exp M' ρ' m' /\ per_nat m m'.
Proof.
  intros Γ M M' HH ρ ρ' Hρ.
  destruct (valid_exp_eq_inv _ _ _ _ HH _ _ Hρ) as (i & a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  inversion Ha; subst. apply cpl_nat_inv in HR as [_ HR]. apply HR in Hr. eauto.
Qed.

Lemma cpl_exp_eq_by_eval : forall Γ M M' A, valid_exp_eq Γ M M A ->
    (forall ρ ρ' m, ctx_rel Γ ρ ρ' -> eval_exp M ρ m -> eval_exp M' ρ m) ->
    valid_exp_eq Γ M M' A.
Proof.
  intros Γ M M' A [Hv [i H]] HM. split; auto. exists i. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  exists a, a', R, m, m'. repeat split; auto.
  eapply HM; eauto using ctx_rel_refl_r.
Qed.

Lemma cpl_sub_eq_by_eval : forall Γ σ σ' Δ, valid_sub_eq Γ σ σ Δ ->
    (forall ρ ρ' ρ1, ctx_rel Γ ρ ρ' -> eval_sub σ ρ ρ1 -> eval_sub σ' ρ ρ1) ->
    valid_sub_eq Γ σ σ' Δ.
Proof.
  intros Γ σ σ' Δ (Hv & Hv' & H) Hs. repeat split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ2 & H1 & H2 & H12).
  exists ρ1, ρ2. repeat split; auto.
  eapply Hs; eauto using ctx_rel_refl_r.
Qed.

Lemma cpl_ev_q : forall σ ρ ρσ c, eval_sub σ ρ ρσ ->
    eval_sub {{{ q σ }}} (extend_env ρ c) (extend_env ρσ c).
Proof.
  intros. simpl. econstructor.
  - econstructor; [constructor | exact H].
  - change c with (extend_env ρ c 0) at 2. constructor.
Qed.

Lemma cpl_ev_id_ext : forall A M ρ m a, eval_exp M ρ m -> eval_exp A (extend_env ρ m) a ->
    eval_exp {{{ A[Id,,M] }}} ρ a.
Proof. intros. eauto with cpl_db. Qed.

Lemma cpl_ev_wkwk_succ : forall A ρ b r a, eval_exp A (extend_env ρ (d_succ b)) a ->
    eval_exp {{{ A[Wk∘Wk,,succ #1] }}} (extend_env (extend_env ρ b) r) a.
Proof.
  intros. econstructor; [|exact H].
  econstructor.
  - econstructor; constructor.
  - constructor. change b with (extend_env (extend_env ρ b) r 1) at 2. constructor.
Qed.

(** * Universe, ℕ *)

Lemma cpl_valid_typ : forall Γ i, ctx_valid Γ -> valid_exp_eq Γ {{{ Type@i }}} {{{ Type@i }}} {{{ Type@(S i) }}}.
Proof.
  intros. apply valid_exp_eq_typ_intro; auto. intros.
  exists (d_univ i), (d_univ i), (per_univ i). split; [constructor|]. split; [constructor|].
  apply per_univ_elem_univ; auto.
Qed.

Lemma cpl_valid_nat : forall Γ, ctx_valid Γ -> valid_exp_eq Γ a_nat a_nat {{{ Type@0 }}}.
Proof.
  intros. apply valid_exp_eq_typ_intro; auto. intros.
  exists d_nat, d_nat, per_nat. split; [constructor|]. split; [constructor|]. apply cpl_pue_nat.
Qed.

Lemma cpl_valid_zero : forall Γ, ctx_valid Γ -> valid_exp_eq Γ a_zero a_zero a_nat.
Proof. intros. apply cpl_valid_nat_intro; eauto with cpl_db. Qed.

Lemma cpl_valid_succ_cong : forall Γ M M', valid_exp_eq Γ M M' a_nat ->
    valid_exp_eq Γ {{{ succ M }}} {{{ succ M' }}} a_nat.
Proof.
  intros. apply cpl_valid_nat_intro; [apply H|]. intros.
  destruct (cpl_valid_nat_inv _ _ _ H _ _ H0) as (m & m' & ? & ? & ?).
  exists (d_succ m), (d_succ m'). repeat split; auto with cpl_db.
Qed.

(** * Variables *)

Lemma cpl_lookup : forall Γ x A, {{ #x : A ∈ Γ }} -> forall ρ ρ', ctx_rel Γ ρ ρ' ->
    exists i a a' R, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\ R (ρ x) (ρ' x).
Proof.
  induction 1; intros ρ ρ' Hρ; simpl in Hρ.
  - destruct Hρ as [_ (i & a & a' & R & Ha & Ha' & HR & Hr)].
    exists i, a, a', R. repeat split; eauto with cpl_db.
  - destruct Hρ as [Ht _].
    destruct (IHctx_lookup _ _ Ht) as (i & a & a' & R & Ha & Ha' & HR & Hr).
    exists i, a, a', R. repeat split; eauto with cpl_db.
Qed.

Lemma cpl_lookup_valid : forall Γ x A, {{ #x : A ∈ Γ }} -> ctx_valid Γ ->
    exists i, forall ρ ρ', ctx_rel Γ ρ ρ' ->
      exists a a' R, eval_exp A ρ a /\ eval_exp A ρ' a' /\ per_univ_elem i a a' R /\ R (ρ x) (ρ' x).
Proof.
  induction 1; intros Hv; simpl in Hv.
  - destruct Hv as [_ [i HA]]. exists i. intros ρ ρ' Hρ. simpl in Hρ.
    destruct Hρ as [Ht (k & a & a' & R & Ha & Ha' & HR & Hr)].
    destruct (HA _ _ Ht) as (b & b' & R' & Hb & Hb' & HR'). cpl_det.
    exists a, a', R'. split; [eauto with cpl_db|]. split; [eauto with cpl_db|]. split; [auto|].
    apply (per_univ_elem_left_det _ _ _ _ _ _ _ HR HR'); auto.
  - destruct Hv as [Hv _]. destruct (IHctx_lookup Hv) as [i HA]. exists i.
    intros ρ ρ' Hρ. simpl in Hρ. destruct Hρ as [Ht _].
    destruct (HA _ _ Ht) as (a & a' & R & Ha & Ha' & HR & Hr).
    exists a, a', R. split; [eauto with cpl_db|]. split; [eauto with cpl_db|]. split; auto.
Qed.

Lemma cpl_valid_var : forall Γ x A, ctx_valid Γ -> {{ #x : A ∈ Γ }} -> valid_exp_eq Γ {{{ #x }}} {{{ #x }}} A.
Proof.
  intros. split; auto. destruct (cpl_lookup_valid _ _ _ H0 H) as [i HA]. exists i. intros.
  destruct (HA _ _ H1) as (a & a' & R & ?&?&?&?).
  exists a, a', R, (ρ x), (ρ' x). repeat split; auto with cpl_db.
Qed.

(** * Substitutions *)

Lemma cpl_valid_sub_id : forall Γ, ctx_valid Γ -> valid_sub_eq Γ a_id a_id Γ.
Proof. intros. repeat split; auto. intros. exists ρ, ρ'. repeat split; auto with cpl_db. Qed.

Lemma cpl_valid_sub_weaken : forall Γ A, ctx_valid (A :: Γ) -> valid_sub_eq (A :: Γ) a_weaken a_weaken Γ.
Proof.
  intros. split; [exact H|]. split; [apply H|]. intros. exists (drop_env ρ), (drop_env ρ').
  split; [constructor|]. split; [constructor|]. apply H0.
Qed.

Lemma cpl_valid_sub_compose : forall Γ1 Γ2 Γ3 τ τ' σ σ', valid_sub_eq Γ1 τ τ' Γ2 -> valid_sub_eq Γ2 σ σ' Γ3 ->
    valid_sub_eq Γ1 {{{ σ∘τ }}} {{{ σ'∘τ' }}} Γ3.
Proof.
  intros Γ1 Γ2 Γ3 τ τ' σ σ' (? & ? & H1) (? & ? & H2). repeat split; auto. intros ρ ρ' Hρ.
  destruct (H1 _ _ Hρ) as (ρ1 & ρ2 & ? & ? & H12).
  destruct (H2 _ _ H12) as (ρ3 & ρ4 & ? & ? & H34).
  exists ρ3, ρ4. repeat split; eauto with cpl_db.
Qed.

Lemma cpl_valid_sub_extend : forall Γ Δ σ σ' A M M' i, valid_sub_eq Γ σ σ' Δ -> valid_exp_eq Δ A A {{{ Type@i }}} ->
    valid_exp_eq Γ M M' {{{ A[σ] }}} -> valid_sub_eq Γ {{{ σ,,M }}} {{{ σ',,M' }}} (A :: Δ).
Proof.
  intros Γ Δ σ σ' A M M' i (Hv & Hv' & Hs) HA HM0. pose proof (valid_exp_eq_inv _ _ _ _ HM0) as HM. split; [auto|]. split.
  - eapply ctx_valid_extend; eauto.
  - intros ρ ρ' Hρ.
    destruct (Hs _ _ Hρ) as (ρ1 & ρ2 & ? & ? & H12).
    destruct (HM _ _ Hρ) as (k & a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
    destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ H12) as (b & b' & R' & Hb & Hb' & HR').
    inversion Ha; subst. cpl_det.
    exists (extend_env ρ1 m), (extend_env ρ2 m'). split; [eauto with cpl_db|]. split; [eauto with cpl_db|].
    eapply ctx_rel_extend; eauto.
    apply (per_univ_elem_left_det _ _ _ _ _ _ _ HR HR'); auto.
Qed.

Lemma cpl_valid_sub_subtyp : forall Γ Δ Δ' σ σ', valid_sub_eq Γ σ σ' Δ -> ctx_valid Δ' -> valid_ctx_sub Δ Δ' ->
    valid_sub_eq Γ σ σ' Δ'.
Proof.
  intros Γ Δ Δ' σ σ' (? & ? & H) ? (? & ? & Hs). repeat split; auto. intros ρ ρ' Hρ.
  destruct (H _ _ Hρ) as (ρ1 & ρ2 & ? & ? & ?). eauto 6.
Qed.

Lemma cpl_valid_exp_sub_cong : forall Γ Δ σ σ' M M' A, valid_exp_eq Δ M M' A -> valid_sub_eq Γ σ σ' Δ ->
    valid_exp_eq Γ {{{ M[σ] }}} {{{ M'[σ'] }}} {{{ A[σ] }}}.
Proof.
  intros Γ Δ σ σ' M M' A [_ [k0 HM]] Hs.
  pose proof (valid_sub_eq_refl_l _ _ _ _ Hs) as (_ & _ & Hs').
  destruct Hs as (Hv & Hv' & Hs). split; auto. exists k0. intros ρ ρ' Hρ.
  destruct (Hs _ _ Hρ) as (ρ1 & ρ2 & ? & ? & H12).
  destruct (Hs' _ _ Hρ) as (ρ3 & ρ4 & ? & ? & H34). cpl_det.
  destruct (HM _ _ H12) as (a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  destruct (HM _ _ H34) as (b & b' & R' & n & n' & Hb & Hb' & HR' & Hn & Hn' & Hr'). cpl_det.
  exists a, b', R', m, m'. repeat split; eauto with cpl_db.
  apply (per_univ_elem_left_det _ _ _ _ _ _ _ HR HR'); auto.
Qed.

(** * Context subtyping and subtyping *)


Lemma cpl_pi_inv : forall i a ρ B b R, per_univ_elem i (d_pi a ρ B) b R ->
    exists a' ρ' B' Rin (Rout : domain -> domain -> relation domain), b = d_pi a' ρ' B' /\ per_univ_elem i a a' Rin /\
      (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' ->
                      per_univ_elem i b0 b0' (Rout c c')).
Proof.
  intros. unfold per_univ_elem in H. inversion H; subst.
  do 5 eexists. split; [reflexivity|]. split; eauto.
Qed.

Lemma cpl_sigma_inv : forall i a ρ B b R, per_univ_elem i (d_sigma a ρ B) b R ->
    exists a' ρ' B' Rin (Rout : domain -> domain -> relation domain), b = d_sigma a' ρ' B' /\ per_univ_elem i a a' Rin /\
      (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' ->
                      per_univ_elem i b0 b0' (Rout c c')).
Proof.
  intros. unfold per_univ_elem in H. inversion H; subst.
  do 5 eexists. split; [reflexivity|]. split; eauto.
Qed.

Lemma cpl_per_subtyp_lower : forall k a b, per_subtyp k a b ->
    forall i R R', per_univ_elem i a a R -> per_univ_elem i b b R' -> per_subtyp i a b.
Proof.
  induction 1 as [ | | | k a ρ B a' ρ' B' Rin R R' Hd Hc IHc HΠ HΠ' | k a ρ B a' ρ' B' Rin R R' Hd Hc IHc HΠ HΠ' | k a m1 m2 a' m1' m2' R HR ];
    intros i0 R0 R0' Ha Hb.
  - constructor; auto.
  - constructor.
  - apply cb_univ_inv in Hb as (_ & ? & _). constructor; lia.
  - destruct (cpl_pi_inv _ _ _ _ _ _ Ha) as (? & ? & ? & Ra & Routa & Heq & Hda & Hca).
    injection Heq as <- <- <-.
    destruct (cpl_pi_inv _ _ _ _ _ _ Hb) as (? & ? & ? & Rb & Routb & Heq' & Hdb & Hcb).
    injection Heq' as <- <- <-.
    apply (per_subtyp_pi i0 a ρ B a' ρ' B' Ra R0 R0'); auto.
    + eapply per_univ_elem_trans; [exact Hda | exact Hd].
    + intros c c' b b' Hcc Hb1 Hb2.
      assert (Rin c c') by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hda Hd); auto).
      apply (IHc c c' b b' H Hb1 Hb2 i0 (Routa c c) (Routb c' c')).
      * apply Hca; auto. eapply per_elem_refl_l; eauto.
      * apply Hcb; auto. apply (per_univ_elem_right_det _ _ _ _ _ _ _ Hd Hdb).
        eapply per_elem_refl_r; eauto.
  - destruct (cpl_sigma_inv _ _ _ _ _ _ Ha) as (? & ? & ? & Ra & Routa & Heq & Hda & Hca).
    injection Heq as <- <- <-.
    destruct (cpl_sigma_inv _ _ _ _ _ _ Hb) as (? & ? & ? & Rb & Routb & Heq' & Hdb & Hcb).
    injection Heq' as <- <- <-.
    apply (per_subtyp_sigma i0 a ρ B a' ρ' B' Ra R0 R0'); auto.
    + eapply per_univ_elem_trans; [exact Hda | exact Hd].
    + intros c c' b b' Hcc Hb1 Hb2.
      assert (Rin c c') by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hda Hd); auto).
      apply (IHc c c' b b' H Hb1 Hb2 i0 (Routa c c) (Routb c' c')).
      * apply Hca; auto. eapply per_elem_refl_l; eauto.
      * apply Hcb; auto. apply (per_univ_elem_right_det _ _ _ _ _ _ _ Hd Hdb).
        eapply per_elem_refl_r; eauto.
  - apply (per_subtyp_eq i0 a m1 m2 a' m1' m2' R0).
    eapply per_univ_elem_trans; eauto.
Qed.

Lemma cpl_subsume : forall Γ M M' A A' i, valid_exp_eq Γ M M' A -> valid_exp_eq Γ A' A' {{{ Type@i }}} ->
    valid_subtyp Γ A A' -> valid_exp_eq Γ M M' A'.
Proof.
  intros Γ M M' A A' i HM0 HA' [_ Hs]. pose proof (valid_exp_eq_inv _ _ _ _ HM0) as HM.
  split; [apply HM0|]. exists i. intros ρ ρ' Hρ.
  destruct (HM _ _ Hρ) as (k & a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr).
  destruct (Hs _ _ (ctx_rel_refl_l _ _ _ Hρ)) as (k' & a0 & b & Ha0 & Hb & Hsub).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ Hρ) as (b0 & b' & R' & Hb0 & Hb' & HR'). cpl_det.
  exists b, b', R', m, m'. repeat split; auto.
  eapply per_subtyp_elem; eauto.
Qed.

Lemma cpl_ctx_sub_extend : forall Γ Δ A A' i, valid_ctx_sub Γ Δ -> valid_exp_eq Γ A A {{{ Type@i }}} ->
    valid_exp_eq Δ A' A' {{{ Type@i }}} -> valid_subtyp Γ A A' -> valid_ctx_sub (A :: Γ) (A' :: Δ).
Proof.
  intros Γ Δ A A' i (HvΓ & HvΔ & Hin) HA HA' [_ Hs].
  split; [eapply ctx_valid_extend; eauto|]. split; [eapply ctx_valid_extend; eauto|].
  intros ρ ρ' [Ht (k & a & a' & R & Ha & Ha' & HR & Hr)].
  split; [auto|].
  destruct (Hs _ _ Ht) as (k' & a0 & b' & Ha0 & Hb' & Hsub).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ (Hin _ _ Ht)) as (b & b0' & R' & Hb & Hb0' & HR'). cpl_det.
  exists i, b, b', R'. repeat split; auto.
  eapply per_subtyp_elem; [exact Hsub | exact HR | eapply per_univ_elem_sym; exact HR' | auto ].
Qed.

Lemma cpl_subtyp_refl : forall Γ M M' i, valid_exp_eq Γ M' M' {{{ Type@i }}} -> valid_exp_eq Γ M M' {{{ Type@i }}} ->
    valid_subtyp Γ M M'.
Proof.
  intros. split; [apply H|]. intros.
  destruct (valid_exp_eq_typ_inv _ _ _ _ H0 _ _ H1) as (a & a' & R & ? & ? & ?).
  exists i, a, a'. repeat split; auto. eapply per_subtyp_refl; eauto.
Qed.

Lemma cpl_subtyp_trans : forall Γ M M' M'', valid_subtyp Γ M M' -> valid_subtyp Γ M' M'' -> valid_subtyp Γ M M''.
Proof.
  intros Γ M M' M'' [Hv H1] [_ H2]. split; auto. intros ρ ρ' Hρ.
  destruct (H1 _ _ Hρ) as (i & a & b & Ha & Hb & Hab).
  destruct (H2 _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (j & b0 & c & Hb0 & Hc & Hbc). cpl_det.
  exists (max i j), a, c. repeat split; auto.
  eapply per_subtyp_trans; eapply per_subtyp_cumu; eauto; lia.
Qed.

Lemma cpl_subtyp_univ : forall Γ i j, ctx_valid Γ -> i < j -> valid_subtyp Γ {{{ Type@i }}} {{{ Type@j }}}.
Proof.
  intros. split; auto. intros. exists (S j), (d_univ i), (d_univ j).
  split; [constructor|]. split; [constructor|]. constructor; lia.
Qed.

Lemma cpl_typ_at : forall Γ A i ρ ρ', valid_exp_eq Γ A A {{{ Type@i }}} -> ctx_rel Γ ρ ρ' ->
    forall a, eval_exp A ρ a -> exists R, per_univ_elem i a a R.
Proof.
  intros. destruct (valid_exp_eq_typ_inv _ _ _ _ H _ _ (ctx_rel_refl_l _ _ _ H0)) as (a1 & a2 & R & ? & ? & ?).
  cpl_det. exists R. eapply per_univ_elem_refl_l; eauto.
Qed.

Lemma cpl_subtyp_pi : forall Γ A A' B B' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A' A' {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) B B {{{ Type@i }}} -> valid_exp_eq (A' :: Γ) B' B' {{{ Type@i }}} ->
    valid_subtyp (A' :: Γ) B B' -> valid_subtyp Γ {{{ Π A B }}} {{{ Π A' B' }}}.
Proof.
  intros Γ A A' B B' i HA HA' HAA' HB HB' [_ Hs]. split; [apply HA|]. intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ Hρ) as (a & a' & Rin & Ha & Ha' & HRin).
  pose proof (valid_exp_eq_pi_cong _ _ _ _ _ _ HA HA HB) as HP.
  pose proof (valid_exp_eq_pi_cong _ _ _ _ _ _ HA' HA' HB') as HP'.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HP _ _ (ctx_rel_refl_l _ _ _ Hρ)) as (p & p0 & RP & Hp & Hp0 & HRP).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HP' _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (qq & q0 & RQ & Hq & Hq0 & HRQ).
  inversion Hp; subst. inversion Hp0; subst. inversion Hq; subst. inversion Hq0; subst. cpl_det.
  exists i, (d_pi a ρ B), (d_pi a' ρ' B'). split; [auto|]. split; [auto|].
  apply (per_subtyp_pi i a ρ B a' ρ' B' Rin RP RQ); auto.
  intros c c' b b' Hcc Hb Hb'.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ Hρ) as (e & e' & Re & He & He' & HRe). cpl_det.
  assert (Hρc : ctx_rel (A' :: Γ) (extend_env ρ c) (extend_env ρ' c')).
  { eapply ctx_rel_extend; eauto. apply (per_univ_elem_right_det _ _ _ _ _ _ _ HRin HRe); auto. }
  destruct (Hs _ _ Hρc) as (k & b1 & b1' & Hb1 & Hb1' & Hsub). cpl_det.
  destruct (cpl_typ_at _ _ _ _ _ HB (ctx_rel_refl_l _ _ _ (ctx_rel_extend _ _ _ _ _ _ _ _ c c (ctx_rel_refl_l _ _ _ Hρ) Ha Ha
     (per_univ_elem_refl_l _ _ _ _ HRin) (per_elem_refl_l _ _ _ _ _ _ HRin Hcc))) b Hb) as [Rb HRb].
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (f & f' & Rf & Hf & Hf' & HRf). cpl_det.
  assert (Hcc' : Rf c' c') by (apply (per_univ_elem_right_det _ _ _ _ _ _ _ HRin HRf); eapply per_elem_refl_r; eauto).
  destruct (cpl_typ_at _ _ _ _ _ HB' (ctx_rel_extend _ _ _ _ _ _ _ _ c' c' (ctx_rel_refl_r _ _ _ Hρ) Ha' Ha' HRf Hcc') b' Hb') as [Rb' HRb'].
  eapply cpl_per_subtyp_lower; eauto.
Qed.

Lemma cpl_subtyp_sigma : forall Γ A A' B B' i,
    valid_exp_eq Γ A A {{{ Type@i }}} -> valid_exp_eq Γ A' A' {{{ Type@i }}} -> valid_exp_eq Γ A A' {{{ Type@i }}} ->
    valid_exp_eq (A :: Γ) B B {{{ Type@i }}} -> valid_exp_eq (A' :: Γ) B' B' {{{ Type@i }}} ->
    valid_subtyp (A' :: Γ) B B' -> valid_subtyp Γ {{{ Σ A B }}} {{{ Σ A' B' }}}.
Proof.
  intros Γ A A' B B' i HA HA' HAA' HB HB' [_ Hs]. split; [apply HA|]. intros ρ ρ' Hρ.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ Hρ) as (a & a' & Rin & Ha & Ha' & HRin).
  pose proof (valid_exp_eq_sigma_cong _ _ _ _ _ _ HA HA HB) as HP.
  pose proof (valid_exp_eq_sigma_cong _ _ _ _ _ _ HA' HA' HB') as HP'.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HP _ _ (ctx_rel_refl_l _ _ _ Hρ)) as (p & p0 & RP & Hp & Hp0 & HRP).
  destruct (valid_exp_eq_typ_inv _ _ _ _ HP' _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (qq & q0 & RQ & Hq & Hq0 & HRQ).
  inversion Hp; subst. inversion Hp0; subst. inversion Hq; subst. inversion Hq0; subst. cpl_det.
  exists i, (d_sigma a ρ B), (d_sigma a' ρ' B'). split; [auto|]. split; [auto|].
  apply (per_subtyp_sigma i a ρ B a' ρ' B' Rin RP RQ); auto.
  intros c c' b b' Hcc Hb Hb'.
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ Hρ) as (e & e' & Re & He & He' & HRe). cpl_det.
  assert (Hρc : ctx_rel (A' :: Γ) (extend_env ρ c) (extend_env ρ' c')).
  { eapply ctx_rel_extend; eauto. apply (per_univ_elem_right_det _ _ _ _ _ _ _ HRin HRe); auto. }
  destruct (Hs _ _ Hρc) as (k & b1 & b1' & Hb1 & Hb1' & Hsub). cpl_det.
  destruct (cpl_typ_at _ _ _ _ _ HB (ctx_rel_refl_l _ _ _ (ctx_rel_extend _ _ _ _ _ _ _ _ c c (ctx_rel_refl_l _ _ _ Hρ) Ha Ha
     (per_univ_elem_refl_l _ _ _ _ HRin) (per_elem_refl_l _ _ _ _ _ _ HRin Hcc))) b Hb) as [Rb HRb].
  destruct (valid_exp_eq_typ_inv _ _ _ _ HA' _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (f & f' & Rf & Hf & Hf' & HRf). cpl_det.
  assert (Hcc' : Rf c' c') by (apply (per_univ_elem_right_det _ _ _ _ _ _ _ HRin HRf); eapply per_elem_refl_r; eauto).
  destruct (cpl_typ_at _ _ _ _ _ HB' (ctx_rel_extend _ _ _ _ _ _ _ _ c' c' (ctx_rel_refl_r _ _ _ Hρ) Ha' Ha' HRf Hcc') b' Hb') as [Rb' HRb'].
  eapply cpl_per_subtyp_lower; eauto.
Qed.

(** * Natural number recursion *)

Lemma cpl_per_bot_nat_var : forall s, per_nat (d_neut d_nat (d_var s)) (d_neut d_nat (d_var s)).
Proof. intros. constructor. apply per_bot_var. Qed.

Lemma cpl_natrec_sem : forall AL AR MZL MZR MSL MSR ρL ρR,
  (forall c c', per_nat c c' -> exists j a a' R, eval_exp AL (extend_env ρL c) a /\
                                     eval_exp AR (extend_env ρR c') a' /\ per_univ_elem j a a' R) ->
  (exists mz mz', eval_exp MZL ρL mz /\ eval_exp MZR ρR mz' /\
             forall a, eval_exp AL (extend_env ρL d_zero) a -> cpl_el a mz mz') ->
  (forall b b' r r', per_nat b b' -> (forall a, eval_exp AL (extend_env ρL b) a -> cpl_el a r r') ->
     exists ms ms', eval_exp MSL (extend_env (extend_env ρL b) r) ms /\
               eval_exp MSR (extend_env (extend_env ρR b') r') ms' /\
               forall a, eval_exp AL (extend_env ρL (d_succ b)) a -> cpl_el a ms ms') ->
  forall m m', per_nat m m' ->
    exists r r', eval_natrec AL MZL MSL m ρL r /\ eval_natrec AR MZR MSR m' ρR r' /\
            forall a, eval_exp AL (extend_env ρL m) a -> cpl_el a r r'.
Proof.
  intros AL AR MZL MZR MSL MSR ρL ρR HA HZ HS.
  destruct HZ as (mz & mz' & Hmz & Hmz' & Hzr).
  induction 1 as [ | m m' Hmm IH | a0 a0' v v' Hv ].
  - exists mz, mz'. repeat split; auto with cpl_db.
  - destruct IH as (r & r' & Hr & Hr' & Hrr).
    destruct (HS _ _ _ _ Hmm Hrr) as (ms & ms' & Hms & Hms' & Hmsr).
    exists ms, ms'. repeat split; eauto with cpl_db.
  - destruct (HA _ _ (per_nat_neut a0 a0' v v' Hv)) as (j & aL & aR & R & HaL & HaR & HR).
    exists (d_neut aL (d_natrec ρL AL mz MSL v)), (d_neut aR (d_natrec ρR AR mz' MSR v')).
    split; [constructor; auto|]. split; [constructor; auto|].
    intros a Ha. cpl_det.
    eapply cpl_el_intro; [exact HR|].
    apply (proj1 (proj2 (per_univ_elem_realize _ _ _ _ HR))).
    intros s.
    (* type family at the generic variable *)
    destruct (HA _ _ (cpl_per_bot_nat_var s)) as (jb & bL & bR & Rb & HbL & HbR & HRb).
    destruct (proj1 (per_univ_elem_realize _ _ _ _ HRb) (S s)) as (B' & HB'L & HB'R).
    (* zero case *)
    destruct (HA _ _ per_nat_zero) as (jz & bzL & bzR & Rz & HbzL & HbzR & HRz).
    assert (Hz : Rz mz mz') by (apply (Hzr _ HbzL _ _ _ HRz)).
    destruct (proj2 (proj2 (per_univ_elem_realize _ _ _ _ HRz)) _ _ Hz s) as (MZ & HMZL & HMZR).
    (* succ case *)
    destruct (HA _ _ (per_nat_succ _ _ (cpl_per_bot_nat_var s))) as (js & bsL & bsR & Rs & HbsL & HbsR & HRs).
    assert (Hvar : Rb (d_neut bL (d_var (S s))) (d_neut bR (d_var (S s))))
      by (apply (proj1 (proj2 (per_univ_elem_realize _ _ _ _ HRb))); apply per_bot_var).
    destruct (HS _ _ (d_neut bL (d_var (S s))) (d_neut bR (d_var (S s))) (cpl_per_bot_nat_var s))
      as (ms & ms' & Hms & Hms' & Hmsr).
    { intros a Ha. cpl_det. eapply cpl_el_intro; eauto. }
    assert (Hs : Rs ms ms') by (apply (Hmsr _ HbsL _ _ _ HRs)).
    destruct (proj2 (proj2 (per_univ_elem_realize _ _ _ _ HRs)) _ _ Hs (S (S s))) as (MS' & HMSL & HMSR).
    destruct (Hv s) as (V & HVL & HVR).
    exists (ne_natrec B' MZ MS' V). split; econstructor; eauto.
Qed.

Lemma cpl_ctx_rel_nat : forall Γ ρ ρ' c c', ctx_rel Γ ρ ρ' -> per_nat c c' ->
    ctx_rel (a_nat :: Γ) (extend_env ρ c) (extend_env ρ' c').
Proof.
  intros. eapply ctx_rel_extend; eauto with cpl_db. apply (cpl_pue_nat 0).
Qed.

Lemma cpl_natrec_cong : forall Γ A A' MZ MZ' MS MS' M M' i,
    valid_exp_eq (a_nat :: Γ) A A {{{ Type@i }}} -> valid_exp_eq (a_nat :: Γ) A A' {{{ Type@i }}} ->
    valid_exp_eq Γ MZ MZ' {{{ A[Id,,zero] }}} -> valid_exp_eq {{{ Γ, ℕ, A }}} MS MS' {{{ A[Wk∘Wk,,succ #1] }}} ->
    valid_exp_eq Γ M M' a_nat ->
    valid_exp_eq Γ {{{ rec M return A | zero -> MZ | succ -> MS end }}} {{{ rec M' return A' | zero -> MZ' | succ -> MS' end }}}
      {{{ A[Id,,M] }}}.
Proof.
  intros Γ A A' MZ MZ' MS MS' M M' i HA HAA' HMZ0 HMS0 HM.
  pose proof (valid_exp_eq_inv _ _ _ _ HMZ0) as HMZ. pose proof (valid_exp_eq_inv _ _ _ _ HMS0) as HMS.
  split; [apply HMZ0|]. exists i. intros ρ ρ' Hρ.
  destruct (cpl_valid_nat_inv _ _ _ HM _ _ Hρ) as (m & m' & Hm & Hm' & Hmm).
  edestruct (cpl_natrec_sem A A' MZ MZ' MS MS' ρ ρ') as (r & r' & Hr & Hr' & Hrr); [ | | | exact Hmm | ].
  - intros c c' Hcc. destruct (valid_exp_eq_typ_inv _ _ _ _ HAA' _ _ (cpl_ctx_rel_nat _ _ _ _ _ Hρ Hcc))
      as (a & a' & R & ? & ? & ?). eauto 7.
  - destruct (HMZ _ _ Hρ) as (k & a & a' & R & mz & mz' & Ha & Ha' & HR & Hmz & Hmz' & Hr).
    exists mz, mz'. repeat split; auto. intros a0 Ha0.
    assert (eval_exp {{{ A[Id,,zero] }}} ρ a0) by eauto with cpl_db. cpl_det.
    eapply cpl_el_intro; eauto.
  - intros b b' r r' Hbb Hrr.
    destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (cpl_ctx_rel_nat _ _ _ _ _ Hρ Hbb)) as (a & a' & R & Ha & Ha' & HR).
    assert (Hρ2 : ctx_rel {{{ Γ, ℕ, A }}} (extend_env (extend_env ρ b) r) (extend_env (extend_env ρ' b') r')).
    { eapply ctx_rel_extend; eauto using cpl_ctx_rel_nat. eapply Hrr; eauto. }
    destruct (HMS _ _ Hρ2) as (k & c & c' & R' & ms & ms' & Hc & Hc' & HR' & Hms & Hms' & Hmsr).
    exists ms, ms'. repeat split; auto. intros a0 Ha0.
    pose proof (cpl_ev_wkwk_succ _ _ _ r _ Ha0). cpl_det.
    eapply cpl_el_intro; eauto.
  - destruct (cpl_valid_nat_inv _ _ _ (valid_exp_eq_refl_l _ _ _ _ HM) _ _ Hρ) as (m1 & m0 & Hm1 & Hm0 & Hmm0).
    cpl_det.
    destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (cpl_ctx_rel_nat _ _ _ _ _ Hρ Hmm0)) as (a & a' & R & Ha & Ha' & HR).
    exists a, a', R, r, r'.
    split; [exact (cpl_ev_id_ext _ _ _ _ _ Hm Ha)|]. split; [exact (cpl_ev_id_ext _ _ _ _ _ Hm0 Ha')|].
    split; [exact HR|]. split; [eauto with cpl_db|]. split; [eauto with cpl_db|].
    eapply Hrr; eauto.
Qed.

Lemma cpl_natrec_sub : forall Γ σ Δ A MZ MS M i,
    valid_sub_eq Γ σ σ Δ -> valid_exp_eq (a_nat :: Δ) A A {{{ Type@i }}} ->
    valid_exp_eq Δ MZ MZ {{{ A[Id,,zero] }}} -> valid_exp_eq {{{ Δ, ℕ, A }}} MS MS {{{ A[Wk∘Wk,,succ #1] }}} ->
    valid_exp_eq Δ M M a_nat ->
    valid_exp_eq Γ {{{ rec M return A | zero -> MZ | succ -> MS end[σ] }}}
      {{{ rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end }}} {{{ A[σ,,M[σ]] }}}.
Proof.
  intros Γ σ Δ A MZ MS M i (Hv & _ & Hs) HA HMZ0 HMS0 HM.
  pose proof (valid_exp_eq_inv _ _ _ _ HMZ0) as HMZ. pose proof (valid_exp_eq_inv _ _ _ _ HMS0) as HMS.
  split; [auto|]. exists i. intros ρ ρ' Hρ.
  destruct (Hs _ _ Hρ) as (ρ1 & ρ2 & Hσ1 & Hσ2 & H12).
  destruct (cpl_valid_nat_inv _ _ _ HM _ _ H12) as (m & m' & Hm & Hm' & Hmm).
  edestruct (cpl_natrec_sem A {{{ A[q σ] }}} MZ {{{ MZ[σ] }}} MS {{{ MS[q (q σ)] }}} ρ1 ρ') as (r & r' & Hr & Hr' & Hrr);
    [ | | | exact Hmm | ].
  - intros c c' Hcc. destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (cpl_ctx_rel_nat _ _ _ _ _ H12 Hcc))
      as (a & a' & R & ? & ? & ?).
    exists i, a, a', R. repeat split; auto.
    econstructor; [apply cpl_ev_q; eauto | auto].
  - destruct (HMZ _ _ H12) as (k & a & a' & R & mz & mz' & Ha & Ha' & HR & Hmz & Hmz' & Hr).
    exists mz, mz'. repeat split; eauto with cpl_db. intros a0 Ha0.
    assert (eval_exp {{{ A[Id,,zero] }}} ρ1 a0) by eauto with cpl_db. cpl_det.
    eapply cpl_el_intro; eauto.
  - intros b b' r r' Hbb Hrr.
    destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (cpl_ctx_rel_nat _ _ _ _ _ H12 Hbb)) as (a & a' & R & Ha & Ha' & HR).
    assert (Hρ2 : ctx_rel {{{ Δ, ℕ, A }}} (extend_env (extend_env ρ1 b) r) (extend_env (extend_env ρ2 b') r')).
    { eapply ctx_rel_extend; eauto using cpl_ctx_rel_nat. eapply Hrr; eauto. }
    destruct (HMS _ _ Hρ2) as (k & c & c' & R' & ms & ms' & Hc & Hc' & HR' & Hms & Hms' & Hmsr).
    exists ms, ms'. split; [auto|]. split.
    + econstructor; [apply cpl_ev_q; apply cpl_ev_q; eauto | auto].
    + intros a0 Ha0.
      pose proof (cpl_ev_wkwk_succ _ _ _ r _ Ha0). cpl_det.
      eapply cpl_el_intro; eauto.
  - destruct (valid_exp_eq_typ_inv _ _ _ _ HA _ _ (cpl_ctx_rel_nat _ _ _ _ _ H12 Hmm)) as (a & a' & R & Ha & Ha' & HR).
    exists a, a', R, r, r'. repeat split; eauto with cpl_db.
    eapply Hrr; eauto.
Qed.

Lemma cpl_nat_beta_zero : forall Γ A MZ MS i,
    valid_exp_eq (a_nat :: Γ) A A {{{ Type@i }}} -> valid_exp_eq Γ MZ MZ {{{ A[Id,,zero] }}} ->
    valid_exp_eq {{{ Γ, ℕ, A }}} MS MS {{{ A[Wk∘Wk,,succ #1] }}} ->
    valid_exp_eq Γ {{{ rec zero return A | zero -> MZ | succ -> MS end }}} MZ {{{ A[Id,,zero] }}}.
Proof.
  intros. apply valid_exp_eq_sym. apply cpl_exp_eq_by_eval; auto.
  intros. eauto with cpl_db.
Qed.

Lemma cpl_nat_beta_succ : forall Γ A MZ MS M i,
    valid_exp_eq (a_nat :: Γ) A A {{{ Type@i }}} -> valid_exp_eq Γ MZ MZ {{{ A[Id,,zero] }}} ->
    valid_exp_eq {{{ Γ, ℕ, A }}} MS MS {{{ A[Wk∘Wk,,succ #1] }}} -> valid_exp_eq Γ M M a_nat ->
    valid_exp_eq Γ {{{ rec succ M return A | zero -> MZ | succ -> MS end }}}
      {{{ MS[Id,,M,,rec M return A | zero -> MZ | succ -> MS end] }}} {{{ A[Id,,succ M] }}}.
Proof.
  intros. apply cpl_exp_eq_by_eval.
  - apply cpl_natrec_cong with (i := i); auto using cpl_valid_succ_cong.
  - intros ρ ρ' m _ Hev.
    inversion Hev; subst.
    match goal with H : eval_exp (a_succ _) _ _ |- _ => inversion H; subst end.
    match goal with H : eval_natrec _ _ _ (d_succ _) _ _ |- _ => inversion H; subst end.
    eauto 7 with cpl_db.
Qed.

(** * Remaining substitution rules *)

Lemma cpl_sub_ev : forall Γ σ σ' Δ ρ ρ', valid_sub_eq Γ σ σ' Δ -> ctx_rel Γ ρ ρ' -> exists ρσ, eval_sub σ ρ ρσ.
Proof. intros Γ σ σ' Δ ρ ρ' (_ & _ & H) Hρ. destruct (H _ _ Hρ) as (? & ? & ? & ? & ?); eauto. Qed.

Lemma cpl_typ_sub : forall Γ σ Δ i, valid_sub_eq Γ σ σ Δ ->
    valid_exp_eq Γ {{{ Type@i[σ] }}} {{{ Type@i }}} {{{ Type@(S i) }}}.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval; [apply cpl_valid_typ, H|].
  intros. destruct (cpl_sub_ev _ _ _ _ _ _ H H0). inversion H1; subst. eauto with cpl_db.
Qed.

Lemma cpl_nat_sub : forall Γ σ Δ, valid_sub_eq Γ σ σ Δ ->
    valid_exp_eq Γ {{{ ℕ[σ] }}} {{{ ℕ }}} {{{ Type@0 }}}.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval; [apply cpl_valid_nat, H|].
  intros. destruct (cpl_sub_ev _ _ _ _ _ _ H H0). inversion H1; subst. eauto with cpl_db.
Qed.

Lemma cpl_zero_sub : forall Γ σ Δ, valid_sub_eq Γ σ σ Δ ->
    valid_exp_eq Γ {{{ zero[σ] }}} {{{ zero }}} {{{ ℕ }}}.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval; [apply cpl_valid_zero, H|].
  intros. destruct (cpl_sub_ev _ _ _ _ _ _ H H0). inversion H1; subst. eauto with cpl_db.
Qed.

Lemma cpl_succ_sub : forall Γ σ Δ M, valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ M M a_nat ->
    valid_exp_eq Γ {{{ (succ M)[σ] }}} {{{ succ (M[σ]) }}} {{{ ℕ }}}.
Proof.
  intros Γ σ Δ M (Hv & _ & Hs) HM. apply cpl_valid_nat_intro; auto. intros ρ ρ' Hρ.
  destruct (Hs _ _ Hρ) as (ρ1 & ρ2 & ? & ? & H12).
  destruct (cpl_valid_nat_inv _ _ _ HM _ _ H12) as (m & m' & ? & ? & ?).
  exists (d_succ m), (d_succ m'). repeat split; eauto with cpl_db.
Qed.

Lemma cpl_var_0_sub : forall Γ σ Δ A M i, valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} ->
    valid_exp_eq Γ M M {{{ A[σ] }}} -> valid_exp_eq Γ {{{ #0[σ,,M] }}} M {{{ A[σ] }}}.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval; auto.
  intros. destruct (cpl_sub_ev _ _ _ _ _ _ H H2).
  change m with (extend_env x m 0). eauto with cpl_db.
Qed.

Lemma cpl_var_S_sub : forall Γ σ Δ A M B x i, valid_sub_eq Γ σ σ Δ -> valid_exp_eq Δ A A {{{ Type@i }}} ->
    valid_exp_eq Γ M M {{{ A[σ] }}} -> {{ #x : B ∈ Δ }} ->
    valid_exp_eq Γ {{{ #(S x)[σ,,M] }}} {{{ #x[σ] }}} {{{ B[σ] }}}.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval.
  - apply cpl_valid_exp_sub_cong with (Δ := Δ); auto.
    apply cpl_valid_var; auto. apply H.
  - intros ρ ρ' m Hρ Hev. inversion Hev; subst.
    match goal with H : eval_exp (a_var _) _ _ |- _ => inversion H; subst end.
    destruct (valid_exp_eq_inv _ _ _ _ H1 _ _ Hρ) as (? & ? & ? & ? & m0 & ? & ? & ? & ? & ? & ? & ?).
    cpl_det.
    change (ρ'0 x) with (extend_env ρ'0 m0 (S x)). eauto with cpl_db.
Qed.

Lemma cpl_var_weaken : forall Γ B x A, ctx_valid (B :: Γ) -> {{ #x : A ∈ Γ }} ->
    valid_exp_eq (B :: Γ) {{{ #x[Wk] }}} {{{ #(S x) }}} {{{ A[Wk] }}}.
Proof.
  intros. apply cpl_exp_eq_by_eval.
  - apply cpl_valid_exp_sub_cong with (Δ := Γ); [apply cpl_valid_var; auto; apply H|].
    apply cpl_valid_sub_weaken; auto.
  - intros ρ ρ' m Hρ Hev. inversion Hev; subst.
    match goal with H : eval_sub a_weaken _ _ |- _ => inversion H; subst end.
    match goal with H : eval_exp (a_var _) _ _ |- _ => inversion H; subst end.
    change (drop_env ρ x) with (ρ (S x)). constructor.
Qed.

Lemma cpl_sub_id : forall Γ M A, valid_exp_eq Γ M M A -> valid_exp_eq Γ {{{ M[Id] }}} M A.
Proof.
  intros. apply valid_exp_eq_sym, cpl_exp_eq_by_eval; auto. intros. eauto with cpl_db.
Qed.

Lemma cpl_sub_compose : forall Γ τ Γ' σ Γ'' M A, valid_sub_eq Γ τ τ Γ' -> valid_sub_eq Γ' σ σ Γ'' ->
    valid_exp_eq Γ'' M M A -> valid_exp_eq Γ {{{ M[σ∘τ] }}} {{{ M[σ][τ] }}} {{{ A[σ∘τ] }}}.
Proof.
  intros. apply cpl_exp_eq_by_eval.
  - eapply cpl_valid_exp_sub_cong; eauto. eapply cpl_valid_sub_compose; eauto.
  - intros ρ ρ' m Hρ Hev. inversion Hev; subst.
    match goal with H : eval_sub (a_compose _ _) _ _ |- _ => inversion H; subst end.
    eauto with cpl_db.
Qed.

Lemma cpl_id_compose_right : forall Γ σ Δ, valid_sub_eq Γ σ σ Δ -> valid_sub_eq Γ {{{ Id∘σ }}} σ Δ.
Proof.
  intros. apply valid_sub_eq_sym, cpl_sub_eq_by_eval; auto. intros. eauto with cpl_db.
Qed.

Lemma cpl_id_compose_left : forall Γ σ Δ, valid_sub_eq Γ σ σ Δ -> valid_sub_eq Γ {{{ σ∘Id }}} σ Δ.
Proof.
  intros. apply valid_sub_eq_sym, cpl_sub_eq_by_eval; auto. intros. eauto with cpl_db.
Qed.

Lemma cpl_compose_assoc : forall Γ Γ' Γ'' Γ''' σ σ' σ'', valid_sub_eq Γ' σ σ Γ -> valid_sub_eq Γ'' σ' σ' Γ' ->
    valid_sub_eq Γ''' σ'' σ'' Γ'' -> valid_sub_eq Γ''' {{{ (σ∘σ')∘σ'' }}} {{{ σ∘(σ'∘σ'') }}} Γ.
Proof.
  intros. apply cpl_sub_eq_by_eval.
  - repeat (eapply cpl_valid_sub_compose; eauto).
  - intros ρ ρ' ρ1 Hρ Hev. inversion Hev; subst.
    match goal with H : eval_sub (a_compose σ σ') _ _ |- _ => inversion H; subst end.
    eauto with cpl_db.
Qed.

Lemma cpl_extend_compose : forall Γ Γ' Γ'' σ A M τ i, valid_sub_eq Γ' σ σ Γ'' -> valid_exp_eq Γ'' A A {{{ Type@i }}} ->
    valid_exp_eq Γ' M M {{{ A[σ] }}} -> valid_sub_eq Γ τ τ Γ' ->
    valid_sub_eq Γ {{{ (σ,,M)∘τ }}} {{{ (σ∘τ),,M[τ] }}} (A :: Γ'').
Proof.
  intros. apply cpl_sub_eq_by_eval.
  - eapply cpl_valid_sub_compose; eauto. eapply cpl_valid_sub_extend; eauto.
  - intros ρ ρ' ρ1 Hρ Hev. inversion Hev; subst.
    match goal with H : eval_sub (a_extend _ _) _ _ |- _ => inversion H; subst end.
    eauto with cpl_db.
Qed.

Lemma cpl_p_extend : forall Γ Γ' σ A M i, valid_sub_eq Γ' σ σ Γ -> valid_exp_eq Γ A A {{{ Type@i }}} ->
    valid_exp_eq Γ' M M {{{ A[σ] }}} -> valid_sub_eq Γ' {{{ Wk∘(σ,,M) }}} σ Γ.
Proof.
  intros. apply valid_sub_eq_sym, cpl_sub_eq_by_eval; auto.
  intros ρ ρ' ρ1 Hρ Hev.
  destruct (valid_exp_eq_inv _ _ _ _ H1 _ _ Hρ) as (? & ? & ? & ? & m & ? & ? & ? & ? & ? & ? & ?).
  assert (Hr : eval_sub {{{ Wk∘(σ,,M) }}} ρ (drop_env (extend_env ρ1 m))) by eauto with cpl_db.
  exact Hr.
Qed.

Lemma cpl_sub_eq_extend : forall Γ' σ Γ A, valid_sub_eq Γ' σ σ (A :: Γ) ->
    valid_sub_eq Γ' σ {{{ (Wk∘σ),,#0[σ] }}} (A :: Γ).
Proof.
  intros Γ' σ Γ A (Hv & Hv' & Hs). split; [auto|]. split; [auto|]. intros ρ ρ' Hρ.
  destruct (Hs _ _ Hρ) as (ρ1 & ρ2 & H1 & H2 & H12).
  exists ρ1, (extend_env (drop_env ρ2) (ρ2 0)). split; [auto|]. split; [eauto 6 with cpl_db|].
  exact H12.
Qed.

Lemma cpl_valid_sub_trans : forall Γ σ σ' σ'' Δ, valid_sub_eq Γ σ σ' Δ -> valid_sub_eq Γ σ' σ'' Δ ->
    valid_sub_eq Γ σ σ'' Δ.
Proof.
  intros Γ σ σ' σ'' Δ (Hv & Hv' & H1) (_ & _ & H2). split; [auto|]. split; [auto|]. intros ρ ρ' Hρ.
  destruct (H1 _ _ Hρ) as (ρ1 & ρ2 & ? & ? & H12).
  destruct (H2 _ _ (ctx_rel_refl_r _ _ _ Hρ)) as (ρ3 & ρ4 & ? & ? & H34). cpl_det.
  exists ρ1, ρ4. split; [auto|]. split; [auto|]. eapply ctx_rel_trans; eauto.
Qed.

Lemma cpl_ctx_sub_empty : valid_ctx_sub nil nil.
Proof. split; [exact I|]. split; [exact I|]. auto. Qed.

Ltac cpl_case :=
  intros;
  first
    [ exact I
    | apply cpl_ctx_sub_empty
    | solve [eapply ctx_valid_extend; eauto]
    | solve [eapply cpl_ctx_sub_extend; eauto]
    | solve [apply cpl_valid_typ; auto]
    | solve [apply cpl_valid_nat; auto]
    | solve [apply cpl_valid_zero; auto]
    | solve [apply cpl_valid_succ_cong; auto]
    | solve [eapply cpl_natrec_cong; eauto]
    | solve [eapply cpl_natrec_sub; eauto]
    | solve [eapply cpl_nat_beta_zero; eauto]
    | solve [eapply cpl_nat_beta_succ; eauto]
    | solve [eapply cpl_typ_sub; eauto]
    | solve [eapply cpl_nat_sub; eauto]
    | solve [eapply cpl_zero_sub; eauto]
    | solve [eapply cpl_succ_sub; eauto]
    | solve [eapply valid_exp_eq_pi_sub; eauto]
    | solve [eapply valid_exp_eq_pi_cong; eauto]
    | solve [eapply valid_exp_eq_fn_cong; eauto]
    | solve [eapply valid_exp_eq_fn_sub; eauto]
    | solve [eapply valid_exp_eq_app_cong; eauto]
    | solve [eapply valid_exp_eq_app_sub; eauto]
    | solve [eapply valid_exp_eq_pi_beta; eauto]
    | solve [eapply valid_exp_eq_pi_eta; eauto]
    | solve [eapply valid_exp_eq_sigma_sub; eauto]
    | solve [eapply valid_exp_eq_sigma_cong; eauto]
    | solve [eapply valid_exp_eq_pair_cong; eauto]
    | solve [eapply valid_exp_eq_pair_sub; eauto]
    | solve [eapply valid_exp_eq_fst_cong; eauto]
    | solve [eapply valid_exp_eq_fst_sub; eauto]
    | solve [eapply valid_exp_eq_snd_cong; eauto]
    | solve [eapply valid_exp_eq_snd_sub; eauto]
    | solve [eapply valid_exp_eq_fst_beta; eauto]
    | solve [eapply valid_exp_eq_snd_beta; eauto]
    | solve [eapply valid_exp_eq_sigma_eta; eauto]
    | solve [eapply valid_exp_eq_eq_sub; eauto]
    | solve [eapply valid_exp_eq_refl_sub; eauto]
    | solve [eapply valid_exp_eq_eqrec_sub; eauto]
    | solve [eapply valid_exp_eq_eq_cong; eauto]
    | solve [eapply valid_exp_eq_refl_cong; eauto]
    | solve [eapply valid_exp_eq_eqrec_cong; eauto]
    | solve [eapply valid_exp_eq_eqrec_beta; eauto]
    | solve [eapply cpl_valid_var; eauto]
    | solve [eapply cpl_var_0_sub; eauto]
    | solve [eapply cpl_var_S_sub; eauto]
    | solve [eapply cpl_var_weaken; eauto]
    | solve [eapply cpl_valid_exp_sub_cong; eauto]
    | solve [eapply cpl_sub_id; eauto]
    | solve [eapply cpl_sub_compose; eauto]
    | solve [eapply cpl_subsume; eauto]
    | solve [eapply cpl_valid_sub_id; eauto]
    | solve [eapply cpl_valid_sub_weaken; eauto]
    | solve [eapply cpl_valid_sub_compose; eauto]
    | solve [eapply cpl_valid_sub_extend; eauto]
    | solve [eapply cpl_valid_sub_subtyp; eauto]
    | solve [eapply cpl_id_compose_right; eauto]
    | solve [eapply cpl_id_compose_left; eauto]
    | solve [eapply cpl_compose_assoc; eauto]
    | solve [eapply cpl_extend_compose; eauto]
    | solve [eapply cpl_p_extend; eauto]
    | solve [eapply cpl_sub_eq_extend; eauto]
    | solve [eapply cpl_subtyp_refl; eauto]
    | solve [eapply cpl_subtyp_trans; eauto]
    | solve [eapply cpl_subtyp_univ; eauto]
    | solve [eapply cpl_subtyp_pi; eauto]
    | solve [eapply cpl_subtyp_sigma; eauto]
    | solve [eapply valid_exp_eq_sym; eauto]
    | solve [eapply valid_exp_eq_trans; eauto]
    | solve [eapply valid_sub_eq_sym; eauto]
    | solve [eapply cpl_valid_sub_trans; eauto]
    ].

Theorem completeness_fundamental :
  (forall Γ, {{ ⊢ Γ }} -> ctx_valid Γ) /\
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> valid_ctx_sub Γ Δ) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> valid_exp_eq Γ M M A) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> valid_sub_eq Γ σ σ Δ) /\
  (forall Γ A M M', {{ Γ ⊢ M ≈ M' : A }} -> valid_exp_eq Γ M M' A) /\
  (forall Γ Δ σ σ', {{ Γ ⊢s σ ≈ σ' : Δ }} -> valid_sub_eq Γ σ σ' Δ) /\
  (forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> valid_subtyp Γ A A').
Proof.
  apply (syntactic_wf_mut_ind
           (fun Γ _ => ctx_valid Γ)
           (fun Γ Δ _ => valid_ctx_sub Γ Δ)
           (fun Γ A M _ => valid_exp_eq Γ M M A)
           (fun Γ Δ σ _ => valid_sub_eq Γ σ σ Δ)
           (fun Γ A M M' _ => valid_exp_eq Γ M M' A)
           (fun Γ Δ σ σ' _ => valid_sub_eq Γ σ σ' Δ)
           (fun Γ A A' _ => valid_subtyp Γ A A')).
  all: cpl_case.
Qed.

Lemma completeness_fundamental_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> valid_exp_eq Γ M M A.
Proof. pose proof completeness_fundamental. intuition. Qed.
Lemma completeness_fundamental_exp_eq : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> valid_exp_eq Γ M M' A.
Proof. pose proof completeness_fundamental. intuition. Qed.
Lemma completeness_fundamental_subtyp : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} -> valid_subtyp Γ A A'.
Proof. pose proof completeness_fundamental. intuition. Qed.
Lemma completeness_fundamental_ctx : forall Γ, {{ ⊢ Γ }} -> ctx_valid Γ.
Proof. pose proof completeness_fundamental. intuition. Qed.

(** * Completeness of NbE *)
Lemma ctx_valid_initial_env : forall Γ, ctx_valid Γ -> exists ρ, initial_env Γ ρ /\ ctx_rel Γ ρ ρ.
Proof.
  induction Γ as [|A Γ IH]; simpl; intros Hv.
  - exists empty_env. split; [constructor | exact I].
  - destruct Hv as [Hv [i HA]]. destruct (IH Hv) as (ρ & Hi & Hρ).
    destruct (HA _ _ Hρ) as (a & a' & R & Ha & Ha' & HR). cpl_det.
    exists (extend_env ρ (d_neut a (d_var (length Γ)))). split.
    + econstructor; eauto.
    + eapply ctx_rel_extend; [exact Hρ | exact Ha | exact Ha | exact HR | ].
      apply (proj1 (proj2 (per_univ_elem_realize _ _ _ _ HR))). apply per_bot_var.
Qed.

Lemma cpl_nbe_valid : forall Γ M M' A, valid_exp_eq Γ M M' A -> exists W, nbe Γ M A W /\ nbe Γ M' A W.
Proof.
  intros Γ M M' A HV.
  destruct (ctx_valid_initial_env _ (proj1 HV)) as (ρ & Hi & Hρ).
  destruct (valid_exp_eq_inv _ _ _ _ HV _ _ Hρ) as (i & a & a' & R & m & m' & Ha & Ha' & HR & Hm & Hm' & Hr). cpl_det.
  destruct (proj2 (proj2 (per_univ_elem_realize _ _ _ _ HR)) _ _ Hr (length Γ)) as (W & HW & HW').
  exists W. split; econstructor; eauto.
Qed.

Lemma cpl_nbe_ty_valid : forall Γ A A' i, valid_exp_eq Γ A A' {{{ Type@i }}} -> exists W, nbe_ty Γ A W /\ nbe_ty Γ A' W.
Proof.
  intros Γ A A' i H.
  destruct (ctx_valid_initial_env _ (proj1 H)) as (ρ & Hi & Hρ).
  destruct (valid_exp_eq_typ_inv _ _ _ _ H _ _ Hρ) as (a & a' & R & Ha & Ha' & HR).
  destruct (proj1 (per_univ_elem_realize _ _ _ _ HR) (length Γ)) as (W & HW & HW').
  exists W. split; econstructor; eauto.
Qed.

Theorem nbe_completeness : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} ->
  exists W, nbe Γ M A W /\ nbe Γ M' A W.
Proof. intros. apply cpl_nbe_valid, completeness_fundamental_exp_eq; auto. Qed.

Theorem nbe_ty_completeness : forall Γ i A A', {{ Γ ⊢ A ≈ A' : Type@i }} ->
  exists W, nbe_ty Γ A W /\ nbe_ty Γ A' W.
Proof. intros. eapply cpl_nbe_ty_valid, completeness_fundamental_exp_eq; eauto. Qed.

Theorem nbe_exists : forall Γ M A, {{ Γ ⊢ M : A }} -> exists W, nbe Γ M A W.
Proof.
  intros. destruct (cpl_nbe_valid _ _ _ _ (completeness_fundamental_exp _ _ _ H)) as (W & ? & ?). eauto.
Qed.

Theorem nbe_ty_exists : forall Γ i A, {{ Γ ⊢ A : Type@i }} -> exists W, nbe_ty Γ A W.
Proof.
  intros. destruct (cpl_nbe_ty_valid _ _ _ _ (completeness_fundamental_exp _ _ _ H)) as (W & ? & ?). eauto.
Qed.

Theorem nbe_subtyp_completeness : forall Γ A A', {{ Γ ⊢ A ⊆ A' }} ->
  exists W W', nbe_ty Γ A W /\ nbe_ty Γ A' W' /\ alg_subtyping_nf W W'.
Proof.
  intros Γ A A' Hs. destruct (completeness_fundamental_subtyp _ _ _ Hs) as [Hv H].
  destruct (ctx_valid_initial_env _ Hv) as (ρ & Hi & Hρ).
  destruct (H _ _ Hρ) as (i & a & a' & Ha & Ha' & Hsub).
  destruct (per_subtyp_wf_l _ _ _ Hsub) as [R HR].
  destruct (per_subtyp_wf_r _ _ _ Hsub) as [R' HR'].
  destruct (proj1 (per_univ_elem_realize _ _ _ _ HR) (length Γ)) as (W & HW & _).
  destruct (proj1 (per_univ_elem_realize _ _ _ _ HR') (length Γ)) as (W' & HW' & _).
  exists W, W'. split; [econstructor; eauto|]. split; [econstructor; eauto|].
  eapply per_subtyp_realize; eauto.
Qed.

End Compl.
Export Compl.

(* ===== Glu.v ===== *)

Module Glu.

(** * Weakenings: [weakening Γ Δ σ] means [Γ ⊢w σ : Δ].
    NOTE: the base case does not allow context subtyping ([Γ = Δ]); with
    [⊢ Γ ⊆ Δ] in the base case [weakening_compose] fails. *)
Inductive weakening : ctx -> ctx -> sub -> Prop :=
| wk_id : forall Γ σ, {{ Γ ⊢s σ ≈ Id : Γ }} -> weakening Γ Γ σ
| wk_p : forall Γ Δ A σ τ, weakening Γ (A :: Δ) τ -> {{ Γ ⊢s σ ≈ Wk∘τ : Δ }} -> weakening Γ Δ σ.

(** ** Syntactic helpers *)
Create HintDb glu_db.
#[local] Hint Constructors wf_ctx wf_exp wf_sub : glu_db.
#[local] Hint Resolve wf_sub_eq_id wf_sub_eq_weaken wf_sub_eq_compose_cong wf_sub_eq_extend_cong
  wf_sub_eq_id_compose_right wf_sub_eq_id_compose_left wf_sub_eq_compose_assoc wf_sub_eq_extend_compose
  wf_sub_eq_p_extend wf_sub_eq_sym : glu_db.

Ltac glu_destruct_all :=
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : exists _, _ |- _ => destruct H
         end.

Lemma glu_presup_sub_eq_l : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }}.
Proof. intros * H; apply presup_sub_eq in H; tauto. Qed.
Lemma glu_presup_sub_eq_r : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' : Δ }}.
Proof. intros * H; apply presup_sub_eq in H; tauto. Qed.
Lemma glu_presup_sub_ctx : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply presup_sub in H; tauto. Qed.
Lemma glu_presup_sub_ctx' : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }}.
Proof. intros * H; apply presup_sub in H; tauto. Qed.
Lemma glu_presup_exp_ctx : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}.
Proof. intros * H; apply presup_exp in H; tauto. Qed.
Lemma glu_presup_eq_l : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }}.
Proof. intros * H; apply presup_exp_eq in H; tauto. Qed.
Lemma glu_presup_eq_r : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' : A }}.
Proof. intros * H; apply presup_exp_eq in H; tauto. Qed.
#[local] Hint Resolve glu_presup_sub_eq_l glu_presup_sub_eq_r glu_presup_sub_ctx glu_presup_sub_ctx'
  glu_presup_exp_ctx : glu_db.

Lemma glu_sub_eq_trans : forall Γ σ σ' σ'' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' ≈ σ'' : Δ }} -> {{ Γ ⊢s σ ≈ σ'' : Δ }}.
Proof. intros; eapply wf_sub_eq_trans; eauto. Qed.
Lemma glu_exp_eq_trans : forall Γ M M' M'' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' ≈ M'' : A }} -> {{ Γ ⊢ M ≈ M'' : A }}.
Proof. intros; eapply wf_exp_eq_trans; eauto. Qed.
Lemma glu_exp_eq_sym : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' ≈ M : A }}.
Proof. intros; eapply wf_exp_eq_sym; eauto. Qed.

(** typing equality at possibly different levels *)
Lemma glu_typ_eq_trans : forall Γ A B C i j, {{ Γ ⊢ A ≈ B : Type@i }} -> {{ Γ ⊢ B ≈ C : Type@j }} ->
    {{ Γ ⊢ A ≈ C : Type@(max i j) }}.
Proof.
  intros. eapply glu_exp_eq_trans; eapply exp_eq_lift; eauto; lia.
Qed.

Lemma glu_typ_sub_typ : forall Γ σ Δ j i, {{ Γ ⊢s σ : Δ }} -> j < i -> {{ Γ ⊢ Type@j[σ] ≈ Type@j : Type@i }}.
Proof.
  intros. eapply exp_eq_lift; [eapply wf_exp_eq_typ_sub; eauto | lia].
Qed.
Lemma glu_nat_sub_typ : forall Γ σ Δ i, {{ Γ ⊢s σ : Δ }} -> {{ Γ ⊢ ℕ[σ] ≈ ℕ : Type@i }}.
Proof.
  intros. eapply exp_eq_lift; [eapply wf_exp_eq_nat_sub; eauto | lia].
Qed.

Lemma glu_typ_sub_cong : forall Γ σ Δ A A' i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A[σ] ≈ A'[σ] : Type@i }}.
Proof. intros. eapply exp_eq_sub_typ; eauto using sub_eq_refl. Qed.
Lemma glu_typ_sub_cong_sub : forall Γ σ σ' Δ A i, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }}.
Proof. intros. eapply exp_eq_sub_typ; eauto using exp_eq_refl. Qed.
Lemma glu_exp_sub_cong_sub : forall Γ σ σ' Δ M A, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ M : A }} -> {{ Γ ⊢ M[σ] ≈ M[σ'] : A[σ] }}.
Proof. intros. eapply wf_exp_eq_sub_cong; eauto using exp_eq_refl. Qed.
Lemma glu_exp_sub_cong : forall Γ σ Δ M M' A, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M[σ] ≈ M'[σ] : A[σ] }}.
Proof. intros. eapply wf_exp_eq_sub_cong; eauto using sub_eq_refl. Qed.

Lemma glu_lookup_wf : forall Γ x A, {{ ⊢ Γ }} -> {{ #x : A ∈ Γ }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. eauto using ctx_lookup_wf. Qed.

(** ** Weakening lemmas (proofs) *)
Lemma glu_weakening_wf : forall Γ Δ σ, weakening Γ Δ σ -> {{ Γ ⊢s σ : Δ }}.
Proof. induction 1; eauto with glu_db. Qed.

Lemma glu_weakening_resp_eq : forall Γ Δ σ σ', weakening Γ Δ σ -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> weakening Γ Δ σ'.
Proof.
  intros * H Heq. destruct H.
  - constructor. eapply glu_sub_eq_trans; [apply wf_sub_eq_sym|]; eauto.
  - econstructor; eauto. eapply glu_sub_eq_trans; [apply wf_sub_eq_sym|]; eauto.
Qed.

Lemma glu_weakening_ctx : forall Γ Δ σ, weakening Γ Δ σ -> {{ ⊢ Γ }} /\ {{ ⊢ Δ }}.
Proof. intros * H; apply glu_weakening_wf, presup_sub in H; auto. Qed.

Lemma glu_weakening_extend : forall Γ' Γ σ, weakening Γ' Γ σ -> forall A, {{ ⊢ Γ', A }} ->
    weakening (A :: Γ') Γ (a_compose σ a_weaken).
Proof.
  induction 1 as [Γ0 σ0 Heq | Γ0 Δ0 B σ0 τ0 Hwk IH Heq]; intros A HA.
  - econstructor; [apply wk_id; apply wf_sub_eq_id; exact HA|].
    assert (HW : {{ Γ0, A ⊢s Wk : Γ0 }}) by eauto with glu_db.
    eapply glu_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_weaken; exact HA|exact Heq]|].
    eapply glu_sub_eq_trans; [eapply wf_sub_eq_id_compose_right; exact HW|].
    eapply wf_sub_eq_sym, wf_sub_eq_id_compose_left; exact HW.
  - econstructor; [apply IH; exact HA|].
    pose proof (glu_weakening_wf _ _ _ Hwk) as Hτ.
    assert (HΔ : {{ ⊢ Δ0, B }}) by eauto with glu_db.
    eapply glu_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [eapply wf_sub_eq_weaken; exact HA|exact Heq]|].
    eapply wf_sub_eq_compose_assoc; eauto with glu_db.
Qed.

Lemma glu_weakening_compose : forall Γ' Γ'' τ, weakening Γ'' Γ' τ ->
    forall Γ σ, weakening Γ' Γ σ -> weakening Γ'' Γ (a_compose σ τ).
Proof.
  induction 1 as [Γ0 τ0 Heq | Γ0 Δ0 B τ0 τ1 Hwk IH Heq]; intros Γ σ Hσ.
  - pose proof (glu_weakening_wf _ _ _ Hσ) as Hσ'.
    eapply glu_weakening_resp_eq; [exact Hσ|].
    eapply wf_sub_eq_sym, glu_sub_eq_trans; [eapply wf_sub_eq_compose_cong; [exact Heq|apply sub_eq_refl; exact Hσ']|].
    eapply wf_sub_eq_id_compose_left; exact Hσ'.
  - pose proof (glu_weakening_wf _ _ _ Hwk) as Hτ.
    pose proof (glu_weakening_wf _ _ _ Hσ) as Hσ'.
    assert (HΔ : {{ ⊢ Δ0, B }}) by eauto with glu_db.
    specialize (IH _ _ (glu_weakening_extend _ _ _ Hσ _ HΔ)).
    eapply glu_weakening_resp_eq; [exact IH|].
    eapply glu_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto with glu_db|].
    eapply wf_sub_eq_compose_cong; [apply wf_sub_eq_sym; exact Heq | apply sub_eq_refl; exact Hσ'].
Qed.
Lemma glu_weakening_length : forall Γ Δ σ, weakening Γ Δ σ -> length Δ <= length Γ.
Proof. induction 1; simpl in *; lia. Qed.

Lemma glu_weakening_var : forall Γ Δ σ, weakening Γ Δ σ -> forall x A, {{ #x : A ∈ Δ }} ->
    {{ Γ ⊢ #x[σ] ≈ #(length Γ - length Δ + x) : A[σ] }}.
Proof.
  induction 1; intros x B Hx.
  - pose proof (glu_presup_sub_eq_l _ _ _ _ H) as Hσ.
    assert ({{ ⊢ Γ }}) by eauto with glu_db.
    destruct (glu_lookup_wf _ _ _ H0 Hx) as [i HB].
    replace (length Γ - length Γ + x) with x by lia.
    eapply glu_exp_eq_trans; [eapply wf_exp_eq_sub_cong; [eapply wf_exp_eq_var|]; eauto|].
    eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; eauto using wf_vlookup|].
    eapply wf_exp_eq_sym, glu_typ_eq_trans; [eapply glu_typ_sub_cong_sub; eauto|].
    eapply exp_eq_sub_id_typ; eauto.
  - pose proof (glu_weakening_wf _ _ _ H) as Hτ.
    pose proof (glu_weakening_length _ _ _ H) as Hlen; simpl in Hlen.
    assert (HΔA : {{ ⊢ Δ, A }}) by eauto with glu_db.
    apply wf_ctx_extend_inv in HΔA as [HΔ _].
    destruct (glu_lookup_wf _ _ _ HΔ Hx) as [i HB].
    assert (HWk : {{ Δ, A ⊢s Wk : Δ }}) by eauto with glu_db.
    specialize (IHweakening (S x) {{{ B[Wk] }}} ltac:(constructor; auto)).
    replace (length Γ - length (A :: Δ) + S x) with (length Γ - length Δ + x) in IHweakening by (simpl; lia).
    assert (H1 : {{ Γ ⊢ B[σ] ≈ B[Wk∘τ] : Type@i }}) by (eapply glu_typ_sub_cong_sub; eauto).
    assert (H2 : {{ Γ ⊢ B[Wk][τ] ≈ B[Wk∘τ] : Type@i }}) by (eapply exp_eq_sub_compose_typ; eauto).
    assert (H3 : {{ Γ ⊢ B[Wk][τ] ≈ B[σ] : Type@i }})
      by (eapply glu_exp_eq_trans; [exact H2 | apply glu_exp_eq_sym; exact H1]).
    eapply glu_exp_eq_trans; [eapply glu_exp_sub_cong_sub; eauto using wf_vlookup|].
    eapply glu_exp_eq_trans.
    { eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; eauto using wf_vlookup|].
      apply glu_exp_eq_sym; exact H1. }
    eapply exp_eq_conv; [|exact H3].
    eapply glu_exp_eq_trans; [|exact IHweakening].
    eapply glu_exp_sub_cong; eauto.
    eapply wf_exp_eq_var_weaken; eauto with glu_db.
Qed.

Lemma weakening_id : forall Γ, {{ ⊢ Γ }} -> weakening Γ Γ a_id.
Proof. intros; constructor; eauto with glu_db. Qed.
Lemma weakening_wk : forall Γ A, {{ ⊢ Γ, A }} -> weakening (A :: Γ) Γ a_weaken.
Proof.
  intros. econstructor; [apply weakening_id; auto|].
  eapply wf_sub_eq_sym, wf_sub_eq_id_compose_left; eauto with glu_db.
Qed.
Lemma weakening_compose : forall Γ Γ' Γ'' σ τ, weakening Γ' Γ σ -> weakening Γ'' Γ' τ -> weakening Γ'' Γ (a_compose σ τ).
Proof. intros; eapply glu_weakening_compose; eauto. Qed.
Lemma weakening_resp_eq : forall Γ Δ σ σ', weakening Γ Δ σ -> {{ Γ ⊢s σ ≈ σ' : Δ }} -> weakening Γ Δ σ'.
Proof. exact glu_weakening_resp_eq. Qed.
Lemma weakening_wf : forall Γ Δ σ, weakening Γ Δ σ -> {{ Γ ⊢s σ : Δ }}.
Proof. exact glu_weakening_wf. Qed.
Lemma weakening_length : forall Γ Δ σ, weakening Γ Δ σ -> length Δ <= length Γ.
Proof. exact glu_weakening_length. Qed.
Lemma weakening_var : forall Γ Δ σ x A, weakening Γ Δ σ -> {{ #x : A ∈ Δ }} ->
    {{ Γ ⊢ #x[σ] ≈ #(length Γ - length Δ + x) : A[σ] }}.
Proof. intros; eapply glu_weakening_var; eauto. Qed.

(** * Gluing model *)
Definition glu_typ_pred := ctx -> typ -> Prop.
Definition glu_exp_pred := ctx -> exp -> typ -> domain -> Prop.
Definition glu_typ_iff (P P' : glu_typ_pred) : Prop := forall Γ A, P Γ A <-> P' Γ A.
Definition glu_exp_iff (El El' : glu_exp_pred) : Prop := forall Γ M A m, El Γ M A m <-> El' Γ M A m.

Definition univ_glu_typ_pred (j i : nat) : glu_typ_pred := fun Γ T => {{ Γ ⊢ T ≈ Type@j : Type@i }}.
Definition univ_glu_exp_pred (j i : nat) (UG : nat -> domain -> glu_typ_pred -> glu_exp_pred -> Prop) : glu_exp_pred :=
  fun Γ M T a => {{ Γ ⊢ M : T }} /\ {{ Γ ⊢ T ≈ Type@j : Type@i }} /\ (exists R, per_univ_elem j a a R) /\
              exists P El, UG j a P El /\ P Γ M.

Definition nat_glu_typ_pred (i : nat) : glu_typ_pred := fun Γ T => {{ Γ ⊢ T ≈ ℕ : Type@i }}.

Inductive glu_nat : ctx -> exp -> domain -> Prop :=
| glu_nat_zero : forall Γ M, {{ Γ ⊢ M ≈ zero : ℕ }} -> glu_nat Γ M d_zero
| glu_nat_succ : forall Γ M M' m, {{ Γ ⊢ M ≈ succ M' : ℕ }} -> glu_nat Γ M' m -> glu_nat Γ M (d_succ m)
| glu_nat_neut : forall Γ M a v, {{ Γ ⊢ M : ℕ }} -> per_bot v v ->
    (forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : ℕ }}) ->
    glu_nat Γ M (d_neut a v).

Definition nat_glu_exp_pred (i : nat) : glu_exp_pred :=
  fun Γ M T m => {{ Γ ⊢ T ≈ ℕ : Type@i }} /\ glu_nat Γ M m.

Definition neut_glu_typ_pred (i : nat) (b : domain_ne) : glu_typ_pred :=
  fun Γ T => {{ Γ ⊢ T : Type@i }} /\
    forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) b V -> {{ Δ ⊢ T[σ] ≈ V : Type@i }}.

Definition neut_glu_exp_pred (i : nat) (b : domain_ne) : glu_exp_pred :=
  fun Γ M T m => neut_glu_typ_pred i b Γ T /\ {{ Γ ⊢ M : T }} /\
    exists c v, m = d_neut c v /\ per_bot v v /\
      forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : T[σ] }}.

Definition pi_glu_typ_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (OP : domain -> glu_typ_pred) : glu_typ_pred :=
  fun Γ T => exists IT OT, {{ Γ ⊢ T ≈ Π IT OT : Type@i }} /\ {{ Γ ⊢ IT : Type@i }} /\ {{ Γ, IT ⊢ OT : Type@i }} /\
    IP Γ IT /\
    (forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N {{{ IT[σ] }}} c -> OP c Δ {{{ OT[σ,,N] }}}).

Definition pi_glu_exp_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (OP : domain -> glu_typ_pred)
  (OEl : domain -> glu_exp_pred) (R : relation domain) : glu_exp_pred :=
  fun Γ M T f => {{ Γ ⊢ M : T }} /\ R f f /\
    exists IT OT, {{ Γ ⊢ T ≈ Π IT OT : Type@i }} /\ {{ Γ ⊢ IT : Type@i }} /\ {{ Γ, IT ⊢ OT : Type@i }} /\
      IP Γ IT /\
      (forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N {{{ IT[σ] }}} c -> OP c Δ {{{ OT[σ,,N] }}}) /\
      (forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N {{{ IT[σ] }}} c ->
         exists r, eval_app f c r /\ OEl c Δ {{{ M[σ] N }}} {{{ OT[σ,,N] }}} r).

Definition sigma_glu_typ_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (OP : domain -> glu_typ_pred) : glu_typ_pred :=
  fun Γ T => exists IT OT, {{ Γ ⊢ T ≈ Σ IT OT : Type@i }} /\ {{ Γ ⊢ IT : Type@i }} /\ {{ Γ, IT ⊢ OT : Type@i }} /\
    IP Γ IT /\
    (forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N {{{ IT[σ] }}} c -> OP c Δ {{{ OT[σ,,N] }}}).

Definition sigma_glu_exp_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (OP : domain -> glu_typ_pred)
  (OEl : domain -> glu_exp_pred) (R : relation domain) : glu_exp_pred :=
  fun Γ M T p => {{ Γ ⊢ M : T }} /\ R p p /\
    exists IT OT, {{ Γ ⊢ T ≈ Σ IT OT : Type@i }} /\ {{ Γ ⊢ IT : Type@i }} /\ {{ Γ, IT ⊢ OT : Type@i }} /\
      IP Γ IT /\
      (forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N {{{ IT[σ] }}} c -> OP c Δ {{{ OT[σ,,N] }}}) /\
      exists x y, eval_fst p x /\ eval_snd p y /\ IEl Γ {{{ fst M }}} IT x /\
             OEl x Γ {{{ snd M }}} {{{ OT[Id,,fst M] }}} y.

Definition eq_glu_typ_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (m1 m2 : domain) : glu_typ_pred :=
  fun Γ T => exists A M1 M2, {{ Γ ⊢ T ≈ Eq A M1 M2 : Type@i }} /\ {{ Γ ⊢ A : Type@i }} /\
    IP Γ A /\ IEl Γ M1 A m1 /\ IEl Γ M2 A m2.

Definition eq_glu_exp_pred (i : nat) (IP : glu_typ_pred) (IEl : glu_exp_pred) (m1 m2 : domain) (R : relation domain) : glu_exp_pred :=
  fun Γ M T n => {{ Γ ⊢ M : T }} /\ R n n /\
    exists A M1 M2, {{ Γ ⊢ T ≈ Eq A M1 M2 : Type@i }} /\ {{ Γ ⊢ A : Type@i }} /\
      IP Γ A /\ IEl Γ M1 A m1 /\ IEl Γ M2 A m2 /\
      ((exists n' N, n = d_refl n' /\ {{ Γ ⊢ M ≈ refl A N : Eq A M1 M2 }} /\ IEl Γ N A n' /\
                  {{ Γ ⊢ M1 ≈ N : A }} /\ {{ Γ ⊢ M2 ≈ N : A }}) \/
       (exists c v, n = d_neut c v /\ per_bot v v /\
          forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : (Eq A M1 M2)[σ] }})).

Inductive glu_univ_elem_core (i : nat) (UG : nat -> domain -> glu_typ_pred -> glu_exp_pred -> Prop) :
  domain -> glu_typ_pred -> glu_exp_pred -> Prop :=
| gluc_univ : forall j P El, j < i ->
    glu_typ_iff P (univ_glu_typ_pred j i) ->
    glu_exp_iff El (univ_glu_exp_pred j i UG) ->
    glu_univ_elem_core i UG (d_univ j) P El
| gluc_nat : forall P El,
    glu_typ_iff P (nat_glu_typ_pred i) ->
    glu_exp_iff El (nat_glu_exp_pred i) ->
    glu_univ_elem_core i UG d_nat P El
| gluc_pi : forall a ρ B IP IEl (OP : domain -> glu_typ_pred) (OEl : domain -> glu_exp_pred) Rin R P El,
    glu_univ_elem_core i UG a IP IEl ->
    per_univ_elem i a a Rin ->
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem_core i UG b (OP c) (OEl c)) ->
    per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R ->
    glu_typ_iff P (pi_glu_typ_pred i IP IEl OP) ->
    glu_exp_iff El (pi_glu_exp_pred i IP IEl OP OEl R) ->
    glu_univ_elem_core i UG (d_pi a ρ B) P El
| gluc_sigma : forall a ρ B IP IEl (OP : domain -> glu_typ_pred) (OEl : domain -> glu_exp_pred) Rin R P El,
    glu_univ_elem_core i UG a IP IEl ->
    per_univ_elem i a a Rin ->
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem_core i UG b (OP c) (OEl c)) ->
    per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R ->
    glu_typ_iff P (sigma_glu_typ_pred i IP IEl OP) ->
    glu_exp_iff El (sigma_glu_exp_pred i IP IEl OP OEl R) ->
    glu_univ_elem_core i UG (d_sigma a ρ B) P El
| gluc_eq : forall a m1 m2 IP IEl Ra R P El,
    glu_univ_elem_core i UG a IP IEl ->
    per_univ_elem i a a Ra ->
    per_univ_elem i (d_eq a m1 m2) (d_eq a m1 m2) R ->
    glu_typ_iff P (eq_glu_typ_pred i IP IEl m1 m2) ->
    glu_exp_iff El (eq_glu_exp_pred i IP IEl m1 m2 R) ->
    glu_univ_elem_core i UG (d_eq a m1 m2) P El
| gluc_neut : forall a b P El,
    per_bot b b ->
    glu_typ_iff P (neut_glu_typ_pred i b) ->
    glu_exp_iff El (neut_glu_exp_pred i b) ->
    glu_univ_elem_core i UG (d_neut a b) P El.

Fixpoint glu_UG (i : nat) : nat -> domain -> glu_typ_pred -> glu_exp_pred -> Prop :=
  match i with
  | 0 => fun _ _ _ _ => False
  | S i' => fun j => if Nat.eqb j i' then glu_univ_elem_core i' (glu_UG i') else glu_UG i' j
  end.

Definition glu_univ_elem (i : nat) : domain -> glu_typ_pred -> glu_exp_pred -> Prop :=
  glu_univ_elem_core i (glu_UG i).

#[local] Hint Resolve weakening_wf : glu_db.

Lemma glu_UG_spec : forall i j, j < i -> glu_UG i j = glu_univ_elem j.
Proof.
  induction i; intros j Hj; [lia|]. simpl.
  destruct (Nat.eqb_spec j i).
  - subst; reflexivity.
  - apply IHi; lia.
Qed.

(** ** More syntactic helpers *)
Lemma glu_wf_ext : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, A }}.
Proof. intros; econstructor; eauto with glu_db. Qed.
#[local] Hint Resolve glu_wf_ext : glu_db.

Lemma glu_compose_typ : forall Γ τ Γ' σ Γ'' A i, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}.
Proof. intros; apply glu_exp_eq_sym; eapply exp_eq_sub_compose_typ; eauto. Qed.

Lemma glu_typ_conv_sub_compose : forall Γ τ Γ' σ Γ'' A i M, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ M : A[σ][τ] }} -> {{ Γ ⊢ M : A[σ∘τ] }}.
Proof. intros; eapply exp_conv; eauto; eapply exp_eq_sub_compose_typ; eauto. Qed.
Lemma glu_typ_conv_sub_compose' : forall Γ τ Γ' σ Γ'' A i M, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ M : A[σ∘τ] }} -> {{ Γ ⊢ M : A[σ][τ] }}.
Proof. intros; eapply exp_conv; eauto; eapply glu_compose_typ; eauto. Qed.

Lemma glu_var0_typ : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ #0 : A[Wk] }}.
Proof. intros; econstructor; eauto with glu_db; constructor. Qed.

(** [q σ ∘ (τ,,N) ≈ (σ∘τ),,N] *)
Lemma glu_q_extend : forall Δ σ Γ IT i Δ' τ N,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : IT[σ∘τ] }} ->
    {{ Δ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Γ, IT }}.
Proof.
  intros * Hσ HIT Hτ HN. simpl.
  assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HN' : {{ Δ' ⊢ N : IT[σ][τ] }}) by (eapply glu_typ_conv_sub_compose'; eauto).
  assert (Hτ' : {{ Δ' ⊢s τ,,N : Δ, IT[σ] }}) by (econstructor; eauto).
  assert (HW : {{ Δ, IT[σ] ⊢s Wk : Δ }}) by eauto with glu_db.
  assert (Hσw : {{ Δ, IT[σ] ⊢s σ∘Wk : Γ }}) by eauto with glu_db.
  assert (H0 : {{ Δ, IT[σ] ⊢ #0 : IT[σ∘Wk] }})
    by (eapply glu_typ_conv_sub_compose; eauto using glu_var0_typ).
  assert (Hpe : {{ Δ' ⊢s Wk∘(τ,,N) ≈ τ : Δ }}) by (eapply wf_sub_eq_p_extend; eauto).
  assert (Hs : {{ Δ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Γ }}).
  { eapply glu_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto|].
    eapply wf_sub_eq_compose_cong; eauto using sub_eq_refl. }
  eapply glu_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
  eapply wf_sub_eq_extend_cong; eauto.
  eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; eauto|].
  eapply glu_exp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto|].
  eapply glu_typ_sub_cong_sub; [apply wf_sub_eq_sym; exact Hs | exact HIT].
Qed.

Lemma glu_q_id_extend : forall Δ σ Γ IT i N,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Δ ⊢ N : IT[σ] }} ->
    {{ Δ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Γ, IT }}.
Proof.
  intros * Hσ HIT HN.
  assert ({{ ⊢ Δ }}) by eauto with glu_db.
  assert (Hid : {{ Δ ⊢s Id : Δ }}) by eauto with glu_db.
  assert (HN' : {{ Δ ⊢ N : IT[σ∘Id] }}).
  { eapply exp_conv; eauto. eapply glu_typ_sub_cong_sub; eauto.
    apply wf_sub_eq_sym, wf_sub_eq_id_compose_left; auto. }
  eapply glu_sub_eq_trans; [eapply glu_q_extend; eauto|].
  eapply wf_sub_eq_extend_cong; eauto using wf_sub_eq_id_compose_left.
  apply exp_eq_refl; auto.
Qed.

Lemma glu_id_extend_compose : forall Γ' σ Γ IT i N,
    {{ Γ' ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ ⊢ N : IT }} ->
    {{ Γ' ⊢s (Id,,N)∘σ ≈ σ,,N[σ] : Γ, IT }}.
Proof.
  intros * Hσ HIT HN.
  assert ({{ ⊢ Γ }}) by eauto with glu_db.
  assert (Hid : {{ Γ ⊢s Id : Γ }}) by eauto with glu_db.
  assert (HN' : {{ Γ ⊢ N : IT[Id] }})
    by (eapply exp_conv; eauto; apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto).
  eapply glu_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
  eapply wf_sub_eq_extend_cong; eauto using wf_sub_eq_id_compose_right.
  apply exp_eq_refl. eapply exp_conv; [eapply wf_exp_sub; [exact Hσ|exact HN']|].
  eapply exp_eq_sub_compose_typ; eauto.
Qed.

Lemma glu_sub_id_extend_typ : forall Γ N IT i, {{ Γ ⊢ IT : Type@i }} -> {{ Γ ⊢ N : IT }} -> {{ Γ ⊢s Id,,N : Γ, IT }}.
Proof.
  intros. assert ({{ ⊢ Γ }}) by eauto with glu_db. econstructor; eauto with glu_db.
  eapply exp_conv; eauto; apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto.
Qed.

Lemma glu_extend_typ : forall Δ σ Γ IT i N, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Δ ⊢ N : IT[σ] }} ->
    {{ Δ ⊢s σ,,N : Γ, IT }}.
Proof. intros; econstructor; eauto. Qed.

(** typed instances for codomain types *)
Lemma glu_OT_q_extend : forall Δ σ Γ IT OT i Δ' τ N,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : IT[σ∘τ] }} ->
    {{ Δ' ⊢ OT[q σ][τ,,N] ≈ OT[(σ∘τ),,N] : Type@i }}.
Proof.
  intros.
  assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert ({{ Δ' ⊢ N : IT[σ][τ] }}) by (eapply glu_typ_conv_sub_compose'; eauto).
  assert (Hτ : {{ Δ' ⊢s τ,,N : Δ, IT[σ] }}) by (econstructor; eauto).
  assert (Hq : {{ Δ, IT[σ] ⊢s q σ : Γ, IT }}) by (eapply sub_q; eauto).
  eapply glu_exp_eq_trans; [eapply exp_eq_sub_compose_typ; [exact Hτ|exact Hq|eauto]|].
  eapply glu_typ_sub_cong_sub; eauto using glu_q_extend.
Qed.

Lemma glu_OT_q_id : forall Δ σ Γ IT OT i N,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} -> {{ Δ ⊢ N : IT[σ] }} ->
    {{ Δ ⊢ OT[q σ][Id,,N] ≈ OT[σ,,N] : Type@i }}.
Proof.
  intros.
  assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (Hτ : {{ Δ ⊢s Id,,N : Δ, IT[σ] }}) by (eapply glu_sub_id_extend_typ; eauto).
  assert (Hq : {{ Δ, IT[σ] ⊢s q σ : Γ, IT }}) by (eapply sub_q; eauto).
  eapply glu_exp_eq_trans; [eapply exp_eq_sub_compose_typ; [exact Hτ|exact Hq|eauto]|].
  eapply glu_typ_sub_cong_sub; eauto using glu_q_id_extend.
Qed.

Lemma glu_OT_id_compose : forall Γ' σ Γ IT OT i N,
    {{ Γ' ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} -> {{ Γ ⊢ N : IT }} ->
    {{ Γ' ⊢ OT[Id,,N][σ] ≈ OT[σ,,N[σ]] : Type@i }}.
Proof.
  intros.
  assert (Hτ : {{ Γ ⊢s Id,,N : Γ, IT }}) by (eapply glu_sub_id_extend_typ; eauto).
  eapply glu_exp_eq_trans; [eapply exp_eq_sub_compose_typ; [eassumption|exact Hτ|eauto]|].
  eapply glu_typ_sub_cong_sub; eauto using glu_id_extend_compose.
Qed.
(** applications at a type convertible to a Π *)
Lemma glu_app_cong : forall Γ M M' T IT OT i N N',
    {{ Γ ⊢ M ≈ M' : T }} -> {{ Γ ⊢ T ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ N ≈ N' : IT }} -> {{ Γ ⊢ M N ≈ M' N' : OT[Id,,N] }}.
Proof. intros; eapply wf_exp_eq_app_cong; eauto using exp_eq_conv. Qed.
Lemma glu_app_typ : forall Γ M T IT OT i N,
    {{ Γ ⊢ M : T }} -> {{ Γ ⊢ T ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ N : IT }} -> {{ Γ ⊢ M N : OT[Id,,N] }}.
Proof. intros; eapply wf_app; eauto using exp_conv. Qed.

(** a type [T ≈ Π IT OT] under a substitution *)
Lemma glu_pi_sub : forall Δ σ Γ T IT OT i,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ T ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢ T[σ] ≈ Π IT[σ] OT[q σ] : Type@i }}.
Proof.
  intros. eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|].
  eapply wf_exp_eq_pi_sub; eauto.
Qed.
Lemma glu_sigma_sub : forall Δ σ Γ T IT OT i,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ T ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢ T[σ] ≈ Σ IT[σ] OT[q σ] : Type@i }}.
Proof.
  intros. eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|].
  eapply wf_exp_eq_sigma_sub; eauto.
Qed.

Lemma glu_app_sub_cong : forall Γ M M' A IT OT i Δ σ N N',
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ N' : IT[σ] }} -> {{ Δ ⊢ M[σ] N ≈ M'[σ] N' : OT[σ,,N] }}.
Proof.
  intros.
  assert ({{ Δ ⊢ N : IT[σ] }}) by eauto using glu_presup_eq_l.
  eapply exp_eq_conv; [eapply glu_app_cong; eauto using glu_exp_sub_cong, glu_pi_sub, exp_sub_typ, sub_q|].
  eapply glu_OT_q_id; eauto.
Qed.
Lemma glu_app_sub_typ : forall Γ M A IT OT i Δ σ N,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : IT[σ] }} -> {{ Δ ⊢ M[σ] N : OT[σ,,N] }}.
Proof.
  intros. eapply glu_presup_eq_l, glu_app_sub_cong; eauto using exp_eq_refl.
Qed.

Lemma glu_fst_cong : forall Γ M M' A IT OT i,
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ fst M ≈ fst M' : IT }}.
Proof. intros; eapply wf_exp_eq_fst_cong; eauto using exp_eq_conv. Qed.
Lemma glu_fst_typ : forall Γ M A IT OT i,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ fst M : IT }}.
Proof. intros; eapply wf_fst; eauto using exp_conv. Qed.
Lemma glu_snd_cong : forall Γ M M' A IT OT i,
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ snd M ≈ snd M' : OT[Id,,fst M] }}.
Proof. intros; eapply wf_exp_eq_snd_cong; eauto using exp_eq_conv. Qed.
Lemma glu_snd_typ : forall Γ M A IT OT i,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ snd M : OT[Id,,fst M] }}.
Proof. intros; eapply wf_snd; eauto using exp_conv. Qed.
Lemma glu_OT_fst_cong : forall Γ M M' A IT OT i,
    {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Γ ⊢ OT[Id,,fst M] ≈ OT[Id,,fst M'] : Type@i }}.
Proof.
  intros. eapply glu_typ_sub_cong_sub; eauto.
  assert ({{ ⊢ Γ }}) by eauto with glu_db.
  eapply wf_sub_eq_extend_cong; eauto with glu_db.
  eapply exp_eq_conv; [eapply glu_fst_cong; eauto|].
  apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto.
Qed.

(** ** PER inversions *)
Lemma glu_per_univ_inv : forall k j b R, per_univ_elem k (d_univ j) b R -> b = d_univ j /\ j < k /\ rel_iff R (per_univ j).
Proof.
  intros * H. unfold per_univ_elem in H. inversion H; subst.
  rewrite per_U_spec in *; auto.
Qed.
Lemma glu_per_nat_inv : forall k b R, per_univ_elem k d_nat b R -> b = d_nat /\ rel_iff R per_nat.
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst; auto. Qed.
Lemma glu_per_neut_inv : forall k a b0 b R, per_univ_elem k (d_neut a b0) b R ->
    exists a' b0', b = d_neut a' b0' /\ per_bot b0 b0' /\ rel_iff R per_ne.
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst; eauto. Qed.
Lemma glu_per_pi_inv : forall k a ρ B b R, per_univ_elem k (d_pi a ρ B) b R ->
  exists a' ρ' B' Rin Rout, b = d_pi a' ρ' B' /\ per_univ_elem k a a' Rin /\
    (forall c c', Rin c c' -> exists b0 b0', eval_exp B (extend_env ρ c) b0 /\ eval_exp B' (extend_env ρ' c') b0') /\
    (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' ->
                    per_univ_elem k b0 b0' (Rout c c')) /\
    (forall f f', R f f' <-> forall c c', Rin c c' -> rel_mod_app f c f' c' (Rout c c')).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. do 5 eexists; eauto. Qed.
Lemma glu_per_sigma_inv : forall k a ρ B b R, per_univ_elem k (d_sigma a ρ B) b R ->
  exists a' ρ' B' Rin Rout, b = d_sigma a' ρ' B' /\ per_univ_elem k a a' Rin /\
    (forall c c', Rin c c' -> exists b0 b0', eval_exp B (extend_env ρ c) b0 /\ eval_exp B' (extend_env ρ' c') b0') /\
    (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' ->
                    per_univ_elem k b0 b0' (Rout c c')) /\
    (forall p p', R p p' <-> rel_mod_proj p p' Rin Rout).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. do 5 eexists; eauto. Qed.
Lemma glu_per_eq_inv : forall k a m1 m2 b R, per_univ_elem k (d_eq a m1 m2) b R ->
  exists a' m1' m2' Ra, b = d_eq a' m1' m2' /\ per_univ_elem k a a' Ra /\ Ra m1 m1' /\ Ra m2 m2' /\
    rel_iff R (per_eq Ra m1 m2).
Proof. intros * H. unfold per_univ_elem in H. inversion H; subst. do 4 eexists; eauto. Qed.

Lemma glu_per_nat : forall i, per_univ_elem i d_nat d_nat per_nat.
Proof. intros; unfold per_univ_elem; constructor; intros ? ?; tauto. Qed.
Lemma glu_per_neut : forall i a b, per_bot b b -> per_univ_elem i (d_neut a b) (d_neut a b) per_ne.
Proof. intros; unfold per_univ_elem; constructor; auto; intros ? ?; tauto. Qed.

(** codomain evaluation exists *)
Lemma glu_per_pi_cod : forall i a ρ B R Rin c, per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R ->
    per_univ_elem i a a Rin -> Rin c c -> exists b, eval_exp B (extend_env ρ c) b.
Proof.
  intros * H Ha Hc. apply glu_per_pi_inv in H; glu_destruct_all.
  inversion H; subst.
  pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha H0) as Hd.
  apply Hd in Hc. destruct (H1 _ _ Hc) as [? [? []]]; eauto.
Qed.
Lemma glu_per_sigma_cod : forall i a ρ B R Rin c, per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R ->
    per_univ_elem i a a Rin -> Rin c c -> exists b, eval_exp B (extend_env ρ c) b.
Proof.
  intros * H Ha Hc. apply glu_per_sigma_inv in H; glu_destruct_all.
  inversion H; subst.
  pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ Ha H0) as Hd.
  apply Hd in Hc. destruct (H1 _ _ Hc) as [? [? []]]; eauto.
Qed.

(** * Basic properties of the gluing model *)
Ltac glu_unfold := unfold univ_glu_exp_pred, nat_glu_exp_pred, neut_glu_exp_pred, pi_glu_exp_pred,
  sigma_glu_exp_pred, eq_glu_exp_pred, univ_glu_typ_pred, nat_glu_typ_pred, neut_glu_typ_pred,
  pi_glu_typ_pred, sigma_glu_typ_pred, eq_glu_typ_pred in *.

Ltac glu_destruct_core H :=
  destruct H as [j P El Hj HP HE | P El HP HE
                | a ρ B IP IEl OP OEl Rin R P El Ha Hain Hcod HR HP HE
                | a ρ B IP IEl OP OEl Rin R P El Ha Hain Hcod HR HP HE
                | a m1 m2 IP IEl Ra R P El Ha Hain HR HP HE
                | a b P El Hb HP HE].

Lemma glu_nat_typed : forall Γ M m, glu_nat Γ M m -> {{ Γ ⊢ M : ℕ }}.
Proof. induction 1; eauto using glu_presup_eq_l. Qed.
Lemma glu_nat_per : forall Γ M m, glu_nat Γ M m -> per_nat m m.
Proof. induction 1; constructor; auto. Qed.

Lemma glu_univ_elem_per' : forall i a P El, glu_univ_elem i a P El -> exists R, per_univ_elem i a a R.
Proof.
  intros * H. unfold glu_univ_elem in H. glu_destruct_core H; eauto using per_univ_elem_univ, glu_per_nat, glu_per_neut.
Qed.

Lemma glu_typ_escape' : forall i a P El Γ A, glu_univ_elem i a P El -> P Γ A -> {{ Γ ⊢ A : Type@i }}.
Proof.
  intros * H HP0. unfold glu_univ_elem in H. glu_destruct_core H;
    apply HP in HP0; glu_unfold; glu_destruct_all; eauto using glu_presup_eq_l.
Qed.

Lemma glu_exp_escape' : forall i a P El Γ M A m, glu_univ_elem i a P El -> El Γ M A m ->
    {{ Γ ⊢ M : A }} /\ P Γ A /\ (forall j a' R, per_univ_elem j a a' R -> R m m).
Proof.
  intros * H HEl. unfold glu_univ_elem in H. glu_destruct_core H;
    apply HE in HEl; glu_unfold; glu_destruct_all.
  - split; [auto|split; [apply HP; auto|]].
    intros j' a' R' H'. apply glu_per_univ_inv in H' as [_ [_ Hiff]]. apply Hiff. eexists; eauto.
  - split; [eapply exp_conv; [eapply glu_nat_typed; eauto | apply glu_exp_eq_sym; eauto]|].
    split; [apply HP; auto|].
    intros j' a' R' H'. apply glu_per_nat_inv in H' as [_ Hiff]. apply Hiff; eapply glu_nat_per; eauto.
  - split; [auto|split; [apply HP; do 2 eexists; repeat split; eauto|]].
    intros j' a' R' H'. pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HR H') as Hd. apply Hd; auto.
  - split; [auto|split; [apply HP; do 2 eexists; repeat split; eauto|]].
    intros j' a' R' H'. pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HR H') as Hd. apply Hd; auto.
  - split; [auto|split; [apply HP; do 3 eexists; repeat split; eauto|]].
    intros j' a' R' H'. pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HR H') as Hd. apply Hd; auto.
  - subst. split; [auto|split; [apply HP; split; auto|]].
    intros j' a' R' H'. apply glu_per_neut_inv in H'; glu_destruct_all.
    match goal with Hi : rel_iff _ per_ne |- _ => apply Hi end. constructor; auto.
Qed.

Lemma glu_typ_resp_eq' : forall i a P El Γ A A', glu_univ_elem i a P El -> P Γ A ->
    {{ Γ ⊢ A ≈ A' : Type@i }} -> P Γ A'.
Proof.
  intros * H HP0 Heq. unfold glu_univ_elem in H. glu_destruct_core H;
    apply HP in HP0; apply HP; glu_unfold; glu_destruct_all;
    try (do 3 eexists; repeat split; eauto; eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|]; eauto; fail);
    try (do 2 eexists; repeat split; eauto; eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|]; eauto; fail);
    try (eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|]; eauto; fail).
  split; [eauto using glu_presup_eq_r|].
  intros Δ σ V Hσ HV. eapply glu_exp_eq_trans; [|eauto].
  eapply glu_typ_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
Qed.

Lemma glu_exp_resp_typ' : forall i a P El Γ M A A' m, glu_univ_elem i a P El -> El Γ M A m ->
    {{ Γ ⊢ A ≈ A' : Type@i }} -> El Γ M A' m.
Proof.
  intros * H HEl Heq. unfold glu_univ_elem in H. glu_destruct_core H;
    apply HE in HEl; apply HE; glu_unfold; glu_destruct_all.
  - split; [eapply exp_conv; eauto|].
    split; [eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact Heq|eassumption]|]. split; eauto.
  - split; [eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact Heq|eassumption]|]. assumption.
  - split; [eapply exp_conv; eauto|]. split; [assumption|]. do 2 eexists.
    split; [eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact Heq|eassumption]|]. repeat split; assumption.
  - split; [eapply exp_conv; eauto|]. split; [assumption|]. do 2 eexists.
    split; [eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact Heq|eassumption]|].
    repeat (split; [eassumption|]). do 2 eexists; repeat split; eassumption.
  - split; [eapply exp_conv; eauto|]. split; [assumption|]. do 3 eexists.
    split; [eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact Heq|eassumption]|]. repeat split; assumption.
  - subst. split; [split|].
    + eauto using glu_presup_eq_r.
    + intros Δ σ V Hσ HV. eapply glu_exp_eq_trans; [|eauto].
      eapply glu_typ_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
    + split; [eapply exp_conv; eauto|]. do 2 eexists; split; [reflexivity|]. split; [eassumption|].
      intros Δ σ V Hσ HV. eapply exp_eq_conv; eauto.
      eapply glu_typ_sub_cong; eauto using weakening_wf.
Qed.

(** codomain gluing exists for glued arguments *)
Lemma glu_pi_cod_glu : forall i a ρ B IP IEl OP OEl Rin R Γ N T c,
    glu_univ_elem i a IP IEl -> per_univ_elem i a a Rin ->
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) ->
    per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R ->
    IEl Γ N T c -> Rin c c /\ exists b, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b (OP c) (OEl c).
Proof.
  intros * Ha Hain Hcod HR HN.
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN) as [_ [_ Hc]]. specialize (Hc _ _ _ Hain).
  split; auto. destruct (glu_per_pi_cod _ _ _ _ _ _ _ HR Hain Hc) as [b Hb]. eauto.
Qed.
Lemma glu_sigma_cod_glu : forall i a ρ B IP IEl OP OEl Rin R Γ N T c,
    glu_univ_elem i a IP IEl -> per_univ_elem i a a Rin ->
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) ->
    per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R ->
    IEl Γ N T c -> Rin c c /\ exists b, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b (OP c) (OEl c).
Proof.
  intros * Ha Hain Hcod HR HN.
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN) as [_ [_ Hc]]. specialize (Hc _ _ _ Hain).
  split; auto. destruct (glu_per_sigma_cod _ _ _ _ _ _ _ HR Hain Hc) as [b Hb]. eauto.
Qed.

(** * Respecting term equality *)
Lemma glu_nat_resp : forall Γ M M' m, glu_nat Γ M m -> {{ Γ ⊢ M ≈ M' : ℕ }} -> glu_nat Γ M' m.
Proof.
  intros * H Heq. destruct H.
  - constructor. eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|]; eauto.
  - econstructor; [|eauto]. eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|]; eauto.
  - constructor; eauto using glu_presup_eq_r.
    intros Δ σ V Hσ HV. eapply glu_exp_eq_trans; [|eauto].
    eapply exp_eq_conv; [eapply glu_exp_sub_cong; eauto using weakening_wf, glu_exp_eq_sym|].
    eapply glu_nat_sub_typ with (i := 0); eauto using weakening_wf.
Qed.

Ltac glu_induction_core H :=
  induction H as [j P El Hj HP HE | P El HP HE
                | a ρ B IP IEl OP OEl Rin R P El Ha IHa Hain Hcod IHcod HR HP HE
                | a ρ B IP IEl OP OEl Rin R P El Ha IHa Hain Hcod IHcod HR HP HE
                | a m1 m2 IP IEl Ra R P El Ha IHa Hain HR HP HE
                | a b P El Hb HP HE].

Lemma glu_exp_resp_eq' : forall i a P El, glu_univ_elem i a P El ->
  forall Γ M M' A m, El Γ M A m -> {{ Γ ⊢ M ≈ M' : A }} -> El Γ M' A m.
Proof.
  intros i a P El H. unfold glu_univ_elem in H.
  glu_induction_core H; intros Γ M M' A m HEl Heq;
    apply HE in HEl; apply HE; glu_unfold; glu_destruct_all.
  - split; [eauto using glu_presup_eq_r|]. split; [assumption|]. split; [eauto|].
    match goal with H : glu_UG i j ?m ?P ?E, H' : ?P Γ M |- _ =>
      exists P, E; split; [exact H|]; rewrite glu_UG_spec in H by lia;
      eapply glu_typ_resp_eq'; [exact H|exact H'|]
    end.
    eapply exp_eq_conv; eauto.
  - split; [assumption|]. eapply glu_nat_resp; eauto. eapply exp_eq_conv; eauto.
  - split; [eauto using glu_presup_eq_r|]. split; [assumption|]. do 2 eexists.
    repeat (split; [eassumption|]).
    intros Δ σ N c Hσ HN.
    match goal with Happ : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> exists r, _ |- _ =>
      destruct (Happ _ _ _ _ Hσ HN) as [r [Hr HO]] end.
    exists r; split; auto.
    destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
    eapply IHcod; eauto.
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN) as [HNt _].
    eapply glu_app_sub_cong; eauto using weakening_wf, exp_eq_refl.
  - split; [eauto using glu_presup_eq_r|]. split; [assumption|]. do 2 eexists.
    repeat (split; [eassumption|]).
    match goal with HI : IEl Γ {{{ fst M }}} _ ?x, HO : OEl ?x Γ {{{ snd M }}} _ ?y,
                    H1 : eval_fst _ ?x, H2 : eval_snd _ ?y |- _ =>
      exists x, y; split; [exact H1|]; split; [exact H2|];
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HI) as [Hc [b [Hb Hgb]]];
      split; [eapply IHa; [exact HI|] | eapply glu_exp_resp_typ'; [exact Hgb| eapply IHcod; [exact Hc|exact Hb|exact HO|] |]]
    end.
    + eapply glu_fst_cong; eauto.
    + eapply glu_snd_cong; eauto.
    + eapply glu_OT_fst_cong; eauto.
  - split; [eauto using glu_presup_eq_r|]. split; [assumption|]. do 3 eexists.
    repeat (split; [eassumption|]).
    assert (Heq' : {{ Γ ⊢ M ≈ M' : Eq x x0 x1 }}) by (eapply exp_eq_conv; eauto).
    match goal with H : _ \/ _ |- _ => destruct H as [Hr | Hn] end; glu_destruct_all; subst.
    + left. do 2 eexists; split; [reflexivity|]. split; [|eauto].
      eapply glu_exp_eq_trans; [apply glu_exp_eq_sym, Heq'|eauto].
    + right. do 2 eexists; split; [reflexivity|]. split; [auto|].
      intros Δ σ V Hσ HV. eapply glu_exp_eq_trans; [|eauto].
      eapply glu_exp_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
  - subst. split; [split; assumption|]. split; [eauto using glu_presup_eq_r|].
    do 2 eexists; split; [reflexivity|]. split; [auto|].
    intros Δ σ V Hσ HV. eapply glu_exp_eq_trans; [|eauto].
    eapply glu_exp_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
Qed.

(** * Monotonicity *)
Lemma glu_sub_compose_eq : forall Γ M A Δ σ Δ' τ, {{ Γ ⊢ M : A }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢ M[σ][τ] ≈ M[σ∘τ] : A[σ∘τ] }}.
Proof. intros; apply glu_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto. Qed.

Lemma glu_app_compose_eq : forall Γ M A IT OT i Δ σ Δ' τ N,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ Π IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢s σ : Γ }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : IT[σ∘τ] }} ->
    {{ Δ' ⊢ M[σ∘τ] N ≈ M[σ][τ] N : OT[(σ∘τ),,N] }}.
Proof.
  intros.
  assert ({{ Δ' ⊢s σ∘τ : Γ }}) by eauto with glu_db.
  eapply exp_eq_conv; [eapply glu_app_cong; eauto using exp_eq_refl|].
  - eapply wf_exp_eq_sub_compose; eauto.
  - eapply glu_pi_sub; eauto.
  - eapply exp_sub_typ; eauto.
  - eapply exp_sub_typ; eauto using sub_q.
  - eapply glu_OT_q_id; eauto.
Qed.

Lemma glu_OT_sigma_sub : forall Γ M A IT OT i Δ σ,
    {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ Σ IT OT : Type@i }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} ->
    {{ Δ ⊢s σ : Γ }} ->
    {{ Δ ⊢ OT[Id,,fst M][σ] ≈ OT[σ,,fst (M[σ])] : Type@i }} /\
    {{ Δ ⊢ OT[q σ][Id,,fst (M[σ])] ≈ OT[σ,,fst (M[σ])] : Type@i }} /\
    {{ Δ ⊢ (fst M)[σ] ≈ fst (M[σ]) : IT[σ] }} /\
    {{ Δ ⊢ (snd M)[σ] ≈ snd (M[σ]) : OT[σ,,fst (M[σ])] }}.
Proof.
  intros.
  assert (HM : {{ Γ ⊢ M : Σ IT OT }}) by (eapply exp_conv; eauto).
  assert (Hf : {{ Γ ⊢ fst M : IT }}) by (eapply wf_fst; eauto).
  assert (Hfs : {{ Δ ⊢ (fst M)[σ] ≈ fst (M[σ]) : IT[σ] }}) by (eapply wf_exp_eq_fst_sub; eauto).
  assert (HMσ : {{ Δ ⊢ M[σ] : Σ IT[σ] OT[q σ] }}).
  { eapply exp_conv; [eapply wf_exp_sub; eauto|]. eapply wf_exp_eq_sigma_sub; eauto. }
  split; [|split; [|split]].
  - eapply glu_exp_eq_trans; [eapply glu_OT_id_compose; eauto|].
    eapply glu_typ_sub_cong_sub; eauto. eapply wf_sub_eq_extend_cong; eauto using sub_eq_refl.
  - eapply glu_OT_q_id; eauto. eauto using glu_presup_eq_r.
  - auto.
  - eapply wf_exp_eq_snd_sub; eauto.
Qed.

Lemma glu_nat_mono : forall Γ M m, glu_nat Γ M m -> forall Δ σ, weakening Δ Γ σ -> glu_nat Δ {{{ M[σ] }}} m.
Proof.
  induction 1; intros Δ σ Hσ; pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
  - constructor. eapply glu_exp_eq_trans; [|eapply wf_exp_eq_zero_sub; eauto].
    eapply exp_eq_conv; [eapply glu_exp_sub_cong; eauto|]. eapply glu_nat_sub_typ with (i := 0); eauto.
  - econstructor; [|eapply IHglu_nat; eauto].
    eapply glu_exp_eq_trans; [|eapply wf_exp_eq_succ_sub; eauto using glu_nat_typed].
    eapply exp_eq_conv; [eapply glu_exp_sub_cong; eauto|]. eapply glu_nat_sub_typ with (i := 0); eauto.
  - constructor; auto.
    + eapply exp_conv; [eapply wf_exp_sub; eauto|]. eapply glu_nat_sub_typ with (i := 0); eauto.
    + intros Δ' τ V Hτ HV. eapply glu_exp_eq_trans; [|eapply H1; eauto using weakening_compose].
      eapply exp_eq_conv; [eapply glu_sub_compose_eq; eauto using weakening_wf|].
      eapply glu_nat_sub_typ with (i := 0); eauto with glu_db.
Qed.

Lemma glu_mono_gen : forall i a P El, glu_univ_elem i a P El ->
  (forall Γ A Δ σ, P Γ A -> weakening Δ Γ σ -> P Δ {{{ A[σ] }}}) /\
  (forall Γ M A m Δ σ, El Γ M A m -> weakening Δ Γ σ -> El Δ {{{ M[σ] }}} {{{ A[σ] }}} m).
Proof.
  induction i as [i IHi] using lt_wf_ind. intros a P El H. unfold glu_univ_elem in H.
  glu_induction_core H; split; try (destruct IHa as [IHaT IHaE]).
  (* univ *)
  - intros * HP0 Hσ. apply HP in HP0. apply HP. glu_unfold.
    eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
    eapply glu_typ_sub_typ; eauto using weakening_wf.
  - intros * HEl Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all.
    split; [eapply wf_exp_sub; eauto|].
    split; [eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|]; eapply glu_typ_sub_typ; eauto|].
    split; [eauto|].
    match goal with H : glu_UG i j ?m ?P ?E, H' : ?P Γ M |- _ =>
      exists P, E; split; [exact H|]; rewrite glu_UG_spec in H by lia;
      eapply (IHi j Hj _ _ _ H); eauto
    end.
  (* nat *)
  - intros * HP0 Hσ. apply HP in HP0. apply HP. glu_unfold.
    eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
    eapply glu_nat_sub_typ; eauto using weakening_wf.
  - intros * HEl Hσ. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all.
    split; [|eapply glu_nat_mono; eauto].
    eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
    eapply glu_nat_sub_typ; eauto using weakening_wf.
  (* pi *)
  - intros * HP0 Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HP in HP0. apply HP. glu_unfold. glu_destruct_all.
    rename x into IT, x0 into OT.
    exists {{{ IT[σ] }}}, {{{ OT[q σ] }}}.
    split; [eapply glu_pi_sub; eauto|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply exp_sub_typ; eauto using sub_q|].
    split; [eapply IHaT; eauto|].
    intros Δ' τ N c Hτ HN. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
    assert (HN' : IEl Δ' N {{{ IT[σ∘τ] }}} c)
      by (eapply glu_exp_resp_typ'; eauto; eapply exp_eq_sub_compose_typ; eauto).
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN') as [HNt _].
    destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN') as [Hc [b [Hb Hgb]]].
    eapply glu_typ_resp_eq'; [exact Hgb| eauto using weakening_compose |].
    apply glu_exp_eq_sym. eapply glu_OT_q_extend; eauto.
  - intros * HEl Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all.
    rename x into IT, x0 into OT.
    split; [eapply wf_exp_sub; eauto|]. split; [auto|].
    exists {{{ IT[σ] }}}, {{{ OT[q σ] }}}.
    split; [eapply glu_pi_sub; eauto|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply exp_sub_typ; eauto using sub_q|].
    split; [eapply IHaT; eauto|].
    split; intros Δ' τ N c Hτ HN; pose proof (weakening_wf _ _ _ Hτ) as Hτ';
      (assert (HN' : IEl Δ' N {{{ IT[σ∘τ] }}} c)
        by (eapply glu_exp_resp_typ'; eauto; eapply exp_eq_sub_compose_typ; eauto));
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN') as [HNt _];
      destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN') as [Hc [b [Hb Hgb]]].
    + eapply glu_typ_resp_eq'; [exact Hgb| eauto using weakening_compose |].
      apply glu_exp_eq_sym. eapply glu_OT_q_extend; eauto.
    + match goal with Happ : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> exists r, _ |- _ =>
        destruct (Happ _ _ _ _ (weakening_compose _ _ _ _ _ Hσ Hτ) HN') as [r [Hr HO]] end.
      exists r; split; auto.
      eapply glu_exp_resp_typ'; [exact Hgb| |apply glu_exp_eq_sym; eapply glu_OT_q_extend; eauto].
      eapply glu_exp_resp_eq'; [exact Hgb|exact HO|].
      eapply glu_app_compose_eq; eauto.
  (* sigma *)
  - intros * HP0 Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HP in HP0. apply HP. glu_unfold. glu_destruct_all.
    rename x into IT, x0 into OT.
    exists {{{ IT[σ] }}}, {{{ OT[q σ] }}}.
    split; [eapply glu_sigma_sub; eauto|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply exp_sub_typ; eauto using sub_q|].
    split; [eapply IHaT; eauto|].
    intros Δ' τ N c Hτ HN. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
    assert (HN' : IEl Δ' N {{{ IT[σ∘τ] }}} c)
      by (eapply glu_exp_resp_typ'; eauto; eapply exp_eq_sub_compose_typ; eauto).
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN') as [HNt _].
    destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN') as [Hc [b [Hb Hgb]]].
    eapply glu_typ_resp_eq'; [exact Hgb| eauto using weakening_compose |].
    apply glu_exp_eq_sym. eapply glu_OT_q_extend; eauto.
  - intros * HEl Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all.
    rename x into IT, x0 into OT.
    split; [eapply wf_exp_sub; eauto|]. split; [auto|].
    exists {{{ IT[σ] }}}, {{{ OT[q σ] }}}.
    split; [eapply glu_sigma_sub; eauto|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply exp_sub_typ; eauto using sub_q|].
    split; [eapply IHaT; eauto|].
    split.
    + intros Δ' τ N c Hτ HN. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
      assert (HN' : IEl Δ' N {{{ IT[σ∘τ] }}} c)
        by (eapply glu_exp_resp_typ'; eauto; eapply exp_eq_sub_compose_typ; eauto).
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN') as [HNt _].
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN') as [Hc [b [Hb Hgb]]].
      eapply glu_typ_resp_eq'; [exact Hgb| eauto using weakening_compose |].
      apply glu_exp_eq_sym. eapply glu_OT_q_extend; eauto.
    + match goal with HM : wf_exp Γ A M, HA : wf_exp_eq Γ (a_typ i) A (a_sigma IT OT),
                      HIT : wf_exp Γ (a_typ i) IT, HOT : wf_exp (IT :: Γ) (a_typ i) OT |- _ =>
        destruct (glu_OT_sigma_sub _ _ _ _ _ _ _ _ HM HA HIT HOT Hσ') as [E1 [E2 [E3 E4]]] end.
      match goal with HI : IEl Γ {{{ fst M }}} _ ?x, HO : OEl ?x Γ {{{ snd M }}} _ ?y,
                      H1 : eval_fst _ ?x, H2 : eval_snd _ ?y |- _ =>
        exists x, y; split; [exact H1|]; split; [exact H2|];
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HI) as [Hc [b [Hb Hgb]]];
        split; [eapply glu_exp_resp_eq'; [exact Ha| eapply IHaE; [exact HI|exact Hσ] | exact E3]|]
      end.
      eapply glu_exp_resp_typ'; [exact Hgb| |eapply glu_exp_eq_trans; [exact E1| apply glu_exp_eq_sym; exact E2]].
      eapply glu_exp_resp_eq'; [exact Hgb| eapply (proj2 (IHcod _ _ Hc Hb)); eauto|].
      eapply exp_eq_conv; [exact E4|]. apply glu_exp_eq_sym; exact E1.
  (* eq *)
  - intros * HP0 Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HP in HP0. apply HP. glu_unfold. glu_destruct_all.
    rename x into A1, x0 into M1, x1 into M2.
    match goal with H : IEl Γ M1 A1 m1 |- _ => pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha H) as [HM1 _] end.
    match goal with H : IEl Γ M2 A1 m2 |- _ => pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha H) as [HM2 _] end.
    exists {{{ A1[σ] }}}, {{{ M1[σ] }}}, {{{ M2[σ] }}}.
    split; [eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|]; eapply wf_exp_eq_eq_sub; eauto|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply IHaT; eauto|].
    split; eapply IHaE; eauto.
  - intros * HEl Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all.
    rename x into A1, x0 into M1, x1 into M2.
    match goal with H : IEl Γ M1 A1 m1 |- _ => pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha H) as [HM1 _] end.
    match goal with H : IEl Γ M2 A1 m2 |- _ => pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha H) as [HM2 _] end.
    assert (HEqσ : {{ Δ ⊢ (Eq A1 M1 M2)[σ] ≈ Eq A1[σ] M1[σ] M2[σ] : Type@i }}) by (eapply wf_exp_eq_eq_sub; eauto).
    split; [eapply wf_exp_sub; eauto|]. split; [auto|].
    exists {{{ A1[σ] }}}, {{{ M1[σ] }}}, {{{ M2[σ] }}}.
    split; [eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|]; exact HEqσ|].
    split; [eapply exp_sub_typ; eauto|].
    split; [eapply IHaT; eauto|].
    split; [eapply IHaE; eauto|].
    split; [eapply IHaE; eauto|].
    match goal with H : _ \/ _ |- _ => destruct H as [Hr | Hn] end; glu_destruct_all; subst.
    + left. rename x0 into N.
      match goal with H : IEl Γ N A1 _ |- _ => pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha H) as [HN _] end.
      do 2 eexists; split; [reflexivity|].
      split; [|split; [eapply IHaE; eauto|split; eapply glu_exp_sub_cong; eauto]].
      eapply exp_eq_conv; [|exact HEqσ].
      eapply glu_exp_eq_trans; [eapply glu_exp_sub_cong; eauto|].
      eapply exp_eq_conv; [eapply wf_exp_eq_refl_sub; eauto|].
      eapply glu_typ_sub_cong; eauto.
      eapply wf_exp_eq_eq_cong; eauto using exp_eq_refl, glu_exp_eq_sym.
    + right. do 2 eexists; split; [reflexivity|]. split; [auto|].
      intros Δ' τ V Hτ HV. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
      assert (HEqt : {{ Γ ⊢ Eq A1 M1 M2 : Type@i }}) by eauto using glu_presup_eq_r.
      eapply exp_eq_conv; [eapply glu_exp_eq_trans; [|match goal with H : forall (Δ : ctx) (σ : sub) (V : ne), _ |- _ => eapply H; eauto using weakening_compose end]|].
      * eapply exp_eq_conv; [eapply glu_sub_compose_eq; eauto|].
        eapply glu_typ_sub_cong; eauto with glu_db.
      * eapply glu_exp_eq_trans; [eapply glu_compose_typ; eauto|].
        eapply glu_typ_sub_cong; eauto.
  (* neut *)
  - intros * HP0 Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HP in HP0. apply HP. glu_unfold. glu_destruct_all.
    split; [eapply exp_sub_typ; eauto|].
    intros Δ' τ V Hτ HV. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
    eapply glu_exp_eq_trans; [|match goal with H : forall (Δ : ctx) (σ : sub) (V : ne), _ |- _ => eapply H; eauto using weakening_compose end].
    eapply exp_eq_sub_compose_typ; eauto.
  - intros * HEl Hσ. pose proof (weakening_wf _ _ _ Hσ) as Hσ'. apply HE in HEl. apply HE. glu_unfold. glu_destruct_all. subst.
    split; [split|].
    + eapply exp_sub_typ; eauto.
    + intros Δ' τ V Hτ HV. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
      eapply glu_exp_eq_trans; [|match goal with H : forall (Δ : ctx) (σ : sub) (V : ne), _ |- _ => eapply H; eauto using weakening_compose end].
      eapply exp_eq_sub_compose_typ; eauto.
    + split; [eapply wf_exp_sub; eauto|].
      do 2 eexists; split; [reflexivity|]. split; [auto|].
      intros Δ' τ V Hτ HV. pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
      eapply exp_eq_conv; [eapply glu_exp_eq_trans; [|match goal with H : forall (Δ : ctx) (σ : sub) (V : ne), _ |- _ => eapply H; eauto using weakening_compose end]|].
      * eapply glu_sub_compose_eq; eauto.
      * eapply glu_compose_typ; eauto.
Qed.

(** * Realizability *)
Lemma glu_typ_mono' : forall i a P El Γ A Δ σ, glu_univ_elem i a P El -> P Γ A -> weakening Δ Γ σ ->
    P Δ {{{ A[σ] }}}.
Proof. intros * H; eapply glu_mono_gen in H; destruct H as [H _]; eauto. Qed.
Lemma glu_exp_mono' : forall i a P El Γ M A m Δ σ, glu_univ_elem i a P El -> El Γ M A m -> weakening Δ Γ σ ->
    El Δ {{{ M[σ] }}} {{{ A[σ] }}} m.
Proof. intros * H; eapply glu_mono_gen in H; destruct H as [_ H]; eauto. Qed.

Lemma glu_OT_extend_compose : forall Δ σ Γ IT OT i N Δ' τ,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ IT : Type@i }} -> {{ Γ, IT ⊢ OT : Type@i }} -> {{ Δ ⊢ N : IT[σ] }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢ OT[σ,,N][τ] ≈ OT[(σ∘τ),,N[τ]] : Type@i }}.
Proof.
  intros. eapply glu_exp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto using glu_extend_typ|].
  eapply glu_typ_sub_cong_sub; eauto. eapply wf_sub_eq_extend_compose; eauto.
Qed.

Definition glu_reflects (a : domain) (P : glu_typ_pred) (El : glu_exp_pred) : Prop :=
  forall Γ M A v, P Γ A -> {{ Γ ⊢ M : A }} -> per_bot v v ->
     (forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : A[σ] }}) ->
     El Γ M A (d_neut a v).

Lemma glu_var_glu : forall i a0 IP IEl Γ IT Δ σ,
  glu_univ_elem i a0 IP IEl -> glu_reflects a0 IP IEl ->
  IP Γ IT -> weakening Δ Γ σ ->
  IEl (a_sub IT σ :: Δ) {{{ #0 }}} {{{ IT[σ∘Wk] }}} (d_neut a0 (d_var (length Δ))) /\
  weakening (a_sub IT σ :: Δ) Γ {{{ σ∘Wk }}}.
Proof.
  intros * Ha Hrefl HIT Hσ.
  pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
  pose proof (glu_typ_escape' _ _ _ _ _ _ Ha HIT) as HITt.
  assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (Hext : {{ ⊢ Δ, IT[σ] }}) by eauto with glu_db.
  assert (Hw : weakening (a_sub IT σ :: Δ) Γ {{{ σ∘Wk }}}) by (eapply weakening_compose; eauto using weakening_wk).
  split; [|exact Hw].
  assert (HWk : {{ Δ, IT[σ] ⊢s Wk : Δ }}) by eauto with glu_db.
  apply Hrefl.
  - eapply glu_typ_mono'; eauto.
  - eapply glu_typ_conv_sub_compose; eauto using glu_var0_typ.
  - apply per_bot_var.
  - intros Δ' τ V Hτ HV. inversion HV; subst.
    pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
    pose proof (weakening_length _ _ _ Hτ) as Hlen. simpl in Hlen.
    pose proof (weakening_var _ _ _ 0 {{{ IT[σ][Wk] }}} Hτ ltac:(constructor)) as Hv.
    simpl in Hv. replace (length Δ' - S (length Δ) + 0) with (length Δ' - length Δ - 1) in Hv by lia.
    eapply exp_eq_conv; [exact Hv|].
    eapply glu_typ_sub_cong; eauto. eapply exp_eq_sub_compose_typ; eauto.
Qed.

Lemma glu_nat_readback : forall Γ M m, glu_nat Γ M m -> forall Δ σ (W : nf), weakening Δ Γ σ ->
    read_nf (length Δ) (d_dom d_nat m) W -> {{ Δ ⊢ M[σ] ≈ W : ℕ }}.
Proof.
  induction 1; intros Δ σ W Hσ HW; pose proof (weakening_wf _ _ _ Hσ) as Hσ'; inversion HW; subst; simpl.
  - eapply glu_exp_eq_trans; [|eapply wf_exp_eq_zero_sub; eauto].
    eapply exp_eq_conv; [eapply glu_exp_sub_cong; eauto|]. eapply glu_nat_sub_typ with (i := 0); eauto.
  - eapply glu_exp_eq_trans; [|eapply wf_exp_eq_succ_cong; eapply IHglu_nat; eauto].
    eapply glu_exp_eq_trans; [|eapply wf_exp_eq_succ_sub; eauto using glu_nat_typed].
    eapply exp_eq_conv; [eapply glu_exp_sub_cong; eauto|]. eapply glu_nat_sub_typ with (i := 0); eauto.
  - eauto.
Qed.

Lemma glu_realize_gen : forall i a P El, glu_univ_elem i a P El ->
  (forall Γ A Δ σ (W : nf), P Γ A -> weakening Δ Γ σ -> read_typ (length Δ) a W -> {{ Δ ⊢ A[σ] ≈ W : Type@i }}) /\
  (forall Γ M A m Δ σ (W : nf), El Γ M A m -> weakening Δ Γ σ -> read_nf (length Δ) (d_dom a m) W ->
      {{ Δ ⊢ M[σ] ≈ W : A[σ] }}) /\
  glu_reflects a P El.
Proof.
  induction i as [i IHi] using lt_wf_ind. intros a P El H. unfold glu_univ_elem in H.
  glu_induction_core H;
    try (destruct IHa as [IHa1 [IHa2 IHa3]]).
  (* univ *)
  - split; [|split].
    + intros * HP0 Hσ HW. apply HP in HP0. glu_unfold. inversion HW; subst. simpl.
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
      eapply glu_typ_sub_typ; eauto using weakening_wf.
    + intros * HEl Hσ HW. apply HE in HEl. glu_unfold. glu_destruct_all. inversion HW; subst.
      pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      match goal with H : glu_UG i j ?m ?P ?E, H' : ?P Γ M |- _ =>
        rewrite glu_UG_spec in H by lia;
        destruct (IHi j Hj _ _ _ H) as [IHj _]; specialize (IHj _ _ _ _ _ H' Hσ ltac:(eassumption))
      end.
      eapply exp_eq_conv; [exact IHj|]. apply glu_exp_eq_sym.
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|]. eapply glu_typ_sub_typ; eauto.
    + intros Γ M A v HP0 HM Hv Hrb. apply HP in HP0. glu_unfold. apply HE. glu_unfold.
      split; [auto|]. split; [auto|]. split; [eexists; apply glu_per_neut; auto|].
      exists (neut_glu_typ_pred j v), (neut_glu_exp_pred j v). rewrite glu_UG_spec by lia.
      split; [econstructor; eauto; intros ? ?; reflexivity|].
      unfold neut_glu_typ_pred. split; [eapply exp_conv; eauto|].
      intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
      eapply glu_typ_sub_typ; eauto using weakening_wf.
  (* nat *)
  - split; [|split].
    + intros * HP0 Hσ HW. apply HP in HP0. glu_unfold. inversion HW; subst. simpl.
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
      eapply glu_nat_sub_typ; eauto using weakening_wf.
    + intros * HEl Hσ HW. apply HE in HEl. glu_unfold. glu_destruct_all.
      pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      eapply exp_eq_conv; [eapply glu_nat_readback; eauto|]. apply glu_exp_eq_sym.
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|]. eapply glu_nat_sub_typ; eauto.
    + intros Γ M A v HP0 HM Hv Hrb. apply HP in HP0. glu_unfold. apply HE. glu_unfold.
      split; [auto|]. constructor; auto.
      * eapply exp_conv; eauto.
      * intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
        eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto using weakening_wf|].
        eapply glu_nat_sub_typ with (i := i); eauto using weakening_wf.
  (* pi *)
  - split; [|split].
    + intros Γ A Δ σ W HP0 Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HP in HP0. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT.
      inversion HW; subst; simpl;
      match goal with H1 : read_typ _ a ?A0, H3 : eval_exp B _ ?b, H4 : read_typ (S _) ?b ?W' |- _ =>
        rename H1 into HrA, H3 into Hb, H4 into HrB end.
      match goal with HIT : IP Γ IT |- _ => destruct (glu_var_glu _ _ _ _ _ _ _ _ Ha IHa3 HIT Hσ) as [Hv Hw] end.
      destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR Hv) as [Hc [b' [Hb' Hgb]]].
      pose proof (eval_exp_det _ _ _ _ Hb Hb'); subst b'.
      destruct (IHcod _ _ Hc Hb) as [IHc1 _].
      assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
      assert (HΔ1 : {{ ⊢ Δ, IT[σ] }}) by eauto with glu_db.
      assert (HOTq : {{ Δ, IT[σ] ⊢ OT[q σ] : Type@i }}) by (eapply exp_sub_typ; eauto using sub_q).
      assert (HOP : OP (d_neut a (d_var (length Δ))) (a_sub IT σ :: Δ) {{{ OT[q σ] }}}).
      { match goal with HK : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> OP c Δ _ |- _ =>
          exact (HK _ _ _ _ Hw Hv) end. }
      pose proof (IHc1 _ _ _ _ _ HOP (weakening_id _ HΔ1) HrB) as Heq'.
      eapply glu_exp_eq_trans; [eapply glu_pi_sub; eauto|].
      eapply wf_exp_eq_pi_cong; [exact HITσ | eapply IHa1; eauto |].
      eapply glu_exp_eq_trans; [apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HOTq|exact Heq'].
    + intros Γ M A f Δ σ W HEl Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HE in HEl. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT.
      inversion HW; subst; simpl;
      match goal with H1 : read_typ _ a ?A0, H2 : eval_app f _ ?m', H3 : eval_exp B _ ?b, H4 : read_nf (S _) (d_dom ?b ?m') ?W' |- _ =>
        rename H1 into HrA, H2 into Happ, H3 into Hb, H4 into HrW end.
      match goal with HIT : IP Γ IT |- _ => destruct (glu_var_glu _ _ _ _ _ _ _ _ Ha IHa3 HIT Hσ) as [Hv Hw] end.
      destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR Hv) as [Hc [b' [Hb' Hgb]]].
      pose proof (eval_exp_det _ _ _ _ Hb Hb'); subst b'.
      destruct (IHcod _ _ Hc Hb) as [_ [IHc2 _]].
      assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
      assert (HΔ1 : {{ ⊢ Δ, IT[σ] }}) by eauto with glu_db.
      assert (HWk : {{ Δ, IT[σ] ⊢s Wk : Δ }}) by eauto with glu_db.
      assert (HOTq : {{ Δ, IT[σ] ⊢ OT[q σ] : Type@i }}) by (eapply exp_sub_typ; eauto using sub_q).
      assert (HMσ : {{ Δ ⊢ M[σ] : Π IT[σ] OT[q σ] }}).
      { eapply exp_conv; [eapply wf_exp_sub; eauto|]. eapply glu_pi_sub; eauto. }
      match goal with HApp : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> exists r, _ |- _ =>
        destruct (HApp _ _ _ _ Hw Hv) as [r [Hr HO]] end.
      pose proof (eval_app_det _ _ _ _ Hr Happ); subst r.
      pose proof (IHc2 _ _ _ _ _ _ _ HO (weakening_id _ HΔ1) HrW) as Heq'.
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Hgb HO) as [HOt _].
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha Hv) as [Hvt _].
      match type of HrW with read_nf _ _ ?W' => assert (Hbody : {{ Δ, IT[σ] ⊢ M[σ][Wk] #0 ≈ W' : OT[q σ] }}) end.
      { eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; eapply glu_app_compose_eq; eauto|].
        eapply exp_eq_conv; [|eapply exp_eq_sub_id_typ; exact HOTq].
        eapply glu_exp_eq_trans; [|exact Heq'].
        apply glu_exp_eq_sym. eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; exact HOt|].
        apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HOTq. }
      eapply exp_eq_conv; [|apply glu_exp_eq_sym; eapply glu_pi_sub; eauto].
      eapply glu_exp_eq_trans; [eapply wf_exp_eq_pi_eta; eauto|].
      eapply wf_exp_eq_fn_cong; [exact HITσ| eapply IHa1; eauto| exact Hbody].
    + intros Γ M A v HP0 HM Hv Hrb. apply HP in HP0. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT.
      apply HE. glu_unfold.
      split; [auto|].
      split; [destruct (per_univ_elem_realize _ _ _ _ HR) as [_ [Hr2 _]]; apply Hr2; auto|].
      exists IT, OT. repeat (split; [eassumption|]).
      intros Δ σ N c Hσ HN. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
      destruct (IHcod _ _ Hc Hb) as [_ [_ IHc3]].
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HN) as [HNt _].
      assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
      assert (HOTq : {{ Δ, IT[σ] ⊢ OT[q σ] : Type@i }}) by (eapply exp_sub_typ; eauto using sub_q).
      assert (HMσ : {{ Δ ⊢ M[σ] : Π IT[σ] OT[q σ] }}).
      { eapply exp_conv; [eapply wf_exp_sub; eauto|]. eapply glu_pi_sub; eauto. }
      exists (d_neut b (d_app v (d_dom a c))). split; [econstructor; eauto|].
      apply IHc3.
      * match goal with HK : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> OP c Δ _ |- _ =>
          exact (HK _ _ _ _ Hσ HN) end.
      * eapply glu_app_sub_typ; eauto.
      * intros s. destruct (Hv s) as [V [HV _]].
        destruct (per_univ_elem_realize _ _ _ _ Hain) as [_ [_ Hr3]]. destruct (Hr3 _ _ Hc s) as [N' [HN' _]].
        exists (ne_app V N'); split; constructor; auto.
      * intros Δ' τ V' Hτ HV'. inversion HV'; subst; simpl;
        match goal with H1 : read_ne _ v ?V0, H2 : read_nf _ (d_dom a c) ?N0 |- _ => rename H1 into HV, H2 into HN', V0 into V, N0 into N' end.
        pose proof (weakening_wf _ _ _ Hτ) as Hτ'.
        assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by eauto with glu_db.
        assert (HNτ : {{ Δ' ⊢ N[τ] : IT[σ∘τ] }}) by (eapply glu_typ_conv_sub_compose; eauto using wf_exp_sub).
        assert (E1 : {{ Δ' ⊢ (M[σ] N)[τ] ≈ M[σ][τ] N[τ] : OT[q σ][τ,,N[τ]] }}).
        { eapply wf_exp_eq_app_sub; eauto. }
        assert (T1 : {{ Δ' ⊢ OT[q σ][τ,,N[τ]] ≈ OT[(σ∘τ),,N[τ]] : Type@i }}) by (eapply glu_OT_q_extend; eauto).
        assert (E2 : {{ Δ' ⊢ M[σ][τ] N[τ] ≈ V N' : OT[(σ∘τ),,N[τ]] }}).
        { eapply exp_eq_conv; [eapply glu_app_cong with (T := {{{ A[σ∘τ] }}})|eapply glu_OT_q_id; eauto].
          - eapply glu_exp_eq_trans; [eapply glu_sub_compose_eq; eauto|].
            eapply Hrb; eauto using weakening_compose.
          - eapply glu_pi_sub; eauto.
          - eapply exp_sub_typ; eauto.
          - eapply exp_sub_typ; eauto using sub_q.
          - eapply exp_eq_conv; [eapply IHa2; eauto|]. eapply exp_eq_sub_compose_typ; eauto. }
        assert (T2 : {{ Δ' ⊢ OT[σ,,N][τ] ≈ OT[(σ∘τ),,N[τ]] : Type@i }}) by (eapply glu_OT_extend_compose; eauto).
        eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact T2].
        eapply glu_exp_eq_trans; [eapply exp_eq_conv; [exact E1|exact T1]|exact E2].
  (* sigma *)
  - split; [|split].
    + intros Γ A Δ σ W HP0 Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HP in HP0. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT.
      inversion HW; subst; simpl;
      match goal with H1 : read_typ _ a ?A0, H3 : eval_exp B _ ?b, H4 : read_typ (S _) ?b ?W' |- _ =>
        rename H1 into HrA, H3 into Hb, H4 into HrB end.
      match goal with HIT : IP Γ IT |- _ => destruct (glu_var_glu _ _ _ _ _ _ _ _ Ha IHa3 HIT Hσ) as [Hv Hw] end.
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR Hv) as [Hc [bv [Hbv Hgb]]].
      pose proof (eval_exp_det _ _ _ _ Hb Hbv); subst bv.
      destruct (IHcod _ _ Hc Hb) as [IHc1 _].
      assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
      assert (HΔ1 : {{ ⊢ Δ, IT[σ] }}) by eauto with glu_db.
      assert (HOTq : {{ Δ, IT[σ] ⊢ OT[q σ] : Type@i }}) by (eapply exp_sub_typ; eauto using sub_q).
      assert (HOP : OP (d_neut a (d_var (length Δ))) (a_sub IT σ :: Δ) {{{ OT[q σ] }}}).
      { match goal with HK : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> OP c Δ _ |- _ =>
          exact (HK _ _ _ _ Hw Hv) end. }
      pose proof (IHc1 _ _ _ _ _ HOP (weakening_id _ HΔ1) HrB) as Heq'.
      eapply glu_exp_eq_trans; [eapply glu_sigma_sub; eauto|].
      eapply wf_exp_eq_sigma_cong; [exact HITσ | eapply IHa1; eauto |].
      eapply glu_exp_eq_trans; [apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HOTq|exact Heq'].
    + intros Γ M A p Δ σ W HEl Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HE in HEl. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT, x1 into x, x2 into y.
      inversion HW; subst; simpl;
      match goal with H1 : read_typ _ a ?A0, H3 : eval_exp B (extend_env ρ (d_neut a (d_var _))) ?b,
                      H4 : read_typ (S _) ?b ?W', H5 : eval_fst p ?x', H6 : eval_snd p ?y',
                      H7 : eval_exp B (extend_env ρ ?x') ?b2, H8 : read_nf _ (d_dom a ?x') ?M1,
                      H9 : read_nf _ (d_dom ?b2 ?y') ?N1 |- _ =>
        rename H1 into HrA, H3 into Hb, H4 into HrB, H5 into Hfst, H6 into Hsnd, H7 into Hbx, H8 into HrM1, H9 into HrN1
      end.
      match goal with H1 : eval_fst p x, H2 : eval_fst p ?x' |- _ =>
        pose proof (eval_fst_det _ _ _ H1 H2); subst x' end.
      match goal with H1 : eval_snd p y, H2 : eval_snd p ?y' |- _ =>
        pose proof (eval_snd_det _ _ _ H1 H2); subst y' end.
      match goal with HIT : IP Γ IT |- _ => destruct (glu_var_glu _ _ _ _ _ _ _ _ Ha IHa3 HIT Hσ) as [Hv Hw] end.
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR Hv) as [Hc [bv [Hbv Hgb]]].
      pose proof (eval_exp_det _ _ _ _ Hb Hbv); subst bv.
      destruct (IHcod _ _ Hc Hb) as [IHc1 _].
      assert (HITσ : {{ Δ ⊢ IT[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
      assert (HΔ1 : {{ ⊢ Δ, IT[σ] }}) by eauto with glu_db.
      assert (HOTq : {{ Δ, IT[σ] ⊢ OT[q σ] : Type@i }}) by (eapply exp_sub_typ; eauto using sub_q).
      assert (HOP : OP (d_neut a (d_var (length Δ))) (a_sub IT σ :: Δ) {{{ OT[q σ] }}}).
      { match goal with HK : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> OP c Δ _ |- _ =>
          exact (HK _ _ _ _ Hw Hv) end. }
      pose proof (IHc1 _ _ _ _ _ HOP (weakening_id _ HΔ1) HrB) as Heq'.
      match goal with HI : IEl Γ {{{ fst M }}} IT x |- _ => rename HI into HIx end.
      match goal with HO : OEl x Γ {{{ snd M }}} _ y |- _ => rename HO into HOy end.
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx) as [Hcx [bx [Hbx' Hgbx]]].
      pose proof (eval_exp_det _ _ _ _ Hbx Hbx'); subst bx.
      destruct (IHcod _ _ Hcx Hbx) as [_ [IHx2 _]].
      pose proof (IHx2 _ _ _ _ _ _ _ HOy Hσ HrN1) as Hsnd'.
      pose proof (IHa2 _ _ _ _ _ _ _ HIx Hσ HrM1) as Hfst'.
      match goal with HM : wf_exp Γ A M, HA : wf_exp_eq Γ (a_typ i) A (a_sigma IT OT),
                      HIT : wf_exp Γ (a_typ i) IT, HOT : wf_exp (IT :: Γ) (a_typ i) OT |- _ =>
        destruct (glu_OT_sigma_sub _ _ _ _ _ _ _ _ HM HA HIT HOT Hσ') as [E1 [E2 [E3 E4]]] end.
      assert (HMσ : {{ Δ ⊢ M[σ] : Σ IT[σ] OT[q σ] }}).
      { eapply exp_conv; [eapply wf_exp_sub; eauto|]. eapply glu_sigma_sub; eauto. }
      eapply exp_eq_conv; [|apply glu_exp_eq_sym; eapply glu_sigma_sub; eauto].
      eapply glu_exp_eq_trans; [eapply wf_exp_eq_sigma_eta; eauto|].
      eapply wf_exp_eq_pair_cong; [exact HITσ| eapply IHa1; eauto| | |].
      * eapply glu_exp_eq_trans; [apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HOTq|exact Heq'].
      * eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact E3|exact Hfst'].
      * eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact E2].
        eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact E4|].
        eapply exp_eq_conv; [exact Hsnd'|exact E1].
    + intros Γ M A v HP0 HM Hv Hrb. apply HP in HP0. glu_unfold. glu_destruct_all. rename x into IT, x0 into OT.
      apply HE. glu_unfold.
      split; [auto|].
      split; [destruct (per_univ_elem_realize _ _ _ _ HR) as [_ [Hr2 _]]; apply Hr2; auto|].
      exists IT, OT. repeat (split; [eassumption|]).
      assert (HΓ : {{ ⊢ Γ }}) by eauto with glu_db.
      match goal with HA : wf_exp_eq Γ (a_typ i) A (a_sigma IT OT),
                      HIT : wf_exp Γ (a_typ i) IT, HOT : wf_exp (IT :: Γ) (a_typ i) OT |- _ =>
        rename HA into HAΣ, HIT into HITt, HOT into HOTt end.
      assert (Hfst : IEl Γ {{{ fst M }}} IT (d_neut a (d_fst v))).
      { apply IHa3; [assumption| eapply glu_fst_typ; eauto | |].
        - intros s. destruct (Hv s) as [V [HV1 HV2]]. exists (ne_fst V); split; constructor; auto.
        - intros Δ σ V' Hσ HV'. inversion HV'; subst.
          pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
          destruct (glu_OT_sigma_sub _ _ _ _ _ _ _ _ HM HAΣ HITt HOTt Hσ') as [E1 [E2 [E3 E4]]].
          eapply glu_exp_eq_trans; [exact E3|]. simpl.
          eapply glu_fst_cong; [eapply Hrb; eauto|eapply glu_sigma_sub; eauto|eapply exp_sub_typ; eauto|].
          eapply exp_sub_typ; eauto using sub_q. }
      destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR Hfst) as [Hc [b [Hb Hgb]]].
      destruct (IHcod _ _ Hc Hb) as [_ [_ IHc3]].
      exists (d_neut a (d_fst v)), (d_neut b (d_snd v)).
      split; [constructor|]. split; [econstructor; eauto|]. split; [exact Hfst|].
      apply IHc3.
      * assert (Hfst' : IEl Γ {{{ fst M }}} {{{ IT[Id] }}} (d_neut a (d_fst v))).
        { eapply glu_exp_resp_typ'; eauto. apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto. }
        match goal with HK : forall Δ σ N c, weakening Δ Γ σ -> IEl Δ N _ c -> OP c Δ _ |- _ =>
          exact (HK _ _ _ _ (weakening_id _ HΓ) Hfst') end.
      * eapply glu_snd_typ; eauto.
      * intros s. destruct (Hv s) as [V [HV1 HV2]]. exists (ne_snd V); split; constructor; auto.
      * intros Δ σ V' Hσ HV'. inversion HV'; subst.
        pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
        destruct (glu_OT_sigma_sub _ _ _ _ _ _ _ _ HM HAΣ HITt HOTt Hσ') as [E1 [E2 [E3 E4]]].
        eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact E1].
        eapply glu_exp_eq_trans; [exact E4|]. simpl.
        eapply exp_eq_conv; [|exact E2].
        eapply glu_snd_cong; [eapply Hrb; eauto|eapply glu_sigma_sub; eauto|eapply exp_sub_typ; eauto|].
        eapply exp_sub_typ; eauto using sub_q.
  (* eq *)
  - split; [|split].
    + intros Γ A Δ σ W HP0 Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HP in HP0. glu_unfold. glu_destruct_all. rename x into A1, x0 into M1, x1 into M2.
      inversion HW; subst; simpl.
      match goal with H1 : IEl Γ M1 A1 m1 |- _ => rename H1 into HIM1 end.
      match goal with H1 : IEl Γ M2 A1 m2 |- _ => rename H1 into HIM2 end.
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIM1) as [HM1 _].
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIM2) as [HM2 _].
      eapply glu_exp_eq_trans; [eapply glu_typ_sub_cong; eauto|].
      eapply glu_exp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto|].
      eapply wf_exp_eq_eq_cong; [eapply IHa1; eauto| eapply IHa2; eauto| eapply IHa2; eauto].
    + intros Γ M A n Δ σ W HEl Hσ HW. pose proof (weakening_wf _ _ _ Hσ) as Hσ'.
      apply HE in HEl. glu_unfold. glu_destruct_all. rename x into A1, x0 into M1, x1 into M2.
      match goal with H1 : IEl Γ M1 A1 m1 |- _ => rename H1 into HIM1 end.
      match goal with H1 : IEl Γ M2 A1 m2 |- _ => rename H1 into HIM2 end.
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIM1) as [HM1 _].
      pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIM2) as [HM2 _].
      match goal with H1 : wf_exp_eq Γ (a_typ i) A (a_eq A1 M1 M2) |- _ => rename H1 into HAeq end.
      assert (HA1 : {{ Γ ⊢ A1 : Type@i }}) by assumption.
      assert (T1 : {{ Δ ⊢ A[σ] ≈ (Eq A1 M1 M2)[σ] : Type@i }}) by (eapply glu_typ_sub_cong; eauto).
      match goal with H : _ \/ _ |- _ => destruct H as [Hr | Hn] end; glu_destruct_all; subst.
      * rename x into n', x0 into N.
        match goal with H1 : IEl Γ N A1 n' |- _ => rename H1 into HIN end.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIN) as [HN _].
        inversion HW; subst; simpl.
        eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact T1].
        eapply glu_exp_eq_trans; [eapply glu_exp_sub_cong; eauto|].
        assert (T2 : {{ Δ ⊢ (Eq A1 N N)[σ] ≈ (Eq A1 M1 M2)[σ] : Type@i }}).
        { eapply glu_typ_sub_cong; eauto. eapply wf_exp_eq_eq_cong; eauto using exp_eq_refl, glu_exp_eq_sym. }
        eapply exp_eq_conv; [|exact T2].
        eapply glu_exp_eq_trans; [eapply wf_exp_eq_refl_sub; eauto|].
        eapply exp_eq_conv; [|apply glu_exp_eq_sym; eapply wf_exp_eq_eq_sub; eauto].
        eapply wf_exp_eq_refl_cong; [eapply IHa1; eauto|eapply IHa2; eauto].
      * inversion HW; subst; simpl.
        eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact T1]. eauto.
    + intros Γ M A v HP0 HM Hv Hrb. apply HP in HP0. glu_unfold. glu_destruct_all. rename x into A1, x0 into M1, x1 into M2.
      apply HE. glu_unfold.
      split; [auto|].
      split; [destruct (per_univ_elem_realize _ _ _ _ HR) as [_ [Hr2 _]]; apply Hr2; auto|].
      exists A1, M1, M2. repeat (split; [eassumption|]).
      right. do 2 eexists; split; [reflexivity|]. split; [auto|].
      intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
      eapply glu_typ_sub_cong; eauto using weakening_wf.
  (* neut *)
  - split; [|split].
    + intros * HP0 Hσ HW. apply HP in HP0. glu_unfold. glu_destruct_all. inversion HW; subst. simpl. eauto.
    + intros * HEl Hσ HW. apply HE in HEl. glu_unfold. glu_destruct_all. subst. inversion HW; subst. simpl. eauto.
    + intros Γ M A v HP0 HM Hv Hrb. apply HE. glu_unfold. apply HP in HP0. glu_unfold.
      split; [auto|]. split; [auto|]. eauto.
Qed.

(** * Consequences of realizability *)
Lemma glu_typ_readback' : forall i a P El Γ A Δ σ (W : nf),
    glu_univ_elem i a P El -> P Γ A -> weakening Δ Γ σ -> read_typ (length Δ) a W ->
    {{ Δ ⊢ A[σ] ≈ W : Type@i }}.
Proof. intros * H; eapply glu_realize_gen in H; destruct H as [H _]; eauto. Qed.
Lemma glu_exp_readback' : forall i a P El Γ M A m Δ σ (W : nf),
    glu_univ_elem i a P El -> El Γ M A m -> weakening Δ Γ σ -> read_nf (length Δ) (d_dom a m) W ->
    {{ Δ ⊢ M[σ] ≈ W : A[σ] }}.
Proof. intros * H; eapply glu_realize_gen in H; destruct H as [_ [H _]]; eauto. Qed.
Lemma glu_exp_reflect' : forall i a P El Γ M A v,
    glu_univ_elem i a P El -> P Γ A -> {{ Γ ⊢ M : A }} -> per_bot v v ->
    (forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : A[σ] }}) ->
    El Γ M A (d_neut a v).
Proof. intros * H; eapply glu_realize_gen in H; destruct H as [_ [_ H]]; eauto. Qed.

(** a glued type is equal to its normal form *)
Lemma glu_typ_nf : forall i a P El Γ A (W : nf), glu_univ_elem i a P El -> P Γ A ->
    read_typ (length Γ) a W -> {{ Γ ⊢ A ≈ W : Type@i }}.
Proof.
  intros * H HP0 HW.
  pose proof (glu_typ_escape' _ _ _ _ _ _ H HP0) as HA.
  assert ({{ ⊢ Γ }}) by eauto with glu_db.
  eapply glu_exp_eq_trans; [apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto|].
  eapply glu_typ_readback'; eauto using weakening_id.
Qed.
Lemma glu_exp_nf : forall i a P El Γ M A m (W : nf), glu_univ_elem i a P El -> El Γ M A m ->
    read_nf (length Γ) (d_dom a m) W -> {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros * H HEl HW.
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H HEl) as [HM [HP0 _]].
  pose proof (glu_typ_escape' _ _ _ _ _ _ H HP0) as HA.
  assert ({{ ⊢ Γ }}) by eauto with glu_db.
  eapply exp_eq_conv; [|eapply exp_eq_sub_id_typ; eauto].
  eapply glu_exp_eq_trans; [apply glu_exp_eq_sym|eapply glu_exp_readback'; eauto using weakening_id].
  eapply exp_eq_conv; [apply wf_exp_eq_sub_id; eauto|]. apply glu_exp_eq_sym, exp_eq_sub_id_typ; eauto.
Qed.

Lemma glu_typ_eq' : forall i j k a a' R P El P' El' Γ A A',
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
    P Γ A -> P' Γ A' -> {{ Γ ⊢ A ≈ A' : Type@(max i j) }}.
Proof.
  intros * H H' Hper HP0 HP0'.
  destruct (per_univ_elem_realize _ _ _ _ Hper) as [Htop _].
  destruct (Htop (length Γ)) as [W [HW HW']].
  pose proof (glu_typ_nf _ _ _ _ _ _ _ H HP0 HW) as E1.
  pose proof (glu_typ_nf _ _ _ _ _ _ _ H' HP0' HW') as E2.
  eapply glu_exp_eq_trans; [eapply exp_eq_lift; [exact E1|lia]|].
  apply glu_exp_eq_sym. eapply exp_eq_lift; [exact E2|lia].
Qed.

Lemma glu_exp_eq' : forall i j k a a' R P El P' El' Γ M M' A A' m m',
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
    El Γ M A m -> El' Γ M' A' m' -> R m m' -> {{ Γ ⊢ M ≈ M' : A }}.
Proof.
  intros * H H' Hper HEl HEl' Hm.
  destruct (per_univ_elem_realize _ _ _ _ Hper) as [_ [_ Htop]].
  destruct (Htop _ _ Hm (length Γ)) as [W [HW HW']].
  pose proof (glu_exp_nf _ _ _ _ _ _ _ _ _ H HEl HW) as E1.
  pose proof (glu_exp_nf _ _ _ _ _ _ _ _ _ H' HEl' HW') as E2.
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H HEl) as [_ [HP0 _]].
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H' HEl') as [_ [HP0' _]].
  pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ H H' Hper HP0 HP0') as HAA.
  eapply glu_exp_eq_trans; [exact E1|]. apply glu_exp_eq_sym.
  eapply exp_eq_conv; [exact E2|]. apply glu_exp_eq_sym; exact HAA.
Qed.

Lemma glu_typ_subtyp' : forall i j k a a' P El P' El' Γ A A',
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_subtyp k a a' ->
    P Γ A -> P' Γ A' -> {{ Γ ⊢ A ⊆ A' }}.
Proof.
  intros * H H' Hsub HP0 HP0'.
  destruct (per_subtyp_wf_l _ _ _ Hsub) as [R1 HR1].
  destruct (per_subtyp_wf_r _ _ _ Hsub) as [R2 HR2].
  destruct (per_univ_elem_realize _ _ _ _ HR1) as [Htop1 _].
  destruct (per_univ_elem_realize _ _ _ _ HR2) as [Htop2 _].
  destruct (Htop1 (length Γ)) as [W [HW _]].
  destruct (Htop2 (length Γ)) as [W' [HW' _]].
  pose proof (per_subtyp_realize _ _ _ Hsub _ _ _ HW HW') as Halg.
  pose proof (glu_typ_nf _ _ _ _ _ _ _ H HP0 HW) as E1.
  pose proof (glu_typ_nf _ _ _ _ _ _ _ H' HP0' HW') as E2.
  eapply wf_subtyp_trans; [eapply subtyp_refl_eq; exact E1|].
  eapply wf_subtyp_trans; [eapply alg_subtyping_nf_sound; eauto using glu_presup_eq_r|].
  eapply subtyp_refl_eq. apply glu_exp_eq_sym; exact E2.
Qed.

Lemma glu_nat_per_resp : forall Γ M m, glu_nat Γ M m -> forall m', per_nat m m' -> glu_nat Γ M m'.
Proof.
  induction 1; intros m0 Hm; inversion Hm; subst.
  - constructor; auto.
  - econstructor; eauto.
  - match goal with H : per_bot v ?n |- _ => rename H into Hvn, n into v' end.
    constructor; auto.
    + eapply per_bot_trans; [apply per_bot_sym|]; eauto.
    + intros Δ σ V Hσ HV. eapply H1; eauto.
      destruct (Hvn (length Δ)) as [L [HL HL']].
      pose proof (read_ne_det _ _ _ _ HV HL'); subst; auto.
Qed.

Lemma glu_per_bot_read : forall v v' s (V : ne), per_bot v v' -> read_ne s v' V -> read_ne s v V.
Proof.
  intros * Hp HV. destruct (Hp s) as [L [HL HL']].
  pose proof (read_ne_det _ _ _ _ HV HL'); subst; auto.
Qed.

(** * Inversions of the gluing relation *)
Lemma glu_univ_inv : forall i j P El, glu_univ_elem i (d_univ j) P El ->
    j < i /\ glu_typ_iff P (univ_glu_typ_pred j i) /\ glu_exp_iff El (univ_glu_exp_pred j i (glu_UG i)).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst; auto. Qed.
Lemma glu_nat_inv : forall i P El, glu_univ_elem i d_nat P El ->
    glu_typ_iff P (nat_glu_typ_pred i) /\ glu_exp_iff El (nat_glu_exp_pred i).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst; auto. Qed.
Lemma glu_neut_inv : forall i a b P El, glu_univ_elem i (d_neut a b) P El ->
    per_bot b b /\ glu_typ_iff P (neut_glu_typ_pred i b) /\ glu_exp_iff El (neut_glu_exp_pred i b).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst; auto. Qed.
Lemma glu_pi_inv : forall i a ρ B P El, glu_univ_elem i (d_pi a ρ B) P El ->
  exists IP IEl OP OEl Rin R, glu_univ_elem i a IP IEl /\ per_univ_elem i a a Rin /\
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) /\
    per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R /\
    glu_typ_iff P (pi_glu_typ_pred i IP IEl OP) /\ glu_exp_iff El (pi_glu_exp_pred i IP IEl OP OEl R).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst. do 6 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.
Lemma glu_sigma_inv : forall i a ρ B P El, glu_univ_elem i (d_sigma a ρ B) P El ->
  exists IP IEl OP OEl Rin R, glu_univ_elem i a IP IEl /\ per_univ_elem i a a Rin /\
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) /\
    per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R /\
    glu_typ_iff P (sigma_glu_typ_pred i IP IEl OP) /\ glu_exp_iff El (sigma_glu_exp_pred i IP IEl OP OEl R).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst. do 6 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.
Lemma glu_eq_inv : forall i a m1 m2 P El, glu_univ_elem i (d_eq a m1 m2) P El ->
  exists IP IEl Ra R, glu_univ_elem i a IP IEl /\ per_univ_elem i a a Ra /\
    per_univ_elem i (d_eq a m1 m2) (d_eq a m1 m2) R /\
    glu_typ_iff P (eq_glu_typ_pred i IP IEl m1 m2) /\ glu_exp_iff El (eq_glu_exp_pred i IP IEl m1 m2 R).
Proof. intros * H. unfold glu_univ_elem in H. inversion H; subst. do 4 eexists; repeat match goal with |- _ /\ _ => split end; eauto. Qed.

Lemma glu_typ_iff_trans_l : forall P P' X, glu_typ_iff P P' -> glu_typ_iff P X -> glu_typ_iff P' X.
Proof. intros * H1 H2 Γ A. rewrite <- (H1 Γ A). apply H2. Qed.
Lemma glu_exp_iff_trans_l : forall El El' X, glu_exp_iff El El' -> glu_exp_iff El X -> glu_exp_iff El' X.
Proof. intros * H1 H2 Γ M A m. rewrite <- (H1 Γ M A m). apply H2. Qed.

Lemma glu_resp' : forall i a P El P' El', glu_univ_elem i a P El ->
    glu_typ_iff P P' -> glu_exp_iff El El' -> glu_univ_elem i a P' El'.
Proof.
  intros * H HP' HE'. unfold glu_univ_elem in *. glu_destruct_core H;
    econstructor; eauto using glu_typ_iff_trans_l, glu_exp_iff_trans_l.
Qed.

(** * Conversion between gluings of equal semantic types *)
Definition glu_Qeq (i : nat) (a : domain) (P : glu_typ_pred) (El : glu_exp_pred) : Prop :=
  (forall j a' P' El' k R, glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
     forall Γ M A A' m, El Γ M A m -> P' Γ A' -> El' Γ M A' m) /\
  (forall j a' P' El' k R, glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
     forall Γ M A A' m, El' Γ M A' m -> P Γ A -> El Γ M A m) /\
  (forall j a' P' El' k R, glu_univ_elem j a' P' El' -> per_univ_elem k a a' R -> i <= j ->
     forall Γ A, P Γ A -> P' Γ A) /\
  (forall k a'' R Γ M A m m', per_univ_elem k a a'' R -> R m m' -> El Γ M A m -> El Γ M A m').

Lemma glu_det_from_Q : forall i a P El P' El',
    (forall a P El, glu_univ_elem i a P El -> glu_Qeq i a P El) ->
    glu_univ_elem i a P El -> glu_univ_elem i a P' El' ->
    glu_typ_iff P P' /\ glu_exp_iff El El'.
Proof.
  intros * HQ H H'.
  destruct (glu_univ_elem_per' _ _ _ _ H) as [R HR].
  destruct (HQ _ _ _ H) as [HF [_ [HC _]]].
  destruct (HQ _ _ _ H') as [HF' [_ [HC' _]]].
  split; intros; split; intros.
  - eapply HC; [exact H'|exact HR|lia|assumption].
  - eapply HC'; [exact H|apply per_univ_elem_refl_r in HR; exact HR|lia|assumption].
  - pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H H0) as [_ [HP0 _]].
    eapply HF; [exact H'|exact HR|exact H0|eapply HC; [exact H'|exact HR|lia|exact HP0]].
  - pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H' H0) as [_ [HP0 _]].
    apply per_univ_elem_refl_r in HR.
    eapply HF'; [exact H|exact HR|exact H0|eapply HC'; [exact H|exact HR|lia|exact HP0]].
Qed.

Ltac glu_rdet := match goal with
  | H1 : per_univ_elem _ ?a _ ?R1, H2 : per_univ_elem _ ?a _ ?R2 |- rel_iff ?R1 ?R2 =>
      exact (per_univ_elem_left_det _ _ _ _ _ _ _ H1 H2)
  | H1 : per_univ_elem _ _ ?b ?R1, H2 : per_univ_elem _ _ ?b ?R2 |- rel_iff ?R1 ?R2 =>
      exact (per_univ_elem_right_det _ _ _ _ _ _ _ H1 H2)
  end.

Lemma glu_main : forall i,
  (forall a P El, glu_univ_elem i a P El -> glu_Qeq i a P El) /\
  (forall a a' R, per_univ_elem i a a' R -> exists P El, glu_univ_elem i a P El).
Proof.
  induction i as [i IHi] using lt_wf_ind.
  assert (HQ : forall a P El, glu_univ_elem i a P El -> glu_Qeq i a P El).
  { intros a P El H. unfold glu_univ_elem in H.
    glu_induction_core H;
      try (destruct IHa as [IHaF [IHaB [IHaC IHaV]]]).
    (* univ *)
    - split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        apply glu_per_univ_inv in Hper as [-> _].
        apply glu_univ_inv in HD' as [Hj' [HP' HE']].
        apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
        destruct HEl as (HM & HAeq & Hper & P0 & El0 & HD0 & HP00).
        split; [eapply exp_conv; [exact HM|]; eapply glu_typ_eq_trans; [exact HAeq|apply glu_exp_eq_sym; exact HP0]|].
        split; [exact HP0|]. split; [exact Hper|].
        exists P0, El0. split; [|exact HP00].
        rewrite glu_UG_spec in HD0 by lia. rewrite glu_UG_spec by lia. exact HD0.
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        apply glu_per_univ_inv in Hper as [-> _].
        apply glu_univ_inv in HD' as [Hj' [HP' HE']].
        apply HE' in HEl. apply HP in HP0. apply HE. glu_unfold.
        destruct HEl as (HM & HAeq & Hper & P0 & El0 & HD0 & HP00).
        split; [eapply exp_conv; [exact HM|]; eapply glu_typ_eq_trans; [exact HAeq|apply glu_exp_eq_sym; exact HP0]|].
        split; [exact HP0|]. split; [exact Hper|].
        exists P0, El0. split; [|exact HP00].
        rewrite glu_UG_spec in HD0 by lia. rewrite glu_UG_spec by lia. exact HD0.
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        apply glu_per_univ_inv in Hper as [-> _].
        apply glu_univ_inv in HD' as [Hj' [HP' HE']].
        apply HP in HP0. apply HP'. glu_unfold. eapply exp_eq_lift; eauto.
      + intros k a'' R' Γ M A m m' Hper Hmm HEl.
        apply glu_per_univ_inv in Hper as [-> [_ Hiff]]. apply Hiff in Hmm. destruct Hmm as [R0 HR0].
        apply HE in HEl. apply HE. glu_unfold.
        destruct HEl as (HM & HAeq & Hper & P0 & El0 & HD0 & HP00).
        split; [exact HM|]. split; [exact HAeq|]. split; [eexists; eapply per_univ_elem_refl_r; eauto|].
        rewrite glu_UG_spec in * by lia.
        destruct (IHi j Hj) as [HQj Hexj].
        destruct (Hexj _ _ _ (per_univ_elem_refl_r _ _ _ _ HR0)) as [P1 [El1 HD1]].
        exists P1, El1. split; [exact HD1|].
        destruct (HQj _ _ _ HD0) as [_ [_ [HC _]]]. eapply HC; eauto.
    (* nat *)
    - split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        apply glu_per_nat_inv in Hper as [-> _].
        apply glu_nat_inv in HD' as [HP' HE'].
        apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold. destruct HEl. split; auto.
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        apply glu_per_nat_inv in Hper as [-> _].
        apply glu_nat_inv in HD' as [HP' HE'].
        apply HE' in HEl. apply HP in HP0. apply HE. glu_unfold. destruct HEl. split; auto.
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        apply glu_per_nat_inv in Hper as [-> _].
        apply glu_nat_inv in HD' as [HP' HE'].
        apply HP in HP0. apply HP'. glu_unfold. eapply exp_eq_lift; eauto.
      + intros k a'' R' Γ M A m m' Hper Hmm HEl.
        apply glu_per_nat_inv in Hper as [-> Hiff]. apply Hiff in Hmm.
        apply HE in HEl. apply HE. glu_unfold. destruct HEl. split; eauto using glu_nat_per_resp.
    (* pi *)
    - assert (HD : glu_univ_elem i (d_pi a ρ B) P El) by (unfold glu_univ_elem; econstructor; eauto).
      split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' f HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HPA HP0) as HAA.
        destruct (glu_per_pi_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_pi_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
        destruct HEl as (HM & Hf & IT & OT & HAeq & HIT & HOT & HIP & HK & Happ).
        destruct HP0 as (IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK').
        split; [eapply exp_conv; eauto|].
        split; [apply (per_univ_elem_right_det _ _ _ _ _ _ _ Hper HR'), (per_univ_elem_left_det _ _ _ _ _ _ _ HR Hper); exact Hf|].
        exists IT', OT'. repeat (split; [assumption|]).
        intros Δ σ N c Hσ HN'.
        assert (HN : IEl Δ N {{{ IT[σ] }}} c) by (eapply IHaB; [exact Ha'|exact Hper0|exact HN'|eapply glu_typ_mono'; [exact Ha|exact HIP|exact Hσ]]).
        destruct (Happ _ _ _ _ Hσ HN) as [r [Hr HO]].
        exists r; split; [exact Hr|].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HN') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        destruct (IHcod _ _ Hc Hb) as [IHcF _].
        eapply IHcF; eauto.
      + intros j' a' P' El' k R' HD' Hper Γ M A A' f HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD' HEl) as [_ [HPA' _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HP0 HPA') as HAA.
        destruct (glu_per_pi_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_pi_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HE' in HEl. apply HP in HP0. apply HE. glu_unfold.
        destruct HEl as (HM & Hf & IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK' & Happ').
        destruct HP0 as (IT & OT & HAeq & HIT & HOT & HIP & HK).
        split; [eapply exp_conv; [eauto|apply glu_exp_eq_sym; eauto]|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR), (per_univ_elem_right_det _ _ _ _ _ _ _ HR' Hper); exact Hf|].
        exists IT, OT. repeat (split; [assumption|]).
        intros Δ σ N c Hσ HN.
        assert (HN' : IEl' Δ N {{{ IT'[σ] }}} c) by (eapply IHaF; [exact Ha'|exact Hper0|exact HN|eapply glu_typ_mono'; [exact Ha'|exact HIP'|exact Hσ]]).
        destruct (Happ' _ _ _ _ Hσ HN') as [r [Hr HO]].
        exists r; split; [exact Hr|].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HN') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        destruct (IHcod _ _ Hc Hb) as [_ [IHcB _]].
        eapply IHcB; eauto.
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        destruct (glu_per_pi_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_pi_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HP in HP0. apply HP'. glu_unfold.
        destruct HP0 as (IT & OT & HAeq & HIT & HOT & HIP & HK).
        exists IT, OT.
        split; [eapply exp_eq_lift; eauto|]. split; [eapply exp_lift; eauto|]. split; [eapply exp_lift; eauto|].
        split; [eapply IHaC; eauto|].
        intros Δ σ N c Hσ HN'.
        assert (HN : IEl Δ N {{{ IT[σ] }}} c) by (eapply IHaB; [exact Ha'|exact Hper0|exact HN'|eapply glu_typ_mono'; [exact Ha|exact HIP|exact Hσ]]).
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HN') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        destruct (IHcod _ _ Hc Hb) as [_ [_ [IHcC _]]].
        eapply IHcC; eauto.
      + intros k a'' R' Γ M A f f' Hper Hff HEl.
        destruct (glu_per_pi_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        apply HE in HEl. apply HE. glu_unfold.
        destruct HEl as (HM & Hf & IT & OT & HAeq & HIT & HOT & HIP & HK & Happ).
        split; [exact HM|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR); eapply per_elem_refl_r; eauto|].
        exists IT, OT. repeat (split; [assumption|]).
        intros Δ σ N c Hσ HN.
        destruct (Happ _ _ _ _ Hσ HN) as [r [Hr HO]].
        destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
        assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        destruct (proj1 (HRiff' _ _) Hff _ _ Hc0) as (r1 & r1' & Hr1 & Hr1' & Hrr).
        pose proof (eval_app_det _ _ _ _ Hr Hr1); subst r1.
        destruct (Hex' _ _ Hc0) as (b0 & b'' & Hb0 & Hb'').
        pose proof (eval_exp_det _ _ _ _ Hb Hb0); subst b0.
        exists r1'. split; [exact Hr1'|].
        destruct (IHcod _ _ Hc Hb) as [_ [_ [_ IHcV]]].
        eapply IHcV; [eapply Hcodper'; eauto|exact Hrr|exact HO].
    (* sigma *)
    - assert (HD : glu_univ_elem i (d_sigma a ρ B) P El) by (unfold glu_univ_elem; econstructor; eauto).
      split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' p HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HPA HP0) as HAA.
        destruct (glu_per_sigma_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_sigma_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
        destruct HEl as (HM & Hp & IT & OT & HAeq & HIT & HOT & HIP & HK & x & y & Hx & Hy & HIx & HOy).
        destruct HP0 as (IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK').
        split; [eapply exp_conv; eauto|].
        split; [apply (per_univ_elem_right_det _ _ _ _ _ _ _ Hper HR'), (per_univ_elem_left_det _ _ _ _ _ _ _ HR Hper); exact Hp|].
        exists IT', OT'. repeat (split; [assumption|]).
        exists x, y. split; [exact Hx|]. split; [exact Hy|].
        assert (HIx' : IEl' Γ {{{ fst M }}} IT' x) by (eapply IHaF; [exact Ha'|exact Hper0|exact HIx|exact HIP']).
        split; [exact HIx'|].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx) as [Hc [b [Hb Hgb]]].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HIx') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' x x) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        assert (HΓ : {{ ⊢ Γ }}) by eauto with glu_db.
        assert (HIx'' : IEl' Γ {{{ fst M }}} {{{ IT'[Id] }}} x)
          by (eapply glu_exp_resp_typ'; [exact Ha'|exact HIx'|apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HIT']).
        pose proof (HK' _ _ _ _ (weakening_id _ HΓ) HIx'') as HOP'.
        destruct (IHcod _ _ Hc Hb) as [IHcF _].
        eapply IHcF; [exact Hgb'|exact Hperb|exact HOy|exact HOP'].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' p HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD' HEl) as [_ [HPA' _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HP0 HPA') as HAA.
        destruct (glu_per_sigma_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_sigma_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HE' in HEl. apply HP in HP0. apply HE. glu_unfold.
        destruct HEl as (HM & Hp & IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK' & x & y & Hx & Hy & HIx' & HOy').
        destruct HP0 as (IT & OT & HAeq & HIT & HOT & HIP & HK).
        split; [eapply exp_conv; [eauto|apply glu_exp_eq_sym; eauto]|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR), (per_univ_elem_right_det _ _ _ _ _ _ _ HR' Hper); exact Hp|].
        exists IT, OT. repeat (split; [assumption|]).
        exists x, y. split; [exact Hx|]. split; [exact Hy|].
        assert (HIx : IEl Γ {{{ fst M }}} IT x) by (eapply IHaB; [exact Ha'|exact Hper0|exact HIx'|exact HIP]).
        split; [exact HIx|].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx) as [Hc [b [Hb Hgb]]].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HIx') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' x x) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        assert (HΓ : {{ ⊢ Γ }}) by eauto with glu_db.
        assert (HIx'' : IEl Γ {{{ fst M }}} {{{ IT[Id] }}} x)
          by (eapply glu_exp_resp_typ'; [exact Ha|exact HIx|apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HIT]).
        pose proof (HK _ _ _ _ (weakening_id _ HΓ) HIx'') as HOP.
        destruct (IHcod _ _ Hc Hb) as [_ [IHcB _]].
        eapply IHcB; [exact Hgb'|exact Hperb|exact HOy'|exact HOP].
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        destruct (glu_per_sigma_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        destruct (glu_sigma_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
        apply HP in HP0. apply HP'. glu_unfold.
        destruct HP0 as (IT & OT & HAeq & HIT & HOT & HIP & HK).
        exists IT, OT.
        split; [eapply exp_eq_lift; eauto|]. split; [eapply exp_lift; eauto|]. split; [eapply exp_lift; eauto|].
        split; [eapply IHaC; eauto|].
        intros Δ σ N c Hσ HN'.
        assert (HN : IEl Δ N {{{ IT[σ] }}} c) by (eapply IHaB; [exact Ha'|exact Hper0|exact HN'|eapply glu_typ_mono'; [exact Ha|exact HIP|exact Hσ]]).
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HN') as [Hc' [b' [Hb' Hgb']]].
        assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
        pose proof (Hcodper' _ _ _ _ Hc0 Hb Hb') as Hperb.
        destruct (IHcod _ _ Hc Hb) as [_ [_ [IHcC _]]].
        eapply IHcC; eauto.
      + intros k a'' R' Γ M A p p' Hper Hpp HEl.
        destruct (glu_per_sigma_inv _ _ _ _ _ _ Hper) as (a0' & ρ' & B' & Rin' & Rout' & -> & Hper0 & Hex' & Hcodper' & HRiff').
        apply HE in HEl. apply HE. glu_unfold.
        destruct HEl as (HM & Hp & IT & OT & HAeq & HIT & HOT & HIP & HK & x & y & Hx & Hy & HIx & HOy).
        split; [exact HM|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR); eapply per_elem_refl_r; eauto|].
        exists IT, OT. repeat (split; [assumption|]).
        destruct (proj1 (HRiff' _ _) Hpp) as (x1 & x1' & y1 & y1' & Hx1 & Hx1' & Hy1 & Hy1' & Hxx & Hyy).
        pose proof (eval_fst_det _ _ _ Hx Hx1); subst x1.
        pose proof (eval_snd_det _ _ _ Hy Hy1); subst y1.
        exists x1', y1'. split; [exact Hx1'|]. split; [exact Hy1'|].
        assert (HIx1 : IEl Γ {{{ fst M }}} IT x1') by (eapply IHaV; [exact Hper0|exact Hxx|exact HIx]).
        split; [exact HIx1|].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx) as [Hc [b [Hb Hgb]]].
        destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx1) as [Hc1 [b1 [Hb1 Hgb1]]].
        destruct (glu_per_sigma_inv _ _ _ _ _ _ HR) as (a00 & ρ0 & B0 & Rin0 & Rout0 & Heq0 & Hper00 & Hex0 & Hcodper0 & _).
        inversion Heq0; subst a00 ρ0 B0.
        assert (Hxx0 : Rin0 x x1') by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper0 Hper00); exact Hxx).
        pose proof (Hcodper0 _ _ _ _ Hxx0 Hb Hb1) as Hperbb1.
        destruct (Hex' _ _ Hxx) as (b0 & b'' & Hb0 & Hb'').
        pose proof (eval_exp_det _ _ _ _ Hb Hb0); subst b0.
        pose proof (Hcodper' _ _ _ _ Hxx Hb Hb'') as Hperb''.
        destruct (IHcod _ _ Hc Hb) as [IHcF [_ [_ IHcV]]].
        assert (HOy1 : OEl x Γ {{{ snd M }}} {{{ OT[Id,,fst M] }}} y1') by (eapply IHcV; [exact Hperb''|exact Hyy|exact HOy]).
        assert (HΓ : {{ ⊢ Γ }}) by eauto with glu_db.
        assert (HIx1'' : IEl Γ {{{ fst M }}} {{{ IT[Id] }}} x1')
          by (eapply glu_exp_resp_typ'; [exact Ha|exact HIx1|apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HIT]).
        pose proof (HK _ _ _ _ (weakening_id _ HΓ) HIx1'') as HOP1.
        eapply IHcF; [exact Hgb1|exact Hperbb1|exact HOy1|exact HOP1].
    (* eq *)
    - assert (HD : glu_univ_elem i (d_eq a m1 m2) P El) by (unfold glu_univ_elem; econstructor; eauto).
      split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' n HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HPA HP0) as HAA.
        destruct (glu_per_eq_inv _ _ _ _ _ _ Hper) as (a0' & m1' & m2' & Ra' & -> & HperA & Hm1 & Hm2 & HRiff').
        destruct (glu_eq_inv _ _ _ _ _ _ HD') as (IP' & IEl' & Ra'' & R'' & Ha' & Hain' & HR' & HP' & HE').
        apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
        destruct HEl as (HM & Hn & A1 & M1 & M2 & HAeq & HA1 & HIP & HIM1 & HIM2 & Hdisj).
        destruct HP0 as (A1' & M1' & M2' & HAeq' & HA1' & HIP' & HIM1' & HIM2').
        split; [eapply exp_conv; eauto|].
        split; [apply (per_univ_elem_right_det _ _ _ _ _ _ _ Hper HR'), (per_univ_elem_left_det _ _ _ _ _ _ _ HR Hper); exact Hn|].
        exists A1', M1', M2'. repeat (split; [assumption|]).
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIP HIP') as EA.
        pose proof (glu_exp_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIM1 HIM1' Hm1) as EM1.
        pose proof (glu_exp_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIM2 HIM2' Hm2) as EM2.
        assert (EEq : {{ Γ ⊢ Eq A1 M1 M2 ≈ Eq A1' M1' M2' : Type@(max i j') }}) by (eapply wf_exp_eq_eq_cong; eauto).
        destruct Hdisj as [(n' & N & -> & HMr & HIN & HM1N & HM2N) | (c & v & -> & Hv & Hrb)].
        * left. exists n', N. split; [reflexivity|].
          pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha HIN) as [HN _].
          split.
          { eapply exp_eq_conv; [|exact EEq].
            eapply glu_exp_eq_trans; [exact HMr|].
            eapply exp_eq_conv; [eapply wf_exp_eq_refl_cong; [exact EA|apply exp_eq_refl; exact HN]|].
            eapply wf_exp_eq_eq_cong; [apply exp_eq_refl; exact HA1|apply glu_exp_eq_sym; exact HM1N|apply glu_exp_eq_sym; exact HM2N]. }
          split; [eapply IHaF; [exact Ha'|exact HperA|exact HIN|exact HIP']|].
          split.
          { eapply exp_eq_conv; [|exact EA]. eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact EM1|exact HM1N]. }
          { eapply exp_eq_conv; [|exact EA]. eapply glu_exp_eq_trans; [apply glu_exp_eq_sym; exact EM2|exact HM2N]. }
        * right. exists c, v. split; [reflexivity|]. split; [exact Hv|].
          intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
          eapply glu_typ_sub_cong; eauto using weakening_wf.
      + intros j' a' P' El' k R' HD' Hper Γ M A A' n HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD' HEl) as [_ [HPA' _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HP0 HPA') as HAA.
        destruct (glu_per_eq_inv _ _ _ _ _ _ Hper) as (a0' & m1' & m2' & Ra' & -> & HperA & Hm1 & Hm2 & HRiff').
        destruct (glu_eq_inv _ _ _ _ _ _ HD') as (IP' & IEl' & Ra'' & R'' & Ha' & Hain' & HR' & HP' & HE').
        apply HE' in HEl. apply HP in HP0. apply HE. glu_unfold.
        destruct HEl as (HM & Hn & A1' & M1' & M2' & HAeq' & HA1' & HIP' & HIM1' & HIM2' & Hdisj).
        destruct HP0 as (A1 & M1 & M2 & HAeq & HA1 & HIP & HIM1 & HIM2).
        split; [eapply exp_conv; [eauto|apply glu_exp_eq_sym; eauto]|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR), (per_univ_elem_right_det _ _ _ _ _ _ _ HR' Hper); exact Hn|].
        exists A1, M1, M2. repeat (split; [assumption|]).
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIP HIP') as EA.
        pose proof (glu_exp_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIM1 HIM1' Hm1) as EM1.
        pose proof (glu_exp_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' HperA HIM2 HIM2' Hm2) as EM2.
        assert (EEq : {{ Γ ⊢ Eq A1 M1 M2 ≈ Eq A1' M1' M2' : Type@(max i j') }}) by (eapply wf_exp_eq_eq_cong; eauto).
        destruct Hdisj as [(n' & N & -> & HMr & HIN & HM1N & HM2N) | (c & v & -> & Hv & Hrb)].
        * left. exists n', N. split; [reflexivity|].
          pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ Ha' HIN) as [HN _].
          assert (HN0 : {{ Γ ⊢ N : A1 }}) by (eapply exp_conv; [exact HN|apply glu_exp_eq_sym; exact EA]).
          split.
          { eapply exp_eq_conv; [|apply glu_exp_eq_sym; exact EEq].
            eapply glu_exp_eq_trans; [exact HMr|].
            eapply exp_eq_conv; [eapply wf_exp_eq_refl_cong; [apply glu_exp_eq_sym; exact EA|apply exp_eq_refl; exact HN]|].
            eapply wf_exp_eq_eq_cong; [apply exp_eq_refl; exact HA1'|apply glu_exp_eq_sym; exact HM1N|apply glu_exp_eq_sym; exact HM2N]. }
          split; [eapply IHaB; [exact Ha'|exact HperA|exact HIN|exact HIP]|].
          split.
          { eapply glu_exp_eq_trans; [exact EM1|]. eapply exp_eq_conv; [exact HM1N|apply glu_exp_eq_sym; exact EA]. }
          { eapply glu_exp_eq_trans; [exact EM2|]. eapply exp_eq_conv; [exact HM2N|apply glu_exp_eq_sym; exact EA]. }
        * right. exists c, v. split; [reflexivity|]. split; [exact Hv|].
          intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
          eapply glu_typ_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        destruct (glu_per_eq_inv _ _ _ _ _ _ Hper) as (a0' & m1' & m2' & Ra' & -> & HperA & Hm1 & Hm2 & HRiff').
        destruct (glu_eq_inv _ _ _ _ _ _ HD') as (IP' & IEl' & Ra'' & R'' & Ha' & Hain' & HR' & HP' & HE').
        apply HP in HP0. apply HP'. glu_unfold.
        destruct HP0 as (A1 & M1 & M2 & HAeq & HA1 & HIP & HIM1 & HIM2).
        assert (HIP' : IP' Γ A1) by (eapply IHaC; eauto).
        exists A1, M1, M2.
        split; [eapply exp_eq_lift; eauto|]. split; [eapply exp_lift; eauto|]. split; [exact HIP'|].
        split.
        { eapply IHaF; [exact Ha'|exact HperA| eapply IHaV; [exact HperA|exact Hm1|exact HIM1] | exact HIP']. }
        { eapply IHaF; [exact Ha'|exact HperA| eapply IHaV; [exact HperA|exact Hm2|exact HIM2] | exact HIP']. }
      + intros k a'' R' Γ M A n n' Hper Hnn HEl.
        destruct (glu_per_eq_inv _ _ _ _ _ _ Hper) as (a0' & m1' & m2' & Ra' & -> & HperA & Hm1 & Hm2 & HRiff').
        pose proof Hnn as Hnn0. apply HRiff' in Hnn.
        apply HE in HEl. apply HE. glu_unfold.
        destruct HEl as (HM & Hn & A1 & M1 & M2 & HAeq & HA1 & HIP & HIM1 & HIM2 & Hdisj).
        split; [exact HM|].
        split; [apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hper HR); eapply per_elem_refl_r; eauto|].
        exists A1, M1, M2. repeat (split; [assumption|]).
        destruct Hdisj as [(n0 & N & -> & HMr & HIN & HM1N & HM2N) | (c & v & -> & Hv & Hrb)];
          inversion Hnn; subst.
        * left. match goal with H : Ra' n0 ?n1 |- _ =>
            exists n1, N; split; [reflexivity|]; split; [exact HMr|];
            split; [eapply IHaV; [exact HperA|exact H|exact HIN]|]; split; assumption end.
        * right. match goal with H : per_bot v ?v1 |- _ =>
            eexists _, v1; split; [reflexivity|];
            split; [eapply per_bot_trans; [apply per_bot_sym|]; exact H|];
            intros Δ σ V Hσ HV; eapply Hrb; eauto using glu_per_bot_read end.
    (* neut *)
    - assert (HD : glu_univ_elem i (d_neut a b) P El) by (unfold glu_univ_elem; econstructor; eauto).
      split; [|split; [|split]].
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HPA HP0) as HAA.
        apply glu_per_neut_inv in Hper as (c2 & b2 & -> & Hbb & _).
        apply glu_neut_inv in HD' as [Hb' [HP' HE']].
        apply HE in HEl. apply HE'. glu_unfold.
        destruct HEl as (_ & HM & c0 & v & -> & Hv & Hrb).
        split; [apply HP' in HP0; exact HP0|]. split; [eapply exp_conv; eauto|].
        exists c0, v. split; [reflexivity|]. split; [exact Hv|].
        intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
        eapply glu_typ_sub_cong; eauto using weakening_wf.
      + intros j' a' P' El' k R' HD' Hper Γ M A A' m HEl HP0.
        pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD' HEl) as [_ [HPA' _]].
        pose proof (glu_typ_eq' _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hper HP0 HPA') as HAA.
        apply glu_per_neut_inv in Hper as (c2 & b2 & -> & Hbb & _).
        apply glu_neut_inv in HD' as [Hb' [HP' HE']].
        apply HE' in HEl. apply HE. glu_unfold.
        destruct HEl as (_ & HM & c0 & v & -> & Hv & Hrb).
        split; [apply HP in HP0; exact HP0|]. split; [eapply exp_conv; [eauto|apply glu_exp_eq_sym; eauto]|].
        exists c0, v. split; [reflexivity|]. split; [exact Hv|].
        intros Δ σ V Hσ HV. eapply exp_eq_conv; [eapply Hrb; eauto|].
        eapply glu_typ_sub_cong; eauto using weakening_wf, glu_exp_eq_sym.
      + intros j' a' P' El' k R' HD' Hper Hij Γ A HP0.
        apply glu_per_neut_inv in Hper as (c2 & b2 & -> & Hbb & _).
        apply glu_neut_inv in HD' as [Hb' [HP' HE']].
        apply HP in HP0. apply HP'. glu_unfold. destruct HP0 as [HA Hrb].
        split; [eapply exp_lift; eauto|].
        intros Δ σ V Hσ HV. eapply exp_eq_lift; [|exact Hij].
        eapply Hrb; eauto using glu_per_bot_read.
      + intros k a'' R' Γ M A m m' Hper Hmm HEl.
        apply glu_per_neut_inv in Hper as (c2 & b2 & -> & Hbb & Hiff).
        apply Hiff in Hmm. inversion Hmm as [? c1 ? v' Hvv']; subst.
        apply HE in HEl. apply HE. glu_unfold.
        destruct HEl as (HPA & HM & c0 & v & Heq & Hv & Hrb). inversion Heq; subst.
        split; [exact HPA|]. split; [exact HM|].
        exists c1, v'. split; [reflexivity|].
        split; [eapply per_bot_trans; [apply per_bot_sym|]; eauto|].
        intros Δ σ V Hσ HV. eapply Hrb; eauto using glu_per_bot_read.
  }
  split; [exact HQ|].
  apply (per_univ_elem_ind' i (fun a a' R => exists P El, glu_univ_elem i a P El)).
  - intros j R Hj HR. exists (univ_glu_typ_pred j i), (univ_glu_exp_pred j i (glu_UG i)).
    unfold glu_univ_elem; constructor; [lia| intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
  - intros R HR. exists (nat_glu_typ_pred i), (nat_glu_exp_pred i).
    unfold glu_univ_elem; constructor; [intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
  - intros a ρ B a' ρ' B' Rin Rout R Ha IHa Hex Hcodper IHcod HRiff.
    destruct IHa as [IP [IEl HIa]].
    set (OP := fun c Γ T => exists b P0 El0, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b P0 El0 /\ P0 Γ T).
    set (OEl := fun c Γ M T m => exists b P0 El0, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b P0 El0 /\ El0 Γ M T m).
    assert (HPi : per_univ_elem i (d_pi a ρ B) (d_pi a' ρ' B') R) by (unfold per_univ_elem; econstructor; eauto).
    exists (pi_glu_typ_pred i IP IEl OP), (pi_glu_exp_pred i IP IEl OP OEl R).
    unfold glu_univ_elem; econstructor;
      [exact HIa | apply per_univ_elem_refl_l in Ha; exact Ha | | apply per_univ_elem_refl_l in HPi; exact HPi
      | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
    intros c b Hc Hb. destruct (Hex c c Hc) as (b0 & b' & Hb0 & Hb').
    pose proof (eval_exp_det _ _ _ _ Hb Hb0); subst b0.
    destruct (IHcod c c b b' Hc Hb Hb') as (P0 & El0 & HD0).
    eapply glu_resp'; [exact HD0| |].
    + intros Γ T; split; intros H.
      * exists b, P0, El0; auto.
      * destruct H as (b1 & P1 & El1 & Hb1 & HD1 & HP1).
        pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
        apply (glu_det_from_Q _ _ _ _ _ _ HQ HD1 HD0); auto.
    + intros Γ M T m; split; intros H.
      * exists b, P0, El0; auto.
      * destruct H as (b1 & P1 & El1 & Hb1 & HD1 & HE1).
        pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
        apply (glu_det_from_Q _ _ _ _ _ _ HQ HD1 HD0); auto.
  - intros a ρ B a' ρ' B' Rin Rout R Ha IHa Hex Hcodper IHcod HRiff.
    destruct IHa as [IP [IEl HIa]].
    set (OP := fun c Γ T => exists b P0 El0, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b P0 El0 /\ P0 Γ T).
    set (OEl := fun c Γ M T m => exists b P0 El0, eval_exp B (extend_env ρ c) b /\ glu_univ_elem i b P0 El0 /\ El0 Γ M T m).
    assert (HPi : per_univ_elem i (d_sigma a ρ B) (d_sigma a' ρ' B') R) by (unfold per_univ_elem; econstructor; eauto).
    exists (sigma_glu_typ_pred i IP IEl OP), (sigma_glu_exp_pred i IP IEl OP OEl R).
    unfold glu_univ_elem; econstructor;
      [exact HIa | apply per_univ_elem_refl_l in Ha; exact Ha | | apply per_univ_elem_refl_l in HPi; exact HPi
      | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
    intros c b Hc Hb. destruct (Hex c c Hc) as (b0 & b' & Hb0 & Hb').
    pose proof (eval_exp_det _ _ _ _ Hb Hb0); subst b0.
    destruct (IHcod c c b b' Hc Hb Hb') as (P0 & El0 & HD0).
    eapply glu_resp'; [exact HD0| |].
    + intros Γ T; split; intros H.
      * exists b, P0, El0; auto.
      * destruct H as (b1 & P1 & El1 & Hb1 & HD1 & HP1).
        pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
        apply (glu_det_from_Q _ _ _ _ _ _ HQ HD1 HD0); auto.
    + intros Γ M T m; split; intros H.
      * exists b, P0, El0; auto.
      * destruct H as (b1 & P1 & El1 & Hb1 & HD1 & HE1).
        pose proof (eval_exp_det _ _ _ _ Hb Hb1); subst b1.
        apply (glu_det_from_Q _ _ _ _ _ _ HQ HD1 HD0); auto.
  - intros a m1 m2 a' m1' m2' Ra R Ha IHa Hm1 Hm2 HRiff.
    destruct IHa as [IP [IEl HIa]].
    assert (HEq : per_univ_elem i (d_eq a m1 m2) (d_eq a' m1' m2') R) by (unfold per_univ_elem; econstructor; eauto).
    exists (eq_glu_typ_pred i IP IEl m1 m2), (eq_glu_exp_pred i IP IEl m1 m2 R).
    unfold glu_univ_elem; econstructor;
      [exact HIa | apply per_univ_elem_refl_l in Ha; exact Ha | apply per_univ_elem_refl_l in HEq; exact HEq
      | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
  - intros a b a' b' R Hbb HR. exists (neut_glu_typ_pred i b), (neut_glu_exp_pred i b).
    unfold glu_univ_elem; constructor;
      [eapply per_bot_trans; [exact Hbb|apply per_bot_sym; exact Hbb] | intros ? ?; reflexivity | intros ? ? ? ?; reflexivity].
Qed.

Lemma glu_Q' : forall i a P El, glu_univ_elem i a P El -> glu_Qeq i a P El.
Proof. intros. eapply glu_main; eauto. Qed.
Lemma glu_exists' : forall i a a' R, per_univ_elem i a a' R -> exists P El, glu_univ_elem i a P El.
Proof. intros. eapply glu_main; eauto. Qed.

(** * Subtyping *)
Lemma glu_subtyp_pi_inv : forall k a ρ B b, per_subtyp k (d_pi a ρ B) b ->
  exists a' ρ' B' Rin, b = d_pi a' ρ' B' /\ per_univ_elem k a a' Rin /\
    (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' -> per_subtyp k b0 b0').
Proof. intros * H. inversion H; subst. do 4 eexists; eauto. Qed.
Lemma glu_subtyp_sigma_inv : forall k a ρ B b, per_subtyp k (d_sigma a ρ B) b ->
  exists a' ρ' B' Rin, b = d_sigma a' ρ' B' /\ per_univ_elem k a a' Rin /\
    (forall c c' b0 b0', Rin c c' -> eval_exp B (extend_env ρ c) b0 -> eval_exp B' (extend_env ρ' c') b0' -> per_subtyp k b0 b0').
Proof. intros * H. inversion H; subst. do 4 eexists; eauto. Qed.
Lemma glu_subtyp_univ_inv : forall k j b, per_subtyp k (d_univ j) b -> exists j', b = d_univ j' /\ j <= j' /\ j' < k.
Proof. intros * H. inversion H; subst. eauto. Qed.
Lemma glu_subtyp_nat_inv : forall k b, per_subtyp k d_nat b -> per_univ_elem k d_nat b per_nat.
Proof. intros * H. inversion H; subst. apply glu_per_nat. Qed.
Lemma glu_subtyp_neut_inv : forall k a v b, per_subtyp k (d_neut a v) b -> exists R, per_univ_elem k (d_neut a v) b R.
Proof.
  intros * H. inversion H; subst. exists per_ne. unfold per_univ_elem. constructor; auto. intros ? ?; reflexivity.
Qed.
Lemma glu_subtyp_eq_inv : forall k a m1 m2 b, per_subtyp k (d_eq a m1 m2) b -> exists R, per_univ_elem k (d_eq a m1 m2) b R.
Proof. intros * H. inversion H; subst. eauto. Qed.

Lemma glu_subtyp_gen : forall i a P El, glu_univ_elem i a P El ->
  forall j a' P' El' k, glu_univ_elem j a' P' El' -> per_subtyp k a a' ->
  forall Γ M A A' m, El Γ M A m -> P' Γ A' -> El' Γ M A' m.
Proof.
  intros i a P El H. unfold glu_univ_elem in H.
  glu_induction_core H.
  (* univ *)
  - intros j' a' P' El' k HD' Hsub Γ M A A' m HEl HP0.
    destruct (glu_subtyp_univ_inv _ _ _ Hsub) as (j0' & -> & Hjj & Hjk).
    apply glu_univ_inv in HD' as [Hj' [HP' HE']].
    apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
    destruct HEl as (HM & HAeq & [R0 HR0] & P0 & El0 & HD0 & HP00).
    assert ({{ ⊢ Γ }}) by eauto with glu_db.
    split.
    { eapply exp_subtyp; [exact HM|].
      eapply wf_subtyp_trans; [eapply subtyp_refl_eq; exact HAeq|].
      eapply wf_subtyp_trans; [eapply subtyp_univ_le; eauto|].
      eapply subtyp_refl_eq; apply glu_exp_eq_sym; exact HP0. }
    split; [exact HP0|].
    assert (HR1 : per_univ_elem j0' m m R0) by (eapply per_univ_elem_cumu; eauto).
    split; [eauto|].
    rewrite glu_UG_spec in HD0 by lia. rewrite glu_UG_spec by lia.
    destruct (glu_exists' _ _ _ _ HR1) as (P1 & El1 & HD1).
    exists P1, El1. split; [exact HD1|].
    destruct (glu_Q' _ _ _ _ HD0) as [_ [_ [HC _]]]. eapply HC; eauto.
  (* nat *)
  - intros j' a' P' El' k HD' Hsub Γ M A A' m HEl HP0.
    pose proof (glu_subtyp_nat_inv _ _ Hsub) as Hper.
    assert (HD : glu_univ_elem i d_nat P El) by (unfold glu_univ_elem; econstructor; eauto).
    destruct (glu_Q' _ _ _ _ HD) as [HF _]. eapply HF; eauto.
  (* pi *)
  - assert (HD : glu_univ_elem i (d_pi a ρ B) P El) by (unfold glu_univ_elem; econstructor; eauto).
    intros j' a' P' El' k HD' Hsub Γ M A A' f HEl HP0.
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
    pose proof (glu_typ_subtyp' _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hsub HPA HP0) as HAsub.
    pose proof Hsub as Hsub0.
    destruct (glu_subtyp_pi_inv _ _ _ _ _ Hsub) as (a0' & ρ' & B' & Rin' & -> & Hper0 & Hcodsub).
    destruct (glu_pi_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
    apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
    destruct HEl as (HM & Hf & IT & OT & HAeq & HIT & HOT & HIP & HK & Happ).
    destruct HP0 as (IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK').
    split; [eapply exp_subtyp; eauto|].
    split; [eapply per_subtyp_elem; [exact Hsub0|exact HR|exact HR'|exact Hf]|].
    exists IT', OT'. repeat (split; [assumption|]).
    intros Δ σ N c Hσ HN'.
    destruct (glu_Q' _ _ _ _ Ha) as [_ [HaB _]].
    assert (HN : IEl Δ N {{{ IT[σ] }}} c) by (eapply HaB; [exact Ha'|exact Hper0|exact HN'|eapply glu_typ_mono'; [exact Ha|exact HIP|exact Hσ]]).
    destruct (Happ _ _ _ _ Hσ HN) as [r [Hr HO]].
    exists r; split; [exact Hr|].
    destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HN) as [Hc [b [Hb Hgb]]].
    destruct (glu_pi_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HN') as [Hc' [b' [Hb' Hgb']]].
    assert (Hc0 : Rin' c c) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
    pose proof (Hcodsub _ _ _ _ Hc0 Hb Hb') as Hsubb.
    eapply IHcod; [exact Hc|exact Hb|exact Hgb'|exact Hsubb|exact HO|eapply HK'; eauto].
  (* sigma *)
  - assert (HD : glu_univ_elem i (d_sigma a ρ B) P El) by (unfold glu_univ_elem; econstructor; eauto).
    intros j' a' P' El' k HD' Hsub Γ M A A' p HEl HP0.
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ HD HEl) as [_ [HPA _]].
    pose proof (glu_typ_subtyp' _ _ _ _ _ _ _ _ _ _ _ _ HD HD' Hsub HPA HP0) as HAsub.
    pose proof Hsub as Hsub0.
    destruct (glu_subtyp_sigma_inv _ _ _ _ _ Hsub) as (a0' & ρ' & B' & Rin' & -> & Hper0 & Hcodsub).
    destruct (glu_sigma_inv _ _ _ _ _ _ HD') as (IP' & IEl' & OP' & OEl' & Rin'' & R'' & Ha' & Hain' & Hcod' & HR' & HP' & HE').
    apply HE in HEl. apply HP' in HP0. apply HE'. glu_unfold.
    destruct HEl as (HM & Hp & IT & OT & HAeq & HIT & HOT & HIP & HK & x & y & Hx & Hy & HIx & HOy).
    destruct HP0 as (IT' & OT' & HAeq' & HIT' & HOT' & HIP' & HK').
    split; [eapply exp_subtyp; eauto|].
    split; [eapply per_subtyp_elem; [exact Hsub0|exact HR|exact HR'|exact Hp]|].
    exists IT', OT'. repeat (split; [assumption|]).
    exists x, y. split; [exact Hx|]. split; [exact Hy|].
    destruct (glu_Q' _ _ _ _ Ha) as [HaF _].
    assert (HIx' : IEl' Γ {{{ fst M }}} IT' x) by (eapply HaF; [exact Ha'|exact Hper0|exact HIx|exact HIP']).
    split; [exact HIx'|].
    destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hain Hcod HR HIx) as [Hc [b [Hb Hgb]]].
    destruct (glu_sigma_cod_glu _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha' Hain' Hcod' HR' HIx') as [Hc' [b' [Hb' Hgb']]].
    assert (Hc0 : Rin' x x) by (apply (per_univ_elem_left_det _ _ _ _ _ _ _ Hain Hper0); exact Hc).
    pose proof (Hcodsub _ _ _ _ Hc0 Hb Hb') as Hsubb.
    assert (HΓ : {{ ⊢ Γ }}) by eauto with glu_db.
    assert (HIx'' : IEl' Γ {{{ fst M }}} {{{ IT'[Id] }}} x)
      by (eapply glu_exp_resp_typ'; [exact Ha'|exact HIx'|apply glu_exp_eq_sym, exp_eq_sub_id_typ; exact HIT']).
    pose proof (HK' _ _ _ _ (weakening_id _ HΓ) HIx'') as HOP'.
    eapply IHcod; [exact Hc|exact Hb|exact Hgb'|exact Hsubb|exact HOy|exact HOP'].
  (* eq *)
  - intros j' a' P' El' k HD' Hsub Γ M A A' m HEl HP0.
    destruct (glu_subtyp_eq_inv _ _ _ _ _ Hsub) as [R' Hper].
    assert (HD : glu_univ_elem i (d_eq a m1 m2) P El) by (unfold glu_univ_elem; econstructor; eauto).
    destruct (glu_Q' _ _ _ _ HD) as [HF _]. eapply HF; eauto.
  (* neut *)
  - intros j' a' P' El' k HD' Hsub Γ M A A' m HEl HP0.
    destruct (glu_subtyp_neut_inv _ _ _ _ Hsub) as [R' Hper].
    assert (HD : glu_univ_elem i (d_neut a b) P El) by (unfold glu_univ_elem; econstructor; eauto).
    destruct (glu_Q' _ _ _ _ HD) as [HF _]. eapply HF; eauto.
Qed.
(** * Gluing lemmas *)
Lemma glu_univ_elem_per : forall i a P El, glu_univ_elem i a P El -> exists R, per_univ_elem i a a R.
Proof. exact glu_univ_elem_per'. Qed.
Lemma glu_univ_elem_exists : forall i a a' R, per_univ_elem i a a' R -> exists P El, glu_univ_elem i a P El.
Proof. exact glu_exists'. Qed.
Lemma glu_univ_elem_resp : forall i a P El P' El', glu_univ_elem i a P El ->
    glu_typ_iff P P' -> glu_exp_iff El El' -> glu_univ_elem i a P' El'.
Proof. exact glu_resp'. Qed.

Lemma glu_univ_elem_typ_escape : forall i a P El Γ A, glu_univ_elem i a P El -> P Γ A -> {{ Γ ⊢ A : Type@i }}.
Proof. exact glu_typ_escape'. Qed.
Lemma glu_univ_elem_exp_escape : forall i a P El Γ M A m, glu_univ_elem i a P El -> El Γ M A m ->
    {{ Γ ⊢ M : A }} /\ P Γ A /\ (forall j a' R, per_univ_elem j a a' R -> R m m).
Proof. exact glu_exp_escape'. Qed.

Lemma glu_univ_elem_typ_mono : forall i a P El Γ A Δ σ, glu_univ_elem i a P El -> P Γ A -> weakening Δ Γ σ ->
    P Δ {{{ A[σ] }}}.
Proof. exact glu_typ_mono'. Qed.
Lemma glu_univ_elem_exp_mono : forall i a P El Γ M A m Δ σ, glu_univ_elem i a P El -> El Γ M A m -> weakening Δ Γ σ ->
    El Δ {{{ M[σ] }}} {{{ A[σ] }}} m.
Proof. exact glu_exp_mono'. Qed.

Lemma glu_univ_elem_typ_resp_eq : forall i a P El Γ A A', glu_univ_elem i a P El -> P Γ A ->
    {{ Γ ⊢ A ≈ A' : Type@i }} -> P Γ A'.
Proof. exact glu_typ_resp_eq'. Qed.
Lemma glu_univ_elem_exp_resp_eq : forall i a P El Γ M M' A m, glu_univ_elem i a P El -> El Γ M A m ->
    {{ Γ ⊢ M ≈ M' : A }} -> El Γ M' A m.
Proof. intros; eapply glu_exp_resp_eq'; eauto. Qed.

Lemma glu_univ_elem_typ_cumu : forall i j k a a' R P El P' El' Γ A,
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_univ_elem k a a' R -> i <= j ->
    P Γ A -> P' Γ A.
Proof. intros * H H' Hper Hij HP0. destruct (glu_Q' _ _ _ _ H) as [_ [_ [HC _]]]. eapply HC; eauto. Qed.
Lemma glu_univ_elem_exp_conv : forall i j k a a' R P El P' El' Γ M A A' m,
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
    El Γ M A m -> P' Γ A' -> El' Γ M A' m.
Proof. intros * H H' Hper HEl HP0. destruct (glu_Q' _ _ _ _ H) as [HF _]. eapply HF; eauto. Qed.
Lemma glu_univ_elem_exp_subtyp : forall i j k a a' P El P' El' Γ M A A' m,
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_subtyp k a a' ->
    El Γ M A m -> P' Γ A' -> El' Γ M A' m.
Proof. intros * H H' Hsub HEl HP0. exact (glu_subtyp_gen _ _ _ _ H _ _ _ _ _ H' Hsub _ _ _ _ _ HEl HP0). Qed.
Lemma glu_univ_elem_typ_eq : forall i j k a a' R P El P' El' Γ A A',
    glu_univ_elem i a P El -> glu_univ_elem j a' P' El' -> per_univ_elem k a a' R ->
    P Γ A -> P' Γ A' -> {{ Γ ⊢ A ≈ A' : Type@(max i j) }}.
Proof. exact glu_typ_eq'. Qed.

(** Realizability *)
Lemma glu_univ_elem_typ_readback : forall i a P El Γ A Δ σ W,
    glu_univ_elem i a P El -> P Γ A -> weakening Δ Γ σ -> read_typ (length Δ) a W ->
    {{ Δ ⊢ A[σ] ≈ W : Type@i }}.
Proof. exact glu_typ_readback'. Qed.
Lemma glu_univ_elem_exp_readback : forall i a P El Γ M A m Δ σ W,
    glu_univ_elem i a P El -> El Γ M A m -> weakening Δ Γ σ -> read_nf (length Δ) (d_dom a m) W ->
    {{ Δ ⊢ M[σ] ≈ W : A[σ] }}.
Proof. exact glu_exp_readback'. Qed.
Lemma glu_univ_elem_exp_reflect : forall i a P El Γ M A v,
    glu_univ_elem i a P El -> P Γ A -> {{ Γ ⊢ M : A }} -> per_bot v v ->
    (forall Δ σ (V : ne), weakening Δ Γ σ -> read_ne (length Δ) v V -> {{ Δ ⊢ M[σ] ≈ V : A[σ] }}) ->
    El Γ M A (d_neut a v).
Proof. exact glu_exp_reflect'. Qed.



(** Type changes along equalities at an arbitrary level (raising the gluing level). *)
Lemma glu_univ_elem_typ_resp_eq_lift : forall i k a P El Γ A A',
    glu_univ_elem i a P El -> P Γ A -> {{ Γ ⊢ A ≈ A' : Type@k }} ->
    exists P' El', glu_univ_elem (max i k) a P' El' /\ P' Γ A'.
Proof.
  intros * H HP0 Heq.
  destruct (glu_univ_elem_per' _ _ _ _ H) as [R HR].
  assert (HR' : per_univ_elem (max i k) a a R) by (eapply per_univ_elem_cumu; [exact HR|lia]).
  destruct (glu_exists' _ _ _ _ HR') as (P' & El' & HD').
  exists P', El'. split; [exact HD'|].
  destruct (glu_Q' _ _ _ _ H) as [_ [_ [HC _]]].
  eapply glu_typ_resp_eq'; [exact HD'| eapply HC; [exact HD'|exact HR|lia|exact HP0] | eapply exp_eq_lift; [exact Heq|lia]].
Qed.
Lemma glu_univ_elem_exp_resp_typ_eq : forall i k a P El Γ M A A' m,
    glu_univ_elem i a P El -> El Γ M A m -> {{ Γ ⊢ A ≈ A' : Type@k }} ->
    exists P' El', glu_univ_elem (max i k) a P' El' /\ El' Γ M A' m.
Proof.
  intros * H HEl Heq.
  pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H HEl) as [_ [HP0 _]].
  destruct (glu_univ_elem_typ_resp_eq_lift _ _ _ _ _ _ _ _ H HP0 Heq) as (P' & El' & HD' & HP').
  exists P', El'. split; [exact HD'|].
  destruct (glu_univ_elem_per' _ _ _ _ H) as [R HR].
  destruct (glu_Q' _ _ _ _ H) as [HF _]. eapply HF; [exact HD'|exact HR|exact HEl|exact HP'].
Qed.
Lemma glu_univ_elem_cumu : forall i j a P El, glu_univ_elem i a P El -> i <= j ->
    exists P' El', glu_univ_elem j a P' El' /\ (forall Γ A, P Γ A -> P' Γ A) /\
              (forall Γ M A m, El Γ M A m -> El' Γ M A m).
Proof.
  intros * H Hij.
  destruct (glu_univ_elem_per' _ _ _ _ H) as [R HR].
  assert (HR' : per_univ_elem j a a R) by (eapply per_univ_elem_cumu; [exact HR|lia]).
  destruct (glu_exists' _ _ _ _ HR') as (P' & El' & HD').
  destruct (glu_Q' _ _ _ _ H) as [HF [_ [HC _]]].
  exists P', El'. split; [exact HD'|]. split.
  - intros Γ A HP0. eapply HC; [exact HD'|exact HR|exact Hij|exact HP0].
  - intros Γ M A m HEl.
    pose proof (glu_exp_escape' _ _ _ _ _ _ _ _ H HEl) as [_ [HP0 _]].
    eapply HF; [exact HD'|exact HR|exact HEl|eapply HC; [exact HD'|exact HR|exact Hij|exact HP0]].
Qed.

End Glu.
Export Glu.

(* ===== SoundBase.v ===== *)

Module SoundBase.

(** [glu_ctx Γ ls Δ σ ρ]: [Δ ⊢s σ ® ρ ∈ Γ], where the i-th entry of [Γ] is glued at level [nth i ls].
    Each entry also records that its type is well-formed at its level. *)
Fixpoint glu_ctx (Γ : ctx) (ls : list nat) : ctx -> sub -> env -> Prop :=
  match Γ with
  | nil => fun Δ σ ρ => {{ Δ ⊢s σ : ⋅ }}
  | A :: Γ' =>
      match ls with
      | nil => fun _ _ _ => False
      | i :: ls' => fun Δ σ ρ =>
          {{ Δ ⊢s σ : Γ', A }} /\ {{ Γ' ⊢ A : Type@i }} /\ glu_ctx Γ' ls' Δ {{{ Wk∘σ }}} (drop_env ρ) /\
          exists a P El, eval_exp A (drop_env ρ) a /\ glu_univ_elem i a P El /\
                    El Δ {{{ #0[σ] }}} {{{ A[Wk∘σ] }}} (ρ 0)
      end
  end.

(** Valid level assignments: every entry is glued as a type at its level, uniformly. *)
Fixpoint glu_ctx_valid (Γ : ctx) (ls : list nat) : Prop :=
  match Γ with
  | nil => ls = nil
  | A :: Γ' =>
      match ls with
      | nil => False
      | i :: ls' => glu_ctx_valid Γ' ls' /\
          forall Δ σ ρ, glu_ctx Γ' ls' Δ σ ρ ->
            exists a P El, eval_exp A ρ a /\ glu_univ_elem i a P El /\ P Δ {{{ A[σ] }}}
      end
  end.

Definition glu_rel_exp (Γ : ctx) (M A : exp) : Prop :=
  forall ls, glu_ctx_valid Γ ls ->
    exists i, forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
      exists a m P El, eval_exp A ρ a /\ eval_exp M ρ m /\ glu_univ_elem i a P El /\
                  El Δ {{{ M[σ] }}} {{{ A[σ] }}} m.

Definition glu_rel_sub (Γ : ctx) (τ : sub) (Γ' : ctx) : Prop :=
  forall ls, glu_ctx_valid Γ ls ->
    exists ls', glu_ctx_valid Γ' ls' /\
      forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> exists ρ', eval_sub τ ρ ρ' /\ glu_ctx Γ' ls' Δ {{{ τ∘σ }}} ρ'.

Definition glu_rel_ctx_sub (Γ Γ' : ctx) : Prop :=
  forall ls, glu_ctx_valid Γ ls ->
    exists ls', glu_ctx_valid Γ' ls' /\ forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> glu_ctx Γ' ls' Δ σ ρ.

(** * Syntactic helpers *)
Lemma sb_typ_sub_cong : forall Γ σ σ' Δ A i, {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} ->
    {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }}.
Proof. intros. eapply exp_eq_sub_typ; eauto using exp_eq_refl. Qed.

Lemma sb_exp_sub_cong : forall Γ σ σ' Δ M A, {{ Δ ⊢ M : A }} -> {{ Γ ⊢s σ ≈ σ' : Δ }} ->
    {{ Γ ⊢ M[σ] ≈ M[σ'] : A[σ] }}.
Proof. intros. eapply wf_exp_eq_sub_cong; eauto using exp_eq_refl. Qed.

Lemma sb_var0 : forall Γ A, {{ ⊢ Γ, A }} -> {{ Γ, A ⊢ #0 : A[Wk] }}.
Proof. intros. eapply wf_vlookup; eauto. constructor. Qed.

Lemma sb_ctx_typ : forall Γ A, {{ ⊢ Γ, A }} -> exists i, {{ Γ ⊢ A : Type@i }}.
Proof. intros. apply wf_ctx_extend_inv in H. intuition. Qed.

Lemma sb_teq_trans : forall Γ A B C i j, {{ Γ ⊢ A ≈ B : Type@i }} -> {{ Γ ⊢ B ≈ C : Type@j }} ->
    {{ Γ ⊢ A ≈ C : Type@(max i j) }}.
Proof.
  intros. eapply wf_exp_eq_trans; eapply exp_eq_lift; eauto; lia.
Qed.

Lemma sb_teq_sym : forall Γ A B i, {{ Γ ⊢ A ≈ B : Type@i }} -> {{ Γ ⊢ B ≈ A : Type@i }}.
Proof. intros. now apply wf_exp_eq_sym. Qed.

Lemma sb_eq_conv_sym : forall Γ M M' A A' i, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A' ≈ A : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. intros. eapply exp_eq_conv; eauto using sb_teq_sym. Qed.

Lemma sb_glu_exp_change : forall i a P El Γ M M' A A' m k,
  glu_univ_elem i a P El -> El Γ M A m ->
  {{ Γ ⊢ M ≈ M' : A' }} -> {{ Γ ⊢ A ≈ A' : Type@k }} ->
  exists P' El', glu_univ_elem (max i k) a P' El' /\ El' Γ M' A' m.
Proof.
  intros.
  assert {{ Γ ⊢ M ≈ M' : A }} by (eapply sb_eq_conv_sym; eauto).
  pose proof (glu_univ_elem_exp_resp_eq _ _ _ _ _ _ _ _ _ H H0 H3).
  edestruct glu_univ_elem_exp_resp_typ_eq as (P'&El'&?&?); eauto.
Qed.

Lemma sb_glu_exp_change_lvl : forall i a P El Γ M M' A A' m,
  glu_univ_elem i a P El -> El Γ M A m ->
  {{ Γ ⊢ M ≈ M' : A' }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> El Γ M' A' m.
Proof.
  intros * Hglu HEl HM HA.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu HEl) as (_&HP&_).
  pose proof (glu_univ_elem_typ_resp_eq _ _ _ _ _ _ _ Hglu HP HA) as HP'.
  destruct (glu_univ_elem_per _ _ _ _ Hglu) as [R HR].
  pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu Hglu HR HEl HP') as HEl'.
  eapply glu_univ_elem_exp_resp_eq; eauto.
Qed.

(** * Infrastructure *)
Lemma glu_ctx_wf : forall Γ ls Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> {{ Δ ⊢s σ : Γ }}.
Proof. destruct Γ, ls; simpl; intuition. Qed.

Lemma glu_ctx_ctx_rel : forall Γ ls Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> ctx_rel Γ ρ ρ.
Proof.
  induction Γ; destruct ls; simpl; intros; try contradiction; auto.
  destruct H as (?&?&?&b&P&El&?&?&?).
  split; eauto.
  destruct (glu_univ_elem_per _ _ _ _ H3) as [R ?].
  exists n, b, b, R. repeat split; auto.
  eapply glu_univ_elem_exp_escape; eauto.
Qed.

Lemma glu_ctx_resp_eq : forall Γ ls Δ σ σ' ρ, glu_ctx Γ ls Δ σ ρ -> {{ Δ ⊢s σ ≈ σ' : Γ }} ->
    glu_ctx Γ ls Δ σ' ρ.
Proof.
  induction Γ as [|A Γ IH]; intros [|i ls]; simpl; intros Δ σ σ' ρ H Heq; try contradiction.
  - apply presup_sub_eq in Heq; intuition.
  - apply presup_sub_eq in Heq; intuition.
  - destruct H as (Hσ&Hk&Hg&a&P&El&Hev&Hglu&HEl).
    pose proof (presup_sub_eq _ _ _ _ Heq) as (?&?&?&HΓA).
    assert (Hw : {{ Δ ⊢s Wk∘σ ≈ Wk∘σ' : Γ }}) by (econstructor; eauto; econstructor; eauto).
    split; [auto|]. split; [auto|]. split; [eauto|].
    assert (E1 : {{ Δ ⊢ A[Wk∘σ] ≈ A[Wk∘σ'] : Type@i }}) by (eapply sb_typ_sub_cong; eauto).
    assert (HWk : {{ Γ, A ⊢s Wk : Γ }}) by (econstructor; eauto).
    assert (E2 : {{ Δ ⊢ A[Wk][σ] ≈ A[Wk∘σ] : Type@i }}) by (eapply exp_eq_sub_compose_typ; eauto).
    assert (E3 : {{ Δ ⊢ #0[σ] ≈ #0[σ'] : A[Wk][σ] }}) by (eapply sb_exp_sub_cong; eauto using sb_var0).
    assert (E4 : {{ Δ ⊢ #0[σ] ≈ #0[σ'] : A[Wk∘σ'] }}).
    { eapply exp_eq_conv; eauto. eapply sb_teq_trans; eauto. }
    exists a, P, El. repeat split; auto.
    eapply sb_glu_exp_change_lvl; eauto.
Qed.

Lemma glu_ctx_mono : forall Γ ls Δ Δ' σ τ ρ, glu_ctx Γ ls Δ σ ρ -> weakening Δ' Δ τ ->
    glu_ctx Γ ls Δ' {{{ σ∘τ }}} ρ.
Proof.
  induction Γ as [|A Γ IH]; intros [|i ls]; simpl; intros Δ Δ' σ τ ρ H Hwk; try contradiction;
    pose proof (weakening_wf _ _ _ Hwk) as Hτ.
  - econstructor; eauto.
  - econstructor; eauto.
  - destruct H as (Hσ&Hk&Hg&a&P&El&Hev&Hglu&HEl).
    pose proof (presup_sub _ _ _ Hσ) as (?&HΓA).
    assert (HWk : {{ Γ, A ⊢s Wk : Γ }}) by (econstructor; eauto).
    assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ, A }}) by (econstructor; eauto).
    assert (Has : {{ Δ' ⊢s (Wk∘σ)∘τ ≈ Wk∘(σ∘τ) : Γ }}) by (econstructor; eauto).
    split; [exact Hστ|]. split; [auto|]. split; [eapply glu_ctx_resp_eq; eauto|].
    pose proof (glu_univ_elem_exp_mono _ _ _ _ _ _ _ _ _ _ Hglu HEl Hwk) as HEl'.
    assert (E1 : {{ Δ' ⊢ A[Wk∘σ][τ] ≈ A[Wk∘(σ∘τ)] : Type@i }}).
    { eapply wf_exp_eq_trans.
      - eapply exp_eq_sub_compose_typ; eauto; econstructor; eauto.
      - eapply sb_typ_sub_cong; eauto. }
    assert (E2 : {{ Δ' ⊢ #0[σ][τ] ≈ #0[σ∘τ] : A[Wk∘(σ∘τ)] }}).
    { eapply wf_exp_eq_sym. eapply exp_eq_conv.
      - eapply wf_exp_eq_sub_compose; eauto. eapply sb_var0; eauto.
      - eapply exp_eq_sub_compose_typ; eauto. }
    exists a, P, El. repeat split; auto.
    eapply sb_glu_exp_change_lvl; eauto.
Qed.

Lemma glu_ctx_extend : forall Γ ls Δ σ ρ A i a P El N c,
    glu_ctx Γ ls Δ σ ρ -> {{ Γ ⊢ A : Type@i }} -> eval_exp A ρ a -> glu_univ_elem i a P El ->
    El Δ N {{{ A[σ] }}} c -> glu_ctx (A :: Γ) (i :: ls) Δ {{{ σ,,N }}} (extend_env ρ c).
Proof.
  intros * H HA Hev Hglu HEl.
  pose proof (glu_ctx_wf _ _ _ _ _ H) as Hσ.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu HEl) as (HN&_&_).
  assert (Hext : {{ Δ ⊢s σ,,N : Γ, A }}) by (econstructor; eauto).
  simpl. split; [auto|]. split; [auto|]. split.
  - eapply glu_ctx_resp_eq; eauto. eapply wf_sub_eq_sym. econstructor; eauto.
  - assert (E1 : {{ Δ ⊢ A[σ] ≈ A[Wk∘(σ,,N)] : Type@i }}).
    { eapply sb_typ_sub_cong; eauto. eapply wf_sub_eq_sym. econstructor; eauto. }
    assert (E2 : {{ Δ ⊢ N ≈ #0[σ,,N] : A[Wk∘(σ,,N)] }}).
    { eapply exp_eq_conv; eauto. eapply wf_exp_eq_sym. econstructor; eauto. }
    exists a, P, El. repeat split; auto.
    eapply sb_glu_exp_change_lvl; eauto.
Qed.

Lemma sb_glu_ctx_lookup : forall Γ ls Δ σ ρ x A, glu_ctx Γ ls Δ σ ρ -> {{ #x : A ∈ Γ }} ->
    {{ Γ ⊢ A : Type@(nth x ls 0) }} /\
    exists a P El, eval_exp A ρ a /\ glu_univ_elem (nth x ls 0) a P El /\
              El Δ {{{ #x[σ] }}} {{{ A[σ] }}} (ρ x).
Proof.
  intros * H Hl. revert ls Δ σ ρ H.
  induction Hl as [A Γ|n A Γ B Hl IH]; intros [|i ls] Δ σ ρ H; simpl in H; try contradiction;
    destruct H as (Hσ&Hk&Hg&a&P&El&Hev&Hglu&HEl);
    pose proof (presup_sub _ _ _ Hσ) as (?&HΓA).
  - assert (HWk : {{ Γ, A ⊢s Wk : Γ }}) by (econstructor; eauto).
    simpl. split; [eapply exp_sub_typ; eauto|].
    assert (E1 : {{ Δ ⊢ A[Wk∘σ] ≈ A[Wk][σ] : Type@i }})
      by (eapply wf_exp_eq_sym; eapply exp_eq_sub_compose_typ; eauto).
    assert (E2 : {{ Δ ⊢ #0[σ] ≈ #0[σ] : A[Wk][σ] }})
      by (eapply exp_eq_refl; econstructor; eauto using sb_var0).
    exists a, P, El. repeat split; auto.
    + econstructor; eauto. constructor.
    + eapply sb_glu_exp_change_lvl; eauto.
  - assert (HWk : {{ Γ, B ⊢s Wk : Γ }}) by (econstructor; eauto).
    destruct (IH _ _ _ _ Hg) as (HA0&a'&P'&El'&Hev'&Hglu'&HEl').
    simpl. split; [eapply exp_sub_typ; eauto|].
    assert (E1 : {{ Δ ⊢ A[Wk∘σ] ≈ A[Wk][σ] : Type@(nth n ls 0) }})
      by (eapply wf_exp_eq_sym; eapply exp_eq_sub_compose_typ; eauto).
    assert (Hv : {{ Γ ⊢ #n : A }}) by (econstructor; eauto; apply wf_ctx_extend_inv in HΓA; intuition).
    assert (E2 : {{ Δ ⊢ #n[Wk∘σ] ≈ #(S n)[σ] : A[Wk][σ] }}).
    { eapply wf_exp_eq_trans.
      - eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; eauto|exact E1].
      - eapply wf_exp_eq_sub_cong; [|eapply sub_eq_refl; eauto].
        econstructor; eauto. }
    exists a', P', El'. repeat split; auto.
    + econstructor; eauto. constructor.
    + eapply sb_glu_exp_change_lvl; eauto.
Qed.

Lemma glu_ctx_lookup : forall Γ ls Δ σ ρ x A, glu_ctx Γ ls Δ σ ρ -> {{ #x : A ∈ Γ }} ->
    exists a P El, eval_exp A ρ a /\ glu_univ_elem (nth x ls 0) a P El /\
              El Δ {{{ #x[σ] }}} {{{ A[σ] }}} (ρ x).
Proof. intros. eapply sb_glu_ctx_lookup; eauto. Qed.

Lemma sb_glu_univ_inv : forall k j P El, glu_univ_elem k (d_univ j) P El ->
    j < k /\ glu_typ_iff P (univ_glu_typ_pred j k) /\ glu_exp_iff El (univ_glu_exp_pred j k (glu_UG k)).
Proof. intros. unfold glu_univ_elem in H. inversion H; subst; auto. Qed.

Lemma sb_glu_univ : forall j, glu_univ_elem (S j) (d_univ j) (univ_glu_typ_pred j (S j)) (univ_glu_exp_pred j (S j) (glu_UG (S j))).
Proof. intros. unfold glu_univ_elem. econstructor; try lia; intros ? ?; try intros ? ?; reflexivity. Qed.

Lemma sb_glu_nat_inv : forall k P El, glu_univ_elem k d_nat P El ->
    glu_typ_iff P (nat_glu_typ_pred k) /\ glu_exp_iff El (nat_glu_exp_pred k).
Proof. intros. unfold glu_univ_elem in H. inversion H; subst; auto. Qed.

Lemma sb_glu_nat : forall k, glu_univ_elem k d_nat (nat_glu_typ_pred k) (nat_glu_exp_pred k).
Proof. intros. unfold glu_univ_elem. econstructor; intros ? ?; try intros ? ?; reflexivity. Qed.

Lemma sb_typ_inv : forall Γ ls A i Δ σ ρ, glu_rel_exp Γ A {{{ Type@i }}} -> glu_ctx_valid Γ ls ->
    glu_ctx Γ ls Δ σ ρ ->
    exists a P El, eval_exp A ρ a /\ glu_univ_elem i a P El /\ P Δ {{{ A[σ] }}}.
Proof.
  intros * HA Hv H.
  destruct (HA _ Hv) as [k Hk].
  destruct (Hk _ _ _ H) as (a0&m&P0&El0&Hev0&Hev&Hglu&HEl).
  inversion Hev0; subst.
  apply sb_glu_univ_inv in Hglu as (Hlt&_&HElU).
  apply HElU in HEl as (_&_&_&P&El&HUG&HP).
  rewrite glu_UG_spec in HUG by lia.
  exists m, P, El; auto.
Qed.

Lemma glu_ctx_valid_extend : forall Γ ls A i, glu_ctx_valid Γ ls -> glu_rel_exp Γ A {{{ Type@i }}} ->
    glu_ctx_valid (A :: Γ) (i :: ls).
Proof. intros. simpl. split; auto. intros. eapply sb_typ_inv; eauto. Qed.

Lemma glu_rel_exp_typ_inv : forall Γ ls A i Δ σ ρ, glu_rel_exp Γ A {{{ Type@i }}} -> glu_ctx_valid Γ ls ->
    glu_ctx Γ ls Δ σ ρ ->
    exists a P El, eval_exp A ρ a /\ glu_univ_elem i a P El /\ P Δ {{{ A[σ] }}}.
Proof. exact sb_typ_inv. Qed.

Lemma glu_rel_exp_typ_intro : forall Γ A i,
    (forall ls, glu_ctx_valid Γ ls -> forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
       exists a P El, eval_exp A ρ a /\ glu_univ_elem i a P El /\ P Δ {{{ A[σ] }}}) ->
    glu_rel_exp Γ A {{{ Type@i }}}.
Proof.
  intros * HA ls Hv. exists (S i). intros Δ σ ρ H.
  destruct (HA _ Hv _ _ _ H) as (a&P&El&Hev&Hglu&HP).
  pose proof (glu_ctx_wf _ _ _ _ _ H) as Hσ.
  exists (d_univ i), a, (univ_glu_typ_pred i (S i)), (univ_glu_exp_pred i (S i) (glu_UG (S i))).
  repeat split; eauto using sb_glu_univ.
  - econstructor.
  - eapply exp_conv.
    + eapply glu_univ_elem_typ_escape; eauto.
    + eapply wf_exp_eq_sym. econstructor; eauto.
  - econstructor; eauto.
  - apply glu_univ_elem_per in Hglu. auto.
  - exists P, El. rewrite glu_UG_spec by lia. auto.
Qed.

End SoundBase.
Export SoundBase.

(* ===== SoundPi.v ===== *)

Module SoundPi.

Ltac sp_split := repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac sp_conj := repeat match goal with |- _ /\ _ => split end.

(** * Syntactic helpers *)
Lemma sp_ctx_of_exp : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}.
Proof. intros; edestruct presup_exp; eauto. Qed.

Lemma sp_ctx_of_sub : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }}.
Proof. intros; edestruct presup_sub; eauto. Qed.

Lemma sp_ctx_of_sub_r : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }}.
Proof. intros; edestruct presup_sub; eauto. Qed.

Lemma sp_ctx_ext : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, A }}.
Proof. intros; econstructor; eauto using sp_ctx_of_exp. Qed.

Lemma sp_eq_sym : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' ≈ M : A }}.
Proof. intros; eapply wf_exp_eq_sym; eauto. Qed.

Lemma sp_eq_trans : forall Γ M M' M'' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' ≈ M'' : A }} -> {{ Γ ⊢ M ≈ M'' : A }}.
Proof. intros; eapply wf_exp_eq_trans; eauto. Qed.

Lemma sp_seq_sym : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' ≈ σ : Δ }}.
Proof. intros; eapply wf_sub_eq_sym; eauto. Qed.

Lemma sp_seq_trans : forall Γ σ σ' σ'' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' ≈ σ'' : Δ }} -> {{ Γ ⊢s σ ≈ σ'' : Δ }}.
Proof. intros; eapply wf_sub_eq_trans; eauto. Qed.

Lemma sp_typ_sub_eq : forall Γ σ σ' Δ A i, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Δ ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ] ≈ A[σ'] : Type@i }}.
Proof. intros; eapply exp_eq_sub_typ; eauto using exp_eq_refl. Qed.

Lemma sp_compose_typ : forall Γ τ Γ' σ Γ'' A i, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ∘τ] ≈ A[σ][τ] : Type@i }}.
Proof. intros; eapply sp_eq_sym, exp_eq_sub_compose_typ; eauto. Qed.

Lemma sp_sub_compose : forall Γ τ Γ' σ Γ'', {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ ⊢s σ∘τ : Γ'' }}.
Proof. intros; econstructor; eauto. Qed.

Lemma sp_exp_sub : forall Γ σ Δ M A, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M : A }} -> {{ Γ ⊢ M[σ] : A[σ] }}.
Proof. intros; econstructor; eauto. Qed.

Lemma sp_exp_eq_sub : forall Γ σ Δ M M' A, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M[σ] ≈ M'[σ] : A[σ] }}.
Proof. intros; econstructor; eauto using sub_eq_refl. Qed.

(** typing of a term along a type equality *)
Lemma sp_conv : forall Γ M A A' i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof. intros; eapply exp_conv; eauto. Qed.
Lemma sp_conv_eq : forall Γ M M' A A' i, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M ≈ M' : A' }}.
Proof. intros; eapply exp_eq_conv; eauto. Qed.

(** (Id,,N)∘σ ≈ σ,,N[σ] *)
Lemma sp_id_ext_compose : forall Γ Δ σ N A i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ N : A }} -> {{ Δ ⊢s σ : Γ }} ->
    {{ Δ ⊢s (Id,,N)∘σ ≈ σ,,N[σ] : Γ, A }}.
Proof.
  intros * HA HN Hσ.
  assert {{ ⊢ Γ }} by eauto using sp_ctx_of_exp.
  assert {{ Γ ⊢s Id : Γ }} by (econstructor; eauto).
  eapply sp_seq_trans.
  - eapply wf_sub_eq_extend_compose; eauto.
    eapply sp_conv; eauto. eapply sp_eq_sym, exp_eq_sub_id_typ; eauto.
  - eapply wf_sub_eq_extend_cong; eauto.
    + eapply wf_sub_eq_id_compose_right; eauto.
    + eapply exp_eq_refl. eapply sp_conv; [eapply sp_exp_sub; eauto |].
      eapply sp_typ_sub_eq; eauto. eapply sp_seq_sym, wf_sub_eq_id_compose_right; eauto.
Qed.

(** q σ ∘ (τ,,N) ≈ (σ∘τ),,N *)
Lemma sp_q_ext_compose : forall Γ Δ Δ' σ τ N A i,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
    {{ Δ' ⊢s (q σ)∘(τ,,N) ≈ (σ∘τ),,N : Γ, A }}.
Proof.
  intros * Hσ HA Hτ HN. simpl.
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HWk : {{ Δ, A[σ] ⊢s Wk : Δ }}) by (eapply sub_weaken; eauto).
  assert (HσWk : {{ Δ, A[σ] ⊢s σ∘Wk : Γ }}) by (eapply sp_sub_compose; eauto).
  assert (H0 : {{ Δ, A[σ] ⊢ #0 : A[σ∘Wk] }}).
  { eapply sp_conv. econstructor; [eapply sp_ctx_ext; eauto | econstructor].
    eapply exp_eq_sub_compose_typ; eauto. }
  assert (HτN : {{ Δ' ⊢s τ,,N : Δ, A[σ] }}) by (econstructor; eauto).
  assert (Hassoc : {{ Δ' ⊢s (σ∘Wk)∘(τ,,N) ≈ σ∘τ : Γ }}).
  { eapply sp_seq_trans. eapply wf_sub_eq_compose_assoc; eauto.
    eapply wf_sub_eq_compose_cong; [| eapply sub_eq_refl; eauto].
    eapply wf_sub_eq_p_extend; eauto. }
  eapply sp_seq_trans.
  - eapply wf_sub_eq_extend_compose; eauto.
  - eapply wf_sub_eq_extend_cong; eauto.
    eapply sp_conv_eq. eapply wf_exp_eq_var_0_sub; eauto.
    eapply wf_exp_eq_trans. eapply exp_eq_sub_compose_typ; eauto.
    eapply sp_typ_sub_eq; eauto using sp_seq_sym.
Qed.

(** Typing of q σ ∘ (Id,,N[σ]) etc *)
Lemma sp_q_id_ext : forall Γ Δ σ N A i,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢ N : A[σ] }} ->
    {{ Δ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Γ, A }}.
Proof.
  intros * Hσ HA HN.
  assert {{ ⊢ Δ }} by eauto using sp_ctx_of_sub.
  assert {{ Δ ⊢s Id : Δ }} by (econstructor; eauto).
  assert {{ Δ ⊢ A[σ] : Type@i }} by (eapply exp_sub_typ; eauto).
  eapply sp_seq_trans. eapply sp_q_ext_compose; eauto.
  - eapply sp_conv; eauto. eapply sp_eq_sym, exp_eq_sub_id_typ; eauto.
  - eapply wf_sub_eq_extend_cong; eauto.
    + eapply wf_sub_eq_id_compose_left; eauto.
    + eapply exp_eq_refl. eapply sp_conv; eauto.
      eapply sp_typ_sub_eq; eauto. eapply sp_seq_sym, wf_sub_eq_id_compose_left; eauto.
Qed.


(** * Semantic helpers *)
Lemma sp_glu_pi_inv : forall i a ρ B P El, glu_univ_elem i (d_pi a ρ B) P El ->
    exists IP IEl (OP : domain -> glu_typ_pred) (OEl : domain -> glu_exp_pred) Rin R,
      glu_univ_elem i a IP IEl /\ per_univ_elem i a a Rin /\
      (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) /\
      per_univ_elem i (d_pi a ρ B) (d_pi a ρ B) R /\
      glu_typ_iff P (pi_glu_typ_pred i IP IEl OP) /\
      glu_exp_iff El (pi_glu_exp_pred i IP IEl OP OEl R).
Proof. intros. unfold glu_univ_elem in *. inversion H; subst. do 6 eexists; sp_conj; eauto. Qed.

Lemma sp_glu_sigma_inv : forall i a ρ B P El, glu_univ_elem i (d_sigma a ρ B) P El ->
    exists IP IEl (OP : domain -> glu_typ_pred) (OEl : domain -> glu_exp_pred) Rin R,
      glu_univ_elem i a IP IEl /\ per_univ_elem i a a Rin /\
      (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem i b (OP c) (OEl c)) /\
      per_univ_elem i (d_sigma a ρ B) (d_sigma a ρ B) R /\
      glu_typ_iff P (sigma_glu_typ_pred i IP IEl OP) /\
      glu_exp_iff El (sigma_glu_exp_pred i IP IEl OP OEl R).
Proof. intros. unfold glu_univ_elem in *. inversion H; subst. do 6 eexists; sp_conj; eauto. Qed.

Lemma sp_glu_eq_inv : forall i a m1 m2 P El, glu_univ_elem i (d_eq a m1 m2) P El ->
    exists IP IEl Ra R,
      glu_univ_elem i a IP IEl /\ per_univ_elem i a a Ra /\
      per_univ_elem i (d_eq a m1 m2) (d_eq a m1 m2) R /\
      glu_typ_iff P (eq_glu_typ_pred i IP IEl m1 m2) /\
      glu_exp_iff El (eq_glu_exp_pred i IP IEl m1 m2 R).
Proof. intros. unfold glu_univ_elem in *. inversion H; subst. do 4 eexists; sp_conj; eauto. Qed.

Lemma sp_per_eq_inv : forall k a m1 m2 a' m1' m2' R, per_univ_elem k (d_eq a m1 m2) (d_eq a' m1' m2') R ->
    exists Ra, per_univ_elem k a a' Ra /\ Ra m1 m1' /\ Ra m2 m2' /\ rel_iff R (per_eq Ra m1 m2).
Proof. intros. unfold per_univ_elem in *. inversion H; subst. eexists; sp_conj; eauto. Qed.

(** gluings of the same semantic type at the same level agree *)
Lemma sp_typ_same : forall i a P El P' El' Γ A,
    glu_univ_elem i a P El -> glu_univ_elem i a P' El' -> P Γ A -> P' Γ A.
Proof.
  intros * H H0 **. destruct (glu_univ_elem_per _ _ _ _ H) as [R HR].
  eapply (glu_univ_elem_typ_cumu i i i a a R P El P' El'); eauto.
Qed.

Lemma sp_exp_same : forall i j a P El P' El' Γ M A A' m,
    glu_univ_elem i a P El -> glu_univ_elem j a P' El' -> El Γ M A m -> P' Γ A' -> El' Γ M A' m.
Proof.
  intros * H H0 **. destruct (glu_univ_elem_per _ _ _ _ H) as [R HR].
  eapply (glu_univ_elem_exp_conv i j i a a R P El P' El'); eauto.
Qed.

Lemma sp_eval_det_typ : forall M ρ m1 m2, eval_exp M ρ m1 -> eval_exp M ρ m2 -> m1 = m2.
Proof. eapply eval_exp_det. Qed.

Lemma sp_per_typ : forall Γ ls T k Δ σ ρ t, {{ Γ ⊢ T : Type@k }} -> glu_ctx Γ ls Δ σ ρ -> eval_exp T ρ t ->
    exists R, per_univ_elem k t t R.
Proof.
  intros * HT Hg Ht.
  pose proof (completeness_fundamental_exp _ _ _ HT) as Hv.
  eapply valid_exp_eq_typ_inv in Hv; [| eapply glu_ctx_ctx_rel; eauto].
  destruct Hv as (t1 & t1' & R & E1 & E2 & Hp).
  pose proof (eval_exp_det _ _ _ _ Ht E1). pose proof (eval_exp_det _ _ _ _ Ht E2). subst. eauto.
Qed.

Lemma sp_per_elem : forall Γ ls M T Δ σ ρ t t' m k R, {{ Γ ⊢ M : T }} -> glu_ctx Γ ls Δ σ ρ ->
    eval_exp T ρ t -> eval_exp M ρ m -> per_univ_elem k t t' R -> R m m.
Proof.
  intros * HM Hg Ht Hm Hp.
  pose proof (valid_exp_eq_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HM)) as Hv.
  destruct (Hv ρ ρ) as (i & a & a' & R1 & m1 & m1' & Ea & Ea' & Hp1 & Em & Em' & HR);
    [eapply glu_ctx_ctx_rel; eauto |].
  pose proof (eval_exp_det _ _ _ _ Ht Ea). pose proof (eval_exp_det _ _ _ _ Hm Em).
  pose proof (eval_exp_det _ _ _ _ Hm Em'). subst.
  eapply (per_univ_elem_left_det _ _ _ _ _ _ _ Hp1 Hp); eauto.
Qed.

(** gluing of a semantic type known to be a type at level [k] *)
Lemma sp_glu_of_typ : forall Γ ls T k Δ σ ρ t, {{ Γ ⊢ T : Type@k }} -> glu_ctx Γ ls Δ σ ρ -> eval_exp T ρ t ->
    exists P El, glu_univ_elem k t P El.
Proof.
  intros. edestruct sp_per_typ as [R]; eauto. eapply glu_univ_elem_exists; eauto.
Qed.

(** membership in the PER for glued elements *)
Lemma sp_glu_elem_per : forall i a P El Γ M A m k a' R, glu_univ_elem i a P El -> El Γ M A m ->
    per_univ_elem k a a' R -> R m m.
Proof. intros * H H0 H1. destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ H H0) as (? & ? & Hm). exact (Hm _ _ _ H1). Qed.

(** ⊢ Δ for a glued substitution *)
Lemma sp_glu_ctx_wf_ctx : forall Γ ls Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> {{ ⊢ Δ }}.
Proof. intros. eapply sp_ctx_of_sub, glu_ctx_wf; eauto. Qed.


(** * Evaluation inversions *)
Lemma sp_eval_pi_inv : forall A B ρ t, eval_exp {{{ Π A B }}} ρ t -> exists a, t = d_pi a ρ B /\ eval_exp A ρ a.
Proof. intros. inversion H; subst; eauto. Qed.
Lemma sp_eval_sigma_inv : forall A B ρ t, eval_exp {{{ Σ A B }}} ρ t -> exists a, t = d_sigma a ρ B /\ eval_exp A ρ a.
Proof. intros. inversion H; subst; eauto. Qed.
Lemma sp_eval_eq_inv : forall A M N ρ t, eval_exp {{{ Eq A M N }}} ρ t ->
    exists a m n, t = d_eq a m n /\ eval_exp A ρ a /\ eval_exp M ρ m /\ eval_exp N ρ n.
Proof. intros. inversion H; subst; do 3 eexists; eauto. Qed.
Lemma sp_eval_sub_id_ext_inv : forall B M ρ t m, eval_exp {{{ B[Id,,M] }}} ρ t -> eval_exp M ρ m ->
    eval_exp B (extend_env ρ m) t.
Proof.
  intros * H Hm. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub a_id _ _ |- _ => inversion H; subst end.
  match goal with H1 : eval_exp M _ ?m1 |- _ => pose proof (eval_exp_det _ _ _ _ Hm H1); subst end.
  eauto.
Qed.
Lemma sp_eval_sub_id_ext : forall B M ρ t m, eval_exp B (extend_env ρ m) t -> eval_exp M ρ m ->
    eval_exp {{{ B[Id,,M] }}} ρ t.
Proof. intros. econstructor; [econstructor; [econstructor | eauto] | eauto]. Qed.
Lemma sp_eval_wk : forall A ρ a c, eval_exp A ρ a -> eval_exp {{{ A[Wk] }}} (extend_env ρ c) a.
Proof. intros. econstructor; [econstructor | exact H]. Qed.
Lemma sp_eval_E0 : forall A ρ a m1 m2, eval_exp A ρ a ->
    eval_exp {{{ Eq A[Wk∘Wk] #1 #0 }}} (extend_env (extend_env ρ m1) m2) (d_eq a m1 m2).
Proof.
  intros. econstructor; [| econstructor | econstructor].
  econstructor; [econstructor; [econstructor | econstructor] | exact H].
Qed.
Lemma sp_eval_ext3 : forall B M1 M2 N ρ m1 m2 n t,
    eval_exp M1 ρ m1 -> eval_exp M2 ρ m2 -> eval_exp N ρ n ->
    eval_exp B (extend_env (extend_env (extend_env ρ m1) m2) n) t ->
    eval_exp {{{ B[Id,,M1,,M2,,N] }}} ρ t.
Proof. intros. econstructor; [repeat econstructor; eauto | eauto]. Qed.
Lemma sp_eval_BRT_inv : forall A B ρ t, eval_exp {{{ B[Id,,#0,,refl A[Wk] #0] }}} ρ t ->
    eval_exp B (extend_env (extend_env ρ (ρ 0)) (d_refl (ρ 0))) t.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  repeat match goal with H : eval_exp (a_var _) _ _ |- _ => inversion H; subst; clear H end.
  repeat match goal with H : eval_exp (a_refl _ _) _ _ |- _ => inversion H; subst; clear H end.
  repeat match goal with H : eval_exp (a_var _) _ _ |- _ => inversion H; subst; clear H end.
  eauto.
Qed.
Lemma sp_eval_wkwk_inv : forall A ρ a, eval_exp {{{ A[Wk][Wk] }}} ρ a -> eval_exp {{{ A[Wk∘Wk] }}} ρ a.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_exp (a_sub _ _) _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst; clear H end.
  econstructor; [econstructor; econstructor | eauto].
Qed.

(** * More syntactic helpers on types *)
Lemma sp_typ_q_ext : forall Γ Δ Δ' σ τ N A B i k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@k }} ->
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ N : A[σ][τ] }} ->
    {{ Δ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@k }}.
Proof.
  intros.
  assert {{ Δ ⊢ A[σ] : Type@i }} by (eapply exp_sub_typ; eauto).
  assert {{ Δ' ⊢s τ,,N : Δ, A[σ] }} by (econstructor; eauto).
  eapply sp_eq_trans. eapply exp_eq_sub_compose_typ; eauto. eapply sub_q; eauto.
  eapply sp_typ_sub_eq; eauto. eapply sp_q_ext_compose; eauto.
Qed.

Lemma sp_typ_q_id : forall Γ Δ σ N A B i k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@k }} -> {{ Δ ⊢ N : A[σ] }} ->
    {{ Δ ⊢ B[q σ][Id,,N] ≈ B[σ,,N] : Type@k }}.
Proof.
  intros.
  assert {{ ⊢ Δ }} by eauto using sp_ctx_of_sub.
  assert {{ Δ ⊢ A[σ] : Type@i }} by (eapply exp_sub_typ; eauto).
  assert {{ Δ ⊢s Id,,N : Δ, A[σ] }} by (eapply sub_id_extend; eauto).
  eapply sp_eq_trans. eapply exp_eq_sub_compose_typ; eauto. eapply sub_q; eauto.
  eapply sp_typ_sub_eq; eauto. eapply sp_q_id_ext; eauto.
Qed.

Lemma sp_typ_id_ext : forall Γ Δ σ N A B i k,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N : A }} -> {{ Δ ⊢s σ : Γ }} ->
    {{ Δ ⊢ B[Id,,N][σ] ≈ B[σ,,N[σ]] : Type@k }}.
Proof.
  intros.
  eapply sp_eq_trans. eapply exp_eq_sub_compose_typ; eauto. eapply sub_id_extend; eauto.
  eapply sp_typ_sub_eq; eauto. eapply sp_id_ext_compose; eauto.
Qed.

(** * Kripke codomain condition for Π / Σ *)
Lemma sp_cod_kripke : forall Γ ls Δ σ ρ A B i k kB a PA ElA IP IEl (OP : domain -> glu_typ_pred) (OEl : domain -> glu_exp_pred) Rin,
    glu_ctx Γ ls Δ σ ρ -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@k }} ->
    eval_exp A ρ a -> glu_univ_elem i a PA ElA -> PA Δ {{{ A[σ] }}} ->
    glu_univ_elem k a IP IEl -> per_univ_elem k a a Rin ->
    (forall c b, Rin c c -> eval_exp B (extend_env ρ c) b -> glu_univ_elem k b (OP c) (OEl c)) ->
    (forall Δ' δ ρ', glu_ctx (A :: Γ) (i :: ls) Δ' δ ρ' ->
       exists b PB ElB, eval_exp B ρ' b /\ glu_univ_elem kB b PB ElB /\ PB Δ' {{{ B[δ] }}}) ->
    kB <= k ->
    forall Δ' τ N c, weakening Δ' Δ τ -> IEl Δ' N {{{ A[σ][τ] }}} c -> OP c Δ' {{{ B[q σ][τ,,N] }}}.
Proof.
  intros * Hg HA HB Ea HgluA HPA HgI HpI HgO HBglu Hle * Hwk HN.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_wf; eauto).
  assert (HRin : Rin c c) by (eapply sp_glu_elem_per; eauto).
  assert (HPAτ : PA Δ' {{{ A[σ][τ] }}}) by (eapply glu_univ_elem_typ_mono; [exact HgluA | exact HPA | exact Hwk]).
  assert (HPAστ : PA Δ' {{{ A[σ∘τ] }}}).
  { eapply glu_univ_elem_typ_resp_eq; [exact HgluA | exact HPAτ |]. eapply exp_eq_sub_compose_typ; eauto. }
  assert (HN' : ElA Δ' N {{{ A[σ∘τ] }}} c) by (eapply sp_exp_same; [exact HgI | exact HgluA | exact HN | exact HPAστ]).
  assert (Hg' : glu_ctx (A :: Γ) (i :: ls) Δ' {{{ (σ∘τ),,N }}} (extend_env ρ c)).
  { eapply glu_ctx_extend; [eapply glu_ctx_mono; eauto | exact HA | exact Ea | exact HgluA | exact HN']. }
  destruct (HBglu _ _ _ Hg') as (b & PB & ElB & Eb & HgluB & HPB).
  pose proof (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ HgI HN) as (HNt & _).
  destruct (glu_univ_elem_per _ _ _ _ HgluB) as [RB HRB].
  eapply glu_univ_elem_typ_resp_eq; [eapply HgO; eauto | |].
  - eapply glu_univ_elem_typ_cumu; [exact HgluB | eapply HgO; eauto | exact HRB | exact Hle | exact HPB].
  - eapply sp_eq_sym, sp_typ_q_ext; eauto.
Qed.

(** gluing of a type uniformly at its level (from [glu_rel_exp]) *)
Lemma sp_typ_glu_of_rel : forall Γ ls B k, glu_rel_exp Γ B {{{ Type@k }}} -> glu_ctx_valid Γ ls ->
    forall Δ' δ ρ', glu_ctx Γ ls Δ' δ ρ' ->
       exists b PB ElB, eval_exp B ρ' b /\ glu_univ_elem k b PB ElB /\ PB Δ' {{{ B[δ] }}}.
Proof. intros. eapply glu_rel_exp_typ_inv; eauto. Qed.

(** * Π *)
Lemma glu_rel_exp_pi : forall Γ A B i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    glu_rel_exp Γ {{{ Π A B }}} {{{ Type@i }}}.
Proof.
  intros * HA HgA HB HgB.
  apply glu_rel_exp_typ_intro. intros ls Hls Δ σ ρ Hg.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  assert (Ht : eval_exp {{{ Π A B }}} ρ (d_pi a ρ B)) by (econstructor; eauto).
  assert (HΠ : {{ Γ ⊢ Π A B : Type@i }}) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HΠ Hg Ht) as (P & El & Hglu).
  exists (d_pi a ρ B), P, El. sp_conj; eauto.
  destruct (sp_glu_pi_inv _ _ _ _ _ _ Hglu) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  apply HP. hnf.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  exists {{{ A[σ] }}}, {{{ B[q σ] }}}. sp_conj.
  - eapply wf_exp_eq_pi_sub; eauto.
  - eapply exp_sub_typ; eauto.
  - eapply exp_sub_typ; eauto. eapply sub_q; eauto.
  - eapply sp_typ_same; [exact HgluA | exact HgI | exact HPA].
  - eapply sp_cod_kripke; [exact Hg | exact HA | exact HB | exact Ea | exact HgluA | exact HPA | exact HgI | exact HpI | exact HgO
                          | eapply sp_typ_glu_of_rel; [exact HgB | exact Hls'] | lia].
Qed.

(** * λ *)
Lemma sp_glu_ctx_ext_wk : forall Γ ls Δ σ ρ A i a PA ElA k IP IEl Δ' τ N c,
    glu_ctx Γ ls Δ σ ρ -> {{ Γ ⊢ A : Type@i }} -> eval_exp A ρ a -> glu_univ_elem i a PA ElA ->
    PA Δ {{{ A[σ] }}} -> weakening Δ' Δ τ -> glu_univ_elem k a IP IEl -> IEl Δ' N {{{ A[σ][τ] }}} c ->
    glu_ctx (A :: Γ) (i :: ls) Δ' {{{ (σ∘τ),,N }}} (extend_env ρ c).
Proof.
  intros * Hg HA Ea HgluA HPA Hwk HgI HN.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_wf; eauto).
  assert (HPAτ : PA Δ' {{{ A[σ][τ] }}}) by (eapply glu_univ_elem_typ_mono; [exact HgluA | exact HPA | exact Hwk]).
  assert (HPAστ : PA Δ' {{{ A[σ∘τ] }}}).
  { eapply glu_univ_elem_typ_resp_eq; [exact HgluA | exact HPAτ |]. eapply exp_eq_sub_compose_typ; eauto. }
  eapply glu_ctx_extend; [eapply glu_ctx_mono; eauto | exact HA | exact Ea | exact HgluA |].
  eapply sp_exp_same; [exact HgI | exact HgluA | exact HN | exact HPAστ].
Qed.

Lemma sp_term_q_id : forall Γ Δ σ N A M C i k,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ M : C }} -> {{ Γ, A ⊢ C : Type@k }} -> {{ Δ ⊢ N : A[σ] }} ->
    {{ Δ ⊢ M[q σ][Id,,N] ≈ M[σ,,N] : C[σ,,N] }}.
Proof.
  intros * Hσ HA HM HC HN.
  assert {{ ⊢ Δ }} by eauto using sp_ctx_of_sub.
  assert {{ Δ ⊢ A[σ] : Type@i }} by (eapply exp_sub_typ; eauto).
  assert (Hid : {{ Δ ⊢s Id,,N : Δ, A[σ] }}) by (eapply sub_id_extend; eauto).
  assert (Hq : {{ Δ, A[σ] ⊢s q σ : Γ, A }}) by (eapply sub_q; eauto).
  assert (Hqe : {{ Δ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Γ, A }}) by (eapply sp_q_id_ext; eauto).
  eapply sp_conv_eq; [| eapply sp_typ_sub_eq; [exact Hqe | exact HC]].
  eapply sp_eq_trans.
  - eapply sp_eq_sym. eapply wf_exp_eq_sub_compose; eauto.
  - eapply wf_exp_eq_sub_cong; [eapply exp_eq_refl; exact HM | exact Hqe].
Qed.

Lemma glu_rel_exp_fn : forall Γ A M B i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ M : B }} -> glu_rel_exp (A :: Γ) M B ->
    glu_rel_exp Γ {{{ λ A M }}} {{{ Π A B }}}.
Proof.
  intros * HA0 HgA HM HgM ls Hls.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM _ Hls') as [jM HgM'].
  destruct (presup_exp _ _ _ HM) as (_ & j0 & HB0).
  assert (HBglu : forall Δ' δ ρ', glu_ctx (A :: Γ) (i :: ls) Δ' δ ρ' ->
             exists b PB ElB, eval_exp B ρ' b /\ glu_univ_elem jM b PB ElB /\ PB Δ' {{{ B[δ] }}}).
  { intros * Hg'. destruct (HgM' _ _ _ Hg') as (b & m & PB & ElB & Eb & _ & HgluB & HElB).
    destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ HgluB HElB) as (_ & HPB & _). eauto 6. }
  exists (max (max i jM) j0). intros Δ σ ρ Hg.
  set (k := max (max i jM) j0).
  assert (HA : {{ Γ ⊢ A : Type@k }}) by (eapply exp_lift; [exact HA0 | unfold k; lia]).
  assert (HB : {{ Γ, A ⊢ B : Type@k }}) by (eapply exp_lift; [exact HB0 | unfold k; lia]).
  assert (Hle : jM <= k) by (unfold k; lia).
  assert (Hle' : i <= k) by (unfold k; lia).
  clearbody k.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  assert (HΠ : {{ Γ ⊢ Π A B : Type@k }}) by (econstructor; eauto).
  assert (Ht : eval_exp {{{ Π A B }}} ρ (d_pi a ρ B)) by (econstructor; eauto).
  assert (Hfn : {{ Γ ⊢ λ A M : Π A B }}) by (econstructor; eauto).
  assert (Ef : eval_exp {{{ λ A M }}} ρ (d_fn ρ M)) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HΠ Hg Ht) as (P & El & Hglu).
  destruct (sp_glu_pi_inv _ _ _ _ _ _ Hglu) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  assert (HIPσ : IP Δ {{{ A[σ] }}}) by (eapply glu_univ_elem_typ_cumu; [exact HgluA | exact HgI | exact HpI | exact Hle' | exact HPA]).
  assert (Hkr := sp_cod_kripke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg HA0 HB Ea HgluA HPA HgI HpI HgO HBglu Hle).
  exists (d_pi a ρ B), (d_fn ρ M), P, El. sp_conj; [exact Ht | exact Ef | exact Hglu |].
  apply HEl. hnf. sp_conj.
  - eapply sp_exp_sub; eauto.
  - eapply sp_per_elem; [exact Hfn | exact Hg | exact Ht | exact Ef | exact HpR].
  - exists {{{ A[σ] }}}, {{{ B[q σ] }}}. sp_conj.
    + eapply wf_exp_eq_pi_sub; eauto.
    + eapply exp_sub_typ; eauto.
    + eapply exp_sub_typ; [eapply sub_q; eauto | exact HB].
    + exact HIPσ.
    + exact Hkr.
    + intros Δ' τ N c Hwk HN.
      assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_wf; eauto).
      assert (HRin : Rin c c) by (eapply sp_glu_elem_per; [exact HgI | exact HN | exact HpI]).
      assert (Hg' : glu_ctx (A :: Γ) (i :: ls) Δ' {{{ (σ∘τ),,N }}} (extend_env ρ c))
        by (eapply sp_glu_ctx_ext_wk; [exact Hg | exact HA0 | exact Ea | exact HgluA | exact HPA | exact Hwk | exact HgI | exact HN]).
      destruct (HgM' _ _ _ Hg') as (b & m & PB & ElB & Eb & Em & HgluB & HElB).
      assert (HOP : OP c Δ' {{{ B[q σ][τ,,N] }}}) by (eapply Hkr; eauto).
      exists m. split; [econstructor; exact Em |].
      eapply glu_univ_elem_exp_resp_eq; [eapply HgO; [exact HRin | exact Eb] | eapply sp_exp_same; [exact HgluB | eapply HgO; [exact HRin | exact Eb] | exact HElB | exact HOP] |].
      pose proof (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ HgI HN) as (HNt & _).
      assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply sp_sub_compose; eauto).
      assert (HAστ : {{ Δ' ⊢ A[σ∘τ] : Type@k }}) by (eapply exp_sub_typ; eauto).
      assert (HBq : {{ Δ', A[σ∘τ] ⊢ B[q (σ∘τ)] : Type@k }}) by (eapply exp_sub_typ; [eapply sub_q; eauto | exact HB]).
      assert (HNστ : {{ Δ' ⊢ N : A[σ∘τ] }}) by (eapply sp_conv; [exact HNt | eapply exp_eq_sub_compose_typ; eauto]).
      assert (HT1 : {{ Δ' ⊢ B[q (σ∘τ)][Id,,N] ≈ B[(σ∘τ),,N] : Type@k }})
        by (eapply (sp_typ_q_id Γ Δ' {{{ σ∘τ }}} N A B k k); eauto).
      assert (HT2 : {{ Δ' ⊢ B[q σ][τ,,N] ≈ B[(σ∘τ),,N] : Type@k }})
        by (eapply (sp_typ_q_ext Γ Δ Δ' σ τ N A B k k); eauto).
      eapply sp_conv_eq; [| exact (sp_eq_sym _ _ _ _ HT2)].
      eapply sp_eq_sym. eapply sp_eq_trans; [| eapply sp_eq_trans].
      * eapply sp_conv_eq; [| exact HT1].
        eapply wf_exp_eq_app_cong; [exact HAστ | exact HBq | | eapply exp_eq_refl; exact HNστ].
        eapply sp_conv_eq; [| eapply wf_exp_eq_pi_sub; eauto].
        eapply sp_eq_trans.
        -- eapply sp_eq_sym. eapply wf_exp_eq_sub_compose; eauto.
        -- eapply wf_exp_eq_fn_sub; eauto.
      * eapply sp_conv_eq; [| exact HT1].
        eapply wf_exp_eq_pi_beta; [exact HAστ | exact HBq | | exact HNστ].
        eapply sp_exp_sub; [eapply sub_q; eauto | exact HM].
      * eapply (sp_term_q_id Γ Δ' {{{ σ∘τ }}} N A M B k k); eauto.
Qed.

Lemma glu_rel_exp_app : forall Γ A B M N i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    {{ Γ ⊢ M : Π A B }} -> glu_rel_exp Γ M {{{ Π A B }}} ->
    {{ Γ ⊢ N : A }} -> glu_rel_exp Γ N A ->
    glu_rel_exp Γ {{{ M N }}} {{{ B[Id,,N] }}}.
Proof.
  intros * HA HgA HB HgB HM HgM HN HgN ls Hls.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM _ Hls) as [kM HgM']. destruct (HgN _ Hls) as [kN HgN'].
  exists i. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (HΔ : {{ ⊢ Δ }}) by eauto using sp_ctx_of_sub.
  destruct (HgM' _ _ _ Hg) as (tΠ & f & PM & ElM & EΠ & Ef & HgluM & HElM).
  destruct (sp_eval_pi_inv _ _ _ _ EΠ) as (a & -> & Ea).
  destruct (HgN' _ _ _ Hg) as (a' & n & PN & ElN & Ea' & En & HgluN & HElN).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  destruct (sp_glu_pi_inv _ _ _ _ _ _ HgluM) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  apply HEl in HElM. destruct HElM as (_ & _ & IT & OT & Heq & HIT & HOT & HIP & HOP & Happ).
  assert (Hwk : weakening Δ Δ a_id) by (apply weakening_id; eauto).
  assert (HIP' : IP Δ {{{ IT[Id] }}}) by (eapply glu_univ_elem_typ_mono; [exact HgI | exact HIP | exact Hwk]).
  assert (HIEl : IEl Δ {{{ N[σ] }}} {{{ IT[Id] }}} n) by (eapply sp_exp_same; [exact HgluN | exact HgI | exact HElN | exact HIP']).
  destruct (Happ _ _ _ _ Hwk HIEl) as (r & Hr & HOEl).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a'' & PA & ElA & Ea'' & HgluA & HPA).
  pose proof (eval_exp_det _ _ _ _ Ea Ea''); subst a''.
  assert (HElA : ElA Δ {{{ N[σ] }}} {{{ A[σ] }}} n) by (eapply sp_exp_same; [exact HgluN | exact HgluA | exact HElN | exact HPA]).
  assert (Hg' : glu_ctx (A :: Γ) (i :: ls) Δ {{{ σ,,N[σ] }}} (extend_env ρ n)) by (eapply glu_ctx_extend; [exact Hg | exact HA | exact Ea | exact HgluA | exact HElA]).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgB Hls' Hg') as (b & PB & ElB & Eb & HgluB & HPB).
  assert (HRin : Rin n n) by (eapply sp_glu_elem_per; [exact HgI | exact HIEl | exact HpI]).
  assert (HNσ : {{ Δ ⊢ N[σ] : A[σ] }}) by (eapply sp_exp_sub; eauto).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HBq : {{ Δ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply exp_sub_typ; [eapply sub_q; eauto | exact HB]).
  assert (HTeq : {{ Δ ⊢ B[σ,,N[σ]] ≈ B[Id,,N][σ] : Type@i }}) by (eapply sp_eq_sym; eapply (sp_typ_id_ext Γ Δ σ N A B i i); eauto).
  assert (HPB' : PB Δ {{{ B[Id,,N][σ] }}}) by (eapply glu_univ_elem_typ_resp_eq; [exact HgluB | exact HPB | exact HTeq]).
  exists b, r, PB, ElB. sp_conj.
  - econstructor; [econstructor; [econstructor | exact En] | exact Eb].
  - econstructor; [exact Ef | exact En | exact Hr].
  - exact HgluB.
  - eapply glu_univ_elem_exp_resp_eq; [exact HgluB | eapply sp_exp_same; [eapply HgO; [exact HRin | exact Eb] | exact HgluB | exact HOEl | exact HPB'] |].
    assert (HMσ : {{ Δ ⊢ M[σ] : Π A[σ] B[q σ] }}).
    { eapply sp_conv. eapply sp_exp_sub; [exact Hσ | exact HM]. eapply wf_exp_eq_pi_sub; [exact Hσ | exact HA | exact HB]. }
    eapply sp_conv_eq; [| exact HTeq].
    eapply sp_eq_trans.
    + eapply sp_conv_eq.
      * eapply wf_exp_eq_app_cong; [exact HAσ | exact HBq | eapply wf_exp_eq_sub_id; exact HMσ | eapply exp_eq_refl; exact HNσ].
      * eapply (sp_typ_q_id Γ Δ σ {{{ N[σ] }}} A B i i); [exact Hσ | exact HA | exact HB | exact HNσ].
    + eapply sp_eq_sym, wf_exp_eq_app_sub; [exact Hσ | exact HA | exact HB | exact HM | exact HN].
Qed.

(** * Σ *)
Lemma glu_rel_exp_sigma : forall Γ A B i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    glu_rel_exp Γ {{{ Σ A B }}} {{{ Type@i }}}.
Proof.
  intros * HA HgA HB HgB.
  apply glu_rel_exp_typ_intro. intros ls Hls Δ σ ρ Hg.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  assert (Ht : eval_exp {{{ Σ A B }}} ρ (d_sigma a ρ B)) by (econstructor; eauto).
  assert (HΣ : {{ Γ ⊢ Σ A B : Type@i }}) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HΣ Hg Ht) as (P & El & Hglu).
  exists (d_sigma a ρ B), P, El. sp_conj; eauto.
  destruct (sp_glu_sigma_inv _ _ _ _ _ _ Hglu) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  apply HP. hnf.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  exists {{{ A[σ] }}}, {{{ B[q σ] }}}. sp_conj.
  - eapply wf_exp_eq_sigma_sub; eauto.
  - eapply exp_sub_typ; eauto.
  - eapply exp_sub_typ; eauto. eapply sub_q; eauto.
  - eapply sp_typ_same; [exact HgluA | exact HgI | exact HPA].
  - eapply sp_cod_kripke; [exact Hg | exact HA | exact HB | exact Ea | exact HgluA | exact HPA | exact HgI | exact HpI | exact HgO | eapply sp_typ_glu_of_rel; [exact HgB | exact Hls'] | lia].
Qed.


Lemma sp_typ_id_ext_cong : forall Γ A B N N' i k,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@k }} -> {{ Γ ⊢ N ≈ N' : A }} ->
    {{ Γ ⊢ B[Id,,N] ≈ B[Id,,N'] : Type@k }}.
Proof.
  intros * HA HB HN.
  assert {{ ⊢ Γ }} by eauto using sp_ctx_of_exp.
  eapply sp_typ_sub_eq; [| exact HB].
  eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_id; eauto | exact HA |].
  eapply sp_conv_eq; [exact HN |]. eapply sp_eq_sym, exp_eq_sub_id_typ; eauto.
Qed.

Lemma glu_rel_exp_pair : forall Γ A B M N i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    {{ Γ ⊢ M : A }} -> glu_rel_exp Γ M A ->
    {{ Γ ⊢ N : B[Id,,M] }} -> glu_rel_exp Γ N {{{ B[Id,,M] }}} ->
    glu_rel_exp Γ {{{ ⟨ M : A ; N : B ⟩ }}} {{{ Σ A B }}}.
Proof.
  intros * HA HgA HB HgB HM HgM HN HgN ls Hls.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM _ Hls) as [kM HgM']. destruct (HgN _ Hls) as [kN HgN'].
  exists i. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (HΔ : {{ ⊢ Δ }}) by eauto using sp_ctx_of_sub.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  destruct (HgM' _ _ _ Hg) as (a' & m & PM & ElM & Ea' & Em & HgluM & HElM).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  destruct (HgN' _ _ _ Hg) as (b & n & PN & ElN & Eb' & En & HgluN & HElN).
  pose proof (sp_eval_sub_id_ext_inv _ _ _ _ _ Eb' Em) as Eb.
  assert (HΣ : {{ Γ ⊢ Σ A B : Type@i }}) by (econstructor; eauto).
  assert (Ht : eval_exp {{{ Σ A B }}} ρ (d_sigma a ρ B)) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HΣ Hg Ht) as (P & El & Hglu).
  destruct (sp_glu_sigma_inv _ _ _ _ _ _ Hglu) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  assert (Hpair : {{ Γ ⊢ ⟨ M : A ; N : B ⟩ : Σ A B }}) by (econstructor; eauto).
  assert (Ep : eval_exp {{{ ⟨ M : A ; N : B ⟩ }}} ρ (d_pair m n)) by (econstructor; eauto).
  assert (HIPσ : IP Δ {{{ A[σ] }}}) by (eapply sp_typ_same; [exact HgluA | exact HgI | exact HPA]).
  assert (HIElM : IEl Δ {{{ M[σ] }}} {{{ A[σ] }}} m) by (eapply sp_exp_same; [exact HgluM | exact HgI | exact HElM | exact HIPσ]).
  assert (HRin : Rin m m) by (eapply sp_glu_elem_per; [exact HgI | exact HIElM | exact HpI]).
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HBq : {{ Δ, A[σ] ⊢ B[q σ] : Type@i }}) by (eapply exp_sub_typ; [eapply sub_q; eauto | exact HB]).
  assert (HMσ : {{ Δ ⊢ M[σ] : A[σ] }}) by (eapply sp_exp_sub; eauto).
  assert (HNσ : {{ Δ ⊢ N[σ] : B[q σ][Id,,M[σ]] }}).
  { eapply sp_conv. eapply sp_exp_sub; [exact Hσ | exact HN].
    eapply sp_eq_trans. eapply (sp_typ_id_ext Γ Δ σ M A B i i); eauto.
    eapply sp_eq_sym. eapply (sp_typ_q_id Γ Δ σ {{{ M[σ] }}} A B i i); eauto. }
  assert (Hsub : {{ Δ ⊢ ⟨ M : A ; N : B ⟩[σ] ≈ ⟨ M[σ] : A[σ] ; N[σ] : B[q σ] ⟩ : Σ A[σ] B[q σ] }}).
  { eapply sp_conv_eq. eapply wf_exp_eq_pair_sub; eauto. eapply wf_exp_eq_sigma_sub; eauto. }
  assert (Hfst : {{ Δ ⊢ M[σ] ≈ fst (⟨ M : A ; N : B ⟩[σ]) : A[σ] }}).
  { eapply sp_eq_sym. eapply sp_eq_trans.
    - eapply wf_exp_eq_fst_cong; [exact HAσ | exact HBq | exact Hsub].
    - eapply wf_exp_eq_fst_beta; eauto. }
  assert (HTeq : {{ Δ ⊢ B[q σ][Id,,M[σ]] ≈ B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] : Type@i }})
    by (eapply sp_typ_id_ext_cong; [exact HAσ | exact HBq | exact Hfst]).
  assert (Hsnd : {{ Δ ⊢ N[σ] ≈ snd (⟨ M : A ; N : B ⟩[σ]) : B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] }}).
  { eapply sp_eq_sym. eapply sp_eq_trans.
    - eapply wf_exp_eq_snd_cong; [exact HAσ | exact HBq | exact Hsub].
    - eapply sp_conv_eq; [| exact HTeq]. eapply wf_exp_eq_snd_beta; eauto. }
  assert (Hwk : weakening Δ Δ a_id) by (apply weakening_id; eauto).
  assert (HIElfst : IEl Δ {{{ fst (⟨ M : A ; N : B ⟩[σ]) }}} {{{ A[σ] }}} m)
    by (eapply glu_univ_elem_exp_resp_eq; [exact HgI | exact HIElM | exact Hfst]).
  assert (HIElfst' : IEl Δ {{{ fst (⟨ M : A ; N : B ⟩[σ]) }}} {{{ A[σ][Id] }}} m).
  { eapply sp_exp_same; [exact HgI | exact HgI | exact HIElfst |].
    eapply glu_univ_elem_typ_mono; [exact HgI | exact HIPσ | exact Hwk]. }
  assert (HOP : OP m Δ {{{ B[q σ][Id,,fst (⟨ M : A ; N : B ⟩[σ])] }}}).
  { eapply sp_cod_kripke; [exact Hg | exact HA | exact HB | exact Ea | exact HgluA | exact HPA | exact HgI | exact HpI | exact HgO | eapply sp_typ_glu_of_rel; [exact HgB | exact Hls'] | lia | apply weakening_id; eauto | exact HIElfst']. }
  exists (d_sigma a ρ B), (d_pair m n), P, El. sp_conj; [exact Ht | exact Ep | exact Hglu |].
  apply HEl. hnf. sp_conj.
  - eapply sp_exp_sub; eauto.
  - eapply sp_per_elem; [exact Hpair | exact Hg | exact Ht | exact Ep | exact HpR].
  - exists {{{ A[σ] }}}, {{{ B[q σ] }}}. sp_conj.
    + eapply wf_exp_eq_sigma_sub; eauto.
    + exact HAσ.
    + exact HBq.
    + exact HIPσ.
    + eapply sp_cod_kripke; [exact Hg | exact HA | exact HB | exact Ea | exact HgluA | exact HPA | exact HgI | exact HpI | exact HgO | eapply sp_typ_glu_of_rel; [exact HgB | exact Hls'] | lia].
    + exists m, n. sp_conj; [econstructor | econstructor | exact HIElfst |].
      eapply glu_univ_elem_exp_resp_eq; [eapply HgO; [exact HRin | exact Eb] | | exact Hsnd].
      eapply sp_exp_same; [exact HgluN | eapply HgO; [exact HRin | exact Eb] | exact HElN | exact HOP].
Qed.

Lemma glu_rel_exp_fst : forall Γ A B M i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    {{ Γ ⊢ M : Σ A B }} -> glu_rel_exp Γ M {{{ Σ A B }}} ->
    glu_rel_exp Γ {{{ fst M }}} A.
Proof.
  intros * HA HgA HB HgB HM HgM ls Hls.
  destruct (HgM _ Hls) as [kM HgM'].
  exists i. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  destruct (HgM' _ _ _ Hg) as (tΣ & f & PM & ElM & EΣ & Ef & HgluM & HElM).
  destruct (sp_eval_sigma_inv _ _ _ _ EΣ) as (a & -> & Ea).
  destruct (sp_glu_sigma_inv _ _ _ _ _ _ HgluM) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  apply HEl in HElM. destruct HElM as (_ & _ & IT & OT & Heq & HIT & HOT & HIP & HOP & x & y & Hx & Hy & HIElx & HOEly).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a' & PA & ElA & Ea' & HgluA & HPA).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  exists a, x, PA, ElA. sp_conj; [exact Ea | econstructor; eauto | exact HgluA |].
  eapply glu_univ_elem_exp_resp_eq; [exact HgluA | eapply sp_exp_same; [exact HgI | exact HgluA | exact HIElx | exact HPA] |].
  eapply sp_eq_sym, wf_exp_eq_fst_sub; eauto.
Qed.

Lemma glu_rel_exp_snd : forall Γ A B M i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ, A ⊢ B : Type@i }} -> glu_rel_exp (A :: Γ) B {{{ Type@i }}} ->
    {{ Γ ⊢ M : Σ A B }} -> glu_rel_exp Γ M {{{ Σ A B }}} ->
    glu_rel_exp Γ {{{ snd M }}} {{{ B[Id,,fst M] }}}.
Proof.
  intros * HA HgA HB HgB HM HgM ls Hls.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM _ Hls) as [kM HgM'].
  exists i. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  destruct (HgM' _ _ _ Hg) as (tΣ & f & PM & ElM & EΣ & Ef & HgluM & HElM).
  destruct (sp_eval_sigma_inv _ _ _ _ EΣ) as (a & -> & Ea).
  destruct (sp_glu_sigma_inv _ _ _ _ _ _ HgluM) as (IP & IEl & OP & OEl & Rin & R & HgI & HpI & HgO & HpR & HP & HEl).
  apply HEl in HElM. destruct HElM as (_ & _ & IT & OT & Heq & HIT & HOT & HIP & HOP & x & y & Hx & Hy & HIElx & HOEly).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a' & PA & ElA & Ea' & HgluA & HPA).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  assert (HfstM : {{ Γ ⊢ fst M : A }}) by (econstructor; eauto).
  assert (Hfsteq : {{ Δ ⊢ fst (M[σ]) ≈ (fst M)[σ] : A[σ] }}) by (eapply sp_eq_sym, wf_exp_eq_fst_sub; eauto).
  assert (HElAx : ElA Δ {{{ (fst M)[σ] }}} {{{ A[σ] }}} x).
  { eapply glu_univ_elem_exp_resp_eq; [exact HgluA | eapply sp_exp_same; [exact HgI | exact HgluA | exact HIElx | exact HPA] | exact Hfsteq]. }
  assert (Hg' : glu_ctx (A :: Γ) (i :: ls) Δ {{{ σ,,(fst M)[σ] }}} (extend_env ρ x))
    by (eapply glu_ctx_extend; [exact Hg | exact HA | exact Ea | exact HgluA | exact HElAx]).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgB Hls' Hg') as (b & PB & ElB & Eb & HgluB & HPB).
  assert (HRin : Rin x x) by (eapply sp_glu_elem_per; [exact HgI | exact HIElx | exact HpI]).
  assert (HTeq : {{ Δ ⊢ B[σ,,(fst M)[σ]] ≈ B[Id,,fst M][σ] : Type@i }})
    by (eapply sp_eq_sym; eapply (sp_typ_id_ext Γ Δ σ {{{ fst M }}} A B i i); eauto).
  assert (HPB' : PB Δ {{{ B[Id,,fst M][σ] }}}) by (eapply glu_univ_elem_typ_resp_eq; [exact HgluB | exact HPB | exact HTeq]).
  assert (Efst : eval_exp {{{ fst M }}} ρ x) by (econstructor; eauto).
  exists b, y, PB, ElB. sp_conj; [eapply sp_eval_sub_id_ext; eauto | econstructor; eauto | exact HgluB |].
  eapply glu_univ_elem_exp_resp_eq; [exact HgluB | eapply sp_exp_same; [eapply HgO; [exact HRin | exact Eb] | exact HgluB | exact HOEly | exact HPB'] |].
  eapply sp_conv_eq; [| exact HTeq].
  eapply sp_conv_eq; [eapply sp_eq_sym, wf_exp_eq_snd_sub; eauto |].
  eapply sp_typ_sub_eq; [| exact HB].
  eapply wf_sub_eq_extend_cong; [eapply sub_eq_refl; exact Hσ | exact HA |].
  eapply sp_conv_eq; [exact Hfsteq |].
  eapply sp_eq_sym. eapply sp_typ_sub_eq; [| exact HA]. eapply sub_eq_refl; exact Hσ.
Qed.


(** * Eq *)
Lemma glu_rel_exp_eq : forall Γ A M N i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ ⊢ M : A }} -> glu_rel_exp Γ M A ->
    {{ Γ ⊢ N : A }} -> glu_rel_exp Γ N A ->
    glu_rel_exp Γ {{{ Eq A M N }}} {{{ Type@i }}}.
Proof.
  intros * HA HgA HM HgM HN HgN.
  apply glu_rel_exp_typ_intro. intros ls Hls Δ σ ρ Hg.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM _ Hls) as [kM HgM']. destruct (HgN _ Hls) as [kN HgN'].
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  destruct (HgM' _ _ _ Hg) as (a' & m & PM & ElM & Ea' & Em & HgluM & HElM).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  destruct (HgN' _ _ _ Hg) as (a' & n & PN & ElN & Ea'' & En & HgluN & HElN).
  pose proof (eval_exp_det _ _ _ _ Ea Ea''); subst a'.
  assert (HEq : {{ Γ ⊢ Eq A M N : Type@i }}) by (econstructor; eauto).
  assert (Ht : eval_exp {{{ Eq A M N }}} ρ (d_eq a m n)) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HEq Hg Ht) as (P & El & Hglu).
  destruct (sp_glu_eq_inv _ _ _ _ _ _ Hglu) as (IP & IEl & Ra & R & HgI & HpI & HpR & HP & HEl).
  assert (HIPσ : IP Δ {{{ A[σ] }}}) by (eapply sp_typ_same; [exact HgluA | exact HgI | exact HPA]).
  exists (d_eq a m n), P, El. sp_conj; [exact Ht | exact Hglu |].
  apply HP. hnf. exists {{{ A[σ] }}}, {{{ M[σ] }}}, {{{ N[σ] }}}. sp_conj.
  - eapply wf_exp_eq_eq_sub; eauto.
  - eapply exp_sub_typ; eauto.
  - exact HIPσ.
  - eapply sp_exp_same; [exact HgluM | exact HgI | exact HElM | exact HIPσ].
  - eapply sp_exp_same; [exact HgluN | exact HgI | exact HElN | exact HIPσ].
Qed.

Lemma glu_rel_exp_refl : forall Γ A M i,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ ⊢ M : A }} -> glu_rel_exp Γ M A ->
    glu_rel_exp Γ {{{ refl A M }}} {{{ Eq A M M }}}.
Proof.
  intros * HA HgA HM HgM ls Hls.
  destruct (HgM _ Hls) as [kM HgM'].
  exists i. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  destruct (HgM' _ _ _ Hg) as (a' & m & PM & ElM & Ea' & Em & HgluM & HElM).
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); subst a'.
  assert (HEq : {{ Γ ⊢ Eq A M M : Type@i }}) by (econstructor; eauto).
  assert (Ht : eval_exp {{{ Eq A M M }}} ρ (d_eq a m m)) by (econstructor; eauto).
  assert (Hrefl : {{ Γ ⊢ refl A M : Eq A M M }}) by (econstructor; eauto).
  assert (Er : eval_exp {{{ refl A M }}} ρ (d_refl m)) by (econstructor; eauto).
  destruct (sp_glu_of_typ _ _ _ _ _ _ _ _ HEq Hg Ht) as (P & El & Hglu).
  destruct (sp_glu_eq_inv _ _ _ _ _ _ Hglu) as (IP & IEl & Ra & R & HgI & HpI & HpR & HP & HEl).
  assert (HIPσ : IP Δ {{{ A[σ] }}}) by (eapply sp_typ_same; [exact HgluA | exact HgI | exact HPA]).
  assert (HIElM : IEl Δ {{{ M[σ] }}} {{{ A[σ] }}} m) by (eapply sp_exp_same; [exact HgluM | exact HgI | exact HElM | exact HIPσ]).
  assert (HMσ : {{ Δ ⊢ M[σ] : A[σ] }}) by (eapply sp_exp_sub; eauto).
  assert (HEqσ : {{ Δ ⊢ (Eq A M M)[σ] ≈ Eq A[σ] M[σ] M[σ] : Type@i }}) by (eapply wf_exp_eq_eq_sub; eauto).
  exists (d_eq a m m), (d_refl m), P, El. sp_conj; [exact Ht | exact Er | exact Hglu |].
  apply HEl. hnf. sp_conj.
  - eapply sp_exp_sub; eauto.
  - eapply sp_per_elem; [exact Hrefl | exact Hg | exact Ht | exact Er | exact HpR].
  - exists {{{ A[σ] }}}, {{{ M[σ] }}}, {{{ M[σ] }}}. sp_conj.
    + exact HEqσ.
    + eapply exp_sub_typ; eauto.
    + exact HIPσ.
    + exact HIElM.
    + exact HIElM.
    + left. exists m, {{{ M[σ] }}}. sp_conj; [reflexivity | | exact HIElM | eapply exp_eq_refl; exact HMσ | eapply exp_eq_refl; exact HMσ].
      eapply sp_conv_eq; [eapply wf_exp_eq_refl_sub; eauto | exact HEqσ].
Qed.


(** * eqrec: syntactic toolkit *)
Lemma sp_eqctx_wf : forall Γ A i, {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢ A[Wk] : Type@i }} /\ {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} /\
    {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }} /\ {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }} /\
    {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}.
Proof.
  intros * HA.
  assert (HW1 : {{ Γ, A ⊢s Wk : Γ }}) by (eapply sub_weaken; eauto).
  assert (HAW : {{ Γ, A ⊢ A[Wk] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HW2 : {{ Γ, A, A[Wk] ⊢s Wk : Γ, A }}) by (eapply sub_weaken; eauto).
  assert (HAWW : {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }}) by (eapply exp_sub_typ; [eapply sp_sub_compose; eauto | exact HA]).
  assert (Hctx : {{ ⊢ Γ, A, A[Wk] }}) by (eapply sp_ctx_ext; eauto).
  assert (Hty : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}) by (eapply exp_eq_sub_compose_typ; eauto).
  assert (H1 : {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }}).
  { eapply sp_conv; [| exact Hty]. econstructor; [exact Hctx | repeat econstructor]. }
  assert (H0 : {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }}).
  { eapply sp_conv; [| exact Hty]. econstructor; [exact Hctx | repeat econstructor]. }
  repeat split; eauto. econstructor; eauto.
Qed.

Lemma sp_eqctx_sub : forall Γ Δ σ A X1 X2 i,
    {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ X1 : A[σ] }} -> {{ Δ ⊢ X2 : A[σ] }} ->
    {{ Δ ⊢s σ,,X1 : Γ, A }} /\ {{ Δ ⊢ A[Wk][σ,,X1] ≈ A[σ] : Type@i }} /\
    {{ Δ ⊢s σ,,X1,,X2 : Γ, A, A[Wk] }} /\
    {{ Δ ⊢ (Eq A[Wk∘Wk] #1 #0)[σ,,X1,,X2] ≈ Eq A[σ] X1 X2 : Type@i }}.
Proof.
  intros * HA Hσ HX1 HX2.
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & H1 & H0 & HE0).
  assert (HW1 : {{ Γ, A ⊢s Wk : Γ }}) by (eapply sub_weaken; eauto).
  assert (HW2 : {{ Γ, A, A[Wk] ⊢s Wk : Γ, A }}) by (eapply sub_weaken; eauto).
  assert (Hσ1 : {{ Δ ⊢s σ,,X1 : Γ, A }}) by (econstructor; eauto).
  assert (Hp1 : {{ Δ ⊢s Wk∘(σ,,X1) ≈ σ : Γ }}) by (eapply wf_sub_eq_p_extend; eauto).
  assert (TB : {{ Δ ⊢ A[Wk][σ,,X1] ≈ A[σ] : Type@i }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto |]. eapply sp_typ_sub_eq; eauto. }
  assert (HX2' : {{ Δ ⊢ X2 : A[Wk][σ,,X1] }}) by (eapply sp_conv; [exact HX2 | eapply sp_eq_sym; exact TB]).
  assert (Hσ2 : {{ Δ ⊢s σ,,X1,,X2 : Γ, A, A[Wk] }}) by (econstructor; eauto).
  assert (Hp2 : {{ Δ ⊢s Wk∘(σ,,X1,,X2) ≈ σ,,X1 : Γ, A }}) by (eapply wf_sub_eq_p_extend; eauto).
  assert (Hww : {{ Δ ⊢s (Wk∘Wk)∘(σ,,X1,,X2) ≈ σ : Γ }}).
  { eapply sp_seq_trans; [eapply wf_sub_eq_compose_assoc; eauto |].
    eapply sp_seq_trans; [| exact Hp1].
    eapply wf_sub_eq_compose_cong; [exact Hp2 | eapply wf_sub_eq_weaken; eapply sp_ctx_ext; eauto]. }
  assert (TA : {{ Δ ⊢ A[Wk∘Wk][σ,,X1,,X2] ≈ A[σ] : Type@i }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto; eapply sp_sub_compose; eauto |].
    eapply sp_typ_sub_eq; eauto. }
  assert (HV1 : {{ Δ ⊢ #1[σ,,X1,,X2] ≈ X1 : A[Wk∘Wk][σ,,X1,,X2] }}).
  { eapply sp_conv_eq; [| eapply sp_eq_sym; exact TA].
    eapply sp_eq_trans.
    - eapply sp_conv_eq; [eapply wf_exp_eq_var_S_sub; eauto; econstructor | exact TB].
    - eapply wf_exp_eq_var_0_sub; eauto. }
  assert (HV0 : {{ Δ ⊢ #0[σ,,X1,,X2] ≈ X2 : A[Wk∘Wk][σ,,X1,,X2] }}).
  { eapply sp_conv_eq; [| eapply sp_eq_trans; [exact TB | eapply sp_eq_sym; exact TA]].
    eapply wf_exp_eq_var_0_sub; eauto. }
  repeat split; eauto.
  eapply sp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto |].
  eapply wf_exp_eq_eq_cong; eauto.
Qed.

Lemma sp_ext_compose_cong : forall Γ'' Γ' Δ θ θ' σ C M k,
    {{ Γ'' ⊢ C : Type@k }} -> {{ Γ' ⊢s θ : Γ'' }} -> {{ Γ' ⊢ M : C[θ] }} -> {{ Δ ⊢s σ : Γ' }} ->
    {{ Δ ⊢s θ∘σ ≈ θ' : Γ'' }} -> {{ Δ ⊢s (θ,,M)∘σ ≈ θ',,M[σ] : Γ'', C }}.
Proof.
  intros.
  eapply sp_seq_trans; [eapply wf_sub_eq_extend_compose; eauto |].
  eapply wf_sub_eq_extend_cong; eauto.
  eapply exp_eq_refl. eapply sp_conv; [eapply sp_exp_sub; eauto |].
  eapply exp_eq_sub_compose_typ; eauto.
Qed.


Lemma sp_eqctx_compose : forall Γ Δ σ A M1 M2 N i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} -> {{ Δ ⊢s σ : Γ }} ->
    {{ Δ ⊢s (Id,,M1,,M2,,N)∘σ ≈ σ,,M1[σ],,M2[σ],,N[σ] : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA HM1 HM2 HN Hσ.
  assert (HΓ : {{ ⊢ Γ }}) by eauto using sp_ctx_of_exp.
  assert (HId : {{ Γ ⊢s Id : Γ }}) by (econstructor; eauto).
  assert (HAid : {{ Γ ⊢ A ≈ A[Id] : Type@i }}) by (eapply sp_eq_sym, exp_eq_sub_id_typ; eauto).
  assert (HM1' : {{ Γ ⊢ M1 : A[Id] }}) by (eapply sp_conv; eauto).
  assert (HM2' : {{ Γ ⊢ M2 : A[Id] }}) by (eapply sp_conv; eauto).
  destruct (sp_eqctx_sub _ _ _ _ _ _ _ HA HId HM1' HM2') as (Hθ1 & TB & Hθ2 & TE).
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & H1 & H0 & HE0).
  assert (HN' : {{ Γ ⊢ N : (Eq A[Wk∘Wk] #1 #0)[Id,,M1,,M2] }}).
  { eapply sp_conv; [exact HN |]. eapply sp_eq_trans; [| eapply sp_eq_sym; exact TE].
    eapply wf_exp_eq_eq_cong; [exact HAid | eapply exp_eq_refl; eauto | eapply exp_eq_refl; eauto]. }
  assert (HM2'' : {{ Γ ⊢ M2 : A[Wk][Id,,M1] }}) by (eapply sp_conv; [exact HM2' | eapply sp_eq_sym; exact TB]).
  eapply sp_ext_compose_cong; [exact HE0 | econstructor; eauto | exact HN' | exact Hσ |].
  eapply sp_ext_compose_cong; [exact HAW | exact Hθ1 | exact HM2'' | exact Hσ |].
  eapply sp_id_ext_compose; eauto.
Qed.

(** generic β for eqrec in a single context *)
Lemma sp_eqrec_beta_gen : forall Δ A0 M10 M20 B0 BR0 N0 L T0,
    {{ Δ ⊢ eqrec N0 as Eq A0 M10 M20 return B0 | refl -> BR0 end : T0 }} ->
    {{ Δ ⊢ N0 ≈ refl A0 L : Eq A0 M10 M20 }} -> {{ Δ ⊢ M10 ≈ L : A0 }} -> {{ Δ ⊢ M20 ≈ L : A0 }} ->
    {{ Δ ⊢ eqrec N0 as Eq A0 M10 M20 return B0 | refl -> BR0 end ≈ BR0[Id,,L] : T0 }}.
Proof.
  intros * HT HN HM1 HM2.
  destruct (wf_eqrec_inv _ _ _ _ _ _ _ _ HT) as (i & j & HA & HM10 & HM20 & HB & HBR & HN0 & Hsub).
  assert (HL : {{ Δ ⊢ L : A0 }}) by (edestruct presup_exp_eq as (? & ? & ? & ?); [exact HM1 |]; eauto).
  assert (H1 : {{ Δ ⊢ eqrec N0 as Eq A0 M10 M20 return B0 | refl -> BR0 end
                 ≈ eqrec refl A0 L as Eq A0 L L return B0 | refl -> BR0 end : B0[Id,,M10,,M20,,N0] }}).
  { eapply wf_exp_eq_eqrec_cong; eauto using exp_eq_refl. }
  edestruct presup_exp_eq as (_ & _ & HR & _); [exact H1 |].
  destruct (wf_eqrec_inv _ _ _ _ _ _ _ _ HR) as (? & ? & _ & _ & _ & _ & _ & _ & Hsub2).
  eapply exp_eq_subtyp; [| exact Hsub].
  eapply sp_eq_trans; [exact H1 |].
  eapply exp_eq_subtyp; [| exact Hsub2].
  eapply wf_exp_eq_eqrec_beta; eauto.
Qed.

(** terms glued to the same value are equal *)
Lemma sp_glued_eq : forall i j a P El P' El' Δ X Y T T' m k,
    glu_univ_elem i a P El -> El Δ X T m -> glu_univ_elem j a P' El' -> El' Δ Y T' m ->
    {{ Δ ⊢ T' ≈ T : Type@k }} -> {{ Δ ⊢ X ≈ Y : T }}.
Proof.
  intros * Hg HX Hg' HY HT.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hg HX) as (HXt & _ & HR).
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hg' HY) as (HYt & _ & _).
  assert (HΔ : {{ ⊢ Δ }}) by eauto using sp_ctx_of_exp.
  assert (Hwk : weakening Δ Δ a_id) by (apply weakening_id; eauto).
  destruct (glu_univ_elem_per _ _ _ _ Hg) as [R HpR].
  pose proof (HR _ _ _ HpR) as Hm.
  destruct (per_univ_elem_realize _ _ _ _ HpR) as (_ & _ & Htop).
  destruct (Htop _ _ Hm (length Δ)) as (W & HW & _).
  pose proof (glu_univ_elem_exp_readback _ _ _ _ _ _ _ _ _ _ _ Hg HX Hwk HW) as HXW.
  pose proof (glu_univ_elem_exp_readback _ _ _ _ _ _ _ _ _ _ _ Hg' HY Hwk HW) as HYW.
  destruct (presup_exp _ _ _ HXt) as (_ & l & HTl).
  destruct (presup_exp _ _ _ HYt) as (_ & l' & HTl').
  assert (HXW' : {{ Δ ⊢ X[Id] ≈ W : T }}) by (eapply sp_conv_eq; [exact HXW | eapply exp_eq_sub_id_typ; exact HTl]).
  assert (HYW' : {{ Δ ⊢ Y[Id] ≈ W : T }}).
  { eapply sp_conv_eq; [| exact HT]. eapply sp_conv_eq; [exact HYW | eapply exp_eq_sub_id_typ; exact HTl']. }
  assert (HYY : {{ Δ ⊢ Y[Id] ≈ Y : T }}) by (eapply sp_conv_eq; [eapply wf_exp_eq_sub_id; exact HYt | exact HT]).
  eapply sp_eq_trans; [eapply sp_eq_sym, wf_exp_eq_sub_id; exact HXt |].
  eapply sp_eq_trans; [exact HXW' |].
  eapply sp_eq_trans; [eapply sp_eq_sym; exact HYW' | exact HYY].
Qed.


Lemma sp_eqctx_id_typ : forall Γ A M1 M2 N i,
    {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} -> {{ Γ ⊢ N : Eq A M1 M2 }} ->
    {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros * HA HM1 HM2 HN.
  assert (HΓ : {{ ⊢ Γ }}) by eauto using sp_ctx_of_exp.
  assert (HId : {{ Γ ⊢s Id : Γ }}) by (econstructor; eauto).
  assert (HAid : {{ Γ ⊢ A ≈ A[Id] : Type@i }}) by (eapply sp_eq_sym, exp_eq_sub_id_typ; eauto).
  assert (HM1' : {{ Γ ⊢ M1 : A[Id] }}) by (eapply sp_conv; eauto).
  assert (HM2' : {{ Γ ⊢ M2 : A[Id] }}) by (eapply sp_conv; eauto).
  destruct (sp_eqctx_sub _ _ _ _ _ _ _ HA HId HM1' HM2') as (Hθ1 & TB & Hθ2 & TE).
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & H1 & H0 & HE0).
  econstructor; [exact Hθ2 | exact HE0 |].
  eapply sp_conv; [exact HN |]. eapply sp_eq_trans; [| eapply sp_eq_sym; exact TE].
  eapply wf_exp_eq_eq_cong; [exact HAid | eapply exp_eq_refl; eauto | eapply exp_eq_refl; eauto].
Qed.


(** * eqrec, neutral case: helpers *)
Lemma sp_lookup_lt : forall x T Γ, {{ #x : T ∈ Γ }} -> x < length Γ.
Proof. induction 1; simpl; lia. Qed.

Lemma sp_glu_var_reflect : forall k a P El Δ0 x T0 T l,
    glu_univ_elem k a P El -> P Δ0 T -> {{ ⊢ Δ0 }} -> {{ #x : T0 ∈ Δ0 }} -> {{ Δ0 ⊢ T0 ≈ T : Type@l }} ->
    El Δ0 {{{ #x }}} T (d_neut a (d_var (length Δ0 - x - 1))).
Proof.
  intros * Hg HP HΔ Hx HT.
  pose proof (sp_lookup_lt _ _ _ Hx).
  eapply glu_univ_elem_exp_reflect; [exact Hg | exact HP | | apply per_bot_var |].
  - eapply sp_conv; [econstructor; eauto | exact HT].
  - intros Δ'' τ V Hwk HV. inversion HV; subst. simpl.
    pose proof (weakening_length _ _ _ Hwk).
    pose proof (weakening_var _ _ _ _ _ Hwk Hx) as Hv.
    replace (length Δ'' - (length Δ0 - x - 1) - 1) with (length Δ'' - length Δ0 + x) by lia.
    eapply sp_conv_eq; [exact Hv |].
    eapply exp_eq_sub_typ; [eapply sub_eq_refl; eapply weakening_wf; eauto | exact HT].
Qed.

Lemma sp_glu_rel_typ_wk : forall Γ C X k, {{ Γ ⊢ X : Type@k }} -> glu_rel_exp Γ X {{{ Type@k }}} ->
    glu_rel_exp (C :: Γ) {{{ X[Wk] }}} {{{ Type@k }}}.
Proof.
  intros * HX Hg. apply glu_rel_exp_typ_intro. intros ls Hls Δ δ ρ Hδ.
  pose proof (glu_ctx_wf _ _ _ _ _ Hδ) as Hδt.
  destruct ls as [| l ls']; [destruct Hls |].
  destruct Hls as (Hls' & _). destruct Hδ as (_ & _ & Hδ' & _).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ Hg Hls' Hδ') as (x & P & El & Ex & Hgl & HP).
  assert (HC : {{ ⊢ Γ, C }}) by (eapply sp_ctx_of_sub_r; eauto).
  destruct (wf_ctx_extend_inv _ _ HC) as (_ & kc & HCt).
  exists x, P, El. sp_conj; [econstructor; [econstructor | exact Ex] | exact Hgl |].
  eapply glu_univ_elem_typ_resp_eq; [exact Hgl | exact HP |].
  eapply sp_compose_typ; [exact Hδt | eapply sub_weaken; exact HCt | exact HX].
Qed.

Lemma sp_glu_rel_typ_wk2 : forall Γ C1 C2 X k, {{ Γ ⊢ X : Type@k }} -> glu_rel_exp Γ X {{{ Type@k }}} ->
    glu_rel_exp (C2 :: C1 :: Γ) {{{ X[Wk∘Wk] }}} {{{ Type@k }}}.
Proof.
  intros * HX Hg. apply glu_rel_exp_typ_intro. intros ls Hls Δ δ ρ Hδ.
  pose proof (glu_ctx_wf _ _ _ _ _ Hδ) as Hδt.
  destruct ls as [| l2 [| l1 ls'']]; [destruct Hls | destruct Hls as (Hls & _); destruct Hls |].
  destruct Hls as ((Hls'' & _) & _).
  destruct Hδ as (_ & _ & Hδ1 & _). destruct Hδ1 as (_ & _ & Hδ2 & _).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ Hg Hls'' Hδ2) as (x & P & El & Ex & Hgl & HP).
  assert (HC2 : {{ ⊢ Γ, C1, C2 }}) by (eapply sp_ctx_of_sub_r; eauto).
  destruct (wf_ctx_extend_inv _ _ HC2) as (HC1 & k2 & HC2t).
  destruct (wf_ctx_extend_inv _ _ HC1) as (_ & k1 & HC1t).
  assert (HW1 : {{ Γ, C1 ⊢s Wk : Γ }}) by (eapply sub_weaken; eauto).
  assert (HW2 : {{ Γ, C1, C2 ⊢s Wk : Γ, C1 }}) by (eapply sub_weaken; eauto).
  exists x, P, El. sp_conj; [econstructor; [econstructor; econstructor | exact Ex] | exact Hgl |].
  eapply glu_univ_elem_typ_resp_eq; [exact Hgl | exact HP |].
  eapply sp_eq_trans.
  - eapply sp_typ_sub_eq; [eapply sp_seq_sym; eapply wf_sub_eq_compose_assoc; [exact HW1 | exact HW2 | exact Hδt] | exact HX].
  - eapply sp_compose_typ; [exact Hδt | eapply sp_sub_compose; eauto | exact HX].
Qed.

Lemma sp_glu_rel_var_wkwk : forall Γ x A i, {{ #x : A[Wk][Wk] ∈ Γ }} -> {{ Γ ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }} ->
    glu_rel_exp Γ {{{ #x }}} {{{ A[Wk∘Wk] }}}.
Proof.
  intros * Hx Heq ls Hls. exists (max (nth x ls 0) i). intros Δ δ ρ Hδ.
  pose proof (glu_ctx_wf _ _ _ _ _ Hδ) as Hδt.
  destruct (glu_ctx_lookup _ _ _ _ _ _ _ Hδ Hx) as (a & P & El & Ea & Hgl & HEl).
  edestruct glu_univ_elem_exp_resp_typ_eq as (P' & El' & Hgl' & HEl'); [exact Hgl | exact HEl |
    eapply exp_eq_sub_typ; [eapply sub_eq_refl; exact Hδt | exact Heq] |].
  exists a, (ρ x), P', El'. sp_conj; [eapply sp_eval_wkwk_inv; exact Ea | econstructor | exact Hgl' | exact HEl'].
Qed.

Lemma sp_glu_rel_E0 : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    glu_rel_exp {{{ Γ, A, A[Wk] }}} {{{ Eq A[Wk∘Wk] #1 #0 }}} {{{ Type@i }}}.
Proof.
  intros * HA HgA.
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & HV1 & HV0 & HE0).
  assert (HW1 : {{ Γ, A ⊢s Wk : Γ }}) by (eapply sub_weaken; eauto).
  assert (HW2 : {{ Γ, A, A[Wk] ⊢s Wk : Γ, A }}) by (eapply sub_weaken; eauto).
  assert (Hty : {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}) by (eapply exp_eq_sub_compose_typ; eauto).
  eapply glu_rel_exp_eq; [exact HAWW | eapply sp_glu_rel_typ_wk2; eauto | exact HV1 | | exact HV0 |].
  - eapply sp_glu_rel_var_wkwk; [repeat econstructor | exact Hty].
  - eapply sp_glu_rel_var_wkwk; [repeat econstructor | exact Hty].
Qed.

(** extension of a glued substitution by a fresh (reflected) variable *)
Lemma sp_glu_ctx_q : forall Γ0 ls Δ0 δ ρ0 C C' c0 k PC ElC,
    glu_ctx Γ0 ls Δ0 δ ρ0 -> {{ Γ0 ⊢ C : Type@k }} -> eval_exp C ρ0 c0 -> glu_univ_elem k c0 PC ElC ->
    PC Δ0 C' -> {{ Δ0 ⊢ C' ≈ C[δ] : Type@k }} ->
    glu_ctx (C :: Γ0) (k :: ls) (C' :: Δ0) {{{ q δ }}} (extend_env ρ0 (d_neut c0 (d_var (length Δ0)))).
Proof.
  intros * Hg HC Ec Hgl HPC Heq.
  assert (Hδ : {{ Δ0 ⊢s δ : Γ0 }}) by (eapply glu_ctx_wf; eauto).
  pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ Hgl HPC) as HC't.
  assert (HΔ1 : {{ ⊢ Δ0, C' }}) by (eapply sp_ctx_ext; eauto).
  assert (HW : {{ Δ0, C' ⊢s Wk : Δ0 }}) by (eapply sub_weaken; eauto).
  assert (Hwk : weakening (C' :: Δ0) Δ0 a_weaken) by (eapply weakening_wk; eauto).
  assert (HgW : glu_ctx Γ0 ls (C' :: Δ0) {{{ δ∘Wk }}} ρ0) by (eapply glu_ctx_mono; eauto).
  assert (HPw : PC (C' :: Δ0) {{{ C'[Wk] }}}) by (eapply glu_univ_elem_typ_mono; [exact Hgl | exact HPC | exact Hwk]).
  assert (Heqw : {{ Δ0, C' ⊢ C'[Wk] ≈ C[δ∘Wk] : Type@k }}).
  { eapply sp_eq_trans.
    - eapply exp_eq_sub_typ; [eapply sub_eq_refl; exact HW | exact Heq].
    - eapply exp_eq_sub_compose_typ; eauto. }
  assert (HP' : PC (C' :: Δ0) {{{ C[δ∘Wk] }}}) by (eapply glu_univ_elem_typ_resp_eq; [exact Hgl | exact HPw | exact Heqw]).
  assert (HEl0 : ElC (C' :: Δ0) {{{ #0 }}} {{{ C[δ∘Wk] }}} (d_neut c0 (d_var (length (C' :: Δ0) - 0 - 1)))).
  { eapply sp_glu_var_reflect; [exact Hgl | exact HP' | exact HΔ1 | econstructor | exact Heqw]. }
  replace (length (C' :: Δ0) - 0 - 1) with (length Δ0) in HEl0 by (simpl; lia).
  eapply glu_ctx_extend; [exact HgW | exact HC | exact Ec | exact Hgl | exact HEl0].
Qed.

(** direct gluing of an Eq type and of refl *)
Lemma sp_glu_eq_typ_direct : forall k a u w PE ElE PA ElA Δ0 A0 X1 X2 ju jw Pu Elu Pw Elw,
    glu_univ_elem k (d_eq a u w) PE ElE -> glu_univ_elem k a PA ElA -> PA Δ0 A0 ->
    glu_univ_elem ju a Pu Elu -> Elu Δ0 X1 A0 u -> glu_univ_elem jw a Pw Elw -> Elw Δ0 X2 A0 w ->
    PE Δ0 {{{ Eq A0 X1 X2 }}}.
Proof.
  intros * HgE HgA HPA Hgu Hu Hgw Hw.
  destruct (sp_glu_eq_inv _ _ _ _ _ _ HgE) as (IP & IEl & Ra & R & HgI & HpI & HpR & HP & HEl).
  pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ HgA HPA) as HA0.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hgu Hu) as (HX1 & _).
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hgw Hw) as (HX2 & _).
  assert (HIP : IP Δ0 A0) by (eapply sp_typ_same; [exact HgA | exact HgI | exact HPA]).
  apply HP. exists A0, X1, X2. sp_conj.
  - eapply exp_eq_refl. econstructor; eauto.
  - exact HA0.
  - exact HIP.
  - eapply sp_exp_same; [exact Hgu | exact HgI | exact Hu | exact HIP].
  - eapply sp_exp_same; [exact Hgw | exact HgI | exact Hw | exact HIP].
Qed.

Lemma sp_glu_refl_direct : forall k a u PE ElE PA ElA Δ0 A0 X ju Pu Elu,
    glu_univ_elem k (d_eq a u u) PE ElE -> glu_univ_elem k a PA ElA -> PA Δ0 A0 ->
    glu_univ_elem ju a Pu Elu -> Elu Δ0 X A0 u ->
    ElE Δ0 {{{ refl A0 X }}} {{{ Eq A0 X X }}} (d_refl u).
Proof.
  intros * HgE HgA HPA Hgu Hu.
  destruct (sp_glu_eq_inv _ _ _ _ _ _ HgE) as (IP & IEl & Ra & R & HgI & HpI & HpR & HP & HEl).
  pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ HgA HPA) as HA0.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hgu Hu) as (HX & _ & HRu).
  assert (HIP : IP Δ0 A0) by (eapply sp_typ_same; [exact HgA | exact HgI | exact HPA]).
  assert (HIX : IEl Δ0 X A0 u) by (eapply sp_exp_same; [exact Hgu | exact HgI | exact Hu | exact HIP]).
  destruct (sp_per_eq_inv _ _ _ _ _ _ _ _ HpR) as (Ra0 & HRa0 & _ & _ & HRiff).
  pose proof (HRu _ _ _ HRa0) as Huu.
  assert (Hrefl : {{ Δ0 ⊢ refl A0 X : Eq A0 X X }}) by (econstructor; eauto).
  apply HEl. hnf. sp_conj.
  - exact Hrefl.
  - apply HRiff. constructor; exact Huu.
  - exists A0, X, X. sp_conj; [eapply exp_eq_refl; econstructor; eauto | exact HA0 | exact HIP | exact HIX | exact HIX |].
    left. exists u, X. sp_conj; [reflexivity | eapply exp_eq_refl; exact Hrefl | exact HIX | eapply exp_eq_refl; exact HX | eapply exp_eq_refl; exact HX].
Qed.


Lemma sp_read_ne_eqrec_inv : forall s ρ a B BR m1 m2 v V, read_ne s (d_eqrec ρ a B BR m1 m2 v) V ->
    exists An M1n M2n b Bn bbr br BRn Nn,
      V = ne_eqrec An Bn BRn M1n M2n Nn /\ read_typ s a An /\
      read_nf s (d_dom a m1) M1n /\ read_nf s (d_dom a m2) M2n /\
      eval_exp B (extend_env (extend_env (extend_env ρ (d_neut a (d_var s))) (d_neut a (d_var (S s))))
                    (d_neut (d_eq a (d_neut a (d_var s)) (d_neut a (d_var (S s)))) (d_var (S (S s))))) b /\
      read_typ (S (S (S s))) b Bn /\
      eval_exp B (extend_env (extend_env (extend_env ρ (d_neut a (d_var s))) (d_neut a (d_var s)))
                    (d_refl (d_neut a (d_var s)))) bbr /\
      eval_exp BR (extend_env ρ (d_neut a (d_var s))) br /\
      read_nf (S s) (d_dom bbr br) BRn /\ read_ne s v Nn.
Proof. intros. inversion H; subst. do 9 eexists. sp_conj; eauto. Qed.

Lemma sp_eqrec_neut_per_bot : forall Γ ls Δ σ ρ A B BR i j a RA m1 m2 v,
    glu_ctx Γ ls Δ σ ρ -> {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} -> {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    eval_exp A ρ a -> per_univ_elem i a a RA -> RA m1 m1 -> RA m2 m2 -> per_bot v v ->
    per_bot (d_eqrec ρ a B BR m1 m2 v) (d_eqrec ρ a B BR m1 m2 v).
Proof.
  intros * Hg HA HB HBR Ea HRA Hm1 Hm2 Hv s.
  pose proof (glu_ctx_ctx_rel _ _ _ _ _ Hg) as Hρ.
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & HV1 & HV0 & HE0).
  destruct (per_univ_elem_realize _ _ _ _ HRA) as (Htyp & Hrefl & Htop).
  destruct (Htyp s) as (An & HAn & _).
  destruct (Htop _ _ Hm1 s) as (M1n & HM1n & _).
  destruct (Htop _ _ Hm2 s) as (M2n & HM2n & _).
  destruct (Hv s) as (Nn & HNn & _).
  assert (Hx : RA (d_neut a (d_var s)) (d_neut a (d_var s))) by (apply Hrefl, per_bot_var).
  assert (Hy : RA (d_neut a (d_var (S s))) (d_neut a (d_var (S s)))) by (apply Hrefl, per_bot_var).
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hρ Ea Ea HRA Hx) as Hc1.
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hc1 (sp_eval_wk _ _ _ (d_neut a (d_var s)) Ea)
                (sp_eval_wk _ _ _ (d_neut a (d_var s)) Ea) HRA Hy) as Hc2.
  destruct (valid_exp_eq_typ_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HE0) _ _ Hc2) as (tq & tq' & RE & Etq & Etq' & HRE).
  pose proof (eval_exp_det _ _ _ _ Etq (sp_eval_E0 _ _ _ (d_neut a (d_var s)) (d_neut a (d_var (S s))) Ea)).
  pose proof (eval_exp_det _ _ _ _ Etq' (sp_eval_E0 _ _ _ (d_neut a (d_var s)) (d_neut a (d_var (S s))) Ea)). subst.
  destruct (per_univ_elem_realize _ _ _ _ HRE) as (_ & HreflE & _).
  pose proof (HreflE _ _ (per_bot_var (S (S s)))) as Hz.
  pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hc2 (sp_eval_E0 _ _ _ _ _ Ea) (sp_eval_E0 _ _ _ _ _ Ea) HRE Hz) as Hc3.
  destruct (valid_exp_eq_typ_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HB) _ _ Hc3) as (b1 & b1' & RB & Eb1 & Eb1' & HRB).
  destruct (per_univ_elem_realize _ _ _ _ HRB) as (HtypB & _ & _).
  destruct (HtypB (S (S (S s)))) as (Bn & HBn & _).
  destruct (valid_exp_eq_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HBR) _ _ Hc1)
    as (kk & t1 & t1' & R1 & br & br' & Et1 & Et1' & HR1 & Ebr & Ebr' & Hbr).
  pose proof (eval_exp_det _ _ _ _ Eb1 Eb1'). pose proof (eval_exp_det _ _ _ _ Ebr Ebr'). subst b1' br'. clear Eb1' Ebr'.
  pose proof (sp_eval_BRT_inv _ _ _ _ Et1) as Et1b. simpl in Et1b.
  destruct (per_univ_elem_realize _ _ _ _ HR1) as (_ & _ & Htop1).
  destruct (Htop1 _ _ Hbr (S s)) as (BRn & HBRn & _).
  exists (ne_eqrec An Bn BRn M1n M2n Nn). split; econstructor; eauto.
Qed.


Lemma sp_eqrec_neut_eq : forall Γ ls Δ σ ρ A M1 M2 B BR N i j a m1 m2 v PA ElA kN A' M1' M2' Δ' τ V,
    glu_ctx Γ ls Δ σ ρ -> glu_ctx_valid Γ ls ->
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ ⊢ M1 : A }} -> {{ Γ ⊢ M2 : A }} ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    glu_rel_exp {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B {{{ Type@j }}} ->
    {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    glu_rel_exp {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    {{ Γ ⊢ N : Eq A M1 M2 }} ->
    eval_exp A ρ a -> glu_univ_elem i a PA ElA -> PA Δ {{{ A[σ] }}} ->
    ElA Δ {{{ M1[σ] }}} {{{ A[σ] }}} m1 -> ElA Δ {{{ M2[σ] }}} {{{ A[σ] }}} m2 ->
    {{ Δ ⊢ (Eq A M1 M2)[σ] ≈ Eq A' M1' M2' : Type@kN }} ->
    (forall Δ' τ (V : ne), weakening Δ' Δ τ -> read_ne (length Δ') v V -> {{ Δ' ⊢ N[σ][τ] ≈ V : (Eq A' M1' M2')[τ] }}) ->
    weakening Δ' Δ τ -> read_ne (length Δ') (d_eqrec ρ a B BR m1 m2 v) V ->
    {{ Δ' ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ][τ] ≈ V : B[σ,,M1[σ],,M2[σ],,N[σ]][τ] }}.
Proof.
  intros * Hg Hls HA HgA HM1 HM2 HB HgB HBR HgBR HN Ea HgluA HPA HElA1 HElA2 Heq HNe Hwk HV.
  destruct (sp_read_ne_eqrec_inv _ _ _ _ _ _ _ _ _ HV)
    as (An & M1n & M2n & b & Bn & bbr & br & BRn & Nn & -> & HAn & HM1n & HM2n & Eb & HBn & Ebbr & Ebr & HBRn & HNn).
  simpl.

  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (Hτ : {{ Δ' ⊢s τ : Δ }}) by (eapply weakening_wf; eauto).
  assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (eapply sp_sub_compose; eauto).
  assert (HΔ' : {{ ⊢ Δ' }}) by eauto using sp_ctx_of_sub.
  assert (Hgτ : glu_ctx Γ ls Δ' {{{ σ∘τ }}} ρ) by (eapply glu_ctx_mono; eauto).
  destruct (sp_per_typ _ _ _ _ _ _ _ _ HA Hg Ea) as [RA HRA].
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & HV1 & HV0 & HE0).
  assert (HAστ : {{ Δ' ⊢ A[σ∘τ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HPAτ : PA Δ' {{{ A[σ][τ] }}}) by (eapply glu_univ_elem_typ_mono; [exact HgluA | exact HPA | exact Hwk]).
  assert (HPAστ : PA Δ' {{{ A[σ∘τ] }}}).
  { eapply glu_univ_elem_typ_resp_eq; [exact HgluA | exact HPAτ |]. eapply exp_eq_sub_compose_typ; eauto. }
  (* components: A, M1, M2, N *)
  assert (HcA : {{ Δ' ⊢ A[σ∘τ] ≈ An : Type@i }}).
  { eapply sp_eq_trans; [eapply sp_compose_typ; eauto |].
    eapply glu_univ_elem_typ_readback; [exact HgluA | exact HPA | exact Hwk | exact HAn]. }
  assert (HAeq : {{ Δ' ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}) by (eapply exp_eq_sub_compose_typ; eauto).
  assert (HcM1 : {{ Δ' ⊢ M1[σ∘τ] ≈ M1n : A[σ∘τ] }}).
  { eapply sp_eq_trans; [eapply wf_exp_eq_sub_compose; eauto |].
    eapply sp_conv_eq; [| exact HAeq].
    eapply glu_univ_elem_exp_readback; [exact HgluA | exact HElA1 | exact Hwk | exact HM1n]. }
  assert (HcM2 : {{ Δ' ⊢ M2[σ∘τ] ≈ M2n : A[σ∘τ] }}).
  { eapply sp_eq_trans; [eapply wf_exp_eq_sub_compose; eauto |].
    eapply sp_conv_eq; [| exact HAeq].
    eapply glu_univ_elem_exp_readback; [exact HgluA | exact HElA2 | exact Hwk | exact HM2n]. }
  assert (HEqt : {{ Γ ⊢ Eq A M1 M2 : Type@i }}) by (econstructor; eauto).
  assert (HcN : {{ Δ' ⊢ N[σ∘τ] ≈ Nn : Eq A[σ∘τ] M1[σ∘τ] M2[σ∘τ] }}).
  { assert (HT1 : {{ Δ' ⊢ (Eq A' M1' M2')[τ] ≈ Eq A[σ∘τ] M1[σ∘τ] M2[σ∘τ] : Type@(max kN i) }}).
    { eapply sp_eq_trans; [eapply exp_eq_lift; [eapply exp_eq_sub_typ; [eapply sub_eq_refl; exact Hτ | eapply sp_eq_sym; exact Heq] | lia] |].
      eapply sp_eq_trans; [eapply exp_eq_lift; [eapply exp_eq_sub_compose_typ; eauto | lia] |].
      eapply exp_eq_lift; [eapply wf_exp_eq_eq_sub; eauto | lia]. }
    eapply sp_eq_trans.
    - eapply sp_conv_eq; [eapply wf_exp_eq_sub_compose; eauto |]. eapply wf_exp_eq_eq_sub; eauto.
    - eapply sp_conv_eq; [eapply HNe; eauto | exact HT1]. }
  (* the eqrec_sub step and inversion *)
  assert (HEsubτ : {{ Δ' ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ∘τ]
          ≈ eqrec N[σ∘τ] as Eq A[σ∘τ] M1[σ∘τ] M2[σ∘τ] return B[q (q (q (σ∘τ)))] | refl -> BR[q (σ∘τ)] end
         : B[(σ∘τ),,M1[σ∘τ],,M2[σ∘τ],,N[σ∘τ]] }}) by (eapply wf_exp_eq_eqrec_sub; eauto).
  edestruct presup_exp_eq as (_ & _ & HEστt & _); [exact HEsubτ |].
  destruct (wf_eqrec_inv _ _ _ _ _ _ _ _ HEστt) as (i0 & j0 & HAστ0 & HM1στ & HM2στ & HBq & HBRq & HNστ & Hsubτ).
  destruct (presup_exp _ _ _ HBq) as (HΔ'3 & _).
  destruct (wf_ctx_extend_inv _ _ HΔ'3) as (HΔ'2 & kE & HE't).
  destruct (wf_ctx_extend_inv _ _ HΔ'2) as (HΔ'1 & _).
  (* glued generic contexts *)
  pose proof (sp_glu_ctx_q _ _ _ _ _ _ _ _ _ _ _ Hgτ HA Ea HgluA HPAστ (exp_eq_refl _ _ _ HAστ)) as G1.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls1.
  assert (HgAW := sp_glu_rel_typ_wk Γ A A i HA HgA).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgAW Hls1 G1) as (aw & PAw & ElAw & Eaw & HgluAw & HPAw).
  pose proof (eval_exp_det _ _ _ _ Eaw (sp_eval_wk _ _ _ (d_neut a (d_var (length Δ'))) Ea)); subst aw.
  assert (Hwk1 : weakening {{{ Δ', A[σ∘τ] }}} Δ' a_weaken) by (eapply weakening_wk; eauto).
  assert (HPA1 : PA {{{ Δ', A[σ∘τ] }}} {{{ A[σ∘τ][Wk] }}}) by (eapply glu_univ_elem_typ_mono; [exact HgluA | exact HPAστ | exact Hwk1]).
  assert (Heq2 : {{ Δ', A[σ∘τ] ⊢ A[σ∘τ][Wk] ≈ A[Wk][q (σ∘τ)] : Type@(max i i) }})
    by (eapply glu_univ_elem_typ_eq; [exact HgluA | exact HgluAw | exact HRA | exact HPA1 | exact HPAw]).
  rewrite Nat.max_id in Heq2.
  pose proof (sp_glu_ctx_q _ _ _ _ _ _ _ _ _ _ _ G1 HAW (sp_eval_wk _ _ _ (d_neut a (d_var (length Δ'))) Ea) HgluA HPA1 Heq2) as G2.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls1 HgAW) as Hls2.
  assert (HgE0 := sp_glu_rel_E0 _ _ _ HA HgA).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgE0 Hls2 G2) as (e & PE & ElE & Ee & HgluE & HPE).
  pose proof (eval_exp_det _ _ _ _ Ee (sp_eval_E0 _ _ _ (d_neut a (d_var (length Δ'))) (d_neut a (d_var (S (length Δ')))) Ea)); subst e.
  assert (Hwk2 : weakening {{{ Δ', A[σ∘τ], A[σ∘τ][Wk] }}} Δ' {{{ Wk∘Wk }}}).
  { eapply weakening_compose; [exact Hwk1 | eapply weakening_wk; eauto]. }
  assert (HPA2 : PA {{{ Δ', A[σ∘τ], A[σ∘τ][Wk] }}} {{{ A[σ∘τ][Wk∘Wk] }}})
    by (eapply glu_univ_elem_typ_mono; [exact HgluA | exact HPAστ | exact Hwk2]).
  assert (HW1' : {{ Δ', A[σ∘τ] ⊢s Wk : Δ' }}) by (eapply sub_weaken; eauto).
  assert (HAστW : {{ Δ', A[σ∘τ] ⊢ A[σ∘τ][Wk] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HW2' : {{ Δ', A[σ∘τ], A[σ∘τ][Wk] ⊢s Wk : Δ', A[σ∘τ] }}) by (eapply sub_weaken; eauto).
  assert (HtyWW : {{ Δ', A[σ∘τ], A[σ∘τ][Wk] ⊢ A[σ∘τ][Wk][Wk] ≈ A[σ∘τ][Wk∘Wk] : Type@i }})
    by (eapply exp_eq_sub_compose_typ; eauto).
  pose proof (sp_glu_var_reflect _ _ _ _ _ 1 _ _ _ HgluA HPA2 HΔ'2 (ltac:(repeat econstructor)) HtyWW) as HX1.
  pose proof (sp_glu_var_reflect _ _ _ _ _ 0 _ _ _ HgluA HPA2 HΔ'2 (ltac:(repeat econstructor)) HtyWW) as HX0.
  simpl in HX1, HX0.
  replace (length Δ' - 0) with (length Δ') in HX1 by lia.
  assert (HPE' : PE {{{ Δ', A[σ∘τ], A[σ∘τ][Wk] }}} {{{ Eq A[σ∘τ][Wk∘Wk] #1 #0 }}})
    by (eapply sp_glu_eq_typ_direct; [exact HgluE | exact HgluA | exact HPA2 | exact HgluA | exact HX1 | exact HgluA | exact HX0]).
  destruct (glu_univ_elem_per _ _ _ _ HgluE) as [RE HRE].
  assert (HE'E0 : {{ Δ', A[σ∘τ], A[σ∘τ][Wk] ⊢ Eq A[σ∘τ][Wk∘Wk] #1 #0 ≈ (Eq A[Wk∘Wk] #1 #0)[q (q (σ∘τ))] : Type@(max i i) }})
    by (eapply glu_univ_elem_typ_eq; [exact HgluE | exact HgluE | exact HRE | exact HPE' | exact HPE]).
  rewrite Nat.max_id in HE'E0.
  pose proof (sp_glu_ctx_q _ _ _ _ _ _ _ _ _ _ _ G2 HE0 (sp_eval_E0 _ _ _ _ _ Ea) HgluE HPE' HE'E0) as G3.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls2 HgE0) as Hls3.
  (* component B *)
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgB Hls3 G3) as (b3 & PB3 & ElB3 & Eb3 & HgluB3 & HPB3).
  pose proof (eval_exp_det _ _ _ _ Eb3 Eb); subst b3.
  assert (HcB : {{ Δ', A[σ∘τ], A[σ∘τ][Wk], Eq A[σ∘τ][Wk∘Wk] #1 #0 ⊢ B[q (q (q (σ∘τ)))] ≈ Bn : Type@j }}).
  { pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ HgluB3 HPB3) as HBq'.
    eapply sp_eq_trans; [eapply sp_eq_sym, exp_eq_sub_id_typ; exact HBq' |].
    eapply glu_univ_elem_typ_readback; [exact HgluB3 | exact HPB3 | eapply weakening_id; exact HΔ'3 | exact HBn]. }
  (* component BR *)
  destruct (HgBR _ Hls1) as [kb HgBR'].
  destruct (HgBR' _ _ _ G1) as (tb1 & br1 & Pb & Elb & Etb1 & Ebr1 & Hglub & HElb).
  pose proof (eval_exp_det _ _ _ _ Ebr1 Ebr); subst br1.
  pose proof (sp_eval_BRT_inv _ _ _ _ Etb1) as Etb1'. simpl in Etb1'.
  pose proof (eval_exp_det _ _ _ _ Etb1' Ebbr); subst tb1.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglub HElb) as (HBRq' & HPb & _).
  pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ Hglub HPb) as HC2t.
  assert (HBR2 : {{ Δ', A[σ∘τ] ⊢ BR[q (σ∘τ)] ≈ BRn : (B[Id,,#0,,refl A[Wk] #0])[q (σ∘τ)] }}).
  { eapply sp_eq_trans; [eapply sp_eq_sym, wf_exp_eq_sub_id; exact HBRq' |].
    eapply sp_conv_eq; [| eapply exp_eq_sub_id_typ; exact HC2t].
    eapply glu_univ_elem_exp_readback; [exact Hglub | exact HElb | eapply weakening_id; exact HΔ'1 | exact HBRn]. }
  (* glue θ' = q(σ∘τ),,#0,,refl A[σ∘τ][Wk] #0 *)
  assert (Hx0 : ElAw {{{ Δ', A[σ∘τ] }}} {{{ #0 }}} {{{ A[Wk][q (σ∘τ)] }}} (d_neut a (d_var (length Δ')))).
  { pose proof (sp_glu_var_reflect _ _ _ _ _ 0 _ _ _ HgluAw HPAw HΔ'1 (ltac:(econstructor)) Heq2) as H0.
    simpl in H0. replace (length Δ' - 0) with (length Δ') in H0 by lia. exact H0. }
  assert (Gθ1 : glu_ctx {{{ Γ, A, A[Wk] }}} (i :: i :: ls) {{{ Δ', A[σ∘τ] }}} {{{ q (σ∘τ),,#0 }}}
                  (extend_env (extend_env ρ (d_neut a (d_var (length Δ')))) (d_neut a (d_var (length Δ')))))
    by (eapply glu_ctx_extend; [exact G1 | exact HAW | eapply sp_eval_wk; exact Ea | exact HgluAw | exact Hx0]).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgE0 Hls2 Gθ1) as (e2 & PE2 & ElE2 & Ee2 & HgluE2 & HPE2).
  pose proof (eval_exp_det _ _ _ _ Ee2 (sp_eval_E0 _ _ _ (d_neut a (d_var (length Δ'))) (d_neut a (d_var (length Δ'))) Ea)); subst e2.
  assert (Hxa : ElA {{{ Δ', A[σ∘τ] }}} {{{ #0 }}} {{{ A[σ∘τ][Wk] }}} (d_neut a (d_var (length Δ')))).
  { pose proof (sp_glu_var_reflect _ _ _ _ _ 0 _ _ _ HgluA HPA1 HΔ'1 (ltac:(econstructor)) (exp_eq_refl _ _ _ HAστW)) as H0.
    simpl in H0. replace (length Δ' - 0) with (length Δ') in H0 by lia. exact H0. }
  assert (HPE2' : PE2 {{{ Δ', A[σ∘τ] }}} {{{ Eq A[σ∘τ][Wk] #0 #0 }}})
    by (eapply sp_glu_eq_typ_direct; [exact HgluE2 | exact HgluA | exact HPA1 | exact HgluA | exact Hxa | exact HgluA | exact Hxa]).
  destruct (glu_univ_elem_per _ _ _ _ HgluE2) as [RE2 HRE2].
  assert (HEqE2 : {{ Δ', A[σ∘τ] ⊢ Eq A[σ∘τ][Wk] #0 #0 ≈ (Eq A[Wk∘Wk] #1 #0)[q (σ∘τ),,#0] : Type@(max i i) }})
    by (eapply glu_univ_elem_typ_eq; [exact HgluE2 | exact HgluE2 | exact HRE2 | exact HPE2' | exact HPE2]).
  pose proof (sp_glu_refl_direct _ _ _ _ _ _ _ _ _ _ _ _ _ HgluE2 HgluA HPA1 HgluA Hxa) as Hrefl0.
  assert (Hrefl1 : ElE2 {{{ Δ', A[σ∘τ] }}} {{{ refl A[σ∘τ][Wk] #0 }}} {{{ (Eq A[Wk∘Wk] #1 #0)[q (σ∘τ),,#0] }}}
                    (d_refl (d_neut a (d_var (length Δ')))))
    by (eapply sp_exp_same; [exact HgluE2 | exact HgluE2 | exact Hrefl0 | exact HPE2]).
  assert (Gθ : glu_ctx {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} (i :: i :: i :: ls) {{{ Δ', A[σ∘τ] }}} {{{ q (σ∘τ),,#0,,refl A[σ∘τ][Wk] #0 }}}
                 (extend_env (extend_env (extend_env ρ (d_neut a (d_var (length Δ')))) (d_neut a (d_var (length Δ')))) (d_refl (d_neut a (d_var (length Δ'))))))
    by (eapply glu_ctx_extend; [exact Gθ1 | exact HE0 | eapply sp_eval_E0; exact Ea | exact HgluE2 | exact Hrefl1]).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgB Hls3 Gθ) as (bθ & PBθ & ElBθ & Ebθ & HgluBθ & HPBθ).
  pose proof (eval_exp_det _ _ _ _ Ebθ Ebbr); subst bθ.
  destruct (glu_univ_elem_per _ _ _ _ Hglub) as [Rb HRb].
  assert (HC2θ : {{ Δ', A[σ∘τ] ⊢ (B[Id,,#0,,refl A[Wk] #0])[q (σ∘τ)] ≈ B[q (σ∘τ),,#0,,refl A[σ∘τ][Wk] #0] : Type@(max kb j) }})
    by (eapply glu_univ_elem_typ_eq; [exact Hglub | exact HgluBθ | exact HRb | exact HPb | exact HPBθ]).
  (* C1 ≈ B[θ'] by substitution calculus *)
  assert (Hqστ : {{ Δ', A[σ∘τ] ⊢s q (σ∘τ) : Γ, A }}) by (eapply glu_ctx_wf; exact G1).
  assert (Hqqστ : {{ Δ', A[σ∘τ], A[σ∘τ][Wk] ⊢s q (q (σ∘τ)) : Γ, A, A[Wk] }}) by (eapply glu_ctx_wf; exact G2).
  assert (Hqqqστ : {{ Δ', A[σ∘τ], A[σ∘τ][Wk], Eq A[σ∘τ][Wk∘Wk] #1 #0 ⊢s q (q (q (σ∘τ))) : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }})
    by (eapply glu_ctx_wf; exact G3).
  assert (HId1 : {{ Δ', A[σ∘τ] ⊢s Id : Δ', A[σ∘τ] }}) by (econstructor; eauto).
  assert (Hv0 : {{ Δ', A[σ∘τ] ⊢ #0 : A[σ∘τ][Wk] }}).
  { eapply sp_conv; [econstructor; [exact HΔ'1 | econstructor] |]. eapply exp_eq_refl; exact HAστW. }
  assert (Hv0' : {{ Δ', A[σ∘τ] ⊢ #0 : A[σ∘τ][Wk][Id] }})
    by (eapply sp_conv; [exact Hv0 | eapply sp_eq_sym, exp_eq_sub_id_typ; exact HAστW]).
  assert (Hζ1 : {{ Δ', A[σ∘τ] ⊢s Id,,#0 : Δ', A[σ∘τ], A[σ∘τ][Wk] }}) by (econstructor; eauto).
  assert (Hv0'' : {{ Δ', A[σ∘τ] ⊢ #0 : A[Wk][q (σ∘τ)][Id] }}).
  { eapply sp_conv; [exact Hv0 |].
    eapply sp_eq_trans; [exact Heq2 |].
    eapply sp_eq_sym, exp_eq_lift; [eapply exp_eq_sub_id_typ; eapply exp_sub_typ; [exact Hqστ | exact HAW] | lia]. }
  assert (Hζ2 : {{ Δ', A[σ∘τ] ⊢s q (q (σ∘τ))∘(Id,,#0) ≈ q (σ∘τ),,#0 : Γ, A, A[Wk] }}).
  { eapply sp_seq_trans; [eapply sp_q_ext_compose; [exact Hqστ | exact HAW | exact HId1 | exact Hv0''] |].
    eapply wf_sub_eq_extend_cong; [eapply wf_sub_eq_id_compose_left; exact Hqστ | exact HAW |].
    eapply exp_eq_refl. eapply sp_conv; [exact Hv0'' |].
    eapply exp_eq_sub_compose_typ; [exact HId1 | exact Hqστ | exact HAW]. }
  assert (HreflT : {{ Δ', A[σ∘τ] ⊢ refl A[σ∘τ][Wk] #0 : Eq A[σ∘τ][Wk] #0 #0 }}) by (econstructor; eauto).
  assert (HrE0 : {{ Δ', A[σ∘τ] ⊢ refl A[σ∘τ][Wk] #0 : (Eq A[Wk∘Wk] #1 #0)[q (q (σ∘τ))][Id,,#0] }}).
  { eapply sp_conv; [exact HreflT |].
    eapply sp_eq_trans; [exact HEqE2 |].
    eapply sp_eq_sym. eapply sp_eq_trans; [eapply exp_eq_lift; [eapply exp_eq_sub_compose_typ; [exact Hζ1 | exact Hqqστ | exact HE0] | lia] |].
    eapply exp_eq_lift; [eapply sp_typ_sub_eq; [exact Hζ2 | exact HE0] | lia]. }
  assert (HrE0' : {{ Δ', A[σ∘τ] ⊢ refl A[σ∘τ][Wk] #0 : (Eq A[σ∘τ][Wk∘Wk] #1 #0)[Id,,#0] }}).
  { eapply sp_conv; [exact HrE0 |].
    eapply exp_eq_sub_typ; [eapply sub_eq_refl; exact Hζ1 | eapply sp_eq_sym; exact HE'E0]. }
  assert (Hζ : {{ Δ', A[σ∘τ] ⊢s Id,,#0,,refl A[σ∘τ][Wk] #0 : Δ', A[σ∘τ], A[σ∘τ][Wk], Eq A[σ∘τ][Wk∘Wk] #1 #0 }})
    by (econstructor; [exact Hζ1 | exact HE't | exact HrE0']).
  assert (Hθ : {{ Δ', A[σ∘τ] ⊢s q (q (q (σ∘τ)))∘(Id,,#0,,refl A[σ∘τ][Wk] #0) ≈ q (σ∘τ),,#0,,refl A[σ∘τ][Wk] #0
                 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}).
  { eapply sp_seq_trans; [eapply sp_q_ext_compose; [exact Hqqστ | exact HE0 | exact Hζ1 | exact HrE0] |].
    eapply wf_sub_eq_extend_cong; [exact Hζ2 | exact HE0 |].
    eapply exp_eq_refl. eapply sp_conv; [exact HrE0 |].
    eapply exp_eq_sub_compose_typ; [exact Hζ1 | exact Hqqστ | exact HE0]. }
  assert (HC1θ : {{ Δ', A[σ∘τ] ⊢ B[q (q (q (σ∘τ)))][Id,,#0,,refl A[σ∘τ][Wk] #0] ≈ B[q (σ∘τ),,#0,,refl A[σ∘τ][Wk] #0] : Type@j }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; [exact Hζ | exact Hqqqστ | exact HB] |].
    eapply sp_typ_sub_eq; [exact Hθ | exact HB]. }
  assert (HcBR : {{ Δ', A[σ∘τ] ⊢ BR[q (σ∘τ)] ≈ BRn : B[q (q (q (σ∘τ)))][Id,,#0,,refl A[σ∘τ][Wk] #0] }}).
  { eapply sp_conv_eq with (i := max kb j); [exact HBR2 |].
    eapply sp_eq_trans; [eapply exp_eq_lift; [exact HC2θ | lia] |].
    eapply sp_eq_sym, exp_eq_lift; [exact HC1θ | lia]. }
  (* assemble *)
  assert (HcA' : {{ Δ' ⊢ A[σ∘τ] ≈ An : Type@(max i0 i) }}) by (eapply exp_eq_lift; [exact HcA | lia]).
  assert (Hcong : {{ Δ' ⊢ eqrec N[σ∘τ] as Eq A[σ∘τ] M1[σ∘τ] M2[σ∘τ] return B[q (q (q (σ∘τ)))] | refl -> BR[q (σ∘τ)] end
                     ≈ eqrec Nn as Eq An M1n M2n return Bn | refl -> BRn end
                     : B[q (q (q (σ∘τ)))][Id,,M1[σ∘τ],,M2[σ∘τ],,N[σ∘τ]] }}).
  { assert (HAστ1 : {{ Δ' ⊢ A[σ∘τ] : Type@(max i0 i) }}) by (eapply exp_lift; [exact HAστ0 | lia]).
    eapply wf_exp_eq_eqrec_cong; [exact HAστ1 | exact HM1στ | exact HM2στ | exact HcA' | exact HcM1 | exact HcM2 | exact HcB | exact HcBR | exact HcN]. }
  assert (HXt : {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end : B[Id,,M1,,M2,,N] }}) by (econstructor; eauto).
  assert (Hθ0 : {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply sp_eqctx_id_typ; eauto).
  assert (HTστ : {{ Δ' ⊢ B[Id,,M1,,M2,,N][σ∘τ] ≈ B[(σ∘τ),,M1[σ∘τ],,M2[σ∘τ],,N[σ∘τ]] : Type@j }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto |].
    eapply sp_typ_sub_eq; [eapply (sp_eqctx_compose Γ Δ' {{{ σ∘τ }}} A M1 M2 N i); eauto | exact HB]. }
  assert (HTσ : {{ Δ ⊢ B[Id,,M1,,M2,,N][σ] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto |].
    eapply sp_typ_sub_eq; [eapply (sp_eqctx_compose Γ Δ σ A M1 M2 N i); eauto | exact HB]. }
  assert (HTfin : {{ Δ' ⊢ B[(σ∘τ),,M1[σ∘τ],,M2[σ∘τ],,N[σ∘τ]] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]][τ] : Type@j }}).
  { eapply sp_eq_trans; [eapply sp_eq_sym; exact HTστ |].
    eapply sp_eq_trans; [eapply sp_compose_typ; [exact Hτ | exact Hσ | eapply exp_sub_typ; [exact Hθ0 | exact HB]] |].
    eapply exp_eq_sub_typ; [eapply sub_eq_refl; exact Hτ | exact HTσ]. }
  eapply sp_conv_eq; [| exact HTfin].
  eapply sp_eq_trans; [eapply sp_conv_eq; [eapply sp_eq_sym, wf_exp_eq_sub_compose; eauto | exact HTστ] |].
  eapply sp_eq_trans; [exact HEsubτ |].
  eapply exp_eq_subtyp; [exact Hcong | exact Hsubτ].
Qed.


(** * eqrec *)
Lemma glu_rel_exp_eqrec : forall Γ A M1 M2 B BR N i j,
    {{ Γ ⊢ A : Type@i }} -> glu_rel_exp Γ A {{{ Type@i }}} ->
    {{ Γ ⊢ M1 : A }} -> glu_rel_exp Γ M1 A ->
    {{ Γ ⊢ M2 : A }} -> glu_rel_exp Γ M2 A ->
    {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} ->
    glu_rel_exp {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} B {{{ Type@j }}} ->
    {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }} ->
    glu_rel_exp {{{ Γ, A }}} BR {{{ B[Id,,#0,,refl A[Wk] #0] }}} ->
    {{ Γ ⊢ N : Eq A M1 M2 }} -> glu_rel_exp Γ N {{{ Eq A M1 M2 }}} ->
    glu_rel_exp Γ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end }}} {{{ B[Id,,M1,,M2,,N] }}}.
Proof.
  intros * HA HgA HM1 HgM1 HM2 HgM2 HB HgB HBR HgBR HN HgN ls Hls.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls HgA) as Hls'.
  destruct (HgM1 _ Hls) as [k1 HgM1']. destruct (HgM2 _ Hls) as [k2 HgM2'].
  destruct (HgN _ Hls) as [kN HgN']. destruct (HgBR _ Hls') as [kBR HgBR'].
  exists j. intros Δ σ ρ Hg.
  assert (Hσ : {{ Δ ⊢s σ : Γ }}) by (eapply glu_ctx_wf; eauto).
  assert (HΔ : {{ ⊢ Δ }}) by eauto using sp_ctx_of_sub.
  assert (Hρ : ctx_rel Γ ρ ρ) by (eapply glu_ctx_ctx_rel; eauto).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgA Hls Hg) as (a & PA & ElA & Ea & HgluA & HPA).
  destruct (HgM1' _ _ _ Hg) as (a1 & m1 & P1 & El1 & Ea1 & Em1 & Hglu1 & HEl1).
  pose proof (eval_exp_det _ _ _ _ Ea Ea1); subst a1.
  destruct (HgM2' _ _ _ Hg) as (a2 & m2 & P2 & El2 & Ea2 & Em2 & Hglu2 & HEl2).
  pose proof (eval_exp_det _ _ _ _ Ea Ea2); subst a2.
  destruct (sp_per_typ _ _ _ _ _ _ _ _ HA Hg Ea) as [RA HRA].
  assert (HAσ : {{ Δ ⊢ A[σ] : Type@i }}) by (eapply exp_sub_typ; eauto).
  assert (HM1σ : {{ Δ ⊢ M1[σ] : A[σ] }}) by (eapply sp_exp_sub; eauto).
  assert (HM2σ : {{ Δ ⊢ M2[σ] : A[σ] }}) by (eapply sp_exp_sub; eauto).
  assert (HElA1 : ElA Δ {{{ M1[σ] }}} {{{ A[σ] }}} m1) by (eapply sp_exp_same; [exact Hglu1 | exact HgluA | exact HEl1 | exact HPA]).
  assert (HElA2 : ElA Δ {{{ M2[σ] }}} {{{ A[σ] }}} m2) by (eapply sp_exp_same; [exact Hglu2 | exact HgluA | exact HEl2 | exact HPA]).
  destruct (HgN' _ _ _ Hg) as (tE & n & PN & ElN & EtE & En & HgluN & HElN).
  destruct (sp_eval_eq_inv _ _ _ _ _ EtE) as (a' & m1' & m2' & -> & Ea' & Em1' & Em2').
  pose proof (eval_exp_det _ _ _ _ Ea Ea'); pose proof (eval_exp_det _ _ _ _ Em1 Em1');
    pose proof (eval_exp_det _ _ _ _ Em2 Em2'); subst a' m1' m2'.
  destruct (sp_glu_eq_inv _ _ _ _ _ _ HgluN) as (IP & IEl & Ra & R & HgI & HpI & HpR & HP & HEl).
  pose proof HElN as HElN0. apply HEl in HElN.
  destruct HElN as (HNt & HRn & A' & M1' & M2' & Heq & HA't & HIP' & HIEl1 & HIEl2 & Hcases).
  destruct (sp_eqctx_wf _ _ _ HA) as (HAW & HAWW & HV1 & HV0 & HE0).
  destruct (sp_eqctx_sub Γ Δ σ A {{{ M1[σ] }}} {{{ M2[σ] }}} i HA Hσ HM1σ HM2σ) as (Hσ1 & TB & Hσ2 & TE).
  assert (Hg1 : glu_ctx (A :: Γ) (i :: ls) Δ {{{ σ,,M1[σ] }}} (extend_env ρ m1))
    by (eapply glu_ctx_extend; [exact Hg | exact HA | exact Ea | exact HgluA | exact HElA1]).
  assert (HPAw : PA Δ {{{ A[Wk][σ,,M1[σ]] }}}) by (eapply glu_univ_elem_typ_resp_eq; [exact HgluA | exact HPA | eapply sp_eq_sym; exact TB]).
  assert (HElA2w : ElA Δ {{{ M2[σ] }}} {{{ A[Wk][σ,,M1[σ]] }}} m2) by (eapply sp_exp_same; [exact HgluA | exact HgluA | exact HElA2 | exact HPAw]).
  assert (Hg2 : glu_ctx {{{ Γ, A, A[Wk] }}} (i :: i :: ls) Δ {{{ σ,,M1[σ],,M2[σ] }}} (extend_env (extend_env ρ m1) m2))
    by (eapply glu_ctx_extend; [exact Hg1 | exact HAW | eapply sp_eval_wk; exact Ea | exact HgluA | exact HElA2w]).
  assert (HEqσ : {{ Δ ⊢ (Eq A M1 M2)[σ] ≈ (Eq A[Wk∘Wk] #1 #0)[σ,,M1[σ],,M2[σ]] : Type@i }}).
  { eapply sp_eq_trans; [eapply wf_exp_eq_eq_sub; eauto | eapply sp_eq_sym; exact TE]. }
  pose proof (sp_glu_rel_typ_wk Γ A A i HA HgA) as HgAW.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls' HgAW) as Hls2.
  pose proof (sp_glu_rel_E0 _ _ _ HA HgA) as HgE0.
  pose proof (glu_ctx_valid_extend _ _ _ _ Hls2 HgE0) as Hls3.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgE0 Hls2 Hg2) as (e & PE & ElE & Ee & HgluE & HPE).
  pose proof (eval_exp_det _ _ _ _ Ee (sp_eval_E0 _ _ _ m1 m2 Ea)); subst e.
  assert (HElNE : ElE Δ {{{ N[σ] }}} {{{ (Eq A[Wk∘Wk] #1 #0)[σ,,M1[σ],,M2[σ]] }}} n).
  { eapply sp_exp_same; [exact HgluN | exact HgluE | exact HElN0 |].
    eapply glu_univ_elem_typ_resp_eq; [exact HgluE | exact HPE |].
    eapply exp_eq_refl, exp_sub_typ; [exact Hσ2 | exact HE0]. }
  assert (Hg3 : glu_ctx {{{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}} (i :: i :: i :: ls) Δ {{{ σ,,M1[σ],,M2[σ],,N[σ] }}}
                  (extend_env (extend_env (extend_env ρ m1) m2) n))
    by (eapply glu_ctx_extend; [exact Hg2 | exact HE0 | eapply sp_eval_E0; exact Ea | exact HgluE | exact HElNE]).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ HgB Hls3 Hg3) as (tB & PB & ElB & EtB & HgluB & HPB).
  assert (Hθ : {{ Γ ⊢s Id,,M1,,M2,,N : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}) by (eapply sp_eqctx_id_typ; eauto).
  assert (HTσ : {{ Δ ⊢ B[Id,,M1,,M2,,N][σ] ≈ B[σ,,M1[σ],,M2[σ],,N[σ]] : Type@j }}).
  { eapply sp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto |].
    eapply sp_typ_sub_eq; [eapply (sp_eqctx_compose Γ Δ σ A M1 M2 N i); eauto | exact HB]. }
  assert (HPBT : PB Δ {{{ B[Id,,M1,,M2,,N][σ] }}})
    by (eapply glu_univ_elem_typ_resp_eq; [exact HgluB | exact HPB | eapply sp_eq_sym; exact HTσ]).
  assert (HEsub : {{ Δ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ]
          ≈ eqrec N[σ] as Eq A[σ] M1[σ] M2[σ] return B[q (q (q σ))] | refl -> BR[q σ] end
         : B[σ,,M1[σ],,M2[σ],,N[σ]] }}) by (eapply wf_exp_eq_eqrec_sub; eauto).
  edestruct presup_exp_eq as (_ & _ & HEσt & _); [exact HEsub |].
  enough (Hr : exists r, eval_eqrec a B BR m1 m2 n ρ r /\
            ElB Δ {{{ eqrec N as Eq A M1 M2 return B | refl -> BR end[σ] }}} {{{ B[σ,,M1[σ],,M2[σ],,N[σ]] }}} r).
  { destruct Hr as (r & Hr & HElr).
    exists tB, r, PB, ElB. sp_conj.
    - eapply sp_eval_ext3; eauto.
    - econstructor; eauto.
    - exact HgluB.
    - eapply sp_exp_same; [exact HgluB | exact HgluB | exact HElr | exact HPBT]. }
  destruct Hcases as [(n' & N' & -> & HNrefl & HIElN' & HM1N & HM2N) | (c & v & -> & Hv & HNe)].
  - (* refl *)
    assert (HElAN' : ElA Δ N' {{{ A[σ] }}} n') by (eapply sp_exp_same; [exact HgI | exact HgluA | exact HIElN' | exact HPA]).
    assert (HgBRc : glu_ctx (A :: Γ) (i :: ls) Δ {{{ σ,,N' }}} (extend_env ρ n'))
      by (eapply glu_ctx_extend; [exact Hg | exact HA | exact Ea | exact HgluA | exact HElAN']).
    destruct (HgBR' _ _ _ HgBRc) as (tBR & br & PBR & ElBR & EtBR & Ebr & HgluBR & HElBR).
    pose proof (sp_eval_BRT_inv _ _ _ _ EtBR) as EtBR'. simpl in EtBR'.
    (* PER facts *)
    destruct (sp_per_eq_inv _ _ _ _ _ _ _ _ HpR) as (Ra0 & HRa0 & _ & _ & HRiff).
    apply HRiff in HRn. inversion HRn as [? ? Hm1n Hm2n Hnn |]; subst.
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HRa0 HRA) as HRaA.
    assert (Hm1n' : RA n' m1) by (eapply per_elem_sym; [exact HRA | apply HRaA; exact Hm1n]).
    assert (Hm2n' : RA n' m2) by (eapply per_elem_sym; [exact HRA | apply HRaA; exact Hm2n]).
    assert (Hnn' : RA n' n') by (apply HRaA; exact Hnn).
    pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hρ Ea Ea HRA Hm1n') as Hc1.
    pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hc1 (sp_eval_wk _ _ _ n' Ea) (sp_eval_wk _ _ _ m1 Ea) HRA Hm2n') as Hc2.
    destruct (valid_exp_eq_typ_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HE0) _ _ Hc2) as (tq & tq' & RE & Etq & Etq' & HRE).
    pose proof (eval_exp_det _ _ _ _ Etq (sp_eval_E0 _ _ _ n' n' Ea)).
    pose proof (eval_exp_det _ _ _ _ Etq' (sp_eval_E0 _ _ _ m1 m2 Ea)). subst tq tq'.
    assert (HREr : RE (d_refl n') (d_refl n')).
    { destruct (sp_per_eq_inv _ _ _ _ _ _ _ _ HRE) as (RaE & HRaE & _ & _ & HREiff).
      apply HREiff. pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HRaE HRA) as HEA.
      constructor; apply HEA; exact Hnn'. }
    pose proof (ctx_rel_extend _ _ _ _ _ _ _ _ _ _ Hc2 (sp_eval_E0 _ _ _ n' n' Ea) (sp_eval_E0 _ _ _ m1 m2 Ea) HRE HREr) as Hc3.
    destruct (valid_exp_eq_typ_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HB) _ _ Hc3) as (tb1 & tb2 & RB & Etb1 & Etb2 & HRB).
    pose proof (eval_exp_det _ _ _ _ Etb1 EtBR'). pose proof (eval_exp_det _ _ _ _ Etb2 EtB). subst tb1 tb2.
    (* syntactic facts *)
    pose proof (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ HgluA HElAN') as (HN'σ & _).
    pose proof (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ HgI HIElN') as (HN'A' & _).
    destruct (presup_exp _ _ _ HBR) as (_ & kT & HBRT).
    assert (HElBR1 : ElBR Δ {{{ BR[q σ][Id,,N'] }}} {{{ (B[Id,,#0,,refl A[Wk] #0])[σ,,N'] }}} br).
    { eapply glu_univ_elem_exp_resp_eq; [exact HgluBR | exact HElBR |].
      eapply sp_eq_sym. eapply (sp_term_q_id Γ Δ σ N' A BR _ i kT); eauto. }
    assert (HElB1 : ElB Δ {{{ BR[q σ][Id,,N'] }}} {{{ B[σ,,M1[σ],,M2[σ],,N[σ]] }}} br)
      by (eapply glu_univ_elem_exp_conv; [exact HgluBR | exact HgluB | exact HRB | exact HElBR1 | exact HPB]).
    assert (HA'Aσ : {{ Δ ⊢ A' ≈ A[σ] : Type@(max kN i) }})
      by (eapply glu_univ_elem_typ_eq; [exact HgI | exact HgluA | exact HpI | exact HIP' | exact HPA]).
    assert (HEq2 : {{ Δ ⊢ Eq A' M1' M2' ≈ Eq A[σ] M1[σ] M2[σ] : Type@(max kN i) }}).
    { eapply sp_eq_trans; [eapply sp_eq_sym, exp_eq_lift; [exact Heq | lia] |].
      eapply exp_eq_lift; [eapply wf_exp_eq_eq_sub; eauto | lia]. }
    assert (HEqc : {{ Δ ⊢ Eq A' N' N' ≈ Eq A' M1' M2' : Type@kN }}).
    { eapply wf_exp_eq_eq_cong; [eapply exp_eq_refl; exact HA't | eapply sp_eq_sym; exact HM1N | eapply sp_eq_sym; exact HM2N]. }
    assert (HNr : {{ Δ ⊢ N[σ] ≈ refl A[σ] N' : Eq A[σ] M1[σ] M2[σ] }}).
    { eapply sp_conv_eq; [| exact HEq2]. eapply sp_eq_trans; [exact HNrefl |].
      eapply sp_conv_eq; [| exact HEqc]. eapply wf_exp_eq_refl_cong; [exact HA'Aσ | eapply exp_eq_refl; exact HN'A']. }
    assert (HM1r : {{ Δ ⊢ M1[σ] ≈ N' : A[σ] }}).
    { eapply sp_eq_trans; [eapply sp_glued_eq; [exact HgluA | exact HElA1 | exact HgI | exact HIEl1 | exact HA'Aσ] |].
      eapply sp_conv_eq; [exact HM1N | exact HA'Aσ]. }
    assert (HM2r : {{ Δ ⊢ M2[σ] ≈ N' : A[σ] }}).
    { eapply sp_eq_trans; [eapply sp_glued_eq; [exact HgluA | exact HElA2 | exact HgI | exact HIEl2 | exact HA'Aσ] |].
      eapply sp_conv_eq; [exact HM2N | exact HA'Aσ]. }
    exists br. split; [econstructor; exact Ebr |].
    eapply glu_univ_elem_exp_resp_eq; [exact HgluB | exact HElB1 |].
    eapply sp_eq_sym. eapply sp_eq_trans; [exact HEsub |].
    eapply sp_eqrec_beta_gen; [exact HEσt | exact HNr | exact HM1r | exact HM2r].
  - (* neutral *)
    destruct (sp_per_eq_inv _ _ _ _ _ _ _ _ HpR) as (Ra0 & HRa0 & Hm1m1 & Hm2m2 & _).
    pose proof (per_univ_elem_left_det _ _ _ _ _ _ _ HRa0 HRA) as HRaA.
    edestruct presup_exp_eq as (_ & HL & _ & _); [exact HEsub |].
    exists (d_neut tB (d_eqrec ρ a B BR m1 m2 v)). split; [econstructor; exact EtB |].
    eapply glu_univ_elem_exp_reflect; [exact HgluB | exact HPB | exact HL | |].
    + eapply sp_eqrec_neut_per_bot; [exact Hg | exact HA | exact HB | exact HBR | exact Ea | exact HRA
                                    | apply HRaA; exact Hm1m1 | apply HRaA; exact Hm2m2 | exact Hv].
    + intros Δ' τ V Hwk HV.
      eapply sp_eqrec_neut_eq; [exact Hg | exact Hls | exact HA | exact HgA | exact HM1 | exact HM2 | exact HB | exact HgB
                               | exact HBR | exact HgBR | exact HN | exact Ea | exact HgluA | exact HPA
                               | exact HElA1 | exact HElA2 | exact Heq | exact HNe | exact Hwk | exact HV].
Qed.


End SoundPi.
Export SoundPi.

(* ===== Sound.v ===== *)

Module Sound.

(** * Syntactic substitution helpers *)

Lemma snd_presup_eq_l : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M : A }}.
Proof. intros. apply presup_exp_eq in H. intuition. Qed.
Lemma snd_presup_eq_r : forall Γ M M' A, {{ Γ ⊢ M ≈ M' : A }} -> {{ Γ ⊢ M' : A }}.
Proof. intros. apply presup_exp_eq in H. intuition. Qed.
Lemma snd_presup_ctx : forall Γ M A, {{ Γ ⊢ M : A }} -> {{ ⊢ Γ }}.
Proof. intros. apply presup_exp in H. intuition. Qed.
Lemma snd_presup_sub_l : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Γ }}.
Proof. intros. apply presup_sub in H. intuition. Qed.
Lemma snd_presup_sub_r : forall Γ σ Δ, {{ Γ ⊢s σ : Δ }} -> {{ ⊢ Δ }}.
Proof. intros. apply presup_sub in H. intuition. Qed.
Lemma snd_presup_sub_eq_l : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ : Δ }}.
Proof. intros. apply presup_sub_eq in H. intuition. Qed.
Lemma snd_presup_sub_eq_r : forall Γ σ σ' Δ, {{ Γ ⊢s σ ≈ σ' : Δ }} -> {{ Γ ⊢s σ' : Δ }}.
Proof. intros. apply presup_sub_eq in H. intuition. Qed.

Lemma snd_ext_ctx : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, A }}.
Proof. intros. econstructor; eauto using snd_presup_ctx. Qed.

Lemma snd_wk : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢s Wk : Γ }}.
Proof. intros. econstructor; eauto using snd_ext_ctx. Qed.

Lemma snd_typ_sub : forall Γ σ Δ A i, {{ Γ ⊢s σ : Δ }} -> {{ Δ ⊢ A : Type@i }} -> {{ Γ ⊢ A[σ] : Type@i }}.
Proof. intros. eapply exp_sub_typ; eauto. Qed.

Lemma snd_typ_compose : forall Γ τ Γ' σ Γ'' A i, {{ Γ ⊢s τ : Γ' }} -> {{ Γ' ⊢s σ : Γ'' }} -> {{ Γ'' ⊢ A : Type@i }} ->
    {{ Γ ⊢ A[σ][τ] ≈ A[σ∘τ] : Type@i }}.
Proof. intros. eapply exp_eq_sub_compose_typ; eauto. Qed.

Lemma snd_teq_sub : forall Γ τ Δ A A' i, {{ Γ ⊢s τ : Δ }} -> {{ Δ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A[τ] ≈ A'[τ] : Type@i }}.
Proof. intros. eapply exp_eq_sub_typ; eauto using sub_eq_refl. Qed.

Lemma snd_q_typ : forall Δ σ Γ B B1 k k1, {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} ->
    {{ Δ ⊢ B1 ≈ B[σ] : Type@k1 }} -> {{ Δ, B1 ⊢s q σ : Γ, B }}.
Proof.
  intros * Hσ HB HB1.
  pose proof (snd_presup_eq_l _ _ _ _ HB1) as HB1'.
  pose proof (snd_wk _ _ _ HB1') as HW.
  unfold Syntax.q. econstructor; eauto.
  - econstructor; eauto.
  - eapply exp_conv; [eapply sb_var0; eauto using snd_ext_ctx|].
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
    eapply snd_typ_compose; eauto.
Qed.

Lemma snd_q_ext : forall Δ σ Γ B B1 k k1 Δ' δ R,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ B1 ≈ B[σ] : Type@k1 }} ->
    {{ Δ' ⊢s δ : Δ }} -> {{ Δ' ⊢ R : B1[δ] }} ->
    {{ Δ' ⊢s (q σ)∘(δ,,R) ≈ (σ∘δ),,R : Γ, B }}.
Proof.
  intros * Hσ HB HB1 Hδ HR.
  pose proof (snd_presup_eq_l _ _ _ _ HB1) as HB1'.
  pose proof (snd_wk _ _ _ HB1') as HW.
  assert (HδR : {{ Δ' ⊢s δ,,R : Δ, B1 }}) by (econstructor; eauto).
  assert (H0 : {{ Δ, B1 ⊢ #0 : B[σ∘Wk] }}).
  { eapply exp_conv; [eapply sb_var0; eauto using snd_ext_ctx|].
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
    eapply snd_typ_compose; eauto. }
  assert (HσW : {{ Δ, B1 ⊢s σ∘Wk : Γ }}) by (econstructor; eauto).
  assert (Hpe : {{ Δ' ⊢s (σ∘Wk)∘(δ,,R) ≈ σ∘δ : Γ }}).
  { eapply wf_sub_eq_trans; [eapply wf_sub_eq_compose_assoc; eauto|].
    eapply wf_sub_eq_compose_cong; [|eapply sub_eq_refl; eauto].
    eapply wf_sub_eq_p_extend; eauto. }
  unfold Syntax.q. eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
  eapply wf_sub_eq_extend_cong; eauto.
  eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub; eauto|].
  eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
  eapply sb_teq_trans; [eapply snd_typ_compose; eauto|].
  eapply sb_typ_sub_cong; eauto. eapply wf_sub_eq_sym; eauto.
Qed.



Lemma snd_q_id : forall Δ σ Γ B B1 k k1 N,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ B1 ≈ B[σ] : Type@k1 }} ->
    {{ Δ ⊢ N : B1 }} ->
    {{ Δ ⊢s (q σ)∘(Id,,N) ≈ σ,,N : Γ, B }}.
Proof.
  intros * Hσ HB HB1 HN.
  pose proof (snd_presup_eq_l _ _ _ _ HB1) as HB1'.
  assert (HId : {{ Δ ⊢s Id : Δ }}) by (econstructor; eauto using snd_presup_ctx).
  eapply wf_sub_eq_trans; [eapply snd_q_ext; eauto|].
  - eapply exp_conv; eauto. eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto.
  - eapply wf_sub_eq_extend_cong; eauto.
    + eapply wf_sub_eq_id_compose_left; eauto.
    + eapply exp_eq_refl. eapply exp_conv; eauto.
      eapply sb_teq_trans; [eauto|]. eapply sb_typ_sub_cong; eauto.
      eapply wf_sub_eq_sym. eapply wf_sub_eq_id_compose_left; eauto.
Qed.

(** * Simple cases of the fundamental theorem *)

Lemma glu_rel_ctx_sub_empty : glu_rel_ctx_sub nil nil.
Proof. intros ls Hv. exists nil. split; [reflexivity|]. intros; auto. Qed.

Lemma glu_rel_ctx_sub_extend : forall Γ Δ i A A',
    {{ ⊢ Γ ⊆ Δ }} -> glu_rel_ctx_sub Γ Δ ->
    {{ Γ ⊢ A : Type@i }} -> {{ Δ ⊢ A' : Type@i }} -> glu_rel_exp Δ A' {{{ Type@i }}} ->
    {{ Γ ⊢ A ⊆ A' }} ->
    glu_rel_ctx_sub (A :: Γ) (A' :: Δ).
Proof.
  intros * HΓΔ IH HA HA' IHA' Hsub [|i0 ls] Hv; [contradiction|].
  destruct Hv as [Hv _].
  destruct (IH _ Hv) as (ls'&Hv'&Hmap).
  exists (i :: ls'). split; [eapply glu_ctx_valid_extend; eauto|].
  intros Δ0 σ ρ (Hσ&Hk&Hg&a&P&El&Hev&Hglu&HEl).
  assert (Hsub' : {{ ⊢ Γ, A ⊆ Δ, A' }}) by (eapply wf_ctx_sub_extend; [exact HΓΔ|exact HA|exact HA'|exact Hsub]).
  pose proof (Hmap _ _ _ Hg) as Hg'.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA' Hv' Hg') as (a'&P'&El'&Hev'&Hglu'&HP').
  destruct (completeness_fundamental_subtyp _ _ _ Hsub) as [_ Hsem].
  destruct (Hsem _ _ (glu_ctx_ctx_rel _ _ _ _ _ Hg)) as (l&a1&a1'&Hev1&Hev1'&Hps).
  pose proof (eval_exp_det _ _ _ _ Hev1 Hev); pose proof (eval_exp_det _ _ _ _ Hev1' Hev'); subst.
  simpl. refine (conj _ (conj HA' (conj Hg' _))).
  - destruct (presup_ctx_sub _ _ Hsub'). eapply wf_sub_subtyp; eauto.
  - exists a', P', El'. repeat split; auto.
    exact (glu_univ_elem_exp_subtyp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu Hglu' Hps HEl HP').
Qed.

Lemma glu_rel_exp_typ : forall Γ i, {{ ⊢ Γ }} -> glu_rel_exp Γ {{{ Type@i }}} {{{ Type@(S i) }}}.
Proof.
  intros. apply glu_rel_exp_typ_intro. intros ls Hv Δ σ ρ Hg.
  exists (d_univ i), (univ_glu_typ_pred i (S i)), (univ_glu_exp_pred i (S i) (glu_UG (S i))).
  repeat split; [econstructor|apply sb_glu_univ|].
  unfold univ_glu_typ_pred. econstructor. eapply glu_ctx_wf; eauto.
Qed.

Lemma glu_rel_exp_nat : forall Γ, {{ ⊢ Γ }} -> glu_rel_exp Γ {{{ ℕ }}} {{{ Type@0 }}}.
Proof.
  intros. apply glu_rel_exp_typ_intro. intros ls Hv Δ σ ρ Hg.
  exists d_nat, (nat_glu_typ_pred 0), (nat_glu_exp_pred 0).
  repeat split; [econstructor|apply sb_glu_nat|].
  unfold nat_glu_typ_pred. econstructor. eapply glu_ctx_wf; eauto.
Qed.

Lemma glu_rel_exp_zero : forall Γ, {{ ⊢ Γ }} -> glu_rel_exp Γ {{{ zero }}} {{{ ℕ }}}.
Proof.
  intros * HΓ ls Hv. exists 0. intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg).
  exists d_nat, d_zero, (nat_glu_typ_pred 0), (nat_glu_exp_pred 0).
  repeat split; [econstructor|econstructor|apply sb_glu_nat| |].
  - econstructor; eauto.
  - constructor. econstructor; eauto.
Qed.

Lemma snd_glu_nat_inv : forall i a P El Γ M A m, glu_univ_elem i a P El -> eval_exp {{{ ℕ }}} empty_env a ->
    El Γ M A m -> glu_nat Γ M m.
Proof.
  intros * Hglu Hev HEl. inversion Hev; subst.
  apply sb_glu_nat_inv in Hglu as [_ HEl'].
  apply HEl' in HEl as [_ ?]; auto.
Qed.

Lemma snd_glu_nat_typ : forall Γ M m, glu_nat Γ M m -> {{ Γ ⊢ M : ℕ }}.
Proof. induction 1; eauto using snd_presup_eq_l. Qed.

Lemma glu_rel_exp_succ : forall Γ M, {{ Γ ⊢ M : ℕ }} -> glu_rel_exp Γ M {{{ ℕ }}} ->
    glu_rel_exp Γ {{{ succ M }}} {{{ ℕ }}}.
Proof.
  intros * HM IH ls Hv. destruct (IH _ Hv) as [k Hk]. exists 0. intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg).
  destruct (Hk _ _ _ Hg) as (a&m&P&El&Hev&HevM&Hglu&HEl).
  assert (glu_nat Δ {{{ M[σ] }}} m) by (eapply snd_glu_nat_inv; eauto; inversion Hev; subst; econstructor).
  exists d_nat, (d_succ m), (nat_glu_typ_pred 0), (nat_glu_exp_pred 0).
  repeat split; [econstructor|econstructor; eauto|apply sb_glu_nat| |].
  - econstructor; eauto.
  - econstructor; eauto. econstructor; eauto.
Qed.

Lemma glu_rel_exp_vlookup : forall Γ x A, {{ ⊢ Γ }} -> {{ #x : A ∈ Γ }} -> glu_rel_exp Γ {{{ #x }}} A.
Proof.
  intros * HΓ Hx ls Hv. exists (nth x ls 0). intros Δ σ ρ Hg.
  destruct (glu_ctx_lookup _ _ _ _ _ _ _ Hg Hx) as (a&P&El&?&?&?).
  exists a, (ρ x), P, El. repeat split; auto. econstructor.
Qed.

Lemma glu_rel_exp_sub : forall Γ Δ0 τ A M,
    {{ Γ ⊢s τ : Δ0 }} -> glu_rel_sub Γ τ Δ0 ->
    {{ Δ0 ⊢ M : A }} -> glu_rel_exp Δ0 M A ->
    glu_rel_exp Γ {{{ M[τ] }}} {{{ A[τ] }}}.
Proof.
  intros * Hτ IHτ HM IHM ls Hv.
  destruct (IHτ _ Hv) as (ls'&Hv'&Hmap).
  destruct (IHM _ Hv') as [i Hi].
  destruct (presup_exp _ _ _ HM) as [_ [k Hk]].
  exists (max i k). intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  destruct (Hmap _ _ _ Hg) as (ρ'&Hevτ&Hg').
  destruct (Hi _ _ _ Hg') as (a&m&P&El&HevA&HevM&Hglu&HEl).
  assert (E1 : {{ Δ ⊢ A[τ∘σ] ≈ A[τ][σ] : Type@k }})
    by (eapply wf_exp_eq_sym; eapply snd_typ_compose; eauto).
  assert (E2 : {{ Δ ⊢ M[τ∘σ] ≈ M[τ][σ] : A[τ][σ] }})
    by (eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; eauto|eauto]).
  destruct (sb_glu_exp_change _ _ _ _ _ _ _ _ _ _ _ Hglu HEl E2 E1) as (P'&El'&?&?).
  exists a, m, P', El'. repeat split; auto; econstructor; eauto.
Qed.

Lemma glu_rel_exp_subtyp : forall Γ A M i A',
    glu_rel_exp Γ M A -> glu_rel_exp Γ A' {{{ Type@i }}} -> {{ Γ ⊢ A ⊆ A' }} ->
    glu_rel_exp Γ M A'.
Proof.
  intros * IHM IHA' Hsub ls Hv.
  destruct (IHM _ Hv) as [k Hk]. exists i. intros Δ σ ρ Hg.
  destruct (Hk _ _ _ Hg) as (a&m&P&El&HevA&HevM&Hglu&HEl).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA' Hv Hg) as (a'&P'&El'&Hev'&Hglu'&HP').
  destruct (completeness_fundamental_subtyp _ _ _ Hsub) as [_ Hsem].
  destruct (Hsem _ _ (glu_ctx_ctx_rel _ _ _ _ _ Hg)) as (l&a1&a1'&Hev1&Hev1'&Hps).
  pose proof (eval_exp_det _ _ _ _ Hev1 HevA); pose proof (eval_exp_det _ _ _ _ Hev1' Hev'); subst.
  exists a', m, P', El'. repeat split; auto.
  exact (glu_univ_elem_exp_subtyp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu Hglu' Hps HEl HP').
Qed.

Lemma glu_rel_sub_id : forall Γ, {{ ⊢ Γ }} -> glu_rel_sub Γ {{{ Id }}} Γ.
Proof.
  intros * HΓ ls Hv. exists ls. split; auto. intros Δ σ ρ Hg. exists ρ. split; [econstructor|].
  eapply glu_ctx_resp_eq; eauto. eapply wf_sub_eq_sym.
  eapply wf_sub_eq_id_compose_right. eapply glu_ctx_wf; eauto.
Qed.

Lemma glu_rel_sub_weaken : forall Γ A, glu_rel_sub (A :: Γ) {{{ Wk }}} Γ.
Proof.
  intros * [|i ls] Hv; [contradiction|]. destruct Hv as [Hv _].
  exists ls. split; auto.
  intros Δ σ ρ Hg. exists (drop_env ρ). split; [econstructor|].
  destruct Hg as (_&_&?&_); auto.
Qed.

Lemma glu_rel_sub_compose : forall Γ1 Γ2 Γ3 σ1 σ2,
    {{ Γ1 ⊢s σ2 : Γ2 }} -> glu_rel_sub Γ1 σ2 Γ2 ->
    {{ Γ2 ⊢s σ1 : Γ3 }} -> glu_rel_sub Γ2 σ1 Γ3 ->
    glu_rel_sub Γ1 {{{ σ1∘σ2 }}} Γ3.
Proof.
  intros * H2 IH2 H1 IH1 ls Hv.
  destruct (IH2 _ Hv) as (ls2&Hv2&Hm2).
  destruct (IH1 _ Hv2) as (ls3&Hv3&Hm3).
  exists ls3. split; auto. intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  destruct (Hm2 _ _ _ Hg) as (ρ2&?&Hg2).
  destruct (Hm3 _ _ _ Hg2) as (ρ3&?&Hg3).
  exists ρ3. split; [econstructor; eauto|].
  eapply glu_ctx_resp_eq; eauto.
  eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; eauto.
Qed.

Lemma glu_rel_sub_extend : forall Γ Δ0 τ i A M,
    {{ Γ ⊢s τ : Δ0 }} -> glu_rel_sub Γ τ Δ0 ->
    {{ Δ0 ⊢ A : Type@i }} -> glu_rel_exp Δ0 A {{{ Type@i }}} ->
    {{ Γ ⊢ M : A[τ] }} -> glu_rel_exp Γ M {{{ A[τ] }}} ->
    glu_rel_sub Γ {{{ τ,,M }}} (A :: Δ0).
Proof.
  intros * Hτ IHτ HA IHA HM IHM ls Hv.
  destruct (IHτ _ Hv) as (ls'&Hv'&Hmap).
  destruct (IHM _ Hv) as [k Hk].
  pose proof (glu_ctx_valid_extend _ _ _ _ Hv' IHA) as HvA.
  exists (i :: ls'). split; auto.
  intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  destruct (Hmap _ _ _ Hg) as (ρ'&Hevτ&Hg').
  destruct (Hk _ _ _ Hg) as (a&m&P&El&HevA&HevM&Hglu&HEl).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA Hv' Hg') as (a'&P'&El'&Hev'&Hglu'&HP').
  assert (a = a').
  { inversion HevA; subst.
    match goal with H : eval_sub τ ρ _ |- _ => pose proof (eval_sub_det _ _ _ _ H Hevτ); subst end.
    eapply eval_exp_det; eauto. }
  subst a'.
  assert (E1 : {{ Δ ⊢ A[τ][σ] ≈ A[τ∘σ] : Type@i }}) by (eapply snd_typ_compose; eauto).
  assert (HP'' : P' Δ {{{ A[τ][σ] }}}).
  { eapply glu_univ_elem_typ_resp_eq; eauto. eapply wf_exp_eq_sym; eauto. }
  destruct (glu_univ_elem_per _ _ _ _ Hglu) as [R HR].
  pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu Hglu' HR HEl HP'') as HEl'.
  assert (E2 : {{ Δ ⊢ M[σ] ≈ M[σ] : A[τ∘σ] }})
    by (eapply exp_eq_refl; eapply exp_conv; [econstructor; eauto|eauto]).
  pose proof (sb_glu_exp_change_lvl _ _ _ _ _ _ _ _ _ _ Hglu' HEl' E2 E1) as HEl''.
  exists (extend_env ρ' m). split; [econstructor; eauto|].
  eapply glu_ctx_resp_eq; [eapply glu_ctx_extend; eauto|].
  eapply wf_sub_eq_sym. eapply wf_sub_eq_extend_compose; eauto.
Qed.

Lemma glu_rel_sub_subtyp : forall Γ Δ0 Δ0' τ,
    glu_rel_sub Γ τ Δ0 -> glu_rel_ctx_sub Δ0 Δ0' -> glu_rel_sub Γ τ Δ0'.
Proof.
  intros * IHτ IHs ls Hv.
  destruct (IHτ _ Hv) as (ls'&Hv'&Hmap).
  destruct (IHs _ Hv') as (ls''&Hv''&Hmap').
  exists ls''. split; auto. intros Δ σ ρ Hg.
  destruct (Hmap _ _ _ Hg) as (ρ'&?&?). eauto.
Qed.

(** * Helpers for the natrec case *)

Lemma snd_lookup_lt : forall Γ x A, {{ #x : A ∈ Γ }} -> x < length Γ.
Proof. induction 1; simpl; lia. Qed.

Lemma snd_var_readback : forall Δ0 x B Δ τ V, weakening Δ Δ0 τ -> {{ #x : B ∈ Δ0 }} ->
    read_ne (length Δ) (d_var (length Δ0 - x - 1)) V -> {{ Δ ⊢ #x[τ] ≈ V : B[τ] }}.
Proof.
  intros * Hwk Hx HV.
  pose proof (snd_lookup_lt _ _ _ Hx). pose proof (weakening_length _ _ _ Hwk).
  inversion HV; subst. simpl.
  replace (length Δ - (length Δ0 - x - 1) - 1) with (length Δ - length Δ0 + x) by lia.
  eapply weakening_var; eauto.
Qed.

Lemma snd_per_nat_univ : per_univ_elem 0 d_nat d_nat per_nat.
Proof. unfold per_univ_elem. constructor. intros ? ?; reflexivity. Qed.

Lemma snd_glu_ctx_nat : forall Γ ls Δ σ ρ N c, glu_ctx Γ ls Δ σ ρ -> glu_nat Δ N c ->
    glu_ctx (a_nat :: Γ) (0 :: ls) Δ {{{ σ,,N }}} (extend_env ρ c).
Proof.
  intros * Hg Hn.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  eapply glu_ctx_extend with (i := 0); eauto using sb_glu_nat.
  - econstructor. eapply snd_presup_sub_r; eauto.
  - econstructor.
  - split; auto. econstructor; eauto.
Qed.

Lemma snd_glu_nat_var : forall Δ x B, {{ ⊢ Δ }} -> {{ #x : B ∈ Δ }} -> {{ Δ ⊢ B ≈ ℕ : Type@0 }} ->
    glu_nat Δ {{{ #x }}} (d_neut d_nat (d_var (length Δ - x - 1))).
Proof.
  intros * HΔ Hx HB.
  econstructor.
  - eapply exp_conv; [econstructor; eauto|eauto].
  - apply per_bot_var.
  - intros * Hwk HV.
    pose proof (weakening_wf _ _ _ Hwk).
    eapply exp_eq_conv; [eapply snd_var_readback; eauto|].
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|]. econstructor; eauto.
Qed.

Lemma snd_eval_idext : forall A N ρ b, eval_exp {{{ A[Id,,N] }}} ρ b ->
    exists n, eval_exp N ρ n /\ eval_exp A (extend_env ρ n) b.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub a_id _ _ |- _ => inversion H; subst end.
  eauto.
Qed.

Lemma snd_eval_wkwk_succ : forall A ρ c d t,
    eval_exp {{{ A[Wk∘Wk,,succ #1] }}} (extend_env (extend_env ρ c) d) t ->
    eval_exp A (extend_env ρ (d_succ c)) t.
Proof.
  intros * H. inversion H; subst.
  match goal with H : eval_sub _ _ _ |- _ => inversion H; subst end.
  match goal with H : eval_sub (a_compose _ _) _ _ |- _ => inversion H; subst end.
  repeat match goal with H : eval_sub a_weaken _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : eval_exp (a_succ _) _ _ |- _ => inversion H; subst end.
  match goal with H : eval_exp (a_var _) _ _ |- _ => inversion H; subst end.
  assumption.
Qed.



Lemma snd_readback_id : forall i a P El Δ M T m W,
    glu_univ_elem i a P El -> El Δ M T m -> read_nf (length Δ) (d_dom a m) W -> {{ Δ ⊢ M ≈ W : T }}.
Proof.
  intros * Hglu HEl HW.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu HEl) as (HM&_&_).
  destruct (presup_exp _ _ _ HM) as (HΔ&k&HT).
  pose proof (glu_univ_elem_exp_readback _ _ _ _ _ _ _ _ _ _ _ Hglu HEl (weakening_id _ HΔ) HW) as E.
  eapply exp_eq_conv; [|eapply exp_eq_sub_id_typ; eauto].
  eapply wf_exp_eq_trans; [|eauto]. eapply wf_exp_eq_sym.
  eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; eauto|].
  eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto.
Qed.

Lemma snd_typ_readback_id : forall i a P El Δ T W,
    glu_univ_elem i a P El -> P Δ T -> read_typ (length Δ) a W -> {{ Δ ⊢ T ≈ W : Type@i }}.
Proof.
  intros * Hglu HP HW.
  pose proof (glu_univ_elem_typ_escape _ _ _ _ _ _ Hglu HP) as HT.
  pose proof (snd_presup_ctx _ _ _ HT) as HΔ.
  pose proof (glu_univ_elem_typ_readback _ _ _ _ _ _ _ _ _ Hglu HP (weakening_id _ HΔ) HW) as E.
  eapply wf_exp_eq_trans; [|eauto]. eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto.
Qed.

Lemma snd_var0_reflect : forall i a P El Δ B T k,
    glu_univ_elem i a P El -> P (B :: Δ) T -> {{ Δ, B ⊢ B[Wk] ≈ T : Type@k }} ->
    El (B :: Δ) {{{ #0 }}} T (d_neut a (d_var (length Δ))).
Proof.
  intros * Hglu HP HBT.
  pose proof (snd_presup_ctx _ _ _ (snd_presup_eq_l _ _ _ _ HBT)) as HΔB.
  eapply glu_univ_elem_exp_reflect; eauto.
  - eapply exp_conv; eauto. eapply sb_var0; eauto.
  - apply per_bot_var.
  - intros * Hwk HV.
    pose proof (weakening_wf _ _ _ Hwk).
    replace (length Δ) with (length (B :: Δ) - 0 - 1) in HV by (simpl; lia).
    eapply exp_eq_conv; [eapply snd_var_readback; eauto; constructor|].
    eapply snd_teq_sub; eauto.
Qed.

Lemma snd_q_compose : forall Δ σ Γ B B1 k k1 Δ' τ B2 k2,
    {{ Δ ⊢s σ : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ B1 ≈ B[σ] : Type@k1 }} ->
    {{ Δ' ⊢s τ : Δ }} -> {{ Δ' ⊢ B2 ≈ B1[τ] : Type@k2 }} ->
    {{ Δ', B2 ⊢s (q σ)∘(q τ) ≈ q (σ∘τ) : Γ, B }}.
Proof.
  intros * Hσ HB HB1 Hτ HB2.
  pose proof (snd_presup_eq_l _ _ _ _ HB1) as HB1'.
  pose proof (snd_presup_eq_l _ _ _ _ HB2) as HB2'.
  pose proof (snd_wk _ _ _ HB2') as HW.
  assert (HτW : {{ Δ', B2 ⊢s τ∘Wk : Δ }}) by (econstructor; eauto).
  assert (H0 : {{ Δ', B2 ⊢ #0 : B1[τ∘Wk] }}).
  { eapply exp_conv; [eapply sb_var0; eauto using snd_ext_ctx|].
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
    eapply snd_typ_compose; eauto. }
  eapply wf_sub_eq_trans; [exact (snd_q_ext _ _ _ _ _ _ _ _ _ _ Hσ HB HB1 HτW H0)|].
  unfold Syntax.q. eapply wf_sub_eq_extend_cong; eauto.
  - eapply wf_sub_eq_sym. eapply wf_sub_eq_compose_assoc; eauto.
  - eapply exp_eq_refl. eapply exp_conv; eauto.
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
    eapply snd_typ_compose; eauto.
Qed.

Lemma snd_q_cong : forall Δ σ σ' Γ B B1 k k1,
    {{ Δ ⊢s σ ≈ σ' : Γ }} -> {{ Γ ⊢ B : Type@k }} -> {{ Δ ⊢ B1 ≈ B[σ] : Type@k1 }} ->
    {{ Δ, B1 ⊢s q σ ≈ q σ' : Γ, B }}.
Proof.
  intros * Hσ HB HB1.
  pose proof (snd_presup_sub_eq_l _ _ _ _ Hσ) as Hσl.
  pose proof (snd_presup_eq_l _ _ _ _ HB1) as HB1'.
  pose proof (snd_wk _ _ _ HB1') as HW.
  unfold Syntax.q. eapply wf_sub_eq_extend_cong; eauto.
  - eapply wf_sub_eq_compose_cong; eauto. eapply sub_eq_refl; eauto.
  - eapply exp_eq_refl. eapply exp_conv; [eapply sb_var0; eauto using snd_ext_ctx|].
    eapply sb_teq_trans; [eapply snd_teq_sub; eauto|].
    eapply snd_typ_compose; eauto.
Qed.

Lemma snd_idext_sub : forall Γ0 N B T k Δ σ, {{ Γ0 ⊢ N : B }} -> {{ Γ0, B ⊢ T : Type@k }} -> {{ Δ ⊢s σ : Γ0 }} ->
    {{ Δ ⊢ T[Id,,N][σ] ≈ T[σ,,N[σ]] : Type@k }}.
Proof.
  intros * HN HT Hσ.
  destruct (presup_exp _ _ _ HN) as (HΓ0&k'&HB).
  assert (HId : {{ Γ0 ⊢s Id : Γ0 }}) by (econstructor; eauto).
  assert (HN' : {{ Γ0 ⊢ N : B[Id] }}).
  { eapply exp_conv; eauto. eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto. }
  eapply wf_exp_eq_trans; [eapply snd_typ_compose; [exact Hσ|eapply sub_id_extend; exact HN|exact HT]|].
  eapply sb_typ_sub_cong; eauto.
  eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend_compose; eauto|].
  eapply wf_sub_eq_extend_cong; eauto.
  - eapply wf_sub_eq_id_compose_right; eauto.
  - eapply exp_eq_refl. eapply exp_conv; [econstructor; eauto|].
    eapply sb_teq_trans; [eapply snd_typ_compose; eauto|].
    eapply sb_typ_sub_cong; eauto. eapply wf_sub_eq_compose_cong; eauto using sub_eq_refl.
Qed.

Lemma snd_nat_sub_sym : forall Δ σ Γ, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ ℕ ≈ ℕ[σ] : Type@0 }}.
Proof. intros. eapply wf_exp_eq_sym. econstructor; eauto. Qed.

Lemma snd_nat_ctx : forall Δ, {{ ⊢ Δ }} -> {{ ⊢ Δ, ℕ }}.
Proof. intros. econstructor; eauto. econstructor; eauto. Qed.

Lemma snd_var1_nat : forall Δ B, {{ ⊢ Δ, ℕ, B }} -> {{ Δ, ℕ, B ⊢ #1 : ℕ }}.
Proof.
  intros * H.
  assert (HN : {{ ⊢ Δ, ℕ }}) by (apply wf_ctx_extend_inv in H; intuition).
  assert (HW2 : {{ Δ, ℕ, B ⊢s Wk : Δ, ℕ }}) by (econstructor; eauto).
  assert (HW1 : {{ Δ, ℕ ⊢s Wk : Δ }}) by (econstructor; eauto).
  eapply exp_conv; [econstructor; eauto; constructor; constructor|].
  eapply (sb_teq_trans _ _ _ _ 0 0); [eapply snd_teq_sub; [exact HW2|]; eapply wf_exp_eq_nat_sub; eauto|].
  eapply wf_exp_eq_nat_sub; eauto.
Qed.

Section natrec.
Context (Γ : ctx) (i : nat) (A MZ MS M : exp)
  (HA : {{ Γ, ℕ ⊢ A : Type@i }}) (IHA : glu_rel_exp {{{ Γ, ℕ }}} A {{{ Type@i }}})
  (HMZ : {{ Γ ⊢ MZ : A[Id,,zero] }}) (IHMZ : glu_rel_exp Γ MZ {{{ A[Id,,zero] }}})
  (HMS : {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }})
  (IHMS : glu_rel_exp {{{ Γ, ℕ, A }}} MS {{{ A[Wk∘Wk,,succ #1] }}})
  (HM : {{ Γ ⊢ M : ℕ }})
  (ls : list nat) (Hls : glu_ctx_valid Γ ls).

Definition snd_rec (σ : sub) (N : exp) : exp :=
  {{{ rec N return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end }}}.

Lemma snd_HΓ : {{ ⊢ Γ }}.
Proof. eauto using snd_presup_ctx. Qed.

Lemma snd_HvN : glu_ctx_valid (a_nat :: Γ) (0 :: ls).
Proof. eapply glu_ctx_valid_extend; eauto. apply glu_rel_exp_nat, snd_HΓ. Qed.

Lemma snd_HvA : glu_ctx_valid (A :: a_nat :: Γ) (i :: 0 :: ls).
Proof. eapply glu_ctx_valid_extend; eauto using snd_HvN. Qed.

Lemma snd_IHMZ : forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ -> exists j a m P El,
    eval_exp {{{ A[Id,,zero] }}} ρ a /\ eval_exp MZ ρ m /\ glu_univ_elem j a P El /\
    El Δ {{{ MZ[σ] }}} {{{ A[Id,,zero][σ] }}} m.
Proof. intros. destruct (IHMZ _ Hls) as [j Hj]. exists j. eauto. Qed.

Lemma snd_IHMS : forall Δ σ ρ, glu_ctx (A :: a_nat :: Γ) (i :: 0 :: ls) Δ σ ρ -> exists j a m P El,
    eval_exp {{{ A[Wk∘Wk,,succ #1] }}} ρ a /\ eval_exp MS ρ m /\ glu_univ_elem j a P El /\
    El Δ {{{ MS[σ] }}} {{{ A[Wk∘Wk,,succ #1][σ] }}} m.
Proof. intros. destruct (IHMS _ snd_HvA) as [j Hj]. exists j. eauto. Qed.

Lemma snd_qσ : forall Δ σ, {{ Δ ⊢s σ : Γ }} -> {{ Δ, ℕ ⊢s q σ : Γ, ℕ }}.
Proof.
  intros. eapply snd_q_typ; eauto using snd_nat_sub_sym. econstructor. apply snd_HΓ.
Qed.

Lemma snd_Aq : forall Δ σ, {{ Δ ⊢s σ : Γ }} -> {{ Δ, ℕ ⊢ A[q σ] : Type@i }}.
Proof. intros. eapply snd_typ_sub; eauto using snd_qσ. Qed.

Lemma snd_rec_facts : forall Δ σ, {{ Δ ⊢s σ : Γ }} ->
    {{ Δ ⊢ MZ[σ] : A[q σ][Id,,zero] }} /\ {{ Δ, ℕ, A[q σ] ⊢ MS[q (q σ)] : A[q σ][Wk∘Wk,,succ #1] }}.
Proof.
  intros * Hσ.
  assert (H : {{ Δ ⊢ rec M return A | zero -> MZ | succ -> MS end[σ] ≈
                rec M[σ] return A[q σ] | zero -> MZ[σ] | succ -> MS[q (q σ)] end : A[σ,,M[σ]] }})
    by (eapply wf_exp_eq_natrec_sub; eauto).
  apply snd_presup_eq_r, wf_natrec_inv in H as (?&?&?&?&?&?). auto.
Qed.

Lemma snd_idN : forall Δ N, {{ Δ ⊢ N : ℕ }} -> {{ Δ ⊢s Id,,N : Δ, ℕ }}.
Proof. intros. eapply sub_id_extend; eauto. Qed.

Lemma snd_rec_typ : forall Δ σ N, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} ->
    {{ Δ ⊢ ^(snd_rec σ N) : A[q σ][Id,,N] }}.
Proof.
  intros. destruct (snd_rec_facts _ _ H). unfold snd_rec. econstructor; eauto using snd_Aq.
Qed.

Lemma snd_rec_tyeq : forall Δ σ N, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} ->
    {{ Δ ⊢ A[q σ][Id,,N] ≈ A[σ,,N] : Type@i }}.
Proof.
  intros * Hσ HN.
  eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto using snd_idN, snd_qσ|].
  eapply sb_typ_sub_cong; eauto.
  eapply snd_q_id; eauto using snd_nat_sub_sym. econstructor. apply snd_HΓ.
Qed.

Lemma snd_rec_cong : forall Δ σ N N', {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ N' : ℕ }} ->
    {{ Δ ⊢ ^(snd_rec σ N) ≈ ^(snd_rec σ N') : A[q σ][Id,,N] }}.
Proof.
  intros. destruct (snd_rec_facts _ _ H). unfold snd_rec.
  eapply wf_exp_eq_natrec_cong; eauto using snd_Aq, exp_eq_refl.
Qed.

Lemma snd_A_glued : forall Δ σ ρ N c, glu_ctx Γ ls Δ σ ρ -> glu_nat Δ N c ->
    exists b P El, eval_exp A (extend_env ρ c) b /\ glu_univ_elem i b P El /\ P Δ {{{ A[σ,,N] }}}.
Proof.
  intros. eapply glu_rel_exp_typ_inv; [exact IHA|exact snd_HvN|]. eapply snd_glu_ctx_nat; eauto.
Qed.

Lemma snd_natrec_per_bot : forall ρ mz v, ctx_rel Γ ρ ρ -> eval_exp MZ ρ mz -> per_bot v v ->
    per_bot (d_natrec ρ A mz MS v) (d_natrec ρ A mz MS v).
Proof.
  intros * Hρ Hmz Hv s.
  assert (Hc0 : ctx_rel (a_nat :: Γ) (extend_env ρ (d_neut d_nat (d_var s))) (extend_env ρ (d_neut d_nat (d_var s)))).
  { eapply ctx_rel_extend; eauto using snd_per_nat_univ; [econstructor|econstructor|].
    constructor. apply per_bot_var. }
  pose proof (completeness_fundamental_exp _ _ _ HA) as VA.
  destruct (valid_exp_eq_typ_inv _ _ _ _ VA _ _ Hc0) as (b0&b0'&R0&Hb0&Hb0'&HR0).
  pose proof (eval_exp_det _ _ _ _ Hb0 Hb0'); subst b0'.
  destruct (per_univ_elem_realize _ _ _ _ HR0) as (Htyp&Hneu&_).
  destruct (Htyp (S s)) as (B'&HB'&_).
  pose proof (valid_exp_eq_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HMZ)) as VMZ.
  destruct (VMZ _ _ Hρ) as (k&az&az'&Rz&mz1&mz2&Haz&Haz'&HRz&Hmz1&Hmz2&Hmzz).
  pose proof (eval_exp_det _ _ _ _ Hmz1 Hmz); subst mz1.
  destruct (snd_eval_idext _ _ _ _ Haz) as (n0&Hn0&Haz0). inversion Hn0; subst.
  destruct (per_univ_elem_realize _ _ _ _ HRz) as (_&_&Htopz).
  destruct (Htopz _ _ Hmzz s) as (MZ'&HMZ'&_).
  assert (Hc1 : ctx_rel (A :: a_nat :: Γ)
                  (extend_env (extend_env ρ (d_neut d_nat (d_var s))) (d_neut b0 (d_var (S s))))
                  (extend_env (extend_env ρ (d_neut d_nat (d_var s))) (d_neut b0 (d_var (S s))))).
  { eapply ctx_rel_extend; eauto. apply Hneu. apply per_bot_var. }
  pose proof (valid_exp_eq_inv _ _ _ _ (completeness_fundamental_exp _ _ _ HMS)) as VMS.
  destruct (VMS _ _ Hc1) as (k'&bs&bs'&Rs&ms&ms'&Hbs&Hbs'&HRs&Hms&Hms'&Hmss).
  pose proof (eval_exp_det _ _ _ _ Hbs Hbs'); pose proof (eval_exp_det _ _ _ _ Hms Hms'); subst bs' ms'.
  destruct (per_univ_elem_realize _ _ _ _ HRs) as (_&_&Htops).
  destruct (Htops _ _ Hmss (S (S s))) as (MS'&HMS'&_).
  destruct (Hv s) as (Vv&HVv&_).
  eexists. split; econstructor; eauto using snd_eval_wkwk_succ.
Qed.

Lemma snd_natrec_readback : forall Δ σ ρ N v mz V,
    glu_ctx Γ ls Δ σ ρ -> {{ Δ ⊢ N : ℕ }} ->
    (forall Vv, read_ne (length Δ) v Vv -> {{ Δ ⊢ N ≈ Vv : ℕ }}) ->
    eval_exp MZ ρ mz ->
    read_ne (length Δ) (d_natrec ρ A mz MS v) V ->
    {{ Δ ⊢ ^(snd_rec σ N) ≈ V : A[σ,,N] }}.
Proof.
  intros * Hg HN HNv Hmz HV.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  pose proof (snd_presup_sub_l _ _ _ Hσ) as HΔ.
  pose proof (snd_nat_ctx _ HΔ) as HΔN.
  destruct (snd_rec_facts _ _ Hσ) as [TMZ TMS].
  pose proof (snd_Aq _ _ Hσ) as TA.
  inversion HV; subst. simpl.
  match goal with H : read_typ _ _ ?X |- _ => rename H into HB'; try rename X into B' end.
  match goal with H : eval_exp A (extend_env ρ (d_neut d_nat (d_var _))) _ |- _ => rename H into Hb end.
  match goal with H : eval_exp A (extend_env ρ d_zero) _ |- _ => rename H into Hbz end.
  match goal with H : eval_exp A (extend_env ρ (d_succ _)) _ |- _ => rename H into Hbs end.
  match goal with H : eval_exp MS _ _ |- _ => rename H into Hms end.
  match goal with H : read_nf (length Δ) _ ?X |- _ => rename H into HMZ'; rename X into MZ' end.
  match goal with H : read_nf (S (S _)) _ ?X |- _ => rename H into HMS'; rename X into MS' end.
  match goal with H : read_ne _ v ?X |- _ => rename H into HVv; rename X into Vv end.
  (* motive *)
  assert (Hn0 : glu_nat (a_nat :: Δ) {{{ #0 }}} (d_neut d_nat (d_var (length Δ)))).
  { replace (length Δ) with (length (a_nat :: Δ) - 0 - 1) by (simpl; lia).
    eapply snd_glu_nat_var; eauto; [constructor|]. econstructor. econstructor; eauto. }
  assert (Hg1 : glu_ctx (a_nat :: Γ) (0 :: ls) (a_nat :: Δ) {{{ q σ }}} (extend_env ρ (d_neut d_nat (d_var (length Δ))))).
  { unfold Syntax.q. eapply snd_glu_ctx_nat; eauto.
    eapply glu_ctx_mono; eauto using weakening_wk. }
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA snd_HvN Hg1) as (b1&P1&El1&Hb1&Hglu1&HP1).
  pose proof (eval_exp_det _ _ _ _ Hb1 Hb); subst b1.
  assert (EA : {{ Δ, ℕ ⊢ A[q σ] ≈ B' : Type@i }}) by (eapply snd_typ_readback_id; eauto).
  (* zero branch *)
  destruct (snd_IHMZ _ _ _ Hg) as (j0&az&mz1&P0&El0&Haz&Hmz1&Hglu0&HEl0).
  pose proof (eval_exp_det _ _ _ _ Hmz1 Hmz); subst mz1.
  destruct (snd_eval_idext _ _ _ _ Haz) as (n0&Hn0'&Haz0). inversion Hn0'; subst.
  pose proof (eval_exp_det _ _ _ _ Haz0 Hbz); subst az.
  assert (Hz : glu_nat Δ {{{ zero }}} d_zero) by (constructor; eapply exp_eq_refl; econstructor; eauto).
  destruct (snd_A_glued _ _ _ _ _ Hg Hz) as (bZ&PZ&ElZ&HbZ&HgluZ&HPZ).
  pose proof (eval_exp_det _ _ _ _ HbZ Hbz); subst bZ.
  assert (HzT : {{ Δ ⊢ zero : ℕ }}) by (econstructor; eauto).
  assert (HPZ' : PZ Δ {{{ A[q σ][Id,,zero] }}}).
  { eapply glu_univ_elem_typ_resp_eq; eauto. eapply wf_exp_eq_sym. eapply snd_rec_tyeq; eauto. }
  destruct (glu_univ_elem_per _ _ _ _ Hglu0) as [R0 HR0].
  pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu0 HgluZ HR0 HEl0 HPZ') as HElZ.
  assert (EMZ : {{ Δ ⊢ MZ[σ] ≈ MZ' : A[q σ][Id,,zero] }}) by (eapply snd_readback_id; eauto).
  (* succ branch *)
  set (Δ2 := {{{ Δ, ℕ, A[q σ] }}}).
  assert (HΔ2 : {{ ⊢ Δ2 }}) by (eapply snd_ext_ctx; eauto).
  assert (HWk2 : {{ Δ2 ⊢s Wk : Δ, ℕ }}) by (econstructor; eauto).
  assert (HWkN : {{ Δ, ℕ ⊢s Wk : Δ }}) by (econstructor; eauto).
  assert (Hv1 : El1 Δ2 {{{ #0 }}} {{{ A[q σ∘Wk] }}} (d_neut b (d_var (length (a_nat :: Δ))))).
  { eapply snd_var0_reflect; eauto.
    - eapply glu_univ_elem_typ_resp_eq; eauto.
      + eapply glu_univ_elem_typ_mono; eauto. eapply weakening_wk; eauto.
      + eapply snd_typ_compose; eauto using snd_qσ.
    - eapply snd_typ_compose; eauto using snd_qσ. }
  assert (Hg2 : glu_ctx (A :: a_nat :: Γ) (i :: 0 :: ls) Δ2 {{{ q (q σ) }}}
                  (extend_env (extend_env ρ (d_neut d_nat (d_var (length Δ)))) (d_neut b (d_var (S (length Δ)))))).
  { unfold Syntax.q at 1. eapply glu_ctx_extend; eauto.
    eapply glu_ctx_mono; eauto. eapply weakening_wk; eauto. }
  destruct (snd_IHMS _ _ _ Hg2) as (j2&t&ms1&P2&El2&Ht&Hms1&Hglu2&HEl2).
  pose proof (eval_exp_det _ _ _ _ Hms1 Hms); subst ms1.
  pose proof (snd_eval_wkwk_succ _ _ _ _ _ Ht) as Ht'.
  pose proof (eval_exp_det _ _ _ _ Ht' Hbs); subst t.
  assert (Hn1 : glu_nat Δ2 {{{ #1 }}} (d_neut d_nat (d_var (length Δ)))).
  { replace (length Δ) with (length Δ2 - 1 - 1) by (unfold Δ2; simpl; lia).
    eapply snd_glu_nat_var; eauto; [constructor; constructor|].
    eapply (sb_teq_trans _ _ _ _ 0 0); [eapply snd_teq_sub; [exact HWk2|]; eapply wf_exp_eq_nat_sub; eauto|].
    eapply wf_exp_eq_nat_sub; eauto. }
  assert (H1T : {{ Δ2 ⊢ #1 : ℕ }}) by (eapply snd_glu_nat_typ; eauto).
  assert (Hs1 : glu_nat Δ2 {{{ succ #1 }}} (d_succ (d_neut d_nat (d_var (length Δ))))).
  { econstructor; eauto. eapply exp_eq_refl. econstructor; eauto. }
  assert (HWW : weakening Δ2 Δ {{{ Wk∘Wk }}}).
  { eapply weakening_compose; eapply weakening_wk; eauto. }
  pose proof (glu_ctx_mono _ _ _ _ _ _ _ Hg HWW) as Hg3.
  destruct (snd_A_glued _ _ _ _ _ Hg3 Hs1) as (bS&PS&ElS&HbS&HgluS&HPS).
  pose proof (eval_exp_det _ _ _ _ HbS Hbs); subst bS.
  assert (HWWs : {{ Δ2 ⊢s Wk∘Wk : Δ }}) by (econstructor; eauto).
  assert (Hs1T : {{ Δ2 ⊢ succ #1 : ℕ[Wk∘Wk] }}).
  { eapply exp_conv; [econstructor; eauto|]. eapply snd_nat_sub_sym; eauto. }
  assert (Hδ : {{ Δ2 ⊢s Wk∘Wk,,succ #1 : Δ, ℕ }}) by (econstructor; eauto; econstructor; eauto).
  assert (HPS' : PS Δ2 {{{ A[q σ][Wk∘Wk,,succ #1] }}}).
  { eapply glu_univ_elem_typ_resp_eq; eauto.
    eapply wf_exp_eq_sym. eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto using snd_qσ|].
    eapply sb_typ_sub_cong; eauto.
    eapply snd_q_ext; eauto using snd_nat_sub_sym. econstructor. apply snd_HΓ. }
  destruct (glu_univ_elem_per _ _ _ _ Hglu2) as [R2 HR2].
  pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu2 HgluS HR2 HEl2 HPS') as HElS.
  assert (EMS : {{ Δ2 ⊢ MS[q (q σ)] ≈ MS' : A[q σ][Wk∘Wk,,succ #1] }}) by (eapply snd_readback_id; eauto).
  (* conclusion *)
  eapply exp_eq_conv; [|eapply snd_rec_tyeq; eauto].
  unfold snd_rec. eapply wf_exp_eq_natrec_cong; eauto.
Qed.

Lemma snd_g1 : forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
    glu_ctx (a_nat :: Γ) (0 :: ls) (a_nat :: Δ) {{{ q σ }}} (extend_env ρ (d_neut d_nat (d_var (length Δ)))).
Proof.
  intros * Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  pose proof (snd_presup_sub_l _ _ _ Hσ) as HΔ.
  pose proof (snd_nat_ctx _ HΔ) as HΔN.
  assert (Hn0 : glu_nat (a_nat :: Δ) {{{ #0 }}} (d_neut d_nat (d_var (length Δ)))).
  { replace (length Δ) with (length (a_nat :: Δ) - 0 - 1) by (simpl; lia).
    eapply snd_glu_nat_var; eauto; [constructor|]. econstructor. econstructor; eauto. }
  unfold Syntax.q. eapply snd_glu_ctx_nat; eauto.
  eapply glu_ctx_mono; eauto using weakening_wk.
Qed.

Lemma snd_g2 : forall Δ σ ρ b P1 El1, glu_ctx Γ ls Δ σ ρ ->
    eval_exp A (extend_env ρ (d_neut d_nat (d_var (length Δ)))) b -> glu_univ_elem i b P1 El1 ->
    P1 (a_nat :: Δ) {{{ A[q σ] }}} ->
    glu_ctx (A :: a_nat :: Γ) (i :: 0 :: ls) {{{ Δ, ℕ, A[q σ] }}} {{{ q (q σ) }}}
      (extend_env (extend_env ρ (d_neut d_nat (d_var (length Δ)))) (d_neut b (d_var (S (length Δ))))).
Proof.
  intros * Hg Hb Hglu1 HP1.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  pose proof (snd_presup_sub_l _ _ _ Hσ) as HΔ.
  pose proof (snd_nat_ctx _ HΔ) as HΔN.
  pose proof (snd_Aq _ _ Hσ) as TA.
  assert (HΔ2 : {{ ⊢ Δ, ℕ, A[q σ] }}) by (eapply snd_ext_ctx; eauto).
  assert (Hv1 : El1 {{{ Δ, ℕ, A[q σ] }}} {{{ #0 }}} {{{ A[q σ∘Wk] }}} (d_neut b (d_var (length (a_nat :: Δ))))).
  { eapply snd_var0_reflect; eauto.
    - eapply glu_univ_elem_typ_resp_eq; eauto.
      + eapply glu_univ_elem_typ_mono; eauto. eapply weakening_wk; eauto.
      + eapply snd_typ_compose; eauto using snd_qσ. econstructor; eauto.
    - eapply snd_typ_compose; eauto using snd_qσ. econstructor; eauto. }
  unfold Syntax.q at 1. eapply glu_ctx_extend; eauto.
  eapply glu_ctx_mono; eauto using snd_g1. eapply weakening_wk; eauto.
Qed.

Lemma snd_wws_glued : forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
    exists bS PS ElS, eval_exp A (extend_env ρ (d_succ (d_neut d_nat (d_var (length Δ))))) bS /\
      glu_univ_elem i bS PS ElS /\ PS {{{ Δ, ℕ, A[q σ] }}} {{{ A[q σ][Wk∘Wk,,succ #1] }}}.
Proof.
  intros * Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  pose proof (snd_presup_sub_l _ _ _ Hσ) as HΔ.
  pose proof (snd_nat_ctx _ HΔ) as HΔN.
  pose proof (snd_Aq _ _ Hσ) as TA.
  set (Δ2 := {{{ Δ, ℕ, A[q σ] }}}).
  assert (HΔ2 : {{ ⊢ Δ2 }}) by (eapply snd_ext_ctx; eauto).
  assert (HWk2 : {{ Δ2 ⊢s Wk : Δ, ℕ }}) by (econstructor; eauto).
  assert (HWkN : {{ Δ, ℕ ⊢s Wk : Δ }}) by (econstructor; eauto).
  assert (Hn1 : glu_nat Δ2 {{{ #1 }}} (d_neut d_nat (d_var (length Δ)))).
  { replace (length Δ) with (length Δ2 - 1 - 1) by (unfold Δ2; simpl; lia).
    eapply snd_glu_nat_var; eauto; [constructor; constructor|].
    eapply (sb_teq_trans _ _ _ _ 0 0); [eapply snd_teq_sub; [exact HWk2|]; eapply wf_exp_eq_nat_sub; eauto|].
    eapply wf_exp_eq_nat_sub; eauto. }
  assert (H1T : {{ Δ2 ⊢ #1 : ℕ }}) by (eapply snd_glu_nat_typ; eauto).
  assert (Hs1 : glu_nat Δ2 {{{ succ #1 }}} (d_succ (d_neut d_nat (d_var (length Δ))))).
  { econstructor; eauto. eapply exp_eq_refl. econstructor; eauto. }
  assert (HWW : weakening Δ2 Δ {{{ Wk∘Wk }}}).
  { eapply weakening_compose; eapply weakening_wk; eauto. }
  pose proof (glu_ctx_mono _ _ _ _ _ _ _ Hg HWW) as Hg3.
  destruct (snd_A_glued _ _ _ _ _ Hg3 Hs1) as (bS&PS&ElS&HbS&HgluS&HPS).
  assert (HWWs : {{ Δ2 ⊢s Wk∘Wk : Δ }}) by (econstructor; eauto).
  assert (Hs1T : {{ Δ2 ⊢ succ #1 : ℕ[Wk∘Wk] }}).
  { eapply exp_conv; [econstructor; eauto|]. eapply snd_nat_sub_sym; eauto. }
  assert (Hδ : {{ Δ2 ⊢s Wk∘Wk,,succ #1 : Δ, ℕ }}) by (econstructor; eauto; econstructor; eauto).
  exists bS, PS, ElS. repeat split; auto.
  eapply glu_univ_elem_typ_resp_eq; eauto.
  eapply wf_exp_eq_sym. eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto using snd_qσ|].
  eapply sb_typ_sub_cong; eauto.
  eapply snd_q_ext; eauto using snd_nat_sub_sym. econstructor. apply snd_HΓ.
Qed.

Lemma snd_wws_teq : forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
    exists k, {{ Δ, ℕ, A[q σ] ⊢ A[Wk∘Wk,,succ #1][q (q σ)] ≈ A[q σ][Wk∘Wk,,succ #1] : Type@k }}.
Proof.
  intros * Hg.
  pose proof (snd_g1 _ _ _ Hg) as Hg1.
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA snd_HvN Hg1) as (b&P1&El1&Hb&Hglu1&HP1).
  pose proof (snd_g2 _ _ _ _ _ _ Hg Hb Hglu1 HP1) as Hg2.
  destruct (snd_IHMS _ _ _ Hg2) as (j2&t&ms&P2&El2&Ht&Hms&Hglu2&HEl2).
  pose proof (snd_eval_wkwk_succ _ _ _ _ _ Ht) as Ht'.
  destruct (snd_wws_glued _ _ _ Hg) as (bS&PS&ElS&HbS&HgluS&HPS).
  pose proof (eval_exp_det _ _ _ _ Ht' HbS); subst bS.
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu2 HEl2) as (_&HP2&_).
  destruct (glu_univ_elem_per _ _ _ _ Hglu2) as [R2 HR2].
  eexists. exact (glu_univ_elem_typ_eq _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu2 HgluS HR2 HP2 HPS).
Qed.

Lemma snd_ext_compose_typ : forall Δ σ N Δ' τ, {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N : ℕ }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ' ⊢ A[σ,,N][τ] ≈ A[(σ∘τ),,N[τ]] : Type@i }}.
Proof.
  intros * Hσ HN Hτ.
  assert (HNσ : {{ Δ ⊢ N : ℕ[σ] }}) by (eapply exp_conv; eauto using snd_nat_sub_sym).
  assert (HσN : {{ Δ ⊢s σ,,N : Γ, ℕ }}) by (econstructor; eauto; econstructor; apply snd_HΓ).
  eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto|].
  eapply sb_typ_sub_cong; eauto.
  eapply wf_sub_eq_extend_compose; eauto. econstructor; apply snd_HΓ.
Qed.

Lemma snd_qτ : forall Δ Δ' τ, {{ Δ' ⊢s τ : Δ }} -> {{ Δ', ℕ ⊢s q τ : Δ, ℕ }}.
Proof.
  intros. eapply snd_q_typ; eauto using snd_nat_sub_sym. econstructor. eapply snd_presup_sub_r; eauto.
Qed.

Lemma snd_EA : forall Δ σ Δ' τ, {{ Δ ⊢s σ : Γ }} -> {{ Δ' ⊢s τ : Δ }} ->
    {{ Δ', ℕ ⊢ A[q σ][q τ] ≈ A[q (σ∘τ)] : Type@i }}.
Proof.
  intros * Hσ Hτ.
  eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto using snd_qσ, snd_qτ|].
  eapply sb_typ_sub_cong; eauto.
  eapply snd_q_compose; eauto using snd_nat_sub_sym. econstructor; apply snd_HΓ.
Qed.

Lemma snd_rec_sub : forall Δ σ ρ Δ' τ N, glu_ctx Γ ls Δ σ ρ -> weakening Δ' Δ τ -> {{ Δ ⊢ N : ℕ }} ->
    {{ Δ' ⊢ ^(snd_rec σ N)[τ] ≈ ^(snd_rec (a_compose σ τ) (a_sub N τ)) : A[σ,,N][τ] }}.
Proof.
  intros * Hg Hwk HN.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  pose proof (weakening_wf _ _ _ Hwk) as Hτ.
  assert (Hστ : {{ Δ' ⊢s σ∘τ : Γ }}) by (econstructor; eauto).
  pose proof (glu_ctx_mono _ _ _ _ _ _ _ Hg Hwk) as Hg'.
  pose proof (snd_presup_sub_l _ _ _ Hτ) as HΔ'.
  pose proof (snd_presup_sub_r _ _ _ Hτ) as HΔ.
  destruct (snd_rec_facts _ _ Hσ) as [TMZ TMS].
  destruct (snd_rec_facts _ _ Hστ) as [TMZ' TMS'].
  pose proof (snd_Aq _ _ Hσ) as TA.
  pose proof (snd_Aq _ _ Hστ) as TA'.
  pose proof (snd_EA _ _ _ _ Hσ Hτ) as EA.
  assert (HNτ : {{ Δ' ⊢ N[τ] : ℕ }}) by (eapply exp_conv; [econstructor; eauto|econstructor; eauto]).
  assert (HqτT : {{ Δ', ℕ ⊢ A[q σ][q τ] : Type@i }}) by (eapply snd_typ_sub; eauto using snd_qτ).
  assert (HΓN : {{ Γ ⊢ ℕ : Type@0 }}) by (econstructor; apply snd_HΓ).
  (* final type conversions *)
  pose proof (snd_ext_compose_typ _ _ _ _ _ Hσ HN Hτ) as ET.
  assert (ET0 : {{ Δ' ⊢ A[q σ][τ,,N[τ]] ≈ A[(σ∘τ),,N[τ]] : Type@i }}).
  { assert (HτN : {{ Δ' ⊢s τ,,N[τ] : Δ, ℕ }}).
    { econstructor; eauto. econstructor; eauto. eapply exp_conv; eauto using snd_nat_sub_sym. }
    eapply wf_exp_eq_trans; [eapply snd_typ_compose; eauto using snd_qσ|].
    eapply sb_typ_sub_cong; eauto.
    eapply snd_q_ext; eauto using snd_nat_sub_sym.
    eapply exp_conv; eauto using snd_nat_sub_sym. }
  assert (ET1 : {{ Δ' ⊢ A[q σ][q τ][Id,,N[τ]] ≈ A[(σ∘τ),,N[τ]] : Type@i }}).
  { eapply wf_exp_eq_trans; [eapply snd_teq_sub; eauto using snd_idN|].
    eapply snd_rec_tyeq; eauto. }
  eapply wf_exp_eq_trans.
  { eapply exp_eq_conv; [|eapply wf_exp_eq_trans; [exact ET0|eapply wf_exp_eq_sym; exact ET]].
    unfold snd_rec. eapply wf_exp_eq_natrec_sub; eauto. }
  eapply exp_eq_conv; [|eapply wf_exp_eq_trans; [exact ET1|eapply wf_exp_eq_sym; exact ET]].
  unfold snd_rec. eapply wf_exp_eq_natrec_cong; eauto.
  - (* MZ *)
    assert (HzT : {{ Γ ⊢ zero : ℕ }}) by (econstructor; apply snd_HΓ).
    eapply wf_exp_eq_sym. eapply exp_eq_conv; [eapply wf_exp_eq_sub_compose; eauto|].
    eapply wf_exp_eq_trans; [eapply snd_idext_sub; eauto|].
    eapply wf_exp_eq_trans.
    { eapply sb_typ_sub_cong; eauto. eapply wf_sub_eq_extend_cong; eauto using sub_eq_refl.
      eapply exp_eq_conv; [econstructor; eauto|eapply snd_nat_sub_sym; eauto]. }
    eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply snd_rec_tyeq; eauto; econstructor; eauto|].
    eapply snd_teq_sub; [eapply snd_idN; econstructor; eauto|]. eapply wf_exp_eq_sym; eauto.
  - (* MS *)
    set (Δ'2 := {{{ Δ', ℕ, A[q σ][q τ] }}}).
    assert (HΔ'2 : {{ ⊢ Δ'2 }}) by (eapply snd_ext_ctx; eauto).
    assert (Hqqτ : {{ Δ'2 ⊢s q (q τ) : Δ, ℕ, A[q σ] }}).
    { eapply snd_q_typ; eauto using snd_qτ. eapply exp_eq_refl; eauto. }
    assert (Hqqσ : {{ Δ, ℕ, A[q σ] ⊢s q (q σ) : Γ, ℕ, A }}).
    { eapply snd_q_typ; eauto using snd_qσ. eapply exp_eq_refl; eauto. }
    assert (SE : {{ Δ'2 ⊢s q (q σ)∘q (q τ) ≈ q (q (σ∘τ)) : Γ, ℕ, A }}).
    { eapply wf_sub_eq_trans.
      - eapply snd_q_compose; eauto using snd_qσ, snd_qτ; eapply exp_eq_refl; eauto.
      - eapply snd_q_cong; eauto.
        + eapply snd_q_compose; eauto using snd_nat_sub_sym.
        + eapply snd_typ_compose; eauto using snd_qσ, snd_qτ. }
    destruct (presup_exp _ _ _ HMS) as (_&kS&HWWs).
    destruct (snd_wws_teq _ _ _ Hg') as (kw&Ew).
    assert (Hsub2 : {{ ⊢ Δ'2 ⊆ Δ', ℕ, A[q (σ∘τ)] }}) by exact (proj1 (ctx_sub_extend_eq _ _ _ _ EA)).
    assert (HNN : {{ Δ'2 ⊢s Wk∘Wk : Δ' }}).
    { econstructor; [econstructor; exact HΔ'2|econstructor; apply snd_nat_ctx; auto]. }
    assert (Hδ : {{ Δ'2 ⊢s Wk∘Wk,,succ #1 : Δ', ℕ }}).
    { econstructor; eauto; [econstructor; eauto|].
      eapply exp_conv; [|eapply snd_nat_sub_sym; eauto].
      econstructor. eapply snd_var1_nat; eauto. }
    eapply exp_eq_conv.
    + eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto|].
      eapply sb_exp_sub_cong; eauto.
    + eapply sb_teq_trans; [eapply sb_typ_sub_cong; eauto|].
      eapply sb_teq_trans; [eapply ctx_sub_exp_eq; eauto|].
      eapply snd_teq_sub; eauto. eapply wf_exp_eq_sym; eauto.
  - eapply exp_eq_refl; eauto.
Qed.

Lemma snd_ext_tyeq : forall Δ σ N N', {{ Δ ⊢s σ : Γ }} -> {{ Δ ⊢ N ≈ N' : ℕ }} ->
    {{ Δ ⊢ A[σ,,N] ≈ A[σ,,N'] : Type@i }}.
Proof.
  intros. eapply sb_typ_sub_cong; eauto.
  eapply wf_sub_eq_extend_cong; eauto using sub_eq_refl; [econstructor; apply snd_HΓ|].
  eapply exp_eq_conv; eauto using snd_nat_sub_sym.
Qed.

Lemma snd_natrec_claim : forall Δ σ ρ N m, glu_ctx Γ ls Δ σ ρ -> glu_nat Δ N m ->
  exists r b P El, eval_natrec A MZ MS m ρ r /\ eval_exp A (extend_env ρ m) b /\
     glu_univ_elem i b P El /\ El Δ (snd_rec σ N) {{{ A[σ,,N] }}} r.
Proof.
  intros * Hg Hn. revert Hg.
  induction Hn as [Δ N HN0|Δ N N' m' HNs Hn' IH|Δ N a v HN Hv HNv]; intros Hg;
    pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ;
    destruct (snd_rec_facts _ _ Hσ) as [TMZ TMS];
    pose proof (snd_Aq _ _ Hσ) as TA;
    pose proof (snd_presup_sub_l _ _ _ Hσ) as HΔ.
  - pose proof (snd_presup_eq_l _ _ _ _ HN0) as HN.
    assert (HzT : {{ Δ ⊢ zero : ℕ }}) by (econstructor; eauto).
    destruct (snd_IHMZ _ _ _ Hg) as (j0&az&mz&P0&El0&Haz&Hmz&Hglu0&HEl0).
    destruct (snd_eval_idext _ _ _ _ Haz) as (n0&Hn0&Haz0). inversion Hn0; subst.
    destruct (snd_A_glued _ _ _ _ _ Hg (glu_nat_zero _ _ HN0)) as (bT&PT&ElT&HbT&HgluT&HPT).
    pose proof (eval_exp_det _ _ _ _ HbT Haz0); subst bT.
    destruct (glu_univ_elem_per _ _ _ _ Hglu0) as [R0 HR0].
    pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu0 HgluT HR0 HEl0 HPT) as HE.
    exists mz, az, PT, ElT. repeat split; eauto; [econstructor; eauto|].
    eapply glu_univ_elem_exp_resp_eq; eauto.
    eapply wf_exp_eq_sym. eapply wf_exp_eq_trans.
    + eapply exp_eq_conv; [eapply snd_rec_cong; eauto|eapply snd_rec_tyeq; eauto].
    + eapply exp_eq_conv; [unfold snd_rec; eapply wf_exp_eq_nat_beta_zero; eauto|].
      eapply wf_exp_eq_trans; [eapply snd_rec_tyeq; eauto|].
      eapply snd_ext_tyeq; eauto. eapply wf_exp_eq_sym; eauto.
  - pose proof (snd_presup_eq_l _ _ _ _ HNs) as HN.
    pose proof (snd_glu_nat_typ _ _ _ Hn') as HN'.
    destruct (IH Hg) as (r'&b'&P'&El'&Hr'&Hb'&Hglu'&HEl').
    pose proof (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ (snd_glu_ctx_nat _ _ _ _ _ _ _ Hg Hn') HA Hb' Hglu' HEl') as Hg2.
    destruct (snd_IHMS _ _ _ Hg2) as (j2&t&ms&P2&El2&Ht&Hms&Hglu2&HEl2).
    pose proof (snd_eval_wkwk_succ _ _ _ _ _ Ht) as Ht'.
    destruct (snd_A_glued _ _ _ _ _ Hg (glu_nat_succ _ _ _ _ HNs Hn')) as (bT&PT&ElT&HbT&HgluT&HPT).
    pose proof (eval_exp_det _ _ _ _ HbT Ht'); subst bT.
    destruct (glu_univ_elem_per _ _ _ _ Hglu2) as [R2 HR2].
    pose proof (glu_univ_elem_exp_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu2 HgluT HR2 HEl2 HPT) as HE.
    destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu2 HEl2) as (_&HP2&_).
    pose proof (glu_univ_elem_typ_eq _ _ _ _ _ _ _ _ _ _ _ _ _ Hglu2 HgluT HR2 HP2 HPT) as ET.
    pose proof (snd_rec_typ _ _ _ Hσ HN') as HR'.
    assert (HId : {{ Δ ⊢s Id,,N' : Δ, ℕ }}) by (eapply snd_idN; eauto).
    assert (Hqqσ : {{ Δ, ℕ, A[q σ] ⊢s q (q σ) : Γ, ℕ, A }}).
    { eapply snd_q_typ; eauto using snd_qσ. eapply exp_eq_refl; eauto. }
    assert (Hδ : {{ Δ ⊢s (Id,,N'),,^(snd_rec σ N') : Δ, ℕ, A[q σ] }}) by (econstructor; eauto).
    assert (SE : {{ Δ ⊢s q (q σ)∘((Id,,N'),,^(snd_rec σ N')) ≈ (σ,,N'),,^(snd_rec σ N') : Γ, ℕ, A }}).
    { eapply wf_sub_eq_trans; [eapply snd_q_ext; eauto using snd_qσ; eapply exp_eq_refl; eauto|].
      eapply wf_sub_eq_extend_cong; eauto.
      - eapply snd_q_id; eauto using snd_nat_sub_sym. econstructor; apply snd_HΓ.
      - eapply exp_eq_refl. eapply exp_conv; eauto. eapply snd_typ_compose; eauto using snd_qσ. }
    destruct (presup_exp _ _ _ HMS) as (_&kS&HWWs).
    exists ms, t, PT, ElT. repeat split; eauto; [econstructor; eauto|].
    eapply glu_univ_elem_exp_resp_eq; eauto.
    eapply wf_exp_eq_sym. eapply wf_exp_eq_trans.
    + eapply exp_eq_conv; [eapply snd_rec_cong; eauto|eapply snd_rec_tyeq; eauto].
    + eapply wf_exp_eq_trans.
      * eapply exp_eq_conv; [unfold snd_rec; eapply wf_exp_eq_nat_beta_succ; eauto|].
        eapply wf_exp_eq_trans; [eapply snd_rec_tyeq; eauto; econstructor; eauto|].
        eapply snd_ext_tyeq; eauto. eapply wf_exp_eq_sym; eauto.
      * eapply exp_eq_conv.
        -- eapply wf_exp_eq_trans; [eapply wf_exp_eq_sym; eapply wf_exp_eq_sub_compose; eauto|].
           eapply sb_exp_sub_cong; eauto.
        -- eapply sb_teq_trans; [eapply sb_typ_sub_cong; eauto|]. exact ET.
  - destruct (snd_IHMZ _ _ _ Hg) as (j0&az&mz&P0&El0&Haz&Hmz&Hglu0&HEl0).
    destruct (snd_A_glued _ _ _ _ _ Hg (glu_nat_neut _ _ a _ HN Hv HNv)) as (b&PT&ElT&Hb&HgluT&HPT).
    exists (d_neut b (d_natrec ρ A mz MS v)), b, PT, ElT. repeat split; eauto; [econstructor; eauto|].
    eapply glu_univ_elem_exp_reflect; eauto.
    + eapply exp_conv; [eapply snd_rec_typ|eapply snd_rec_tyeq]; eauto.
    + eapply snd_natrec_per_bot; eauto. eapply glu_ctx_ctx_rel; eauto.
    + intros Δ' τ V Hwk HV.
      pose proof (weakening_wf _ _ _ Hwk) as Hτ.
      pose proof (glu_ctx_mono _ _ _ _ _ _ _ Hg Hwk) as Hg'.
      assert (HNτ : {{ Δ' ⊢ N[τ] : ℕ }}) by (eapply exp_conv; [econstructor; eauto|econstructor; eauto]).
      eapply wf_exp_eq_trans; [eapply snd_rec_sub; eauto|].
      eapply exp_eq_conv; [eapply snd_natrec_readback; eauto|].
      eapply wf_exp_eq_sym. eapply snd_ext_compose_typ; eauto.
Qed.

Lemma glu_rel_exp_natrec' : glu_rel_exp Γ M {{{ ℕ }}} ->
    exists j, forall Δ σ ρ, glu_ctx Γ ls Δ σ ρ ->
      exists a m P El, eval_exp {{{ A[Id,,M] }}} ρ a /\ eval_exp {{{ rec M return A | zero -> MZ | succ -> MS end }}} ρ m /\
        glu_univ_elem j a P El /\
        El Δ {{{ rec M return A | zero -> MZ | succ -> MS end[σ] }}} {{{ A[Id,,M][σ] }}} m.
Proof.
  intros IHM. destruct (IHM _ Hls) as [km Hkm]. exists i. intros Δ σ ρ Hg.
  pose proof (glu_ctx_wf _ _ _ _ _ Hg) as Hσ.
  destruct (Hkm _ _ _ Hg) as (a&m&P&El&Hev&HevM&Hglu&HEl).
  assert (Hn : glu_nat Δ {{{ M[σ] }}} m).
  { inversion Hev; subst. eapply snd_glu_nat_inv; eauto. econstructor. }
  destruct (snd_natrec_claim _ _ _ _ _ Hg Hn) as (r&b&PT&ElT&Hr&Hb&HgluT&HElT).
  assert (E1 : {{ Δ ⊢ A[σ,,M[σ]] ≈ A[Id,,M][σ] : Type@i }})
    by (eapply wf_exp_eq_sym; eapply snd_idext_sub; eauto).
  assert (E2 : {{ Δ ⊢ ^(snd_rec σ {{{ M[σ] }}}) ≈ rec M return A | zero -> MZ | succ -> MS end[σ] : A[Id,,M][σ] }}).
  { eapply exp_eq_conv; eauto. eapply wf_exp_eq_sym. unfold snd_rec. eapply wf_exp_eq_natrec_sub; eauto. }
  exists b, r, PT, ElT. repeat split; auto.
  - econstructor; eauto. econstructor; eauto. econstructor.
  - econstructor; eauto.
  - eapply sb_glu_exp_change_lvl; eauto.
Qed.

End natrec.

Lemma glu_rel_exp_natrec : forall Γ i A MZ MS M,
    {{ Γ, ℕ ⊢ A : Type@i }} -> glu_rel_exp {{{ Γ, ℕ }}} A {{{ Type@i }}} ->
    {{ Γ ⊢ MZ : A[Id,,zero] }} -> glu_rel_exp Γ MZ {{{ A[Id,,zero] }}} ->
    {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} -> glu_rel_exp {{{ Γ, ℕ, A }}} MS {{{ A[Wk∘Wk,,succ #1] }}} ->
    {{ Γ ⊢ M : ℕ }} -> glu_rel_exp Γ M {{{ ℕ }}} ->
    glu_rel_exp Γ {{{ rec M return A | zero -> MZ | succ -> MS end }}} {{{ A[Id,,M] }}}.
Proof. intros * HA IHA HMZ IHMZ HMS IHMS HM IHM ls Hls. eapply glu_rel_exp_natrec'; eauto. Qed.

(** * The fundamental theorem *)

Theorem soundness_fundamental :
  (forall Γ Δ, {{ ⊢ Γ ⊆ Δ }} -> glu_rel_ctx_sub Γ Δ) /\
  (forall Γ A M, {{ Γ ⊢ M : A }} -> glu_rel_exp Γ M A) /\
  (forall Γ Δ σ, {{ Γ ⊢s σ : Δ }} -> glu_rel_sub Γ σ Δ).
Proof.
  pose proof (syntactic_wf_mut_ind
    (fun _ _ => True)
    (fun Γ Δ _ => glu_rel_ctx_sub Γ Δ)
    (fun Γ A M _ => glu_rel_exp Γ M A)
    (fun Γ Δ σ _ => glu_rel_sub Γ σ Δ)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ => True)) as H.
  edestruct H as (_&H1&H2&H3&_); [..|repeat split; eauto].
  all: intros; try exact I.
  all: first
    [ eapply glu_rel_ctx_sub_empty
    | eapply glu_rel_ctx_sub_extend; eassumption
    | eapply glu_rel_exp_typ; eassumption
    | eapply glu_rel_exp_nat; eassumption
    | eapply glu_rel_exp_zero; eassumption
    | eapply glu_rel_exp_succ; eassumption
    | eapply glu_rel_exp_natrec; eassumption
    | eapply glu_rel_exp_pi; eassumption
    | eapply glu_rel_exp_fn; eassumption
    | eapply glu_rel_exp_app; eassumption
    | eapply glu_rel_exp_sigma; eassumption
    | eapply glu_rel_exp_pair; eassumption
    | eapply glu_rel_exp_fst; eassumption
    | eapply glu_rel_exp_snd; eassumption
    | eapply glu_rel_exp_vlookup; eassumption
    | eapply glu_rel_exp_eq; eassumption
    | eapply glu_rel_exp_refl; eassumption
    | eapply glu_rel_exp_eqrec; eassumption
    | eapply glu_rel_exp_sub; eassumption
    | eapply glu_rel_exp_subtyp; eassumption
    | eapply glu_rel_sub_id; eassumption
    | eapply glu_rel_sub_weaken
    | eapply glu_rel_sub_compose; eassumption
    | eapply glu_rel_sub_extend; eassumption
    | eapply glu_rel_sub_subtyp; eassumption ].
Qed.

Lemma glu_ctx_initial : forall Γ, {{ ⊢ Γ }} -> exists ls ρ, glu_ctx_valid Γ ls /\ initial_env Γ ρ /\ glu_ctx Γ ls Γ a_id ρ.
Proof.
  induction 1 as [|Γ i A HΓ IH HA].
  - exists nil, empty_env. split; [reflexivity|]. split; [constructor|]. simpl. econstructor. constructor.
  - destruct IH as (ls&ρ&Hv&Hinit&Hg).
    destruct soundness_fundamental as (_&FT&_).
    pose proof (FT _ _ _ HA) as IHA.
    destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ IHA Hv Hg) as (a&P&El&Hev&Hglu&HP).
    exists (i :: ls), (extend_env ρ (d_neut a (d_var (length Γ)))).
    split; [eapply glu_ctx_valid_extend; eauto|]. split; [econstructor; eauto|].
    pose proof (snd_ext_ctx _ _ _ HA) as HΓA.
    assert (HW : {{ Γ, A ⊢s Wk : Γ }}) by (econstructor; eauto).
    assert (HId : {{ Γ ⊢s Id : Γ }}) by (econstructor; eauto).
    assert (HIdA : {{ Γ, A ⊢s Id : Γ, A }}) by (econstructor; eauto).
    assert (EW : {{ Γ, A ⊢s Wk ≈ Id∘Wk : Γ }})
      by (eapply wf_sub_eq_sym; eapply wf_sub_eq_id_compose_right; eauto).
    assert (Hv' : El (A :: Γ) {{{ #0 }}} {{{ A[Id∘Wk] }}} (d_neut a (d_var (length Γ)))).
    { eapply snd_var0_reflect; eauto.
      - eapply (glu_univ_elem_typ_resp_eq _ _ _ _ _ {{{ A[Id][Wk] }}}); [exact Hglu| |].
        + exact (glu_univ_elem_typ_mono _ _ _ _ _ _ _ _ Hglu HP (weakening_wk _ _ HΓA)).
        + eapply snd_typ_compose; eauto.
      - eapply sb_typ_sub_cong; eauto. }
    pose proof (glu_ctx_mono _ _ _ _ _ _ _ Hg (weakening_wk _ _ HΓA)) as Hg'.
    eapply glu_ctx_resp_eq; [exact (glu_ctx_extend _ _ _ _ _ _ _ _ _ _ _ _ Hg' HA Hev Hglu Hv')|].
    eapply wf_sub_eq_sym. eapply wf_sub_eq_trans; [eapply wf_sub_eq_extend; eauto|].
    eapply wf_sub_eq_extend_cong; eauto.
    + eapply wf_sub_eq_trans; [eapply wf_sub_eq_id_compose_left; eauto|]. eauto.
    + eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; eapply sb_var0; eauto|].
      eapply sb_typ_sub_cong; eauto.
      eapply wf_sub_eq_sym. eapply wf_sub_eq_id_compose_left; eauto.
Qed.

Theorem nbe_soundness : forall Γ M A, {{ Γ ⊢ M : A }} -> exists W, nbe Γ M A W /\ {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros * HM.
  destruct (presup_exp _ _ _ HM) as (HΓ&k&HA).
  destruct (glu_ctx_initial _ HΓ) as (ls&ρ&Hv&Hinit&Hg).
  destruct soundness_fundamental as (_&FT&_).
  destruct (FT _ _ _ HM _ Hv) as [i Hi].
  destruct (Hi _ _ _ Hg) as (a&m&P&El&Hev&HevM&Hglu&HEl).
  destruct (glu_univ_elem_per _ _ _ _ Hglu) as [R HR].
  destruct (glu_univ_elem_exp_escape _ _ _ _ _ _ _ _ Hglu HEl) as (_&_&Hm).
  destruct (per_univ_elem_realize _ _ _ _ HR) as (_&_&Htop).
  destruct (Htop _ _ (Hm _ _ _ HR) (length Γ)) as (W&HW&_).
  exists W. split; [econstructor; eauto|].
  pose proof (snd_readback_id _ _ _ _ _ _ _ _ _ Hglu HEl HW) as E.
  assert (HId : {{ Γ ⊢s Id : Γ }}) by (econstructor; eauto).
  eapply exp_eq_conv; [|eapply exp_eq_sub_id_typ; eauto].
  eapply wf_exp_eq_trans; [|eauto]. eapply wf_exp_eq_sym.
  eapply exp_eq_conv; [eapply wf_exp_eq_sub_id; eauto|].
  eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto.
Qed.

Theorem nbe_ty_soundness : forall Γ i A, {{ Γ ⊢ A : Type@i }} -> exists W, nbe_ty Γ A W /\ {{ Γ ⊢ A ≈ W : Type@i }}.
Proof.
  intros * HA.
  pose proof (snd_presup_ctx _ _ _ HA) as HΓ.
  destruct (glu_ctx_initial _ HΓ) as (ls&ρ&Hv&Hinit&Hg).
  destruct soundness_fundamental as (_&FT&_).
  destruct (glu_rel_exp_typ_inv _ _ _ _ _ _ _ (FT _ _ _ HA) Hv Hg) as (a&P&El&Hev&Hglu&HP).
  destruct (glu_univ_elem_per _ _ _ _ Hglu) as [R HR].
  destruct (per_univ_elem_realize _ _ _ _ HR) as (Htyp&_&_).
  destruct (Htyp (length Γ)) as (W&HW&_).
  exists W. split; [econstructor; eauto|].
  pose proof (snd_typ_readback_id _ _ _ _ _ _ _ Hglu HP HW) as E.
  eapply wf_exp_eq_trans; [|eauto]. eapply wf_exp_eq_sym. eapply exp_eq_sub_id_typ; eauto.
Qed.

End Sound.
Export Sound.

(* ===== Alg.v ===== *)

(** * Helpers for the algorithmic part *)

Lemma alg_exp_lift_max_l : forall Γ A i j, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ A : Type@(max i j) }}.
Proof. intros; eapply exp_lift; eauto; lia. Qed.
Lemma alg_exp_lift_max_r : forall Γ A i j, {{ Γ ⊢ A : Type@j }} -> {{ Γ ⊢ A : Type@(max i j) }}.
Proof. intros; eapply exp_lift; eauto; lia. Qed.
Lemma alg_exp_eq_lift_max_l : forall Γ A A' i j, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A ≈ A' : Type@(max i j) }}.
Proof. intros; eapply exp_eq_lift; eauto; lia. Qed.
Lemma alg_exp_eq_lift_max_r : forall Γ A A' i j, {{ Γ ⊢ A ≈ A' : Type@j }} -> {{ Γ ⊢ A ≈ A' : Type@(max i j) }}.
Proof. intros; eapply exp_eq_lift; eauto; lia. Qed.

Lemma alg_wf_ctx_ext : forall Γ A i, {{ Γ ⊢ A : Type@i }} -> {{ ⊢ Γ, A }}.
Proof. intros. destruct (presup_exp _ _ _ H). econstructor; eauto. Qed.

Lemma alg_nbe_ty_sound : forall Γ A W i, {{ Γ ⊢ A : Type@i }} -> nbe_ty Γ A W -> {{ Γ ⊢ A ≈ W : Type@i }}.
Proof.
  intros. destruct (nbe_ty_soundness _ _ _ H) as [W' [HW' Heq]].
  assert (W = W') by (eapply nbe_ty_det; eauto). subst. assumption.
Qed.

Lemma alg_nbe_sound : forall Γ M A W, {{ Γ ⊢ M : A }} -> nbe Γ M A W -> {{ Γ ⊢ M ≈ W : A }}.
Proof.
  intros. destruct (nbe_soundness _ _ _ H) as [W' [HW' Heq]].
  assert (W = W') by (eapply nbe_det; eauto). subst. assumption.
Qed.

Lemma alg_subtyp_trans : forall Γ A B C, {{ Γ ⊢ A ⊆ B }} -> {{ Γ ⊢ B ⊆ C }} -> {{ Γ ⊢ A ⊆ C }}.
Proof. intros; eapply wf_subtyp_trans; eauto. Qed.

Lemma alg_subtyp_refl_eq_sym : forall Γ A A' i, {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ A' ⊆ A }}.
Proof. intros. eapply subtyp_refl_eq. eapply wf_exp_eq_sym; eauto. Qed.

Lemma alg_subtyping_sound : forall Γ A B i j, {{ Γ ⊢a A ⊆ B }} -> {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ B : Type@j }} ->
    {{ Γ ⊢ A ⊆ B }}.
Proof.
  intros * Hs HA HB. inversion Hs; subst.
  pose proof (alg_nbe_ty_sound _ _ _ _ HA H) as HAeq.
  pose proof (alg_nbe_ty_sound _ _ _ _ HB H0) as HBeq.
  destruct (presup_exp_eq _ _ _ _ HAeq) as [? [? [? ?]]].
  destruct (presup_exp_eq _ _ _ _ HBeq) as [? [? [? ?]]].
  eapply alg_subtyp_trans; [eapply subtyp_refl_eq; eauto|].
  eapply alg_subtyp_trans; [eapply alg_subtyping_nf_sound; eauto|].
  eapply alg_subtyp_refl_eq_sym; eauto.
Qed.

(** ** Typing of the substitutions used by the algorithmic rules *)

Lemma alg_sub_wk_wk : forall Γ A B i j, {{ Γ ⊢ A : Type@i }} -> {{ Γ, A ⊢ B : Type@j }} -> {{ Γ, A, B ⊢s Wk∘Wk : Γ }}.
Proof.
  intros. econstructor; eapply sub_weaken; eauto.
Qed.

Lemma alg_natrec_succ_sub : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢s Wk∘Wk,,succ #1 : Γ, ℕ }}.
Proof.
  intros.
  assert {{ ⊢ Γ, ℕ }} as HΓN by (eapply presup_exp; eauto).
  destruct (wf_ctx_extend_inv _ _ HΓN) as [HΓ _].
  assert {{ Γ ⊢ ℕ : Type@0 }} by (econstructor; eauto).
  assert {{ Γ, ℕ, A ⊢s Wk∘Wk : Γ }} by (eapply alg_sub_wk_wk; eauto).
  assert {{ ⊢ Γ, ℕ, A }} by (eapply alg_wf_ctx_ext; eauto).
  econstructor; eauto.
  assert {{ Γ, ℕ, A ⊢ #1 : ℕ[Wk][Wk] }} by (econstructor; eauto; repeat econstructor).
  assert {{ Γ, ℕ, A ⊢ ℕ[Wk][Wk] ≈ ℕ : Type@0 }}.
  { eapply wf_exp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto; eapply sub_weaken; eauto|].
    eapply wf_exp_eq_nat_sub; eauto. }
  assert {{ Γ, ℕ, A ⊢ succ #1 : ℕ }} by (eapply wf_succ; eapply exp_conv; eauto).
  eapply exp_conv; eauto. eapply wf_exp_eq_sym. eapply wf_exp_eq_nat_sub; eauto.
Qed.

Lemma alg_natrec_succ_typ : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ, ℕ, A ⊢ A[Wk∘Wk,,succ #1] : Type@i }}.
Proof. intros. eapply exp_sub_typ; eauto using alg_natrec_succ_sub. Qed.

Lemma alg_natrec_zero_typ : forall Γ A i, {{ Γ, ℕ ⊢ A : Type@i }} -> {{ Γ ⊢ A[Id,,zero] : Type@i }}.
Proof.
  intros.
  assert {{ ⊢ Γ, ℕ }} as HΓN by (eapply presup_exp; eauto).
  destruct (wf_ctx_extend_inv _ _ HΓN) as [HΓ _].
  eapply exp_sub_typ; eauto. eapply sub_id_extend. econstructor; eauto.
Qed.

Lemma alg_subst_typ : forall Γ A B N i, {{ Γ, A ⊢ B : Type@i }} -> {{ Γ ⊢ N : A }} -> {{ Γ ⊢ B[Id,,N] : Type@i }}.
Proof. intros. eapply exp_sub_typ; eauto. eapply sub_id_extend; eauto. Qed.

Lemma alg_wk_typ : forall Γ A B i j, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ B : Type@j }} -> {{ Γ, B ⊢ A[Wk] : Type@i }}.
Proof. intros. eapply exp_sub_typ; eauto. eapply sub_weaken; eauto. Qed.

Lemma alg_eqrec_ctx_typ : forall Γ A i, {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A, A[Wk] ⊢ Eq A[Wk∘Wk] #1 #0 : Type@i }}.
Proof.
  intros.
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by (eapply alg_wk_typ; eauto).
  assert {{ ⊢ Γ, A, A[Wk] }} by (eapply alg_wf_ctx_ext; eauto).
  assert {{ Γ, A, A[Wk] ⊢s Wk∘Wk : Γ }} by (eapply alg_sub_wk_wk; eauto).
  assert {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}.
  { eapply exp_eq_sub_compose_typ; eauto; eapply sub_weaken; eauto. }
  econstructor.
  - eapply exp_sub_typ; eauto.
  - eapply exp_conv; eauto. econstructor; eauto. repeat econstructor.
  - eapply exp_conv; eauto. econstructor; eauto. repeat econstructor.
Qed.

Lemma alg_eqrec_br_sub : forall Γ A i, {{ Γ ⊢ A : Type@i }} ->
    {{ Γ, A ⊢s Id,,#0,,refl A[Wk] #0 : Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }}.
Proof.
  intros.
  assert {{ ⊢ Γ, A }} by (eapply alg_wf_ctx_ext; eauto).
  assert {{ Γ, A ⊢ A[Wk] : Type@i }} by (eapply alg_wk_typ; eauto).
  assert {{ Γ, A ⊢ #0 : A[Wk] }} by (econstructor; eauto; econstructor).
  assert {{ Γ, A ⊢s Id : Γ, A }} by (econstructor; eauto).
  assert {{ Γ, A ⊢ A[Wk][Id] ≈ A[Wk] : Type@i }} by (eapply exp_eq_sub_id_typ; eauto).
  assert {{ Γ, A ⊢ #0 : A[Wk][Id] }} by (eapply exp_conv; eauto; econstructor; eauto).
  assert {{ Γ, A ⊢s Id,,#0 : Γ, A, A[Wk] }} by (econstructor; eauto).
  pose proof (alg_eqrec_ctx_typ _ _ _ H) as HEq.
  assert {{ ⊢ Γ, A, A[Wk] }} by (eapply alg_wf_ctx_ext; eauto).
  assert {{ Γ, A, A[Wk] ⊢s Wk∘Wk : Γ }} by (eapply alg_sub_wk_wk; eauto).
  assert {{ Γ, A, A[Wk] ⊢ A[Wk][Wk] ≈ A[Wk∘Wk] : Type@i }}.
  { eapply exp_eq_sub_compose_typ; eauto; eapply sub_weaken; eauto. }
  assert {{ Γ, A, A[Wk] ⊢ A[Wk∘Wk] : Type@i }} by (eapply exp_sub_typ; eauto).
  assert {{ Γ, A, A[Wk] ⊢ #1 : A[Wk∘Wk] }}.
  { eapply exp_conv; eauto. econstructor; eauto. repeat econstructor. }
  assert {{ Γ, A, A[Wk] ⊢ #0 : A[Wk∘Wk] }}.
  { eapply exp_conv; eauto. econstructor; eauto. repeat econstructor. }
  (* A[Wk∘Wk][Id,,#0] ≈ A[Wk] *)
  assert {{ Γ, A ⊢s Wk∘(Id,,#0) ≈ Id : Γ, A }} by (econstructor; eauto).
  assert {{ Γ, A ⊢s (Wk∘Wk)∘(Id,,#0) ≈ Wk∘(Wk∘(Id,,#0)) : Γ }}.
  { econstructor; eauto; eapply sub_weaken; eauto. }
  assert {{ Γ, A ⊢s Wk : Γ }} by (eapply sub_weaken; eauto).
  assert {{ Γ, A ⊢s Wk∘(Wk∘(Id,,#0)) ≈ Wk∘Id : Γ }}.
  { econstructor; eauto. eapply sub_eq_refl; eauto. }
  assert {{ Γ, A ⊢s Wk∘Id ≈ Wk : Γ }} by (econstructor; eauto).
  assert {{ Γ, A ⊢s (Wk∘Wk)∘(Id,,#0) ≈ Wk : Γ }} by (repeat (eapply wf_sub_eq_trans; eauto)).
  assert {{ Γ, A ⊢ A[Wk∘Wk][Id,,#0] ≈ A[Wk] : Type@i }} as HAeq.
  { eapply wf_exp_eq_trans; [eapply exp_eq_sub_compose_typ; eauto|].
    eapply exp_eq_sub_typ; eauto. eapply exp_eq_refl; eauto. }
  assert {{ Γ, A ⊢ #1[Id,,#0] ≈ #0 : A[Wk] }}.
  { eapply wf_exp_eq_trans.
    - eapply exp_eq_conv; [eapply wf_exp_eq_var_S_sub with (A := {{{ A[Wk] }}}); eauto; econstructor|]; eauto.
    - eapply wf_exp_eq_sub_id; eauto. }
  assert {{ Γ, A ⊢ #0[Id,,#0] ≈ #0 : A[Wk] }}.
  { eapply exp_eq_conv; [eapply wf_exp_eq_var_0_sub with (A := {{{ A[Wk] }}}); eauto|]; eauto. }
  assert {{ Γ, A ⊢ (Eq A[Wk∘Wk] #1 #0)[Id,,#0] ≈ Eq A[Wk] #0 #0 : Type@i }}.
  { eapply wf_exp_eq_trans; [econstructor; eauto|].
    econstructor; eauto; eapply exp_eq_conv; eauto; eapply wf_exp_eq_sym; eauto. }
  econstructor; eauto.
  eapply exp_conv; [econstructor; eauto|]. eapply wf_exp_eq_sym; eauto.
Qed.

Lemma alg_typ_eq_conv : forall Γ M A A' i, {{ Γ ⊢ M : A }} -> {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ M : A' }}.
Proof. intros; eapply exp_conv; eauto. Qed.

Scheme alg_type_check_mut_ind := Induction for alg_type_check Sort Prop
with alg_type_infer_mut_ind := Induction for alg_type_infer Sort Prop.
Combined Scheme alg_type_mut_ind from alg_type_check_mut_ind, alg_type_infer_mut_ind.

Lemma alg_type_sound_mut :
  (forall Γ A M, {{ Γ ⊢a M ⟸ A }} -> {{ ⊢ Γ }} -> forall i, {{ Γ ⊢ A : Type@i }} -> {{ Γ ⊢ M : A }}) /\
  (forall Γ (A : nf) M, {{ Γ ⊢a M ⟹ A }} -> {{ ⊢ Γ }} -> {{ Γ ⊢ M : A }}).
Proof.
  apply alg_type_mut_ind; intros.
  - (* atc_ati *)
    assert {{ Γ ⊢ M : A }} as HM by eauto.
    destruct (presup_exp _ _ _ HM) as [_ [j HA]].
    eapply exp_subtyp; eauto. eapply alg_subtyping_sound; eauto.
  - eapply typ_wf; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor. eapply H; eauto. econstructor; eauto.
  - (* natrec *)
    assert {{ Γ ⊢ ℕ : Type@0 }} by (econstructor; eauto).
    assert {{ ⊢ Γ, ℕ }} by (econstructor; eauto).
    assert {{ Γ, ℕ ⊢ A : Type@i }} by eauto.
    assert {{ ⊢ Γ, ℕ, A }} by (eapply alg_wf_ctx_ext; eauto).
    assert {{ Γ ⊢ MZ : A[Id,,zero] }} by (eapply H0; eauto using alg_natrec_zero_typ).
    assert {{ Γ, ℕ, A ⊢ MS : A[Wk∘Wk,,succ #1] }} by (eapply H1; eauto using alg_natrec_succ_typ).
    assert {{ Γ ⊢ M : ℕ }} by eauto.
    assert {{ Γ ⊢ rec M return A | zero -> MZ | succ -> MS end : A[Id,,M] }} by (econstructor; eauto).
    eapply alg_typ_eq_conv; eauto. eapply alg_nbe_ty_sound; eauto. eapply alg_subst_typ; eauto.
  - (* pi *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ, A ⊢ B : Type@j }} by (eapply H0; eapply alg_wf_ctx_ext; eauto).
    econstructor; [eapply alg_exp_lift_max_l | eapply alg_exp_lift_max_r]; eauto.
  - (* fn *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ, A ⊢ M : B }} as HMB by (eapply H0; eapply alg_wf_ctx_ext; eauto).
    destruct (presup_exp _ _ _ HMB) as [_ [k HB]].

    assert {{ Γ ⊢ A ≈ C : Type@i }} by (eapply alg_nbe_ty_sound; eauto).
    eapply alg_typ_eq_conv; [econstructor; eauto|].
    eapply wf_exp_eq_pi_cong with (i := max i k).
    + eapply alg_exp_lift_max_l; eauto.
    + eapply alg_exp_eq_lift_max_l; eauto.
    + eapply alg_exp_eq_lift_max_r; eapply exp_eq_refl; eauto.
  - (* app *)
    assert {{ Γ ⊢ M : Π A B }} as HM by eauto.
    destruct (presup_exp _ _ _ HM) as [_ [k HPi]].
    destruct (wf_pi_inv _ _ _ _ HPi) as [j [HA [HB _]]].
    assert {{ Γ ⊢ N : A }} by eauto.
    eapply alg_typ_eq_conv; [econstructor; eauto|].
    eapply alg_nbe_ty_sound; eauto. eapply alg_subst_typ; eauto.
  - (* sigma *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ, A ⊢ B : Type@j }} by (eapply H0; eapply alg_wf_ctx_ext; eauto).
    econstructor; [eapply alg_exp_lift_max_l | eapply alg_exp_lift_max_r]; eauto.
  - (* pair *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ, A ⊢ B : Type@j }} by (eapply H0; eapply alg_wf_ctx_ext; eauto).
    assert {{ Γ ⊢ M1 : A }} by eauto.
    assert {{ Γ ⊢ M2 : B[Id,,M1] }} by (eapply H2; eauto using alg_subst_typ).
    assert {{ Γ ⊢ A ≈ A' : Type@i }} by (eapply alg_nbe_ty_sound; eauto).
    assert {{ Γ, A ⊢ B ≈ C : Type@j }} by (eapply alg_nbe_ty_sound; eauto).
    eapply alg_typ_eq_conv; [eapply wf_pair with (i := max i j); eauto using alg_exp_lift_max_l, alg_exp_lift_max_r|].
    eapply wf_exp_eq_sigma_cong.
    + eapply alg_exp_lift_max_l; eauto.
    + eapply alg_exp_eq_lift_max_l; eauto.
    + eapply alg_exp_eq_lift_max_r; eauto.
  - (* fst *)
    assert {{ Γ ⊢ M : Σ A B }} as HM by eauto.
    destruct (presup_exp _ _ _ HM) as [_ [k HS]].
    destruct (wf_sigma_inv _ _ _ _ HS) as [j [HA [HB _]]].
    econstructor; eauto.
  - (* snd *)
    assert {{ Γ ⊢ M : Σ A B }} as HM by eauto.
    destruct (presup_exp _ _ _ HM) as [_ [k HS]].
    destruct (wf_sigma_inv _ _ _ _ HS) as [j [HA [HB _]]].
    assert {{ Γ ⊢ fst M : A }} by (econstructor; eauto).
    eapply alg_typ_eq_conv; [econstructor; eauto|].
    eapply alg_nbe_ty_sound; eauto. eapply alg_subst_typ; eauto.
  - (* eq *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    econstructor; eauto.
  - (* refl *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ ⊢ M : A }} by eauto.
    assert {{ Γ ⊢ A ≈ C : Type@i }} by (eapply alg_nbe_ty_sound; eauto).
    assert {{ Γ ⊢ M ≈ N : A }} by (eapply alg_nbe_sound; eauto).
    eapply alg_typ_eq_conv; [econstructor; eauto|].
    eapply wf_exp_eq_eq_cong; eauto.
  - (* eqrec *)
    assert {{ Γ ⊢ A : Type@i }} by eauto.
    assert {{ Γ ⊢ M1 : A }} by eauto.
    assert {{ Γ ⊢ M2 : A }} by eauto.
    pose proof (alg_eqrec_ctx_typ _ _ _ H6).
    assert {{ ⊢ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 }} by (eapply alg_wf_ctx_ext; eauto).
    assert {{ Γ, A, A[Wk], Eq A[Wk∘Wk] #1 #0 ⊢ B : Type@j }} by eauto.
    assert {{ Γ, A ⊢ BR : B[Id,,#0,,refl A[Wk] #0] }}.
    { eapply H3; [eapply alg_wf_ctx_ext; eauto|]. eapply exp_sub_typ; eauto using alg_eqrec_br_sub. }
    assert {{ Γ ⊢ N : Eq A M1 M2 }} by (eapply H4; eauto; econstructor; eauto).
    assert {{ Γ ⊢ eqrec N as Eq A M1 M2 return B | refl -> BR end : B[Id,,M1,,M2,,N] }} as Hr by (econstructor; eauto).
    destruct (presup_exp _ _ _ Hr) as [_ [k Hk]].
    eapply alg_typ_eq_conv; eauto. eapply alg_nbe_ty_sound; eauto.
  - (* vlookup *)
    destruct (ctx_lookup_wf _ _ _ H c) as [i HA].
    eapply alg_typ_eq_conv; [econstructor; eauto|].
    eapply alg_nbe_ty_sound; eauto.
Qed.

Theorem alg_type_check_sound : forall {Γ i A M},
    {{ Γ ⊢a M ⟸ A }} ->
    {{ ⊢ Γ }} ->
    {{ Γ ⊢ A : Type@i }} ->
    {{ Γ ⊢ M : A }}.
Proof. intros. eapply (proj1 alg_type_sound_mut); eauto. Qed.

Lemma alg_type_infer_sound : forall Γ (A : nf) M, {{ Γ ⊢a M ⟹ A }} -> {{ ⊢ Γ }} -> {{ Γ ⊢ M : A }}.
Proof. intros. eapply (proj2 alg_type_sound_mut); eauto. Qed.

(** * Completeness *)

Lemma alg_nbe_ty_typ : forall Γ i W, nbe_ty Γ {{{ Type@i }}} W -> W = nf_typ i.
Proof.
  intros. inversion H; subst. inversion H1; subst. inversion H2; subst. reflexivity.
Qed.

Lemma alg_nbe_ty_pi_inv : forall Γ A B W, nbe_ty Γ {{{ Π A B }}} W ->
    exists A' B', W = nf_pi A' B' /\ nbe_ty Γ A A' /\ nbe_ty (A :: Γ) B B'.
Proof.
  intros. inversion H; subst. inversion H1; subst. inversion H2; subst.
  do 2 eexists; repeat split; econstructor; eauto. econstructor; eauto.
Qed.

Lemma alg_nbe_ty_sigma_inv : forall Γ A B W, nbe_ty Γ {{{ Σ A B }}} W ->
    exists A' B', W = nf_sigma A' B' /\ nbe_ty Γ A A' /\ nbe_ty (A :: Γ) B B'.
Proof.
  intros. inversion H; subst. inversion H1; subst. inversion H2; subst.
  do 2 eexists; repeat split; econstructor; eauto. econstructor; eauto.
Qed.

Fixpoint alg_ne_head (n : ne) : nat :=
  match n with
  | ne_natrec _ _ _ n => alg_ne_head n
  | ne_app n _ => alg_ne_head n
  | ne_fst n => alg_ne_head n
  | ne_snd n => alg_ne_head n
  | ne_var x => x
  | ne_eqrec _ _ _ _ _ n => alg_ne_head n
  end.

Lemma alg_ctx_lookup_lt : forall Γ x A, {{ #x : A ∈ Γ }} -> x < length Γ.
Proof. induction 1; simpl; lia. Qed.

Lemma alg_ne_head_lt : forall n Γ T, {{ Γ ⊢ ^(ne_to_exp n) : T }} -> alg_ne_head n < length Γ.
Proof.
  induction n; intros Γ T HT; simpl in *.
  - destruct (wf_natrec_inv _ _ _ _ _ _ HT) as [? [? [? [? [? ?]]]]]; eauto.
  - destruct (wf_app_inv _ _ _ _ HT) as [? [? [? [? [? [? [? ?]]]]]]]; eauto.
  - destruct (wf_fst_inv _ _ _ HT) as [? [? [? [? [? [? ?]]]]]]; eauto.
  - destruct (wf_snd_inv _ _ _ HT) as [? [? [? [? [? [? ?]]]]]]; eauto.
  - destruct (wf_var_inv _ _ _ HT) as [? [? [? ?]]]; eauto using alg_ctx_lookup_lt.
  - destruct (wf_eqrec_inv _ _ _ _ _ _ _ _ HT) as [? [? [? [? [? [? [? [? ?]]]]]]]]; eauto.
Qed.

Lemma alg_initial_env_var : forall Γ ρ x, initial_env Γ ρ -> x < length Γ -> exists a k, ρ x = d_neut a (d_var k).
Proof.
  intros Γ ρ x H. revert x. induction H; simpl; intros; [lia|].
  destruct x; simpl; eauto.
  apply IHinitial_env; lia.
Qed.

Lemma alg_ne_eval_neut : forall n Γ ρ w, initial_env Γ ρ -> alg_ne_head n < length Γ ->
    eval_exp (ne_to_exp n) ρ w -> exists a b, w = d_neut a b.
Proof.
  induction n; intros Γ ρ w Hρ Hlt Hev; simpl in *; inversion Hev; subst;
    try (match goal with
         | IH : forall _ _ _, initial_env _ _ -> _ -> eval_exp (ne_to_exp ?k) _ _ -> _,
           H : eval_exp (ne_to_exp ?k) _ _ |- _ => destruct (IH _ _ _ Hρ Hlt H) as [? [? ->]]
         end);
    try (match goal with
         | H : eval_natrec _ _ _ (d_neut _ _) _ _ |- _ => inversion H; subst; eauto
         | H : eval_app (d_neut _ _) _ _ |- _ => inversion H; subst; eauto
         | H : eval_fst (d_neut _ _) _ |- _ => inversion H; subst; eauto
         | H : eval_snd (d_neut _ _) _ |- _ => inversion H; subst; eauto
         | H : eval_eqrec _ _ _ _ _ (d_neut _ _) _ _ |- _ => inversion H; subst; eauto
         end).
  destruct (alg_initial_env_var _ _ _ Hρ Hlt) as [? [? ->]]; eauto.
Qed.

Lemma alg_nbe_ty_neut : forall Γ (n : ne) T W, {{ Γ ⊢ ^(ne_to_exp n) : T }} -> nbe_ty Γ (ne_to_exp n) W ->
    exists V, W = nf_neut V.
Proof.
  intros. inversion H0; subst.
  destruct (alg_ne_eval_neut _ _ _ _ H1 (alg_ne_head_lt _ _ _ H) H2) as [? [? ->]].
  inversion H3; subst; eauto.
Qed.

Lemma alg_nbe_ty_nf_typ : forall Γ (W : nf) T k, {{ Γ ⊢ W : T }} -> nbe_ty Γ W (nf_typ k) -> W = nf_typ k.
Proof.
  intros. destruct W; simpl in *;
    try (inversion H0; subst; match goal with H : eval_exp _ _ _ |- _ => inversion H; subst end;
         match goal with H : read_typ _ _ _ |- _ => inversion H; subst end; reflexivity).
  destruct (alg_nbe_ty_neut _ _ _ _ H H0) as [? ?]. congruence.
Qed.

Lemma alg_nbe_ty_nf_pi : forall Γ (W : nf) T A' B', {{ Γ ⊢ W : T }} -> nbe_ty Γ W (nf_pi A' B') ->
    exists A B, W = nf_pi A B.
Proof.
  intros. destruct W; simpl in *;
    try (inversion H0; subst; match goal with H : eval_exp _ _ _ |- _ => inversion H; subst end;
         match goal with H : read_typ _ _ _ |- _ => inversion H; subst end; eauto; fail).
  destruct (alg_nbe_ty_neut _ _ _ _ H H0) as [? ?]. congruence.
Qed.

Lemma alg_nbe_ty_nf_sigma : forall Γ (W : nf) T A' B', {{ Γ ⊢ W : T }} -> nbe_ty Γ W (nf_sigma A' B') ->
    exists A B, W = nf_sigma A B.
Proof.
  intros. destruct W; simpl in *;
    try (inversion H0; subst; match goal with H : eval_exp _ _ _ |- _ => inversion H; subst end;
         match goal with H : read_typ _ _ _ |- _ => inversion H; subst end; eauto; fail).
  destruct (alg_nbe_ty_neut _ _ _ _ H H0) as [? ?]. congruence.
Qed.

Lemma alg_subtyp_typ_form : forall Γ (W : nf) i, {{ Γ ⊢ W ⊆ Type@i }} -> exists k, W = nf_typ k /\ k <= i.
Proof.
  intros.
  destruct (nbe_subtyp_completeness _ _ _ H) as [W1 [W2 [HW1 [HW2 Hs]]]].
  apply alg_nbe_ty_typ in HW2; subst.
  destruct (presup_subtyp _ _ _ H) as [_ [l [HW _]]].
  inversion Hs; subst; simpl in *; try contradiction.
  exists i0; split; auto. eapply alg_nbe_ty_nf_typ; eauto.
Qed.

Lemma alg_subtyp_univ_le : forall Γ i j, {{ Γ ⊢ Type@i ⊆ Type@j }} -> i <= j.
Proof.
  intros. destruct (alg_subtyp_typ_form _ (nf_typ i) _ H) as [k [Heq ?]]. inversion Heq; subst; auto.
Qed.

Lemma alg_subtyp_from_nbe : forall Γ A (A' : nf) B (B' : nf) i j,
    {{ Γ ⊢ A ≈ A' : Type@i }} -> {{ Γ ⊢ B ≈ B' : Type@j }} -> alg_subtyping_nf A' B' -> {{ Γ ⊢ A ⊆ B }}.
Proof.
  intros.
  destruct (presup_exp_eq _ _ _ _ H) as [? [? [? ?]]].
  destruct (presup_exp_eq _ _ _ _ H0) as [? [? [? ?]]].
  eapply alg_subtyp_trans; [eapply subtyp_refl_eq; eauto|].
  eapply alg_subtyp_trans; [eapply alg_subtyping_nf_sound; eauto|].
  eapply alg_subtyp_refl_eq_sym; eauto.
Qed.

Lemma alg_subtyp_pi_form : forall Γ (W : nf) A0 B0, {{ Γ ⊢ W ⊆ Π A0 B0 }} ->
    exists (A B : nf) l, W = nf_pi A B /\ {{ Γ ⊢ A ≈ A0 : Type@l }} /\ {{ Γ, A0 ⊢ B ⊆ B0 }}.
Proof.
  intros.
  destruct (nbe_subtyp_completeness _ _ _ H) as [W1 [W2 [HW1 [HW2 Hs]]]].
  destruct (alg_nbe_ty_pi_inv _ _ _ _ HW2) as [A0' [B0' [-> [HA0 HB0]]]].
  destruct (presup_subtyp _ _ _ H) as [HΓ [l1 [HW HPi0]]].
  inversion Hs; subst; simpl in *; try contradiction.
  destruct (alg_nbe_ty_nf_pi _ _ _ _ _ HW HW1) as [Aw [Bw ->]].
  destruct (alg_nbe_ty_pi_inv _ _ _ _ HW1) as [A1 [B1 [Heq [HA HB]]]].
  inversion Heq; subst.
  destruct (wf_pi_inv _ _ _ _ HW) as [j [HAj [HBj _]]].
  destruct (wf_pi_inv _ _ _ _ HPi0) as [j0 [HA0j [HB0j _]]].
  pose proof (alg_nbe_ty_sound _ _ _ _ HAj HA) as HAeq.
  pose proof (alg_nbe_ty_sound _ _ _ _ HA0j HA0) as HA0eq.
  assert {{ Γ ⊢ Aw ≈ A0 : Type@(max j j0) }} as HAA0.
  { eapply wf_exp_eq_trans; [eapply alg_exp_eq_lift_max_l; eauto|].
    eapply wf_exp_eq_sym. eapply alg_exp_eq_lift_max_r; eauto. }
  exists Aw, Bw, (max j j0). repeat split; auto.
  destruct (ctx_sub_extend_eq _ _ _ _ HAA0) as [_ Hsub].
  pose proof (alg_nbe_ty_sound _ _ _ _ HBj HB) as HBeq.
  pose proof (alg_nbe_ty_sound _ _ _ _ HB0j HB0) as HB0eq.
  eapply alg_subtyp_from_nbe; eauto. eapply ctx_sub_exp_eq; eauto.
Qed.

Lemma alg_subtyp_sigma_form : forall Γ (W : nf) A0 B0, {{ Γ ⊢ W ⊆ Σ A0 B0 }} ->
    exists (A B : nf) l, W = nf_sigma A B /\ {{ Γ ⊢ A ≈ A0 : Type@l }} /\ {{ Γ, A0 ⊢ B ⊆ B0 }}.
Proof.
  intros.
  destruct (nbe_subtyp_completeness _ _ _ H) as [W1 [W2 [HW1 [HW2 Hs]]]].
  destruct (alg_nbe_ty_sigma_inv _ _ _ _ HW2) as [A0' [B0' [-> [HA0 HB0]]]].
  destruct (presup_subtyp _ _ _ H) as [HΓ [l1 [HW HPi0]]].
  inversion Hs; subst; simpl in *; try contradiction.
  destruct (alg_nbe_ty_nf_sigma _ _ _ _ _ HW HW1) as [Aw [Bw ->]].
  destruct (alg_nbe_ty_sigma_inv _ _ _ _ HW1) as [A1 [B1 [Heq [HA HB]]]].
  inversion Heq; subst.
  destruct (wf_sigma_inv _ _ _ _ HW) as [j [HAj [HBj _]]].
  destruct (wf_sigma_inv _ _ _ _ HPi0) as [j0 [HA0j [HB0j _]]].
  pose proof (alg_nbe_ty_sound _ _ _ _ HAj HA) as HAeq.
  pose proof (alg_nbe_ty_sound _ _ _ _ HA0j HA0) as HA0eq.
  assert {{ Γ ⊢ Aw ≈ A0 : Type@(max j j0) }} as HAA0.
  { eapply wf_exp_eq_trans; [eapply alg_exp_eq_lift_max_l; eauto|].
    eapply wf_exp_eq_sym. eapply alg_exp_eq_lift_max_r; eauto. }
  exists Aw, Bw, (max j j0). repeat split; auto.
  destruct (ctx_sub_extend_eq _ _ _ _ HAA0) as [_ Hsub].
  pose proof (alg_nbe_ty_sound _ _ _ _ HBj HB) as HBeq.
  pose proof (alg_nbe_ty_sound _ _ _ _ HB0j HB0) as HB0eq.
  eapply alg_subtyp_from_nbe; eauto. eapply ctx_sub_exp_eq; eauto.
Qed.

Lemma alg_check_of_infer : forall Γ M (W : nf) T, {{ Γ ⊢a M ⟹ W }} -> {{ Γ ⊢ W ⊆ T }} -> {{ Γ ⊢a M ⟸ T }}.
Proof.
  intros. destruct (nbe_subtyp_completeness _ _ _ H0) as [W1 [W2 [? [? ?]]]].
  econstructor; eauto. econstructor; eauto.
Qed.

Definition alg_infer_complete_prop (M : exp) : Prop :=
  forall Γ T, {{ Γ ⊢ M : T }} -> exists (W : nf), {{ Γ ⊢a M ⟹ W }} /\ {{ Γ ⊢ W ⊆ T }}.

Lemma alg_check_of_IH : forall M, alg_infer_complete_prop M -> forall Γ T, {{ Γ ⊢ M : T }} -> {{ Γ ⊢a M ⟸ T }}.
Proof. intros. destruct (H _ _ H0) as [W [? ?]]. eapply alg_check_of_infer; eauto. Qed.

Lemma alg_infer_typ_of_IH : forall M Γ i, alg_infer_complete_prop M -> {{ Γ ⊢ M : Type@i }} ->
    exists k, {{ Γ ⊢a M ⟹ Type@k }} /\ k <= i.
Proof.
  intros. destruct (H _ _ H0) as [W [? HW]].
  destruct (alg_subtyp_typ_form _ _ _ HW) as [k [-> ?]]. eauto.
Qed.

Lemma alg_type_infer_complete : forall M, user_exp M -> alg_infer_complete_prop M.
Proof.
  induction 1; unfold alg_infer_complete_prop; intros Γ T HT.
  - (* typ *)
    eexists (nf_typ (S i)). split; [econstructor|]. eapply wf_typ_inv; eauto.
  - (* nat *)
    eexists (nf_typ 0). split; [econstructor|]. eapply wf_nat_inv; eauto.
  - (* zero *)
    eexists nf_nat. split; [econstructor|]. eapply wf_zero_inv; eauto.
  - (* succ *)
    destruct (wf_succ_inv _ _ _ HT) as [HM Hs].
    eexists nf_nat. split; auto. econstructor. eapply alg_check_of_IH; eauto.
  - (* natrec *)
    destruct (wf_natrec_inv _ _ _ _ _ _ HT) as [i [HA [HMZ [HMS [HM Hs]]]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk _]].
    assert {{ Γ ⊢ A[Id,,M] : Type@i }} as HBN by (eapply alg_subst_typ; eauto).
    destruct (nbe_ty_exists _ _ _ HBN) as [B HB].
    exists B. split.
    + econstructor; eauto using alg_check_of_IH.
    + eapply alg_subtyp_trans; eauto. eapply alg_subtyp_refl_eq_sym. eapply alg_nbe_ty_sound; eauto.
  - (* pi *)
    destruct (wf_pi_inv _ _ _ _ HT) as [i [HA [HB Hs]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp2 HB) as [k' [HBk ?]].
    eexists (nf_typ (max k k')). split; [econstructor; eauto|].
    eapply alg_subtyp_trans; eauto. eapply subtyp_univ_le; [eapply presup_exp; eauto | lia].
  - (* fn *)
    destruct (wf_fn_inv _ _ _ _ HT) as [i [B0 [HA [HB0 [HM Hs]]]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    destruct (IHuser_exp2 _ _ HM) as [B [HMB HBB0]].
    destruct (nbe_ty_exists _ _ _ HA) as [C HC].
    exists (nf_pi C B). split; [econstructor; eauto|].
    eapply alg_subtyp_trans; eauto.
    pose proof (alg_nbe_ty_sound _ _ _ _ HA HC) as HAC.
    destruct (presup_exp_eq _ _ _ _ HAC) as [_ [_ [HC' _]]].
    destruct (presup_subtyp _ _ _ HBB0) as [_ [l [HBl HB0l]]].
    destruct (ctx_sub_extend_eq _ _ _ _ HAC) as [_ Hsub].
    simpl. eapply wf_subtyp_pi with (i := max i l).
    + eapply alg_exp_lift_max_l; eauto.
    + eapply alg_exp_lift_max_l; eauto.
    + eapply alg_exp_eq_lift_max_l, wf_exp_eq_sym; eauto.
    + eapply alg_exp_lift_max_r. eapply ctx_sub_exp; eauto.
    + eapply alg_exp_lift_max_r; eauto.
    + eauto.
  - (* app *)
    destruct (wf_app_inv _ _ _ _ HT) as [i [A0 [B0 [HA0 [HB0 [HM [HN Hs]]]]]]].
    destruct (IHuser_exp1 _ _ HM) as [WM [HMW HWM]].
    destruct (alg_subtyp_pi_form _ _ _ _ HWM) as [A [B [l [-> [HAA0 HBB0]]]]].
    assert {{ Γ ⊢ N : A }} by (eapply exp_conv; eauto; eapply wf_exp_eq_sym; eauto).
    destruct (presup_exp _ _ _ HM) as [HΓ _].
    pose proof (alg_type_infer_sound _ _ _ HMW HΓ) as HMPi.
    destruct (presup_exp _ _ _ HMPi) as [_ [l' HPi]].
    simpl in HPi. destruct (wf_pi_inv _ _ _ _ HPi) as [j [HAj [HBj _]]].
    assert {{ Γ ⊢ B[Id,,N] : Type@j }} as HBN by (eapply alg_subst_typ; eauto).
    destruct (nbe_ty_exists _ _ _ HBN) as [C HC].
    exists C. split; [econstructor; eauto using alg_check_of_IH|].
    eapply alg_subtyp_trans; [eapply alg_subtyp_refl_eq_sym, alg_nbe_ty_sound; eauto|].
    eapply alg_subtyp_trans; eauto.
    eapply subtyp_sub; eauto. eapply sub_id_extend; eauto.
  - (* sigma *)
    destruct (wf_sigma_inv _ _ _ _ HT) as [i [HA [HB Hs]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp2 HB) as [k' [HBk ?]].
    eexists (nf_typ (max k k')). split; [econstructor; eauto|].
    eapply alg_subtyp_trans; eauto. eapply subtyp_univ_le; [eapply presup_exp; eauto | lia].
  - (* pair *)
    destruct (wf_pair_inv _ _ _ _ _ _ HT) as [i [HA [HB [HM [HN Hs]]]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp2 HA) as [k [HAk ?]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp4 HB) as [k' [HBk ?]].
    destruct (nbe_ty_exists _ _ _ HA) as [A' HA'].
    destruct (nbe_ty_exists _ _ _ HB) as [C HC].
    exists (nf_sigma A' C). split; [econstructor; eauto using alg_check_of_IH|].
    eapply alg_subtyp_trans; eauto. simpl.
    eapply alg_subtyp_refl_eq_sym. eapply wf_exp_eq_sigma_cong; eauto; eapply alg_nbe_ty_sound; eauto.
  - (* fst *)
    destruct (wf_fst_inv _ _ _ HT) as [i [A0 [B0 [HA0 [HB0 [HM Hs]]]]]].
    destruct (IHuser_exp _ _ HM) as [WM [HMW HWM]].
    destruct (alg_subtyp_sigma_form _ _ _ _ HWM) as [A [B [l [-> [HAA0 HBB0]]]]].
    exists A. split; [econstructor; eauto|].
    eapply alg_subtyp_trans; eauto. eapply subtyp_refl_eq; eauto.
  - (* snd *)
    destruct (wf_snd_inv _ _ _ HT) as [i [A0 [B0 [HA0 [HB0 [HM Hs]]]]]].
    destruct (IHuser_exp _ _ HM) as [WM [HMW HWM]].
    destruct (alg_subtyp_sigma_form _ _ _ _ HWM) as [A [B [l [-> [HAA0 HBB0]]]]].
    destruct (presup_exp _ _ _ HM) as [HΓ _].
    pose proof (alg_type_infer_sound _ _ _ HMW HΓ) as HMS.
    destruct (presup_exp _ _ _ HMS) as [_ [l' HS]].
    simpl in HS. destruct (wf_sigma_inv _ _ _ _ HS) as [j [HAj [HBj _]]].
    assert {{ Γ ⊢ fst M : A }} by (econstructor; eauto).
    assert {{ Γ ⊢ B[Id,,fst M] : Type@j }} as HBN by (eapply alg_subst_typ; eauto).
    destruct (nbe_ty_exists _ _ _ HBN) as [C HC].
    exists C. split; [econstructor; eauto|].
    eapply alg_subtyp_trans; [eapply alg_subtyp_refl_eq_sym, alg_nbe_ty_sound; eauto|].
    eapply alg_subtyp_trans; eauto.
    eapply subtyp_sub; eauto. eapply sub_id_extend; eauto. econstructor; eauto.
  - (* eq *)
    destruct (wf_eq_inv _ _ _ _ _ HT) as [i [HA [HM1 [HM2 Hs]]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    eexists (nf_typ k). split; [econstructor; eauto using alg_check_of_IH|].
    eapply alg_subtyp_trans; eauto. eapply subtyp_univ_le; [eapply presup_exp; eauto | lia].
  - (* refl *)
    destruct (wf_refl_inv _ _ _ _ HT) as [i [HA [HM Hs]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    destruct (nbe_ty_exists _ _ _ HA) as [C HC].
    destruct (nbe_exists _ _ _ HM) as [N HN].
    exists (nf_eq C N N). split; [econstructor; eauto using alg_check_of_IH|].
    eapply alg_subtyp_trans; eauto. simpl.
    eapply alg_subtyp_refl_eq_sym. eapply wf_exp_eq_eq_cong; eauto.
    + eapply alg_nbe_ty_sound; eauto.
    + eapply alg_nbe_sound; eauto.
    + eapply alg_nbe_sound; eauto.
  - (* eqrec *)
    destruct (wf_eqrec_inv _ _ _ _ _ _ _ _ HT) as [i [j [HA [HM1 [HM2 [HB [HBR [HN Hs]]]]]]]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp1 HA) as [k [HAk ?]].
    destruct (alg_infer_typ_of_IH _ _ _ IHuser_exp2 HB) as [k' [HBk ?]].
    destruct (presup_subtyp _ _ _ Hs) as [_ [l [HBl _]]].
    destruct (nbe_ty_exists _ _ _ HBl) as [C HC].
    exists C. split; [econstructor; eauto using alg_check_of_IH|].
    eapply alg_subtyp_trans; eauto. eapply alg_subtyp_refl_eq_sym, alg_nbe_ty_sound; eauto.
  - (* var *)
    destruct (wf_var_inv _ _ _ HT) as [HΓ [A [Hx Hs]]].
    destruct (ctx_lookup_wf _ _ _ HΓ Hx) as [i HA].
    destruct (nbe_ty_exists _ _ _ HA) as [B HB].
    exists B. split; [econstructor; eauto|].
    eapply alg_subtyp_trans; eauto. eapply alg_subtyp_refl_eq_sym, alg_nbe_ty_sound; eauto.
Qed.

Theorem alg_type_check_complete : forall {Γ A M},
    user_exp M ->
    {{ Γ ⊢ M : A }} ->
    {{ Γ ⊢a M ⟸ A }}.
Proof. intros. eapply alg_check_of_IH; eauto using alg_type_infer_complete. Qed.
