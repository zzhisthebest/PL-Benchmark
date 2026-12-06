Require Import Metalib.Metatheory.

Require Import Observations Infrastructure target_inf.

From Stdlib Require Import Lia.


(** * Local closure via bound-index degree *)

Fixpoint lcb (k : nat) (e : exp) : Prop :=
  match e with
  | trm_var_b n => n < k
  | trm_var_f _ => True
  | trm_unit => True
  | trm_lit _ => True
  | trm_abs e1 => lcb (S k) e1
  | trm_app e1 e2 => lcb k e1 /\ lcb k e2
  | trm_pair e1 e2 => lcb k e1 /\ lcb k e2
  | trm_rcd _ e1 => lcb k e1
  | trm_proj e1 _ => lcb k e1
  | trm_capp _ e1 => lcb k e1
  end.

Fixpoint esize (e : exp) : nat :=
  match e with
  | trm_abs e1 => S (esize e1)
  | trm_app e1 e2 => S (esize e1 + esize e2)
  | trm_pair e1 e2 => S (esize e1 + esize e2)
  | trm_rcd _ e1 => S (esize e1)
  | trm_proj e1 _ => S (esize e1)
  | trm_capp _ e1 => S (esize e1)
  | _ => 1
  end.

Lemma lcb_mono : forall e k k', lcb k e -> k <= k' -> lcb k' e.
Proof.
  induction e; simpl; intros; intuition eauto with arith; try lia.
Qed.

Lemma esize_open_var : forall e k x,
    esize (open_exp_wrt_exp_rec k (trm_var_f x) e) = esize e.
Proof.
  induction e; simpl; intros; auto.
  destruct (lt_eq_lt_dec n k) as [[]|]; auto.
Qed.

Lemma lcb_open : forall e k u, lcb (S k) e -> lcb 0 u ->
    lcb k (open_exp_wrt_exp_rec k u e).
Proof.
  induction e; simpl; intros; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl; try lia.
  eapply lcb_mono; eauto; lia.
Qed.

Lemma lcb_open_inv : forall e k u, lcb k (open_exp_wrt_exp_rec k u e) -> lcb (S k) e.
Proof.
  induction e; simpl; intros; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[]|]; simpl in *; try lia.
Qed.

Lemma lc_lcb : forall e, lc_exp e -> lcb 0 e.
Proof.
  induction 1; simpl; intuition eauto.
  eapply lcb_open_inv. eapply (H0 (fresh nil)).
Qed.

Lemma lcb_lc_aux : forall n e, esize e < n -> lcb 0 e -> lc_exp e.
Proof.
  induction n; intros e Hs Hl; [lia|].
  destruct e; simpl in *; try lia;
    try (constructor; intuition (eapply IHn; eauto; lia)).
  constructor. intros x. eapply IHn.
  - unfold open_exp_wrt_exp. rewrite esize_open_var. lia.
  - apply lcb_open; simpl; auto.
Qed.

Lemma lcb_lc : forall e, lcb 0 e -> lc_exp e.
Proof. intros. eapply lcb_lc_aux; eauto. Qed.

Lemma value_lcb : forall v, value v -> lcb 0 v.
Proof.
  induction 1; simpl; auto.
  apply lc_lcb in H. simpl in H. auto.
Qed.

Lemma value_lc : forall v, value v -> lc_exp v.
Proof. intros. apply lcb_lc, value_lcb; auto. Qed.

(** * Determinism of reduction *)

Lemma value_no_step : forall v, value v -> forall e, step v e -> False.
Proof.
  induction 1; intros t Hs; inversion Hs; subst; eauto.
Qed.

Ltac vns :=
  match goal with
  | H : step ?v _ |- _ => exfalso; eapply (value_no_step v); [ now eauto 6 using value | exact H ]
  end.

Lemma step_det : forall t t1 t2, step t t1 -> step t t2 -> t1 = t2.
Proof.
  intros t t1 t2 H1. revert t2.
  induction H1; intros t0 H2; inversion H2; subst;
    try reflexivity; try vns;
    try (match goal with H : step _ _ |- _ => inversion H; subst; vns end);
    try (f_equal; eauto).
Qed.


(** * Multi-step reduction *)

Lemma star_trans : forall a b c, (step star) a b -> (step star) b c -> (step star) a c.
Proof. induction 1; intros; eauto using star_refl, star_step. Qed.

Lemma star_one : forall a b, step a b -> (step star) a b.
Proof. eauto using star_refl, star_step. Qed.

Lemma star_app1 : forall a b e2, lc_exp e2 -> (step star) a b ->
    (step star) (trm_app a e2) (trm_app b e2).
Proof. induction 2; eauto using star_refl, star_step, step. Qed.

Lemma star_app2 : forall v a b, value v -> (step star) a b ->
    (step star) (trm_app v a) (trm_app v b).
Proof. induction 2; eauto using star_refl, star_step, step. Qed.

Lemma star_pair1 : forall a b e2, lc_exp e2 -> (step star) a b ->
    (step star) (trm_pair a e2) (trm_pair b e2).
Proof. induction 2; eauto using star_refl, star_step, step. Qed.

Lemma star_pair2 : forall v a b, value v -> (step star) a b ->
    (step star) (trm_pair v a) (trm_pair v b).
Proof. induction 2; eauto using star_refl, star_step, step. Qed.

Lemma star_capp : forall c a b, (step star) a b ->
    (step star) (trm_capp c a) (trm_capp c b).
Proof. induction 1; eauto using star_refl, star_step, step. Qed.

Lemma star_rcd : forall l a b, (step star) a b ->
    (step star) (trm_rcd l a) (trm_rcd l b).
Proof. induction 1; eauto using star_refl, star_step, step. Qed.

Lemma star_proj : forall l a b, (step star) a b ->
    (step star) (trm_proj a l) (trm_proj b l).
Proof. induction 1; eauto using star_refl, star_step, step. Qed.

Ltac vstep := match goal with H : step ?x _, V : value ?x |- _ => exfalso; exact (value_no_step _ V _ H) end.

Lemma star_val_det : forall a v1 v2, (step star) a v1 -> (step star) a v2 ->
    value v1 -> value v2 -> v1 = v2.
Proof.
  intros a v1 v2 H1. revert v2. induction H1; intros v2 H2 V1 V2.
  - inversion H2; subst; auto. all: vstep.
  - inversion H2; subst.
    + vstep.
    + assert (b = b0) by (eapply step_det; eauto). subst. eauto.
Qed.

(** * Simultaneous substitution *)

Definition senv := list (atom * exp).

Fixpoint lookup (x : atom) (g : senv) : option exp :=
  match g with
  | nil => None
  | (y, v) :: g' => if x == y then Some v else lookup x g'
  end.

Fixpoint ssubst (g : senv) (e : exp) : exp :=
  match e with
  | trm_var_b n => trm_var_b n
  | trm_var_f x => match lookup x g with Some v => v | None => trm_var_f x end
  | trm_unit => trm_unit
  | trm_lit k => trm_lit k
  | trm_abs e1 => trm_abs (ssubst g e1)
  | trm_app e1 e2 => trm_app (ssubst g e1) (ssubst g e2)
  | trm_pair e1 e2 => trm_pair (ssubst g e1) (ssubst g e2)
  | trm_rcd l e1 => trm_rcd l (ssubst g e1)
  | trm_proj e1 l => trm_proj (ssubst g e1) l
  | trm_capp c e1 => trm_capp c (ssubst g e1)
  end.

Fixpoint fv (e : exp) : atoms :=
  match e with
  | trm_var_f x => singleton x
  | trm_abs e1 => fv e1
  | trm_app e1 e2 => fv e1 `union` fv e2
  | trm_pair e1 e2 => fv e1 `union` fv e2
  | trm_rcd _ e1 => fv e1
  | trm_proj e1 _ => fv e1
  | trm_capp _ e1 => fv e1
  | _ => empty
  end.

Definition lcrange (g : senv) := forall x v, lookup x g = Some v -> lcb 0 v.

Lemma ssubst_nil : forall e, ssubst nil e = e.
Proof. induction e; simpl; f_equal; auto. Qed.

Lemma open_lcb : forall e k u, lcb k e -> open_exp_wrt_exp_rec k u e = e.
Proof.
  induction e; simpl; intros; f_equal; intuition eauto.
  destruct (lt_eq_lt_dec n k) as [[]|]; auto; lia.
Qed.

Lemma ssubst_lcb : forall e g k, lcrange g -> lcb k e -> lcb k (ssubst g e).
Proof.
  induction e; simpl; intros; intuition eauto.
  destruct (lookup x g) eqn:E; simpl; auto.
  eapply lcb_mono; [eapply H; eauto | lia].
Qed.

Lemma ssubst_open_var : forall e g x u k, x `notin` fv e -> lcrange g ->
    ssubst ((x, u) :: g) (open_exp_wrt_exp_rec k (trm_var_f x) e) =
    open_exp_wrt_exp_rec k u (ssubst g e).
Proof.
  induction e; simpl; intros; try (f_equal; eauto; fail).
  - destruct (lt_eq_lt_dec n k) as [[]|]; simpl; auto.
    destruct (x == x); congruence.
  - destruct (x == x0); [subst; exfalso; apply H; auto|].
    destruct (lookup x g) eqn:E; simpl; auto.
    rewrite open_lcb; auto. eapply lcb_mono; [eapply H0; eauto | lia].
Qed.

Lemma ssubst_close : forall t g x u k, lcb k t -> lcrange g ->
    open_exp_wrt_exp_rec k u (ssubst g (close_exp_wrt_exp_rec k x t)) =
    ssubst ((x, u) :: g) t.
Proof.
  induction t; simpl; intros; try (f_equal; intuition eauto; fail).
  - destruct (lt_ge_dec n k); [|lia]. simpl.
    destruct (lt_eq_lt_dec n k) as [[]|]; auto; lia.
  - destruct (x0 == x); subst; simpl.
    + destruct (lt_eq_lt_dec k k) as [[]|]; try lia.
      destruct (x == x); congruence.
    + destruct (x == x0); [congruence|].
      destruct (lookup x g) eqn:E; simpl; auto.
      rewrite open_lcb; auto. eapply lcb_mono; [eapply H0; eauto | lia].
Qed.

Lemma lcb_close : forall t x k, lcb k t -> lcb (S k) (close_exp_wrt_exp_rec k x t).
Proof.
  induction t; simpl; intros; intuition eauto.
  - destruct (lt_ge_dec n k); simpl; lia.
  - destruct (x0 == x); simpl; auto.
Qed.


(** * Logical relations *)

Fixpoint U (A : styp) (v : exp) : Prop :=
  match A with
  | styp_top => v = trm_unit
  | styp_nat => exists k, v = trm_lit k
  | styp_arrow A1 A2 => value v /\
      forall u, U A1 u -> exists w, (step star) (trm_app v u) w /\ U A2 w
  | styp_and A1 A2 => exists v1 v2, v = trm_pair v1 v2 /\ U A1 v1 /\ U A2 v2
  | styp_rcd l A1 => exists v1, v = trm_rcd l v1 /\ U A1 v1
  end.

Fixpoint V (A : styp) (B : styp) {struct A} : exp -> exp -> Prop :=
  match A with
  | styp_and A1 A2 => fun v1 v2 =>
      exists u1 u2, v1 = trm_pair u1 u2 /\ V A1 B u1 v2 /\ V A2 B u2 v2
  | _ =>
    (fix VR (B : styp) : exp -> exp -> Prop :=
       match B with
       | styp_and B1 B2 => fun v1 v2 =>
           exists u1 u2, v2 = trm_pair u1 u2 /\ VR B1 v1 u1 /\ VR B2 v1 u2
       | _ => fun v1 v2 => U A v1 /\ U B v2 /\
           match A, B with
           | styp_nat, styp_nat => v1 = v2
           | styp_arrow A1 A2, styp_arrow B1 B2 =>
               forall u1 u2, V A1 B1 u1 u2 -> exists w1 w2,
                 (step star) (trm_app v1 u1) w1 /\ (step star) (trm_app v2 u2) w2 /\
                 V A2 B2 w1 w2
           | styp_rcd l1 A1, styp_rcd l2 B1 => l1 = l2 ->
               exists u1 u2, v1 = trm_rcd l1 u1 /\ v2 = trm_rcd l2 u2 /\ V A1 B1 u1 u2
           | _, _ => True
           end
       end) B
  end.

Definition EU A e := exists v, (step star) e v /\ U A v.
Definition E A B e1 e2 := exists v1 v2,
    (step star) e1 v1 /\ (step star) e2 v2 /\ V A B v1 v2.

Lemma U_value : forall A v, U A v -> value v.
Proof.
  induction A; simpl; intros; repeat match goal with H : exists _, _ |- _ => destruct H end;
    intuition (subst; eauto using value).
Qed.

Lemma V_andR : forall A B1 B2 v1 v2,
    V A (styp_and B1 B2) v1 v2 <->
    exists u1 u2, v2 = trm_pair u1 u2 /\ V A B1 v1 u1 /\ V A B2 v1 u2.
Proof.
  induction A; intros; try (simpl; reflexivity).
  simpl V at 1. split.
  - intros (a1 & a2 & -> & H1 & H2).
    apply IHA1 in H1. apply IHA2 in H2.
    destruct H1 as (u1 & u2 & -> & H11 & H12).
    destruct H2 as (u1' & u2' & E & H21 & H22). inversion E; subst.
    exists u1', u2'. simpl. intuition eauto 7.
  - intros (u1 & u2 & -> & H1 & H2). simpl in H1, H2.
    destruct H1 as (a1 & a2 & -> & H11 & H12).
    destruct H2 as (a1' & a2' & E & H21 & H22). inversion E; subst.
    exists a1', a2'. split; auto. split; [apply IHA1 | apply IHA2]; eauto.
Qed.

Lemma V_and_l : forall A1 A2 B v1 v2,
    V (styp_and A1 A2) B v1 v2 <->
    exists u1 u2, v1 = trm_pair u1 u2 /\ V A1 B u1 v2 /\ V A2 B u2 v2.
Proof. reflexivity. Qed.

Definition notand (A : styp) := match A with styp_and _ _ => False | _ => True end.

Ltac destr_ex :=
  repeat match goal with
         | H : exists _, _ |- _ => destruct H
         | H : _ /\ _ |- _ => destruct H
         end.

Lemma V_U : forall A B v1 v2, V A B v1 v2 -> U A v1 /\ U B v2.
Proof.
  induction A; intros B; induction B; intros v1 v2 H;
    try (apply V_andR in H; destruct H as (u1 & u2 & -> & H1 & H2);
         apply IHB1 in H1; apply IHB2 in H2; split; [tauto | exists u1, u2; tauto]; fail);
    try (simpl in H |- *; tauto);
    (apply V_and_l in H; destruct H as (u1 & u2 & -> & H1 & H2);
     apply IHA1 in H1; apply IHA2 in H2; split; [exists u1, u2; tauto | tauto]).
Qed.

Lemma V_sym : forall A B v1 v2, V A B v1 v2 <-> V B A v2 v1.
Proof.
  induction A as [| |A1 IHA1 A2 IHA2|A1 IHA1 A2 IHA2|l A IHA]; intros B.
  3: { intros v1 v2. rewrite (V_and_l A1 A2 B), (V_andR B A1 A2).
       split; intros (u1 & u2 & -> & H1 & H2); exists u1, u2; split; auto;
         (split; [apply IHA1 | apply IHA2]; auto). }
  all: induction B as [| |B1 IHB1 B2 IHB2|B1 IHB1 B2 IHB2|l' B IHB]; intros v1 v2.
  all: try (rewrite V_andR, V_and_l; split; intros (u1 & u2 & -> & H1 & H2);
            exists u1, u2; split; auto; (split; [apply IHB1 | apply IHB2]; auto); fail).
  all: try (simpl; tauto).
  - simpl. intuition congruence.
  - simpl. split; intros (Hu1 & Hu2 & H); split; auto; split; auto;
      intros u1 u2 Hr; apply IHA1 in Hr;
      destruct (H _ _ Hr) as (w1 & w2 & S1 & S2 & Hw);
      exists w2, w1; repeat split; auto; apply IHA2; auto.
  - simpl. split; intros (Hu1 & Hu2 & H); split; auto; split; auto;
      intros Hl; destruct H as (u1 & u2 & -> & -> & Hr); auto;
      exists u2, u1; repeat split; auto; apply IHA; auto.
Qed.

Lemma V_top_l : forall B v, U B v -> V styp_top B trm_unit v.
Proof.
  induction B; intros v Hv; try (simpl in *; intuition; fail).
  simpl in Hv. destruct Hv as (v1 & v2 & -> & H1 & H2). apply V_andR. exists v1, v2. auto.
Qed.

Lemma disjoint_sym : forall A B, disjoint A B -> disjoint B A.
Proof. induction 1; eauto using disjoint. Qed.

Lemma V_disjoint : forall A B, disjoint A B ->
    forall v1 v2, U A v1 -> U B v2 -> V A B v1 v2.
Proof.
  induction 1; intros v1 v2 Hu1 Hu2.
  - simpl in Hu1. subst. apply V_top_l; auto.
  - simpl in Hu2. subst. apply V_sym, V_top_l; auto.
  - simpl. split; auto. split; auto.
    intros u1 u2 Hr. apply V_U in Hr. destruct Hr as [Hr1 Hr2].
    destruct Hu1 as [_ F1]. destruct Hu2 as [_ F2].
    destruct (F1 _ Hr1) as (w1 & S1 & W1). destruct (F2 _ Hr2) as (w2 & S2 & W2).
    exists w1, w2. auto.
  - destruct Hu1 as (a1 & a2 & -> & H1 & H2). apply V_and_l. exists a1, a2. auto.
  - destruct Hu2 as (a1 & a2 & -> & H1 & H2). apply V_andR. exists a1, a2. auto.
  - simpl. split; auto. split; auto. intros _.
    destruct Hu1 as (a1 & -> & H1). destruct Hu2 as (a2 & -> & H2). exists a1, a2. auto.
  - simpl. split; auto. split; auto. intros; contradiction.
  - simpl; auto.
  - simpl; auto.
  - simpl; auto.
  - simpl; auto.
  - simpl; auto.
  - simpl; auto.
Qed.

Lemma disjoint_topArr : forall C, disjoint (styp_arrow styp_top styp_top) C.
Proof. induction C; eauto using disjoint. Qed.

Lemma disjoint_topRcd : forall l C, disjoint (styp_rcd l styp_top) C.
Proof.
  induction C; eauto using disjoint.
  destruct (Nat.eq_dec l l0); subst; eauto using disjoint.
Qed.


(** * Coercions *)

Lemma andR_lift : forall A B v w C1 C2,
    (forall v2, V A C1 v v2 -> V B C1 w v2) ->
    (forall v2, V A C2 v v2 -> V B C2 w v2) ->
    forall v2, V A (styp_and C1 C2) v v2 -> V B (styp_and C1 C2) w v2.
Proof.
  intros. apply V_andR in H1. apply V_andR.
  destruct H1 as (u1 & u2 & -> & H1 & H2). exists u1, u2; auto.
Qed.

Ltac others HU HV :=
  let H := fresh in
  pose proof (proj2 (V_U _ _ _ _ HV)) as H; exact (conj HU (conj H I)).

Lemma lc_capp_val : forall c v, value v -> lc_exp (trm_capp c v).
Proof. intros. apply lcb_lc. simpl. apply value_lcb; auto. Qed.

Lemma lc_app_val : forall v u, value v -> value u -> lc_exp (trm_app v u).
Proof. intros. apply lcb_lc. simpl. split; apply value_lcb; auto. Qed.

Lemma co_left : forall A B c, sub A B c -> forall v, U A v ->
    exists w, (step star) (trm_capp c v) w /\ U B w /\
      forall C v2, V A C v v2 -> V B C w v2.
Proof.
  induction 1; intros v Hv.
  - (* refl *)
    exists v. split; [apply star_one, step_id, (U_value _ _ Hv)|]. auto.
  - (* trans *)
    destruct (IHsub2 v Hv) as (w2 & S2 & U2 & F2).
    destruct (IHsub1 w2 U2) as (w1 & S1 & U1 & F1).
    exists w1. split; [|split; auto].
    eapply star_step; [apply step_trans, (U_value _ _ Hv)|].
    eapply star_trans; [apply star_capp, S2| exact S1].
  - (* top *)
    exists trm_unit. split; [apply star_one, step_top, (U_value _ _ Hv)|].
    split; [reflexivity|]. intros C v2 HV. apply V_top_l. apply V_U in HV; tauto.
  - (* topArr *)
    simpl in Hv. subst.
    assert (HU : U (styp_arrow styp_top styp_top) (trm_capp co_topArr trm_unit)).
    { split; [repeat constructor|]. intros u Hu. simpl in Hu. subst.
      exists trm_unit. split; [apply star_one, step_topArr | reflexivity]. }
    exists (trm_capp co_topArr trm_unit). split; [apply star_refl|]. split; auto.
    intros C v2 HV. apply V_disjoint; auto using disjoint_topArr. apply V_U in HV; tauto.
  - (* topRcd *)
    simpl in Hv. subst.
    assert (HU : U (styp_rcd l styp_top) (trm_rcd l trm_unit)) by (exists trm_unit; split; reflexivity).
    exists (trm_rcd l trm_unit). split; [apply star_one, step_topRcd|]. split; auto.
    intros C v2 HV. apply V_disjoint; auto using disjoint_topRcd. apply V_U in HV; tauto.
  - (* arr *)
    destruct Hv as [Vv Fv].
    assert (HU : U (styp_arrow B1 B2) (trm_capp (co_arr c1 c2) v)).
    { split; [constructor; auto|]. intros u Hu.
      destruct (IHsub1 u Hu) as (u' & Su & Uu' & _).
      destruct (Fv u' Uu') as (r & Sr & Ur).
      destruct (IHsub2 r Ur) as (r' & Sr' & Ur' & _).
      exists r'. split; auto.
      eapply star_step; [apply step_arr; eauto using U_value|].
      eapply star_trans; [apply star_capp, star_app2, Su; auto|].
      eapply star_trans; [apply star_capp, Sr|]. exact Sr'. }
    exists (trm_capp (co_arr c1 c2) v). split; [apply star_refl|]. split; auto.
    intros C; induction C; intros v2 HV;
      try (eapply andR_lift; eauto; fail); try (others HU HV; fail).
    destruct HV as (_ & HUv2 & HF).
    split; auto. split; auto. intros u1 u2 Hr.
    destruct (V_U _ _ _ _ Hr) as [Hu1 Hu2].
    destruct (IHsub1 u1 Hu1) as (u1' & S1 & U1 & F1).
    apply F1 in Hr.
    destruct (HF _ _ Hr) as (r1 & r2 & Sr1 & Sr2 & Hr12).
    destruct (IHsub2 r1 (proj1 (V_U _ _ _ _ Hr12))) as (r1' & Sr1' & _ & F2).
    exists r1', r2. split; [|split; auto].
    eapply star_step; [apply step_arr; eauto using U_value|].
    eapply star_trans; [apply star_capp, star_app2, S1; auto|].
    eapply star_trans; [apply star_capp, Sr1|]. exact Sr1'.
  - (* and *)
    destruct (IHsub1 v Hv) as (w1 & S1 & U1 & F1).
    destruct (IHsub2 v Hv) as (w2 & S2 & U2 & F2).
    exists (trm_pair w1 w2). split.
    + eapply star_step; [apply step_pair, (U_value _ _ Hv)|].
      eapply star_trans; [apply star_pair1, S1; apply lc_capp_val, (U_value _ _ Hv)|].
      apply star_pair2, S2. eapply U_value; eauto.
    + split; [exists w1, w2; auto|]. intros C v2 HV. apply V_and_l. exists w1, w2; auto.
  - (* andl *)
    destruct Hv as (v1 & v2 & -> & H1 & H2).
    exists v1. split; [apply star_one, step_projl; eapply U_value; eauto|]. split; auto.
    intros C v' HV. apply V_and_l in HV. destruct HV as (u1 & u2 & E & HV1 & _).
    inversion E; subst; auto.
  - (* andr *)
    destruct Hv as (v1 & v2 & -> & H1 & H2).
    exists v2. split; [apply star_one, step_projr; eapply U_value; eauto|]. split; auto.
    intros C v' HV. apply V_and_l in HV. destruct HV as (u1 & u2 & E & _ & HV2).
    inversion E; subst; auto.
  - (* distArr *)
    destruct Hv as (f & g & -> & [Vf Ff] & [Vg Fg]).
    assert (HU : U (styp_arrow A1 (styp_and A2 A3)) (trm_capp co_distArr (trm_pair f g))).
    { split; [repeat constructor; auto|]. intros u Hu.
      destruct (Ff u Hu) as (r1 & S1 & U1).
      destruct (Fg u Hu) as (r2 & S2 & U2).
      exists (trm_pair r1 r2). split; [|exists r1, r2; auto].
      eapply star_step; [apply step_distArr; eauto using U_value|].
      eapply star_trans; [apply star_pair1, S1; apply lc_app_val; eauto using U_value|].
      apply star_pair2, S2. eapply U_value; eauto. }
    exists (trm_capp co_distArr (trm_pair f g)). split; [apply star_refl|]. split; auto.
    intros C; induction C; intros v2 HV;
      try (eapply andR_lift; eauto; fail); try (others HU HV; fail).
    apply V_and_l in HV. destruct HV as (f' & g' & E & H1 & H2).
    inversion E; subst f' g'.
    destruct H1 as (_ & HUv2 & HF1). destruct H2 as (_ & _ & HF2).
    split; auto. split; auto. intros u1 u2 Hr.
    destruct (HF1 _ _ Hr) as (r1 & s1 & Sr1 & Ss1 & R1).
    destruct (HF2 _ _ Hr) as (r2 & s2 & Sr2 & Ss2 & R2).
    assert (s1 = s2).
    { eapply star_val_det; eauto; eapply U_value; eapply V_U; eauto. }
    subst s2.
    destruct (V_U _ _ _ _ Hr) as [Hu1 _].
    exists (trm_pair r1 r2), s1. split; [|split; auto; apply V_and_l; exists r1, r2; auto].
    eapply star_step; [apply step_distArr; eauto using U_value|].
    eapply star_trans; [apply star_pair1, Sr1; apply lc_app_val; eauto using U_value|].
    apply star_pair2, Sr2. exact (U_value _ _ (proj1 (V_U _ _ _ _ R1))).
  - (* rcd *)
    destruct Hv as (v1 & -> & Hv1).
    destruct (IHsub v1 Hv1) as (w1 & S1 & U1 & F1).
    assert (HU : U (styp_rcd l B) (trm_rcd l w1)) by (exists w1; split; auto).
    exists (trm_rcd l w1). split.
    + eapply star_step; [apply step_crcd, (U_value _ _ Hv1)|]. apply star_rcd, S1.
    + split; auto. intros C; induction C; intros v2 HV;
        try (eapply andR_lift; eauto; fail); try (others HU HV; fail).
      destruct HV as (_ & HUv2 & HF). split; auto. split; auto.
      intros Hl. destruct (HF Hl) as (u1 & u2 & E & -> & Hr).
      inversion E; subst. exists w1, u2. auto.
  - (* distRcd *)
    destruct Hv as (a' & b' & -> & (a & -> & Ha) & (b & -> & Hb)).
    assert (HU : U (styp_rcd l (styp_and A B)) (trm_rcd l (trm_pair a b)))
      by (exists (trm_pair a b); split; auto; exists a, b; auto).
    exists (trm_rcd l (trm_pair a b)). split.
    + apply star_one, step_distRcd; eapply U_value; eauto.
    + split; auto. intros C; induction C; intros v2 HV;
        try (eapply andR_lift; eauto; fail); try (others HU HV; fail).
      apply V_and_l in HV. destruct HV as (a1 & b1 & E & H1 & H2).
      inversion E; subst a1 b1.
      destruct H1 as (_ & HUv2 & HF1). destruct H2 as (_ & _ & HF2).
      split; auto. split; auto. intros Hl.
      destruct (HF1 Hl) as (u1 & u2 & E1 & -> & R1).
      destruct (HF2 Hl) as (u1' & u2' & E2 & E3 & R2).
      inversion E1; inversion E2; inversion E3; subst.
      exists (trm_pair u1 u1'), u2'. split; auto. split; auto.
      apply V_and_l. exists u1, u1'. auto.
Qed.

Lemma co_both : forall A1 B1 c1 A2 B2 c2 v1 v2,
    sub A1 B1 c1 -> sub A2 B2 c2 -> V A1 A2 v1 v2 ->
    E B1 B2 (trm_capp c1 v1) (trm_capp c2 v2).
Proof.
  intros. destruct (V_U _ _ _ _ H1) as [U1 U2].
  destruct (co_left _ _ _ H v1 U1) as (w1 & S1 & _ & F1).
  destruct (co_left _ _ _ H0 v2 U2) as (w2 & S2 & _ & F2).
  apply F1, V_sym, F2, V_sym in H1.
  exists w1, w2. auto.
Qed.


(** * Open logical relation *)

Inductive UG : sctx -> senv -> Prop :=
  | UG_nil : UG nil nil
  | UG_cons : forall x A v GG g, UG GG g -> U A v -> UG ((x, A) :: GG) ((x, v) :: g).

Inductive G : sctx -> senv -> senv -> Prop :=
  | G_nil : G nil nil nil
  | G_cons : forall x A v1 v2 GG g1 g2, G GG g1 g2 -> V A A v1 v2 ->
      G ((x, A) :: GG) ((x, v1) :: g1) ((x, v2) :: g2).

Lemma UG_lcrange : forall GG g, UG GG g -> lcrange g.
Proof.
  induction 1; intros y w Hl; simpl in Hl; [discriminate|].
  destruct (y == x); [inversion Hl; subst; apply value_lcb, (U_value A); auto | eauto].
Qed.

Lemma G_UG : forall GG g1 g2, G GG g1 g2 -> UG GG g1 /\ UG GG g2.
Proof.
  induction 1; [split; constructor|].
  destruct (V_U _ _ _ _ H0). destruct IHG. split; constructor; auto.
Qed.

Lemma UG_lookup : forall GG g, UG GG g -> forall x A, uniq GG -> binds x A GG ->
    exists v, lookup x g = Some v /\ U A v.
Proof.
  induction 1; intros y B Hu Hb; [inversion Hb|].
  apply binds_cons_uniq_1 in Hb; auto. simpl.
  destruct Hb as [(-> & -> & _) | (Hb & Hne)].
  - destruct (x == x); [eauto | congruence].
  - destruct (y == x); [congruence|]. apply uniq_cons_1 in Hu. eauto.
Qed.

Lemma G_lookup : forall GG g1 g2, G GG g1 g2 -> forall x A, uniq GG -> binds x A GG ->
    exists v1 v2, lookup x g1 = Some v1 /\ lookup x g2 = Some v2 /\ V A A v1 v2.
Proof.
  induction 1; intros y B Hu Hb; [inversion Hb|].
  apply binds_cons_uniq_1 in Hb; auto. simpl.
  destruct Hb as [(-> & -> & _) | (Hb & Hne)].
  - destruct (x == x); [eauto | congruence].
  - destruct (y == x); [congruence|]. apply uniq_cons_1 in Hu. eauto.
Qed.

Definition UR GG e A := lcb 0 e /\ forall g, UG GG g -> EU A (ssubst g e).

Definition LR GG e1 e2 A := UR GG e1 A /\ UR GG e2 A /\
  forall g1 g2, G GG g1 g2 -> E A A (ssubst g1 e1) (ssubst g2 e2).

Lemma lc_ssubst : forall GG g e, UG GG g -> lcb 0 e -> lc_exp (ssubst g e).
Proof. intros. apply lcb_lc, ssubst_lcb; eauto using UG_lcrange. Qed.

(** ** Compatibility lemmas *)

Lemma LR_unit : forall GG, LR GG trm_unit trm_unit styp_top.
Proof.
  intros. unfold LR, UR, EU, E. simpl.
  repeat split; intros; eauto using star_refl.
  exists trm_unit, trm_unit. repeat split; apply star_refl.
Qed.

Lemma LR_lit : forall GG k, LR GG (trm_lit k) (trm_lit k) styp_nat.
Proof.
  intros. unfold LR, UR, EU, E. simpl.
  repeat split; intros; eauto using star_refl.
  exists (trm_lit k), (trm_lit k). repeat split; eauto using star_refl.
Qed.

Lemma LR_var : forall GG x A, uniq GG -> binds x A GG ->
    LR GG (trm_var_f x) (trm_var_f x) A.
Proof.
  intros. unfold LR, UR, EU, E. simpl.
  split; [|split]; [split; auto; intros g Hg; destruct (UG_lookup _ _ Hg x A) as (v & -> & Hv);
                    eauto using star_refl ..|].
  intros g1 g2 Hg. destruct (G_lookup _ _ _ Hg x A) as (v1 & v2 & -> & -> & Hv); auto.
  exists v1, v2. auto using star_refl.
Qed.

Lemma UR_app : forall GG e1 e2 A1 A2,
    UR GG e1 (styp_arrow A1 A2) -> UR GG e2 A1 -> UR GG (trm_app e1 e2) A2.
Proof.
  intros GG e1 e2 A1 A2 [L1 H1] [L2 H2]. split; [simpl; auto|].
  intros g Hg. simpl.
  destruct (H1 g Hg) as (v1 & S1 & [Vv1 F]).
  destruct (H2 g Hg) as (v2 & S2 & U2).
  destruct (F v2 U2) as (w & Sw & Uw).
  exists w. split; auto.
  eapply star_trans; [apply star_app1; [eapply lc_ssubst; eauto | exact S1]|].
  eapply star_trans; [apply star_app2; [exact Vv1 | exact S2]|]. exact Sw.
Qed.

Lemma LR_app : forall GG e1 e1' e2 e2' A1 A2,
    LR GG e1 e1' (styp_arrow A1 A2) -> LR GG e2 e2' A1 ->
    LR GG (trm_app e1 e2) (trm_app e1' e2') A2.
Proof.
  intros GG e1 e1' e2 e2' A1 A2 (U1 & U1' & H1) (U2 & U2' & H2).
  split; [eapply UR_app; eauto|]. split; [eapply UR_app; eauto|].
  intros g1 g2 Hg. simpl.
  destruct (H1 g1 g2 Hg) as (v1 & v1' & S1 & S1' & HV1).
  destruct (H2 g1 g2 Hg) as (v2 & v2' & S2 & S2' & HV2).
  destruct HV1 as ([Vv1 _] & [Vv1' _] & F).
  destruct (F _ _ HV2) as (w & w' & Sw & Sw' & HW).
  destruct (G_UG _ _ _ Hg) as [Hg1 Hg2].
  exists w, w'. split; [|split; auto].
  - eapply star_trans; [apply star_app1; [eapply lc_ssubst; eauto; apply U2 | exact S1]|].
    eapply star_trans; [apply star_app2; [exact Vv1 | exact S2]|]. exact Sw.
  - eapply star_trans; [apply star_app1; [eapply lc_ssubst; eauto; apply U2' | exact S1']|].
    eapply star_trans; [apply star_app2; [exact Vv1' | exact S2']|]. exact Sw'.
Qed.

Lemma UR_pair : forall GG e1 e2 A1 A2,
    UR GG e1 A1 -> UR GG e2 A2 -> UR GG (trm_pair e1 e2) (styp_and A1 A2).
Proof.
  intros GG e1 e2 A1 A2 [L1 H1] [L2 H2]. split; [simpl; auto|].
  intros g Hg. simpl.
  destruct (H1 g Hg) as (v1 & S1 & U1).
  destruct (H2 g Hg) as (v2 & S2 & U2).
  exists (trm_pair v1 v2). split; [|exists v1, v2; auto].
  eapply star_trans; [apply star_pair1; [eapply lc_ssubst; eauto | exact S1]|].
  apply star_pair2; [eapply U_value; eauto | exact S2].
Qed.

Lemma LR_pair : forall GG e1 e1' e2 e2' A1 A2,
    LR GG e1 e1' A1 -> LR GG e2 e2' A2 -> disjoint A1 A2 ->
    LR GG (trm_pair e1 e2) (trm_pair e1' e2') (styp_and A1 A2).
Proof.
  intros GG e1 e1' e2 e2' A1 A2 (U1 & U1' & H1) (U2 & U2' & H2) Hd.
  split; [eapply UR_pair; eauto|]. split; [eapply UR_pair; eauto|].
  intros g1 g2 Hg. simpl.
  destruct (H1 g1 g2 Hg) as (v1 & v1' & S1 & S1' & HV1).
  destruct (H2 g1 g2 Hg) as (v2 & v2' & S2 & S2' & HV2).
  destruct (V_U _ _ _ _ HV1) as [Uv1 Uv1'].
  destruct (V_U _ _ _ _ HV2) as [Uv2 Uv2'].
  destruct (G_UG _ _ _ Hg) as [Hg1 Hg2].
  exists (trm_pair v1 v2), (trm_pair v1' v2'). split; [|split].
  - eapply star_trans; [apply star_pair1; [eapply lc_ssubst; eauto; apply U2 | exact S1]|].
    apply star_pair2; [eapply U_value; eauto | exact S2].
  - eapply star_trans; [apply star_pair1; [eapply lc_ssubst; eauto; apply U2' | exact S1']|].
    apply star_pair2; [eapply U_value; eauto | exact S2'].
  - apply V_and_l. exists v1, v2. split; auto. split; apply V_andR; exists v1', v2';
      (split; [reflexivity|]); split; auto; apply V_disjoint; auto using disjoint_sym.
Qed.

Lemma UR_rcd : forall GG e A l, UR GG e A -> UR GG (trm_rcd l e) (styp_rcd l A).
Proof.
  intros GG e A l [L H]. split; [simpl; auto|].
  intros g Hg. simpl. destruct (H g Hg) as (v & S & Uv).
  exists (trm_rcd l v). split; [apply star_rcd; auto | exists v; auto].
Qed.

Lemma LR_rcd : forall GG e1 e2 A l, LR GG e1 e2 A ->
    LR GG (trm_rcd l e1) (trm_rcd l e2) (styp_rcd l A).
Proof.
  intros GG e1 e2 A l (U1 & U2 & H).
  split; [apply UR_rcd; auto|]. split; [apply UR_rcd; auto|].
  intros g1 g2 Hg. simpl. destruct (H g1 g2 Hg) as (v1 & v2 & S1 & S2 & HV).
  destruct (V_U _ _ _ _ HV).
  exists (trm_rcd l v1), (trm_rcd l v2).
  split; [apply star_rcd; auto|]. split; [apply star_rcd; auto|].
  simpl. split; [exists v1; auto|]. split; [exists v2; auto|]. intros _. eauto.
Qed.

Lemma UR_proj : forall GG e A l, UR GG e (styp_rcd l A) -> UR GG (trm_proj e l) A.
Proof.
  intros GG e A l [L H]. split; [simpl; auto|].
  intros g Hg. simpl. destruct (H g Hg) as (v & S & (v' & -> & Uv)).
  exists v'. split; auto.
  eapply star_trans; [apply star_proj, S|]. apply star_one, step_projRcd. eapply U_value; eauto.
Qed.

Lemma LR_proj : forall GG e1 e2 A l, LR GG e1 e2 (styp_rcd l A) ->
    LR GG (trm_proj e1 l) (trm_proj e2 l) A.
Proof.
  intros GG e1 e2 A l (U1 & U2 & H).
  split; [eapply UR_proj; eauto|]. split; [eapply UR_proj; eauto|].
  intros g1 g2 Hg. simpl. destruct (H g1 g2 Hg) as (v1 & v2 & S1 & S2 & HV).
  destruct HV as (_ & _ & HF). destruct (HF eq_refl) as (u1 & u2 & -> & -> & Hr).
  destruct (V_U _ _ _ _ Hr).
  exists u1, u2. split; [|split; auto].
  - eapply star_trans; [apply star_proj, S1|]. apply star_one, step_projRcd. eapply U_value; eauto.
  - eapply star_trans; [apply star_proj, S2|]. apply star_one, step_projRcd. eapply U_value; eauto.
Qed.

Lemma UR_capp : forall GG e A B c, UR GG e B -> sub B A c -> UR GG (trm_capp c e) A.
Proof.
  intros GG e A B c [L H] Hs. split; [simpl; auto|].
  intros g Hg. simpl. destruct (H g Hg) as (v & S & Uv).
  destruct (co_left _ _ _ Hs v Uv) as (w & Sw & Uw & _).
  exists w. split; auto. eapply star_trans; [apply star_capp, S | exact Sw].
Qed.

Lemma LR_capp : forall GG e1 e2 A B c1 c2, LR GG e1 e2 B -> sub B A c1 -> sub B A c2 ->
    LR GG (trm_capp c1 e1) (trm_capp c2 e2) A.
Proof.
  intros GG e1 e2 A B c1 c2 (U1 & U2 & H) Hs1 Hs2.
  split; [eapply UR_capp; eauto|]. split; [eapply UR_capp; eauto|].
  intros g1 g2 Hg. simpl. destruct (H g1 g2 Hg) as (v1 & v2 & S1 & S2 & HV).
  destruct (co_both _ _ _ _ _ _ _ _ Hs1 Hs2 HV) as (w1 & w2 & Sw1 & Sw2 & HW).
  exists w1, w2. split; [|split; auto].
  - eapply star_trans; [apply star_capp, S1 | exact Sw1].
  - eapply star_trans; [apply star_capp, S2 | exact Sw2].
Qed.

Definition opens_to (b : exp) (x : atom) (t : exp) :=
  forall g u, lcrange g -> lcb 0 u -> open_exp_wrt_exp (ssubst g b) u = ssubst ((x, u) :: g) t.

Lemma U_abs : forall GG g A B x b t, lcb 1 b -> opens_to b x t ->
    UR ((x, A) :: GG) t B -> UG GG g -> U (styp_arrow A B) (trm_abs (ssubst g b)).
Proof.
  intros GG g A B x b t Lb Ho [_ Ht] Hg.
  assert (Hlc : lc_exp (trm_abs (ssubst g b))).
  { apply lcb_lc. simpl. apply ssubst_lcb; eauto using UG_lcrange. }
  split; [constructor; auto|].
  intros u Hu. destruct (Ht ((x, u) :: g)) as (w & Sw & Uw); [constructor; auto|].
  exists w. split; auto.
  eapply star_step; [apply step_beta; [exact Hlc | eapply U_value; eauto]|].
  rewrite Ho; eauto using UG_lcrange, value_lcb, U_value.
Qed.

Lemma UR_abs : forall GG A B x b t, lcb 1 b -> opens_to b x t ->
    UR ((x, A) :: GG) t B -> UR GG (trm_abs b) (styp_arrow A B).
Proof.
  intros. split; [simpl; auto|]. intros g Hg.
  exists (trm_abs (ssubst g b)). split; [apply star_refl|]. eapply U_abs; eauto.
Qed.

Lemma LR_abs : forall GG A B x b1 b2 t1 t2,
    lcb 1 b1 -> lcb 1 b2 -> opens_to b1 x t1 -> opens_to b2 x t2 ->
    LR ((x, A) :: GG) t1 t2 B -> LR GG (trm_abs b1) (trm_abs b2) (styp_arrow A B).
Proof.
  intros GG A B x b1 b2 t1 t2 L1 L2 O1 O2 (U1 & U2 & H).
  split; [eapply UR_abs; eauto|]. split; [eapply UR_abs; eauto|].
  intros g1 g2 Hg. destruct (G_UG _ _ _ Hg) as [Hg1 Hg2].
  pose proof (U_abs _ _ _ _ _ _ _ L1 O1 U1 Hg1) as Ua1.
  pose proof (U_abs _ _ _ _ _ _ _ L2 O2 U2 Hg2) as Ua2.
  exists (trm_abs (ssubst g1 b1)), (trm_abs (ssubst g2 b2)).
  split; [apply star_refl|]. split; [apply star_refl|].
  split; auto. split; auto.
  intros u1 u2 Hu. destruct (V_U _ _ _ _ Hu) as [Uu1 Uu2].
  destruct (H ((x, u1) :: g1) ((x, u2) :: g2)) as (w1 & w2 & S1 & S2 & HW);
    [constructor; auto|].
  exists w1, w2. split; [|split; auto].
  - eapply star_step; [apply step_beta; [apply value_lc, Ua1 | eapply U_value; eauto]|].
    rewrite O1; eauto using UG_lcrange, value_lcb, U_value.
  - eapply star_step; [apply step_beta; [apply value_lc, Ua2 | eapply U_value; eauto]|].
    rewrite O2; eauto using UG_lcrange, value_lcb, U_value.
Qed.

Lemma inf_unique : forall GG ee d A e, has_type GG ee d A e -> d = Inf ->
    forall A' e', has_type GG ee Inf A' e' -> A = A'.
Proof.
  induction 1; intros Hd A' e' H'; try discriminate; inversion H'; subst; auto.
  1: eapply binds_unique; eauto.
  all: repeat match goal with
         | IH : Inf = Inf -> forall A' e', has_type _ ?ee Inf A' e' -> _,
           Hh : has_type _ ?ee Inf _ _ |- _ => specialize (IH eq_refl _ _ Hh)
         end; congruence.
Qed.

Lemma opens_to_open : forall b x, x `notin` fv b -> opens_to b x (open_exp_wrt_exp b (trm_var_f x)).
Proof.
  unfold opens_to, open_exp_wrt_exp. intros. rewrite ssubst_open_var; auto.
Qed.

Lemma opens_to_close : forall t x, lcb 0 t -> opens_to (close_exp_wrt_exp x t) x t.
Proof.
  unfold opens_to, open_exp_wrt_exp, close_exp_wrt_exp. intros. apply ssubst_close; auto.
Qed.

Lemma FP : forall GG ee d A e1, has_type GG ee d A e1 ->
    forall e2, has_type GG ee d A e2 -> LR GG e1 e2 A.
Proof.
  induction 1; intros e2' H2; inversion H2; subst.
  - apply LR_unit.
  - apply LR_lit.
  - apply LR_var; auto.
  - match goal with Hh : has_type _ ee1 Inf (styp_arrow ?A0 _) _ |- _ =>
      assert (styp_arrow A1 A2 = styp_arrow A0 A2) by (eapply inf_unique; eauto) end.
    inversion H1; subst. eapply LR_app; eauto.
  - eapply LR_pair; eauto.
  - eapply LR_rcd; eauto.
  - eapply LR_proj; eauto.
  - eauto.
  - pick fresh x for (L `union` L0 `union` fv e `union` fv e0).
    assert (HL : LR ((x, A) :: GG) (open_exp_wrt_exp e (trm_var_f x))
                    (open_exp_wrt_exp e0 (trm_var_f x)) B) by (apply H0; auto).
    destruct HL as [[Lb1 _] [[Lb2 _] _]].
    eapply LR_abs; eauto using lcb_open_inv, opens_to_open.
  - match goal with Hh : has_type _ (e_abs _) Inf _ _ |- _ => inversion Hh end.
  - inversion H.
  - match goal with Hh : has_type _ ee Inf ?B0 _ |- _ =>
      assert (B = B0) by (eapply inf_unique; eauto) end.
    subst. eapply LR_capp; eauto.
Qed.

Lemma congruence : forall C GG d A GG' d' A' c, CTyp C GG d A GG' d' A' c ->
    forall e1 e2, LR GG e1 e2 A -> LR GG' (appctx c e1) (appctx c e2) A'.
Proof.
  induction 1; intros e1 e2 HL; simpl; auto;
    try (eapply LR_app; eauto using FP; fail);
    try (eapply LR_pair; eauto using FP; fail);
    try (eapply LR_rcd; eauto; fail);
    try (eapply LR_proj; eauto; fail).
  all: pose proof (IHCTyp _ _ HL) as HI; destruct HI as [[Lb1 U1] [[Lb2 U2] H2]];
    eapply LR_abs; [ | | apply opens_to_close | apply opens_to_close | apply IHCTyp ];
    eauto using lcb_close.
Qed.

Definition ctx_equiv Γ E1 E2 A := forall e1 e2 dir dir' C c,
    has_type Γ E1 dir A e1 ->
    has_type Γ E2 dir A e2 ->
    CTyp C Γ dir A nil dir' styp_nat c ->
    kleene_equiv (appctx c e1) (appctx c e2).

Theorem coherence_thm : forall Γ E A,
    ctx_equiv Γ E E A.
Proof.
  unfold ctx_equiv. intros GG ee A e1 e2 d d' C c H1 H2 HC.
  pose proof (congruence _ _ _ _ _ _ _ _ HC _ _ (FP _ _ _ _ _ H1 _ H2)) as (_ & _ & HB).
  destruct (HB nil nil G_nil) as (v1 & v2 & S1 & S2 & HV).
  rewrite !ssubst_nil in S1, S2.
  destruct HV as ((k & ->) & _ & <-).
  exists k. auto.
Qed.
