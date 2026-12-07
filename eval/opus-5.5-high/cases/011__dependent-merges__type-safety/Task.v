Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language Infra.

Require Import Lia.


(** * Subtyping *)

Lemma sub_refl : forall A, sub A A.
Proof. induction A; eauto using sub. Qed.

Lemma sub_and_inv : forall A B C, sub A (and B C) -> sub A B /\ sub A C.
Proof.
  intros A B C H. remember (and B C) as T. revert B C HeqT.
  induction H; intros; subst; try discriminate.
  - inversion HeqT; subst; auto.
  - destruct (IHsub _ _ eq_refl); eauto using sub.
  - destruct (IHsub _ _ eq_refl); eauto using sub.
Qed.

Fixpoint tsize (A:typ) : nat :=
  match A with
  | int => 1
  | top => 1
  | and A B => 1 + tsize A + tsize B
  | rcd _ A => 1 + tsize A
  | arr A B => 1 + tsize A + tsize B
  end.

Lemma sub_trans_aux : forall n A B C,
  tsize A + tsize B + tsize C <= n -> sub A B -> sub B C -> sub A C.
Proof.
  induction n; intros A B C Hs H1 H2.
  - destruct A; simpl in Hs; lia.
  - inversion H2; subst.
    + exact H1.
    + apply stop.
    + apply sand; eapply IHn; eauto; simpl in *; lia.
    + apply sub_and_inv in H1 as [H1a H1b]. eapply IHn with (B := A0); eauto. simpl in *; lia.
    + apply sub_and_inv in H1 as [H1a H1b]. eapply IHn with (B := B0); eauto. simpl in *; lia.
    + inversion H1; subst.
      * apply sandl. eapply IHn with (B := rcd x A0); eauto. simpl in *; lia.
      * apply sandr. eapply IHn with (B := rcd x A0); eauto. simpl in *; lia.
      * apply srcd. eapply IHn with (B := A0); eauto. simpl in *; lia.
    + inversion H1; subst.
      * apply sandl. eapply IHn with (B := arr A0 B0); eauto. simpl in *; lia.
      * apply sandr. eapply IHn with (B := arr A0 B0); eauto. simpl in *; lia.
      * apply sarr; [eapply IHn with (B := A0) | eapply IHn with (B := B0)]; eauto; simpl in *; lia.
Qed.

Lemma sub_trans : forall A B C, sub A B -> sub B C -> sub A C.
Proof. intros. eapply sub_trans_aux; eauto. Qed.

(** * A relaxed typing relation (no disjointness / consistency) *)

Inductive ht : typ -> exp -> mode -> typ -> Prop :=
  | ht_lit : forall G i, ht G (lit i) inf int
  | ht_unit : forall G, ht G unit inf top
  | ht_ctx : forall G, ht G ctx inf G
  | ht_mrg : forall G e1 e2 A B,
      ht G e1 inf A -> ht (and G A) e2 inf B -> ht G (merge e1 e2) inf (and A B)
  | ht_ann : forall G e A, ht G e chk A -> ht G (ann e A) inf A
  | ht_lam : forall A e B G C fm A',
      ext A fm A' -> sub C A' -> ht (and G A) e chk B ->
      ht G (ann (lam fm e) (arr A B)) inf (arr C B)
  | ht_app : forall G e1 e2 A B,
      ht G e1 inf (arr A B) -> ht G e2 chk A -> ht G (app e1 e2) inf B
  | ht_box : forall e1 e2 A B G,
      ht G e1 inf B -> ht B e2 inf A -> ht G (box e1 e2) inf A
  | ht_sub : forall G e A B, ht G e inf A -> sub A B -> ht G e chk B
  | ht_rec : forall G e x A, ht G e inf A -> ht G (rec x e) inf (rcd x A)
  | ht_proj : forall G e x A, ht G e inf (rcd x A) -> ht G (proj e x) inf A.

Lemma lam_inv : forall G fm e T X,
  ht G (ann (lam fm e) T) inf X ->
  exists A B C A', T = arr A B /\ X = arr C B /\ ext A fm A' /\ sub C A' /\
                   ht (and G A) e chk B.
Proof.
  intros. inversion H; subst.
  - match goal with H : ht _ (lam _ _) chk _ |- _ => inversion H; subst end.
    match goal with H : ht _ (lam _ _) inf _ |- _ => inversion H end.
  - eauto 10.
Qed.

Ltac lam_inv_tac :=
  match goal with H : ht _ (ann (lam _ _) _) inf _ |- _ =>
    apply lam_inv in H; destruct H as (?&?&?&?&?&?&?&?&?); subst
  end;
  repeat match goal with H : arr _ _ = arr _ _ |- _ => inversion H; subst; clear H end.

Lemma ht_indep : forall v, value v -> forall G A, ht G v inf A -> forall G', ht G' v inf A.
Proof.
  induction 1; intros G0 T0 Ht G'; inversion Ht; subst; eauto using ht.
Qed.

Lemma has_type_ht : forall G e m A, has_type G e m A -> ht G e m A.
Proof.
  induction 1; eauto using ht.
  apply ht_mrg; auto. eapply ht_indep; eauto.
Qed.

(** * Values *)

Lemma value_no_step : forall e, value e -> forall v e', step v e e' -> False.
Proof.
  induction 1; intros v' e' Hs; inversion Hs; subst; eauto;
    try match goal with H : value (ann _ _) |- _ => inversion H end;
    try match goal with H : ~ value _ |- _ => apply H; constructor; auto end.
Qed.

Lemma step_env_value : forall v e e', step v e e' -> value v.
Proof.
  induction 1; auto. inversion IHstep; auto.
Qed.

Lemma value_dec : forall e, value e \/ ~ value e.
Proof.
  induction e; try (left; constructor; fail); try (right; intro Hv; inversion Hv; fail).
  - destruct IHe1; [destruct IHe2|].
    + left; constructor; auto.
    + right; intro Hv; inversion Hv; auto.
    + right; intro Hv; inversion Hv; auto.
  - destruct IHe; [left; constructor; auto | right; intro Hv; inversion Hv; auto].
  - destruct IHe1 as [Hv1|Hv1]; [|right; intro Hv; inversion Hv; auto].
    destruct e2; try (right; intro Hv; inversion Hv; fail).
    destruct e2; try (right; intro Hv; inversion Hv; fail).
    destruct t; try (right; intro Hv; inversion Hv; fail).
    destruct f.
    + left; constructor; auto.
    + destruct t1; try (right; intro Hv; inversion Hv; fail).
      left; constructor; auto.
Qed.

Lemma toplike_dec : forall A, toplike A \/ ~ toplike A.
Proof.
  induction A.
  - right; intro H; inversion H.
  - left; constructor.
  - destruct IHA1; [destruct IHA2|].
    + left; constructor; auto.
    + right; intro H'; inversion H'; auto.
    + right; intro H'; inversion H'; auto.
  - destruct IHA; [left; constructor; auto | right; intro H'; inversion H'; auto].
  - destruct IHA2; [left; constructor; auto | right; intro H'; inversion H'; auto].
Qed.

Lemma genv_exists : forall A, toplike A -> exists v, genv A v.
Proof.
  induction 1.
  - eauto using genv.
  - destruct IHtoplike1, IHtoplike2; eauto using genv.
  - destruct IHtoplike; eauto using genv.
  - destruct IHtoplike; eauto using genv.
Qed.

Lemma genv_ht : forall A v, genv A v -> forall G, ht G v inf A.
Proof.
  induction 1; intros G; eauto using ht.
  eapply ht_box. apply ht_unit.
  eapply ht_lam; eauto using ext, sub_refl, ht.
Qed.

(** * Casting *)

Ltac merge_case IH1 IH2 :=
  match goal with H : sub (and _ _) _ |- _ => inversion H; subst end;
  [ edestruct IH1; [eassumption|eassumption|]; eauto using casting, ord
  | edestruct IH2; [eassumption|eassumption|]; eauto using casting, ord ].

Lemma cast_total : forall A v G B, value v -> ht G v inf B -> sub B A ->
  exists v', casting v A v'.
Proof.
  induction A; intros v G B Hv Ht Hs.
  - (* int *)
    revert G B Ht Hs. induction Hv; intros G B0 Ht Hs; inversion Ht; subst;
      try lam_inv_tac; try (inversion Hs; fail).
    + eauto using casting.
    + merge_case IHHv1 IHHv2.
  - eauto using casting.
  - apply sub_and_inv in Hs as [Hs1 Hs2].
    destruct (IHA1 _ _ _ Hv Ht Hs1). destruct (IHA2 _ _ _ Hv Ht Hs2).
    eauto using casting.
  - (* rcd *)
    revert G B Ht Hs. induction Hv; intros G B0 Ht Hs; inversion Ht; subst;
      try lam_inv_tac; try (inversion Hs; fail).
    + merge_case IHHv1 IHHv2.
    + inversion Hs; subst. edestruct IHA; [eassumption|eassumption|eassumption|].
      eauto using casting.
  - (* arr *)
    revert G B Ht Hs. induction Hv; intros G B0 Ht Hs; inversion Ht; subst;
      try lam_inv_tac; try (inversion Hs; fail).
    + merge_case IHHv1 IHHv2.
    + inversion Hs; subst.
      destruct (toplike_dec A2).
      * destruct (genv_exists (arr A1 A2)) as [v' ?]; [constructor; auto|].
        eexists. eapply cast_arr_tl; eauto using sub_trans.
      * eexists. eapply cast_arr; eauto using sub_trans.
    + inversion Hs; subst.
      destruct (toplike_dec A2).
      * destruct (genv_exists (arr A1 A2)) as [v' ?]; [constructor; auto|].
        eexists. eapply cast_arr_tl; eauto using sub_trans.
      * eexists. eapply cast_arr; eauto using sub_trans.
Qed.

Lemma ext_det : forall A fm A1 A2, ext A fm A1 -> ext A fm A2 -> A1 = A2.
Proof. intros. inversion H; subst; inversion H0; subst; auto. Qed.

Ltac ext_eq :=
  repeat match goal with H1 : ext ?A ?f ?X, H2 : ext ?A ?f ?Y |- _ =>
    tryif unify X Y then fail else
      (assert (X = Y) by (eapply ext_det; eauto); subst)
  end.

Lemma cast_pres : forall v A v', casting v A v' -> value v ->
  forall G B, ht G v inf B -> forall G', ht G' v' inf A.
Proof.
  induction 1; intros Hv G0 B0 Ht G'.
  - constructor.
  - constructor.
  - inversion Hv; subst. inversion Ht; subst; eauto.
  - inversion Hv; subst. inversion Ht; subst; eauto.
  - apply ht_mrg; eauto.
  - inversion Hv; subst. inversion Ht; subst. constructor; eauto.
  - inversion Ht; subst. lam_inv_tac. ext_eq.
    eapply ht_box. eapply ht_indep; eauto.
    eapply ht_lam; eauto.
    match goal with Hb : ht _ e chk _ |- _ => inversion Hb; subst end.
    eapply ht_sub; eauto using sub_trans.
  - eapply genv_ht; eauto.
Qed.

(** * Preservation and progress *)

Lemma lam_no_type : forall G fm e m A, ht G (lam fm e) m A -> False.
Proof. intros. inversion H; subst. inversion H0. Qed.

Lemma preservation : forall G e m A, ht G e m A ->
  forall v e', value v -> ht top v inf G -> step v e e' -> ht G e' m A.
Proof.
  induction 1; intros v e' Hv Hvt Hs;
    try (eapply ht_sub; eauto; fail);
    inversion Hs; subst;
    try match goal with H : value (lam _ _) |- _ => inversion H end;
    try match goal with H : step _ (lam _ _) _ |- _ => inversion H end;
    try match goal with H : ht _ (lam _ _) _ _ |- _ => apply lam_no_type in H; contradiction end.
  - (* ctx *) eapply ht_indep; eauto.
  - (* mrgr *)
    match goal with H : step (merge v ?v1) e2 _, H' : value ?v1 |- _ =>
      apply ht_mrg; auto; eapply IHht2; [ | | exact H];
      [ constructor; auto | apply ht_mrg; auto; eapply ht_indep; eauto ]
    end.
  - (* mrgl *) apply ht_mrg; eauto.
  - (* annv *)
    match goal with H : ht _ _ chk _ |- _ => inversion H; subst end.
    eapply cast_pres; eauto.
  - (* anne *) constructor; eauto.
  - (* switch *) eapply ht_box; [eapply ht_indep; eauto | eapply ht_lam; eauto].
  - (* beta *)
    match goal with H : ht _ (box _ _) inf _ |- _ => inversion H; subst end.
    lam_inv_tac. ext_eq.
    eapply ht_box; [| apply ht_ann; eauto].
    apply ht_mrg; auto.
    match goal with H : ht _ ?v1 chk _, Hc : casting ?v1 _ _ |- _ => inversion H; subst end.
    match goal with H : constr _ _ _ _ |- _ => inversion H; subst end.
    + repeat match goal with H : ext _ bl _ |- _ => inversion H; subst; clear H end.
      match goal with Hc : casting ?v1 _ _ |- _ => eapply (cast_pres v1) end; eauto.
    + match goal with H : ext (rcd _ _) _ _ |- _ => inversion H; subst end.
      constructor.
      match goal with Hc : casting ?v1 _ _ |- _ => eapply (cast_pres v1) end; eauto.
  - (* appl *) eapply ht_app; eauto.
  - (* appr *) eapply ht_app; eauto.
  - (* boxv *) eapply ht_indep; eauto.
  - (* boxe *)
    assert (value e1) by (eapply step_env_value; eauto).
    eapply ht_box; [eassumption|].
    eapply IHht2 with (v := e1); [assumption | eapply ht_indep; eauto | eassumption].
  - (* boxc *) eapply ht_box; eauto.
  - (* rcde *) eapply ht_rec; eauto.
  - (* projv *) match goal with H : ht _ (rec _ _) _ _ |- _ => inversion H; subst; auto end.
  - (* proje *) eapply ht_proj; eauto.
Qed.

Lemma progress : forall G e m A, ht G e m A ->
  forall v, value v -> ht top v inf G -> value e \/ exists e', step v e e'.
Proof.
  induction 1; intros v Hv Hvt.
  - left; constructor.
  - left; constructor.
  - right; eauto using step.
  - destruct (IHht1 _ Hv Hvt) as [Hv1 | [e1' ?]]; [| right; eauto using step].
    assert (Hvt' : ht top (merge v e1) inf (and G A)).
    { apply ht_mrg; auto. eapply ht_indep; eauto. }
    destruct (IHht2 (merge v e1) (vmrg _ _ Hv Hv1) Hvt') as [Hv2 | [e2' ?]].
    + left; constructor; auto.
    + right; eauto using step.
  - destruct (IHht _ Hv Hvt) as [He | [e' ?]]; [| right; eauto using step].
    inversion H; subst.
    destruct (cast_total _ _ _ _ He H0 H1) as [v' ?].
    right; eauto using step.
  - right; eauto using step.
  - destruct (IHht1 _ Hv Hvt) as [Hv1 | [e1' ?]]; [| right; eauto using step].
    destruct (IHht2 _ Hv Hvt) as [Hv2 | [e2' ?]]; [| right; eauto using step].
    right.
    inversion Hv1; subst; inversion H; subst.
    + lam_inv_tac.
      match goal with H : ht _ e2 chk _ |- _ => inversion H; subst end.
      match goal with Hx : ext _ _ ?T, Hs1 : sub ?C ?T, Hs2 : sub ?D ?C,
                      Ht2 : ht _ e2 inf ?D |- _ =>
        destruct (cast_total T e2 _ _ Hv2 Ht2 (sub_trans _ _ _ Hs2 Hs1)) as [v1' Hc]
      end.
      eexists. eapply step_beta; eauto using constr.
    + lam_inv_tac.
      match goal with H : ht _ e2 chk _ |- _ => inversion H; subst end.
      match goal with Hx : ext _ _ ?T, Hs1 : sub ?C ?T, Hs2 : sub ?D ?C,
                      Ht2 : ht _ e2 inf ?D |- _ =>
        destruct (cast_total T e2 _ _ Hv2 Ht2 (sub_trans _ _ _ Hs2 Hs1)) as [v1' Hc]
      end.
      match goal with H : ext (rcd _ _) wh _ |- _ => inversion H; subst end.
      eexists. eapply step_beta; eauto using constr.
  - destruct (IHht1 _ Hv Hvt) as [Hv1 | [e1' ?]]; [| right; eauto using step].
    assert (Hvt' : ht top e1 inf B) by (eapply ht_indep; eauto).
    destruct (IHht2 _ Hv1 Hvt') as [Hv2 | [e2' ?]].
    + right; eauto using step.
    + destruct (value_dec (box e1 e2)); [left; auto | right; eauto using step].
  - eauto.
  - destruct (IHht _ Hv Hvt) as [He | [e' ?]]; [left; constructor; auto | right; eauto using step].
  - destruct (IHht _ Hv Hvt) as [He | [e' ?]]; [| right; eauto using step].
    right. inversion He; subst; inversion H; subst.
    + eauto using step.
    + lam_inv_tac; congruence.
    + lam_inv_tac; congruence.
Qed.

Notation "v |- e ->* e'" := ((star exp (step v)) e e') (at level 68).

Theorem gen_type_safety : forall G e m A,
  has_type G e m A -> forall v e',
  value v ->
  has_type top v inf G ->
  v |- e ->* e' ->
  value e' \/
  (exists e'', step v e' e'').
Proof.
  intros G e m A Ht v e' Hv Hvt Hstar.
  apply has_type_ht in Ht. apply has_type_ht in Hvt.
  induction Hstar.
  - eapply progress; eauto.
  - apply IHHstar. eapply preservation; eauto.
Qed.
