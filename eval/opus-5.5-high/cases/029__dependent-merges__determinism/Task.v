Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language Infra.

(** * Subtyping *)

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A; constructor; auto using sub.
Qed.

Lemma sub_and_inv : forall A B1 B2, sub A (and B1 B2) -> sub A B1 /\ sub A B2.
Proof.
  intros A B1 B2 H. remember (and B1 B2) as B eqn:EB.
  revert B1 B2 EB.
  induction H; intros; inversion EB; subst; auto.
  - destruct (IHsub _ _ eq_refl). split; apply sandl; auto.
  - destruct (IHsub _ _ eq_refl). split; apply sandr; auto.
Qed.

Lemma sub_trans : forall B A C, sub A B -> sub B C -> sub A C.
Proof.
  induction B; intros A C H1 H2.
  - remember int as I eqn:EI. induction H1; inversion EI; subst; auto using sub.
  - remember top as I eqn:EI. clear H1. induction H2; inversion EI; subst; auto using sub.
  - remember (and B1 B2) as I eqn:EI. induction H2; inversion EI; subst; auto using sub.
    + apply sub_and_inv in H1. destruct H1. eauto.
    + apply sub_and_inv in H1. destruct H1. eauto.
  - remember (rcd n B) as I eqn:EI. induction H1; inversion EI; subst; auto using sub.
    remember (rcd n B) as J eqn:EJ. clear IHsub.
    induction H2; inversion EJ; subst; auto using sub.
  - remember (arr B1 B2) as I eqn:EI. induction H1; inversion EI; subst; auto using sub.
    remember (arr B1 B2) as J eqn:EJ. clear IHsub1 IHsub2.
    induction H2; inversion EJ; subst; eauto using sub.
Qed.

(** * Toplike *)

Lemma toplike_dec : forall A, toplike A \/ ~ toplike A.
Proof.
  induction A.
  - right. intro H. inversion H.
  - left. constructor.
  - destruct IHA1; destruct IHA2; try (right; intro H'; inversion H'; contradiction).
    left. constructor; auto.
  - destruct IHA; [left; constructor; auto | right; intro H'; inversion H'; contradiction].
  - destruct IHA2; [left; constructor; auto | right; intro H'; inversion H'; contradiction].
Qed.

Lemma not_toplike_gord : forall A, ~ toplike A -> exists C, gord C /\ sub A C.
Proof.
  induction A; intros Hn.
  - exists int. split; constructor.
  - exfalso. apply Hn. constructor.
  - destruct (toplike_dec A1) as [T1|T1].
    + destruct (toplike_dec A2) as [T2|T2].
      * exfalso. apply Hn. constructor; auto.
      * destruct (IHA2 T2) as [C [? ?]]. exists C. split; auto. apply sandr; auto.
    + destruct (IHA1 T1) as [C [? ?]]. exists C. split; auto. apply sandl; auto.
  - assert (~ toplike A) as T by (intro; apply Hn; constructor; auto).
    destruct (IHA T) as [C [? ?]]. exists (rcd n C). split; constructor; auto.
  - assert (~ toplike A2) as T by (intro; apply Hn; constructor; auto).
    destruct (IHA2 T) as [C [? ?]]. exists (arr A1 C). split; constructor; auto using sub_refl.
Qed.

Lemma toplike_sub : forall A B, sub A B -> toplike A -> toplike B.
Proof.
  induction 1; intros T; try (inversion T; subst); auto using toplike.
Qed.

Lemma gord_not_toplike : forall A, gord A -> toplike A -> False.
Proof.
  induction 1; intros T; inversion T; auto.
Qed.

(** * Similar ground types *)

Inductive sim : typ -> typ -> Prop :=
  | sim_int : sim int int
  | sim_arr : forall A1 A2 B1 B2, sim B1 B2 -> sim (arr A1 B1) (arr A2 B2)
  | sim_rcd : forall x B1 B2, sim B1 B2 -> sim (rcd x B1) (rcd x B2).

Lemma sim_refl : forall A, gord A -> sim A A.
Proof. induction 1; constructor; auto. Qed.

Lemma sim_gord : forall A B, sim A B -> gord B.
Proof. induction 1; constructor; auto. Qed.

Lemma sim_join : forall C C1, sim C C1 -> forall C2, sim C C2 ->
  exists C3, sim C C3 /\ sub C1 C3 /\ sub C2 C3.
Proof.
  induction 1; intros C2 H2; inversion H2 as [| ? ? ? ? Hs | ? ? ? Hs]; subst.
  - exists int. repeat split; constructor.
  - destruct (IHsim _ Hs) as [C3 [? [? ?]]].
    exists (arr (and A2 A3) C3). repeat split.
    + constructor; auto.
    + constructor; auto. apply sandl. apply sub_refl.
    + constructor; auto. apply sandr. apply sub_refl.
  - destruct (IHsim _ Hs) as [C3 [? [? ?]]].
    exists (rcd x C3). repeat split; constructor; auto.
Qed.

(** * Casting *)

Lemma genv_uniq : forall A v1, genv A v1 -> forall v2, genv A v2 -> v1 = v2.
Proof.
  induction 1; intros v2' H'; inversion H'; subst; auto;
    repeat match goal with IH : forall v, genv ?A v -> _ = v, H : genv ?A _ |- _ => rewrite <- (IH _ H); clear IH end; auto.
Qed.

Lemma cast_toplike_genv : forall v A v', casting v A v' -> toplike A -> genv A v'.
Proof.
  induction 1; intros T; auto using genv.
  - inversion T.
  - inversion T; subst; auto using genv.
  - inversion T; subst; auto using genv.
  - inversion T; subst. contradiction.
Qed.

Lemma cast_sim : forall v A v', casting v A v' -> forall G T C,
  has_type G v inf T -> sub A C -> gord C -> exists C', sim C C' /\ sub T C'.
Proof.
  induction 1; intros G T Cg HT HS HG.
  - exfalso. eapply gord_not_toplike; eauto. eapply toplike_sub; eauto. constructor.
  - inversion HT; subst. inversion HS; subst; try solve [inversion HG].
    exists int. split; constructor.
  - inversion HT; subst.
    + destruct (IHcasting _ _ _ ltac:(eassumption) HS HG) as [C' [? ?]]. exists C'. split; auto. apply sandl; auto.
    + destruct (IHcasting _ _ _ ltac:(eassumption) HS HG) as [C' [? ?]]. exists C'. split; auto. apply sandl; auto.
  - inversion HT; subst.
    + destruct (IHcasting _ _ _ ltac:(eassumption) HS HG) as [C' [? ?]]. exists C'. split; auto. apply sandr; auto.
    + destruct (IHcasting _ _ _ ltac:(eassumption) HS HG) as [C' [? ?]]. exists C'. split; auto. apply sandr; auto.
  - inversion HS; subst; try solve [inversion HG]; eauto.
  - inversion HT; subst. inversion HS; subst; try solve [inversion HG].
    inversion HG; subst.
    destruct (IHcasting _ _ _ ltac:(eassumption) ltac:(eassumption) ltac:(eassumption)) as [C' [? ?]].
    exists (rcd x C'). split; constructor; auto.
  - inversion HT; subst.
    match goal with H : has_type _ (ann _ _) inf _ |- _ => inversion H; subst end.
    + match goal with H : has_type _ (lam _ _) chk _ |- _ => inversion H; subst end.
      match goal with H : has_type _ (lam _ _) inf _ |- _ => inversion H end.
    + inversion HS; subst; try solve [inversion HG].
      inversion HG; subst.
      exists (arr C0 D0). split.
      * constructor. apply sim_refl; auto.
      * constructor. apply sub_refl. eapply sub_trans; eauto.
  - inversion HS; subst; try solve [inversion HG].
    inversion HG; subst. exfalso. eapply gord_not_toplike; eauto.
    eapply toplike_sub; eauto.
Qed.

Lemma merge_casts : forall G v1 v2 T A w1 w2,
  has_type G (merge v1 v2) inf T -> casting v1 A w1 -> casting v2 A w2 -> w1 = w2.
Proof.
  intros G v1 v2 T A w1 w2 HT C1 C2.
  inversion HT; subst.
  - destruct (toplike_dec A) as [TL|TL].
    + eapply genv_uniq; eapply cast_toplike_genv; eauto.
    + destruct (not_toplike_gord _ TL) as [C [HG HS]].
      destruct (cast_sim _ _ _ C1 _ _ _ ltac:(eassumption) HS HG) as [D1 [S1 U1]].
      destruct (cast_sim _ _ _ C2 _ _ _ ltac:(eassumption) HS HG) as [D2 [S2 U2]].
      destruct (sim_join _ _ S1 _ S2) as [D3 [S3 [U3 U4]]].
      exfalso. match goal with H : disjoint ?X ?Y, U : sub ?X D1, U' : sub ?Y D2 |- _ => apply H end. exists D3. repeat split.
      * eapply sim_gord; eauto.
      * eapply sub_trans; eauto.
      * eapply sub_trans; eauto.
  - match goal with H : consistencySpec _ _ |- _ => eapply H; eauto end.
Qed.

Lemma cast_uniq : forall v A v1, casting v A v1 -> forall v2 G T,
  casting v A v2 -> has_type G v inf T -> v1 = v2.
Proof.
  induction 1; intros w G T C2 HT; inversion C2; subst;
    try solve [match goal with H : ord (and _ _) |- _ => inversion H | H : ord top |- _ => inversion H
                         | H : ~ toplike ?D, H' : toplike ?D |- _ => contradiction end | auto].
  - inversion HT; subst; eauto.
  - eapply merge_casts; eauto.
  - symmetry. eapply merge_casts; eauto.
  - inversion HT; subst; eauto.
  - f_equal; eauto.
  - inversion HT; subst. f_equal. eauto.
  - eapply genv_uniq; eauto.
Qed.

(** * Steps *)

Lemma value_no_step : forall e, value e -> forall v e', step v e e' -> False.
Proof.
  induction 1; intros w e' Hs; inversion Hs; subst; eauto;
    try match goal with H : value (ann _ _) |- _ => inversion H end;
    try match goal with H : ~ value _ |- _ => apply H; constructor; auto end.
Qed.

Lemma step_env_value : forall v e e', step v e e' -> value v.
Proof.
  induction 1; auto. inversion IHstep; auto.
Qed.

Lemma box_value : forall v A fm A' e B,
  value v -> ext A fm A' -> value (box v (ann (lam fm e) (arr A B))).
Proof.
  intros. match goal with H : ext _ _ _ |- _ => inversion H; subst end; constructor; auto.
Qed.

Lemma ext_uniq : forall A fm A1 A2, ext A fm A1 -> ext A fm A2 -> A1 = A2.
Proof.
  intros. do 2 match goal with H : ext _ _ _ |- _ => inversion H; subst; clear H end; auto.
Qed.

Lemma constr_uniq : forall A v fm w1 w2, constr A v fm w1 -> constr A v fm w2 -> w1 = w2.
Proof.
  intros. do 2 match goal with H : constr _ _ _ _ |- _ => inversion H; subst; clear H end; auto.
Qed.

Lemma chk_inf : forall G e A, has_type G e chk A -> exists B, has_type G e inf B.
Proof.
  intros. inversion H; subst; eauto.
Qed.

Ltac step_contra :=
  exfalso;
  match goal with
  | H : value ?e, H' : step _ ?e _ |- _ => eapply value_no_step; [exact H | exact H']
  | H : step ?w _ _, H' : step _ ?w _ |- _ =>
      eapply value_no_step; [eapply step_env_value; exact H | exact H']
  | H : step _ (lam _ _) _ |- _ => inversion H
  | H : value (ann _ _) |- _ => inversion H
  | H : value (lam _ _) |- _ => inversion H
  | H : value ?v, H' : step _ (rec _ ?v) _ |- _ => eapply value_no_step; [apply vrec; exact H | exact H']
  | H' : step _ (box ?v2 (ann (lam ?fm ?e) (arr ?A ?B))) _, Hx : ext ?A ?fm _, Hv : value ?v2 |- _ =>
      eapply value_no_step; [eapply box_value; [exact Hv | exact Hx] | exact H']
  end.

Lemma step_unique : forall G e m A, has_type G e m A ->
  forall v e1 e2, step v e e1 -> step v e e2 -> e1 = e2.
Proof.
  induction 1; intros w e1' e2' S1 S2; try solve [eauto]; inversion S1; subst; inversion S2; subst;
    try solve [step_contra | auto | f_equal; eauto].
  - destruct (chk_inf _ _ _ H) as [B HB]. eapply cast_uniq; eauto.
  - match goal with H1 : ext ?A ?fm ?X, H2 : ext ?A ?fm ?Y |- _ =>
        assert (X = Y) by (eapply ext_uniq; eauto); subst; clear H2 end.
    destruct (chk_inf _ _ _ H0) as [C HC].
    match goal with H1 : casting ?u ?A ?X, H2 : casting ?u ?A ?Y |- _ =>
        assert (X = Y) by (eapply cast_uniq; eauto); subst; clear H2 end.
    match goal with H1 : constr ?A ?u ?fm ?X, H2 : constr ?A ?u ?fm ?Y |- _ =>
        assert (X = Y) by (eapply constr_uniq; eauto); subst; clear H2 end.
    reflexivity.
Qed.

Theorem gen_step_unique: forall e m A G,
  has_type G e m A -> forall v e1 e2,
  has_type top v inf G ->
  step v e e1 ->
  step v e e2 ->
  e1 = e2.
Proof.
  intros e m A G Ht v e1 e2 _ S1 S2. exact (step_unique _ _ _ _ Ht _ _ _ S1 S2).
Qed.
