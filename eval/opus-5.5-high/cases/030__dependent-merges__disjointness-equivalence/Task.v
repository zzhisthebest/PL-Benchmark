Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language.

Inductive algo_cost : typ -> typ -> Prop :=
  | cint : algo_cost int int
  | candl : forall A B C, algo_cost A C -> algo_cost (and A B) C
  | candr : forall A B C, algo_cost B C -> algo_cost (and A B) C
  | crandl : forall A B C, algo_cost A B -> algo_cost A (and B C)
  | crandr : forall A B C, algo_cost A C -> algo_cost A (and B C)
  | carr : forall A B C D, algo_cost B D -> algo_cost (arr A B) (arr C D)
  | crcd : forall A B l, algo_cost A B -> algo_cost (rcd l A) (rcd l B).

Definition algo_dis A B := ~ (algo_cost A B).

Lemma sub_refl : forall A, sub A A.
Proof.
  induction A; eauto using sub.
Qed.

Lemma algo_cost_spec : forall A B, algo_cost A B -> cost_spec A B.
Proof.
  unfold cost_spec.
  induction 1.
  - exists int. repeat split; constructor.
  - destruct IHalgo_cost as (D & ? & ? & ?). exists D. eauto using sub.
  - destruct IHalgo_cost as (D & ? & ? & ?). exists D. eauto using sub.
  - destruct IHalgo_cost as (D & ? & ? & ?). exists D. eauto using sub.
  - destruct IHalgo_cost as (D & ? & ? & ?). exists D. eauto using sub.
  - destruct IHalgo_cost as (E & ? & ? & ?). exists (arr (and A C) E).
    repeat split; [constructor; auto | |];
      apply sarr; auto; eauto using sub, sub_refl.
  - destruct IHalgo_cost as (E & ? & ? & ?). exists (rcd l E).
    repeat split; [constructor; auto | |]; apply srcd; auto.
Qed.

Lemma spec_algo_cost : forall C, gord C ->
  forall A, sub A C -> forall B, sub B C -> algo_cost A B.
Proof.
  induction 1; intros Ta HA; dependent induction HA; intros Tb HB;
    eauto using algo_cost; dependent induction HB; eauto using algo_cost.
Qed.

Theorem algo_dis_eqv: forall A B,
  disjoint A B <-> algo_dis A B.
Proof.
  unfold disjoint, algo_dis; split; intros H1 H2; apply H1.
  - apply algo_cost_spec; auto.
  - destruct H2 as (C & ? & ? & ?). eapply spec_algo_cost; eauto.
Qed.

