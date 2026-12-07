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
  induction A; try constructor; auto.
  - apply sandl; auto.
  - apply sandr; auto.
Qed.

Lemma algo_cost_cost : forall A B, algo_cost A B -> cost_spec A B.
Proof.
  intros A B H. induction H.
  - exists int. repeat split; constructor.
  - destruct IHalgo_cost as [D [? [? ?]]]. exists D. repeat split; auto. apply sandl; auto.
  - destruct IHalgo_cost as [D [? [? ?]]]. exists D. repeat split; auto. apply sandr; auto.
  - destruct IHalgo_cost as [D [? [? ?]]]. exists D. repeat split; auto. apply sandl; auto.
  - destruct IHalgo_cost as [D [? [? ?]]]. exists D. repeat split; auto. apply sandr; auto.
  - destruct IHalgo_cost as [E [? [? ?]]]. exists (arr (and A C) E). repeat split.
    + constructor; auto.
    + apply sarr; auto. apply sandl, sub_refl.
    + apply sarr; auto. apply sandr, sub_refl.
  - destruct IHalgo_cost as [E [? [? ?]]]. exists (rcd l E). repeat split; constructor; auto.
Qed.

Lemma cost_int : forall A B, sub A int -> sub B int -> algo_cost A B.
Proof.
  intros A B HA. dependent induction HA; intros HB.
  - dependent induction HB.
    + constructor.
    + apply crandl. auto.
    + apply crandr. auto.
  - apply candl. auto.
  - apply candr. auto.
Qed.

Lemma cost_rcd_r : forall x C B,
  sub B (rcd x C) ->
  forall A1, (forall B1, sub B1 C -> algo_cost A1 B1) -> algo_cost (rcd x A1) B.
Proof.
  intros x C B HB. dependent induction HB; intros A1 IH.
  - apply crandl. eauto.
  - apply crandr. eauto.
  - constructor. auto.
Qed.

Lemma cost_rcd : forall x C,
  (forall A B, sub A C -> sub B C -> algo_cost A B) ->
  forall A B, sub A (rcd x C) -> sub B (rcd x C) -> algo_cost A B.
Proof.
  intros x C IH A B HA. revert B. dependent induction HA; intros Z HZ.
  - apply candl. eauto.
  - apply candr. eauto.
  - eapply cost_rcd_r; eauto.
Qed.

Lemma cost_arr_r : forall X C B,
  sub B (arr X C) ->
  forall Y A1, (forall B1, sub B1 C -> algo_cost A1 B1) -> algo_cost (arr Y A1) B.
Proof.
  intros X C B HB. dependent induction HB; intros Y A1 IH.
  - apply crandl. eauto.
  - apply crandr. eauto.
  - constructor. auto.
Qed.

Lemma cost_arr : forall X C,
  (forall A B, sub A C -> sub B C -> algo_cost A B) ->
  forall A B, sub A (arr X C) -> sub B (arr X C) -> algo_cost A B.
Proof.
  intros X C IH A B HA. revert B. dependent induction HA; intros Z HZ.
  - apply candl. eauto.
  - apply candr. eauto.
  - eapply cost_arr_r; eauto.
Qed.

Lemma cost_algo : forall C, gord C -> forall A B, sub A C -> sub B C -> algo_cost A B.
Proof.
  intros C H. induction H; intros P Q HP HQ.
  - apply cost_int; auto.
  - eapply cost_arr; eauto.
  - eapply cost_rcd; eauto.
Qed.

Theorem algo_dis_eqv: forall A B,
  disjoint A B <-> algo_dis A B.
Proof.
  intros A B. unfold disjoint, algo_dis. split; intros H HC; apply H.
  - apply algo_cost_cost; auto.
  - destruct HC as [C [? [? ?]]]. eapply cost_algo; eauto.
Qed.
