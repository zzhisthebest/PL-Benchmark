From Fsub.CaptureTrack Require Import Fsub_LetSum_Definitions.

Lemma subqual_wf : forall E A B,
  subqual E A B -> wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof.
  intros E A B H. induction H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split;
    eauto using wf_qua_meet, wf_qua_join, wf_qua_fvar, wf_qua_term_fvar,
      wf_qua_top, wf_qua_bot.
Qed.

Lemma subqual_refl : forall E Q,
  wf_env E -> wf_qua E Q -> subqual E Q Q.
Proof.
  intros E Q HE H. induction H.
  - apply subqual_top; auto using wf_qua_top.
  - apply subqual_refl_qvar; eauto using wf_qua_fvar.
  - apply subqual_refl_qvar; eauto using wf_qua_term_fvar.
  - apply subqual_meet_intro.
    + apply subqual_meet_eliml; auto.
    + apply subqual_meet_elimr; auto.
  - apply subqual_join_elim.
    + apply subqual_join_inl; auto.
    + apply subqual_join_inr; auto.
  - apply subqual_bot; auto using wf_qua_bot.
Qed.

Lemma subqual_top_le : forall E T C,
  subqual E T C -> T = qua_top ->
  forall A, wf_env E -> wf_qua E A -> subqual E A C.
Proof.
  intros E T C H. induction H; intros ? A ? ?; subst; try discriminate;
    eauto using subqual_top, subqual_join_inl, subqual_join_inr,
      subqual_meet_intro.
Qed.

Lemma subqual_join_le : forall E J C,
  subqual E J C -> forall R1 R2, J = qua_join R1 R2 ->
  forall A, wf_env E -> wf_qua E A ->
  (forall C', subqual E R1 C' -> subqual E R2 C' -> subqual E A C') ->
  subqual E A C.
Proof.
  intros E J C H. induction H; intros S1 S2 HJ A HE HA K;
    try discriminate; try (inversion HJ; subst; clear HJ).
  - apply subqual_top; auto.
  - apply subqual_join_inl; eauto.
  - apply subqual_join_inr; eauto.
  - apply K; auto.
  - apply subqual_meet_intro; eauto.
Qed.

Lemma subqual_meet_le : forall E J C,
  subqual E J C -> forall R1 R2, J = qua_meet R1 R2 ->
  forall A, wf_env E -> wf_qua E A ->
  (forall C', subqual E R1 C' -> subqual E A C') ->
  (forall C', subqual E R2 C' -> subqual E A C') ->
  subqual E A C.
Proof.
  intros E J C H. induction H; intros S1 S2 HJ A HE HA K1 K2;
    try discriminate; try (inversion HJ; subst; clear HJ).
  - apply subqual_top; auto.
  - apply subqual_join_inl; eauto.
  - apply subqual_join_inr; eauto.
  - apply K1; auto.
  - apply K2; auto.
  - apply subqual_meet_intro; eauto.
Qed.

Lemma subqual_trans : forall E A B C,
  subqual E A B -> subqual E B C -> subqual E A C.
Proof.
  intros E A B C H1 H2. revert C H2.
  induction H1; intros C H2.
  - eapply subqual_top_le; eauto.
  - pose proof (subqual_wf _ _ _ H2) as (? & ? & ?).
    apply subqual_bot; auto.
  - exact H2.
  - eapply subqual_trans_qvar; eauto.
  - eapply subqual_trans_term_qvar; eauto.
  - pose proof (subqual_wf _ _ _ H1) as (? & ? & ?).
    eapply subqual_join_le; [ exact H2 | reflexivity | auto | auto | ].
    intros C' ? ?. apply IHsubqual; auto.
  - pose proof (subqual_wf _ _ _ H1) as (? & ? & ?).
    eapply subqual_join_le; [ exact H2 | reflexivity | auto | auto | ].
    intros C' ? ?. apply IHsubqual; auto.
  - apply subqual_join_elim; eauto.
  - apply subqual_meet_eliml; eauto.
  - apply subqual_meet_elimr; eauto.
  - pose proof (subqual_wf _ _ _ H1_) as (? & ? & ?).
    eapply subqual_meet_le; [ exact H2 | reflexivity | auto | auto | | ];
      intros C' ?; [ apply IHsubqual1 | apply IHsubqual2 ]; auto.
Qed.

Lemma capture_prediction_aux : forall E u T,
  typing E u T -> value u ->
  forall Q U, T = qtyp_qtyp Q U -> subqual E (fv_exp_for_qua u) Q.
Proof.
  intros E u T Ht. induction Ht; intros Hv Q0 U0 Heq;
    try solve [inversion Hv].
  - injection Heq as <- <-. simpl. auto.
  - injection Heq as <- <-. simpl. auto.
  - injection Heq as <- <-. simpl. auto.
  - destruct S as [Q' U'].
    inversion H; subst. injection H4 as <- <-.
    eapply subqual_trans; [ | eassumption ].
    eapply IHHt; eauto.
  - inversion Hv; subst. injection Heq as <- <-. simpl.
    eapply subqual_trans; [ | eassumption ].
    eapply IHHt; eauto.
  - inversion Hv; subst. injection Heq as <- <-. simpl.
    eapply subqual_trans; [ | eassumption ].
    eapply IHHt; eauto.
  - inversion Hv; subst. injection Heq as <- <-. simpl.
    pose proof (subqual_wf _ _ _ H) as (HE & Hw & _).
    inversion Hw; subst.
    pose proof (subqual_wf _ _ _ (IHHt1 ltac:(assumption) _ _ eq_refl)) as (_ & _ & W1).
    pose proof (subqual_wf _ _ _ (IHHt2 ltac:(assumption) _ _ eq_refl)) as (_ & _ & W2).
    apply subqual_join_elim.
    + eapply subqual_trans; [ | exact H ].
      eapply subqual_trans; [ eapply IHHt1; eauto | ].
      apply subqual_join_inl; [ apply subqual_refl; auto | auto ].
    + eapply subqual_trans; [ | exact H ].
      eapply subqual_trans; [ eapply IHHt2; eauto | ].
      apply subqual_join_inr; [ auto | apply subqual_refl; auto ].
Qed.

Theorem capture_prediction : forall E u Q U,
  value u ->
  typing E u (qtyp_qtyp Q U) ->
  subqual E (fv_exp_for_qua u) Q.
Proof.
  intros. eapply capture_prediction_aux; eauto.
Qed.
