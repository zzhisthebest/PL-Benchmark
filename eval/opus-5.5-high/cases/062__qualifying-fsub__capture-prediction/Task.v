From Fsub.CaptureTrack Require Import Fsub_LetSum_Definitions.

Lemma subqual_regular : forall E A B,
  subqual E A B -> wf_env E /\ wf_qua E A /\ wf_qua E B.
Proof.
  induction 1; intuition auto;
    first [ constructor; assumption
          | eapply wf_qua_fvar; eassumption
          | eapply wf_qua_term_fvar; eassumption ].
Qed.

Lemma subqual_join_inv : forall E R1 R2 C,
  subqual E (qua_join R1 R2) C -> subqual E R1 C /\ subqual E R2 C.
Proof.
  intros E R1 R2 C H. remember (qua_join R1 R2) as J.
  induction H; subst; try discriminate.
  - match goal with H : wf_qua _ (qua_join _ _) |- _ => inversion H; subst end.
    split; apply subqual_top; auto.
  - destruct IHsubqual; auto. split; apply subqual_join_inl; auto.
  - destruct IHsubqual; auto. split; apply subqual_join_inr; auto.
  - injection HeqJ; intros; subst; auto.
  - destruct IHsubqual1; destruct IHsubqual2; auto.
    split; apply subqual_meet_intro; auto.
Qed.

Lemma subqual_top_inv : forall E C,
  subqual E qua_top C -> forall A, wf_qua E A -> subqual E A C.
Proof.
  intros E C H. remember qua_top as T.
  induction H; subst; try discriminate; intros A HA.
  - apply subqual_top; auto.
  - apply subqual_join_inl; auto.
  - apply subqual_join_inr; auto.
  - apply subqual_meet_intro; auto.
Qed.

Lemma subqual_meet_inv : forall E R1 R2 C,
  subqual E (qua_meet R1 R2) C -> forall A, wf_env E -> wf_qua E A ->
  (forall C', subqual E R1 C' -> subqual E A C') ->
  (forall C', subqual E R2 C' -> subqual E A C') ->
  subqual E A C.
Proof.
  intros E R1 R2 C H. remember (qua_meet R1 R2) as M.
  induction H; subst; try discriminate; intros A Henv HA H1 H2.
  - apply subqual_top; auto.
  - apply subqual_join_inl; auto.
  - apply subqual_join_inr; auto.
  - injection HeqM; intros; subst; auto.
  - injection HeqM; intros; subst; auto.
  - apply subqual_meet_intro; auto.
Qed.

Lemma subqual_trans : forall E A B,
  subqual E A B -> forall C, subqual E B C -> subqual E A C.
Proof.
  induction 1; intros C HBC.
  - apply subqual_top_inv; auto.
  - apply subqual_bot; auto. apply (subqual_regular _ _ _ HBC).
  - auto.
  - eapply subqual_trans_qvar; eauto.
  - eapply subqual_trans_term_qvar; eauto.
  - apply IHsubqual. apply (proj1 (subqual_join_inv _ _ _ _ HBC)).
  - apply IHsubqual. apply (proj2 (subqual_join_inv _ _ _ _ HBC)).
  - apply subqual_join_elim; auto.
  - apply subqual_meet_eliml; auto.
  - apply subqual_meet_elimr; auto.
  - destruct (subqual_regular _ _ _ H) as [? [? ?]].
    eapply subqual_meet_inv; eauto.
Qed.

Definition qual_of (T : qtyp) : qua :=
  match T with qtyp_qtyp Q _ => Q end.

Lemma capture_prediction_aux : forall E u T,
  typing E u T -> value u -> subqual E (fv_exp_for_qua u) (qual_of T).
Proof.
  induction 1; intros Hv; simpl; try solve [inversion Hv]; auto.
  - match goal with H : subqtype _ _ _ |- _ => inversion H; subst end.
    eapply subqual_trans; eauto.
  - inversion Hv; subst. eapply subqual_trans; eauto.
  - inversion Hv; subst. eapply subqual_trans; eauto.
  - inversion Hv; subst.
    destruct (subqual_join_inv _ _ _ _ H) as [H3 H4].
    apply subqual_join_elim; eapply subqual_trans; eauto.
Qed.

Theorem capture_prediction : forall E u Q U,
  value u ->
  typing E u (qtyp_qtyp Q U) ->
  subqual E (fv_exp_for_qua u) Q.
Proof.
  intros E u Q U Hv Ht.
  exact (capture_prediction_aux E u (qtyp_qtyp Q U) Ht Hv).
Qed.

