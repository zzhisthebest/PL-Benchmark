Require Import LNSystem LNNbE.
From Stdlib Require Import List.
Import ListNotations.

Definition two_names := [(8,nat_type);(47,nat_type)].
Definition outer_ty := explicit (explicit nat_type weaken) weaken.
Definition indirect := explicit (var (free 47)) weaken.
Definition direct := var (free 47).
Definition outer_nf := nf_neut (ne_var (free 47)).

Local Lemma names_wf : wf_ctx (root two_names).
Proof.
  assert (W : wf_ctx (root [(47,nat_type)])).
  { eapply wf_ctx_root_extend; [simpl; tauto|constructor|apply wf_nat; constructor]. }
  eapply wf_ctx_root_extend; [simpl; intuition discriminate|exact W|apply wf_nat; exact W].
Qed.
Local Lemma outer_equal : wf_exp_eq (root two_names) outer_ty indirect direct.
Proof. apply wf_exp_eq_var_weaken_root; [exact names_wf | apply here_root]. Qed.
Local Lemma read_outer e :
  (forall r, fst r = root_scope two_names -> eval_exp e r (snd r 1)) ->
  nbe two_names e outer_ty outer_nf.
Proof.
  intro E. eapply nbe_run.
  - eapply initial_env_cons; [simpl; intuition discriminate| |apply eval_exp_nat].
    eapply initial_env_cons; [simpl; tauto|constructor|apply eval_exp_nat].
  - eapply eval_exp_sub; [apply eval_sub_weaken|].
    eapply eval_exp_sub; [apply eval_sub_weaken|apply eval_exp_nat].
  - apply E. reflexivity.
  - apply read_nf_nat_neut. apply (read_ne_var (root_scope two_names) 0).
Qed.
Local Lemma read_indirect : nbe two_names indirect outer_ty outer_nf.
Proof. apply read_outer. intros [s vals] H. cbn in H. subst s.
  eapply eval_exp_sub; [apply eval_sub_weaken|]. apply eval_exp_var. reflexivity. Qed.

Example completeness_instance :
  wf_exp_eq (root two_names) outer_ty indirect direct /\
  nbe two_names indirect outer_ty outer_nf /\ nbe two_names direct outer_ty outer_nf.
Proof. split; [exact outer_equal|]. split; [exact read_indirect|].
  apply read_outer. intros [s vals] H. cbn in H. subst s. apply eval_exp_var. reflexivity. Qed.

Example soundness_instance :
  wf_exp (root two_names) outer_ty indirect /\
  nbe two_names indirect outer_ty outer_nf /\
  wf_exp_eq (root two_names) outer_ty indirect (nf_to_exp outer_nf).
Proof. split.
  - eapply wf_exp_sub; [apply wf_sub_weaken_root; exact names_wf|].
    apply wf_vlookup; [eapply wf_ctx_root_extend; [simpl; tauto|constructor|apply wf_nat; constructor]|apply here_root].
  - split; [exact read_indirect|exact outer_equal].
Qed.
Print Assumptions completeness_instance.
Print Assumptions soundness_instance.

(* At a named boundary, Wk followed by reinstating the head is the
   substitution eta equation. Both sides must keep the head name 8, as
   well as the tail name 47, available to the same subject. *)
Definition named_eta := extend_free 8 (compose weaken identity)
                                  (explicit (var (free 8)) identity).
Example named_eta_derivable :
  wf_sub_eq (root two_names) (root two_names) identity named_eta.
Proof. apply wf_sub_eq_extend_free. apply wf_sub_id. exact names_wf. Qed.

Definition two_values : env := (root_scope two_names, fun i =>
  match i with 0 => d_zero | _ => d_succ d_zero end).
Example named_eta_evaluates :
  eval_sub named_eta two_values
    (extend_free_env 8 (drop_env two_values) d_zero).
Proof.
  apply eval_sub_extend_free.
  - eapply eval_sub_compose; [apply eval_sub_id|apply eval_sub_weaken].
  - reflexivity.
  - simpl; intuition discriminate.
  - eapply eval_exp_sub; [apply eval_sub_id|apply eval_exp_var; reflexivity].
Qed.
Example named_eta_observations :
  eval_exp (explicit (var (free 8)) named_eta) two_values d_zero /\
  eval_exp (explicit (var (free 47)) named_eta) two_values (d_succ d_zero).
Proof. split; eapply eval_exp_sub; try apply named_eta_evaluates;
  apply eval_exp_var; reflexivity. Qed.
Print Assumptions named_eta_derivable.
Print Assumptions named_eta_observations.

Example substitutions_respect_layout : forall s r result,
  eval_sub s r result ->
  fst result = subject_scope (fst r) s.
Proof.
  induction s; intros r result H; inversion H; subst; simpl; try reflexivity.
  - match goal with A : eval_sub s2 ?r ?mid, B : eval_sub s1 ?mid ?final |- _ =>
      rewrite (IHs1 _ _ B), (IHs2 _ _ A); reflexivity end.
  - f_equal. eapply IHs; eassumption.
  - f_equal. eapply IHs; eassumption.
Qed.
Print Assumptions substitutions_respect_layout.

Local Lemma subcontext_same_layout : forall G D,
  wf_ctx_sub G D -> layout G = layout D.
Proof. fix IH 3. intros G D H. destruct H; simpl; try reflexivity.
  - match goal with K : wf_ctx_sub _ _ |- _ =>
      pose proof (f_equal roots (IH _ _ K)) as E; simpl in E; rewrite E end.
    reflexivity.
  - f_equal. eapply IH; eassumption.
Qed.

Example typed_substitution_layout : forall G D s,
  wf_sub G D s -> subject_scope (layout G) s = layout D.
Proof. fix IH 4. intros G D s H. destruct H; simpl; try reflexivity.
  - destruct (layout Γ); reflexivity.
  - match goal with K : wf_sub _ _ _, L : wf_sub _ _ _ |- _ =>
      rewrite (IH _ _ _ K), (IH _ _ _ L); reflexivity end.
  - f_equal. eapply IH; eassumption.
  - etransitivity; [eapply IH; eassumption|apply subcontext_same_layout; assumption].
  - match goal with K : wf_sub _ _ _ |- _ => rewrite (IH _ _ _ K) end. reflexivity.
Qed.
Print Assumptions typed_substitution_layout.
