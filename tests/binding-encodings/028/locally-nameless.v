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

Require Import LNNbE.
From Stdlib Require Import List.
Import ListNotations.

Example open_weakening_nbe :
  nbe [(47,nat_type)]
    (LNSurface.app (fn nat_type (explicit (var (free 47)) weaken)) zero)
    nat_type (nf_neut (ne_var (free 47))).
Proof.
  eapply nbe_run.
  - apply initial_env_cons with (a:=d_nat); [simpl; tauto|constructor|constructor].
  - constructor.
  - eapply eval_exp_app; [apply eval_exp_fn | apply eval_exp_zero |].
    apply eval_app_fn. eapply eval_exp_sub; [apply eval_sub_weaken |].
    eapply eval_exp_var. reflexivity.
  - apply read_nf_nat_neut. exact (read_ne_var (root_scope [(47,nat_type)]) 0).
Qed.
Print Assumptions open_weakening_nbe.

Example open_constant_function_nbe :
  nbe [(47,nat_type)] (fn nat_type (var (free 47)))
    (pi nat_type nat_type) (nf_fn nf_nat (nf_neut (ne_var (free 47)))).
Proof.
  eapply nbe_run.
  - apply initial_env_cons with (a:=d_nat); [simpl; tauto|constructor|constructor].
  - apply eval_exp_pi. constructor.
  - apply eval_exp_fn.
  - eapply read_nf_fn; [apply read_typ_nat| |apply eval_exp_nat|].
    + apply eval_app_fn. apply eval_exp_var. reflexivity.
    + apply read_nf_nat_neut. exact (read_ne_var (enter (root_scope [(47,nat_type)])) 0).
Qed.
Example open_identity_function_nbe :
  nbe [(47,nat_type)] (fn nat_type (var (bound 0)))
    (pi nat_type nat_type) (nf_fn nf_nat (nf_neut (ne_var (bound 0)))).
Proof.
  eapply nbe_run.
  - apply initial_env_cons with (a:=d_nat); [simpl; tauto|constructor|constructor].
  - apply eval_exp_pi. constructor.
  - apply eval_exp_fn.
  - eapply read_nf_fn; [apply read_typ_nat| |apply eval_exp_nat|].
    + apply eval_app_fn. apply eval_exp_var. reflexivity.
    + apply read_nf_nat_neut. exact (read_ne_var (enter (root_scope [(47,nat_type)])) 1).
Qed.
Print Assumptions open_constant_function_nbe.
Print Assumptions open_identity_function_nbe.

Require Import LNContext.
From Stdlib Require Import List.
Import ListNotations.

Example through_named_and_bound :
  ctx_lookup (free 47) (explicit (explicit (explicit nat_type weaken) weaken) weaken)
    (local (root [(8,zero);(47,nat_type)]) (var (free 47))).
Proof.
  apply (there_local _ _ _ (free 47)). apply there_root; [discriminate | constructor].
Qed.

Example through_two_lexical_binders :
  ctx_lookup (bound 1) (explicit (explicit (var (free 47)) weaken) weaken)
    (local (local (root [(47,nat_type)]) (var (free 47))) zero).
Proof. apply (there_local _ _ _ (bound 0)). constructor. Qed.

Example lexical_zero_is_not_a_root_name : forall A,
  ~ ctx_lookup (bound 0) A (root [(0,nat_type)]).
Proof. intros A H. inversion H. Qed.
Print Assumptions through_named_and_bound.

(* The neutral motive receives the left endpoint, right endpoint and
   equality witness in distinct slots. Its two endpoints must not swap. *)
Definition independent_motive := eq_ty nat_type (var (bound 2)) (var (bound 1)).
Example eqrec_separates_endpoints :
  eval_eqrec d_nat independent_motive zero d_zero (d_succ d_zero)
    (d_neut d_nat (d_var 0)) empty_env
    (d_neut (d_eq d_nat d_zero (d_succ d_zero))
      (d_eqrec empty_env d_nat independent_motive zero d_zero (d_succ d_zero) (d_var 0))).
Proof.
  apply eval_eqrec_neut. apply eval_exp_eq.
  - apply eval_exp_nat.
  - apply eval_exp_var. reflexivity.
  - apply eval_exp_var. reflexivity.
Qed.
Print Assumptions eqrec_separates_endpoints.
