From Mctt.Core.Semantic Require Import NbE.
From Stdlib Require Import List.
Import ListNotations.

Definition weakening_body := bind_term 1 (fun _ _ => a_sub (a_var 0) a_weaken).
Definition identity_body := bind_term 1 (fun _ formal => formal 0).

(* x:Nat |- (lambda y:Nat. x) zero. Inside the function the explicit
   weakening recovers the outer environment, not the argument zero. *)
Example open_weakening_readback :
 nbe [a_nat] (a_app (a_fn a_nat weakening_body) a_zero)
     a_nat (nf_neut (ne_var 0)).
Proof.
 eapply nbe_run.
 - eapply initial_env_cons; [apply initial_env_nil|apply eval_exp_nat].
 - apply eval_exp_nat.
 - eapply eval_exp_app; [apply eval_exp_fn|apply eval_exp_zero|].
   apply eval_app_fn. unfold weakening_body; rewrite bind_term_scope, inspect_scope_term.
   eapply eval_exp_sub; [apply eval_sub_weaken|apply eval_exp_var].
 - apply read_nf_nat_neut. exact (read_ne_var 1 0).
Qed.
Print Assumptions open_weakening_readback.

Definition two_nat := [a_nat; a_nat].
Definition outer_type := a_sub (a_sub a_nat a_weaken) a_weaken.
Definition weakened_outer := a_sub (a_var 0) a_weaken.
Definition outer_nf := nf_neut (ne_var 1).

Local Lemma ctx_two : wf_ctx two_nat.
Proof. assert (H : wf_ctx [a_nat]) by (eapply wf_ctx_extend; [apply wf_ctx_empty | apply wf_nat; apply wf_ctx_empty]).
  unfold two_nat. eapply wf_ctx_extend; [exact H | apply wf_nat; exact H]. Qed.
Local Lemma weaken_equation :
  wf_exp_eq two_nat outer_type weakened_outer (a_var 1).
Proof. apply wf_exp_eq_var_weaken; [apply ctx_two | apply here]. Qed.

Local Lemma read_outer (e : exp) :
  (forall ρ : env, eval_exp e ρ (ρ 1)) -> nbe two_nat e outer_type outer_nf.
Proof.
 intro Ev. eapply nbe_run.
 - unfold two_nat. eapply initial_env_cons; [eapply initial_env_cons; [apply initial_env_nil | apply eval_exp_nat] | apply eval_exp_nat].
 - unfold outer_type. (eapply eval_exp_sub; [apply eval_sub_weaken|]).
   eapply eval_exp_sub; [apply eval_sub_weaken|apply eval_exp_nat].
 - apply Ev.
 - apply read_nf_nat_neut. exact (read_ne_var 2 0).
Qed.
Local Lemma read_weakened : nbe two_nat weakened_outer outer_type outer_nf.
Proof. apply read_outer. intro ρ. eapply eval_exp_sub; [apply eval_sub_weaken |].
 change (eval_exp (a_var 0) (drop_env ρ) ((drop_env ρ) 0)). apply eval_exp_var. Qed.

Example normal_form_is_definitionally_equal :
  wf_exp two_nat outer_type weakened_outer /\
  (nbe two_nat weakened_outer outer_type outer_nf /\ wf_exp_eq two_nat outer_type weakened_outer outer_nf).
Proof. split.
 - eapply wf_exp_sub; [apply wf_sub_weaken; apply ctx_two | apply wf_vlookup; [ | apply here]].
   eapply wf_ctx_extend; [apply wf_ctx_empty | apply wf_nat; apply wf_ctx_empty].
 - split; [apply read_weakened | unfold outer_nf; rewrite erase_nf_neut, erase_ne_var; exact weaken_equation].
Qed.
Print Assumptions normal_form_is_definitionally_equal.

Example identity_not_confused_with_outer_variable :
 nbe [a_nat] (a_app (a_fn a_nat identity_body) a_zero) a_nat nf_zero.
Proof.
 eapply nbe_run.
 - eapply initial_env_cons; [apply initial_env_nil|apply eval_exp_nat].
 - apply eval_exp_nat.
 - eapply eval_exp_app; [apply eval_exp_fn|apply eval_exp_zero|].
   apply eval_app_fn. unfold identity_body; rewrite bind_term_scope, inspect_scope_term.
   apply eval_exp_var.
 - apply read_nf_zero.
Qed.

(* Opening replaces the variable in the image of the substitution, not
   the same index in the subject, and it does not calculate the suspension. *)
Definition suspended_body :=
  bind_term 1 (fun _ formal => a_sub (a_var 0) (a_extend a_id (formal 0))).

Example only_substitution_image_changes :
  run_term suspended_body a_var (fun _ => a_zero) =
  a_sub (a_var 0) (a_extend a_id a_zero).
Proof.
  unfold suspended_body. rewrite bind_term_scope, run_term_map, inspect_scope_term.
  rewrite map_a_sub, map_a_extend, map_a_id, map_a_var.
  unfold term_slot, term_arguments.
  cbn.
  now rewrite lift_term_map, map_a_zero.
Qed.

Example two_arguments_in_recursion_branch :
  run_term (bind_term 2 (fun _ v => a_app (v 1) (v 0))) a_var
    (fun n => match n with 0 => a_zero | S _ => a_succ a_zero end) =
  a_app (a_succ a_zero) a_zero.
Proof.
  rewrite bind_term_scope, run_term_map, inspect_scope_term, map_a_app, !map_a_var.
  unfold term_slot, term_arguments; cbn.
  now rewrite !lift_term_map, map_a_succ, !map_a_zero.
Qed.

Example equality_motive_retains_its_three_formals :
  run_normal (bind_normal 1 (fun _ vars =>
    nf_neut (ne_eqrec nf_nat (scope_normal 3 (nf_neut (lift_neutral 3 (vars 0))))
      (scope_normal 1 (nf_neut (ne_var 0))) nf_zero nf_zero (vars 0))))
    ne_var (fun _ => ne_var 7) =
  nf_neut (ne_eqrec nf_nat (scope_normal 3 (nf_neut (ne_var 10)))
    (scope_normal 1 (nf_neut (ne_var 0))) nf_zero nf_zero (ne_var 7)).
Proof.
  rewrite bind_normal_scope. rewrite lift_neutral_map, map_ne_var.
  change (run_normal (scope_normal 1
    (nf_neut (ne_eqrec nf_nat (scope_normal 3 (nf_neut (ne_var 3)))
      (scope_normal 1 (nf_neut (ne_var 0))) nf_zero nf_zero (ne_var 0)))) ne_var
      (fun _ => ne_var 7) =
    nf_neut (ne_eqrec nf_nat (scope_normal 3 (nf_neut (ne_var 10)))
      (scope_normal 1 (nf_neut (ne_var 0))) nf_zero nf_zero (ne_var 7))).
  rewrite run_normal_map, inspect_scope_normal, map_nf_neut, map_ne_eqrec.
  rewrite !inspect_scope_normal, !map_nf_neut, !map_ne_var, map_nf_nat, !map_nf_zero.
  unfold neutral_slot, neutral_arguments; cbn.
  now rewrite !lift_neutral_map, !map_ne_var.
Qed.

Print Assumptions identity_not_confused_with_outer_variable.
Print Assumptions only_substitution_image_changes.
Print Assumptions two_arguments_in_recursion_branch.
Print Assumptions equality_motive_retains_its_three_formals.

(* The neutral motive receives the left endpoint, right endpoint and
   equality witness in distinct slots. Its two endpoints must not swap. *)
Definition independent_motive := scope_term 3 (a_eq a_nat (a_var 2) (a_var 1)).
Definition independent_branch := scope_term 1 a_zero.
Example eqrec_separates_endpoints :
  eval_eqrec d_nat independent_motive independent_branch d_zero (d_succ d_zero)
    (d_neut d_nat (d_var 0)) empty_env
    (d_neut (d_eq d_nat d_zero (d_succ d_zero))
      (d_eqrec empty_env d_nat independent_motive independent_branch d_zero (d_succ d_zero) (d_var 0))).
Proof.
  apply eval_eqrec_neut. unfold independent_motive. rewrite inspect_scope_term.
  apply eval_exp_eq; [apply eval_exp_nat|apply eval_exp_var|apply eval_exp_var].
Qed.
Print Assumptions eqrec_separates_endpoints.
