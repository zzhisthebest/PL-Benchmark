From Mctt.Core.Semantic Require Import NbE.
From Stdlib Require Import List.
Import ListNotations.

(* x:Nat |- (lambda y:Nat. x) zero. Inside the function the explicit
   weakening recovers the outer environment, not the argument zero. *)
Example open_weakening_readback :
 nbe [a_nat] (a_app (a_fn a_nat (a_sub (a_var 0) a_weaken)) a_zero)
     a_nat (nf_neut (ne_var 0)).
Proof.
 eapply nbe_run.
 - eapply initial_env_cons; [apply initial_env_nil|apply eval_exp_nat].
 - apply eval_exp_nat.
 - eapply eval_exp_app; [apply eval_exp_fn|apply eval_exp_zero|].
   apply eval_app_fn. eapply eval_exp_sub; [apply eval_sub_weaken|apply eval_exp_var].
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
 - split; [apply read_weakened | exact weaken_equation].
Qed.
Print Assumptions normal_form_is_definitionally_equal.

(* The neutral motive receives the left endpoint, right endpoint and
   equality witness in distinct slots. Its two endpoints must not swap. *)
Definition independent_motive := a_eq a_nat (a_var 2) (a_var 1).
Example eqrec_separates_endpoints :
  eval_eqrec d_nat independent_motive a_zero d_zero (d_succ d_zero)
    (d_neut d_nat (d_var 0)) empty_env
    (d_neut (d_eq d_nat d_zero (d_succ d_zero))
      (d_eqrec empty_env d_nat independent_motive a_zero d_zero (d_succ d_zero) (d_var 0))).
Proof. apply eval_eqrec_neut. apply eval_exp_eq; [apply eval_exp_nat|apply eval_exp_var|apply eval_exp_var]. Qed.
Print Assumptions eqrec_separates_endpoints.
