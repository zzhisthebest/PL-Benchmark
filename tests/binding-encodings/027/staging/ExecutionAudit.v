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
