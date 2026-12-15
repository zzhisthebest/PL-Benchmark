Require Import Coq.Logic.FunctionalExtensionality.

Require Import Coq.Program.Equality.

Require Export Metalib.Metatheory.

Require Export Metalib.LibLNgen.

Require Export syntax_ott.

Fixpoint close_exp_wrt_exp_rec (n1 : nat) (x1 : var) (e1 : exp) {struct e1} : exp :=
  match e1 with
    | trm_var_f x2 => if (x1 == x2) then (trm_var_b n1) else (trm_var_f x2)
    | trm_var_b n2 => if (lt_ge_dec n2 n1) then (trm_var_b n2) else (trm_var_b (S n2))
    | trm_unit => trm_unit
    | trm_lit i1 => trm_lit i1
    | trm_abs e2 => trm_abs (close_exp_wrt_exp_rec (S n1) x1 e2)
    | trm_app e2 e3 => trm_app (close_exp_wrt_exp_rec n1 x1 e2) (close_exp_wrt_exp_rec n1 x1 e3)
    | trm_pair e2 e3 => trm_pair (close_exp_wrt_exp_rec n1 x1 e2) (close_exp_wrt_exp_rec n1 x1 e3)
    | trm_rcd l1 e2 => trm_rcd l1 (close_exp_wrt_exp_rec n1 x1 e2)
    | trm_proj e2 l1 => trm_proj (close_exp_wrt_exp_rec n1 x1 e2) l1
    | trm_capp c1 e2 => trm_capp c1 (close_exp_wrt_exp_rec n1 x1 e2)
  end.

Definition close_exp_wrt_exp x1 e1 := close_exp_wrt_exp_rec 0 x1 e1.
