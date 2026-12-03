From Stdlib Require Import List.

(* pure lambda-terms M, N, .. *)
Inductive pure_term : Type :=
  | pure_var : nat -> pure_term
  | pure_app : pure_term -> pure_term -> pure_term
  | pure_abs : pure_term -> pure_term.

Require Export TypeSyntax.
Definition poly_type := dtype.
Definition poly_var := Var.
Definition poly_arr := Funty.
Definition poly_abs := All.
Definition environment := list poly_type.

(*
  Curry-style System F Type Assignment predicate
  Γ ⊢ M : τ is (type_assignment Γ M τ)
*)
Inductive type_assignment : environment -> pure_term -> poly_type -> Prop :=
| type_assignment_var {Gamma x t} :
    nth_error Gamma x = Some t ->
    type_assignment Gamma (pure_var x) t
| type_assignment_app {Gamma M N s t} :
    type_assignment Gamma M (poly_arr s t) -> type_assignment Gamma N s ->
    type_assignment Gamma (pure_app M N) t
| type_assignment_abs {Gamma M s t} :
    type_assignment (s :: Gamma) M t ->
    type_assignment Gamma (pure_abs M) (poly_arr s t)
| type_assignment_inst {Gamma M f t} :
    Body f -> type_assignment Gamma M (poly_abs f) -> type_assignment Gamma M (f t)
| type_assignment_gen {Gamma M f x} :
    Body f -> free x (poly_abs f)=false -> Forall (fun s=>free x s=false) Gamma ->
    type_assignment Gamma M (f (poly_var x)) -> type_assignment Gamma M (poly_abs f).

Definition SysF_TYP : pure_term -> Prop :=
  fun M => exists Gamma t, type_assignment Gamma M t.
