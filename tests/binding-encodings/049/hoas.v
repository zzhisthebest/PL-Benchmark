From Stdlib Require Import List Arith Lia.
Require Import SysF.
Import ListNotations.
Fail Check Syntax.Q.
Example replacing_a_type_variable x (u : dtype) :
  replace x u (Funty (Var x) (Var x)) = Funty u u.
Proof. now rewrite replace_fun, replace_var, Nat.eqb_refl. Qed.
Print Assumptions replacing_a_type_variable.
Example id_poly : type_assignment [] (pure_abs (pure_var 0))
 (poly_abs (fun a=>poly_arr a a)).
Proof.
 set (f:=fun a=>poly_arr a a).
 apply (@type_assignment_gen [] _ f (fresh (All f))); [apply body_fun; apply body_id|exact (fresh_bound _ _ (Nat.le_refl _))|constructor|].
 apply type_assignment_abs. apply type_assignment_var. reflexivity. Qed.
Example no_capture : type_assignment [poly_abs(fun a=>poly_abs(fun _=>a))] (pure_var 0)
 (poly_abs(fun _=>poly_var 7)).
Proof. apply (@type_assignment_inst _ _ (fun a=>poly_abs(fun _=>a)) (poly_var 7));
 [apply body_const_binder;apply body_id|apply type_assignment_var; reflexivity]. Qed.
Example open_context : type_assignment [poly_var 7] (pure_var 0) (poly_abs(fun _=>poly_var 7)).
Proof.
 apply (@type_assignment_gen _ _ (fun _=>poly_var 7) 8); [apply body_const| | |apply type_assignment_var; reflexivity].
 - rewrite (free_all _ 8 9 (body_const _) ltac:(lia)),free_var. reflexivity.
 - constructor; [apply (free_var 8 7)|constructor].
Qed.
Print Assumptions id_poly.
Print Assumptions open_context.
Print Assumptions no_capture.

(* Instantiate the outer quantifier without capturing the argument or
   changing the independent free type variable. *)
Example instantiate_under_two_scopes :
  type_assignment
    [poly_abs (fun a => poly_abs (fun _ => poly_arr a (poly_var 1)))]
    (pure_var 0) (poly_abs (fun _ => poly_arr (poly_var 7) (poly_var 1))).
Proof.
  eapply (@type_assignment_inst _ _
    (fun a => poly_abs (fun _ => poly_arr a (poly_var 1))) (poly_var 7)).
  - apply body_const_binder, body_fun; [apply body_id|apply body_const].
  - apply type_assignment_var. reflexivity.
Qed.
Print Assumptions instantiate_under_two_scopes.

(* The left occurrence instantiates its parameter with the whole
   polymorphic type; the right remains polymorphic. *)
Definition self_type := poly_abs (fun a=>poly_arr a a).
Example polymorphic_self_application :
  type_assignment [self_type] (pure_app (pure_var 0) (pure_var 0)) self_type.
Proof.
  apply (@type_assignment_app _ _ _ self_type _).
  -
    apply (@type_assignment_inst _ _ (fun a=>poly_arr a a) self_type).
    + apply body_fun; apply body_id.
    + apply type_assignment_var. reflexivity.
  - apply type_assignment_var. reflexivity.
Qed.
Print Assumptions polymorphic_self_application.
