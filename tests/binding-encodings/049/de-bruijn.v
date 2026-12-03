From Stdlib Require Import List Arith Lia.
Require Import SysF.
Import ListNotations.
Example id_poly : type_assignment [] (pure_abs (pure_var 0))
 (poly_abs (poly_arr (poly_var 0) (poly_var 0))).
Proof. apply type_assignment_gen. apply type_assignment_abs. apply type_assignment_var. reflexivity. Qed.
Example no_capture : subst_poly_type (scons (poly_var 7) poly_var) (poly_abs(poly_var 1))=poly_abs(poly_var 8).
Proof. reflexivity. Qed.
Example open_context : type_assignment [poly_var 7] (pure_var 0) (poly_abs (poly_var 8)).
Proof. apply type_assignment_gen. apply type_assignment_var. reflexivity. Qed.
Print Assumptions id_poly.
Print Assumptions open_context.
Print Assumptions no_capture.

(* Instantiate the outer quantifier without capturing the argument or
   changing the independent free type variable. *)
Example instantiate_under_two_scopes :
  subst_poly_type (scons (poly_var 7) poly_var)
    (poly_abs (poly_arr (poly_var 1) (poly_var 2))) =
  poly_abs (poly_arr (poly_var 8) (poly_var 1)).
Proof. reflexivity. Qed.
Print Assumptions instantiate_under_two_scopes.

(* The left occurrence instantiates its parameter with the whole
   polymorphic type; the right remains polymorphic. *)
Definition self_type := poly_abs (poly_arr (poly_var 0) (poly_var 0)).
Example polymorphic_self_application :
  type_assignment [self_type] (pure_app (pure_var 0) (pure_var 0)) self_type.
Proof.
  apply (@type_assignment_app _ _ _ self_type _).
  -
    change (type_assignment [self_type] (pure_var 0)
      (subst_poly_type (scons self_type poly_var) (poly_arr (poly_var 0) (poly_var 0)))).
    apply (@type_assignment_inst _ _ (poly_arr (poly_var 0) (poly_var 0)) self_type), type_assignment_var.
    reflexivity.
  - apply type_assignment_var. reflexivity.
Qed.
Print Assumptions polymorphic_self_application.
