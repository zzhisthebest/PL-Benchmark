From Stdlib Require Import List Arith Lia.
Require Import SysF.
Import ListNotations.
Example id_poly : type_assignment [] (pure_abs (pure_var 0)) (poly_abs (arr (v None) (v None))).
Proof. apply (@type_assignment_gen [] _ (poly_arr (poly_var 0) (poly_var 0)) 0); [constructor|]. apply type_assignment_abs. apply type_assignment_var. reflexivity. Qed.
Example no_capture : inst (poly_var 7) (all (v (Some None)))=poly_abs (v (Some 7)).
Proof. reflexivity. Qed.
Example open_context : type_assignment [poly_var 7] (pure_var 0) (poly_abs (v (Some 7))).
Proof. apply (@type_assignment_gen _ _ (poly_var 7) 8); [repeat constructor|apply type_assignment_var; reflexivity]. Qed.
Print Assumptions id_poly.
Print Assumptions open_context.
Print Assumptions no_capture.

(* Instantiate the outer quantifier without capturing the argument or
   changing the independent free type variable. *)
Example instantiate_under_two_scopes :
  inst (poly_var 7) (all (arr (v (Some None)) (v (Some (Some 1))))) =
  poly_abs (arr (v (Some 7)) (v (Some 1))).
Proof. reflexivity. Qed.
Print Assumptions instantiate_under_two_scopes.

(* The left occurrence instantiates its parameter with the whole
   polymorphic type; the right remains polymorphic. *)
Definition self_type := poly_abs (arr (v None) (v None)).
Example polymorphic_self_application :
  type_assignment [self_type] (pure_app (pure_var 0) (pure_var 0)) self_type.
Proof.
  apply (@type_assignment_app _ _ _ self_type _).
  -
    change (type_assignment [self_type] (pure_var 0) (inst self_type (arr (v None) (v None)))).
    apply (@type_assignment_inst _ _ (arr (v None) (v None)) self_type), type_assignment_var.
    reflexivity.
  - apply type_assignment_var. reflexivity.
Qed.
Print Assumptions polymorphic_self_application.
