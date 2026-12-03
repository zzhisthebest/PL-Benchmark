From CBPV Require Import StrongReduction.
From Stdlib Require Import List Logic.Eqdep_dec.

Example reduce_under_lambda (scope:list nat) :
 @sstep (names scope)
   (lambda (caseP (pair (var_value None) u) (ret (var_value (Some None)))))
   (lambda (ret (var_value None))).
Proof. apply sstepLambda,sstepPrimitive,pstepCaseP. reflexivity. Qed.

Example external_survives_pair (scope:list nat) (x:names scope) :
 @sstep (names scope)
   (caseP (pair u u) (ret (var_value (Some (Some x)))))
   (ret (var_value x)).
Proof. apply sstepPrimitive,pstepCaseP. reflexivity. Qed.
Print Assumptions reduce_under_lambda.
Print Assumptions external_survives_pair.

(* A free name identifies the variable, not the proof that it is in scope. *)
Example root_name_identity (scope:list nat) (x y:names scope) :
  proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as [x Hx], y as [y Hy]; simpl. intros ->.
  f_equal. apply UIP_dec. decide equality.
Qed.
Print Assumptions root_name_identity.
