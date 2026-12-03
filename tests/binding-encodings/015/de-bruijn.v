From CBPV Require Import StrongReduction.


Example reduce_under_lambda (n:nat) :
 @sstep n
   (lambda (caseP (pair (@var_value (S n) None) u) (ret (@var_value (S (S (S n))) (Some None)))))
   (lambda (ret (@var_value (S n) None))).
Proof. apply sstepLambda,sstepPrimitive,pstepCaseP. reflexivity. Qed.

Example external_survives_pair (n:nat) (x:fin n) :
 @sstep n
   (caseP (pair u u) (ret (@var_value (S (S n)) (Some (Some x)))))
   (ret (var_value x)).
Proof. apply sstepPrimitive,pstepCaseP. reflexivity. Qed.
Print Assumptions reduce_under_lambda.
Print Assumptions external_survives_pair.
