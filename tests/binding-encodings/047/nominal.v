From logrel_ifc.lambda_sec Require Import typing.

Definition program := App (Lam 7 (Var 0)) Unit.
Example run_input (b : bool) :
  pstep (subst_name 0 (Bool b) program, ∅) (Bool b, ∅).
Proof.
 eapply Ectx_step with (K := []) (e1' := App (Lam 8 (Bool b)) Unit)
   (e2' := Bool b); [reflexivity | reflexivity |].
 exact (BetaS 8 (Bool b) Unit UnitV ∅ eq_refl).
Qed.
Example capture_avoided :
 alpha (subst_name 0 (Var 2) (Lam 2 (Pair (Var 0) (Var 2))))
       (Lam 9 (Pair (Var 2) (Var 9))).
Proof. reflexivity. Qed.
Example branch_shadow :
 alpha (subst_name 0 (Bool true) (Case (Var 0) 0 (Var 0) 5 (Var 0)))
       (Case (Bool true) 3 (Var 3) 4 (Bool true)).
Proof. reflexivity. Qed.
Example free_not_bound : ~ alpha (Lam 0 (Var 1)) (Lam 1 (Var 1)).
Proof. discriminate. Qed.
Example bool_observation b c : alpha (#(BoolV b)) (#(BoolV c)) <-> b = c.
Proof. unfold alpha; simpl. split; congruence. Qed.
Print Assumptions run_input.
Print Assumptions capture_avoided.
Print Assumptions bool_observation.
Example swap_affects_free_and_bound_atoms :
  permute (swap_atom 0 7) (Lam 0 (Pair (Var 7) (Var 0))) =
  Lam 7 (Pair (Var 0) (Var 7)).
Proof. reflexivity. Qed.

(* A conditional arm is an expression in the same context, unlike Case.
   Reducing its test and selecting the arm must not bind or rename it. *)
Example conditional_keeps_free_arm :
  pstep (If (Seq Unit (Bool true)) (Var 0) Unit, ∅)
        (If (Bool true) (Var 0) Unit, ∅) /\
  pstep (If (Bool true) (Var 0) Unit, ∅) ((Var 0), ∅).
Proof.
  split.
  - eapply Ectx_step with (K := [IfCtx (Var 0) Unit])
      (e1' := Seq Unit (Bool true)) (e2' := Bool true);
      [reflexivity | reflexivity |].
    exact (SeqBetaS Unit (Bool true) UnitV ∅ eq_refl).
  - eapply Ectx_step with (K := []); [reflexivity | reflexivity | apply IfTrueS].
Qed.
Print Assumptions conditional_keeps_free_arm.

Example unpack_keeps_the_external_variable :
  head_step (Unpack (Pack (Bool true)) 7 (Pair (Var 7) (Var 1))) ∅ []
            (Pair (Bool true) (Var 1)) ∅ [].
Proof. exact (UnpackPackS 7 (Bool true) (Pair (Var 7) (Var 1)) (BoolV true) ∅ eq_refl). Qed.
Print Assumptions unpack_keeps_the_external_variable.
