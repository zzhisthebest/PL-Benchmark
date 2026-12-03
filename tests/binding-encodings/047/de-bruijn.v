From logrel_ifc.lambda_sec Require Import typing.
Definition supply (v e : expr) := e.[v/].

(* An open program with a single named/positional input; the lambda ignores
   its bound argument. Both high arguments instantiate exactly this program. *)
Definition program := App (Lam (Var 1)) Unit.
Example run_input (b : bool) :
  pstep (supply (Bool b) program, ∅) (Bool b, ∅).
Proof.
  eapply Ectx_step with (K := []) (e1' := App (Lam (Bool b)) Unit)
    (e2' := Bool b); [reflexivity | reflexivity |].
  exact (BetaS (Bool b) Unit UnitV ∅ eq_refl).
Qed.
Example branch_scope :
  supply (Bool false) (Case (Var 0) (Pair (Var 0) (Var 1)) (Var 0))
  = Case (Bool false) (Pair (Var 0) (Bool false)) (Var 0).
Proof. reflexivity. Qed.
Example type_binder_is_not_term_binder :
  supply (Bool true) (TLam (Var 0)) = TLam (Bool true).
Proof. reflexivity. Qed.
Print Assumptions run_input.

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
  head_step (Unpack (Pack (Bool true)) (Pair (Var 0) (Var 1))) ∅ []
            (Pair (Bool true) (Var 0)) ∅ [].
Proof. exact (UnpackPackS (Bool true) (Pair (Var 0) (Var 1)) (BoolV true) ∅ eq_refl). Qed.
Print Assumptions unpack_keeps_the_external_variable.
