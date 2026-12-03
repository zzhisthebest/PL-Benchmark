Require Import Qual.typing.

(* A case arm is already a function, not a binder. The step selects it
   and applies it to the payload, preserving both free names. *)
Example case_does_not_bind (p:grade) (x y:tmvar) :
  Step (a_Case p (a_Inj1 (a_Var_f x)) (a_Var_f y) a_TmUnit)
       (a_App (a_Var_f y) p (a_Var_f x)).
Proof. apply S_Case1Beta; constructor. Qed.
Print Assumptions case_does_not_bind.

(* The pair eliminator binds the first component once. The second
   component is passed to the resulting function in a separate step. *)
Example native_pair_order :
  let branch := a_Abs q_Bot a_TyUnit (a_Var_b 1) in
  let first := a_TmUnit in
  let second := a_Inj1 a_TmUnit in
  let mid := a_App (a_Abs q_Bot a_TyUnit first) q_Bot second in
  Step (a_LetPair q_Bot (a_WPair first q_Bot second) branch) mid /\
  Step mid first.
Proof.
  cbn. split.
  - apply S_LetPairBeta; repeat constructor; intros; cbn; constructor.
  - apply S_Beta; repeat constructor; intros; cbn; constructor.
Qed.
Example native_dependency (x : tmvar) :
  open_tm_wrt_tm (a_Pi q_Bot (a_Var_b 0) (a_App (a_Var_b 1) q_Bot (a_Var_b 0)))
                 (a_Var_f x) =
  a_Pi q_Bot (a_Var_f x) (a_App (a_Var_f x) q_Bot (a_Var_b 0)).
Proof. reflexivity. Qed.
