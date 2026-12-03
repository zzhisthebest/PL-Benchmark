Require Import dqtt_ott.

(* Spread opens its body with the left component, then applies it to the right. *)
Example spread_order :
  Step (a_Spread (a_Tensor a_TmUnit a_Type) (a_Var_b 0) a_TyUnit)
       (a_App a_TmUnit a_Type).
Proof. apply S_SpreadBeta; repeat constructor. Qed.

(* The inner index 0 stays bound, while index 1 denotes the outer variable. *)
Example under_spread :
  open_tm_wrt_tm
    (a_Spread (a_Var_b 0) (a_App (a_Var_b 1) (a_Var_b 0)) (a_Var_b 0))
    a_TmUnit =
  a_Spread a_TmUnit (a_App a_TmUnit (a_Var_b 0)) a_TmUnit.
Proof. reflexivity. Qed.

Example right_case_applies_its_branch x q :
  Step (a_Case q (a_Inj2 a_TmUnit) a_Type (a_Var_f x) a_TyUnit)
       (a_App (a_Var_f x) a_TmUnit).
Proof. apply S_Case2Beta; repeat constructor. Qed.
