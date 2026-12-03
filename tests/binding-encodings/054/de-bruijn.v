Require Import beta.

(* The original runner allows supplied conversion laws by fully qualified
   name. Moving the laws to a different file must not change this policy. *)
Check Top.dqtt_ott.Beta.
Check Top.beta.B_Refl.
Check Top.beta.B_Step.
Check Top.beta.invert_Beta_a_Pi2.

Example spread_order :
  Step 0 (a_Spread (a_Tensor a_TmUnit a_Type) (a_Var 0) a_TyUnit)
         (a_App a_TmUnit a_Type).
Proof. apply S_SpreadBeta; simpl; repeat split; auto. Qed.

(* The argument has a free slot: it must shift under Spread's single binder. *)
Example open_under_spread :
  open_body (a_Spread (a_Var 0) (a_App (a_Var 1) (a_Var 0)) (a_Var 1))
            (a_Inj1 (a_Var 0)) =
  a_Spread (a_Inj1 (a_Var 0)) (a_App (a_Inj1 (a_Var 1)) (a_Var 0)) (a_Var 0).
Proof. reflexivity. Qed.

Example spread_motive_slots :
  motive 2 (a_App (a_Var 0) (a_Var 1)) (a_Tensor (a_Var 1) (a_Var 0)) =
  a_App (a_Tensor (a_Var 1) (a_Var 0)) (a_Var 2).
Proof. reflexivity. Qed.

Example replace_keeps_slots :
  subst_slot a_Type 0 (a_App (a_Var 0) (a_Var 1)) = a_App a_Type (a_Var 1).
Proof. reflexivity. Qed.

Example dependent_identity :
  Typing nil nil (a_Lam Lin a_Type (a_Var 0)) (a_Pi Lin a_Type a_Type).
Proof.
  apply T_lam with (h := nil).
  - change (typing conversion (cons a_Type nil)
      (cons (Lin,a_Type) (scale Irr nil)) (a_Var 0) (ren S a_Type)).
    apply T_var, T_type.
  - apply T_type.
Qed.

(* Case applies its branches as terms; it does not itself bind their variables. *)
Example case_does_not_bind : forall q,
  open_body (a_Case q a_Type (a_Var 0) (a_Var 1) a_TyUnit) a_TmUnit =
  a_Case q a_Type a_TmUnit (a_Var 0) a_TyUnit.
Proof. reflexivity. Qed.

Example beta_accepts_an_external_variable :
  Step 1 (a_App (a_Lam Lin a_Type (a_Var 0)) (a_Var 0)) (a_Var 0).
Proof. apply S_Beta; simpl; auto with arith. Qed.

Example beta_does_not_accept_a_dangling_variable :
  forall a, ~ Step 0 (a_App (a_Lam Lin a_Type (a_Var 0)) (a_Var 0)) a.
Proof.
  intros a S; inversion S; subst; simpl in *.
  all: match goal with H : 0 < 0 |- _ => inversion H end.
Qed.
Print Assumptions beta_accepts_an_external_variable.
Print Assumptions beta_does_not_accept_a_dangling_variable.

Example right_case_applies_its_branch q :
  Step 1 (a_Case q (a_Inj2 a_TmUnit) a_Type (a_Var 0) a_TyUnit)
       (a_App (a_Var 0) a_TmUnit).
Proof. apply S_Case2Beta; cbn; auto with arith. Qed.
