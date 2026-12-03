From logrel_ifc.lambda_sec Require Import typing.

(* The source of both executions is the same HOAS program, not two
   independently chosen functions on the secrets. *)
Definition ignores_parameter (outer:expr) :=
  bind (fun env _ => subst_expr env outer).
Definition program := bind (fun _ secret => App (Lam (ignores_parameter secret)) Unit).
Lemma constant_bool b : apply_body program (Bool b) = App (Lam (ignores_parameter (Bool b))) Unit.
Proof.
  unfold apply_body,program. rewrite run_bind_as_subst,subst_App,subst_Lam,subst_Unit.
  f_equal; f_equal; apply inspect_injective. unfold ignores_parameter.
  rewrite inspect_under, !inspect_bind, subst_Var, subst_Var, subst_Bool.
  change (shift (Bool b) = Bool b). rewrite shift_as_subst,subst_Bool; reflexivity.
Qed.
Example run_input (b:bool) :
  pstep (apply_body program (Bool b), ∅) (Bool b, ∅).
Proof.
  rewrite constant_bool. eapply Ectx_step with (K:=[]) (e1':=App (Lam (ignores_parameter (Bool b))) Unit)
    (e2':=Bool b); [reflexivity | reflexivity |].
  assert (V : to_val Unit = Some UnitV) by (rewrite value_view,view_Unit; reflexivity).
  pose proof (BetaS (ignores_parameter (Bool b)) Unit UnitV ∅ V) as Step.
  unfold apply_body,ignores_parameter at 2 in Step.
  rewrite run_bind_as_subst,!subst_Bool in Step. exact Step.
Qed.

Definition case_program := bind (fun _ secret =>
  Case secret (bind (fun env arm => Pair arm (subst_expr env secret)))
              (bind (fun _ arm => arm))).
Example branch_scope x :
  apply_body case_program (Var x) =
  Case (Var x) (bind (fun env arm => Pair arm (env x))) (bind (fun _ arm=>arm)).
Proof.
  unfold apply_body,case_program. rewrite run_bind_as_subst,subst_Case,subst_Var. cbn.
  f_equal; apply inspect_injective; rewrite inspect_under, !inspect_bind.
  - rewrite subst_Var,subst_Pair,!subst_Var. cbn.
    change (Pair (Var 0) (shift (Var x))=Pair (Var 0) (Var (S x))).
    rewrite shift_as_subst,subst_Var; reflexivity.
  - rewrite subst_Var; reflexivity.
Qed.
Example type_binder_is_not_term_binder :
  apply_body (bind (fun _ secret => TLam secret)) (Bool true) = TLam (Bool true).
Proof. unfold apply_body. rewrite run_bind_as_subst,subst_TLam,subst_Var; reflexivity. Qed.
Print Assumptions run_input.
Print Assumptions branch_scope.
Print Assumptions type_binder_is_not_term_binder.

Section WithLabels.
Context `{SecurityLattice label}.
Example identity_under_arrow pc effect ty :
  [] # pc ⊢ₜ Lam (bind (fun _ arg => arg)) : (TArrow effect ty ty) @ ⊥ₛ.
Proof. apply Lam_typed. rewrite inspect_bind. apply Var_typed; reflexivity. Qed.
End WithLabels.

Definition shape_branch (_:var->expr) (u:expr) :=
  match view u with sUnit => Bool true | _ => Unit end.
Example cannot_branch_on_argument_syntax : ~ Body shape_branch.
Proof.
  intros [b E]. destruct (uniform_argument b) as [K|K].
  - specialize (K Unit). unfold apply_body in K. rewrite <- E in K.
    unfold shape_branch in K. rewrite view_Unit in K. apply (f_equal view) in K.
    rewrite view_Bool,view_Unit in K. discriminate.
  - specialize (K Unit (Bool false)). unfold apply_body in K. rewrite <- !E in K.
    unfold shape_branch in K. repeat first [rewrite view_Unit in K | rewrite view_Bool in K].
    discriminate.
Qed.
Print Assumptions identity_under_arrow.
Print Assumptions cannot_branch_on_argument_syntax.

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
    apply (SeqBetaS Unit (Bool true) UnitV ∅). rewrite value_view, view_Unit; reflexivity.
  - eapply Ectx_step with (K := []); [reflexivity | reflexivity | apply IfTrueS].
Qed.
Print Assumptions conditional_keeps_free_arm.

Example unpack_keeps_the_external_variable :
  let b := bind (fun env payload => Pair payload (env 0)) in
  head_step (Unpack (Pack (Bool true)) b) ∅ []
            (Pair (Bool true) (Var 0)) ∅ [].
Proof.
  cbv zeta.
  assert (V : to_val (Bool true) = Some (BoolV true)).
  { rewrite value_view, view_Bool; reflexivity. }
  pose proof (UnpackPackS (Bool true)
    (bind (fun env payload => Pair payload (env 0))) (BoolV true) ∅ V) as H.
  unfold apply_body in H. rewrite run_bind_as_subst, subst_Pair, !subst_Var in H.
  exact H.
Qed.
Print Assumptions unpack_keeps_the_external_variable.
