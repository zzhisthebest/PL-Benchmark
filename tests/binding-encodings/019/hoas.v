Require Import Metalib.Metatheory.
Require Import Qual.typing.

(* A case arm is already a function, not a binder. The step selects it
   and applies it to the payload, preserving both free names. *)
Example case_does_not_bind (p:grade) (x y:tmvar) :
  Step (a_Case p (a_Inj1 (a_Var_f x)) (a_Var_f y) a_TmUnit)
       (a_App (a_Var_f y) p (a_Var_f x)).
Proof. apply S_Case1Beta; constructor. Qed.
Print Assumptions case_does_not_bind.

Fail Check Syntax.raw.
Fail Check Syntax.opening.

(* The pair's first component becomes the function annotation. The second
   component stays outside the lambda until the following beta step. *)
Definition branch := fun first => a_Abs q_Bot first (fun second : tm => second).
Example branch_valid : Body branch.
Proof. apply context_Abs_left; apply body_id. Qed.

Example weak_pair_two_steps :
  let first := a_TyUnit in let second := a_TmUnit in
  let start := a_LetPair q_Bot (a_WPair first q_Bot second) branch in
  let mid := a_App (a_Abs q_Bot first (fun s:tm=>s)) q_Bot second in
  Step start mid /\ Step mid second.
Proof.
  cbv zeta; split.
  - apply (S_LetPairBeta q_Bot a_TyUnit a_TmUnit branch).
    + exact branch_valid.
    + apply lc_a_LetPair; [exact branch_valid|repeat constructor|].
      intro x; unfold branch. apply lc_a_Abs; [apply body_id|constructor|intro; constructor].
    + constructor.
    + constructor.
  - apply (S_Beta q_Bot a_TyUnit (fun s:tm=>s) a_TmUnit).
    + apply body_id.
    + constructor.
    + apply lc_a_Abs; [apply body_id|constructor|intro; constructor].
    + constructor.
Qed.

Example dependent_domain (p:grade) (x:atom) :
  let f := fun u => a_App (a_Var_f x) p u in
  exists g, view (a_Pi p (a_Var_f x) f)=v_Pi p (a_Var_f x) g /\
    g a_TmUnit = a_App (a_Var_f x) p a_TmUnit.
Proof.
  cbv zeta. destruct (view_Pi p (a_Var_f x) (fun u=>a_App (a_Var_f x) p u)) as [g [V G]].
  - apply context_App; [apply body_const|apply body_id].
  - exists g; split; [exact V|apply G].
Qed.

(* The extra meta-language functions are not object-language syntax. *)
Definition peek (t:tm) := match view t with v_TmUnit => a_TyUnit | _ => a_TmUnit end.
Example rejects_peek : ~ Body peek.
Proof.
 intro H; destruct (body_head peek H) as [Id|Fixed].
 - specialize (Id a_TmUnit); unfold peek in Id; rewrite view_TmUnit in Id.
   apply (f_equal view) in Id; rewrite view_TyUnit,view_TmUnit in Id; discriminate.
 - specialize (Fixed a_TmUnit a_TyUnit); unfold peek in Fixed.
   rewrite view_TmUnit,view_TyUnit in Fixed; cbn in Fixed;
    try rewrite view_TyUnit in Fixed; try rewrite view_TmUnit in Fixed; discriminate.
Qed.
