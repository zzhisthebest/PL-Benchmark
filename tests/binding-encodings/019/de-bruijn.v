From Qual Require Import DBTyping.
From Stdlib Require Import List.
Import ListNotations.
Open Scope grade_scope.

(* One free root in the term, with no typing assumption on it. *)
Example pair_steps : forall p,
  let branch := a_Abs q_Bot a_TyUnit (a_Var 1) in
  let argument := a_Inj1 a_TmUnit in
  let mid := a_App (a_Abs q_Bot a_TyUnit (a_Var 1)) q_Bot argument in
  Step 1 (a_LetPair p (a_WPair (a_Var 0) p argument) branch) mid /\
  Step 1 mid (a_Var 0).
Proof.
  intros. split; [apply S_LetPairBeta|apply S_Beta]; cbn; intuition auto.
Qed.

Example dependent_instantiation p :
  open_tm_wrt_tm (a_Pi p (a_Var 0) (a_App (a_Var 1) p (a_Var 0))) (a_Var 5) =
  a_Pi p (a_Var 5) (a_App (a_Var 6) p (a_Var 0)).
Proof. reflexivity. Qed.

Example dangling_is_not_open : ~ lc_at 1 (a_Var 1).
Proof. cbn. exact (PeanoNat.Nat.lt_irrefl 1). Qed.

Example unassigned_but_in_scope external phi psi :
  ~ (psi <= phi) -> CGrade (S external) [] phi psi (a_Var external).
Proof. intro N. apply CG_Nleq; [apply PeanoNat.Nat.lt_succ_diag_r|assumption]. Qed.

Example dependent_lookup_nonempty p :
  p <= p -> p <= q_C ->
  Typing 0 [(p,a_Var 0);(p,a_TyUnit)] p (a_Var 0) (a_Var 1).
Proof. intros. eapply T_Var; [eassumption|reflexivity|assumption]. Qed.

Example motive_under_two_slots p :
  pair_motive p (a_App (a_Var 0) p (a_Var 1)) =
    a_App (a_WPair (a_Var 1) p (a_Var 0)) p (a_Var 2).
Proof. reflexivity. Qed.

Example case_does_not_bind (p:grade) :
  Step 2 (a_Case p (a_Inj1 (a_Var 1)) (a_Var 0) a_TmUnit)
         (a_App (a_Var 0) p (a_Var 1)).
Proof. apply S_Case1Beta; cbn; auto with arith. Qed.
Print Assumptions case_does_not_bind.

(* At the type level, the new variable is the payload, not the already
   tagged scrutinee. The surrounding free variable is unchanged. *)
Example case_motive_only_tags_payload (p:grade) :
  branch_motive a_Inj1 (a_App (a_Var 0) p (a_Var 1)) =
  a_App (a_Inj1 (a_Var 0)) p (a_Var 1).
Proof. reflexivity. Qed.
