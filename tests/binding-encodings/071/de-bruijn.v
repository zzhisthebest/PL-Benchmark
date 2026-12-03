From oadt Require Import lang_oadt.base lang_oadt.syntax lang_oadt.semantics.
From oadt Require Import lang_oadt.typing.
Require Import Task.

Definition branch (b : bool) :=
 ECase false (EInj false true (ESum false (EBool true) EUnitT) (EBoxedLit b))
    (EPair (EBVar 0) EUnitV) EUnitV.
Example take_branch Σ b :
 step Σ (branch b) (EPair (EBoxedLit b) EUnitV).
Proof. unfold branch.
 exact (SCase Σ true (ESum false (EBool true) EUnitT) (EBoxedLit b)
    (EPair (EBVar 0) EUnitV) EUnitV (WBoxedLit b)).
Qed.
Example dependent_scope (X:atom) :
 open (EBVar 3) (EPi false (EBVar 0) (EPair (EBVar 1) (EGVar X))) =
 EPi false (EBVar 3) (EPair (EBVar 4) (EGVar X)).
Proof. reflexivity. Qed.

Example reachable_branch_not_stuck Σ b :
 rtc (step Σ) (branch b) (EPair (EBoxedLit b) EUnitV) /\ ~stuck Σ (branch b).
Proof. split.
 - econstructor 2; [apply take_branch | constructor].
 - intros [H _]. apply H. exists (EPair (EBoxedLit b) EUnitV). apply take_branch.
Qed.
Print Assumptions reachable_branch_not_stuck.

Example motive_distinguishes_payload_from_outer :
 case_motive true (EBVar 0) EUnitT (EPair (EBVar 1) (EBVar 0)) =
 EPair (EBVar 1) (EInj false true (ESum false (EBVar 1) EUnitT) (EBVar 0)).
Proof. reflexivity. Qed.

Example identity_typed Σ :
 typing Σ nil (EAbs false EUnitT (EBVar 0)) false (EPi false EUnitT EUnitT).
Proof.
 eapply TAbs; [eapply TVar; [reflexivity | apply KUnit] | apply KUnit].
Qed.
Print Assumptions identity_typed.

Example let_preserves_global_name Σ (x:atom) b :
  step Σ (ELet (EBoxedLit b) (EPair (EBVar 0) (EGVar x)))
     (EPair (EBoxedLit b) (EGVar x)).
Proof.
 exact (SLet Σ _ _ (WBoxedLit b)).
Qed.
