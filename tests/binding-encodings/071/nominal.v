From oadt Require Import lang_oadt.base lang_oadt.closure lang_oadt.typing.
Require Import Task.
From Stdlib Require Import Strings.String.
Open Scope string_scope.
From oadt Require Import lang_oadt.typing.

Example typed_identity Σ :
  typing Σ ∅ (EAbs "x" false EUnitT (EFVar "x")) false
    (EPi "result" false EUnitT EUnitT).
Proof.
  apply TAbs with (L := ∅) (κ := KAny).
  - intros z _. change (typing Σ (<[z := (false,EUnitT)]> ∅) (EFVar z) false EUnitT).
    eapply TFVar; [rewrite lookup_insert; case_decide; congruence | apply KUnit].
  - apply KUnit.
Qed.
Definition branch (b : bool) :=
 ECase "x" "y" false (EInj false true (ESum false (EBool true) EUnitT) (EBoxedLit b))
    (EPair (EFVar "x") EUnitV) EUnitV.
Example take_branch Σ b :
 step Σ (branch b) (EPair (EBoxedLit b) EUnitV).
Proof. exact (SCase Σ "x" "y" true _ _ _ _ (WBoxedLit b)). Qed.
Example reachable_branch_not_stuck Σ b :
 rtc (step Σ) (branch b) (EPair (EBoxedLit b) EUnitV) /\ ~stuck Σ (branch b).
Proof. split.
 - econstructor 2; [apply take_branch | constructor].
 - intros [H _]. apply H. exists (EPair (EBoxedLit b) EUnitV). apply take_branch.
Qed.
Print Assumptions reachable_branch_not_stuck.

Example let_preserves_global_name Σ b :
  step Σ (ELet "x" (EBoxedLit b) (EPair (EFVar "x") (EGVar "x")))
     (EPair (EBoxedLit b) (EGVar "x")).
Proof.
 exact (SLet Σ "x" _ _ (WBoxedLit b)).
Qed.

Example nested_identity_does_not_return_unit Σ :
  step Σ
    (ELet "a" EUnitV (EAbs "" false (EBool false) (EFVar "")))
    (EAbs "aa" false (EBool false) (EFVar "aa")).
Proof. exact (SLet Σ "a" _ _ (WUnitV)). Qed.
Print Assumptions nested_identity_does_not_return_unit.
