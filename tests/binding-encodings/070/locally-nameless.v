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
 open (EFVar X) (EPi false (EBVar 0) (EPair (EBVar 1) (EGVar X))) =
 EPi false (EFVar X) (EPair (EFVar X) (EGVar X)).
Proof. reflexivity. Qed.

Example secret_inputs_same_length Σ b c :
 nsteps (step Σ) 1 (branch b) (EPair (EBoxedLit b) EUnitV) /\
 nsteps (step Σ) 1 (branch c) (EPair (EBoxedLit c) EUnitV) /\
 indistinguishable (EPair (EBoxedLit b) EUnitV) (EPair (EBoxedLit c) EUnitV).
Proof. split; [econstructor; [apply take_branch | constructor]|].
 split; [econstructor; [apply take_branch | constructor]|].
 apply IPair; [apply IBoxedLit | apply IUnitV].
Qed.
Print Assumptions secret_inputs_same_length.

Example boxed_injection_hides_tag_and_payload :
  indistinguishable (EBoxedInj true EUnitT EUnitV)
    (EBoxedInj false EUnitT (EBoxedLit true)).
Proof. apply IBoxedInj. Qed.

Example boxed_injection_does_not_hide_type :
  ~ indistinguishable (EBoxedInj true EUnitT EUnitV)
    (EBoxedInj false (EBool true) (EBoxedLit true)).
Proof. intro H; inversion H. Qed.
