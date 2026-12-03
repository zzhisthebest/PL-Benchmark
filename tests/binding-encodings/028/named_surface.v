Require Import NamedSurface.
From Stdlib Require Import List.
Import ListNotations.

Example shadowing : lookup_name 8 [(8,2);(8,1)] = Some 2.
Proof. reflexivity. Qed.
Example weakening_exposes_outer : lookup_name 8 (tl [(8,2);(8,1)]) = Some 1.
Proof. reflexivity. Qed.
Example composed_subject :
  subject_scope [8;7] (compose (extend identity 3 (var 7)) weaken) = [3;7].
Proof. reflexivity. Qed.
Example image_outside_new_binder :
  ~ scoped [] (explicit (var 4) (extend identity 4 (var 4))).
Proof. simpl; tauto. Qed.
Example natrec_two_distinct_step_binders :
  scoped [] (natrec 1 (var 1) zero 2 3 (NamedSurface.app (var 2) (var 3)) zero).
Proof. simpl; intuition congruence. Qed.
Example equality_motive_has_three_binders :
  scoped [] (eqrec nat_type 2 3 4 (eq_ty (var 4) (var 2) (var 3))
    5 (var 5) zero zero (refl_tm nat_type zero)).
Proof. simpl; intuition congruence. Qed.
Example equality_branch_does_not_see_motive_names :
  ~ scoped [] (eqrec nat_type 2 3 4 (var 4) 5 (var 2) zero zero zero).
Proof. simpl; intuition congruence. Qed.
