Require Import NamedAlpha.
From Stdlib Require Import List.
Import ListNotations.

Example weakened_outer_names :
  alpha [] (fn nat_type 1 (fn nat_type 1 (explicit (var 1) weaken)))
           (fn nat_type 4 (fn nat_type 5 (explicit (var 4) weaken))).
Proof. simpl; tauto. Qed.
Example shadowing_is_not_alpha :
  ~ alpha [] (fn nat_type 1 (fn nat_type 1 (var 1)))
             (fn nat_type 4 (fn nat_type 5 (var 4))).
Proof. simpl; intuition discriminate. Qed.
Example extension_names_bind_subject_only :
  alpha [] (explicit (var 1) (extend identity 1 (var 7)))
           (explicit (var 2) (extend identity 2 (var 7))).
Proof. simpl; tauto. Qed.
Example renamed_image_is_not_alpha :
  ~ alpha [] (explicit (var 1) (extend identity 1 (var 1)))
             (explicit (var 2) (extend identity 2 (var 2))).
Proof. simpl; intuition discriminate. Qed.
