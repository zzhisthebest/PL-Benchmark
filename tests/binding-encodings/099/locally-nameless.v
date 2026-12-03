From Stdlib Require Import Arith Bool Lia.
From Triage Require Import types subtypes.
Example capture : free 7 (replace 0 (Var 7) (All 7 (Var 0))) = true.
Proof. reflexivity. Qed.
Example shadowing : free 7 (replace 0 (Var 7) (All 0 (Var 0))) = false.
Proof. reflexivity. Qed.
Example negative : positive true 0 (Funty (Var 0) Leaf) = false.
Proof. reflexivity. Qed.
Example open_tree u :
 subtype (Fork (Fork (Fork (Var 42) Leaf)
                     (All 2 (Funty (Var 2) (Fork (Var 42) (Stem (Var 2))))))
               (All 1 (All 2 (Funty (Var 1) (Funty (Var 2)
                      (Fork (Var 42) (Fork (Var 1) (Var 2))))))))
         (Funty u (Fork (Var 42) u)).
Proof. exact (sub_tree 0 1 2 (Fork (Var 42) (Var 0)) u ltac:(discriminate)
                       ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl eq_refl). Qed.
Print Assumptions capture.
Print Assumptions open_tree.

Example variance_of_outer_variable_through_quantifier :
  positive true 0 (All 1 (Funty (Funty (Var 0) Leaf) (Var 1))) = true /\
  positive true 0 (All 1 (Funty (Var 0) (Var 1))) = false.
Proof.
 split; reflexivity.
Qed.
