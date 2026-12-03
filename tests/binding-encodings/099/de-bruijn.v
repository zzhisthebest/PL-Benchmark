From Stdlib Require Import Arith Bool Lia.
From Triage Require Import types subtypes.
Example capture : subst (Quant (Var 1)) (Var 7) = Quant (Var 8).
Proof. reflexivity. Qed.
Example negative : variant true 0 (Funty (Var 0) Leaf) = false.
Proof. reflexivity. Qed.
Example open_tree : let u := Var 57 in
 subtype (Fork (Fork (Fork (Var 42) Leaf)
                     (Quant (Funty (Var 0) (Fork (Var 43) (Stem (Var 0))))))
               (Quant (Quant (Funty (Var 1) (Funty (Var 0)
                      (Fork (Var 44) (Fork (Var 1) (Var 0))))))))
         (Funty u (Fork (Var 42) u)).
Proof. intro u. exact (sub_tree (Fork (Var 43) (Var 0)) u eq_refl). Qed.
Print Assumptions capture.
Print Assumptions open_tree.

Example variance_of_outer_variable_through_quantifier :
  variant true 0 (Quant (Funty (Funty (Var 1) Leaf) (Var 0))) = true /\
  variant true 0 (Quant (Funty (Var 1) (Var 0))) = false.
Proof.
 split; reflexivity.
Qed.
