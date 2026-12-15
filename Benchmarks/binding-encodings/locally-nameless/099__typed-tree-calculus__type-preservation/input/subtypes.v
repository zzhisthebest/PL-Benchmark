Require Import String Arith Lia Bool List Nat.

Require Import terms types.

Open Scope string_scope.

Open Scope nat_scope.

Set Default Proof Using "Type".

Definition omega21_ty := program_type omega21.

Definition omega22_ty := program_type omega22.

Definition omega2_ty := (Fork (Stem omega21_ty) omega22_ty).

Definition eval_ty := All 0 (Funty (Var 0) (Asf (Var 0))).

Definition eager_ty := All 0 (All 1 (Funty (Funty (Var 1) (Var 0)) (Funty (Var 1) (Var 0)))).

Definition bfff_aug uty := Fork (Stem (Fork Leaf eval_ty)) (Asf uty).

Definition bffs_aug uty := Fork (Stem (Fork Leaf eager_ty)) (bfff_aug uty).

Inductive subtype : dtype -> dtype -> Prop :=

| sub_zero : forall ty, subtype ty ty
| sub_trans : forall ty1 ty2 ty3, subtype ty1 ty2 -> subtype ty2 ty3 -> subtype ty1 ty3

| sub_stem : forall uty1 uty2, subtype uty1 uty2 -> subtype (Stem uty1) (Stem uty2)
| sub_fork : forall uty1 uty2 vty1 vty2, subtype uty1 uty2 -> subtype vty1 vty2 ->
                                         subtype (Fork uty1 vty1) (Fork uty2 vty2)
| sub_asf : forall uty1 uty2, subtype uty1 uty2 -> subtype (Asf uty1) (Asf uty2)
| sub_funty : forall uty1 uty2 vty1 vty2, subtype uty2 uty1 -> subtype vty1 vty2 ->
                                          subtype (Funty uty1 vty1) (Funty uty2 vty2)
| sub_quant : forall x s t, subtype s t -> subtype (All x s) (All x t)
| sub_quant_stem : forall x s, subtype (All x (Stem s)) (Stem (All x s))
| sub_quant_fork : forall x s t, subtype (All x (Fork s t)) (Fork (All x s) (All x t))
| sub_quant_asf : forall x s, subtype (All x (Asf s)) (Asf (All x s))
| sub_dist : forall x s t, subtype (All x (Funty s t)) (Funty (All x s) (All x t))
| sub_inst : forall (body:syn (option nat)) u,
    subtype (Q body) (bind (fun y => match y with None => u | Some x => Var x end) body)
| sub_lift : forall x t, free x t = false -> subtype t (All x t)

| sub_leaf_fun:forall uty,  subtype Leaf (Funty uty (Stem uty))
| sub_stem_fun: forall uty vty, subtype (Stem uty) (Funty vty (Fork uty vty))

| sub_fork_leaf: forall uty vty, subtype (Fork Leaf uty) (Funty vty uty)
| sub_fork_stem: forall uty vty wty,
    subtype (Fork (Stem (Funty uty (Funty vty wty))) (Funty uty vty)) (Funty uty wty)
| sub_fork_fork_leaf: forall uty vty wty,
    subtype (Fork (Fork uty vty) wty) (Funty Leaf uty)
| sub_fork_fork_stem:
    forall uty vty1 vty2 wty,
      subtype (Fork (Fork uty (Funty vty1 vty2)) wty) (Funty (Stem vty1) vty2)
| sub_fork_fork_fork:
    forall uty vty wty1 wty2 wty3,
      subtype (Fork (Fork uty vty) (Funty wty1 (Funty wty2 wty3))) (Funty (Fork wty1 wty2) wty3)

| sub_recursion:
    forall xs uty vty, NoDup xs ->
      subtype omega2_ty
              (Funty
                 omega2_ty
                 (Funty
                    (Funty (bind_many xs (Funty uty vty)) (bind_many xs (Funty uty vty)))
                    (bind_many xs (Funty uty vty))))
| sub_tree : forall x a b ty uty,
    a <> x -> b <> x -> a <> b -> free a ty = false -> free b ty = false ->
    positive true x ty = true ->
    subtype (Fork (Fork (replace x Leaf ty)
                        (All b (Funty (Var b) (replace x (Stem (Var b)) ty))))
                  (All a (All b (Funty (Var a) (Funty (Var b)
                         (replace x (Fork (Var a) (Var b)) ty))))))
            (Funty uty (replace x uty ty))
| sub_to_asf: forall ty, subtype ty (Asf ty)
| sub_from_asf: forall uty vty, subtype (Asf (Funty uty vty)) (Funty uty vty)
| sub_bffs: forall uty vty, subtype (Fork (Stem (bffs_aug uty)) (Asf vty)) (Asf (Fork (Stem uty) vty))
| sub_bfff : forall uty vty wty, subtype (Fork (Fork uty (Asf vty)) (bfff_aug wty))
                                         (Asf (Fork (Fork uty vty) wty))
.
