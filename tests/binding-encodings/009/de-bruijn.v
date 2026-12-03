Require Import Rules.
Definition body := exp_abs (typ_var 0) exp_nat.

Example polymorphic_beta :
 step 0 (exp_tapp (exp_tabs typ_top body) typ_nat) (exp_abs typ_nat exp_nat).
Proof.
 change (step 0 (exp_tapp (exp_tabs typ_top body) typ_nat) (open_te body typ_nat)).
 apply step_tabs; [ | constructor].
 apply expr_tabs; [constructor |].
 unfold body. apply expr_abs with (L:={}); [apply type_var; constructor | intros; constructor].
Qed.
Print Assumptions polymorphic_beta.

Example nested_instantiation :
 open_te (exp_tabs (typ_var 0) (exp_abs (typ_arrow (typ_var 0) (typ_var 1)) exp_nat))
         (typ_var 3) =
 exp_tabs (typ_var 3) (exp_abs (typ_arrow (typ_var 0) (typ_var 4)) exp_nat).
Proof. reflexivity. Qed.

Example recursive_label_keeps_outer X :
 unfold_label (typ_arrow (typ_var 0) (typ_var 1)) X =
 typ_arrow (typ_label X (typ_arrow (typ_var 0) (typ_var 1))) (typ_var 1).
Proof. reflexivity. Qed.

Example environment_entry_shift X Y x :
 annotation_at ((Y, bind_sub typ_top)::(x,bind_typ (typ_var 0))::(X, bind_sub typ_top)::nil) x =
 Some (typ_var 1).
Proof.
 change (option_map (renameT S) (if x == x then Some (typ_var 0) else None) = Some (typ_var 1)).
 destruct (x == x); [reflexivity | contradiction].
Qed.

Example bound_chain (X Y:atom) (D:Y<>X) :
  sub ((Y, bind_sub (typ_var 0)) :: (X, bind_sub typ_nat) :: nil)
    (typ_var 0) typ_nat.
Proof.
  apply sa_trans_tvar with (U:=typ_var 1); [reflexivity|].
  apply sa_trans_tvar with (U:=typ_nat); [reflexivity|].
  apply sa_nat, wf_env_sub.
  - apply wf_env_sub; [constructor|constructor|fsetdec].
  - apply WF_var with (U:=typ_nat). reflexivity.
  - simpl_env; fsetdec.
Qed.
Print Assumptions bound_chain.
