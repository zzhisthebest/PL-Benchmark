Require Import Rules.
Definition body := exp_abs (typ_bvar 0) exp_nat.

Example polymorphic_beta :
 step (exp_tapp (exp_tabs typ_top body) typ_nat) (exp_abs typ_nat exp_nat).
Proof.
 change (step (exp_tapp (exp_tabs typ_top body) typ_nat) (open_te body typ_nat)).
 apply step_tabs; [ | constructor].
 apply expr_tabs with (L:={}); [constructor |].
 intros X _. simpl. unfold body, open_te; simpl.
 apply expr_abs with (L:={}); [constructor | intros; constructor].
Qed.
Print Assumptions polymorphic_beta.

Example nested_instantiation (X:atom) :
 open_te (exp_tabs (typ_bvar 0) (exp_abs (typ_arrow (typ_bvar 0) (typ_bvar 1)) exp_nat))
         (typ_fvar X) =
 exp_tabs (typ_fvar X) (exp_abs (typ_arrow (typ_bvar 0) (typ_fvar X)) exp_nat).
Proof. reflexivity. Qed.

(* The younger variable's bound points to the older variable, not to itself. *)
Example bound_chain (X Y:atom) (D:Y<>X) :
  sub ((Y, bind_sub (typ_fvar X)) :: (X, bind_sub typ_nat) :: nil)
    (typ_fvar Y) typ_nat.
Proof.
  apply sa_trans_tvar with (U:=typ_fvar X); [unfold binds; simpl; auto|].
  apply sa_trans_tvar with (U:=typ_nat); [unfold binds; simpl; auto|].
  apply sa_nat, wf_env_sub.
  - apply wf_env_sub; [constructor|constructor|fsetdec].
  - apply WF_var with (U:=typ_nat). unfold binds; simpl; auto.
  - simpl_env; fsetdec.
Qed.
Print Assumptions bound_chain.
