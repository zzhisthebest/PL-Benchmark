Require Import Rules.

Definition poly_body := bind_e (fun A => exp_abs A exp_nat).
Lemma poly_apply : forall A, run_e poly_body A = exp_abs A exp_nat.
Proof. intro A; apply run_bind_e. apply body_exp_abs; [apply body_t_id | apply body_exp_nat]. Qed.

Example polymorphic_beta :
 step (exp_tapp (exp_tabs typ_top poly_body) typ_nat) (exp_abs typ_nat exp_nat).
Proof.
 rewrite <- poly_apply. apply step_tabs; [|constructor].
 apply expr_tabs with (L:={}); [constructor|]. intros X _. rewrite poly_apply.
 apply expr_abs with (L:={}); [constructor|intros; unfold open_ee; rewrite ee_exp_nat; constructor].
Qed.

Definition recursive_hole := bind_t (fun t=>t).
Lemma recursive_apply : forall t,run_t recursive_hole t=t.
Proof. apply run_bind_t, body_t_id. Qed.
Example recursive_comparison :
 sub nil (typ_mu recursive_hole) (typ_mu recursive_hole).
Proof.
 apply sa_rec with (L:={}); intros X H; repeat rewrite recursive_apply.
 - apply WF_var with (U:=typ_top); unfold binds; simpl; auto.
 - apply WF_var with (U:=typ_top); unfold binds; simpl; auto.
 - apply sa_label, sa_fvar.
   + apply wf_env_sub; [constructor|constructor|cbn; fsetdec].
   + apply WF_var with (U:=typ_top); unfold binds; simpl; auto.
Qed.

Example label_is_not_a_variable (x:atom) :
 run_t (bind_t (fun u=>typ_label x u)) (typ_fvar x)=typ_label x (typ_fvar x).
Proof. apply run_bind_t. apply body_typ_label, body_t_id. Qed.

Definition inspecting (t:typ) : typ :=
 match view_typ t with s_typ_top=>typ_nat | _=>typ_top end.
Example no_exotic_type_body : ~ Body_t inspecting.
Proof.
 intro H; destruct (uniform_t _ H) as [I|K].
 - specialize (I typ_top); unfold inspecting in I; rewrite view_typ_top in I.
   apply (f_equal view_typ) in I; rewrite view_typ_nat,view_typ_top in I; discriminate.
 - specialize (K typ_top typ_nat); unfold inspecting in K;
   repeat first [rewrite view_typ_top in K | rewrite view_typ_nat in K]; discriminate.
Qed.
Print Assumptions polymorphic_beta.
Print Assumptions recursive_comparison.
Print Assumptions no_exotic_type_body.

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
