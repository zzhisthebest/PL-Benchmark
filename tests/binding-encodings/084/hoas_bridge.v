Require Import uni.Binding.

(* Raw and public sorts have the same inhabitants, including dangling type slots.
   The public interface exports higher-order instantiation, not a raw body cast. *)
Example all_type_bodies (b : Syntax.R.typ) : bind_t (run_t b) = b.
Proof. apply bind_run_t. Qed.
Example all_expr_bodies (b : Syntax.R.exp) : bind_e (run_e b) = b.
Proof. apply bind_run_e. Qed.

Example type_application_agrees b u :
 open_typ_wrt_typ b u = Syntax.R.open_typ_wrt_typ b u.
Proof. reflexivity. Qed.
Example expr_instantiation_agrees b u :
 open_exp_wrt_typ b u = Syntax.R.open_exp_wrt_typ b u.
Proof. reflexivity. Qed.
Example term_application_agrees b u :
 open_exp_wrt_exp b u = Syntax.R.open_exp_wrt_exp b u.
Proof. reflexivity. Qed.
Example names_agree a : ftvar_in_typ a = Syntax.R.ftvar_in_typ a.
Proof. reflexivity. Qed.
Example type_subst_agrees u x a :
 subst_typ_in_typ u x a = Syntax.R.subst_typ_in_typ u x a.
Proof. reflexivity. Qed.
Example exp_subst_agrees u x e :
 subst_typ_in_exp u x e = Syntax.R.subst_typ_in_exp u x e.
Proof. reflexivity. Qed.

Example annotation_agrees e a : annotated_body e a = Syntax.R.exp_anno e a.
Proof.
  unfold annotated_body. rewrite <- (bind_run_e (Syntax.R.exp_anno e a)).
  apply bind_e_ext; reflexivity.
Qed.

Example nested_outer_slot u :
 run_t (bind_t (run_t (Syntax.R.typ_all (Syntax.R.typ_arrow (Syntax.R.typ_var_b 1)
                                                          (Syntax.R.typ_var_b 2))))) u =
 Syntax.R.typ_all (Syntax.R.typ_arrow u (Syntax.R.typ_var_b 1)).
Proof. rewrite bind_run_t. reflexivity. Qed.
Print Assumptions all_type_bodies.
Print Assumptions all_expr_bodies.
Print Assumptions annotation_agrees.
Print Assumptions nested_outer_slot.
