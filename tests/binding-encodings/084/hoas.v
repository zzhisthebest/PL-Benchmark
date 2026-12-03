Require Import Metalib.Metatheory.
Require Import uni.def_ott uni.algo_worklist.def_extra.

Definition id_exp := bind_e (fun _ => exp_abs (exp_var_b 0)).
Definition id_ty := bind_t (fun A => typ_arrow A A).
Lemma id_exp_runs U : run_e id_exp U = exp_abs (exp_var_b 0).
Proof.
  unfold id_exp. apply (run_bind_e (fun _ => exp_abs (exp_var_b 0))).
  apply (body_exp_abs (fun _ => exp_var_b 0)), body_exp_var_b.
Qed.
Lemma id_ty_runs U : run_t id_ty U = typ_arrow U U.
Proof.
  unfold id_ty. apply (run_bind_t (fun A => typ_arrow A A)).
  apply (body_typ_arrow (fun A => A) (fun A => A)); apply body_t_id.
Qed.

Example infer_poly_identity :
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer
    (exp_tabs (annotated_body id_exp id_ty)) (conts_sub typ_top))).
Proof.
  apply a_wl_red__inf_tabs with (L := {}). intros X HX.
  unfold open_exp_wrt_typ,open_typ_wrt_typ. rewrite id_exp_runs, id_ty_runs.
  apply a_wl_red__chk_absarrow with (L := {}). intros x Hx.
  unfold open_exp_wrt_exp. rewrite ee_exp_var_b. cbn.
  apply a_wl_red__chk_sub. eapply a_wl_red__inf_var.
  - simpl; unfold binds; simpl; auto.
  - eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_tvar. do 2 apply a_wl_red__gc_var.
    eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_top, a_wl_red__empty.
Qed.

Example shared_binder U :
  run_e (annotated_body
    (bind_e (fun A => exp_tapp exp_unit A)) id_ty) U =
  exp_anno (exp_tapp exp_unit U) (typ_arrow U U).
Proof.
  rewrite annotated_apply, id_ty_runs.
  rewrite (run_bind_e (fun A => exp_tapp exp_unit A)); [reflexivity|].
  apply (body_exp_tapp (fun _ => exp_unit) (fun A => A)); [apply body_exp_unit|apply body_t_id].
Qed.

Example cannot_solve_from_younger_type X Y prefix suffix :
 ~ aworklist_subst
    (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
       Y abind_tvar_empty) X (typ_var_f Y) prefix suffix.
Proof.
  intro D; inversion D; subst. unfold ftvar_in_typ in *.
  rewrite (names_view_t (typ_var_f Y)),view_typ_var_f in *; fsetdec.
Qed.

Example allowed_when_younger_name_is_bound X Y : X <> Y ->
 aworklist_subst
   (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty) Y abind_tvar_empty)
   X (typ_all (bind_t (fun A=>A))) aworklist_empty (aworklist_cons_var aworklist_empty Y abind_tvar_empty).
Proof.
  intros N. apply a_ws__tvar_stay; [constructor|congruence|].
  unfold ftvar_in_typ. rewrite names_view_t,view_typ_all, <- open_names_t.
  rewrite (run_bind_t (fun A=>A) body_t_id), (names_view_t typ_unit),view_typ_unit. fsetdec.
Qed.

Example pending_continuation_is_updated X :
 subst_typ_in_aworklist typ_unit X
    (aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) (typ_var_f X)) (conts_sub (typ_var_f X)))) =
    aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) typ_unit) (conts_sub typ_unit)).
Proof.
  cbn [subst_typ_in_aworklist subst_typ_in_abind subst_typ_in_work subst_typ_in_conts].
  rewrite replace_exp_anno, replace_exp_var_f, !replace_typ_var_f.
  destruct (eq_var X X); congruence.
Qed.
Print Assumptions infer_poly_identity.
Print Assumptions shared_binder.
Print Assumptions cannot_solve_from_younger_type.
Print Assumptions allowed_when_younger_name_is_bound.
Print Assumptions pending_continuation_is_updated.

Example instantiation_under_term_open x U :
  run_e (term_under 0 (exp_var_f x) (bind_e (fun A => exp_anno (exp_var_b 0) A))) U
  = exp_anno (exp_var_f x) U.
Proof.
  rewrite run_term_under.
  - rewrite (run_bind_e (fun A => exp_anno (exp_var_b 0) A)).
    + rewrite ee_exp_anno, ee_exp_var_b; reflexivity.
    + apply (body_exp_anno (fun _ => exp_var_b 0) (fun A => A)); [apply body_const_e|apply body_t_id].
  - rewrite scoped_view_e,view_exp_var_f; exact I.
Qed.

Example argument_shape_branch_not_a_binder :
  ~ Body_t (fun u => match view_typ u with s_typ_unit => typ_top | _ => typ_bot end).
Proof.
  intro H. destruct (uniform_t _ H) as [K|K].
  - specialize (K typ_unit). rewrite view_typ_unit in K.
    apply (f_equal view_typ) in K. rewrite view_typ_top,view_typ_unit in K. discriminate.
  - specialize (K typ_unit typ_top).
    repeat first [rewrite view_typ_unit in K | rewrite view_typ_top in K | rewrite view_typ_bot in K].
    discriminate.
Qed.
Print Assumptions instantiation_under_term_open.
Print Assumptions argument_shape_branch_not_a_binder.

Example dependency_moves_younger_unknown_before_a_solution X Y : X <> Y ->
 aworklist_subst
   (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      Y abind_etvar_empty)
   X (typ_var_f Y)
   (aworklist_cons_var aworklist_empty Y abind_etvar_empty) aworklist_empty.
Proof.
 intro H.
 apply (a_ws__etvar_move aworklist_empty aworklist_empty).
 - constructor.
 - congruence.
 - unfold ftvar_in_typ. rewrite names_view_t,view_typ_var_f. fsetdec.
Qed.
