Require Import Metalib.Metatheory.
Require Import uni.def_ott uni.algo_worklist.def_extra.

Example infer_poly_identity (binder:atom) :
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer
    (exp_tabs binder (exp_anno (exp_abs (exp_var_b 0)) (typ_arrow (typ_var_f binder) (typ_var_f binder))))
    (conts_sub typ_top))).
Proof.
  apply a_wl_red__inf_tabs with (L := {}). intros X HX.
  cbn [open_exp_wrt_typ open_typ_wrt_typ subst_typ_in_exp subst_typ_in_typ walk_typ walk_exp at_site_typ].
  destruct (eq_var binder binder); [|contradiction].
  apply a_wl_red__chk_absarrow with (L := {}). intros x Hx.
  apply a_wl_red__chk_sub.
  eapply a_wl_red__inf_var.
  - simpl; unfold binds; simpl; auto.
  - eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_tvar. do 2 apply a_wl_red__gc_var.
    eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_top, a_wl_red__empty.
Qed.

Example cannot_solve_from_younger_type X Y prefix suffix :
 ~ aworklist_subst
    (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
       Y abind_tvar_empty) X (typ_var_f Y) prefix suffix.
Proof. intro D; inversion D; subst; cbn in *; fsetdec. Qed.

Example allowed_when_younger_name_is_bound X Y : X <> Y ->
 aworklist_subst
   (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty) Y abind_tvar_empty)
   X (typ_all Y (typ_var_f Y)) aworklist_empty (aworklist_cons_var aworklist_empty Y abind_tvar_empty).
Proof. intros N. apply a_ws__tvar_stay; [constructor |congruence|cbn; fsetdec]. Qed.

Example pending_continuation_is_updated X :
 subst_typ_in_aworklist typ_unit X
    (aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) (typ_var_f X)) (conts_sub (typ_var_f X)))) =
    aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) typ_unit) (conts_sub typ_unit)).
Proof.
  cbn [subst_typ_in_aworklist subst_typ_in_abind subst_typ_in_work
       subst_typ_in_exp subst_typ_in_conts subst_typ_in_typ
       walk_work walk_exp walk_typ walk_conts at_site_typ].
  repeat match goal with |- context [if ?d then _ else _] => destruct d end;
    congruence.
Qed.

Example worklist_order_not_alpha X Y : X <> Y ->
 ~ alpha_aworklist
    (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty) Y abind_tvar_empty)
    (aworklist_cons_var (aworklist_cons_var aworklist_empty Y abind_tvar_empty) X abind_etvar_empty).
Proof. unfold alpha_aworklist; cbn. congruence. Qed.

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
 - cbn; fsetdec.
Qed.
