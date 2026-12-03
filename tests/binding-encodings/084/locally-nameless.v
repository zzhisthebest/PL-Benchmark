Require Import Metalib.Metatheory.
Require Import uni.def_ott uni.algo_worklist.def_extra.

Example infer_poly_identity :
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer
    (exp_tabs (exp_anno (exp_abs (exp_var_b 0)) (typ_arrow (typ_var_b 0) (typ_var_b 0))))
    (conts_sub typ_top))).
Proof.
  apply a_wl_red__inf_tabs with (L := {}). intros X HX.
  apply a_wl_red__chk_absarrow with (L := {}). intros x Hx.
  apply a_wl_red__chk_sub.
  eapply a_wl_red__inf_var.
  - simpl; unfold binds; simpl; auto.
  - eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_tvar. do 2 apply a_wl_red__gc_var.
    eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_top, a_wl_red__empty.
Qed.

Example open_annotation :
  open_exp_wrt_typ
    (exp_tabs (exp_abs (exp_anno (exp_var_b 0)
      (typ_arrow (typ_var_b 1) (typ_var_b 0))))) typ_unit =
    exp_tabs (exp_abs (exp_anno (exp_var_b 0)
      (typ_arrow typ_unit (typ_var_b 0)))).
Proof. reflexivity. Qed.

(* Solving a metavariable changes the pending annotation and continuation,
   not the term variable of the same name or the identity of the worklist entry. *)
Example solve_pending : forall X,
  subst_typ_in_aworklist typ_unit X
    (aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) (typ_var_f X)) (conts_sub (typ_var_f X)))) =
    aworklist_cons_work (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      (work_infer (exp_anno (exp_var_f X) typ_unit) (conts_sub typ_unit)).
Proof. intro X; simpl; destruct (eq_var X X); congruence. Qed.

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
