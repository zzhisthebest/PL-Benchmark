Require Import DBAlgorithm.
Require Import Metalib.Metatheory.

Example infer_poly_identity :
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer
    (exp_tabs (exp_anno (exp_abs (exp_var_b 0)) (typ_arrow (typ_index 0) (typ_index 0))))
    (conts_sub typ_top))).
Proof.
  apply a_wl_red__inf_tabs with (L := {}). intros X HX.
  apply a_wl_red__chk_absarrow with (L := {}). intros x Hx.
  apply a_wl_red__chk_sub.
  eapply a_wl_red__inf_var.
  - cbn; left; split; reflexivity.
  - eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_index; [simpl; auto |]. do 2 apply a_wl_red__gc_var.
    eapply a_wl_red__applys; [constructor |].
    apply a_wl_red__sub_top, a_wl_red__empty.
Qed.

Example infer_identity_instance :
  d_inftapp nil (typ_all (typ_arrow (typ_index 0) (typ_index 0))) typ_unit
    (typ_arrow typ_unit typ_unit).
Proof.
  apply d_inftapp__all.
  - constructor.
  - apply wf_all with (L := {}).
    + apply si_left; [simpl; auto | constructor].
    + intros. apply wf_arrow; apply wf_var with (b := abind_tvar_empty); reflexivity.
  - constructor.
Qed.

Example union_needs_both_occurrences : ~ strong_in 1 0 (typ_union (typ_index 0) typ_unit).
Proof. intro H; inversion H; subst. match goal with H : strong_in _ _ typ_unit |- _ => inversion H end. Qed.

Example open_annotation :
  inst_exp (plug typ_unit) typ_unknown
    (exp_tabs (exp_abs (exp_anno (exp_var_b 0)
      (typ_arrow (typ_index 1) (typ_index 0))))) =
    exp_tabs (exp_abs (exp_anno (exp_var_b 0) (typ_arrow typ_unit (typ_index 0)))).
Proof. reflexivity. Qed.

Example solve_under_two_binders : forall X,
  inst_exp typ_index (solve_slot X (typ_index 0))
    (exp_tabs (exp_anno (exp_var_f X) (typ_all (typ_arrow (typ_unknown X) (typ_index 0))))) =
    exp_tabs (exp_anno (exp_var_f X) (typ_all (typ_arrow (typ_index 2) (typ_index 0)))).
Proof.
  intro X. cbn [inst_exp inst]. unfold under_meta, solve_slot.
  destruct (eq_var X X); [reflexivity | contradiction].
Qed.

Example solve_after_rigid : forall X Y,
  X <> Y ->
  aworklist_subst
    (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
       Y abind_tvar_empty) X (typ_index 1)
    aworklist_empty (aworklist_cons_var aworklist_empty Y abind_tvar_empty).
Proof. intros. apply a_ws__tvar_stay; [constructor | congruence | reflexivity]. Qed.

Example cannot_solve_from_younger_type : forall X Y prefix suffix,
  ~ aworklist_subst
    (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
       Y abind_tvar_empty) X (typ_index 0) prefix suffix.
Proof. intros X Y p s H. inversion H; discriminate. Qed.

Example reattach_at_two_depths : forall X Y Z,
  let prefix := aworklist_cons_var aworklist_empty Z abind_tvar_empty in
  let job := work_infer (exp_var_f X) (conts_sub (typ_unknown X)) in
  let suffix := aworklist_cons_work
    (aworklist_cons_var (aworklist_cons_work aworklist_empty job) Y abind_tvar_empty) job in
  resume_solution X (typ_index 1) prefix suffix =
    aworklist_cons_work
      (aworklist_cons_var
        (aworklist_cons_work prefix (work_infer (exp_var_f X) (conts_sub (typ_index 0))))
        Y abind_tvar_empty)
      (work_infer (exp_var_f X) (conts_sub (typ_index 1))).
Proof.
  intros X Y Z. cbv beta zeta iota delta [resume_solution subst_typ_in_aworklist
    subst_typ_in_work subst_typ_in_conts subst_typ_in_typ subst_typ_in_exp inst_exp
    inst solve_slot width lexical_width awl_app rename subst_typ_in_abind Nat.sub Nat.add].
  repeat match goal with |- context [if ?d then _ else _] => destruct d end;
    first [reflexivity | contradiction].
Qed.

Example dependency_moves_younger_unknown_before_a_solution X Y : X <> Y ->
 aworklist_subst
   (aworklist_cons_var (aworklist_cons_var aworklist_empty X abind_etvar_empty)
      Y abind_etvar_empty)
   X (typ_unknown Y)
   (aworklist_cons_var aworklist_empty Y abind_etvar_empty) aworklist_empty.
Proof.
 intro H.
 apply (a_ws__etvar_move aworklist_empty aworklist_empty).
 - constructor.
 - congruence.
 - cbn; destruct (eq_var Y Y); congruence.
Qed.
