Require Export DBAlgorithm.

Theorem a_wl_red_chk_soundness : forall e A,
  a_wf_exp nil e -> a_wf_typ nil A ->
  a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)) ->
  d_chk_inf nil e typingmode__chk A.

Theorem a_wl_red_inf_soundness : forall e,
  a_wf_exp nil e ->
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))) ->
  exists A, d_chk_inf nil e typingmode__inf A.

Theorem a_wl_red_chk_completeness : forall e A,
  d_wf_exp nil e -> d_wf_typ nil A ->
  d_chk_inf nil e typingmode__chk A ->
  a_wl_red (aworklist_cons_work aworklist_empty (work_check e A)).

Theorem a_wl_red_inf_completeness : forall e A,
  d_wf_exp nil e -> d_chk_inf nil e typingmode__inf A ->
  a_wl_red (aworklist_cons_work aworklist_empty (work_infer e (conts_sub typ_top))).
