theory Rodot_Typing
  imports Rodot_Machine
begin
datatype mode = basic | basic_no_fun | basic_incap | basic_sef_typing | rodot | rodot_top_nm | rodot_nm_compl | rodot_nm_muttop | rodot_nm_compl_muttop | rodot_sef
definition mode_has_fun' :: "mode \<Rightarrow> bool" where "mode_has_fun' m = (case m of basic \<Rightarrow> True | basic_sef_typing \<Rightarrow> True | _ \<Rightarrow> False)"
definition mode_has_mutability' :: "mode \<Rightarrow> bool" where "mode_has_mutability' m = (case m of rodot \<Rightarrow> True | rodot_top_nm \<Rightarrow> True | rodot_nm_compl \<Rightarrow> True | rodot_nm_muttop \<Rightarrow> True | rodot_nm_compl_muttop \<Rightarrow> True | rodot_sef \<Rightarrow> True | _ \<Rightarrow> False)"
datatype mode_visibility = mode_visibility_all | mode_visibility_hide_method
definition mode_visibility' :: "mode \<Rightarrow> mode_visibility" where "mode_visibility' m = (case m of rodot \<Rightarrow> mode_visibility_hide_method | rodot_top_nm \<Rightarrow> mode_visibility_hide_method | rodot_nm_compl \<Rightarrow> mode_visibility_hide_method | rodot_nm_muttop \<Rightarrow> mode_visibility_hide_method | rodot_nm_compl_muttop \<Rightarrow> mode_visibility_hide_method | rodot_sef \<Rightarrow> mode_visibility_hide_method | _ \<Rightarrow> mode_visibility_all)"
datatype mode_refcaps = mode_refcaps_none | mode_refcaps_mutability
definition mode_refcaps' :: "mode \<Rightarrow> mode_refcaps" where "mode_refcaps' m = (case m of rodot \<Rightarrow> mode_refcaps_mutability | rodot_top_nm \<Rightarrow> mode_refcaps_mutability | rodot_nm_compl \<Rightarrow> mode_refcaps_mutability | rodot_nm_muttop \<Rightarrow> mode_refcaps_mutability | rodot_nm_compl_muttop \<Rightarrow> mode_refcaps_mutability | rodot_sef \<Rightarrow> mode_refcaps_mutability | _ \<Rightarrow> mode_refcaps_none)"
datatype mode_refcap_corr = mode_refcap_corr_same | mode_refcap_corr_ref_mutability
definition mode_refcap_corr' :: "mode \<Rightarrow> mode_refcap_corr" where "mode_refcap_corr' m = (case m of rodot \<Rightarrow> mode_refcap_corr_ref_mutability | rodot_top_nm \<Rightarrow> mode_refcap_corr_ref_mutability | rodot_nm_compl \<Rightarrow> mode_refcap_corr_ref_mutability | rodot_nm_muttop \<Rightarrow> mode_refcap_corr_ref_mutability | rodot_nm_compl_muttop \<Rightarrow> mode_refcap_corr_ref_mutability | rodot_sef \<Rightarrow> mode_refcap_corr_ref_mutability | _ \<Rightarrow> mode_refcap_corr_same)"
datatype mode_viewpoint_adaptation = mode_viewpoint_adaptation_same | mode_viewpoint_adapt_mutability
definition mode_viewpoint_adaptation' :: "mode \<Rightarrow> mode_viewpoint_adaptation" where "mode_viewpoint_adaptation' m = (case m of rodot \<Rightarrow> mode_viewpoint_adapt_mutability | rodot_top_nm \<Rightarrow> mode_viewpoint_adapt_mutability | rodot_nm_compl \<Rightarrow> mode_viewpoint_adapt_mutability | rodot_nm_muttop \<Rightarrow> mode_viewpoint_adapt_mutability | rodot_nm_compl_muttop \<Rightarrow> mode_viewpoint_adapt_mutability | rodot_sef \<Rightarrow> mode_viewpoint_adapt_mutability | _ \<Rightarrow> mode_viewpoint_adaptation_same)"
datatype mode_objlit_refcaps = mode_objlit_refcaps_none | mode_objlit_refcaps_mutable
definition mode_objlit_refcaps' :: "mode \<Rightarrow> mode_objlit_refcaps" where "mode_objlit_refcaps' m = (case m of rodot \<Rightarrow> mode_objlit_refcaps_mutable | rodot_top_nm \<Rightarrow> mode_objlit_refcaps_mutable | rodot_nm_compl \<Rightarrow> mode_objlit_refcaps_mutable | rodot_nm_muttop \<Rightarrow> mode_objlit_refcaps_mutable | rodot_nm_compl_muttop \<Rightarrow> mode_objlit_refcaps_mutable | rodot_sef \<Rightarrow> mode_objlit_refcaps_mutable | _ \<Rightarrow> mode_objlit_refcaps_none)"
datatype mode_top_nm = mode_top_nm_none | mode_top_nm_subtype | mode_top_nm_complement
definition mode_top_nm' :: "mode \<Rightarrow> mode_top_nm" where "mode_top_nm' m = (case m of rodot_top_nm \<Rightarrow> mode_top_nm_subtype | rodot_nm_muttop \<Rightarrow> mode_top_nm_subtype | rodot_sef \<Rightarrow> mode_top_nm_subtype | rodot_nm_compl \<Rightarrow> mode_top_nm_complement | rodot_nm_compl_muttop \<Rightarrow> mode_top_nm_complement | _ \<Rightarrow> mode_top_nm_none)"
datatype mode_mut_top = mode_mut_top_none | mode_mut_top_subtype
definition mode_mut_top' :: "mode \<Rightarrow> mode_mut_top" where "mode_mut_top' m = (case m of rodot_nm_muttop \<Rightarrow> mode_mut_top_subtype | rodot_nm_compl_muttop \<Rightarrow> mode_mut_top_subtype | _ \<Rightarrow> mode_mut_top_none)"
datatype mode_incap = mode_incap_none | mode_incap_structural | mode_incap_nocap
definition mode_incap' :: "mode \<Rightarrow> mode_incap" where "mode_incap' m = (case m of basic_incap \<Rightarrow> mode_incap_nocap | rodot_top_nm \<Rightarrow> mode_incap_nocap | rodot_nm_muttop \<Rightarrow> mode_incap_nocap | rodot_nm_compl \<Rightarrow> mode_incap_nocap | rodot_nm_compl_muttop \<Rightarrow> mode_incap_nocap | rodot_sef \<Rightarrow> mode_incap_nocap | rodot \<Rightarrow> mode_incap_structural | _ \<Rightarrow> mode_incap_none)"
definition mode_has_incap' :: "mode \<Rightarrow> bool" where "mode_has_incap' m = (case (mode_incap' m) of mode_incap_none \<Rightarrow> False | _ \<Rightarrow> True)"
datatype mode_sef = mode_sef_none | mode_sef_guarantee
definition mode_sef' :: "mode \<Rightarrow> mode_sef" where "mode_sef' m = (case m of rodot_sef \<Rightarrow> mode_sef_guarantee | rodot_nm_muttop \<Rightarrow> mode_sef_guarantee | rodot_nm_compl \<Rightarrow> mode_sef_guarantee | rodot_nm_compl_muttop \<Rightarrow> mode_sef_guarantee | basic_sef_typing \<Rightarrow> mode_sef_guarantee | _ \<Rightarrow> mode_sef_none)"
datatype objctx = objctx_empty | objctx_lit var "typ" | objctx_heap var "typ"
fun ctx_obj where "ctx_obj g objctx_empty = g" | "ctx_obj g (objctx_lit x t) = ctx_push g x v_self (open_rec_typ 0 x t)" | "ctx_obj g (objctx_heap y t) = g"
definition ctx_obj_met where "ctx_obj_met md g go xz tz xc tc =
 (let vis = (\<lambda>g. if mode_visibility' md = mode_visibility_hide_method then ctx_hide g else g);
      met = (\<lambda>g a. ctx_push (ctx_push (vis g) xz v_par tz) xc v_recv a);
      opened = open_rec_typ 0 xz tc
  in case go of objctx_empty \<Rightarrow> met g opened
  | objctx_lit x t \<Rightarrow> met (ctx_push g x v_self (open_rec_typ 0 x t)) (typ_and opened (typ_and (open_rec_typ 0 x t) (open_rec_typ 0 xc t)))
  | objctx_heap y t \<Rightarrow> met g (typ_and opened (typ_and (open_rec_typ 0 y t) (open_rec_typ 0 xc t))))"
inductive tyq_var :: "renv \<Rightarrow> var \<Rightarrow> var \<Rightarrow> bool" where
  tyq_var_refl: "tyq_var ve vv vv"
| tyq_var_binds: "binds vv1 vv2 ve \<Longrightarrow> tyq_var ve vv1 vv2"
| tyq_var_sym: "tyq_var ve vv1 vv2 \<Longrightarrow> tyq_var ve vv2 vv1"
| tyq_var_trans: "tyq_var ve vv1 vv2 \<Longrightarrow> tyq_var ve vv2 vv3 \<Longrightarrow> tyq_var ve vv1 vv3"

inductive tyq_typ :: "renv \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool" where
  tyq_typ_nulary: "typ_nulary vT \<Longrightarrow> tyq_typ ve vT vT"
| tyq_typ_andor: "typ_andor vT \<Longrightarrow> tyq_typ ve vt11 vt21 \<Longrightarrow> tyq_typ ve vt12 vt22 \<Longrightarrow> tyq_typ ve (vT vt11 vt12) (vT vt21 vt22)"
| tyq_typ_fun: "tyq_typ ve vt11 vt21 \<Longrightarrow> (\<forall>vx. tyq_typ ve (open_rec_typ 0 vx vt12) (open_rec_typ 0 vx vt22)) \<Longrightarrow> tyq_typ ve (typ_fun vt11 vt12) (typ_fun vt21 vt22)"
| tyq_typ_fld: "tyq_typ ve vt11 vt21 \<Longrightarrow> tyq_typ ve vt12 vt22 \<Longrightarrow> tyq_typ ve (typ_rcd (dec_fld va vt11 vt12)) (typ_rcd (dec_fld va vt21 vt22))"
| tyq_typ_typ: "(\<forall>vx. tyq_typ ve (open_rec_typ 0 vx vt11) (open_rec_typ 0 vx vt21)) \<Longrightarrow> (\<forall>vx. tyq_typ ve (open_rec_typ 0 vx vt12) (open_rec_typ 0 vx vt22)) \<Longrightarrow> tyq_typ ve (typ_rcd (dec_typ vB vt11 vt12)) (typ_rcd (dec_typ vB vt21 vt22))"
| tyq_typ_sel_normal: "tyq_var ve vv1 vv2 \<Longrightarrow> tyq_typ ve (typ_sel (avar_f vv1) (typ_label_normal vl) vv3) (typ_sel (avar_f vv2) (typ_label_normal vl) vv3)"
| tyq_typ_sel: "tyq_typ ve (typ_sel vv1 vl vv2) (typ_sel vv1 vl vv2)"
| tyq_typ_bnd: "(\<forall>vx. tyq_typ ve (open_rec_typ 0 vx vt1) (open_rec_typ 0 vx vt2)) \<Longrightarrow> tyq_typ ve (typ_bnd vt1) (typ_bnd vt2)"
| tyq_typ_met: "(\<forall>vx. tyq_typ ve (open_rec_typ 0 vx vt11) (open_rec_typ 0 vx vt21)) \<Longrightarrow> tyq_typ ve vt12 vt22 \<Longrightarrow> (\<forall>vx. (\<forall>vy. tyq_typ ve (open_rec_typ 0 vx (open_rec_typ 1 vy vt13)) (open_rec_typ 0 vx (open_rec_typ 1 vy vt23)))) \<Longrightarrow> tyq_typ ve (typ_rcd (dec_met vm vt11 vt12 vt13)) (typ_rcd (dec_met vm vt21 vt22 vt23))"

inductive typ_indep :: "avar \<Rightarrow> typ \<Rightarrow> bool" where
  typ_indep_nulary: "typ_nulary vT \<Longrightarrow> typ_indep vv vT"
| typ_indep_and: "typ_indep vv vt1 \<Longrightarrow> typ_indep vv vt2 \<Longrightarrow> typ_indep vv (typ_and vt1 vt2)"
| typ_indep_or: "typ_indep vv vt1 \<Longrightarrow> typ_indep vv vt2 \<Longrightarrow> typ_indep vv (typ_or vt1 vt2)"
| typ_indep_fld: "typ_indep vv vt1 \<Longrightarrow> typ_indep vv vt2 \<Longrightarrow> typ_indep vv (typ_rcd (dec_fld va vt1 vt2))"
| typ_indep_typ_f: "typ_indep (avar_f vv) vt1 \<Longrightarrow> typ_indep (avar_f vv) vt2 \<Longrightarrow> typ_indep (avar_f vv) (typ_rcd (dec_typ va vt1 vt2))"
| typ_indep_typ_b: "typ_indep (avar_b (Suc vn)) vt1 \<Longrightarrow> typ_indep (avar_b (Suc vn)) vt2 \<Longrightarrow> typ_indep (avar_b vn) (typ_rcd (dec_typ va vt1 vt2))"
| typ_indep_fun_f: "typ_indep (avar_f vv) vt1 \<Longrightarrow> typ_indep (avar_f vv) vt2 \<Longrightarrow> typ_indep (avar_f vv) (typ_fun vt1 vt2)"
| typ_indep_fun_b: "typ_indep (avar_b vn) vt1 \<Longrightarrow> typ_indep (avar_b (Suc vn)) vt2 \<Longrightarrow> typ_indep (avar_b vn) (typ_fun vt1 vt2)"
| typ_indep_sel: "Not ((=) vv vv1) \<Longrightarrow> Not ((=) vv vv2) \<Longrightarrow> typ_indep vv (typ_sel vv1 vl vv2)"
| typ_indep_sel_normal: "Not ((=) vv vv2) \<Longrightarrow> typ_indep vv (typ_sel vv1 (typ_label_normal vl) vv2)"
| typ_indep_bnd_f: "typ_indep (avar_f vv) vt \<Longrightarrow> typ_indep (avar_f vv) (typ_bnd vt)"
| typ_indep_bnd_b: "typ_indep (avar_b (Suc vn)) vt \<Longrightarrow> typ_indep (avar_b vn) (typ_bnd vt)"
| typ_indep_met_f: "typ_indep (avar_f vv) vt1 \<Longrightarrow> typ_indep (avar_f vv) vt2 \<Longrightarrow> typ_indep (avar_f vv) vt3 \<Longrightarrow> typ_indep (avar_f vv) (typ_rcd (dec_met vl vt1 vt2 vt3))"
| typ_indep_met_b: "typ_indep (avar_b (Suc vn)) vt1 \<Longrightarrow> typ_indep (avar_b vn) vt2 \<Longrightarrow> typ_indep (avar_b (Suc (Suc vn))) vt3 \<Longrightarrow> typ_indep (avar_b vn) (typ_rcd (dec_met vl vt1 vt2 vt3))"

inductive ty_var :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> var \<Rightarrow> typ \<Rightarrow> bool"
and subtyp :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool"
and ty_incap :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool" where
  ty_var_var: "ctx_binds vx vT vG \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx vT"
| ty_rec_intro: "ty_var typing_mode vG objctx_empty ve vx (open_rec_typ 0 vx vT) \<Longrightarrow> typ_indep (avar_b 0) vT \<Longrightarrow> ((=) (mode_has_incap' typing_mode) True \<longrightarrow> ty_incap typing_mode vG objctx_empty ve (open_rec_typ 0 vx vT) (open_rec_typ 0 vx vT)) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_bnd vT)"
| ty_rec_elim: "ty_var typing_mode vG objctx_empty ve vx (typ_bnd vT) \<Longrightarrow> typ_indep (avar_b 0) vT \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (open_rec_typ 0 vx vT)"
| ty_var_and: "ty_var typing_mode vG objctx_empty ve vx vT \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx vU \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_and vT vU)"
| ty_var_sub: "ty_var typing_mode vG objctx_empty ve vx vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vT vU \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx vU"
| ty_var_mut_top: "(=) (mode_has_mutability' typing_mode) True \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx vT \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_top))"
| subtyp_top: "subtyp typing_mode vG objctx_empty ve vT typ_top"
| subtyp_bot: "subtyp typing_mode vG objctx_empty ve typ_bot vT"
| subtyp_refl: "subtyp typing_mode vG objctx_empty ve vT vT"
| subtyp_trans: "subtyp typing_mode vG objctx_empty ve vS vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vT vU \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vS vU"
| subtyp_and11: "subtyp typing_mode vG objctx_empty ve (typ_and vT vU) vT"
| subtyp_and12: "subtyp typing_mode vG objctx_empty ve (typ_and vT vU) vU"
| subtyp_and2: "subtyp typing_mode vG objctx_empty ve vS vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vS vU \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vS (typ_and vT vU)"
| subtyp_or11: "subtyp typing_mode vG objctx_empty ve vT (typ_or vT vU)"
| subtyp_or12: "subtyp typing_mode vG objctx_empty ve vU (typ_or vT vU)"
| subtyp_or2: "subtyp typing_mode vG objctx_empty ve vS vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vU vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_or vS vU) vT"
| subtyp_fld: "subtyp typing_mode vG objctx_empty ve vT1 vT2 \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vU1 vU2 \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_rcd (dec_fld va vT2 vU1)) (typ_rcd (dec_fld va vT1 vU2))"
| subtyp_typ: "(\<forall>vx. subtyp typing_mode vG objctx_empty ve (open_rec_typ 0 vx vS2) (open_rec_typ 0 vx vS1)) \<Longrightarrow> (\<forall>vx. subtyp typing_mode vG objctx_empty ve (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2)) \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))"
| subtyp_sel2: "ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ vA vS vT)) \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (open_rec_typ 0 vy vS) (typ_sel (avar_f vx) vA (avar_f vy))"
| subtyp_sel1: "ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ vA vS vT)) \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_sel (avar_f vx) vA (avar_f vy)) (open_rec_typ 0 vy vT)"
| subtyp_fun: "(=) (mode_has_fun' typing_mode) True \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vS2 vS1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp typing_mode (ctx_push vG vx v_par vS2) objctx_empty ve (open_rec_typ 0 vx vT1) (open_rec_typ 0 vx vT2))) \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_fun vS1 vT1) (typ_fun vS2 vT2)"
| subtyp_met: "subtyp typing_mode vG objctx_empty ve vTZ2 vTZ1 \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> subtyp typing_mode (ctx_push vG vx v_par vTZ2) objctx_empty ve (open_rec_typ 0 vx vTC2) (open_rec_typ 0 vx vTC1))) \<Longrightarrow> ((=) (mode_sef' typing_mode) mode_sef_guarantee \<longrightarrow> (typ_indep (avar_b 0) vTC2 \<longrightarrow> typ_indep (avar_b 0) vTC1)) \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> (\<forall>vy. (Not ((=) vy vx) \<longrightarrow> ((vy |\<notin>| vL) \<longrightarrow> subtyp typing_mode (ctx_push (ctx_push vG vx v_par vTZ2) vy v_recv (open_rec_typ 0 vx vTC2)) objctx_empty ve (open_rec_typ 0 vx (open_rec_typ 1 vy vTR1)) (open_rec_typ 0 vx (open_rec_typ 1 vy vTR2))))))) \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_rcd (dec_met vm vTC1 vTZ1 vTR1)) (typ_rcd (dec_met vm vTC2 vTZ2 vTR2))"
| subtyp_tyq: "tyq_typ ve vT1 vT2 \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vT1 vT2"
| subtyp_typ_and: "subtyp typing_mode vG objctx_empty ve (typ_and (typ_rcd (dec_typ vA vS1 vT1)) (typ_rcd (dec_typ vA vS2 vT2))) (typ_rcd (dec_typ vA (typ_or vS1 vS2) (typ_and vT1 vT2)))"
| subtyp_dist: "subtyp typing_mode vG objctx_empty ve (typ_and vT1 (typ_or vT2 vT3)) (typ_or (typ_and vT1 vT2) (typ_and vT1 vT3))"
| subtyp_nocap_bnd: "subtyp typing_mode vG objctx_empty ve typ_nocap (typ_bnd vT)"
| subtyp_nocap_typ: "subtyp typing_mode vG objctx_empty ve typ_nocap (typ_rcd (dec_typ (typ_label_normal vA) vT1 vT2))"
| subtyp_nocap_fld: "subtyp typing_mode vG objctx_empty ve typ_nocap (typ_rcd (dec_fld va vT1 vT2))"
| subtyp_nocap_met: "subtyp typing_mode vG objctx_empty ve typ_nocap (typ_rcd (dec_met va vTC vTZ vTR))"
| subtyp_nocap_fun: "(=) (mode_has_fun' typing_mode) True \<Longrightarrow> subtyp typing_mode vG objctx_empty ve typ_nocap (typ_fun vTZ vTR)"
| subtyp_nocap_mut_top_boundless: "(=) (mode_top_nm' typing_mode) mode_top_nm_subtype \<Longrightarrow> subtyp typing_mode vG objctx_empty ve typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) vT1 vT2)))"
| subtyp_nocap_mut_top_complement: "(=) (mode_top_nm' typing_mode) mode_top_nm_complement \<Longrightarrow> subtyp typing_mode vG objctx_empty ve typ_top (typ_or typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot)))"
| subtyp_nocap_mut_bot: "(=) (mode_top_nm' typing_mode) mode_top_nm_complement \<Longrightarrow> subtyp typing_mode vG objctx_empty ve (typ_and typ_nocap (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot))) typ_bot"
| subtyp_mut_top: "(=) (mode_mut_top' typing_mode) mode_mut_top_subtype \<Longrightarrow> subtyp typing_mode vG objctx_empty ve typ_top (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_top))"
| ty_incap_top: "ty_incap typing_mode vG objctx_empty ve typ_top typ_top"
| ty_incap_bot: "ty_incap typing_mode vG objctx_empty ve typ_bot typ_nocap"
| ty_incap_typ: "ty_incap typing_mode vG objctx_empty ve (typ_rcd (dec_typ (typ_label_normal vA) vS vT)) (typ_rcd (dec_typ (typ_label_normal vA) vS vT))"
| ty_incap_cap: "ty_incap typing_mode vG objctx_empty ve (typ_rcd (dec_typ (typ_label_refcap vM) vS vT)) typ_top"
| ty_incap_met: "ty_incap typing_mode vG objctx_empty ve (typ_rcd (dec_met vm vTC vTZ vTR)) (typ_rcd (dec_met vm vTC vTZ vTR))"
| ty_incap_fld: "ty_incap typing_mode vG objctx_empty ve (typ_rcd (dec_fld va vT1 vT2)) (typ_rcd (dec_fld va vT1 vT2))"
| ty_incap_sel: "ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ vB vS vT)) \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve (open_rec_typ 0 vy vT) vT' \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve (typ_sel (avar_f vx) vB (avar_f vy)) vT'"
| ty_incap_rec: "ty_incap typing_mode vG objctx_empty ve (typ_bnd vT) (typ_bnd vT)"
| ty_incap_and: "ty_incap typing_mode vG objctx_empty ve vS1 vS2 \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve vT1 vT2 \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve (typ_and vS1 vT1) (typ_and vS2 vT2)"
| ty_incap_or: "ty_incap typing_mode vG objctx_empty ve vS1 vS2 \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve vT1 vT2 \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve (typ_or vS1 vT1) (typ_or vS2 vT2)"
| ty_incap_fun: "(=) (mode_has_fun' typing_mode) True \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve (typ_fun vS vT) (typ_fun vS vT)"
| ty_incap_nocap: "(=) (mode_incap' typing_mode) mode_incap_nocap \<Longrightarrow> subtyp typing_mode vG objctx_empty ve typ_nocap vT \<Longrightarrow> ty_incap typing_mode vG objctx_empty ve vT vT"

inductive ty_capbnd :: "mode \<Rightarrow> typ_refcap_label \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool" where
  ty_capbnd_top: "ty_capbnd typing_mode vC vG objctx_empty ve typ_top typ_top"
| ty_capbnd_bot: "ty_capbnd typing_mode vC vG objctx_empty ve typ_bot typ_bot"
| ty_capbnd_typ: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_rcd (dec_typ (typ_label_normal vA) vS vT)) typ_top"
| ty_capbnd_cap_sel: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_rcd (dec_typ (typ_label_refcap vC) vS vT)) vT"
| ty_capbnd_cap_ignore: "Not ((=) vC' vC) \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve (typ_rcd (dec_typ (typ_label_refcap vC') vS vT)) typ_top"
| ty_capbnd_met: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_rcd (dec_met vm vTC vTZ vTR)) typ_top"
| ty_capbnd_fld: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_rcd (dec_fld va vT1 vT2)) typ_top"
| ty_capbnd_sel: "ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ vB vS vT)) \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve (open_rec_typ 0 vy vT) vT' \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve (typ_sel (avar_f vx) vB (avar_f vy)) vT'"
| ty_capbnd_rec: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_bnd vT) typ_top"
| ty_capbnd_and: "ty_capbnd typing_mode vC vG objctx_empty ve vS1 vS2 \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve vT1 vT2 \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve (typ_and vS1 vT1) (typ_and vS2 vT2)"
| ty_capbnd_or: "ty_capbnd typing_mode vC vG objctx_empty ve vS1 vS2 \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve vT1 vT2 \<Longrightarrow> ty_capbnd typing_mode vC vG objctx_empty ve (typ_or vS1 vT1) (typ_or vS2 vT2)"
| ty_capbnd_all: "ty_capbnd typing_mode vC vG objctx_empty ve (typ_fun vS vT) typ_top"

inductive viewpoint_adapt_cap :: "mode \<Rightarrow> typ_refcap_label \<Rightarrow> var \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> typ \<Rightarrow> typ \<Rightarrow> bool" where
  viewpoint_adapt_cap_strip_combine: "ty_incap typing_mode vG vGo ve vT vTstrip \<Longrightarrow> ty_capbnd typing_mode vC vG vGo ve vT vTcap \<Longrightarrow> viewpoint_adapt_cap typing_mode vC vx vG vGo ve vT (typ_and vTstrip (typ_rcd (dec_typ (typ_label_refcap vC) typ_bot (typ_or vTcap (typ_sel (avar_f vx) (typ_label_refcap vC) (avar_b 0))))))"

definition viewpoint_adapt where "viewpoint_adapt md x g go e tf tr = (case mode_viewpoint_adaptation' md of mode_viewpoint_adaptation_same \<Rightarrow> tf = tr | mode_viewpoint_adapt_mutability \<Rightarrow> viewpoint_adapt_cap md typ_refcap_mutability x g go e tf tr)"
abbreviation objlit_type where "objlit_type md t \<equiv> (case mode_objlit_refcaps' md of mode_objlit_refcaps_none \<Rightarrow> typ_and (typ_bnd t) typ_top | mode_objlit_refcaps_mutable \<Rightarrow> typ_and (typ_bnd t) (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot)))"
inductive ty_trm :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> trm \<Rightarrow> typ \<Rightarrow> bool"
and ty_lit :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> lit \<Rightarrow> typ \<Rightarrow> bool"
and ty_def :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> decl \<Rightarrow> dec \<Rightarrow> bool"
and ty_defs :: "mode \<Rightarrow> ctx \<Rightarrow> objctx \<Rightarrow> renv \<Rightarrow> defs \<Rightarrow> typ \<Rightarrow> bool" where
  ty_trm_var: "((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vx) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx vT \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_var (avar_f vx)) vT"
| ty_trm_apply: "(=) (mode_has_fun' typing_mode) True \<Longrightarrow> ((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vx) \<Longrightarrow> ((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vz) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_fun vS vT) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vz vS \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_apply (avar_f vx) (avar_f vz)) (open_rec_typ 0 vz vT)"
| ty_trm_read: "((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vx) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_fld va vS vT)) \<Longrightarrow> viewpoint_adapt typing_mode vx vG objctx_empty ve vT vU \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_read (avar_f vx) va) vU"
| ty_trm_write: "((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vx) \<Longrightarrow> ((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vy) \<Longrightarrow> ((=) (mode_has_mutability' typing_mode) True \<longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot))) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_fld va vS vT)) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vy vS \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_write (avar_f vx) va (avar_f vy)) vT"
| ty_trm_call: "((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vx) \<Longrightarrow> ((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis vG vy) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (typ_rcd (dec_met vm vTC vTZ vTR)) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vy vTZ \<Longrightarrow> ((=) (mode_sef' typing_mode) mode_sef_guarantee \<longrightarrow> typ_indep (avar_b 0) vTC) \<Longrightarrow> ty_var typing_mode vG objctx_empty ve vx (open_rec_typ 0 vy vTC) \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_call (avar_f vx) vm (avar_f vy)) (open_rec_typ 0 vy (open_rec_typ 1 vx vTR))"
| ty_trm_let: "ty_trm typing_mode vG objctx_empty ve vt vT \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> ty_trm typing_mode (ctx_push vG vx v_let vT) objctx_empty ve (open_rec_trm 0 vx vu) vU)) \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_let vt vu) vU"
| ty_trm_lit: "ty_lit typing_mode vG objctx_empty ve vl vT \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> ty_trm typing_mode (ctx_push vG vx v_let vT) objctx_empty ve (open_rec_trm 0 vx vu) vU)) \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve (trm_lit vl vu) vU"
| ty_trm_sub: "ty_trm typing_mode vG objctx_empty ve vt vT \<Longrightarrow> subtyp typing_mode vG objctx_empty ve vT vU \<Longrightarrow> ty_trm typing_mode vG objctx_empty ve vt vU"
| ty_lit_fun: "(=) (mode_has_fun' typing_mode) True \<Longrightarrow> (\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> ty_trm typing_mode (ctx_push vG vx v_par vT) objctx_empty ve (open_rec_trm 0 vx vt) (open_rec_typ 0 vx vU))) \<Longrightarrow> ty_lit typing_mode vG objctx_empty ve (lit_fun vT vt) (typ_fun vT vU)"
| ty_lit_obj: "(\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> ty_defs typing_mode vG (objctx_lit vx vT) ve (open_rec_defs 0 vx vds) (open_rec_typ 0 vx vT))) \<Longrightarrow> typ_indep (avar_b 0) vT \<Longrightarrow> ty_lit typing_mode vG objctx_empty ve (lit_obj vT vds) (objlit_type typing_mode vT)"
| ty_def_typ: "(\<forall>vx. ((vx |\<notin>| vL) \<longrightarrow> tyq_typ ve (open_rec_typ 0 vx vT) (open_rec_typ 0 vx vU))) \<Longrightarrow> ty_def typing_mode vG vGo ve (def_typ (typ_label_normal vA) vT) (dec_typ (typ_label_normal vA) vU vU)"
| ty_def_fld: "((=) (mode_visibility' typing_mode) mode_visibility_hide_method \<longrightarrow> ctx_vis (ctx_obj vG vGo) vt) \<Longrightarrow> ty_var typing_mode (ctx_obj vG vGo) objctx_empty ve vt vT \<Longrightarrow> ty_def typing_mode vG vGo ve (def_fld va (avar_f vt)) (dec_fld va vT vT)"
| ty_def_met: "(\<forall>vxz. ((vxz |\<notin>| vL) \<longrightarrow> (\<forall>vxc. (Not ((=) vxc vxz) \<longrightarrow> ((vxc |\<notin>| vL) \<longrightarrow> ty_trm typing_mode (ctx_obj_met typing_mode vG vGo vxz vTZ vxc vTC) objctx_empty ve (open_rec_trm 0 vxz (open_rec_trm 1 vxc vt)) (open_rec_typ 0 vxz (open_rec_typ 1 vxc vTR))))))) \<Longrightarrow> ty_def typing_mode vG vGo ve (def_met vm vt) (dec_met vm vTC vTZ vTR)"
| ty_defs_one: "ty_def typing_mode vG vGo ve vd vD \<Longrightarrow> ty_defs typing_mode vG vGo ve (defs_cons defs_nil vd) (typ_rcd vD)"
| ty_defs_cons: "ty_defs typing_mode vG vGo ve vds vT \<Longrightarrow> ty_def typing_mode vG vGo ve vd vD \<Longrightarrow> defs_hasnt vds (def_label vd) \<Longrightarrow> ty_defs typing_mode vG vGo ve (defs_cons vds vd) (typ_and vT (typ_rcd vD))"

end
