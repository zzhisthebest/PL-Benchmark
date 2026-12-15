theory Rodot_Transform
  imports Rodot_Config
begin

datatype ('c,'t,'a) typed_element = typed_elem 'c 't 'a
datatype trf_context_ty = trfctx_ty ctx renv
datatype trf_context_objty = trfctx_objty ctx objctx renv
type_synonym 'a transform_rel = "'a \<Rightarrow> 'a \<Rightarrow> bool"
type_synonym term_transform = "(trf_context_ty,typ,trm) typed_element transform_rel"
abbreviation term_at where "term_at g e t a \<equiv> typed_elem (trfctx_ty g e) t a"
abbreviation obj_at where "obj_at g go e t a \<equiv> typed_elem (trfctx_objty g go e) t a"
abbreviation rd_call where "rd_call x m p \<equiv> trm_call (avar_f x) m (avar_f p)"
abbreviation rd_let where "rd_let y a b \<equiv> trm_let a (transform_trm (\<lambda>v k. close_rec_avar k y v) b 0)"
inductive trf_swap_calls_local :: "mode \<Rightarrow> term_transform" where
  "ctx_ok g \<Longrightarrow> distinct (map fst e) \<Longrightarrow> rd_closed open_rec_trm t \<Longrightarrow>
   distinct [y1,y2] \<Longrightarrow> set [y1,y2] \<inter> fset (ctx_dom g |\<union>| ctx_collect_values fv_typ g |\<union>| dom_env e |\<union>| fv_values (\<lambda>x. {|x|}) e |\<union>| fv_typ u |\<union>| fv_typ u1 |\<union>| fv_typ u2) = {} \<Longrightarrow>
   ty_var md g objctx_empty e x1 (typ_rcd (dec_met m1 typ_nocap z1 typ_top)) \<Longrightarrow> ty_var md g objctx_empty e x2 (typ_rcd (dec_met m2 typ_nocap z2 typ_top)) \<Longrightarrow>
   subtyp md g objctx_empty e typ_nocap z1 \<Longrightarrow> subtyp md g objctx_empty e typ_nocap z2 \<Longrightarrow> ty_trm md g objctx_empty e (rd_call x1 m1 p1) u1 \<Longrightarrow> ty_trm md g objctx_empty e (rd_call x2 m2 p2) u2 \<Longrightarrow>
   ty_var md g objctx_empty e p1 z1 \<Longrightarrow> ty_var md g objctx_empty e p2 z2 \<Longrightarrow> ty_trm md (ctx_push (ctx_push g y2 v_let u2) y1 v_let u1) objctx_empty e t u \<Longrightarrow>
   trf_swap_calls_local md (term_at g e u (rd_let y1 (rd_call x1 m1 p1) (rd_let y2 (rd_call x2 m2 p2) t))) (term_at g e u (rd_let y2 (rd_call x2 m2 p2) (rd_let y1 (rd_call x1 m1 p1) t)))"

inductive trf_local_idtyp_trm :: "mode \<Rightarrow> term_transform \<Rightarrow> term_transform"
and trf_local_idtyp_lit :: "mode \<Rightarrow> term_transform \<Rightarrow> (trf_context_ty,typ,lit) typed_element transform_rel"
and trf_local_idtyp_def :: "mode \<Rightarrow> term_transform \<Rightarrow> (trf_context_objty,dec,decl) typed_element transform_rel"
and trf_local_idtyp_defs :: "mode \<Rightarrow> term_transform \<Rightarrow> (trf_context_objty,typ,defs) typed_element transform_rel"
for md tr where
  "tr (term_at g e t a) (term_at g e t b) \<Longrightarrow> subtyp md g objctx_empty e t s \<Longrightarrow> trf_local_idtyp_trm md tr (term_at g e s a) (term_at g e s b)"
| "trf_local_idtyp_trm md tr (term_at g e tleft a) (term_at g e tleft b) \<Longrightarrow> (\<forall>x. x |\<notin>| ls \<longrightarrow> ty_trm md (ctx_push g x v_let tleft) objctx_empty e (open_rec_trm 0 x r) t) \<Longrightarrow> subtyp md g objctx_empty e t s \<Longrightarrow> trf_local_idtyp_trm md tr (term_at g e s (trm_let a r)) (term_at g e s (trm_let b r))"
| "(\<forall>x. x |\<notin>| ls \<longrightarrow> trf_local_idtyp_trm md tr (term_at (ctx_push g x v_let tleft) e t (open_rec_trm 0 x a)) (term_at (ctx_push g x v_let tleft) e t (open_rec_trm 0 x b))) \<Longrightarrow> ty_trm md g objctx_empty e l tleft \<Longrightarrow> subtyp md g objctx_empty e t s \<Longrightarrow> trf_local_idtyp_trm md tr (term_at g e s (trm_let l a)) (term_at g e s (trm_let l b))"
| "trf_local_idtyp_lit md tr (term_at g e tleft a) (term_at g e tleft b) \<Longrightarrow> (\<forall>x. x |\<notin>| ls \<longrightarrow> ty_trm md (ctx_push g x v_let tleft) objctx_empty e (open_rec_trm 0 x r) t) \<Longrightarrow> subtyp md g objctx_empty e t s \<Longrightarrow> trf_local_idtyp_trm md tr (term_at g e s (trm_lit a r)) (term_at g e s (trm_lit b r))"
| "(\<forall>x. x |\<notin>| ls \<longrightarrow> trf_local_idtyp_trm md tr (term_at (ctx_push g x v_let tleft) e t (open_rec_trm 0 x a)) (term_at (ctx_push g x v_let tleft) e t (open_rec_trm 0 x b))) \<Longrightarrow> ty_lit md g objctx_empty e l tleft \<Longrightarrow> subtyp md g objctx_empty e t s \<Longrightarrow> trf_local_idtyp_trm md tr (term_at g e s (trm_lit l a)) (term_at g e s (trm_lit l b))"
| "mode_has_fun' md \<Longrightarrow> (\<forall>x. x |\<notin>| ls \<longrightarrow> trf_local_idtyp_trm md tr (term_at (ctx_push g x v_par t) e (open_rec_typ 0 x u) (open_rec_trm 0 x a)) (term_at (ctx_push g x v_par t) e (open_rec_typ 0 x u) (open_rec_trm 0 x b))) \<Longrightarrow> trf_local_idtyp_lit md tr (term_at g e (typ_fun t u) (lit_fun t a)) (term_at g e (typ_fun t u) (lit_fun t b))"
| "(\<forall>x. x |\<notin>| ls \<longrightarrow> trf_local_idtyp_defs md tr (obj_at g (objctx_lit x t) e (open_rec_typ 0 x t) (open_rec_defs 0 x a)) (obj_at g (objctx_lit x t) e (open_rec_typ 0 x t) (open_rec_defs 0 x b))) \<Longrightarrow> typ_indep (avar_b 0) t \<Longrightarrow> trf_local_idtyp_lit md tr (term_at g e (objlit_type md t) (lit_obj t a)) (term_at g e (objlit_type md t) (lit_obj t b))"
| "(\<forall>z. z |\<notin>| ls \<longrightarrow> (\<forall>x. x \<noteq> z \<longrightarrow> x |\<notin>| ls \<longrightarrow> trf_local_idtyp_trm md tr (term_at (ctx_obj_met md g go z tz x tc) e (open_rec_typ 0 z (open_rec_typ 1 x t)) (open_rec_trm 0 z (open_rec_trm 1 x a))) (term_at (ctx_obj_met md g go z tz x tc) e (open_rec_typ 0 z (open_rec_typ 1 x t)) (open_rec_trm 0 z (open_rec_trm 1 x b))))) \<Longrightarrow> trf_local_idtyp_def md tr (obj_at g go e (dec_met m tc tz t) (def_met m a)) (obj_at g go e (dec_met m tc tz t) (def_met m b))"
| "trf_local_idtyp_def md tr (obj_at g go e d a) (obj_at g go e d b) \<Longrightarrow> trf_local_idtyp_defs md tr (obj_at g go e (typ_rcd d) (defs_cons defs_nil a)) (obj_at g go e (typ_rcd d) (defs_cons defs_nil b))"
| "trf_local_idtyp_defs md tr (obj_at g go e t a) (obj_at g go e t b) \<Longrightarrow> ty_def md g go e r d \<Longrightarrow> defs_hasnt a (def_label r) \<Longrightarrow> defs_hasnt b (def_label r) \<Longrightarrow> trf_local_idtyp_defs md tr (obj_at g go e (typ_and t (typ_rcd d)) (defs_cons a r)) (obj_at g go e (typ_and t (typ_rcd d)) (defs_cons b r))"
| "trf_local_idtyp_def md tr (obj_at g go e d a) (obj_at g go e d b) \<Longrightarrow> ty_defs md g go e l t \<Longrightarrow> defs_hasnt l (def_label a) \<Longrightarrow> defs_hasnt l (def_label b) \<Longrightarrow> trf_local_idtyp_defs md tr (obj_at g go e (typ_and t (typ_rcd d)) (defs_cons l a)) (obj_at g go e (typ_and t (typ_rcd d)) (defs_cons l b))"

end
