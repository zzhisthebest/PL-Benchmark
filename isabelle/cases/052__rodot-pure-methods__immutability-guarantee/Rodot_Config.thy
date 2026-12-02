theory Rodot_Config
  imports Rodot_Free
begin

inductive record_dec where
  "record_dec (dec_typ (typ_label_normal a) t t)"
| "record_dec (dec_typ (typ_label_normal a) typ_bot t)"
| "record_dec (dec_fld a t t)" | "record_dec (dec_met m c z r)"
inductive record_typ where
  "record_dec d \<Longrightarrow> record_typ (typ_rcd d) {|dec_label d|}"
| "record_typ t ls \<Longrightarrow> record_dec d \<Longrightarrow> dec_label d |\<notin>| ls \<Longrightarrow> record_typ (typ_and t (typ_rcd d)) (finsert (dec_label d) ls)"
inductive refcap_dec where "refcap_dec (dec_typ (typ_label_refcap l) typ_bot u)"
inductive refcap_typ where
  "refcap_typ typ_top {||}" | "refcap_dec d \<Longrightarrow> refcap_typ (typ_rcd d) {|dec_label d|}"
| "refcap_typ t ls \<Longrightarrow> refcap_dec d \<Longrightarrow> dec_label d |\<notin>| ls \<Longrightarrow> refcap_typ (typ_and t (typ_rcd d)) (finsert (dec_label d) ls)"
abbreviation mut_marker where "mut_marker t \<equiv> typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot t)"
inductive refcap_inert_mutability where "refcap_inert_mutability (mut_marker typ_bot) v_loc" | "refcap_inert_mutability (mut_marker t) v_ref"
definition refcap_inert_type where "refcap_inert_type md t k = (case mode_refcaps' md of mode_refcaps_none \<Rightarrow> refcap_typ t {||} | mode_refcaps_mutability \<Rightarrow> refcap_inert_mutability t k)"
inductive inert_typ where
  "mode_has_fun' md \<Longrightarrow> inert_typ md (typ_fun s t) k"
| "record_typ t ls \<Longrightarrow> refcap_inert_type md s k \<Longrightarrow> typ_indep (avar_b 0) t \<Longrightarrow> inert_typ md (typ_and (typ_bnd t) s) k"
inductive inert where "inert md ctx_empty"
| "inert md g \<Longrightarrow> k=v_loc \<or> k=v_ref \<Longrightarrow> inert_typ md t k \<Longrightarrow> x |\<notin>| ctx_dom g \<Longrightarrow> x |\<notin>| ctx_collect_values fv_typ g \<Longrightarrow> x |\<notin>| fv_typ t \<Longrightarrow> inert md (ctx_push g x k t)"
inductive typ_corr where
  "(case mode_refcap_corr' md of mode_refcap_corr_same \<Rightarrow> u=s | mode_refcap_corr_ref_mutability \<Rightarrow> (\<exists>b. s=mut_marker b \<and> u=mut_marker typ_bot)) \<Longrightarrow> typ_corr md (typ_and (typ_bnd t) s) (typ_and (typ_bnd t) u)"
| "mode_has_fun' md \<Longrightarrow> typ_corr md (typ_fun a b) (typ_fun a b)"
inductive renv_corr where "renv_corr md g []"
| "ctx_binds_k_after w v_ref tw g h \<Longrightarrow> ctx_binds_k_after y v_loc ty h j \<Longrightarrow> typ_corr md tw ty \<Longrightarrow> renv_corr md g e \<Longrightarrow> renv_corr md g ((w,y)#e)"
inductive ty_item_s where
  "mode_has_fun' md \<Longrightarrow> ctx_binds x (typ_fun s u) g \<Longrightarrow> binds x (item_fun t) h \<Longrightarrow> (\<forall>y. y |\<notin>| l \<longrightarrow> ty_trm md (ctx_push g y v_par s) objctx_empty e (open_rec_trm 0 y t) (open_rec_typ 0 y u)) \<Longrightarrow> all_tfree_k tfree_trm g t v_ref \<Longrightarrow> ty_item_s md g e h x"
| "ctx_binds x (typ_and (typ_bnd u) s) g \<Longrightarrow> binds x (item_obj ds) h \<Longrightarrow> ty_defs md g (objctx_heap x u) e ds (open_rec_typ 0 x u) \<Longrightarrow> defs_varkinds g ds \<Longrightarrow> ty_item_s md g e h x"
definition heap_correspond where "heap_correspond md g e h = (ctx_ok g \<and> ctx_weakens g \<and> distinct (map fst h) \<and> distinct (map fst e) \<and> ctx_kdom v_loc g = dom_env h \<and> ctx_kdom v_ref g = dom_env e \<and> renv_corr md g e \<and> (\<forall>x. x |\<in>| dom_env h \<longrightarrow> ty_item_s md g e h x))"
inductive ty_stack where
  "subtyp md g objctx_empty e t u \<Longrightarrow> ty_stack md g e t stack_nil u"
| "ty_stack md g e t fs u \<Longrightarrow> (\<forall>x. x |\<notin>| l \<longrightarrow> ty_trm md (ctx_push g x v_let s) objctx_empty e (open_rec_trm 0 x body) t) \<Longrightarrow> ty_stack md g e s (stack_cons (frame_let body) fs) u"
fun item_open where "item_open n x (item_obj ds) = item_obj (open_rec_defs n x ds)" | "item_open n x (item_fun t) = item_fun (open_rec_trm (Suc n) x t)"
fun stack_open where "stack_open n x stack_nil = stack_nil" | "stack_open n x (stack_cons (frame_let t) fs) = stack_cons (frame_let (open_rec_trm (Suc n) x t)) (stack_open n x fs)"
definition rd_closed where "rd_closed opn a = (\<forall>n x. opn n x a = a)"
inductive heap_closed where "heap_closed []" | "heap_closed h \<Longrightarrow> rd_closed item_open i \<Longrightarrow> heap_closed ((x,i)#h)"
inductive config_closed where "rd_closed open_rec_trm t \<Longrightarrow> rd_closed stack_open s \<Longrightarrow> heap_closed h \<Longrightarrow> config_closed (config_mk t s h e lv)"
inductive ty_config where
  "inert md g \<Longrightarrow> heap_correspond md g e h \<Longrightarrow> ty_stack md g e t fs u \<Longrightarrow> all_tfree_k tfree_stack g fs v_ref \<Longrightarrow> ty_trm md g objctx_empty e a t \<Longrightarrow> all_tfree_k tfree_trm g a v_ref \<Longrightarrow> c=config_mk a fs h e lv \<Longrightarrow> ctx_dom g |\<subseteq>| fv_config c \<Longrightarrow> ctx_collect_values fv_typ g |\<subseteq>| fv_config c \<Longrightarrow> fv_typ u |\<subseteq>| fv_config c \<Longrightarrow> (\<exists>x. x |\<in>| lv) \<Longrightarrow> (\<forall>x. ctx_seal_rec 0 x g=g) \<Longrightarrow> config_closed c \<Longrightarrow> rd_closed open_rec_typ u \<Longrightarrow> ty_config md g c u"

end
