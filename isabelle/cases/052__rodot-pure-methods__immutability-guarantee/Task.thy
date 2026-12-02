theory Task
  imports Rodot_Config
begin
inductive mut_reach where
  "inert md f \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y \<Longrightarrow> binds y (item_obj ds) h \<Longrightarrow> defs_has ds (def_fld a (avar_f z)) \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f y)) (typ_rcd (dec_fld a typ_bot (mut_marker typ_bot))) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) z"
| "inert md f \<Longrightarrow> tfree_trm w t \<or> tfree_stack w fs \<Longrightarrow> binds w y e \<Longrightarrow> ty_trm md f objctx_empty e (trm_var (avar_f w)) (mut_marker typ_bot) \<Longrightarrow> mut_reach md f (config_mk t fs h e lv) y"
theorem immutability_guarantee:
  "mode_has_mutability' md \<Longrightarrow> binds y (item_obj ds) h1 \<Longrightarrow> ty_config md f (config_mk t1 fs1 h1 e1 l1) u \<Longrightarrow> red_closure (config_mk t1 fs1 h1 e1 l1) n (config_mk t2 fs2 h2 e2 l2) \<Longrightarrow> binds y (item_obj ds) h2 \<or> mut_reach md f (config_mk t1 fs1 h1 e1 l1) y"
  sorry
end
