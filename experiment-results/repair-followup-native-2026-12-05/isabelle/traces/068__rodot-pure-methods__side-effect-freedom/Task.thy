theory Task
  imports Rodot_Config
begin
fun config_stack where "config_stack (config_mk t s h e l) = s"
fun config_trm where "config_trm (config_mk t s h e l) = t"
fun config_heap where "config_heap (config_mk t s h e l) = h"
fun config_env where "config_env (config_mk t s h e l) = e"
fun stack_append where "stack_append stack_nil s = s" | "stack_append (stack_cons f p) s = stack_cons f (stack_append p s)"
definition frame_within where "frame_within c m = (\<forall>k d. k \<le> m \<longrightarrow> red_closure c k d \<longrightarrow> (\<exists>s. config_stack d = stack_append s (config_stack c)))"
definition frame_end_in where "frame_end_in c m d = (red_closure c m d \<and> frame_within c m \<and> config_stack d=config_stack c \<and> (\<exists>w. config_trm d=trm_var (avar_f w)))"
theorem SefG_I:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow> config_trm c = trm_call (avar_f w1) m (avar_f w2) \<Longrightarrow> ty_var md g objctx_empty (config_env c) w1 (typ_rcd (dec_met m typ_nocap z typ_top)) \<and> ty_var md g objctx_empty (config_env c) w2 z \<and> subtyp md g objctx_empty (config_env c) typ_nocap z \<Longrightarrow> (\<exists>t. ty_config md g c t) \<Longrightarrow> red_closure c k d \<Longrightarrow> (\<exists>j b. frame_end_in c j b \<and> j < k) \<or> (\<forall>y i. binds y i (config_heap c) \<longrightarrow> binds y i (config_heap d))"
  sorry
end
