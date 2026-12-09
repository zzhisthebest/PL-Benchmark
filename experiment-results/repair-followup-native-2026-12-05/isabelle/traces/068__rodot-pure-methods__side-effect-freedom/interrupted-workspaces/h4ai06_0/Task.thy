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
lemma stack_suffix_step:
  assumes "red d f" and "config_stack d = stack_append p s"
    and "\<not> (config_stack d = s \<and> (\<exists>w. config_trm d = trm_var (avar_f w)))"
  shows "\<exists>q. config_stack f = stack_append q s"
  using assms
  by (cases rule: red.cases; cases p) (auto intro: exI[where x="stack_nil"]
      exI[where x="stack_cons _ _"])

lemma frame_within_before_return:
  assumes "\<And>j b. j < k \<Longrightarrow> red_closure c j b \<Longrightarrow> config_stack b = config_stack c
    \<Longrightarrow> \<exists>w. config_trm b = trm_var (avar_f w) \<Longrightarrow> False"
  shows "frame_within c k"
proof (unfold frame_within_def, intro allI impI)
  fix j b
  assume le: "j \<le> k" and path: "red_closure c j b"
  from path le show "\<exists>s. config_stack b = stack_append s (config_stack c)"
  proof (induction rule: red_closure.induct[case_names zero step])
    case (zero c)
    show ?case by (intro exI[where x=stack_nil]) simp
  next
    case (step c j d f)
    have le: "j \<le> k" using step.prems by simp
    from step.IH[OF le] obtain p where stack: "config_stack d = stack_append p (config_stack c)" by blast
    have lt: "j < k" using step.prems by simp
    have not_return: "\<not> (config_stack d = config_stack c \<and> (\<exists>w. config_trm d = trm_var (avar_f w)))"
    proof
      assume "config_stack d = config_stack c \<and> (\<exists>w. config_trm d = trm_var (avar_f w))"
      then show False using assms[OF lt step.hyps(1)] by blast
    qed
    show ?case by (rule stack_suffix_step[OF step.hyps(2) stack not_return])
  qed
qed

lemma no_return_before:
  assumes "\<not> (\<exists>j b. frame_end_in c j b \<and> j < k)"
  shows "\<not> (\<exists>j b. j < k \<and> red_closure c j b \<and> config_stack b = config_stack c
    \<and> (\<exists>w. config_trm b = trm_var (avar_f w)))"
proof
  let ?returned = "\<lambda>j. \<exists>b. red_closure c j b \<and> config_stack b = config_stack c
    \<and> (\<exists>w. config_trm b = trm_var (avar_f w))"
  assume "\<exists>j b. j < k \<and> red_closure c j b \<and> config_stack b = config_stack c
    \<and> (\<exists>w. config_trm b = trm_var (avar_f w))"
  then obtain j where "j < k" and "?returned j" by blast
  let ?n = "LEAST j. ?returned j"
  have "?n \<le> j" and "?returned ?n" using \<open>?returned j\<close>
    by (auto intro: Least_le LeastI)
  moreover have "frame_within c ?n"
    by (rule frame_within_before_return) (auto intro: not_less_Least)
  ultimately show False using assms \<open>j < k\<close> unfolding frame_end_in_def
    by (blast intro: le_less_trans)
qed

theorem SefG_I:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow> config_trm c = trm_call (avar_f w1) m (avar_f w2) \<Longrightarrow> ty_var md g objctx_empty (config_env c) w1 (typ_rcd (dec_met m typ_nocap z typ_top)) \<and> ty_var md g objctx_empty (config_env c) w2 z \<and> subtyp md g objctx_empty (config_env c) typ_nocap z \<Longrightarrow> (\<exists>t. ty_config md g c t) \<Longrightarrow> red_closure c k d \<Longrightarrow> (\<exists>j b. frame_end_in c j b \<and> j < k) \<or> (\<forall>y i. binds y i (config_heap c) \<longrightarrow> binds y i (config_heap d))"
  sorry
end
