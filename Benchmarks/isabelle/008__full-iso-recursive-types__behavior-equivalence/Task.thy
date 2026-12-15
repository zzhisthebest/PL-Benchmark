theory Task
  imports Cast_Rules
begin

definition terminate where "terminate e \<longleftrightarrow> (\<exists>v. is_val v \<and> rtranclp Reduction e v)"
definition diverge where "diverge e \<longleftrightarrow> \<not> (\<exists>v. is_val v \<and> rtranclp Reduction e v)"

theorem behavior_equiv: "EquiTypingC [] e t e2 \<Longrightarrow> (terminate e \<longleftrightarrow> terminate e2) \<and> (diverge e \<longleftrightarrow> diverge e2)"
  sorry

end
