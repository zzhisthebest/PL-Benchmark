theory Task
  imports CBPV_Reduction
begin

definition confluent_on :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "confluent_on D r \<longleftrightarrow> (\<forall>x y z. D x \<and> D y \<and> D z \<and> rtranclp r x y \<and> rtranclp r x z
     \<longrightarrow> (\<exists>w. D w \<and> rtranclp r y w \<and> rtranclp r z w))"

theorem confluence:
  "confluent_on (scoped_c n) (sstep n) \<and> confluent_on (scoped_v n) (sstep_value n)"
  sorry

end
