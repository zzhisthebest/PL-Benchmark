theory Task
  imports Kernel_Dynamics
begin

theorem preservation: "typing [] e t \<Longrightarrow> step e e' \<Longrightarrow> typing [] e' t"
  sorry

end
