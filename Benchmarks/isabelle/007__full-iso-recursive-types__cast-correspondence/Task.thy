theory Task
  imports Cast_Rules
begin

theorem TypCast_soundness: "TypCast D [] A B c \<Longrightarrow> eqe2 D [] A B"
  sorry

theorem TypCast_completeness: "eqe2 D [] A B \<Longrightarrow> \<exists>c. TypCast D [] A B c"
  sorry

end
