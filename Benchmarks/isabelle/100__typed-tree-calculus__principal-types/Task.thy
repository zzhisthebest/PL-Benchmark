theory Task
  imports Tree_Typing
begin

inductive program :: "tree \<Rightarrow> bool" where
  leaf: "program Node"
| stem: "program m \<Longrightarrow> program (Node \<bullet> m)"
| fork: "program m \<Longrightarrow> program n \<Longrightarrow> program (Node \<bullet> m \<bullet> n)"

theorem programs_have_types: "program p \<Longrightarrow> derive g p (program_type p)"
  sorry

theorem programs_have_principal_types:
  "program p \<Longrightarrow> derive g p t \<Longrightarrow> subtype (program_type p) t"
  sorry

end
