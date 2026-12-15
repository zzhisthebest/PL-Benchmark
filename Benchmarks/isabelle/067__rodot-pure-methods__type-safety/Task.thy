theory Task
  imports Rodot_Typing
begin
inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"
theorem soundness_initial:
  "(\<forall>n x. open_rec_trm n x t = t) \<Longrightarrow> (\<forall>n x. open_rec_typ n x tT = tT) \<Longrightarrow>
   ty_trm md ctx_empty objctx_empty [] t tT \<Longrightarrow>
   \<exists>c. config_initial t c \<and> ((\<exists>n ca. answer ca \<and> red_closure c n ca) \<or>
    (\<forall>n. \<exists>cn. red_closure c n cn))"
  sorry
end
