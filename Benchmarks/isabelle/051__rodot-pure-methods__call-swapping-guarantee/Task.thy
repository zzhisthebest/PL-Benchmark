theory Task
  imports Rodot_Typed_Steps Rodot_Simulation
begin

inductive config_initial where "config_initial t (config_mk t stack_nil [] [] lv)"

theorem swap_calls_transformation_guarantee:
  "mode_sef' md = mode_sef_guarantee \<Longrightarrow> mode_has_mutability' md \<Longrightarrow>
   trf_local_idtyp_trm md (trf_swap_calls_local md) (term_at ctx_empty [] ua a) (term_at ctx_empty [] ub b) \<Longrightarrow>
   rd_closed open_rec_trm a \<Longrightarrow> rd_closed open_rec_trm b \<Longrightarrow> rd_closed open_rec_typ ua \<Longrightarrow> rd_closed open_rec_typ ub \<Longrightarrow>
   \<exists>ca cb. config_initial a ca \<and> config_initial b cb \<and>
   ((\<exists>na nb ga gb da db. nb \<le> na \<and> typed_red_closure md ctx_empty ca ua na ga da \<and> typed_red_closure md ctx_empty cb ub nb gb db \<and> answer da \<and> answer db \<and> trf_lift_sim_conf md (trf_swap_calls_local md) (typed_elem ga ua da) (typed_elem gb ub db))
   \<or> (\<forall>n. \<exists>da db. red_closure ca n da \<and> red_closure cb n db))"
  sorry
end
