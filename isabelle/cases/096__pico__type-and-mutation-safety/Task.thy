theory Task
  imports Pico_Bigstep
begin

theorem preservation_pico:
  "wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG mt stmt sG' \<Longrightarrow>
   eval_stmt CT rG h stmt OK rG' h' \<Longrightarrow>
   wf_r_config CT sG' rG' h'"
  sorry

theorem well_typed_no_mutation_exp:
  "wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG mt stmt sG' \<Longrightarrow>
   eval_stmt CT rG h stmt MUTATIONEXP rG' h' \<Longrightarrow>
   False"
  sorry
end
