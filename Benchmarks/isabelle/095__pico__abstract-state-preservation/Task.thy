theory Task
  imports Pico_Bigstep
begin
inductive reachable_abs where
  "l < length h \<Longrightarrow> reachable_abs ct h l l"
| "l1 < length h \<Longrightarrow> runtime_getObj h l0 = Some (mkObj (mkruntime_type qr c) vs) \<Longrightarrow> gget vs k = Some (Iot l1) \<Longrightarrow>
   sf_mutability_rel ct c k RDM_f \<or> sf_mutability_rel ct c k Imm_f \<Longrightarrow> sf_assignability_rel ct c k RDA \<or> sf_assignability_rel ct c k Final \<Longrightarrow> reachable_abs ct h l0 l1"
| "reachable_abs ct h l0 l1 \<Longrightarrow> reachable_abs ct h l1 l2 \<Longrightarrow> reachable_abs ct h l0 l2"

theorem abstract_state_preservation:
  "runtime_getObj h root = Some (mkObj (mkruntime_type Imm_r C0) vals0) \<Longrightarrow>
   reachable_abs CT h root l \<Longrightarrow>
   wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG mt stmt sG' \<Longrightarrow>
   eval_stmt CT rG h stmt OK rG' h' \<Longrightarrow>
   runtime_getObj h l = Some (mkObj (mkruntime_type qr C) vals) \<Longrightarrow>
   sf_assignability_rel CT C f Final \<or> sf_assignability_rel CT C f RDA \<Longrightarrow>
   \<exists>vals'. runtime_getObj h' l = Some (mkObj (mkruntime_type qr C) vals') \<and> gget vals f = gget vals' f"
  sorry
end
