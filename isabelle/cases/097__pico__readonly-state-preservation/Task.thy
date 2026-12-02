theory Task
  imports Pico_Bigstep
begin
inductive reachable where
  "l < length h \<Longrightarrow> reachable h l l"
| "l1 < length h \<Longrightarrow> runtime_getObj h l0 = Some obj \<Longrightarrow> getVal (fields_map obj) f = Some (Iot l1) \<Longrightarrow> reachable h l0 l1"
| "reachable h l0 l1 \<Longrightarrow> reachable h l1 l2 \<Longrightarrow> reachable h l0 l2"
definition reachable_locations_from_vals where "reachable_locations_from_vals h vals = {l. \<exists>k. Iot k \<in> set vals \<and> reachable h k l}"

theorem readonly_state_preservation:
  "stmt = (SCall x mindex y zs) \<Longrightarrow>
   static_getType sG y = Some Ty \<Longrightarrow>
   FindMethodWithName CT (sctype Ty) mindex mdef \<Longrightarrow>
   wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG mt stmt sG' \<Longrightarrow>
   readonly_state_method_scope mt \<Longrightarrow>
   eval_stmt CT rG h stmt OK rG' h' \<Longrightarrow>
   runtime_getVal rG y = Some (Iot ly) \<Longrightarrow>
   runtime_lookup_list rG zs = Some vals \<Longrightarrow>
   loc_arg \<in> reachable_locations_from_vals h (Iot ly # vals) \<Longrightarrow>
   runtime_getObj h loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg) \<Longrightarrow>
   sf_assignability_rel CT C f Final \<or> sf_assignability_rel CT C f RDA \<Longrightarrow>
   \<exists>vals_arg'. runtime_getObj h' loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg') \<and> gget vals_arg f = gget vals_arg' f"
  sorry

theorem transitive_state_preservation:
  "stmt = (SCall x mindex y zs) \<Longrightarrow>
   static_getType sG y = Some Ty \<Longrightarrow>
   FindMethodWithName CT (sctype Ty) mindex mdef \<Longrightarrow>
   wf_r_config CT sG rG h \<Longrightarrow>
   stmt_typing CT sG TransitiveState stmt sG' \<Longrightarrow>
   eval_stmt CT rG h stmt OK rG' h' \<Longrightarrow>
   runtime_getVal rG y = Some (Iot ly) \<Longrightarrow>
   runtime_lookup_list rG zs = Some vals \<Longrightarrow>
   loc_arg \<in> reachable_locations_from_vals h (Iot ly # vals) \<Longrightarrow>
   runtime_getObj h loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg) \<Longrightarrow>
   \<exists>vals_arg'. runtime_getObj h' loc_arg = Some (mkObj (mkruntime_type anyrq C) vals_arg') \<and> gget vals_arg f = gget vals_arg' f"
  sorry
end
