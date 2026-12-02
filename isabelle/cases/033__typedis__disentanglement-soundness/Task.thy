theory Task
  imports Dislog_Typing
begin
theorem soundness:
  "locs_expr e = {} \<Longrightarrow> typed d fempty fmempty fmempty e t \<Longrightarrow>
   always_safe_and_disentangled True e"
  sorry
end
