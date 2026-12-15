theory Task
  imports Kernel_Fsub
begin

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition decide_sub :: "obj_ty \<Rightarrow> obj_ty \<Rightarrow> env \<Rightarrow> bool" where
  "decide_sub a b e = False"

theorem decidability:
  "decide_sub a b e \<longleftrightarrow> sub e a b"
  sorry

export_code decide_sub checking SML

end
