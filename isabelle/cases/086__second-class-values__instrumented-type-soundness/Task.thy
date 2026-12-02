theory Task
  imports Instrumented
begin

inductive has_type :: "ty environment \<Rightarrow> tm \<Rightarrow> cl \<Rightarrow> ty \<Rightarrow> bool" where
  t_true: "has_type en TTrue n TBool"
| t_false: "has_type en TFalse n TBool"
| t_var: "lookup x (sanitize n en) = Some a \<Longrightarrow> has_type en (TVar x) n a"
| t_app: "has_type en f Second (TFun a m b r) \<Longrightarrow> has_type en x m a \<Longrightarrow> subcl r q \<Longrightarrow> has_type en (TApp f x) q b"
| t_abs: "has_type (extend (extend (sanitize n en) (TFun a m b r) Second) a m) y r b \<Longrightarrow> has_type en (TAbs m y r) n (TFun a m b r)"

inductive wf_env :: "vl environment \<Rightarrow> ty environment \<Rightarrow> bool"
  and val_type :: "vl environment \<Rightarrow> vl \<Rightarrow> ty \<Rightarrow> bool" where
  wfe_nil: "wf_env (Def [] [] n) (Def [] [] n)"
| wfe_cons: "val_type (extend vs v n) v t \<Longrightarrow> wf_env vs ts \<Longrightarrow> inv_idx vs = inv_idx ts \<Longrightarrow> wf_env (extend vs v n) (extend ts t n)"
| v_bool: "val_type en (VBool b) TBool"
| v_abs: "wf_env ven ten \<Longrightarrow> has_type (extend (extend ten (TFun a m b r) Second) a m) y r b \<Longrightarrow> val_type en (VAbs ven m y r) (TFun a m b r)"

inductive res_type where
  not_stuck: "val_type en v t \<Longrightarrow> res_type en (Some v) t"

theorem full_safety: "teval k ven e n = Some res \<Longrightarrow> has_type ten e n T \<Longrightarrow> wf_env ven ten \<Longrightarrow> res_type ven res T"
  sorry

end
