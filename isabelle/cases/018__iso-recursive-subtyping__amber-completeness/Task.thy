theory Task
  imports Main
begin

datatype dtyp = TopT | TNat | BV nat | FV nat | Mu dtyp | Arr dtyp dtyp
fun oprec where
  "oprec k u TopT = TopT" | "oprec k u TNat = TNat"
| "oprec k u (BV j) = (if k=j then u else BV j)" | "oprec k u (FV x) = FV x"
| "oprec k u (Arr a b) = Arr (oprec k u a) (oprec k u b)"
| "oprec k u (Mu a) = Mu (oprec (Suc k) u a)"
abbreviation opn where "opn a u \<equiv> oprec 0 u a"
fun subst_tt where
  "subst_tt z u TopT = TopT" | "subst_tt z u TNat = TNat"
| "subst_tt z u (BV j) = BV j" | "subst_tt z u (FV x) = (if x=z then u else FV x)"
| "subst_tt z u (Arr a b) = Arr (subst_tt z u a) (subst_tt z u b)"
| "subst_tt z u (Mu a) = Mu (subst_tt z u a)"
datatype binding = BindSub | BindTyp dtyp
type_synonym env = "(nat \<times> binding) list"
fun unfoldT where "unfoldT a x 0 = opn a (FV x)" | "unfoldT a x (Suc n) = opn a (unfoldT a x n)"

inductive WFS :: "env \<Rightarrow> dtyp \<Rightarrow> bool" where
  WFS_top: "WFS e TopT" | WFS_nat: "WFS e TNat"
| WFS_fvar: "(x,BindSub) \<in> set e \<Longrightarrow> WFS e (FV x)"
| WFS_arrow: "WFS e a \<Longrightarrow> WFS e b \<Longrightarrow> WFS e (Arr a b)"
| WFS_rec: "finite L \<Longrightarrow> (\<And>n x. x \<notin> L \<Longrightarrow> WFS ((x,BindSub)#e) (unfoldT a x n)) \<Longrightarrow> WFS e (Mu a)"

inductive WF :: "env \<Rightarrow> dtyp \<Rightarrow> bool" where
  WF_top: "WF e TopT" | WF_nat: "WF e TNat"
| WF_fvar: "(x,BindSub) \<in> set e \<Longrightarrow> WF e (FV x)"
| WF_arrow: "WF e a \<Longrightarrow> WF e b \<Longrightarrow> WF e (Arr a b)"
| WF_rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub)#e) (opn a (FV x))) \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub)#e) (opn a (opn a (FV x)))) \<Longrightarrow> WF e (Mu a)"

inductive wf_env where
  env_nil: "wf_env []"
| env_sub: "wf_env e \<Longrightarrow> x \<notin> set (map fst e) \<Longrightarrow> wf_env ((x,BindSub)#e)"
| env_typ: "wf_env e \<Longrightarrow> WFS e t \<Longrightarrow> x \<notin> set (map fst e) \<Longrightarrow> wf_env ((x,BindTyp t)#e)"
inductive sub where
  sa_nat: "wf_env e \<Longrightarrow> sub e TNat TNat"
| sa_fvar: "wf_env e \<Longrightarrow> (x,BindSub) \<in> set e \<Longrightarrow> sub e (FV x) (FV x)"
| sa_top: "wf_env e \<Longrightarrow> WF e a \<Longrightarrow> sub e a TopT"
| sa_arr: "sub e b1 a1 \<Longrightarrow> sub e a2 b2 \<Longrightarrow> sub e (Arr a1 a2) (Arr b1 b2)"
| sa_rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> sub ((x,BindSub)#e) (opn a (FV x)) (opn b (FV x))) \<Longrightarrow>
    (\<And>x. x \<notin> L \<Longrightarrow> sub ((x,BindSub)#e) (opn a (opn a (FV x))) (opn b (opn b (FV x)))) \<Longrightarrow> sub e (Mu a) (Mu b)"

type_synonym aenv = "(nat \<times> nat) list"
fun domA :: "aenv \<Rightarrow> nat set" where "domA [] = {}" | "domA ((x,y)#e) = {x,y} \<union> domA e"
inductive wfe_amber where
  wfea_base: "wfe_amber []"
| wfea_cons: "x \<notin> domA e \<Longrightarrow> y \<notin> {x} \<union> domA e \<Longrightarrow> wfe_amber e \<Longrightarrow> wfe_amber ((x,y)#e)"
inductive wf_amber where
  wfa_nat: "wfe_amber e \<Longrightarrow> wf_amber e TNat"
| wfa_top: "wfe_amber e \<Longrightarrow> wf_amber e TopT"
| wfa_left: "(x,y) \<in> set e \<Longrightarrow> wfe_amber e \<Longrightarrow> wf_amber e (FV x)"
| wfa_right: "(x,y) \<in> set e \<Longrightarrow> wfe_amber e \<Longrightarrow> wf_amber e (FV y)"
| wfa_arr: "wf_amber e a \<Longrightarrow> wf_amber e b \<Longrightarrow> wf_amber e (Arr a b)"
| wfa_rec: "finite L \<Longrightarrow> (\<And>x y. x \<notin> L \<Longrightarrow> y \<notin> L \<union> {x} \<Longrightarrow> wf_amber ((x,y)#e) (opn a (FV x))) \<Longrightarrow> wf_amber e (Mu a)"
inductive sub_amber where
  sam_nat: "wfe_amber e \<Longrightarrow> sub_amber e TNat TNat"
| sam_top: "wf_amber e a \<Longrightarrow> wfe_amber e \<Longrightarrow> sub_amber e a TopT"
| sam_fvar: "(x,y) \<in> set e \<Longrightarrow> wfe_amber e \<Longrightarrow> sub_amber e (FV x) (FV y)"
| sam_arrow: "sub_amber e b1 a1 \<Longrightarrow> sub_amber e a2 b2 \<Longrightarrow> sub_amber e (Arr a1 a2) (Arr b1 b2)"
| sam_rec: "finite L \<Longrightarrow> (\<And>x y. x \<notin> L \<Longrightarrow> y \<notin> {x} \<union> L \<Longrightarrow> sub_amber ((x,y)#e) (opn a (FV x)) (opn b (FV y))) \<Longrightarrow> sub_amber e (Mu a) (Mu b)"
| sam_refl: "wfe_amber e \<Longrightarrow> wf_amber e (Mu a) \<Longrightarrow> sub_amber e (Mu a) (Mu a)"
datatype mode = Neg | Pos
fun amber_cov :: "aenv \<Rightarrow> mode list \<Rightarrow> dtyp \<Rightarrow> mode \<Rightarrow> dtyp" where
  "amber_cov ((x,y)#e) (p#ps) t m = amber_cov e ps (if p=m then subst_tt x (FV y) t else t) m"
| "amber_cov _ _ t _ = t"

theorem amber_complete: "sub [] a b \<Longrightarrow> sub_amber [] (amber_cov [] [] a Neg) (amber_cov [] [] b Pos)"
  sorry

end
