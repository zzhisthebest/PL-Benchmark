theory Task
  imports "HOL-Library.Finite_Map" "HOL-Library.BNF_Corec"
begin

datatype expr = EVal sval | EVar string | EFun string expr | EApp expr expr | EUnit | EPair expr expr | ELetPair expr expr | ESum nat expr | EMatch expr "expr list" | EFork expr
and sval = VFun string expr | VUnit | VPair sval sval | VSum nat sval | VBarrier nat
datatype linearity = Lin | Unr
codatatype lty = FunT linearity lty lty | UnitT | PairT lty lty | SumT "lty list"
coinductive unr where
  u_fun: "unr (FunT Unr a b)" | u_unit: "unr UnitT"
| u_pair: "unr a \<Longrightarrow> unr b \<Longrightarrow> unr (PairT a b)"
| u_sum: "(\<And>t. t \<in> set ts \<Longrightarrow> unr t) \<Longrightarrow> unr (SumT ts)"

type_synonym env = "(string,lty) fmap"
definition env_unr :: "env \<Rightarrow> bool" where "env_unr g \<longleftrightarrow> (\<forall>x t. fmlookup g x = Some t \<longrightarrow> unr t)"
definition disj_env :: "env \<Rightarrow> env \<Rightarrow> bool" where
  "disj_env a b \<longleftrightarrow> (\<forall>i t u. fmlookup a i = Some t \<longrightarrow> fmlookup b i = Some u \<longrightarrow> t=u \<and> unr t)"
definition env_split where "env_split g a b \<longleftrightarrow> g = fmadd b a \<and> disj_env a b"
definition env_bind where "env_bind h x t g \<longleftrightarrow> h = fmupd x t g \<and> (\<forall>u. fmlookup g x = Some u \<longrightarrow> unr u)"
definition env_var where "env_var g x t \<longleftrightarrow> (\<exists>h. g = fmupd x t h \<and> env_unr h)"
inductive typed :: "env \<Rightarrow> expr \<Rightarrow> lty \<Rightarrow> bool" where
  t_var: "env_var g x t \<Longrightarrow> typed g (EVar x) t"
| t_fun: "env_bind h x a g \<Longrightarrow> (l = Unr \<longrightarrow> env_unr g) \<Longrightarrow> typed h e b \<Longrightarrow> typed g (EFun x e) (FunT l a b)"
| t_app: "env_split g h j \<Longrightarrow> typed h e (FunT l a b) \<Longrightarrow> typed j f a \<Longrightarrow> typed g (EApp e f) b"
| t_unit: "env_unr g \<Longrightarrow> typed g EUnit UnitT"
| t_pair: "env_split g h j \<Longrightarrow> typed h e a \<Longrightarrow> typed j f b \<Longrightarrow> typed g (EPair e f) (PairT a b)"
| t_let: "env_split g h j \<Longrightarrow> typed h e (PairT a b) \<Longrightarrow> typed j f (FunT Lin a (FunT Lin b t)) \<Longrightarrow> typed g (ELetPair e f) t"
| t_sum: "i < length ts \<Longrightarrow> typed g e (ts!i) \<Longrightarrow> typed g (ESum i e) (SumT ts)"
| t_match: "env_split g h j \<Longrightarrow> length es = length ts \<Longrightarrow> (ts=[] \<longrightarrow> env_unr j) \<Longrightarrow> typed h e (SumT ts) \<Longrightarrow>
     (\<And>i. i < length ts \<Longrightarrow> typed j (es!i) (FunT Lin (ts!i) t)) \<Longrightarrow> typed g (EMatch e es) t"
| t_fork: "typed g e (FunT Lin (FunT Lin b a) UnitT) \<Longrightarrow> typed g (EFork e) (FunT Lin a b)"

codatatype sess = SendTB "(lty \<times> sess) list" | RecvTB "(lty \<times> sess) list" | EndTB
coinductive session_equiv where
  e_end: "session_equiv EndTB EndTB"
| e_send: "list_all2 (\<lambda>p q. fst p = fst q \<and> session_equiv (snd p) (snd q)) ps qs \<Longrightarrow> session_equiv (SendTB ps) (SendTB qs)"
| e_recv: "list_all2 (\<lambda>p q. fst p = fst q \<and> session_equiv (snd p) (snd q)) ps qs \<Longrightarrow> session_equiv (RecvTB ps) (RecvTB qs)"
primcorec dual where
  "dual s = (case s of EndTB \<Rightarrow> EndTB | SendTB ps \<Rightarrow> RecvTB (map (map_prod id dual) ps)
     | RecvTB ps \<Rightarrow> SendTB (map (map_prod id dual) ps))"
corec toL where
  "toL s = (case s of EndTB \<Rightarrow> FunT Lin UnitT UnitT
   | SendTB ps \<Rightarrow> FunT Lin (SumT (map (\<lambda>p. PairT (toL (dual (snd p))) (fst p)) ps)) UnitT
   | RecvTB ps \<Rightarrow> FunT Lin UnitT (SumT (map (\<lambda>p. PairT (toL (snd p)) (fst p)) ps)))"
definition SendB where "SendB e i f = ELetPair (EPair e f) (EFun ''x'' (EFun ''y''
     (EFork (EFun ''z'' (EApp (EVar ''x'') (ESum i (EPair (EVar ''z'') (EVar ''y''))))))))"
definition RecvB where "RecvB e = EApp e EUnit"
definition ForkB where "ForkB e = EFork e"
definition CloseB where "CloseB e = EApp e EUnit"

theorem ForkB_typed: "typed g e (FunT Lin (toL (dual s)) UnitT) \<Longrightarrow> typed g (ForkB e) (toL s)"
  sorry

theorem SendB_typed: "env_split g a b \<Longrightarrow> typed a e (toL (SendTB ps)) \<Longrightarrow> i < length ps \<Longrightarrow> typed b f (fst (ps!i)) \<Longrightarrow>
  typed g (SendB e i f) (toL (snd (ps!i)))"
  sorry

theorem RecvB_typed: "typed g e (toL (RecvTB ps)) \<Longrightarrow> typed g (RecvB e) (SumT (map (\<lambda>p. PairT (toL (snd p)) (fst p)) ps))"
  sorry

theorem CloseB_typed: "typed g e (toL EndTB) \<Longrightarrow> typed g (CloseB e) UnitT"
  sorry

end
