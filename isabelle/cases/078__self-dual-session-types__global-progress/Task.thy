theory Task
  imports "HOL-Library.Finite_Map"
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

primrec subst :: "string \<Rightarrow> sval \<Rightarrow> expr \<Rightarrow> expr" where
  "subst x a (EVal v) = EVal v"
| "subst x a (EVar y) = (if x=y then EVal a else EVar y)"
| "subst x a (EFun y e) = EFun y (if x=y then e else subst x a e)"
| "subst x a (EApp e f) = EApp (subst x a e) (subst x a f)"
| "subst x a EUnit = EUnit"
| "subst x a (EPair e f) = EPair (subst x a e) (subst x a f)"
| "subst x a (ELetPair e f) = ELetPair (subst x a e) (subst x a f)"
| "subst x a (ESum i e) = ESum i (subst x a e)"
| "subst x a (EMatch e es) = EMatch (subst x a e) (map (subst x a) es)"
| "subst x a (EFork e) = EFork (subst x a e)"

inductive pure_step where
  fun_s: "pure_step (EFun x e) (EVal (VFun x e))"
| app_s: "pure_step (EApp (EVal (VFun x e)) (EVal a)) (subst x a e)"
| unit_s: "pure_step EUnit (EVal VUnit)"
| pair_s: "pure_step (EPair (EVal a) (EVal b)) (EVal (VPair a b))"
| let_s: "pure_step (ELetPair (EVal (VPair a b)) e) (EApp (EApp e (EVal a)) (EVal b))"
| sum_s: "pure_step (ESum i (EVal v)) (EVal (VSum i v))"
| match_s: "i < length es \<Longrightarrow> pure_step (EMatch (EVal (VSum i v)) es) (EApp (es!i) (EVal v))"
inductive ctx1 :: "(expr \<Rightarrow> expr) \<Rightarrow> bool" where
  app_l: "ctx1 (\<lambda>x. EApp x (EVal v))" | app_r: "ctx1 (\<lambda>x. EApp e x)"
| pair_l: "ctx1 (\<lambda>x. EPair x e)" | pair_r: "ctx1 (\<lambda>x. EPair e x)"
| let_c: "ctx1 (\<lambda>x. ELetPair x e)" | sum_c: "ctx1 (\<lambda>x. ESum i x)"
| match_c: "ctx1 (\<lambda>x. EMatch x es)" | fork_c: "ctx1 EFork"
inductive ctx where
  ctx_id: "ctx id" | ctx_comp: "ctx1 k \<Longrightarrow> ctx j \<Longrightarrow> ctx (k \<circ> j)"

datatype obj = Thread expr | Barrier
type_synonym cfg = "(nat,obj) fmap"
abbreviation one where "one i a \<equiv> fmupd i a fmempty"
inductive local_step :: "nat \<Rightarrow> cfg \<Rightarrow> cfg \<Rightarrow> bool" where
  pure_s: "ctx k \<Longrightarrow> pure_step e f \<Longrightarrow> local_step i (one i (Thread (k e))) (one i (Thread (k f)))"
| exit_s: "local_step i (one i (Thread (EVal v))) fmempty"
| fork_s: "i\<noteq>j \<Longrightarrow> i\<noteq>n \<Longrightarrow> j\<noteq>n \<Longrightarrow> ctx k \<Longrightarrow> local_step i (one i (Thread (k (EFork (EVal v)))))
    (fmupd i (Thread (k (EVal (VBarrier n)))) (fmupd j (Thread (EApp (EVal v) (EVal (VBarrier n)))) (one n Barrier)))"
| sync_s: "i\<noteq>j \<Longrightarrow> i\<noteq>n \<Longrightarrow> j\<noteq>n \<Longrightarrow> ctx k \<Longrightarrow> ctx h \<Longrightarrow> local_step n
    (fmupd i (Thread (k (EApp (EVal (VBarrier n)) (EVal a)))) (fmupd j (Thread (h (EApp (EVal (VBarrier n)) (EVal b)))) (one n Barrier)))
    (fmupd i (Thread (k (EVal b))) (one j (Thread (h (EVal a)))))"
inductive step where
  frame_s: "fmdom' p \<inter> fmdom' f = {} \<Longrightarrow> fmdom' q \<inter> fmdom' f = {} \<Longrightarrow> local_step i p q \<Longrightarrow> step i (fmadd f p) (fmadd f q)"
definition steps where "steps p q \<longleftrightarrow> rtranclp (\<lambda>a b. \<exists>i. step i a b) p q"
definition can_step where "can_step p i \<longleftrightarrow> (\<exists>q. step i p q)"
definition inactive :: "cfg \<Rightarrow> nat \<Rightarrow> bool" where "inactive p i \<longleftrightarrow> fmlookup p i = None"
definition global_progress where "global_progress p \<longleftrightarrow> (\<forall>i. inactive p i) \<or> (\<exists>i. can_step p i)"

theorem typed_global_progress: "typed fmempty e UnitT \<Longrightarrow> steps (one 0 (Thread e)) p \<Longrightarrow> global_progress p"
  sorry

end
