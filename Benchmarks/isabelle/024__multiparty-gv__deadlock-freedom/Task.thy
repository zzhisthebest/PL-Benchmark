theory Task
  imports Typing
begin

datatype object = Thread nat | Chan nat
primrec expr_refs :: "expr \<Rightarrow> object set" and val_refs :: "gval \<Rightarrow> object set" where
  "expr_refs (Val a) = val_refs a"
| "expr_refs (Var a) = {}"
| "expr_refs (PairE a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (Inj a b) = expr_refs b"
| "expr_refs (InjN a b) = expr_refs b"
| "expr_refs (App a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (UApp a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (Lam a b) = expr_refs b"
| "expr_refs (ULam a b) = expr_refs b"
| "expr_refs (Send a b c d) = expr_refs b \<union> expr_refs d"
| "expr_refs (Recv a b) = expr_refs b"
| "expr_refs (LetE a b c) = expr_refs b \<union> expr_refs c"
| "expr_refs (LetUnit a b) = expr_refs a \<union> expr_refs b"
| "expr_refs (LetProd a b c d) = expr_refs c \<union> expr_refs d"
| "expr_refs (MatchVoid a) = expr_refs a"
| "expr_refs (MatchSum a b c d) = expr_refs a \<union> expr_refs c \<union> expr_refs d"
| "expr_refs (MatchSumN a b) = expr_refs a \<union> \<Union>(set (map expr_refs b))"
| "expr_refs (IfE a b c) = expr_refs a \<union> expr_refs b"
| "expr_refs (Spawn a) = \<Union>(set (map expr_refs a))"
| "expr_refs (Close a) = expr_refs a"
| "expr_refs (Relabel a b) = expr_refs b"
| "val_refs (UnitV) = {}"
| "val_refs (NatV a) = {}"
| "val_refs (PairV a b) = val_refs a \<union> val_refs b"
| "val_refs (InjV a b) = val_refs b"
| "val_refs (InjNV a b) = val_refs b"
| "val_refs (FunV a b) = expr_refs b"
| "val_refs (UFunV a b) = expr_refs b"
| "val_refs (ChanV a b) = {Chan (fst a)}"
definition buf_refs where "buf_refs vs = \<Union>(set (map (\<lambda>z. val_refs (snd z)) vs))"
fun obj_refs :: "expr list \<Rightarrow> heap \<Rightarrow> object \<Rightarrow> object set" where
  "obj_refs es h (Thread i) = (if i < length es then expr_refs (es!i) else {})"
| "obj_refs es h (Chan c) = {x. \<exists>p m q vs. fmlookup h (c,p) = Some m \<and> fmlookup m q = Some vs \<and> x \<in> buf_refs vs}"
definition thread_blocked where "thread_blocked es h i c \<longleftrightarrow> (\<exists>p q k f. ctx k \<and> i < length es \<and> es!i = k (Recv p (Val (ChanV (c,q) f))) \<and> fmlookup h (c,q) \<noteq> None \<and> popq (f p) (c,q) h = None)"
fun active :: "expr list \<Rightarrow> heap \<Rightarrow> object \<Rightarrow> bool" where
  "active es h (Thread i) = (i < length es \<and> es!i \<noteq> Val UnitV)"
| "active es h (Chan c) = (\<exists>p. fmlookup h (c,p) \<noteq> None)"
definition deadlock where "deadlock es h s \<longleftrightarrow> finite s \<and> s \<noteq> {} \<and>
  (\<forall>x\<in>s. active es h x) \<and> (\<forall>i. Thread i \<in> s \<longrightarrow> \<not> can_stepi i es h) \<and>
  (\<forall>i c. Thread i \<in> s \<longrightarrow> thread_blocked es h i c \<longrightarrow> Chan c \<in> s) \<and>
  (\<forall>c x. Chan c \<in> s \<longrightarrow> Chan c \<in> obj_refs es h x \<longrightarrow> x \<in> s)"
definition deadlock_free where "deadlock_free es h \<longleftrightarrow> (\<forall>s. \<not> deadlock es h s)"
inductive reachable for es h where
  "can_stepi i es h \<Longrightarrow> reachable es h (Thread i)"
| "reachable es h (Chan c) \<Longrightarrow> thread_blocked es h i c \<Longrightarrow> reachable es h (Thread i)"
| "Chan c \<in> obj_refs es h x \<Longrightarrow> reachable es h x \<Longrightarrow> reachable es h (Chan c)"
definition fully_reachable where "fully_reachable es h \<longleftrightarrow> (\<forall>x. active es h x \<longrightarrow> reachable es h x)"

theorem deadlock_freedom_and_full_reachability:
  "typed fmempty e UnitT \<Longrightarrow> steps [e] fmempty es h \<Longrightarrow> deadlock_free es h \<and> fully_reachable es h"
  sorry

end
