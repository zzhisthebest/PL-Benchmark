theory Runtime
imports "HOL-Library.Finite_Map"
begin

type_synonym ep = "nat \<times> nat"
type_synonym perm = "nat \<Rightarrow> nat"
datatype expr = Val gval
| Var string
| PairE expr expr
| Inj bool expr
| InjN nat expr
| App expr expr
| UApp expr expr
| Lam string expr
| ULam string expr
| Send nat expr nat expr
| Recv nat expr
| LetE string expr expr
| LetUnit expr expr
| LetProd string string expr expr
| MatchVoid expr
| MatchSum expr string expr expr
| MatchSumN expr "expr list"
| IfE expr expr expr
| Spawn "expr list"
| Close expr
| Relabel perm expr
and gval = UnitV
| NatV nat
| PairV gval gval
| InjV bool gval
| InjNV nat gval
| FunV string expr
| UFunV string expr
| ChanV ep perm

primrec subst :: "string \<Rightarrow> gval \<Rightarrow> expr \<Rightarrow> expr" where
  "subst x v (Val a) = Val a"
| "subst x v (Var a) = (if x = a then Val v else Var a)"
| "subst x v (PairE a b) = PairE (subst x v a) (subst x v b)"
| "subst x v (Inj a b) = Inj a (subst x v b)"
| "subst x v (InjN a b) = InjN a (subst x v b)"
| "subst x v (App a b) = App (subst x v a) (subst x v b)"
| "subst x v (UApp a b) = UApp (subst x v a) (subst x v b)"
| "subst x v (Lam a b) = Lam a (if x = a then b else subst x v b)"
| "subst x v (ULam a b) = ULam a (if x = a then b else subst x v b)"
| "subst x v (Send a b c d) = Send a (subst x v b) c (subst x v d)"
| "subst x v (Recv a b) = Recv a (subst x v b)"
| "subst x v (LetE a b c) = LetE a (subst x v b) (if x = a then c else subst x v c)"
| "subst x v (LetUnit a b) = LetUnit (subst x v a) (subst x v b)"
| "subst x v (LetProd a b c d) = LetProd a b (subst x v c) (if x = a \<or> x = b then d else subst x v d)"
| "subst x v (MatchVoid a) = MatchVoid (subst x v a)"
| "subst x v (MatchSum a b c d) = MatchSum (subst x v a) b (if x = b then c else subst x v c) (if x = b then d else subst x v d)"
| "subst x v (MatchSumN a b) = MatchSumN (subst x v a) (map (subst x v) b)"
| "subst x v (IfE a b c) = IfE (subst x v a) (subst x v b) (subst x v c)"
| "subst x v (Spawn a) = Spawn (map (subst x v) a)"
| "subst x v (Close a) = Close (subst x v a)"
| "subst x v (Relabel a b) = Relabel a (subst x v b)"

inductive pure_step where
  Pair_step: "pure_step (PairE (Val v1) (Val v2)) (Val (PairV v1 v2))"
| Inj_step: "pure_step (Inj b (Val v1)) (Val (InjV b v1))"
| App_step: "pure_step (App (Val (FunV x e)) (Val a)) (subst x a e)"
| UApp_step: "pure_step (UApp (Val (UFunV x e)) (Val a)) (subst x a e)"
| Lam_step: "pure_step (Lam x e) (Val (FunV x e))"
| ULam_step: "pure_step (ULam x e) (Val (UFunV x e))"
| If_step1: "n \<noteq> 0 \<Longrightarrow> pure_step (IfE (Val (NatV n)) e1 e2) e1"
| If_step2: "pure_step (IfE (Val (NatV 0)) e1 e2) e2"
| MatchSum_step: "pure_step (MatchSum (Val (InjV b v)) x eL eR) (if b then subst x v eL else subst x v eR)"
| InjN_step: "pure_step (InjN n (Val v)) (Val (InjNV n v))"
| MatchSumN_step: "i < length f \<Longrightarrow> pure_step (MatchSumN (Val (InjNV i v)) f) (App (f ! i) (Val v))"
| Let_step: "pure_step (LetE x (Val v) e) (subst x v e)"
| LetUnit_step: "pure_step (LetUnit (Val UnitV) e) e"
| LetProd_step: "pure_step (LetProd x1 x2 (Val (PairV v1 v2)) e) (subst x1 v1 (subst x2 v2 e))"
| Relabel_step: "pure_step (Relabel \<pi>1 (Val (ChanV (c,p) \<pi>2))) (Val (ChanV (c,p) (\<pi>2 \<circ> \<pi>1)))"

type_synonym ('a,'b,'v) bufs = "('b, ('a, 'v list) fmap) fmap"
type_synonym heap = "(nat,ep,nat \<times> gval) bufs"

definition push where
  "push p q x h = (case fmlookup h q of None \<Rightarrow> h | Some m \<Rightarrow> (case fmlookup m p of None \<Rightarrow> h | Some vs \<Rightarrow> fmupd q (fmupd p (vs @ [x]) m) h))"
definition popq where
  "popq p q h = (case fmlookup h q of None \<Rightarrow> None | Some m \<Rightarrow> (case fmlookup m p of Some (v # vs) \<Rightarrow> Some (v,fmupd q (fmupd p vs m) h) | _ \<Rightarrow> None))"
definition finmap where "finmap xs = fmap_of_list (zip [0..<length xs] xs)"
definition init_chans :: "nat \<Rightarrow> (nat,nat,'a) bufs" where
  "init_chans n = finmap (replicate n (finmap (replicate n [])))"
definition init_threads where "init_threads c vs = map (\<lambda>i. App (Val (vs ! i)) (Val (ChanV (c,Suc i) id))) [0..<length vs]"
definition install where "install c n h = fold (\<lambda>p. fmupd (c,p) (finmap (replicate n []))) [0..<n] h"

inductive head_step :: "expr \<Rightarrow> heap \<Rightarrow> expr \<Rightarrow> heap \<Rightarrow> expr list \<Rightarrow> bool" where
  "pure_step e f \<Longrightarrow> head_step e h f h []"
| "head_step (Send q (Val (ChanV (c,p) pi)) i (Val y)) h (Val (ChanV (c,p) pi)) (push p (c,pi q) (i,y) h) []"
| "popq (pi p) (c,q) h = Some ((i,y),h') \<Longrightarrow> head_step (Recv p (Val (ChanV (c,q) pi))) h (Val (InjNV i (PairV (ChanV (c,q) pi) y))) h' []"
| "head_step (Close (Val (ChanV (c,p) pi))) h (Val UnitV) (fmdrop (c,p) h) []"
| "(\<forall>p. fmlookup h (c,p) = None) \<Longrightarrow> head_step (Spawn (map Val vs)) h (Val (ChanV (c,0) id)) (install c (Suc (length vs)) h) (init_threads c vs)"

inductive ctx1 :: "(expr \<Rightarrow> expr) \<Rightarrow> bool" where
  "ctx1 (\<lambda>x. App x e)"
| "ctx1 (\<lambda>x. App (Val v) x)"
| "ctx1 (\<lambda>x. PairE x e)"
| "ctx1 (\<lambda>x. PairE (Val v) x)"
| "ctx1 (\<lambda>x. Inj b x)"
| "ctx1 (\<lambda>x. UApp x e)"
| "ctx1 (\<lambda>x. UApp (Val v) x)"
| "ctx1 (\<lambda>x. Send p x i e)"
| "ctx1 (\<lambda>x. Send p (Val v) i x)"
| "ctx1 (\<lambda>x. Recv p x)"
| "ctx1 (\<lambda>x. LetE s x e)"
| "ctx1 (\<lambda>x. LetUnit x e)"
| "ctx1 (\<lambda>x. LetProd s1 s2 x e)"
| "ctx1 (\<lambda>x. MatchVoid x)"
| "ctx1 (\<lambda>x. MatchSum x s e1 e2)"
| "ctx1 (\<lambda>x. InjN i x)"
| "ctx1 (\<lambda>x. MatchSumN x f)"
| "ctx1 (\<lambda>x. IfE x e1 e2)"
| "p < length f \<Longrightarrow> ctx1 (\<lambda>x. Spawn (f[p := x]))"
| "ctx1 (\<lambda>x. Close x)"
| "ctx1 (\<lambda>x. Relabel \<pi> x)"
inductive ctx where "ctx id" | "ctx1 k \<Longrightarrow> ctx h \<Longrightarrow> ctx (k \<circ> h)"
inductive ctx_step where "ctx k \<Longrightarrow> head_step e h e' h' ts \<Longrightarrow> ctx_step (k e) h (k e') h' ts"
inductive stepi where "ctx_step e h e' h' ts \<Longrightarrow> i < length es \<Longrightarrow> es ! i = e \<Longrightarrow> stepi i es h (es[i := e'] @ ts) h'"
definition can_stepi where "can_stepi i es h \<longleftrightarrow> (\<exists>es' h'. stepi i es h es' h')"
definition step where "step es h fs j \<longleftrightarrow> (\<exists>i. stepi i es h fs j)"
inductive steps where "step es h fs j \<Longrightarrow> steps fs j gs k \<Longrightarrow> steps es h gs k" | "steps es h es h"

end
