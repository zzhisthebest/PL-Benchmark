theory Dislog_Execution
  imports Dislog_Syntax
begin
type_synonym heap = "(loc,storable) fmap"
type_synonym amap = "(loc,timestamp) fmap"
type_synonym 'a graph = "('a \<times> 'a) fset"
datatype 'a task_tree = Leaf 'a | Node 'a "'a task_tree" "'a task_tree"
fun frontier where "frontier (Leaf x) = {x}" | "frontier (Node t a b) = frontier a \<union> frontier b"
fun is_leaf where "is_leaf (Leaf t) = True" | "is_leaf (Node t a b) = False"
definition vertices where "vertices g = fst ` fset g \<union> snd ` fset g"
definition graph_fork where "graph_fork g t u v = finsert (t,u) (finsert (t,v) g)"
definition graph_join where "graph_join g t u v = finsert (u,v) (finsert (t,v) g)"
abbreviation reachable where "reachable g x y \<equiv> (x,y) \<in> (fset g)\<^sup>*"
fun eval_int :: "int_op \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
 "eval_int IntAdd x y=x+y" | "eval_int IntMul x y=x*y" | "eval_int IntSub x y=x-y"
| "eval_int IntDiv x y=x div y" | "eval_int IntMod x y=x mod y" | "eval_int IntMin x y=min x y" | "eval_int IntMax x y=max x y"
fun eval_cmp :: "int_cmp \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where "eval_cmp IntLt x y=(x<y)" | "eval_cmp IntLe x y=(x\<le>y)" | "eval_cmp IntGt x y=(x>y)" | "eval_cmp IntGe x y=(x\<ge>y)"
fun eval_prim where "eval_prim (PrimBoolOp opn) (DVBool x) (DVBool y) = Some (DVBool (case opn of BoolAnd \<Rightarrow> x \<and> y | BoolOr \<Rightarrow> x \<or> y))"
| "eval_prim (PrimIntOp opn) (DVInt x) (DVInt y) = Some (DVInt (eval_int opn x y))"
| "eval_prim (PrimIntCmp opn) (DVInt x) (DVInt y) = Some (DVBool (eval_cmp opn x y))"
| "eval_prim PrimEq x y = Some (DVBool (x=y))" | "eval_prim p x y = None"
abbreviation loc_term where "loc_term l \<equiv> DVal (DVLoc l)"
abbreviation int_term where "int_term n \<equiv> DVal (DVInt n)"
inductive head_step :: "timestamp graph \<Rightarrow> timestamp \<Rightarrow> heap \<Rightarrow> amap \<Rightarrow> expr \<Rightarrow> heap \<Rightarrow> amap \<Rightarrow> expr \<Rightarrow> bool" where
  HeadIf: "head_step g t h a (DIf (DVal (DVBool b)) x y) h a (if b then x else y)"
| HeadLet: "head_step g t h a (DLet x (DVal v) e) h a (subst_b x v e)"
| HeadCall: "length args=length vs \<Longrightarrow> locs_expr body={} \<Longrightarrow> f=DVCode (DLam self args body) \<Longrightarrow> head_step g t h a (DCall (DVal f) (map DVal vs)) h a (substs (zip (self#args) (f#vs)) body)"
| HeadCallClo: "fmlookup h l=Some (DSClo self args body) \<Longrightarrow> length args=length vs \<Longrightarrow> head_step g t h a (DCall (loc_term l) (map DVal vs)) h a (substs (zip (self#args) (DVLoc l#vs)) body)"
| HeadCallPrim: "eval_prim p v w=Some u \<Longrightarrow> head_step g t h a (DCallPrim p (DVal v) (DVal w)) h a (DVal u)"
| HeadFunc: "fmlookup h l=None \<Longrightarrow> fmlookup a l=None \<Longrightarrow> head_step g t h a (DClo (DLam self args body)) (fmupd l (DSClo self args body) h) (fmupd l t a) (loc_term l)"
| HeadAlloc: "0<n \<Longrightarrow> fmlookup h l=None \<Longrightarrow> fmlookup a l=None \<Longrightarrow> head_step g t h a (DAlloc (int_term n) (DVal v)) (fmupd l (DSBlock (replicate (nat n) v)) h) (fmupd l t a) (loc_term l)"
| HeadLoad: "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> 0\<le>i \<Longrightarrow> i<int (length bs) \<Longrightarrow> head_step g t h a (DLoad (loc_term l) (int_term i)) h a (DVal (bs!nat i))"
| HeadStore: "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> 0\<le>i \<Longrightarrow> i<int (length bs) \<Longrightarrow> head_step g t h a (DStore (loc_term l) (int_term i) (DVal v)) (fmupd l (DSBlock (bs[nat i:=v])) h) a (DVal DVUnit)"
| HeadProd: "fmlookup h l=None \<Longrightarrow> fmlookup a l=None \<Longrightarrow> head_step g t h a (DProd (DVal v) (DVal w)) (fmupd l (DSProd v w) h) (fmupd l t a) (loc_term l)"
| HeadProj: "fmlookup h l=Some (DSProd v w) \<Longrightarrow> head_step g t h a (if b then DFst (loc_term l) else DSnd (loc_term l)) h a (DVal (if b then v else w))"
| HeadLength: "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> head_step g t h a (DLength (loc_term l)) h a (int_term (int (length bs)))"
| HeadCAS: "0\<le>i \<Longrightarrow> i<int (length bs) \<Longrightarrow> fmlookup h l=Some (DSBlock bs) \<Longrightarrow> b=(v=bs!nat i) \<Longrightarrow> head_step g t h a (DCAS (loc_term l) (int_term i) (DVal v) (DVal w)) (if b then fmupd l (DSBlock (bs[nat i:=w])) h else h) a (DVal (DVBool b))"
| HeadFold: "head_step g t h a (DFold (DVal v)) h a (DVal (DVFold v))"
| HeadUnfoldFold: "head_step g t h a (DUnfold (DVal (DVFold v))) h a (DVal v)"
| HeadIn: "fmlookup h l=None \<Longrightarrow> fmlookup a l=None \<Longrightarrow> head_step g t h a (if b then DInL (DVal v) else DInR (DVal v)) (fmupd l (if b then DSInL v else DSInR v) h) (fmupd l t a) (loc_term l)"
| HeadCase: "fmlookup h l=Some (if b then DSInL v else DSInR w) \<Longrightarrow> head_step g t h a (DCase (loc_term l) xl el xr er) h a (if b then subst_b xl v el else subst_b xr w er)"

type_synonym cfg = "heap \<times> amap \<times> timestamp graph \<times> timestamp task_tree \<times> expr"
inductive sched_step :: "cfg \<Rightarrow> cfg \<Rightarrow> bool" where
  "head_step g t h a e h' a' e' \<Longrightarrow> sched_step (h,a,g,Leaf t,e) (h',a',g,Leaf t,e')"
| "u \<notin> vertices g \<Longrightarrow> v \<notin> vertices g \<Longrightarrow> u\<noteq>v \<Longrightarrow> sched_step (h,a,g,Leaf t,DPar (DVal x) (DVal y)) (h,a,graph_fork g t u v,Node t (Leaf u) (Leaf v),DRunPar (DCall (DVal x) [DVal DVUnit]) (DCall (DVal y) [DVal DVUnit]))"
| "fmlookup h l=None \<Longrightarrow> fmlookup a l=None \<Longrightarrow> sched_step (h,a,g,Node t (Leaf u) (Leaf v),DRunPar (DVal x) (DVal y)) (fmupd l (DSProd x y) h,fmupd l t a,graph_join g u v t,Leaf t,loc_term l)"
inductive step :: "cfg \<Rightarrow> cfg \<Rightarrow> bool" where
  "sched_step c d \<Longrightarrow> step c d"
| "step (h,a,g,t,e) (h',a',g',t',e') \<Longrightarrow> step (h,a,g,t,fill_item k e) (h',a',g',t',fill_item k e')"
| "step (h,a,g,u,x) (h',a',g',u',x') \<Longrightarrow> step (h,a,g,Node t u v,DRunPar x y) (h',a',g',Node t u' v,DRunPar x' y)"
| "step (h,a,g,v,y) (h',a',g',v',y') \<Longrightarrow> step (h,a,g,Node t u v,DRunPar x y) (h',a',g',Node t u v',DRunPar x y')"
inductive oob where
  "\<not>(0<i) \<Longrightarrow> oob h (DAlloc (int_term i) (DVal v))"
| "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> \<not>(0\<le>i \<and> i<int (length bs)) \<Longrightarrow> oob h (DLoad (loc_term l) (int_term i))"
| "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> \<not>(0\<le>i \<and> i<int (length bs)) \<Longrightarrow> oob h (DCAS (loc_term l) (int_term i) (DVal v) (DVal w))"
| "fmlookup h l=Some (DSBlock bs) \<Longrightarrow> \<not>(0\<le>i \<and> i<int (length bs)) \<Longrightarrow> oob h (DStore (loc_term l) (int_term i) (DVal v))"
inductive reducible where
  "sched_step (h,a,g,t,e) d \<Longrightarrow> reducible b h a g t e"
| "oob h e \<Longrightarrow> reducible True h a g (Leaf t) e"
| "reducible b h a g t e \<Longrightarrow> reducible b h a g t (fill_item k e)"
| "\<not>is_val x \<or> \<not>is_val y \<Longrightarrow> (\<not>is_val x \<longrightarrow> reducible b h a g u x) \<Longrightarrow> (\<not>is_val y \<longrightarrow> reducible b h a g v y) \<Longrightarrow> reducible b h a g (Node t u v) (DRunPar x y)"
definition all_abef where "all_abef g a t ls = (\<forall>l\<in>ls. \<exists>u. fmlookup a l=Some u \<and> reachable g u t)"
inductive disentangled where
  "all_abef g a t (locs_expr e) \<Longrightarrow> disentangled g a (Leaf t) e"
| "disentangled g a (Node t u v) e \<Longrightarrow> (\<forall>w\<in>frontier u \<union> frontier v. all_abef g a w (locs_ctx k)) \<Longrightarrow> disentangled g a (Node t u v) (fill_item k e)"
| "disentangled g a u x \<Longrightarrow> disentangled g a v y \<Longrightarrow> disentangled g a (Node t u v) (DRunPar x y)"
definition safe where
  "safe b h a g t e = ((is_val e \<and> is_leaf t) \<or> reducible b h a g t e)"
definition always_safe_and_disentangled where
  "always_safe_and_disentangled b e =
   (\<forall>t0 h a g t e'. rtranclp step
      (fmempty,fmempty,finsert (t0,t0) fempty,Leaf t0,e) (h,a,g,t,e') \<longrightarrow>
      safe b h a g t e' \<and> disentangled g a t e')"
end
