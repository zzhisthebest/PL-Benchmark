theory Kernel_Fsub
  imports Main
begin

datatype obj_ty = TNat | TTop | BVar nat | FVar nat | Arr obj_ty obj_ty | AllT obj_ty obj_ty
                | Mu obj_ty | Label nat obj_ty | RNil | RCons nat obj_ty obj_ty

fun open_rec :: "nat \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> obj_ty" where
  "open_rec k u TNat = TNat" | "open_rec k u TTop = TTop"
| "open_rec k u (BVar i) = (if k=i then u else BVar i)"
| "open_rec k u (FVar x) = FVar x"
| "open_rec k u (Arr a b) = Arr (open_rec k u a) (open_rec k u b)"
| "open_rec k u (AllT a b) = AllT (open_rec k u a) (open_rec (Suc k) u b)"
| "open_rec k u (Mu a) = Mu (open_rec (Suc k) u a)"
| "open_rec k u (Label i a) = Label i (open_rec k u a)"
| "open_rec k u RNil = RNil"
| "open_rec k u (RCons i a b) = RCons i (open_rec k u a) (open_rec k u b)"
abbreviation opn where "opn a u \<equiv> open_rec 0 u a"
abbreviation fresh_open where "fresh_open a x \<equiv> opn a (FVar x)"

fun rt_type where "rt_type RNil = True" | "rt_type (RCons i a b) = True" | "rt_type _ = False"
datatype binding = BindSub obj_ty | BindTyp obj_ty
type_synonym env = "(nat \<times> binding) list"
fun tlookup where
  "tlookup j (RCons i a b) = (if i=j then Some a else tlookup j b)" | "tlookup j _ = None"
fun labels where "labels (RCons i a b) = insert i (labels b)" | "labels _ = {}"

inductive WF :: "env \<Rightarrow> obj_ty \<Rightarrow> bool" where
  top: "WF e TTop" | nat: "WF e TNat"
| var: "(x, BindSub u) \<in> set e \<Longrightarrow> WF e (FVar x)"
| arr: "WF e a \<Longrightarrow> WF e b \<Longrightarrow> WF e (Arr a b)"
| all: "WF e a \<Longrightarrow> finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub a)#e) (fresh_open b x)) \<Longrightarrow> WF e (AllT a b)"
| rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub TTop)#e) (fresh_open a x)) \<Longrightarrow>
    (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub TTop)#e) (opn a (Label x (fresh_open a x)))) \<Longrightarrow> WF e (Mu a)"
| label: "WF e a \<Longrightarrow> WF e (Label x a)"
| nil: "WF e RNil"
| cons: "WF e a \<Longrightarrow> WF e b \<Longrightarrow> rt_type b \<Longrightarrow> i \<notin> labels b \<Longrightarrow> WF e (RCons i a b)"

inductive wf_env :: "env \<Rightarrow> bool" where
  empty: "wf_env []"
| sub: "wf_env e \<Longrightarrow> WF e t \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_env ((x,BindSub t)#e)"
| term_bind: "wf_env e \<Longrightarrow> WF e t \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_env ((x,BindTyp t)#e)"

inductive sub :: "env \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  nat: "wf_env e \<Longrightarrow> sub e TNat TNat"
| var: "wf_env e \<Longrightarrow> WF e (FVar x) \<Longrightarrow> sub e (FVar x) (FVar x)"
| top: "wf_env e \<Longrightarrow> WF e a \<Longrightarrow> sub e a TTop"
| trans_var: "(x,BindSub u) \<in> set e \<Longrightarrow> sub e u t \<Longrightarrow> sub e (FVar x) t"
| arr: "sub e b1 a1 \<Longrightarrow> sub e a2 b2 \<Longrightarrow> sub e (Arr a1 a2) (Arr b1 b2)"
| all: "sub e s1 s2 \<Longrightarrow> sub e s2 s1 \<Longrightarrow> finite L \<Longrightarrow>
  (\<And>x. x \<notin> L \<Longrightarrow> sub ((x,BindSub s2)#e) (fresh_open t1 x) (fresh_open t2 x))
  \<Longrightarrow> sub e (AllT s1 t1) (AllT s2 t2)"
| rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub TTop)#e) (fresh_open a x))
  \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WF ((x,BindSub TTop)#e) (fresh_open b x)) \<Longrightarrow>
  (\<And>x. x \<notin> L \<Longrightarrow> sub ((x,BindSub TTop)#e) (opn a (Label x (fresh_open a x))) (opn b (Label x (fresh_open b x))))
  \<Longrightarrow> sub e (Mu a) (Mu b)"
| label: "sub e a b \<Longrightarrow> sub e (Label x a) (Label x b)"
| record_sub: "wf_env e \<Longrightarrow> rt_type a \<Longrightarrow> rt_type b \<Longrightarrow> labels b \<subseteq> labels a \<Longrightarrow>
  WF e a \<Longrightarrow> WF e b \<Longrightarrow> (\<And>i t u. tlookup i a = Some t \<Longrightarrow> tlookup i b = Some u \<Longrightarrow> sub e t u)
  \<Longrightarrow> sub e a b"

end
