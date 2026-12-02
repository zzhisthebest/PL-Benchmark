theory Task
  imports Main
begin

datatype obj_ty = TTop | TNat | BVar nat | FVar nat | Mu obj_ty | Arr obj_ty obj_ty

fun open_rec :: "nat \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> obj_ty" where
  "open_rec k u TTop = TTop" | "open_rec k u TNat = TNat"
| "open_rec k u (BVar j) = (if k=j then u else BVar j)"
| "open_rec k u (FVar x) = FVar x"
| "open_rec k u (Arr a b) = Arr (open_rec k u a) (open_rec k u b)"
| "open_rec k u (Mu a) = Mu (open_rec (Suc k) u a)"
abbreviation opn where "opn a x \<equiv> open_rec 0 (FVar x) a"

inductive lc where
  top: "lc TTop" | base: "lc TNat" | var: "lc (FVar x)"
| arrow: "lc a \<Longrightarrow> lc b \<Longrightarrow> lc (Arr a b)"
| mu: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> lc (opn a x)) \<Longrightarrow> lc (Mu a)"

fun fv :: "obj_ty \<Rightarrow> nat set" where
  "fv TTop = {}" | "fv TNat = {}" | "fv (BVar j) = {}" | "fv (FVar x) = {x}"
| "fv (Arr a b) = fv a \<union> fv b" | "fv (Mu a) = fv a"

datatype iso_mode = Pos | Neg
datatype cmp_mode = Lt | Eq
fun flip where "flip Pos = Neg" | "flip Neg = Pos"
datatype 'a bind = SubB 'a | TypB obj_ty

inductive WFS_q :: "(nat \<times> iso_mode bind) list \<Rightarrow> obj_ty \<Rightarrow> bool" where
  top: "WFS_q e TTop" | nat: "WFS_q e TNat"
| var: "(x,SubB im) \<in> set e \<Longrightarrow> WFS_q e (FVar x)"
| arrow: "WFS_q e a \<Longrightarrow> WFS_q e b \<Longrightarrow> WFS_q e (Arr a b)"
| rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WFS_q ((x,SubB im) # e) (opn a x)) \<Longrightarrow> WFS_q e (Mu a)"

inductive wf_q :: "(nat \<times> iso_mode bind) list \<Rightarrow> bool" where
  empty: "wf_q []"
| sub: "wf_q e \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_q ((x,SubB im) # e)"
| term_bind: "wf_q e \<Longrightarrow> WFS_q e t \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_q ((x,TypB t) # e)"

fun compose_cm :: "cmp_mode \<Rightarrow> cmp_mode \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> cmp_mode option" where
  "compose_cm Lt Lt s t = Some Lt" | "compose_cm Eq Eq s t = Some Eq"
| "compose_cm Eq Lt s t = (if s={} then Some Lt else None)"
| "compose_cm Lt Eq s t = (if t={} then Some Lt else None)"

inductive subq :: "iso_mode \<Rightarrow> cmp_mode \<Rightarrow> nat set \<Rightarrow> (nat \<times> iso_mode bind) list \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  nat: "wf_q e \<Longrightarrow> subq im Eq {} e TNat TNat"
| top_eq: "wf_q e \<Longrightarrow> subq im Eq {} e TTop TTop"
| top_lt: "wf_q e \<Longrightarrow> WFS_q e a \<Longrightarrow> a \<noteq> TTop \<Longrightarrow> subq im Lt {} e a TTop"
| var_pos: "wf_q e \<Longrightarrow> (x,SubB im) \<in> set e \<Longrightarrow> subq im Eq {} e (FVar x) (FVar x)"
| var_neg: "wf_q e \<Longrightarrow> (x,SubB (flip im)) \<in> set e \<Longrightarrow> subq im Eq {x} e (FVar x) (FVar x)"
| arr: "subq (flip im) c1 s e b1 a1 \<Longrightarrow> subq im c2 t e a2 b2 \<Longrightarrow> compose_cm c1 c2 s t = Some cm
  \<Longrightarrow> subq im cm (s \<union> t) e (Arr a1 a2) (Arr b1 b2)"
| rec_lt: "finite L \<Longrightarrow> finite s \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> subq im Lt s ((x,SubB im)#e) (opn a x) (opn b x))
  \<Longrightarrow> subq im Lt s e (Mu a) (Mu b)"
| rec_eq: "finite L \<Longrightarrow> finite s \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> subq im Eq s ((x,SubB im)#e) (opn a x) (opn b x))
  \<Longrightarrow> subq im Eq s e (Mu a) (Mu b)"
| rec_in: "finite L \<Longrightarrow> finite s \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> subq im Eq (insert x s) ((x,SubB im)#e) (opn a x) (opn b x))
  \<Longrightarrow> subq im Eq (s \<union> fv a) e (Mu a) (Mu b)"
| proper: "subq im cm s e a b \<Longrightarrow> s=t \<Longrightarrow> subq im cm t e a b"

datatype tm = EB nat | EF nat | AbsT obj_ty tm | App tm tm | ENat | Unfold obj_ty tm | Fold obj_ty tm
fun open_e where
  "open_e k f (EB i) = (if k=i then f else EB i)"
| "open_e k f (EF x) = EF x"
| "open_e k f (AbsT t e) = AbsT t (open_e (Suc k) f e)"
| "open_e k f (App a b) = App (open_e k f a) (open_e k f b)"
| "open_e k f ENat = ENat"
| "open_e k f (Unfold t e) = Unfold t (open_e k f e)"
| "open_e k f (Fold t e) = Fold t (open_e k f e)"
inductive expr where
  lc_fvar: "expr (EF x)"
| lc_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> expr (open_e 0 (EF x) e)) \<Longrightarrow> lc t \<Longrightarrow> expr (AbsT t e)"
| lc_app: "expr a \<Longrightarrow> expr b \<Longrightarrow> expr (App a b)"
| lc_nat: "expr ENat"
| lc_unfold: "lc t \<Longrightarrow> expr e \<Longrightarrow> expr (Unfold t e)"
| lc_fold: "lc t \<Longrightarrow> expr e \<Longrightarrow> expr (Fold t e)"

inductive typing where
  typing_nat: "wf_q g \<Longrightarrow> typing g ENat TNat"
| typing_var: "wf_q g \<Longrightarrow> (x,TypB t) \<in> set g \<Longrightarrow> typing g (EF x) t"
| typing_abs: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> typing ((x,TypB a)#g) (open_e 0 (EF x) e) b) \<Longrightarrow> typing g (AbsT a e) (Arr a b)"
| typing_app: "typing g e (Arr a b) \<Longrightarrow> typing g f a \<Longrightarrow> typing g (App e f) b"
| typing_fold: "typing g e (open_rec 0 (Mu a) a) \<Longrightarrow> WFS_q g (Mu a) \<Longrightarrow> typing g (Fold (Mu a) e) (Mu a)"
| typing_unfold: "typing g e (Mu a) \<Longrightarrow> typing g (Unfold (Mu a) e) (open_rec 0 (Mu a) a)"
| typing_sub: "typing g e a \<Longrightarrow> subq Pos cm evs g a b \<Longrightarrow> typing g e b"

inductive is_val where
  value_abs: "expr (AbsT t e) \<Longrightarrow> is_val (AbsT t e)"
| value_nat: "is_val ENat"
| value_fold: "lc t \<Longrightarrow> is_val e \<Longrightarrow> is_val (Fold t e)"
inductive step where
  beta: "expr (AbsT t e) \<Longrightarrow> is_val v \<Longrightarrow> step (App (AbsT t e) v) (open_e 0 v e)"
| app1: "expr f \<Longrightarrow> step e e' \<Longrightarrow> step (App e f) (App e' f)"
| app2: "is_val v \<Longrightarrow> step f f' \<Longrightarrow> step (App v f) (App v f')"
| fld: "is_val v \<Longrightarrow> lc t \<Longrightarrow> lc s \<Longrightarrow> step (Unfold s (Fold t v)) v"
| fold_s: "step e e' \<Longrightarrow> lc t \<Longrightarrow> step (Fold t e) (Fold t e')"
| unfold_s: "step e e' \<Longrightarrow> lc t \<Longrightarrow> step (Unfold t e) (Unfold t e')"

theorem preservation: "typing [] e t \<Longrightarrow> step e e' \<Longrightarrow> typing [] e' t"
  sorry

theorem progress: "typing [] e t \<Longrightarrow> is_val e \<or> (\<exists>e'. step e e')"
  sorry

end
