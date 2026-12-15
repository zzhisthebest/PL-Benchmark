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

inductive WFS_am :: "(nat \<times> unit bind) list \<Rightarrow> obj_ty \<Rightarrow> bool" where
  top: "WFS_am e TTop" | nat: "WFS_am e TNat"
| var: "(x,SubB ()) \<in> set e \<Longrightarrow> WFS_am e (FVar x)"
| arrow: "WFS_am e a \<Longrightarrow> WFS_am e b \<Longrightarrow> WFS_am e (Arr a b)"
| rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> WFS_am ((x,SubB ()) # e) (opn a x)) \<Longrightarrow> WFS_am e (Mu a)"

inductive wf_am :: "(nat \<times> unit bind) list \<Rightarrow> bool" where
  empty: "wf_am []"
| sub: "wf_am e \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_am ((x,SubB ()) # e)"
| term_bind: "wf_am e \<Longrightarrow> WFS_am e t \<Longrightarrow> x \<notin> fst ` set e \<Longrightarrow> wf_am ((x,TypB t) # e)"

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

inductive posvar :: "iso_mode \<Rightarrow> nat \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  nat: "posvar m x TNat TNat"
| top: "lc a \<Longrightarrow> posvar m x a TTop" | top_flip: "lc a \<Longrightarrow> posvar m x TTop a"
| var_x: "posvar Pos x (FVar x) (FVar x)"
| var_y: "x \<noteq> y \<Longrightarrow> posvar m x (FVar y) (FVar y)"
| arr: "posvar (flip m) x b1 a1 \<Longrightarrow> posvar m x a2 b2 \<Longrightarrow> posvar m x (Arr a1 a2) (Arr b1 b2)"
| rec: "finite L \<Longrightarrow> (\<And>y. y \<notin> insert x L \<Longrightarrow> posvar m x (opn a y) (opn b y)) \<Longrightarrow>
    (\<And>y. y \<notin> insert x L \<Longrightarrow> posvar Pos y (opn a y) (opn b y)) \<Longrightarrow> posvar m x (Mu a) (Mu b)"
| rec_t: "finite L \<Longrightarrow> x \<notin> fv a \<Longrightarrow> (\<And>y. y \<notin> insert x L \<Longrightarrow> lc (opn a y)) \<Longrightarrow> posvar m x (Mu a) (Mu a)"

inductive sub_amber2 :: "(nat \<times> unit bind) list \<Rightarrow> obj_ty \<Rightarrow> obj_ty \<Rightarrow> bool" where
  nat: "wf_am e \<Longrightarrow> sub_amber2 e TNat TNat"
| top: "WFS_am e a \<Longrightarrow> wf_am e \<Longrightarrow> sub_amber2 e a TTop"
| var: "(x,SubB ()) \<in> set e \<Longrightarrow> wf_am e \<Longrightarrow> sub_amber2 e (FVar x) (FVar x)"
| arr: "sub_amber2 e b1 a1 \<Longrightarrow> sub_amber2 e a2 b2 \<Longrightarrow> sub_amber2 e (Arr a1 a2) (Arr b1 b2)"
| rec: "finite L \<Longrightarrow> (\<And>x. x \<notin> L \<Longrightarrow> sub_amber2 ((x,SubB ())#e) (opn a x) (opn b x)) \<Longrightarrow>
    (\<And>x. x \<notin> L \<Longrightarrow> posvar Pos x (Mu a) (Mu b)) \<Longrightarrow> sub_amber2 e (Mu a) (Mu b)"

fun drop_im :: "iso_mode bind \<Rightarrow> unit bind" where
  "drop_im (SubB im) = SubB ()" | "drop_im (TypB t) = TypB t"

theorem pos_esa_sound:
  "subq im cm s e a b \<Longrightarrow> sub_amber2 (map (map_prod id drop_im) e) a b"
  sorry

theorem pos_esa_complete_final:
  "sub_amber2 [] a b \<Longrightarrow> \<exists>cm s. finite s \<and> subq Pos cm s [] a b"
  sorry

end
