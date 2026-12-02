theory Task
  imports Main
begin

datatype sty = SAtom nat | SArr sty sty
datatype tm = Var nat | App tm tm | Lam sty tm

inductive stlc :: "sty list \<Rightarrow> tm \<Rightarrow> sty \<Rightarrow> bool" where
  stlc_var: "x < length g \<Longrightarrow> g ! x = t \<Longrightarrow> stlc g (Var x) t"
| stlc_app: "stlc g m (SArr s t) \<Longrightarrow> stlc g n s \<Longrightarrow> stlc g (App m n) t"
| stlc_lam: "stlc (s # g) m t \<Longrightarrow> stlc g (Lam (SArr s t) m) (SArr s t)"

datatype nity = NIAtom nat | NIArr "nity list" nity
type_synonym environment = "nity list list"

inductive ssim :: "sty \<Rightarrow> nity \<Rightarrow> bool" where
  ssim_atom: "ssim (SAtom x) (NIAtom x)"
| ssim_arr: "(\<And>c. c \<in> set (a # u) \<Longrightarrow> ssim s c) \<Longrightarrow> ssim t b \<Longrightarrow>
    ssim (SArr s t) (NIArr (a # u) b)"

definition lookup :: "environment \<Rightarrow> nat \<Rightarrow> nity list" where
  "lookup g x = (if x < length g then g ! x else [])"

inductive perm :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  empty: "perm [] []"
| skip: "perm l r \<Longrightarrow> perm (x # l) (x # r)"
| swap: "perm (y # x # l) (x # y # l)"
| trans: "perm l m \<Longrightarrow> perm m r \<Longrightarrow> perm l r"

definition sty_permutation :: "environment list \<Rightarrow> environment list \<Rightarrow> bool" where
  "sty_permutation gs ds \<longleftrightarrow> (\<forall>x. perm (concat (map (\<lambda>g. lookup g x) gs))
                                     (concat (map (\<lambda>d. lookup d x) ds)))"

inductive nitlc :: "environment \<Rightarrow> tm \<Rightarrow> nity \<Rightarrow> bool" where
  nitlc_var: "ssim t a \<Longrightarrow> a \<in> set (lookup g x) \<Longrightarrow> nitlc g (Var x) a"
| nitlc_app: "sty_permutation [g] (g' # ds) \<Longrightarrow> nitlc g' m (NIArr u a) \<Longrightarrow>
    list_all2 (\<lambda>b d. nitlc d n b) u ds \<Longrightarrow> nitlc g (App m n) a"
| nitlc_lam: "ssim t (NIArr u a) \<Longrightarrow> nitlc (u # g) m a \<Longrightarrow> nitlc g (Lam t m) (NIArr u a)"
  monos list_all2_mono

theorem nitlc_type_inference:
  "stlc g0 m t \<Longrightarrow> \<exists>g a. nitlc g m a \<and>
    list_all2 (\<lambda>s u. u \<noteq> [] \<and> (\<forall>c \<in> set u. ssim s c)) g0 g \<and> ssim t a"
  sorry

end
