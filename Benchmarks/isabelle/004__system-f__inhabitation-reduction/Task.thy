theory Task
  imports Main
begin

datatype h10c = One nat | Plus nat nat nat | Mult nat nat nat

fun h10c_sem :: "h10c \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "h10c_sem (One x) f = (f x = 1)"
| "h10c_sem (Plus x y z) f = (f x + f y = f z)"
| "h10c_sem (Mult x y z) f = (f x * f y = f z)"

definition H10C_SAT :: "h10c list \<Rightarrow> bool" where
  "H10C_SAT cs \<longleftrightarrow> (\<exists>f. \<forall>c \<in> set cs. h10c_sem c f)"

datatype pure_term = PVar nat | PApp pure_term pure_term | PAbs pure_term
datatype poly_type = TVar nat | TArr poly_type poly_type | TAll poly_type
type_synonym environment = "poly_type list"

fun scons :: "'a \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "scons a f 0 = a"
| "scons a f (Suc n) = f n"

primrec ren_poly_type :: "(nat \<Rightarrow> nat) \<Rightarrow> poly_type \<Rightarrow> poly_type" where
  "ren_poly_type f (TVar i) = TVar (f i)"
| "ren_poly_type f (TArr s t) = TArr (ren_poly_type f s) (ren_poly_type f t)"
| "ren_poly_type f (TAll s) = TAll (ren_poly_type (scons 0 (Suc \<circ> f)) s)"

primrec subst_poly_type :: "(nat \<Rightarrow> poly_type) \<Rightarrow> poly_type \<Rightarrow> poly_type" where
  "subst_poly_type f (TVar i) = f i"
| "subst_poly_type f (TArr s t) = TArr (subst_poly_type f s) (subst_poly_type f t)"
| "subst_poly_type f (TAll s) = TAll (subst_poly_type (scons (TVar 0) (ren_poly_type Suc \<circ> f)) s)"

inductive type_assignment :: "environment \<Rightarrow> pure_term \<Rightarrow> poly_type \<Rightarrow> bool" where
  var: "x < length g \<Longrightarrow> g ! x = t \<Longrightarrow> type_assignment g (PVar x) t"
| app: "type_assignment g m (TArr s t) \<Longrightarrow> type_assignment g n s \<Longrightarrow> type_assignment g (PApp m n) t"
| abs: "type_assignment (s # g) m t \<Longrightarrow> type_assignment g (PAbs m) (TArr s t)"
| inst: "type_assignment g m (TAll s) \<Longrightarrow> type_assignment g m (subst_poly_type (scons t TVar) s)"
| gen: "type_assignment (map (ren_poly_type Suc) g) m s \<Longrightarrow> type_assignment g m (TAll s)"

definition SysF_INH :: "(environment \<times> poly_type) \<Rightarrow> bool" where
  "SysF_INH p \<longleftrightarrow> (\<exists>m. type_assignment (fst p) m (snd p))"

definition reduces :: "('a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "reduces P Q \<longleftrightarrow> (\<exists>f. \<forall>x. P x \<longleftrightarrow> Q (f x))"

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition map_instance :: "h10c list \<Rightarrow> environment \<times> poly_type" where
  "map_instance xs = ([], TVar 0)"

theorem reduction:
  "H10C_SAT x \<longleftrightarrow> SysF_INH (map_instance x)"
  sorry

export_code map_instance checking SML

end
