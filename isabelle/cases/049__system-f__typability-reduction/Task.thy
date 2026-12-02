theory Task
  imports Main
begin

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

definition SysF_TYP :: "pure_term \<Rightarrow> bool" where
  "SysF_TYP m \<longleftrightarrow> (\<exists>g t. type_assignment g m t)"

datatype su_term = Atom nat | Arr su_term su_term

primrec substitute :: "(nat \<Rightarrow> su_term) \<Rightarrow> su_term \<Rightarrow> su_term" where
  "substitute f (Atom n) = f n"
| "substitute f (Arr s t) = Arr (substitute f s) (substitute f t)"

definition LU2SemiU :: "((su_term \<times> su_term) \<times> su_term) \<Rightarrow> bool" where
  "LU2SemiU p \<longleftrightarrow> (case p of ((s,t0),t1) \<Rightarrow>
     (\<exists>f h0 h1. substitute h0 (substitute f s) = substitute f t0 \<and>
                substitute h1 (substitute f s) = substitute f t1))"

definition reduces :: "('a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool" where
  "reduces P Q \<longleftrightarrow> (\<exists>f. \<forall>x. P x \<longleftrightarrow> Q (f x))"

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition map_instance :: "(su_term \<times> su_term) \<times> su_term \<Rightarrow> pure_term" where
  "map_instance xs = PVar 0"

theorem reduction:
  "LU2SemiU x \<longleftrightarrow> SysF_TYP (map_instance x)"
  sorry

export_code map_instance checking SML

end
