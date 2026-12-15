theory Task
  imports Main
begin

typedecl qsort
datatype 'g tm =
 a_TyUnit
| a_TmUnit
| a_Pi 'g "'g tm" "'g tm"
| a_Abs 'g "'g tm" "'g tm"
| a_App "'g tm" 'g "'g tm"
| a_Type qsort
| a_Var_b nat
| a_Var_f nat
| a_CEq 'g "'g tm" "'g tm" 'g "'g tm"
| a_Refl
| a_Transp "'g tm" "'g tm"
| a_T 'g "'g tm"
| a_Box 'g "'g tm"
| a_Unbox 'g "'g tm"
| a_SSigma 'g "'g tm" "'g tm"
| a_SPair "'g tm" 'g "'g tm"
| a_Proj1 'g "'g tm"
| a_Proj2 'g "'g tm"
| a_Bool
| a_True
| a_False
| a_If "'g tm" "'g tm" "'g tm"

fun open_rec where
 "open_rec k a5 a_TyUnit = a_TyUnit"
| "open_rec k a5 a_TmUnit = a_TmUnit"
| "open_rec k a5 (a_Pi psi A B) = a_Pi psi (open_rec k a5 A) (open_rec (Suc k) a5 B)"
| "open_rec k a5 (a_Abs psi A a) = a_Abs psi (open_rec k a5 A) (open_rec (Suc k) a5 a)"
| "open_rec k a5 (a_App a psi b) = a_App (open_rec k a5 a) psi (open_rec k a5 b)"
| "open_rec k a5 (a_Type s) = a_Type s"
| "open_rec k a5 (a_Var_b idx) = (if idx < k then a_Var_b idx else if idx = k then a5 else a_Var_b (idx - 1))"
| "open_rec k a5 (a_Var_f x) = a_Var_f x"
| "open_rec k a5 (a_CEq psi a b psi0 A) = a_CEq psi (open_rec k a5 a) (open_rec k a5 b) psi0 (open_rec k a5 A)"
| "open_rec k a5 a_Refl = a_Refl"
| "open_rec k a5 (a_Transp a b) = a_Transp (open_rec k a5 a) (open_rec k a5 b)"
| "open_rec k a5 (a_T psi A) = a_T psi (open_rec k a5 A)"
| "open_rec k a5 (a_Box psi a) = a_Box psi (open_rec k a5 a)"
| "open_rec k a5 (a_Unbox psi a) = a_Unbox psi (open_rec k a5 a)"
| "open_rec k a5 (a_SSigma psi A B) = a_SSigma psi (open_rec k a5 A) (open_rec (Suc k) a5 B)"
| "open_rec k a5 (a_SPair a psi b) = a_SPair (open_rec k a5 a) psi (open_rec k a5 b)"
| "open_rec k a5 (a_Proj1 psi a) = a_Proj1 psi (open_rec k a5 a)"
| "open_rec k a5 (a_Proj2 psi a) = a_Proj2 psi (open_rec k a5 a)"
| "open_rec k a5 a_Bool = a_Bool"
| "open_rec k a5 a_True = a_True"
| "open_rec k a5 a_False = a_False"
| "open_rec k a5 (a_If a b0 b1) = a_If (open_rec k a5 a) (open_rec k a5 b0) (open_rec k a5 b1)"
abbreviation open_tm_wrt_tm where "open_tm_wrt_tm a u \<equiv> open_rec 0 u a"

inductive lc_tm :: "'g tm \<Rightarrow> bool" where
  lc_a_TyUnit: "(lc_tm a_TyUnit)"
| lc_a_TmUnit: "(lc_tm a_TmUnit)"
| lc_a_Pi: "(lc_tm A) \<Longrightarrow> ( \<forall>x. lc_tm ( open_tm_wrt_tm B (a_Var_f x) ) ) \<Longrightarrow> (lc_tm (a_Pi psi A B))"
| lc_a_Abs: "(lc_tm A) \<Longrightarrow> ( \<forall>x. lc_tm ( open_tm_wrt_tm a (a_Var_f x) ) ) \<Longrightarrow> (lc_tm (a_Abs psi A a))"
| lc_a_App: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_App a psi b))"
| lc_a_Type: "(lc_tm (a_Type s))"
| lc_a_Var_f: "(lc_tm (a_Var_f x))"
| lc_a_CEq: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm A) \<Longrightarrow> (lc_tm (a_CEq psi a b psi0 A))"
| lc_a_Refl: "(lc_tm a_Refl)"
| lc_a_Transp: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_Transp a b))"
| lc_a_T: "(lc_tm A) \<Longrightarrow> (lc_tm (a_T psi A))"
| lc_a_Box: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Box psi a))"
| lc_a_Unbox: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Unbox psi a))"
| lc_a_SSigma: "(lc_tm A) \<Longrightarrow> ( \<forall>x. lc_tm ( open_tm_wrt_tm B (a_Var_f x) ) ) \<Longrightarrow> (lc_tm (a_SSigma psi A B))"
| lc_a_SPair: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_SPair a psi b))"
| lc_a_Proj1: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Proj1 psi a))"
| lc_a_Proj2: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Proj2 psi a))"
| lc_a_Bool: "(lc_tm a_Bool)"
| lc_a_True: "(lc_tm a_True)"
| lc_a_False: "(lc_tm a_False)"
| lc_a_If: "(lc_tm a) \<Longrightarrow> (lc_tm b0) \<Longrightarrow> (lc_tm b1) \<Longrightarrow> (lc_tm (a_If a b0 b1))"

abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"
definition labels where "labels g = map (\<lambda>(x,(p,a)). (x,p)) g"
fun Value where
  "Value (a_SPair _ _ _) = True"
| "Value (a_SSigma _ _ _) = True"
| "Value (a_Pi _ _ _) = True"
| "Value (a_Abs _ _ _) = True"
| "Value (a_Type _) = True"
| "Value (a_CEq _ _ _ _ _) = True"
| "Value (a_Refl) = True"
| "Value (a_Box _ _) = True"
| "Value (a_T _ _) = True"
| "Value (a_TyUnit) = True"
| "Value (a_TmUnit) = True"
| "Value (a_Bool) = True"
| "Value (a_True) = True"
| "Value (a_False) = True"
| "Value _ = False"

locale calculus =
 fixes sort_ax rule_eq rule_t :: "qsort \<Rightarrow> qsort \<Rightarrow> bool"
   and rule_pi rule_sig :: "qsort \<Rightarrow> qsort \<Rightarrow> qsort \<Rightarrow> bool"
   and rule_unit rule_bool :: "qsort \<Rightarrow> bool"
 assumes sort_regularity: "\<exists>s2. sort_ax s1 s2"
begin

inductive GDefEq :: "(nat \<times> 'g::lattice) list \<Rightarrow> 'g::lattice \<Rightarrow> 'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" and CGDefEq :: "(nat \<times> 'g::lattice) list \<Rightarrow> 'g::lattice \<Rightarrow> 'g::lattice \<Rightarrow> 'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" where
  GE_Var: "uniq P \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> binds x psi0 P \<Longrightarrow> GDefEq P psi (a_Var_f x) (a_Var_f x)"
| GE_Type: "uniq P \<Longrightarrow> GDefEq P psi (a_Type s) (a_Type s)"
| GE_Sym: "GDefEq P psi a b \<Longrightarrow> GDefEq P psi b a"
| GE_Trans: "GDefEq P psi a b0 \<Longrightarrow> GDefEq P psi b0 b \<Longrightarrow> GDefEq P psi a b"
| GE_App: "GDefEq P psi b0 b1 \<Longrightarrow> CGDefEq P psi psi0 a0 a1 \<Longrightarrow> GDefEq P psi (a_App b0 psi0 a0) (a_App b1 psi0 a1)"
| GE_Abs: "lc_tm A0 \<Longrightarrow> lc_tm A1 \<Longrightarrow> ( \<forall>x. x \<notin> set L \<longrightarrow> GDefEq ((x,psi0) # P) psi ( open_tm_wrt_tm b0 (a_Var_f x) ) ( open_tm_wrt_tm b1 (a_Var_f x) ) ) \<Longrightarrow> GDefEq P psi (a_Abs psi0 A0 b0) (a_Abs psi0 A1 b1)"
| GE_Pi: "GDefEq P psi A0 A1 \<Longrightarrow> ( \<forall>x. x \<notin> set L \<longrightarrow> GDefEq ((x,psi0) # P) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) \<Longrightarrow> GDefEq P psi (a_Pi psi0 A0 B0) (a_Pi psi0 A1 B1)"
| GE_AppAbs: "GDefEq P psi a (a_Abs psi0 A a0) \<Longrightarrow> CGDefEq P psi psi0 b0 b1 \<Longrightarrow> GDefEq P psi (a_App a psi0 b0) (open_tm_wrt_tm a0 b1 )"
| GE_Refl: "uniq P \<Longrightarrow> GDefEq P psi a_Refl a_Refl"
| GE_Transp: "GDefEq P psi a0 a1 \<Longrightarrow> GDefEq P psi b0 b1 \<Longrightarrow> GDefEq P psi (a_Transp a0 b0) (a_Transp a1 b1)"
| GE_CEq: "lc_tm A0 \<Longrightarrow> lc_tm A1 \<Longrightarrow> GDefEq P psi a0 a1 \<Longrightarrow> GDefEq P psi b0 b1 \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi (a_CEq psi0 a0 b0 psi1 A0) (a_CEq psi0 a1 b1 psi1 A1)"
| GE_TranspRefl: "GDefEq P psi a0 a_Refl \<Longrightarrow> GDefEq P psi b0 b1 \<Longrightarrow> GDefEq P psi (a_Transp a0 b0) b1"
| GE_T: "GDefEq P psi A B \<Longrightarrow> GDefEq P psi (a_T psi0 A) (a_T psi0 B)"
| GE_Box: "CGDefEq P psi psi0 a b \<Longrightarrow> GDefEq P psi (a_Box psi0 a) (a_Box psi0 b)"
| GE_Unbox: "GDefEq P psi a b \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi (a_Unbox psi0 a) (a_Unbox psi0 b)"
| GE_UnboxBox: "GDefEq P psi a (a_Box psi0 b) \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi (a_Unbox psi0 a) b"
| GE_Proj1Cong: "GDefEq P psi a0 a1 \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi (a_Proj1 psi0 a0) (a_Proj1 psi0 a1)"
| GE_Proj2Cong: "GDefEq P psi a0 a1 \<Longrightarrow> GDefEq P psi (a_Proj2 psi0 a0) (a_Proj2 psi0 a1)"
| GE_Proj1Beta: "GDefEq P psi b (a_SPair a1 psi0 a2) \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi (a_Proj1 psi0 b) a1"
| GE_Proj2Beta: "GDefEq P psi b (a_SPair a1 psi0 a2) \<Longrightarrow> GDefEq P psi (a_Proj2 psi0 b) a2"
| GE_SPair: "CGDefEq P psi psi0 a0 a1 \<Longrightarrow> GDefEq P psi b0 b1 \<Longrightarrow> GDefEq P psi (a_SPair a0 psi0 b0) (a_SPair a1 psi0 b1)"
| GE_SSigma: "GDefEq P psi A0 A1 \<Longrightarrow> ( \<forall>x. x \<notin> set L \<longrightarrow> GDefEq ((x,psi0) # P) psi ( open_tm_wrt_tm B0 (a_Var_f x) ) ( open_tm_wrt_tm B1 (a_Var_f x) ) ) \<Longrightarrow> GDefEq P psi (a_SSigma psi0 A0 B0) (a_SSigma psi0 A1 B1)"
| GE_TyUnit: "uniq P \<Longrightarrow> GDefEq P psi a_TyUnit a_TyUnit"
| GE_TmUnit: "uniq P \<Longrightarrow> GDefEq P psi a_TmUnit a_TmUnit"
| GE_Bool: "uniq P \<Longrightarrow> GDefEq P psi a_Bool a_Bool"
| GE_True: "uniq P \<Longrightarrow> GDefEq P psi a_True a_True"
| GE_False: "uniq P \<Longrightarrow> GDefEq P psi a_False a_False"
| GE_If: "GDefEq P psi a0 a1 \<Longrightarrow> GDefEq P psi b0 b2 \<Longrightarrow> GDefEq P psi b1 b3 \<Longrightarrow> GDefEq P psi (a_If a0 b0 b1) (a_If a1 b2 b3)"
| GE_IfTrue: "GDefEq P psi a0 a_True \<Longrightarrow> GDefEq P psi b0 b2 \<Longrightarrow> GDefEq P psi b1 b3 \<Longrightarrow> GDefEq P psi (a_If a0 b0 b1) b2"
| GE_IfFalse: "GDefEq P psi a0 a_False \<Longrightarrow> GDefEq P psi b0 b2 \<Longrightarrow> GDefEq P psi b1 b3 \<Longrightarrow> GDefEq P psi (a_If a0 b0 b1) b3"
| CGE_Leq: "( psi0 \<le> psi ) \<Longrightarrow> GDefEq P psi a b \<Longrightarrow> CGDefEq P psi psi0 a b"
| CGE_NLeq: "lc_tm a \<Longrightarrow> lc_tm b \<Longrightarrow> \<not> ( psi0 \<le> psi ) \<Longrightarrow> uniq P \<Longrightarrow> CGDefEq P psi psi0 a b"

inductive DefEq :: "(nat \<times> 'g::lattice) list \<Rightarrow> 'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" where
  E_One: "GDefEq P psi a b \<Longrightarrow> DefEq P a b"
| E_Trans: "DefEq P a b0 \<Longrightarrow> DefEq P b0 b \<Longrightarrow> DefEq P a b"

inductive Ctx :: "(nat \<times> ('g::lattice \<times> 'g tm)) list \<Rightarrow> bool" and Typing :: "(nat \<times> ('g \<times> 'g tm)) list \<Rightarrow> 'g::lattice \<Rightarrow> 'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" where
  Ctx_Empty: "Ctx []"
| Ctx_Cons: "Ctx W \<Longrightarrow> Typing W psi A (a_Type s) \<Longrightarrow> x \<notin> fst ` set W \<Longrightarrow> Ctx ((x,(psi0,A)) # W)"
| T_Type: "Ctx W \<Longrightarrow> sort_ax s1 s2 \<Longrightarrow> Typing W psi (a_Type s1) (a_Type s2)"
| T_Var: "Ctx W \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> binds x ( psi0 , A ) W \<Longrightarrow> Typing W psi (a_Var_f x) A"
| T_Pi: "Typing W psi A (a_Type s1) \<Longrightarrow> ( \<forall>x. x \<notin> set L \<longrightarrow> Typing ((x,(psi0,A)) # W) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) \<Longrightarrow> rule_pi s1 s2 s3 \<Longrightarrow> Typing W psi (a_Pi psi0 A B) (a_Type s3)"
| T_Abs: "( \<forall>x. x \<notin> set L \<longrightarrow> Typing ((x,(psi0,A)) # W) psi ( open_tm_wrt_tm b (a_Var_f x) ) ( open_tm_wrt_tm B (a_Var_f x) ) ) \<Longrightarrow> Typing W psi1 ( (a_Pi psi0 A B) ) (a_Type s) \<Longrightarrow> Typing W psi (a_Abs psi0 A b) (a_Pi psi0 A B)"
| T_App: "Typing W psi b (a_Pi psi0 A B) \<Longrightarrow> Typing W psi0 a A \<Longrightarrow> Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a )"
| T_Conv: "Typing W psi a A \<Longrightarrow> Typing W psi0 B (a_Type s) \<Longrightarrow> DefEq (labels W ) A B \<Longrightarrow> Typing W psi a B"
| T_Refl: "Typing W psi2 (a_CEq psi0 a a psi1 A) (a_Type s) \<Longrightarrow> Typing W psi a_Refl (a_CEq psi0 a a psi1 A)"
| T_CEq: "Typing W psi1 a A \<Longrightarrow> Typing W psi1 b A \<Longrightarrow> Typing W psi2 A (a_Type s1) \<Longrightarrow> rule_eq s1 s2 \<Longrightarrow> ( psi1 \<le> psi0 ) \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> Typing W psi (a_CEq psi0 a b psi1 A) (a_Type s2)"
| T_Transp: "( \<forall>x. x \<notin> set L \<longrightarrow> Typing ((x,(psi1,A)) # W) psi0 ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s) ) \<Longrightarrow> Typing W psi a (a_CEq psi0 a0 a1 psi1 A) \<Longrightarrow> Typing W psi b (open_tm_wrt_tm B a0 ) \<Longrightarrow> Typing W psi2 A (a_Type s1) \<Longrightarrow> Typing W psi (a_Transp a b) (open_tm_wrt_tm B a1 )"
| T_T: "Typing W psi A (a_Type s1) \<Longrightarrow> rule_t s1 s2 \<Longrightarrow> Typing W psi (a_T psi0 A) (a_Type s2)"
| T_Box: "Typing W psi0 a A \<Longrightarrow> Typing W psi1 (a_T psi0 A) (a_Type s) \<Longrightarrow> Typing W psi (a_Box psi0 a) (a_T psi0 A)"
| T_Unbox: "Typing W psi a (a_T psi0 A) \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> Typing W psi (a_Unbox psi0 a) A"
| T_SSigma: "Typing W psi A (a_Type s1) \<Longrightarrow> ( \<forall>x. x \<notin> set L \<longrightarrow> Typing ((x,(psi0,A)) # W) psi ( open_tm_wrt_tm B (a_Var_f x) ) (a_Type s2) ) \<Longrightarrow> rule_sig s1 s2 s3 \<Longrightarrow> Typing W psi (a_SSigma psi0 A B) (a_Type s3)"
| T_SPair: "Typing W psi1 (a_SSigma psi0 A B) (a_Type s) \<Longrightarrow> Typing W psi0 a A \<Longrightarrow> Typing W psi b (open_tm_wrt_tm B a ) \<Longrightarrow> Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)"
| T_Proj1: "Typing W psi a (a_SSigma psi0 A B) \<Longrightarrow> ( psi0 \<le> psi ) \<Longrightarrow> Typing W psi (a_Proj1 psi0 a) A"
| T_Proj2: "Typing W psi a (a_SSigma psi0 A B) \<Longrightarrow> Typing W psi0 (a_Proj1 psi0 a) A \<Longrightarrow> Typing W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a) )"
| T_TyUnit: "Ctx W \<Longrightarrow> rule_unit s \<Longrightarrow> Typing W psi a_TyUnit (a_Type s)"
| T_TmUnit: "Typing W psi0 a_TyUnit (a_Type s) \<Longrightarrow> Typing W psi a_TmUnit a_TyUnit"
| T_Bool: "Ctx W \<Longrightarrow> rule_bool s \<Longrightarrow> Typing W psi a_Bool (a_Type s)"
| T_True: "Typing W psi0 a_Bool (a_Type s) \<Longrightarrow> Typing W psi a_True a_Bool"
| T_False: "Typing W psi0 a_Bool (a_Type s) \<Longrightarrow> Typing W psi a_False a_Bool"
| T_If: "Typing W psi a a_Bool \<Longrightarrow> Typing W psi b0 A \<Longrightarrow> Typing W psi b1 A \<Longrightarrow> Typing W psi (a_If a b0 b1) A"

inductive Red :: "'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" where
  R_App: "lc_tm b \<Longrightarrow> Red a0 a1 \<Longrightarrow> Red (a_App a0 psi0 b) (a_App a1 psi0 b)"
| R_AppAbs: "lc_tm A \<Longrightarrow> lc_tm (a_Abs psi0 A a) \<Longrightarrow> lc_tm b \<Longrightarrow> Red (a_App ( (a_Abs psi0 A a) ) psi0 b) (open_tm_wrt_tm a b )"
| R_Transp: "lc_tm b \<Longrightarrow> Red a a0 \<Longrightarrow> Red (a_Transp a b) (a_Transp a0 b)"
| R_TranspRefl: "lc_tm a \<Longrightarrow> Red (a_Transp a_Refl a) a"
| R_Unbox: "Red a a0 \<Longrightarrow> Red (a_Unbox psi0 a) (a_Unbox psi0 a0)"
| R_UnboxBox: "lc_tm a \<Longrightarrow> Red (a_Unbox psi0 ( (a_Box psi0 a) ) ) a"
| R_Proj1Cong: "Red a a' \<Longrightarrow> Red (a_Proj1 psi a) (a_Proj1 psi a')"
| R_Proj2Cong: "Red a a' \<Longrightarrow> Red (a_Proj2 psi a) (a_Proj2 psi a')"
| R_Proj1Beta: "lc_tm a2 \<Longrightarrow> lc_tm a1 \<Longrightarrow> Red (a_Proj1 psi (a_SPair a1 psi a2)) a1"
| R_Proj2Beta: "lc_tm a1 \<Longrightarrow> lc_tm a2 \<Longrightarrow> Red (a_Proj2 psi (a_SPair a1 psi a2)) a2"
| R_If: "lc_tm b0 \<Longrightarrow> lc_tm b1 \<Longrightarrow> Red a a' \<Longrightarrow> Red (a_If a b0 b1) (a_If a' b0 b1)"
| R_IfTrue: "lc_tm b1 \<Longrightarrow> lc_tm b0 \<Longrightarrow> Red (a_If a_True b0 b1) b0"
| R_IfFalse: "lc_tm b0 \<Longrightarrow> lc_tm b1 \<Longrightarrow> Red (a_If a_False b0 b1) b1"

inductive Reds :: "'g tm \<Rightarrow> 'g tm \<Rightarrow> bool" where
  Rs_Refl: "lc_tm a \<Longrightarrow> Reds a a"
| Rs_Step: "Red a0 b \<Longrightarrow> Reds b a1 \<Longrightarrow> Reds a0 a1"

theorem non_interference:
  "GDefEq [] p a b \<Longrightarrow> Typing [] p a a_Bool \<Longrightarrow> Typing [] p b a_Bool \<Longrightarrow>
   Reds a v \<Longrightarrow> Reds b w \<Longrightarrow> Value v \<Longrightarrow> Value w \<Longrightarrow> v=w"
  sorry
end
end
