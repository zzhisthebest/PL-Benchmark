theory Task
  imports Main
begin

typedecl qgrade
typedecl qsort

datatype tm =
  a_TyUnit
| a_TmUnit
| a_Pi qgrade tm tm
| a_Abs qgrade tm tm
| a_App tm qgrade tm
| a_Type qsort
| a_Var_b nat
| a_Var_f nat
| a_Sum tm tm
| a_Inj1 tm
| a_Inj2 tm
| a_Case qgrade tm tm tm
| a_WSigma qgrade tm tm
| a_WPair tm qgrade tm
| a_LetPair qgrade tm tm
| a_SSigma qgrade tm tm
| a_SPair tm qgrade tm
| a_Proj1 qgrade tm
| a_Proj2 qgrade tm

fun open_rec :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm" where
  "open_rec k v (a_TyUnit) = a_TyUnit"
| "open_rec k v (a_TmUnit) = a_TmUnit"
| "open_rec k v (a_Pi p q r) = a_Pi p (open_rec k v q) (open_rec (Suc k) v r)"
| "open_rec k v (a_Abs p q r) = a_Abs p (open_rec k v q) (open_rec (Suc k) v r)"
| "open_rec k v (a_App p q r) = a_App (open_rec k v p) q (open_rec k v r)"
| "open_rec k v (a_Type p) = a_Type p"
| "open_rec k v (a_Var_b p) = (if p < k then a_Var_b p else if p = k then v else a_Var_b (p - 1))"
| "open_rec k v (a_Var_f p) = a_Var_f p"
| "open_rec k v (a_Sum p q) = a_Sum (open_rec k v p) (open_rec k v q)"
| "open_rec k v (a_Inj1 p) = a_Inj1 (open_rec k v p)"
| "open_rec k v (a_Inj2 p) = a_Inj2 (open_rec k v p)"
| "open_rec k v (a_Case p q r w) = a_Case p (open_rec k v q) (open_rec k v r) (open_rec k v w)"
| "open_rec k v (a_WSigma p q r) = a_WSigma p (open_rec k v q) (open_rec (Suc k) v r)"
| "open_rec k v (a_WPair p q r) = a_WPair (open_rec k v p) q (open_rec k v r)"
| "open_rec k v (a_LetPair p q r) = a_LetPair p (open_rec k v q) (open_rec (Suc k) v r)"
| "open_rec k v (a_SSigma p q r) = a_SSigma p (open_rec k v q) (open_rec (Suc k) v r)"
| "open_rec k v (a_SPair p q r) = a_SPair (open_rec k v p) q (open_rec k v r)"
| "open_rec k v (a_Proj1 p q) = a_Proj1 p (open_rec k v q)"
| "open_rec k v (a_Proj2 p q) = a_Proj2 p (open_rec k v q)"

abbreviation open_tm_wrt_tm where "open_tm_wrt_tm a v \<equiv> open_rec 0 v a"

fun close_rec :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" where
  "close_rec k v (a_TyUnit) = a_TyUnit"
| "close_rec k v (a_TmUnit) = a_TmUnit"
| "close_rec k v (a_Pi p q r) = a_Pi p (close_rec k v q) (close_rec (Suc k) v r)"
| "close_rec k v (a_Abs p q r) = a_Abs p (close_rec k v q) (close_rec (Suc k) v r)"
| "close_rec k v (a_App p q r) = a_App (close_rec k v p) q (close_rec k v r)"
| "close_rec k v (a_Type p) = a_Type p"
| "close_rec k v (a_Var_b p) = (if p < k then a_Var_b p else a_Var_b (Suc p))"
| "close_rec k v (a_Var_f p) = (if v = p then a_Var_b k else a_Var_f p)"
| "close_rec k v (a_Sum p q) = a_Sum (close_rec k v p) (close_rec k v q)"
| "close_rec k v (a_Inj1 p) = a_Inj1 (close_rec k v p)"
| "close_rec k v (a_Inj2 p) = a_Inj2 (close_rec k v p)"
| "close_rec k v (a_Case p q r w) = a_Case p (close_rec k v q) (close_rec k v r) (close_rec k v w)"
| "close_rec k v (a_WSigma p q r) = a_WSigma p (close_rec k v q) (close_rec (Suc k) v r)"
| "close_rec k v (a_WPair p q r) = a_WPair (close_rec k v p) q (close_rec k v r)"
| "close_rec k v (a_LetPair p q r) = a_LetPair p (close_rec k v q) (close_rec (Suc k) v r)"
| "close_rec k v (a_SSigma p q r) = a_SSigma p (close_rec k v q) (close_rec (Suc k) v r)"
| "close_rec k v (a_SPair p q r) = a_SPair (close_rec k v p) q (close_rec k v r)"
| "close_rec k v (a_Proj1 p q) = a_Proj1 p (close_rec k v q)"
| "close_rec k v (a_Proj2 p q) = a_Proj2 p (close_rec k v q)"

abbreviation close_tm_wrt_tm where "close_tm_wrt_tm v a \<equiv> close_rec 0 v a"

abbreviation uniq where "uniq g \<equiv> distinct (map fst g)"
abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"

locale calculus =
  fixes q_Top q_Bot q_C q_R :: qgrade
    and q_join q_meet :: "qgrade \<Rightarrow> qgrade \<Rightarrow> qgrade"
    and q_le :: "qgrade \<Rightarrow> qgrade \<Rightarrow> bool"
    and q_eq :: "qgrade \<Rightarrow> qgrade"
    and star :: qsort and sort_ax :: "qsort \<Rightarrow> qsort \<Rightarrow> bool"
    and rule_pi rule_sig :: "qsort \<Rightarrow> qsort \<Rightarrow> qsort \<Rightarrow> bool"
  assumes join_assoc: "q_join a (q_join b c) = q_join (q_join a b) c"
    and meet_assoc: "q_meet a (q_meet b c) = q_meet (q_meet a b) c"
    and join_comm: "q_join a b = q_join b a"
    and meet_comm: "q_meet a b = q_meet b a"
    and absorb_meet: "q_join a (q_meet a b) = a"
    and absorb_join: "q_meet a (q_join a b) = a"
    and join_idem: "q_join a a = a"
    and meet_idem: "q_meet a a = a"
    and join_top: "q_join a q_Top = q_Top"
    and meet_bot: "q_meet a q_Bot = q_Bot"
    and order_C: "q_le a q_C \<or> (q_le q_C a \<and> q_C \<noteq> a)"
    and join_le: "q_le a b \<longleftrightarrow> q_join a b = b"
    and meet_le: "q_le a b \<longleftrightarrow> q_meet a b = a"
    and sort_regular: "\<exists>s2. sort_ax s1 s2"
begin

definition labels :: "(nat \<times> (qgrade \<times> tm)) list \<Rightarrow> (nat \<times> qgrade) list" where
  "labels g = map (\<lambda>(x,(q,a)). (x,q)) g"
definition meet_ctx_l where
  "meet_ctx_l p g = map (\<lambda>(x,(q,a)). (x,(q_meet p q,a))) g"

inductive lc_tm :: "tm \<Rightarrow> bool" where
  lc_a_TyUnit: "(lc_tm a_TyUnit)"
| lc_a_TmUnit: "(lc_tm a_TmUnit)"
| lc_a_Pi: "(lc_tm A) \<Longrightarrow> (\<And>x. lc_tm (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> (lc_tm (a_Pi psi A B))"
| lc_a_Abs: "(lc_tm A) \<Longrightarrow> (\<And>x. lc_tm (open_tm_wrt_tm a (a_Var_f x))) \<Longrightarrow> (lc_tm (a_Abs psi A a))"
| lc_a_App: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_App a psi b))"
| lc_a_Type: "(lc_tm (a_Type s))"
| lc_a_Var_f: "(lc_tm (a_Var_f x))"
| lc_a_Sum: "(lc_tm A1) \<Longrightarrow> (lc_tm A2) \<Longrightarrow> (lc_tm (a_Sum A1 A2))"
| lc_a_Inj1: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Inj1 a))"
| lc_a_Inj2: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Inj2 a))"
| lc_a_Case: "(lc_tm a) \<Longrightarrow> (lc_tm b1) \<Longrightarrow> (lc_tm b2) \<Longrightarrow> (lc_tm (a_Case psi a b1 b2))"
| lc_a_WSigma: "(lc_tm A) \<Longrightarrow> (\<And>x. lc_tm (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> (lc_tm (a_WSigma psi A B))"
| lc_a_WPair: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_WPair a psi b))"
| lc_a_LetPair: "(lc_tm a) \<Longrightarrow> (\<And>x. lc_tm (open_tm_wrt_tm b (a_Var_f x))) \<Longrightarrow> (lc_tm (a_LetPair psi a b))"
| lc_a_SSigma: "(lc_tm A) \<Longrightarrow> (\<And>x. lc_tm (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> (lc_tm (a_SSigma psi A B))"
| lc_a_SPair: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm (a_SPair a psi b))"
| lc_a_Proj1: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Proj1 psi a))"
| lc_a_Proj2: "(lc_tm a) \<Longrightarrow> (lc_tm (a_Proj2 psi a))"

inductive Step :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  S_AppCong: "lc_tm b \<Longrightarrow> Step a a' \<Longrightarrow> Step (a_App a psi b) (a_App a' psi b)"
| S_Beta: "lc_tm A \<Longrightarrow> lc_tm (a_Abs psi A a) \<Longrightarrow> lc_tm b \<Longrightarrow> Step (a_App ((a_Abs psi A a)) psi b) (open_tm_wrt_tm a b)"
| S_CaseCong: "lc_tm b1 \<Longrightarrow> lc_tm b2 \<Longrightarrow> Step a a' \<Longrightarrow> Step (a_Case psi a b1 b2) (a_Case psi a' b1 b2)"
| S_Case1Beta: "lc_tm b2 \<Longrightarrow> lc_tm b1 \<Longrightarrow> lc_tm a \<Longrightarrow> Step (a_Case psi ((a_Inj1 a)) b1 b2) (a_App b1 psi a)"
| S_Case2Beta: "lc_tm b1 \<Longrightarrow> lc_tm b2 \<Longrightarrow> lc_tm a \<Longrightarrow> Step (a_Case psi ((a_Inj2 a)) b1 b2) (a_App b2 psi a)"
| S_Proj1Cong: "Step a a' \<Longrightarrow> Step (a_Proj1 psi a) (a_Proj1 psi a')"
| S_Proj2Cong: "Step a a' \<Longrightarrow> Step (a_Proj2 psi a) (a_Proj2 psi a')"
| S_Proj1Beta: "lc_tm a2 \<Longrightarrow> lc_tm a1 \<Longrightarrow> Step (a_Proj1 psi (a_SPair a1 psi a2)) a1"
| S_Proj2Beta: "lc_tm a1 \<Longrightarrow> lc_tm a2 \<Longrightarrow> Step (a_Proj2 psi (a_SPair a1 psi a2)) a2"
| S_LetPairCong: "lc_tm (a_LetPair psi a b) \<Longrightarrow> Step a a' \<Longrightarrow> Step (a_LetPair psi a b) (a_LetPair psi a' b)"
| S_LetPairBeta: "lc_tm (a_LetPair psi (a_WPair a1 psi a2) b) \<Longrightarrow> lc_tm a1 \<Longrightarrow> lc_tm a2 \<Longrightarrow> Step (a_LetPair psi (a_WPair a1 psi a2) b) (a_App (open_tm_wrt_tm b a1) q_Bot a2)"

inductive CGrade :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> bool"
and Grade :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> bool" where
  CG_Leq: "(q_le phi0 phi) \<Longrightarrow> Grade P phi a \<Longrightarrow> CGrade P phi phi0 a"
| CG_Nleq: "lc_tm a \<Longrightarrow> \<not> (((q_le phi0 phi))) \<Longrightarrow> uniq P \<Longrightarrow> CGrade P phi phi0 a"
| G_Type: "uniq P \<Longrightarrow> Grade P psi (a_Type s)"
| G_Var: "uniq P \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> binds x psi0 P \<Longrightarrow> Grade P psi (a_Var_f x)"
| G_Pi: "Grade P psi A \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Grade ((x, psi) # P) psi (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> Grade P psi (a_Pi psi0 A B)"
| G_Abs: "(\<And>x. x \<notin> set L \<Longrightarrow> Grade ((x, psi0) # P) psi (open_tm_wrt_tm b (a_Var_f x))) \<Longrightarrow> CGrade P psi q_Top A \<Longrightarrow> Grade P psi (a_Abs psi0 A b)"
| G_App: "Grade P psi b \<Longrightarrow> CGrade P psi psi0 a \<Longrightarrow> Grade P psi (a_App b psi0 a)"
| G_WSigma: "Grade P psi A \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Grade ((x, psi) # P) psi (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> Grade P psi (a_WSigma psi0 A B)"
| G_WPair: "CGrade P psi psi0 a \<Longrightarrow> Grade P psi b \<Longrightarrow> Grade P psi (a_WPair a psi0 b)"
| G_LetPair: "Grade P psi a \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Grade (((x, psi0) # P)) psi (open_tm_wrt_tm c (a_Var_f x))) \<Longrightarrow> Grade P psi (a_LetPair psi0 a c)"
| G_SSigma: "Grade P psi A \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Grade ((x, psi) # P) psi (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> Grade P psi (a_SSigma psi0 A B)"
| G_SPair: "CGrade P psi psi0 a \<Longrightarrow> Grade P psi b \<Longrightarrow> Grade P psi (a_SPair a psi0 b)"
| G_Proj1: "Grade P psi a \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> Grade P psi (a_Proj1 psi0 a)"
| G_Proj2: "Grade P psi a \<Longrightarrow> Grade P psi (a_Proj2 psi0 a)"
| G_Sum: "Grade P psi A \<Longrightarrow> Grade P psi B \<Longrightarrow> Grade P psi (a_Sum A B)"
| G_Inj1: "Grade P psi a1 \<Longrightarrow> Grade P psi (a_Inj1 a1)"
| G_Inj2: "Grade P psi a2 \<Longrightarrow> Grade P psi (a_Inj2 a2)"
| G_Case: "Grade P psi a \<Longrightarrow> Grade P psi b1 \<Longrightarrow> Grade P psi b2 \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> Grade P psi (a_Case psi0 a b1 b2)"
| G_TyUnit: "uniq P \<Longrightarrow> Grade P psi a_TyUnit"
| G_TmUnit: "uniq P \<Longrightarrow> Grade P psi a_TmUnit"

inductive CDefEq :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool"
and DefEq :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  CDefEq_Leq: "(q_le phi0 phi) \<Longrightarrow> DefEq P phi a b \<Longrightarrow> CDefEq P phi phi0 a b"
| CDefEq_Nleq: "lc_tm a \<Longrightarrow> lc_tm b \<Longrightarrow> \<not> (((q_le phi0 phi))) \<Longrightarrow> uniq P \<Longrightarrow> CDefEq P phi phi0 a b"
| Eq_Refl: "Grade P psi a \<Longrightarrow> DefEq P psi a a"
| Eq_Trans: "DefEq P psi a b \<Longrightarrow> DefEq P psi b c \<Longrightarrow> DefEq P psi a c"
| Eq_Sym: "DefEq P psi a b \<Longrightarrow> DefEq P psi b a"
| Eq_Beta: "Grade P psi a \<Longrightarrow> Step a b \<Longrightarrow> Grade P psi b \<Longrightarrow> DefEq P psi a b"
| Eq_Pi: "DefEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)"
| Eq_Abs: "CDefEq P psi q_Top A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi0) # P) psi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) \<Longrightarrow> DefEq P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)"
| Eq_App: "DefEq P psi b1 b2 \<Longrightarrow> CDefEq P psi psi0 a1 a2 \<Longrightarrow> DefEq P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)"
| Eq_PiFst: "DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) \<Longrightarrow> DefEq P psi A1 A2"
| Eq_PiSnd: "DefEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2) \<Longrightarrow> DefEq P psi a1 a2 \<Longrightarrow> DefEq P psi (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
| Eq_WSigma: "DefEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)"
| Eq_WSigmaFst: "DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) \<Longrightarrow> DefEq P psi A1 A2"
| Eq_WSigmaSnd: "DefEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2) \<Longrightarrow> Grade P psi a \<Longrightarrow> DefEq P psi (open_tm_wrt_tm B1 a) (open_tm_wrt_tm B2 a)"
| Eq_WPair: "CDefEq P psi psi0 a1 a2 \<Longrightarrow> DefEq P psi b1 b2 \<Longrightarrow> DefEq P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)"
| Eq_LetPair: "DefEq P psi a1 a2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi0) # P) psi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) \<Longrightarrow> DefEq P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)"
| Eq_SSigma: "DefEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)"
| Eq_SSigmaFst: "DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) \<Longrightarrow> DefEq P psi A1 A2"
| Eq_SSigmaSnd: "DefEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2) \<Longrightarrow> DefEq P psi a1 a2 \<Longrightarrow> DefEq P psi (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
| Eq_SPair: "CDefEq P psi psi0 a1 a2 \<Longrightarrow> DefEq P psi b1 b2 \<Longrightarrow> DefEq P psi (a_SPair a1 psi0 b1) (a_SPair a2 psi0 b2)"
| Eq_Proj1: "DefEq P psi a1 a2 \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> DefEq P psi (a_Proj1 psi0 a1) (a_Proj1 psi0 a2)"
| Eq_Proj2: "DefEq P psi a1 a2 \<Longrightarrow> DefEq P psi (a_Proj2 psi0 a1) (a_Proj2 psi0 a2)"
| Eq_Sum: "DefEq P psi A1 A1' \<Longrightarrow> DefEq P psi A2 A2' \<Longrightarrow> DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2')"
| Eq_SumFst: "DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2') \<Longrightarrow> DefEq P psi A1 A1'"
| Eq_SumSnd: "DefEq P psi (a_Sum A1 A2) (a_Sum A1' A2') \<Longrightarrow> DefEq P psi A2 A2'"
| Eq_Inj1: "DefEq P psi a1 a1' \<Longrightarrow> DefEq P psi (a_Inj1 a1) (a_Inj1 a1')"
| Eq_Inj2: "DefEq P psi a2 a2' \<Longrightarrow> DefEq P psi (a_Inj2 a2) (a_Inj2 a2')"
| Eq_Case: "DefEq P psi a a' \<Longrightarrow> DefEq P psi b1 b1' \<Longrightarrow> DefEq P psi b2 b2' \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> DefEq P psi (a_Case psi0 a b1 b2) (a_Case psi0 a' b1' b2')"
| Eq_TyUnit: "uniq P \<Longrightarrow> DefEq P psi a_TyUnit a_TyUnit"
| Eq_TmUnit: "uniq P \<Longrightarrow> DefEq P psi a_TmUnit a_TmUnit"
| Eq_SubstIrrel: "lc_tm a1 \<Longrightarrow> lc_tm a2 \<Longrightarrow> True \<Longrightarrow> True \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> DefEq ((x, psi) # P) phi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) \<Longrightarrow> \<not> (((q_le psi phi))) \<Longrightarrow> DefEq P phi (open_tm_wrt_tm b1 a1) (open_tm_wrt_tm b2 a2)"

inductive Typing :: "(nat \<times> (qgrade \<times> tm)) list \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  T_Type: "uniq W \<Longrightarrow> (q_le psi q_C) \<Longrightarrow> sort_ax s1 s2 \<Longrightarrow> Typing W psi (a_Type s1) (a_Type s2)"
| T_Conv: "Typing W psi a A \<Longrightarrow> DefEq (labels (meet_ctx_l q_C W)) q_C A B \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C B (a_Type s) \<Longrightarrow> Typing W psi a B"
| T_Var: "uniq W \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> binds x (psi0 , A) W \<Longrightarrow> (q_le psi q_C) \<Longrightarrow> Typing W psi (a_Var_f x) A"
| T_Pi: "Typing W psi A (a_Type s1) \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Typing ((x, (psi , A)) # W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) \<Longrightarrow> rule_pi s1 s2 s3 \<Longrightarrow> Typing W psi (a_Pi psi0 A B) (a_Type s3)"
| T_Abs: "(\<And>x. x \<notin> set L \<Longrightarrow> Typing ((x, ((q_join psi0 psi) , A)) # W) psi (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C ((a_Pi psi0 A B)) (a_Type s) \<Longrightarrow> Typing W psi (a_Abs psi0 A b) (a_Pi psi0 A B)"
| T_App: "Typing W psi b (a_Pi psi0 A B) \<Longrightarrow> Typing W (q_join psi0 psi) a A \<Longrightarrow> (q_le psi0 q_C) \<Longrightarrow> Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a)"
| T_AppIrrel: "Typing W psi b (a_Pi psi0 A B) \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C a A \<Longrightarrow> (q_le q_C psi0 \<and> q_C \<noteq> psi0) \<Longrightarrow> Typing W psi (a_App b psi0 a) (open_tm_wrt_tm B a)"
| T_WSigma: "Typing W psi A (a_Type s1) \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Typing ((x, (psi , A)) # W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) \<Longrightarrow> rule_sig s1 s2 s3 \<Longrightarrow> Typing W psi (a_WSigma psi0 A B) (a_Type s3)"
| T_WPair: "Typing (meet_ctx_l q_C W) q_C ((a_WSigma psi0 A B)) (a_Type s) \<Longrightarrow> Typing W (q_join psi0 psi) a A \<Longrightarrow> Typing W psi b (open_tm_wrt_tm B a) \<Longrightarrow> (q_le psi0 q_C) \<Longrightarrow> Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)"
| T_WPairIrrel: "Typing (meet_ctx_l q_C W) q_C ((a_WSigma psi0 A B)) (a_Type s) \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C a A \<Longrightarrow> (q_le q_C psi0 \<and> q_C \<noteq> psi0) \<Longrightarrow> Typing W psi b (open_tm_wrt_tm B a) \<Longrightarrow> Typing W psi (a_WPair a psi0 b) (a_WSigma psi0 A B)"
| T_LetPair: "(\<And>x. x \<notin> set L \<Longrightarrow> Typing ((x, (q_C, a_WSigma psi0 A B)) # meet_ctx_l q_C W) q_C (open_tm_wrt_tm C (a_Var_f x)) (a_Type s)) \<Longrightarrow> Typing W psi a (a_WSigma psi0 A B) \<Longrightarrow> (\<And>x y. x \<notin> set L \<Longrightarrow> y \<notin> insert x (set L) \<Longrightarrow> Typing ((x, ((q_join psi0 psi), A)) # W) psi (open_tm_wrt_tm c (a_Var_f x)) (a_Pi q_Bot (open_tm_wrt_tm B (a_Var_f x)) (close_tm_wrt_tm y (open_tm_wrt_tm C (a_WPair (a_Var_f x) psi0 (a_Var_f y)))))) \<Longrightarrow> (Typing W psi (a_LetPair psi0 a c) (open_tm_wrt_tm C a))"
| T_SSigma: "Typing W psi A (a_Type s1) \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> Typing ((x, (psi , A)) # W) psi (open_tm_wrt_tm B (a_Var_f x)) (a_Type s2)) \<Longrightarrow> rule_sig s1 s2 s3 \<Longrightarrow> Typing W psi (a_SSigma psi0 A B) (a_Type s3)"
| T_SPair: "Typing (meet_ctx_l q_C W) q_C (a_SSigma psi0 A B) (a_Type s) \<Longrightarrow> Typing W (q_join psi0 psi) a A \<Longrightarrow> Typing W psi b (open_tm_wrt_tm B a) \<Longrightarrow> (q_le psi0 q_C) \<Longrightarrow> Typing W psi (a_SPair a psi0 b) (a_SSigma psi0 A B)"
| T_Proj1: "Typing W psi a (a_SSigma psi0 A B) \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> Typing W psi (a_Proj1 psi0 a) A"
| T_Proj2: "Typing W psi a (a_SSigma psi0 A B) \<Longrightarrow> (q_le psi0 q_C) \<Longrightarrow> Typing W psi (a_Proj2 psi0 a) (open_tm_wrt_tm B (a_Proj1 psi0 a))"
| T_Sum: "Typing W psi A (a_Type s) \<Longrightarrow> Typing W psi B (a_Type s) \<Longrightarrow> Typing W psi (a_Sum A B) (a_Type s)"
| T_Inj1: "Typing W psi a1 A1 \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) \<Longrightarrow> Typing W psi (a_Inj1 a1) (a_Sum A1 A2)"
| T_Inj2: "Typing W psi a2 A2 \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C (a_Sum A1 A2) (a_Type s) \<Longrightarrow> Typing W psi (a_Inj2 a2) (a_Sum A1 A2)"
| T_Case: "(\<And>z. z \<notin> set L \<Longrightarrow> Typing (((z, (q_C , (a_Sum A1 A2))) # ((meet_ctx_l q_C W)))) q_C (open_tm_wrt_tm B (a_Var_f z)) (a_Type s)) \<Longrightarrow> Typing W psi a (a_Sum A1 A2) \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> (open_tm_wrt_tm B1 (a_Var_f x)) = (open_tm_wrt_tm B (a_Inj1 (a_Var_f x)))) \<Longrightarrow> (\<And>y. y \<notin> set L \<Longrightarrow> (open_tm_wrt_tm B2 (a_Var_f y)) = (open_tm_wrt_tm B (a_Inj2 (a_Var_f y)))) \<Longrightarrow> Typing W psi b1 (a_Pi psi0 A1 B1) \<Longrightarrow> Typing W psi b2 (a_Pi psi0 A2 B2) \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> Typing W psi (a_Case psi0 a b1 b2) (open_tm_wrt_tm B a)"
| T_TmUnit: "uniq W \<Longrightarrow> (q_le psi q_C) \<Longrightarrow> Typing W psi a_TyUnit (a_Type s)"
| T_TyUnit: "uniq W \<Longrightarrow> (q_le psi q_C) \<Longrightarrow> Typing W psi a_TmUnit a_TyUnit"

inductive Ctx :: "(nat \<times> (qgrade \<times> tm)) list \<Rightarrow> bool" where
  Ctx_Empty: "Ctx []"
| Ctx_Cons: "Ctx W \<Longrightarrow> Typing (meet_ctx_l q_C W) q_C A (a_Type s) \<Longrightarrow> x \<notin> set (map fst W) \<Longrightarrow> Ctx ((x, (psi0 , A)) # W)"

inductive ValueType :: "tm \<Rightarrow> bool" where
  ValueType_Type: "ValueType (a_Type s)"
| ValueType_Unit: "ValueType a_TyUnit"
| ValueType_Pi: "lc_tm A \<Longrightarrow> lc_tm (a_Pi psi A B) \<Longrightarrow> ValueType (a_Pi psi A B)"
| ValueType_WSigma: "lc_tm A \<Longrightarrow> lc_tm (a_WSigma psi A B) \<Longrightarrow> ValueType (a_WSigma psi A B)"
| ValueType_SSigma: "lc_tm A \<Longrightarrow> lc_tm (a_SSigma psi A B) \<Longrightarrow> ValueType (a_SSigma psi A B)"
| ValueType_Sum: "lc_tm A \<Longrightarrow> lc_tm B \<Longrightarrow> ValueType (a_Sum A B)"

inductive Value :: "tm \<Rightarrow> bool" where
  V_ValueType: "ValueType a \<Longrightarrow> Value a"
| V_TmUnit: "Value a_TmUnit"
| V_Abs: "lc_tm A \<Longrightarrow> lc_tm (a_Abs psi A a) \<Longrightarrow> Value (a_Abs psi A a)"
| V_WPair: "lc_tm a \<Longrightarrow> lc_tm b \<Longrightarrow> Value (a_WPair a psi b)"
| V_SPair: "lc_tm a \<Longrightarrow> lc_tm b \<Longrightarrow> Value (a_SPair a psi b)"
| V_Inj1: "lc_tm a \<Longrightarrow> Value (a_Inj1 a)"
| V_Inj2: "lc_tm a \<Longrightarrow> Value (a_Inj2 a)"

theorem Typing_preservation: "Typing w psi a A \<Longrightarrow> Ctx w \<Longrightarrow> Step a b \<Longrightarrow> Typing w psi b A"
  sorry

theorem Typing_progress: "Typing [] psi a A \<Longrightarrow> (\<exists>b. Step a b) \<or> Value a"
  sorry

end

end
