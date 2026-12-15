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

inductive CEq :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool"
and GEq :: "(nat \<times> qgrade) list \<Rightarrow> qgrade \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  CEq_Leq: "(q_le psi0 psi) \<Longrightarrow> GEq P psi a1 a2 \<Longrightarrow> CEq P psi psi0 a1 a2"
| CEq_Nleq: "lc_tm a1 \<Longrightarrow> lc_tm a2 \<Longrightarrow> \<not> (((q_le psi0 psi))) \<Longrightarrow> uniq P \<Longrightarrow> CEq P psi psi0 a1 a2"
| GEq_Var: "uniq P \<Longrightarrow> binds x psi0 P \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> GEq P psi (a_Var_f x) (a_Var_f x)"
| GEq_Type: "uniq P \<Longrightarrow> GEq P psi (a_Type s) (a_Type s)"
| GEq_Pi: "GEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> GEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> GEq P psi (a_Pi psi0 A1 B1) (a_Pi psi0 A2 B2)"
| GEq_Abs: "(\<And>x. x \<notin> set L \<Longrightarrow> GEq ((x, psi0) # P) psi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) \<Longrightarrow> CEq P psi q_Top A1 A2 \<Longrightarrow> GEq P psi (a_Abs psi0 A1 b1) (a_Abs psi0 A2 b2)"
| GEq_App: "GEq P psi b1 b2 \<Longrightarrow> CEq P psi psi0 a1 a2 \<Longrightarrow> GEq P psi (a_App b1 psi0 a1) (a_App b2 psi0 a2)"
| GEq_WSigma: "GEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> GEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> GEq P psi (a_WSigma psi0 A1 B1) (a_WSigma psi0 A2 B2)"
| GEq_WPair: "CEq P psi psi0 a1 a2 \<Longrightarrow> GEq P psi b1 b2 \<Longrightarrow> GEq P psi (a_WPair a1 psi0 b1) (a_WPair a2 psi0 b2)"
| GEq_LetPair: "GEq P psi a1 a2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> GEq ((x, psi0) # P) psi (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) \<Longrightarrow> GEq P psi (a_LetPair psi0 a1 b1) (a_LetPair psi0 a2 b2)"
| GEq_SSigma: "GEq P psi A1 A2 \<Longrightarrow> (\<And>x. x \<notin> set L \<Longrightarrow> GEq ((x, psi) # P) psi (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) \<Longrightarrow> GEq P psi (a_SSigma psi0 A1 B1) (a_SSigma psi0 A2 B2)"
| GEq_SPair: "CEq P psi psi0 a1 a2 \<Longrightarrow> GEq P psi b1 b2 \<Longrightarrow> GEq P psi (a_SPair a1 psi0 b1) (a_SPair a2 psi0 b2)"
| GEq_Proj1: "GEq P psi a1 a2 \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> GEq P psi (a_Proj1 psi0 a1) (a_Proj1 psi0 a2)"
| GEq_Proj2: "GEq P psi a1 a2 \<Longrightarrow> GEq P psi (a_Proj2 psi0 a1) (a_Proj2 psi0 a2)"
| GEq_Sum: "GEq P psi A1 A1' \<Longrightarrow> GEq P psi A2 A2' \<Longrightarrow> GEq P psi (a_Sum A1 A2) (a_Sum A1' A2')"
| GEq_Inj1: "GEq P psi a1 a1' \<Longrightarrow> GEq P psi (a_Inj1 a1) (a_Inj1 a1')"
| GEq_Inj2: "GEq P psi a2 a2' \<Longrightarrow> GEq P psi (a_Inj2 a2) (a_Inj2 a2')"
| GEq_Case: "GEq P psi a a' \<Longrightarrow> GEq P psi b1 b1' \<Longrightarrow> GEq P psi b2 b2' \<Longrightarrow> (q_le psi0 psi) \<Longrightarrow> GEq P psi (a_Case psi0 a b1 b2) (a_Case psi0 a' b1' b2')"
| GEq_TyUnit: "uniq P \<Longrightarrow> GEq P psi a_TyUnit a_TyUnit"
| GEq_TmUnit: "uniq P \<Longrightarrow> GEq P psi a_TmUnit a_TmUnit"

fun erasure :: "qgrade \<Rightarrow> tm \<Rightarrow> tm" where
  "erasure phi (a_TyUnit) = a_TyUnit"
| "erasure phi (a_TmUnit) = a_TmUnit"
| "erasure phi (a_Pi psi A B) = a_Pi psi (erasure phi A) (erasure phi B)"
| "erasure phi (a_Abs psi A a) = (if q_le q_Top phi then a_Abs psi (erasure phi A) (erasure phi a) else a_Abs psi a_TmUnit (erasure phi a))"
| "erasure phi (a_App a psi b) = (if q_le psi phi then a_App (erasure phi a) psi (erasure phi b) else a_App (erasure phi a) psi a_TmUnit)"
| "erasure phi (a_Type s) = a_Type s"
| "erasure phi (a_Var_b n) = a_Var_b n"
| "erasure phi (a_Var_f x) = a_Var_f x"
| "erasure phi (a_Sum A1 A2) = a_Sum (erasure phi A1) (erasure phi A2)"
| "erasure phi (a_Inj1 a) = a_Inj1 (erasure phi a)"
| "erasure phi (a_Inj2 a) = a_Inj2 (erasure phi a)"
| "erasure phi (a_Case psi a b1 b2) = a_Case psi (erasure phi a) (erasure phi b1) (erasure phi b2)"
| "erasure phi (a_WSigma psi A B) = a_WSigma psi (erasure phi A) (erasure phi B)"
| "erasure phi (a_WPair a psi b) = (if q_le psi phi then a_WPair (erasure phi a) psi (erasure phi b) else a_WPair a_TmUnit psi (erasure phi b))"
| "erasure phi (a_LetPair psi a b) = a_LetPair psi (erasure phi a) (erasure phi b)"
| "erasure phi (a_SSigma psi A B) = a_SSigma psi (erasure phi A) (erasure phi B)"
| "erasure phi (a_SPair a psi b) = (if q_le psi phi then a_SPair (erasure phi a) psi (erasure phi b) else a_SPair a_TmUnit psi (erasure phi b))"
| "erasure phi (a_Proj1 psi a) = a_Proj1 psi (erasure phi a)"
| "erasure phi (a_Proj2 psi a) = a_Proj2 psi (erasure phi a)"

theorem CEq_GEq_respects_Step:
  "(\<forall>p phi q a a'. CEq p phi q a a' \<longrightarrow> (\<forall>b. Step a b \<longrightarrow> (\<exists>b'. (q_le q phi \<longrightarrow> Step a' b') \<and> CEq p phi q b b'))) \<and>
   (\<forall>p phi a a'. GEq p phi a a' \<longrightarrow> (\<forall>b. Step a b \<longrightarrow> (\<exists>b'. Step a' b' \<and> GEq p phi b b')))"
  sorry

theorem Erasure_Indistinguishability:
  "(\<forall>p phi q a. CGrade p phi q a \<longrightarrow> CEq p phi q a (erasure phi a)) \<and>
   (\<forall>p phi a. Grade p phi a \<longrightarrow> GEq p phi a (erasure phi a))"
  sorry

end

end
