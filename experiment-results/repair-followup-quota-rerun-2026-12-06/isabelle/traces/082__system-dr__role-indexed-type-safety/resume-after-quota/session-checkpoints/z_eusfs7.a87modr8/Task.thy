theory Task
  imports Main "HOL-Library.FSet"
  keywords "inductive_cases_only" :: thy_decl
begin

datatype relflag =
  Rel
| Irrel

datatype role =
  Nom
| Rep

datatype appflag =
  Role role
| Rho relflag

datatype App =
  A_Tm appflag
| A_Co

datatype Apps =
  A_nil
| A_cons App Apps

datatype f_constraint =
  Eq tm tm tm role

and tm =
  a_Star
| a_Var_b nat
| a_Var_f nat
| a_Abs relflag tm tm
| a_UAbs relflag tm
| a_App tm appflag tm
| a_Pi relflag tm tm
| a_CAbs f_constraint tm
| a_UCAbs tm
| a_CApp tm co
| a_CPi f_constraint tm
| a_Conv tm role co
| a_Fam nat
| a_Bullet
| a_Pattern role tm nat Apps tm tm
| a_DataCon nat
| a_Case tm brs
| a_Sub role tm
| a_Coerce
| a_SrcApp tm tm

and brs =
  br_None
| br_One nat tm brs

and co =
  g_Triv
| g_Var_b nat
| g_Var_f nat
| g_Beta tm tm
| g_Refl tm
| g_Refl2 tm tm co
| g_Sym co
| g_Trans co co
| g_Sub co
| g_PiCong relflag role co co
| g_AbsCong relflag role co co
| g_AppCong co relflag role co
| g_PiFst co
| g_CPiFst co
| g_IsoSnd co
| g_PiSnd co co
| g_CPiCong co co
| g_CAbsCong co co co
| g_CAppCong co co co
| g_CPiSnd co co co
| g_Cast co role co
| g_EqCong co tm co
| g_IsoConv f_constraint f_constraint co
| g_Eta tm
| g_Left co co
| g_Right co co

datatype f_sort =
  Tm tm
| Co f_constraint

type_synonym roles = "role list"

datatype sig_sort =
  Cs tm roles
| Ax tm tm tm role roles

datatype pattern_arg =
  p_Tm appflag tm
| p_Co co


type_synonym pattern_args = "pattern_arg list"
type_synonym role_context = "(nat \<times> role) list"
type_synonym f_ctx = "(nat \<times> f_sort) list"
type_synonym available_props = "nat fset"
type_synonym f_sig = "(nat \<times> sig_sort) list"

abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"
abbreviation ctx_dom where "ctx_dom g \<equiv> fset_of_list (map fst g)"

fun open_constraint_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> f_constraint \<Rightarrow> f_constraint" and open_co_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> co \<Rightarrow> co" and open_brs_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> brs \<Rightarrow> brs" and open_tm_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm" where
  "open_constraint_wrt_co_rec k g5 (Eq a b A R) = (Eq (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b) (open_tm_wrt_co_rec k g5 A) R)"
| "open_co_wrt_co_rec k g_5 (g_Triv) = (g_Triv)"
| "open_co_wrt_co_rec k g_5 (g_Var_b idx) = (if idx < k then g_Var_b idx else if idx = k then g_5 else g_Var_b (idx - 1))"
| "open_co_wrt_co_rec k g_5 (g_Var_f c) = (g_Var_f c)"
| "open_co_wrt_co_rec k g_5 (g_Beta a b) = (g_Beta (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b))"
| "open_co_wrt_co_rec k g_5 (g_Refl a) = (g_Refl (open_tm_wrt_co_rec k g_5 a))"
| "open_co_wrt_co_rec k g_5 (g_Refl2 a b g) = (g_Refl2 (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b) (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Sym g) = (g_Sym (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Trans g1 g2) = (g_Trans (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_Sub g) = (g_Sub (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_PiCong rho R g1 g2) = (g_PiCong rho R (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_AbsCong rho R g1 g2) = (g_AbsCong rho R (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_AppCong g1 rho R g2) = (g_AppCong (open_co_wrt_co_rec k g_5 g1) rho R (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_PiFst g) = (g_PiFst (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_CPiFst g) = (g_CPiFst (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_IsoSnd g) = (g_IsoSnd (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_PiSnd g1 g2) = (g_PiSnd (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_CPiCong g1 g3) = (g_CPiCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Suc k) g_5 g3))"
| "open_co_wrt_co_rec k g_5 (g_CAbsCong g1 g3 g4) = (g_CAbsCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Suc k) g_5 g3) (open_co_wrt_co_rec k g_5 g4))"
| "open_co_wrt_co_rec k g_5 (g_CAppCong g g1 g2) = (g_CAppCong (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_CPiSnd g g1 g2) = (g_CPiSnd (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_Cast g1 R g2) = (g_Cast (open_co_wrt_co_rec k g_5 g1) R (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_EqCong g1 A g2) = (g_EqCong (open_co_wrt_co_rec k g_5 g1) (open_tm_wrt_co_rec k g_5 A) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_IsoConv phi1 phi2 g) = (g_IsoConv (open_constraint_wrt_co_rec k g_5 phi1) (open_constraint_wrt_co_rec k g_5 phi2) (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Eta a) = (g_Eta (open_tm_wrt_co_rec k g_5 a))"
| "open_co_wrt_co_rec k g_5 (g_Left g g') = (g_Left (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g'))"
| "open_co_wrt_co_rec k g_5 (g_Right g g') = (g_Right (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g'))"
| "open_brs_wrt_co_rec k g5 (br_None) = (br_None)"
| "open_brs_wrt_co_rec k g5 (br_One K a brs5) = (br_One K (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5))"
| "open_tm_wrt_co_rec k g5 (a_Star) = (a_Star)"
| "open_tm_wrt_co_rec k g5 (a_Var_b idx) = (a_Var_b idx)"
| "open_tm_wrt_co_rec k g5 (a_Var_f x) = (a_Var_f x)"
| "open_tm_wrt_co_rec k g5 (a_Abs rho A b) = (a_Abs rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_UAbs rho b) = (a_UAbs rho (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_App a nu b) = (a_App (open_tm_wrt_co_rec k g5 a) nu (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_Pi rho A B) = (a_Pi rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 B))"
| "open_tm_wrt_co_rec k g5 (a_CAbs phi b) = (a_CAbs (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Suc k) g5 b))"
| "open_tm_wrt_co_rec k g5 (a_UCAbs b) = (a_UCAbs (open_tm_wrt_co_rec (Suc k) g5 b))"
| "open_tm_wrt_co_rec k g5 (a_CApp a g) = (a_CApp (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g))"
| "open_tm_wrt_co_rec k g5 (a_CPi phi B) = (a_CPi (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Suc k) g5 B))"
| "open_tm_wrt_co_rec k g5 (a_Conv a R g) = (a_Conv (open_tm_wrt_co_rec k g5 a) R (open_co_wrt_co_rec k g5 g))"
| "open_tm_wrt_co_rec k g5 (a_Fam F) = (a_Fam F)"
| "open_tm_wrt_co_rec k g5 (a_Bullet) = (a_Bullet)"
| "open_tm_wrt_co_rec k g5 (a_Pattern R a F Apps5 b1 b2) = (a_Pattern R (open_tm_wrt_co_rec k g5 a) F Apps5 (open_tm_wrt_co_rec k g5 b1) (open_tm_wrt_co_rec k g5 b2))"
| "open_tm_wrt_co_rec k g5 (a_DataCon K) = (a_DataCon K)"
| "open_tm_wrt_co_rec k g5 (a_Case a brs5) = (a_Case (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5))"
| "open_tm_wrt_co_rec k g5 (a_Sub R a) = (a_Sub R (open_tm_wrt_co_rec k g5 a))"
| "open_tm_wrt_co_rec k g5 (a_Coerce) = (a_Coerce)"
| "open_tm_wrt_co_rec k g5 (a_SrcApp a b) = (a_SrcApp (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b))"

fun open_tm_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm" and open_constraint_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> f_constraint \<Rightarrow> f_constraint" and open_co_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> co" and open_brs_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> brs \<Rightarrow> brs" where
  "open_tm_wrt_tm_rec k a5 (a_Star) = (a_Star)"
| "open_tm_wrt_tm_rec k a5 (a_Var_b idx) = (if idx < k then a_Var_b idx else if idx = k then a5 else a_Var_b (idx - 1))"
| "open_tm_wrt_tm_rec k a5 (a_Var_f x) = (a_Var_f x)"
| "open_tm_wrt_tm_rec k a5 (a_Abs rho A b) = (a_Abs rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Suc k) a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_UAbs rho b) = (a_UAbs rho (open_tm_wrt_tm_rec (Suc k) a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_App a nu b) = (a_App (open_tm_wrt_tm_rec k a5 a) nu (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_Pi rho A B) = (a_Pi rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Suc k) a5 B))"
| "open_tm_wrt_tm_rec k a5 (a_CAbs phi b) = (a_CAbs (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_UCAbs b) = (a_UCAbs (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_CApp a g) = (a_CApp (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g))"
| "open_tm_wrt_tm_rec k a5 (a_CPi phi B) = (a_CPi (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 B))"
| "open_tm_wrt_tm_rec k a5 (a_Conv a R g) = (a_Conv (open_tm_wrt_tm_rec k a5 a) R (open_co_wrt_tm_rec k a5 g))"
| "open_tm_wrt_tm_rec k a5 (a_Fam F) = (a_Fam F)"
| "open_tm_wrt_tm_rec k a5 (a_Bullet) = (a_Bullet)"
| "open_tm_wrt_tm_rec k a5 (a_Pattern R a F Apps5 b1 b2) = (a_Pattern R (open_tm_wrt_tm_rec k a5 a) F Apps5 (open_tm_wrt_tm_rec k a5 b1) (open_tm_wrt_tm_rec k a5 b2))"
| "open_tm_wrt_tm_rec k a5 (a_DataCon K) = (a_DataCon K)"
| "open_tm_wrt_tm_rec k a5 (a_Case a brs5) = (a_Case (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5))"
| "open_tm_wrt_tm_rec k a5 (a_Sub R a) = (a_Sub R (open_tm_wrt_tm_rec k a5 a))"
| "open_tm_wrt_tm_rec k a5 (a_Coerce) = (a_Coerce)"
| "open_tm_wrt_tm_rec k a5 (a_SrcApp a b) = (a_SrcApp (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b))"
| "open_constraint_wrt_tm_rec k a5 (Eq a b A R) = (Eq (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_tm_wrt_tm_rec k a5 A) R)"
| "open_co_wrt_tm_rec k a5 (g_Triv) = (g_Triv)"
| "open_co_wrt_tm_rec k a5 (g_Var_b idx) = (g_Var_b idx)"
| "open_co_wrt_tm_rec k a5 (g_Var_f c) = (g_Var_f c)"
| "open_co_wrt_tm_rec k a5 (g_Beta a b) = (g_Beta (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b))"
| "open_co_wrt_tm_rec k a5 (g_Refl a) = (g_Refl (open_tm_wrt_tm_rec k a5 a))"
| "open_co_wrt_tm_rec k a5 (g_Refl2 a b g) = (g_Refl2 (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Sym g) = (g_Sym (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Trans g1 g2) = (g_Trans (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_Sub g) = (g_Sub (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_PiCong rho R g1 g2) = (g_PiCong rho R (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Suc k) a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_AbsCong rho R g1 g2) = (g_AbsCong rho R (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Suc k) a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_AppCong g1 rho R g2) = (g_AppCong (open_co_wrt_tm_rec k a5 g1) rho R (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_PiFst g) = (g_PiFst (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_CPiFst g) = (g_CPiFst (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_IsoSnd g) = (g_IsoSnd (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_PiSnd g1 g2) = (g_PiSnd (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_CPiCong g1 g3) = (g_CPiCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3))"
| "open_co_wrt_tm_rec k a5 (g_CAbsCong g1 g3 g4) = (g_CAbsCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3) (open_co_wrt_tm_rec k a5 g4))"
| "open_co_wrt_tm_rec k a5 (g_CAppCong g g1 g2) = (g_CAppCong (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_CPiSnd g g1 g2) = (g_CPiSnd (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_Cast g1 R g2) = (g_Cast (open_co_wrt_tm_rec k a5 g1) R (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_EqCong g1 A g2) = (g_EqCong (open_co_wrt_tm_rec k a5 g1) (open_tm_wrt_tm_rec k a5 A) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_IsoConv phi1 phi2 g) = (g_IsoConv (open_constraint_wrt_tm_rec k a5 phi1) (open_constraint_wrt_tm_rec k a5 phi2) (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Eta a) = (g_Eta (open_tm_wrt_tm_rec k a5 a))"
| "open_co_wrt_tm_rec k a5 (g_Left g g') = (g_Left (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g'))"
| "open_co_wrt_tm_rec k a5 (g_Right g g') = (g_Right (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g'))"
| "open_brs_wrt_tm_rec k a5 (br_None) = (br_None)"
| "open_brs_wrt_tm_rec k a5 (br_One K a brs5) = (br_One K (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5))"
abbreviation open_co_wrt_tm where "open_co_wrt_tm a5 g_5 \<equiv> open_co_wrt_tm_rec 0 g_5 a5"
abbreviation open_co_wrt_co where "open_co_wrt_co g_5 g__6 \<equiv> open_co_wrt_co_rec 0 g__6 g_5"
abbreviation open_tm_wrt_tm where "open_tm_wrt_tm a5 a_6 \<equiv> open_tm_wrt_tm_rec 0 a_6 a5"
abbreviation open_tm_wrt_co where "open_tm_wrt_co g5 a5 \<equiv> open_tm_wrt_co_rec 0 a5 g5"

fun fv_tm_tm_co :: "co \<Rightarrow> nat fset" and fv_tm_tm_brs :: "brs \<Rightarrow> nat fset" and fv_tm_tm_tm :: "tm \<Rightarrow> nat fset" and fv_tm_tm_constraint :: "f_constraint \<Rightarrow> nat fset" where
  "fv_tm_tm_co (g_Triv) = ({||})"
| "fv_tm_tm_co (g_Var_b idx) = ({||})"
| "fv_tm_tm_co (g_Var_f c) = ({||})"
| "fv_tm_tm_co (g_Beta a b) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_co (g_Refl a) = ((fv_tm_tm_tm a))"
| "fv_tm_tm_co (g_Refl2 a b g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_co (g_Sym g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_Trans g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_Sub g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_PiCong rho R g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_AbsCong rho R g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_AppCong g1 rho R g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_PiFst g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_CPiFst g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_IsoSnd g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_PiSnd g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_CPiCong g1 g3) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g3))"
| "fv_tm_tm_co (g_CAbsCong g1 g3 g4) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g3) |\<union>| (fv_tm_tm_co g4))"
| "fv_tm_tm_co (g_CAppCong g g1 g2) = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_CPiSnd g g1 g2) = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_Cast g1 R g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_EqCong g1 A g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_tm A) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_IsoConv phi1 phi2 g) = ((fv_tm_tm_constraint phi1) |\<union>| (fv_tm_tm_constraint phi2) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_co (g_Eta a) = ((fv_tm_tm_tm a))"
| "fv_tm_tm_co (g_Left g g') = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g'))"
| "fv_tm_tm_co (g_Right g g') = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g'))"
| "fv_tm_tm_brs (br_None) = ({||})"
| "fv_tm_tm_brs (br_One K a brs5) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_brs brs5))"
| "fv_tm_tm_tm (a_Star) = ({||})"
| "fv_tm_tm_tm (a_Var_b idx) = ({||})"
| "fv_tm_tm_tm (a_Var_f x) = ({|x|})"
| "fv_tm_tm_tm (a_Abs rho A b) = ((fv_tm_tm_tm A) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_UAbs rho b) = ((fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_App a nu b) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_Pi rho A B) = ((fv_tm_tm_tm A) |\<union>| (fv_tm_tm_tm B))"
| "fv_tm_tm_tm (a_CAbs phi b) = ((fv_tm_tm_constraint phi) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_UCAbs b) = ((fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_CApp a g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_tm (a_CPi phi B) = ((fv_tm_tm_constraint phi) |\<union>| (fv_tm_tm_tm B))"
| "fv_tm_tm_tm (a_Conv a R g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_tm (a_Fam F) = ({||})"
| "fv_tm_tm_tm (a_Bullet) = ({||})"
| "fv_tm_tm_tm (a_Pattern R a F Apps5 b1 b2) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b1) |\<union>| (fv_tm_tm_tm b2))"
| "fv_tm_tm_tm (a_DataCon K) = ({||})"
| "fv_tm_tm_tm (a_Case a brs5) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_brs brs5))"
| "fv_tm_tm_tm (a_Sub R a) = ((fv_tm_tm_tm a))"
| "fv_tm_tm_tm (a_Coerce) = ({||})"
| "fv_tm_tm_tm (a_SrcApp a b) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_constraint (Eq a b A R) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b) |\<union>| (fv_tm_tm_tm A))"

fun tm_subst_tm_co :: "tm \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" and tm_subst_tm_brs :: "tm \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs" and tm_subst_tm_tm :: "tm \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" and tm_subst_tm_constraint :: "tm \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "tm_subst_tm_co a5 x5 (g_Triv) = (g_Triv)"
| "tm_subst_tm_co a5 x5 (g_Var_b idx) = (g_Var_b idx)"
| "tm_subst_tm_co a5 x5 (g_Var_f c) = (g_Var_f c)"
| "tm_subst_tm_co a5 x5 (g_Beta a b) = (g_Beta (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_co a5 x5 (g_Refl a) = (g_Refl (tm_subst_tm_tm a5 x5 a))"
| "tm_subst_tm_co a5 x5 (g_Refl2 a b g) = (g_Refl2 (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_tm a5 x5 b) (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_Sym g) = (g_Sym (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_Trans g1 g2) = (g_Trans (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_Sub g) = (g_Sub (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_PiCong rho R g1 g2) = (g_PiCong rho R (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_AbsCong rho R g1 g2) = (g_AbsCong rho R (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_AppCong g1 rho R g2) = (g_AppCong (tm_subst_tm_co a5 x5 g1) rho R (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_PiFst g) = (g_PiFst (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_CPiFst g) = (g_CPiFst (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_IsoSnd g) = (g_IsoSnd (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_PiSnd g1 g2) = (g_PiSnd (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_CPiCong g1 g3) = (g_CPiCong (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g3))"
| "tm_subst_tm_co a5 x5 (g_CAbsCong g1 g3 g4) = (g_CAbsCong (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g3) (tm_subst_tm_co a5 x5 g4))"
| "tm_subst_tm_co a5 x5 (g_CAppCong g g1 g2) = (g_CAppCong (tm_subst_tm_co a5 x5 g) (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_CPiSnd g g1 g2) = (g_CPiSnd (tm_subst_tm_co a5 x5 g) (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_Cast g1 R g2) = (g_Cast (tm_subst_tm_co a5 x5 g1) R (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_EqCong g1 A g2) = (g_EqCong (tm_subst_tm_co a5 x5 g1) (tm_subst_tm_tm a5 x5 A) (tm_subst_tm_co a5 x5 g2))"
| "tm_subst_tm_co a5 x5 (g_IsoConv phi1 phi2 g) = (g_IsoConv (tm_subst_tm_constraint a5 x5 phi1) (tm_subst_tm_constraint a5 x5 phi2) (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_co a5 x5 (g_Eta a) = (g_Eta (tm_subst_tm_tm a5 x5 a))"
| "tm_subst_tm_co a5 x5 (g_Left g g') = (g_Left (tm_subst_tm_co a5 x5 g) (tm_subst_tm_co a5 x5 g'))"
| "tm_subst_tm_co a5 x5 (g_Right g g') = (g_Right (tm_subst_tm_co a5 x5 g) (tm_subst_tm_co a5 x5 g'))"
| "tm_subst_tm_brs a5 x5 (br_None) = (br_None)"
| "tm_subst_tm_brs a5 x5 (br_One K a brs5) = (br_One K (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_brs a5 x5 brs5))"
| "tm_subst_tm_tm a5 x5 (a_Star) = (a_Star)"
| "tm_subst_tm_tm a5 x5 (a_Var_b idx) = (a_Var_b idx)"
| "tm_subst_tm_tm a5 x5 (a_Var_f x) = ((if x = x5 then a5 else (a_Var_f x)))"
| "tm_subst_tm_tm a5 x5 (a_Abs rho A b) = (a_Abs rho (tm_subst_tm_tm a5 x5 A) (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_tm a5 x5 (a_UAbs rho b) = (a_UAbs rho (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_tm a5 x5 (a_App a nu b) = (a_App (tm_subst_tm_tm a5 x5 a) nu (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_tm a5 x5 (a_Pi rho A B) = (a_Pi rho (tm_subst_tm_tm a5 x5 A) (tm_subst_tm_tm a5 x5 B))"
| "tm_subst_tm_tm a5 x5 (a_CAbs phi b) = (a_CAbs (tm_subst_tm_constraint a5 x5 phi) (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_tm a5 x5 (a_UCAbs b) = (a_UCAbs (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_tm a5 x5 (a_CApp a g) = (a_CApp (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_tm a5 x5 (a_CPi phi B) = (a_CPi (tm_subst_tm_constraint a5 x5 phi) (tm_subst_tm_tm a5 x5 B))"
| "tm_subst_tm_tm a5 x5 (a_Conv a R g) = (a_Conv (tm_subst_tm_tm a5 x5 a) R (tm_subst_tm_co a5 x5 g))"
| "tm_subst_tm_tm a5 x5 (a_Fam F) = (a_Fam F)"
| "tm_subst_tm_tm a5 x5 (a_Bullet) = (a_Bullet)"
| "tm_subst_tm_tm a5 x5 (a_Pattern R a F Apps5 b1 b2) = (a_Pattern R (tm_subst_tm_tm a5 x5 a) F Apps5 (tm_subst_tm_tm a5 x5 b1) (tm_subst_tm_tm a5 x5 b2))"
| "tm_subst_tm_tm a5 x5 (a_DataCon K) = (a_DataCon K)"
| "tm_subst_tm_tm a5 x5 (a_Case a brs5) = (a_Case (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_brs a5 x5 brs5))"
| "tm_subst_tm_tm a5 x5 (a_Sub R a) = (a_Sub R (tm_subst_tm_tm a5 x5 a))"
| "tm_subst_tm_tm a5 x5 (a_Coerce) = (a_Coerce)"
| "tm_subst_tm_tm a5 x5 (a_SrcApp a b) = (a_SrcApp (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_tm a5 x5 b))"
| "tm_subst_tm_constraint a5 x5 (Eq a b A R) = (Eq (tm_subst_tm_tm a5 x5 a) (tm_subst_tm_tm a5 x5 b) (tm_subst_tm_tm a5 x5 A) R)"

fun role_min where
  "role_min Nom r = Nom"
| "role_min r Nom = Nom"
| "role_min Rep Rep = Rep"
definition param where "param a b = role_min a b"
fun app_role where "app_role (Rho r) a = Nom" | "app_role (Role r) a = param r a"

fun apply_pattern_args where
  "apply_pattern_args a [] = a"
| "apply_pattern_args a (p_Tm nu b # rest) = apply_pattern_args (a_App a nu b) rest"
| "apply_pattern_args a (p_Co g # rest) = apply_pattern_args (a_CApp a g) rest"

fun A_snoc where "A_snoc A_nil x = A_cons x A_nil" | "A_snoc (A_cons y ys) x = A_cons y (A_snoc ys x)"

definition Star :: nat where "Star = 0"
definition Fix :: nat where "Fix = 1"
definition FixVar1 :: nat where "FixVar1 = 2"
definition FixVar2 :: nat where "FixVar2 = 3"
definition FixPat :: tm where "FixPat = a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Role Nom) (a_Var_f FixVar2)"
definition FixDef :: tm where "FixDef = a_App (a_Var_f FixVar2) (Rho Rel) (a_App (a_App (a_Fam Fix) (Rho Irrel) a_Bullet) (Rho Rel) (a_Var_f FixVar2))"
definition FixTy :: tm where "FixTy = a_Pi Irrel a_Star (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))"
definition toplevel :: f_sig where "toplevel = [(Fix, Ax FixPat FixDef FixTy Nom [Nom])]"

inductive lc_co :: "co \<Rightarrow> bool" and lc_brs :: "brs \<Rightarrow> bool" and lc_tm :: "tm \<Rightarrow> bool" and lc_constraint :: "f_constraint \<Rightarrow> bool" where
  lc_g_Triv: "lc_co g_Triv"
| lc_g_Var_f: "lc_co (g_Var_f c)"
| lc_g_Beta: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> lc_co (g_Beta a b)"
| lc_g_Refl: "(lc_tm a) \<Longrightarrow> lc_co (g_Refl a)"
| lc_g_Refl2: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_co (g_Refl2 a b g)"
| lc_g_Sym: "(lc_co g) \<Longrightarrow> lc_co (g_Sym g)"
| lc_g_Trans: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_Trans g1 g2)"
| lc_g_Sub: "(lc_co g) \<Longrightarrow> lc_co (g_Sub g)"
| lc_g_PiCong: "(lc_co g1) \<Longrightarrow> (\<forall>x. (lc_co (open_co_wrt_tm g2 (a_Var_f x)))) \<Longrightarrow> lc_co (g_PiCong rho R g1 g2)"
| lc_g_AbsCong: "(lc_co g1) \<Longrightarrow> (\<forall>x. (lc_co (open_co_wrt_tm g2 (a_Var_f x)))) \<Longrightarrow> lc_co (g_AbsCong rho R g1 g2)"
| lc_g_AppCong: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_AppCong g1 rho R g2)"
| lc_g_PiFst: "(lc_co g) \<Longrightarrow> lc_co (g_PiFst g)"
| lc_g_CPiFst: "(lc_co g) \<Longrightarrow> lc_co (g_CPiFst g)"
| lc_g_IsoSnd: "(lc_co g) \<Longrightarrow> lc_co (g_IsoSnd g)"
| lc_g_PiSnd: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_PiSnd g1 g2)"
| lc_g_CPiCong: "(lc_co g1) \<Longrightarrow> (\<forall>c. (lc_co (open_co_wrt_co g3 (g_Var_f c)))) \<Longrightarrow> lc_co (g_CPiCong g1 g3)"
| lc_g_CAbsCong: "(lc_co g1) \<Longrightarrow> (\<forall>c. (lc_co (open_co_wrt_co g3 (g_Var_f c)))) \<Longrightarrow> (lc_co g4) \<Longrightarrow> lc_co (g_CAbsCong g1 g3 g4)"
| lc_g_CAppCong: "(lc_co g) \<Longrightarrow> (lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_CAppCong g g1 g2)"
| lc_g_CPiSnd: "(lc_co g) \<Longrightarrow> (lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_CPiSnd g g1 g2)"
| lc_g_Cast: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_Cast g1 R g2)"
| lc_g_EqCong: "(lc_co g1) \<Longrightarrow> (lc_tm A) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_EqCong g1 A g2)"
| lc_g_IsoConv: "(lc_constraint phi1) \<Longrightarrow> (lc_constraint phi2) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_co (g_IsoConv phi1 phi2 g)"
| lc_g_Eta: "(lc_tm a) \<Longrightarrow> lc_co (g_Eta a)"
| lc_g_Left: "(lc_co g) \<Longrightarrow> (lc_co g') \<Longrightarrow> lc_co (g_Left g g')"
| lc_g_Right: "(lc_co g) \<Longrightarrow> (lc_co g') \<Longrightarrow> lc_co (g_Right g g')"
| lc_br_None: "lc_brs br_None"
| lc_br_One: "(lc_tm a) \<Longrightarrow> (lc_brs brs5) \<Longrightarrow> lc_brs (br_One K a brs5)"
| lc_a_Star: "lc_tm a_Star"
| lc_a_Var_f: "lc_tm (a_Var_f x)"
| lc_a_Abs: "(lc_tm A) \<Longrightarrow> (\<forall>x. (lc_tm (open_tm_wrt_tm b (a_Var_f x)))) \<Longrightarrow> lc_tm (a_Abs rho A b)"
| lc_a_UAbs: "(\<forall>x. (lc_tm (open_tm_wrt_tm b (a_Var_f x)))) \<Longrightarrow> lc_tm (a_UAbs rho b)"
| lc_a_App: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> lc_tm (a_App a nu b)"
| lc_a_Pi: "(lc_tm A) \<Longrightarrow> (\<forall>x. (lc_tm (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> lc_tm (a_Pi rho A B)"
| lc_a_CAbs: "(lc_constraint phi) \<Longrightarrow> (\<forall>c. (lc_tm (open_tm_wrt_co b (g_Var_f c)))) \<Longrightarrow> lc_tm (a_CAbs phi b)"
| lc_a_UCAbs: "(\<forall>c. (lc_tm (open_tm_wrt_co b (g_Var_f c)))) \<Longrightarrow> lc_tm (a_UCAbs b)"
| lc_a_CApp: "(lc_tm a) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_tm (a_CApp a g)"
| lc_a_CPi: "(lc_constraint phi) \<Longrightarrow> (\<forall>c. (lc_tm (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> lc_tm (a_CPi phi B)"
| lc_a_Conv: "(lc_tm a) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_tm (a_Conv a R g)"
| lc_a_Fam: "lc_tm (a_Fam F)"
| lc_a_Bullet: "lc_tm a_Bullet"
| lc_a_Pattern: "(lc_tm a) \<Longrightarrow> (lc_tm b1) \<Longrightarrow> (lc_tm b2) \<Longrightarrow> lc_tm (a_Pattern R a F Apps5 b1 b2)"
| lc_a_DataCon: "lc_tm (a_DataCon K)"
| lc_a_Case: "(lc_tm a) \<Longrightarrow> (lc_brs brs5) \<Longrightarrow> lc_tm (a_Case a brs5)"
| lc_a_Sub: "(lc_tm a) \<Longrightarrow> lc_tm (a_Sub R a)"
| lc_a_Coerce: "lc_tm a_Coerce"
| lc_a_SrcApp: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> lc_tm (a_SrcApp a b)"
| lc_Eq: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm A) \<Longrightarrow> lc_constraint (Eq a b A R)"


inductive SubRole :: "role \<Rightarrow> role \<Rightarrow> bool" where
  NomBot: "SubRole Nom R"
| RepTop: "SubRole R Rep"
| Refl: "SubRole R R"
| Trans: "(SubRole R1 R2) \<Longrightarrow> (SubRole R2 R3) \<Longrightarrow> SubRole R1 R3"


inductive RolePath :: "tm \<Rightarrow> roles \<Rightarrow> bool" where
  RolePath_AbsConst: "(binds F (Cs A Rs) toplevel) \<Longrightarrow> RolePath (a_Fam F) Rs"
| RolePath_Const: "(binds F (Ax p a A R1 Rs) toplevel) \<Longrightarrow> RolePath (a_Fam F) Rs"
| RolePath_TApp: "(lc_tm b) \<Longrightarrow> (RolePath a (R1 # Rs)) \<Longrightarrow> RolePath (a_App a (Role R1) b) Rs"
| RolePath_App: "(lc_tm b) \<Longrightarrow> (RolePath a (Nom # Rs)) \<Longrightarrow> RolePath (a_App a (Rho Rel) b) Rs"
| RolePath_IApp: "(RolePath a Rs) \<Longrightarrow> RolePath (a_App a (Rho Irrel) a_Bullet) Rs"
| RolePath_CApp: "(RolePath a Rs) \<Longrightarrow> RolePath (a_CApp a g_Triv) Rs"


inductive AppsPath :: "role \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> Apps \<Rightarrow> bool" where
  AppsPath_AbsConst: "(binds F (Cs A Rs) toplevel) \<Longrightarrow> AppsPath R (a_Fam F) F A_nil"
| AppsPath_Const: "(binds F (Ax p a A R1 Rs) toplevel) \<Longrightarrow> (\<not> (SubRole R1 R)) \<Longrightarrow> AppsPath R (a_Fam F) F A_nil"
| AppsPath_App: "(lc_tm b') \<Longrightarrow> (AppsPath R a F Apps5) \<Longrightarrow> AppsPath R (a_App a (Role R1) b') F (A_snoc Apps5 (A_Tm (Role R1)))"
| AppsPath_IApp: "(lc_tm b) \<Longrightarrow> (AppsPath R a F Apps5) \<Longrightarrow> AppsPath R (a_App a (Rho Irrel) b) F (A_snoc Apps5 (A_Tm (Rho Irrel)))"
| AppsPath_CApp: "(AppsPath R a F Apps5) \<Longrightarrow> AppsPath R (a_CApp a g_Triv) F (A_snoc Apps5 A_Co)"


inductive AppRoles :: "Apps \<Rightarrow> roles \<Rightarrow> bool" and SatApp :: "nat \<Rightarrow> Apps \<Rightarrow> bool" where
  AR_nil: "AppRoles A_nil []"
| AR_consTApp: "(AppRoles Apps5 Rs) \<Longrightarrow> AppRoles (A_cons (A_Tm (Role R1)) Apps5) (R1 # Rs)"
| AR_consApp: "(AppRoles Apps5 Rs) \<Longrightarrow> AppRoles (A_cons (A_Tm (Rho Rel)) Apps5) (Nom # Rs)"
| AR_consIApp: "(AppRoles Apps5 Rs) \<Longrightarrow> AppRoles (A_cons (A_Tm (Rho Irrel)) Apps5) Rs"
| AR_consCApp: "(AppRoles Apps5 Rs) \<Longrightarrow> AppRoles (A_cons A_Co Apps5) Rs"
| Sat_Const: "(binds F (Cs A Rs) toplevel) \<Longrightarrow> (AppRoles Apps5 Rs) \<Longrightarrow> SatApp F Apps5"
| Sat_Axiom: "(binds F (Ax p a0 A1 R1 Rs) toplevel) \<Longrightarrow> (\<not> (SubRole R1 Nom)) \<Longrightarrow> (AppRoles Apps5 Rs) \<Longrightarrow> SatApp F Apps5"


inductive Rename :: "tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> available_props \<Rightarrow> available_props \<Rightarrow> bool" where
  Rename_Base: "(lc_tm a) \<Longrightarrow> Rename (a_Fam F) a (a_Fam F) a D {||}"
| Rename_AppRel: "(Rename p1 a1 p2 a2 D D') \<Longrightarrow> (\<not> (y |\<in>| (D |\<union>| D'))) \<Longrightarrow> Rename (a_App p1 (Role R) (a_Var_f x)) a1 (a_App p2 (Role R) (a_Var_f y)) (tm_subst_tm_tm (a_Var_f y) x a2) D ({|y|} |\<union>| D')"
| Rename_AppIrrel: "(Rename p1 a1 p2 a2 D D') \<Longrightarrow> Rename (a_App p1 (Rho Irrel) a_Bullet) a1 (a_App p2 (Rho Irrel) a_Bullet) a2 D D'"
| Rename_CApp: "(Rename p1 a1 p2 a2 D D') \<Longrightarrow> Rename (a_CApp p1 g_Triv) a1 (a_CApp p2 g_Triv) a2 D D'"


inductive MatchSubst :: "tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  MatchSubst_Const: "(lc_tm b) \<Longrightarrow> MatchSubst (a_Fam F) (a_Fam F) b b"
| MatchSubst_AppRelR: "(lc_tm a) \<Longrightarrow> (MatchSubst a1 p1 b1 b2) \<Longrightarrow> MatchSubst (a_App a1 (Role R) a) (a_App p1 (Role R) (a_Var_f x)) b1 (tm_subst_tm_tm a x b2)"
| MatchSubst_AppIrrel: "(lc_tm a) \<Longrightarrow> (MatchSubst a1 p1 b1 b2) \<Longrightarrow> MatchSubst (a_App a1 (Rho Irrel) a) (a_App p1 (Rho Irrel) a_Bullet) b1 b2"
| MatchSubst_CApp: "(MatchSubst a1 a2 b1 b2) \<Longrightarrow> MatchSubst (a_CApp a1 g_Triv) (a_CApp a2 g_Triv) b1 b2"


inductive tm_pattern_agree :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  tm_pattern_agree_Const: "tm_pattern_agree (a_Fam F) (a_Fam F)"
| tm_pattern_agree_AppRelR: "(lc_tm a2) \<Longrightarrow> (tm_pattern_agree a1 p1) \<Longrightarrow> tm_pattern_agree (a_App a1 (Role R) a2) (a_App p1 (Role R) (a_Var_f x))"
| tm_pattern_agree_AppIrrel: "(lc_tm a) \<Longrightarrow> (tm_pattern_agree a1 p1) \<Longrightarrow> tm_pattern_agree (a_App a1 (Rho Irrel) a) (a_App p1 (Rho Irrel) a_Bullet)"
| tm_pattern_agree_CApp: "(tm_pattern_agree a1 p1) \<Longrightarrow> tm_pattern_agree (a_CApp a1 g_Triv) (a_CApp p1 g_Triv)"


inductive tm_subpattern_agree :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  tm_subpattern_agree_Base: "(tm_pattern_agree a p) \<Longrightarrow> tm_subpattern_agree a p"
| tm_subpattern_agree_AppRelR: "(tm_subpattern_agree a p) \<Longrightarrow> tm_subpattern_agree a (a_App p (Role R) (a_Var_f x))"
| tm_subpattern_agree_AppIrrel: "(tm_subpattern_agree a p) \<Longrightarrow> tm_subpattern_agree a (a_App p (Rho Irrel) a_Bullet)"
| tm_subpattern_agree_CAppp: "(tm_subpattern_agree a p) \<Longrightarrow> tm_subpattern_agree a (a_CApp p g_Triv)"


inductive subtm_pattern_agree :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  subtm_pattern_agree_Base: "(tm_pattern_agree a p) \<Longrightarrow> subtm_pattern_agree a p"
| subtm_pattern_agree_App: "(lc_tm a2) \<Longrightarrow> (subtm_pattern_agree a p) \<Longrightarrow> subtm_pattern_agree (a_App a nu a2) p"
| subtm_pattern_agree_CAppp: "(subtm_pattern_agree a p) \<Longrightarrow> subtm_pattern_agree (a_CApp a g_Triv) p"


inductive ValuePath :: "tm \<Rightarrow> nat \<Rightarrow> bool" where
  ValuePath_AbsConst: "(binds F (Cs A Rs) toplevel) \<Longrightarrow> ValuePath (a_Fam F) F"
| ValuePath_Const: "(binds F (Ax p a A R1 Rs) toplevel) \<Longrightarrow> ValuePath (a_Fam F) F"
| ValuePath_App: "(lc_tm b') \<Longrightarrow> (ValuePath a F) \<Longrightarrow> ValuePath (a_App a nu b') F"
| ValuePath_CApp: "(ValuePath a F) \<Longrightarrow> ValuePath (a_CApp a g_Triv) F"


inductive CasePath :: "role \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> bool" where
  CasePath_AbsConst: "(ValuePath a F) \<Longrightarrow> (binds F (Cs A Rs) toplevel) \<Longrightarrow> CasePath R a F"
| CasePath_Const: "(ValuePath a F) \<Longrightarrow> (binds F (Ax p b A R1 Rs) toplevel) \<Longrightarrow> (\<not> (SubRole R1 R)) \<Longrightarrow> CasePath R a F"
| CasePath_UnMatch: "(ValuePath a F) \<Longrightarrow> (binds F (Ax p b A R1 Rs) toplevel) \<Longrightarrow> (\<not> (subtm_pattern_agree a p)) \<Longrightarrow> CasePath R a F"


inductive ApplyArgs :: "tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  ApplyArgs_Const: "(lc_tm b) \<Longrightarrow> ApplyArgs (a_Fam F) b b"
| ApplyArgs_AppRole: "(lc_tm a') \<Longrightarrow> (ApplyArgs a b b') \<Longrightarrow> ApplyArgs (a_App a (Role R) a') b (a_App b' (Rho Rel) a')"
| ApplyArgs_AppRho: "(lc_tm a') \<Longrightarrow> (ApplyArgs a b b') \<Longrightarrow> ApplyArgs (a_App a (Rho rho) a') b (a_App b' (Rho rho) a')"
| ApplyArgs_CApp: "(ApplyArgs a b b') \<Longrightarrow> ApplyArgs (a_CApp a g_Triv) b (a_CApp b' g_Triv)"


inductive Value :: "role \<Rightarrow> tm \<Rightarrow> bool" where
  Value_Star: "Value R a_Star"
| Value_Pi: "(lc_tm A) \<Longrightarrow> (lc_tm (a_Pi rho A B)) \<Longrightarrow> Value R (a_Pi rho A B)"
| Value_CPi: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CPi phi B)) \<Longrightarrow> Value R (a_CPi phi B)"
| Value_AbsRel: "(lc_tm A) \<Longrightarrow> (lc_tm (a_Abs Rel A a)) \<Longrightarrow> Value R (a_Abs Rel A a)"
| Value_UAbsRel: "(lc_tm (a_UAbs Rel a)) \<Longrightarrow> Value R (a_UAbs Rel a)"
| Value_UAbsIrrel: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Value R (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> Value R (a_UAbs Irrel a)"
| Value_CAbs: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CAbs phi a)) \<Longrightarrow> Value R (a_CAbs phi a)"
| Value_UCAbs: "(lc_tm (a_UCAbs a)) \<Longrightarrow> Value R (a_UCAbs a)"
| Value_Path: "(CasePath R a F) \<Longrightarrow> Value R a"


inductive roleing :: "role_context \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" where
  role_a_Bullet: "(uniq W) \<Longrightarrow> roleing W a_Bullet R"
| role_a_Star: "(uniq W) \<Longrightarrow> roleing W a_Star R"
| role_a_Var: "(uniq W) \<Longrightarrow> (binds x R W) \<Longrightarrow> (SubRole R R1) \<Longrightarrow> roleing W (a_Var_f x) R1"
| role_a_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (roleing ([(x, Nom)] @ W) (open_tm_wrt_tm a (a_Var_f x)) R)) \<Longrightarrow> roleing W (a_UAbs rho a) R"
| role_a_App: "(roleing W a R) \<Longrightarrow> (roleing W b Nom) \<Longrightarrow> roleing W (a_App a (Rho rho) b) R"
| role_a_TApp: "(roleing W a R) \<Longrightarrow> (roleing W b (param R1 R)) \<Longrightarrow> roleing W (a_App a (Role R1) b) R"
| role_a_Pi: "(roleing W A R) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (roleing ([(x, Nom)] @ W) (open_tm_wrt_tm B (a_Var_f x)) R)) \<Longrightarrow> roleing W (a_Pi rho A B) R"
| role_a_CPi: "(roleing W a R1) \<Longrightarrow> (roleing W b R1) \<Longrightarrow> (roleing W A Rep) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (roleing W (open_tm_wrt_co B (g_Var_f c)) R)) \<Longrightarrow> roleing W (a_CPi (Eq a b A R1) B) R"
| role_a_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (roleing W (open_tm_wrt_co b (g_Var_f c)) R)) \<Longrightarrow> roleing W (a_UCAbs b) R"
| role_a_CApp: "(roleing W a R) \<Longrightarrow> roleing W (a_CApp a g_Triv) R"
| role_a_Const: "(uniq W) \<Longrightarrow> (binds F (Cs A Rs) toplevel) \<Longrightarrow> roleing W (a_Fam F) R"
| role_a_Fam: "(uniq W) \<Longrightarrow> (binds F (Ax p a A R Rs) toplevel) \<Longrightarrow> roleing W (a_Fam F) R1"
| role_a_Pattern: "(roleing W a Nom) \<Longrightarrow> (roleing W b1 R1) \<Longrightarrow> (roleing W b2 R1) \<Longrightarrow> roleing W (a_Pattern Nom a F Apps5 b1 b2) R1"


text \<open>
  Isabelle 2025's generated induction proof fails on the literal True
  premise of Rho_Rel. Generate the same predicate and introduction rules
  and derive the induction rule from the case rule below.
\<close>

ML \<open>
  fun add_cases_only (flags: Inductive.flags) =
    Inductive.add_ind_def
      {quiet_mode = #quiet_mode flags, verbose = #verbose flags,
       alt_name = #alt_name flags, coind = #coind flags,
       no_elim = #no_elim flags, no_ind = true, skip_mono = #skip_mono flags}

  val _ =
    Outer_Syntax.local_theory \<^command_keyword>\<open>inductive_cases_only\<close>
      "define an inductive predicate with introduction and case rules"
      (Inductive.gen_ind_decl add_cases_only false)
\<close>

inductive_cases_only RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"


lemma RhoCheck_induct [case_names Rho_Rel Rho_IrrRel]:
  assumes "RhoCheck r x A"
    and "\<And>x A. True \<Longrightarrow> P Rel x A"
    and "\<And>x A. x |\<notin>| fv_tm_tm_tm A \<Longrightarrow> P Irrel x A"
  shows "P r x A"
  using assms by (cases rule: RhoCheck.cases) auto

inductive Par :: "role_context \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" and MultiPar :: "role_context \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" and joins :: "role_context \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" where
  Par_Refl: "(roleing W a R) \<Longrightarrow> Par W a a R"
| Par_Beta: "(Par W a (a_UAbs rho a') R) \<Longrightarrow> (Par W b b' Nom) \<Longrightarrow> Par W (a_App a (Rho rho) b) (open_tm_wrt_tm a' b') R"
| Par_App: "(Par W a a' R) \<Longrightarrow> (Par W b b' (app_role nu R)) \<Longrightarrow> Par W (a_App a nu b) (a_App a' nu b') R"
| Par_CBeta: "(Par W a (a_UCAbs a') R) \<Longrightarrow> Par W (a_CApp a g_Triv) (open_tm_wrt_co a' g_Triv) R"
| Par_CApp: "(Par W a a' R) \<Longrightarrow> Par W (a_CApp a g_Triv) (a_CApp a' g_Triv) R"
| Par_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Par ([(x, Nom)] @ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R)) \<Longrightarrow> Par W (a_UAbs rho a) (a_UAbs rho a') R"
| Par_Pi: "(Par W A A' R) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Par ([(x, Nom)] @ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R)) \<Longrightarrow> Par W (a_Pi rho A B) (a_Pi rho A' B') R"
| Par_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R)) \<Longrightarrow> Par W (a_UCAbs a) (a_UCAbs a') R"
| Par_CPi: "(Par W A A' Rep) \<Longrightarrow> (Par W a a' R1) \<Longrightarrow> (Par W b b' R1) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Par W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B' (g_Var_f c)) R)) \<Longrightarrow> Par W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1) B') R"
| Par_AxiomBase: "(binds F (Ax (a_Fam F) b A R1 Rs) toplevel) \<Longrightarrow> (SubRole R1 R) \<Longrightarrow> (uniq W) \<Longrightarrow> Par W (a_Fam F) b R"
| Par_AxiomApp: "(binds F (Ax p b A R1 Rs) toplevel) \<Longrightarrow> ((tm_subpattern_agree a p) \<and> (\<not> (tm_pattern_agree a p))) \<Longrightarrow> (Par W a a' R) \<Longrightarrow> (Par W a1 a1' (app_role nu R)) \<Longrightarrow> (Rename p b p' b' ((ctx_dom W) |\<union>| (fv_tm_tm_tm p)) D') \<Longrightarrow> (MatchSubst (a_App a' nu a1') p' b' a2) \<Longrightarrow> (SubRole R1 R) \<Longrightarrow> Par W (a_App a nu a1) a2 R"
| Par_AxiomCApp: "(binds F (Ax p b A R1 Rs) toplevel) \<Longrightarrow> ((tm_subpattern_agree a p) \<and> (\<not> (tm_pattern_agree a p))) \<Longrightarrow> (Par W a a' R) \<Longrightarrow> (Rename p b p' b' ((ctx_dom W) |\<union>| (fv_tm_tm_tm p)) D') \<Longrightarrow> (MatchSubst (a_CApp a' g_Triv) p' b' a2) \<Longrightarrow> (SubRole R1 R) \<Longrightarrow> Par W (a_CApp a g_Triv) a2 R"
| Par_Pattern: "(Par W a a' Nom) \<Longrightarrow> (Par W b1 b1' R0) \<Longrightarrow> (Par W b2 b2' R0) \<Longrightarrow> Par W (a_Pattern Nom a F Apps5 b1 b2) (a_Pattern Nom a' F Apps5 b1' b2') R0"
| Par_PatternTrue: "(Par W a a' Nom) \<Longrightarrow> (Par W b1 b1' R0) \<Longrightarrow> (Par W b2 b2' R0) \<Longrightarrow> (AppsPath Nom a' F Apps5) \<Longrightarrow> (ApplyArgs a' b1' b) \<Longrightarrow> (SatApp F Apps') \<Longrightarrow> Par W (a_Pattern Nom a F Apps5 b1 b2) (a_CApp b g_Triv) R0"
| Par_PatternFalse: "(Par W a a' Nom) \<Longrightarrow> (Par W b1 b1' R0) \<Longrightarrow> (Par W b2 b2' R0) \<Longrightarrow> (Value Nom a') \<Longrightarrow> (\<not> (AppsPath Nom a' F Apps5)) \<Longrightarrow> Par W (a_Pattern Nom a F Apps5 b1 b2) b2' R0"
| MP_Refl: "(lc_tm a) \<Longrightarrow> MultiPar W a a R"
| MP_Step: "(Par W a b R) \<Longrightarrow> (MultiPar W b a' R) \<Longrightarrow> MultiPar W a a' R"
| join: "(MultiPar W a1 b R) \<Longrightarrow> (MultiPar W a2 b R) \<Longrightarrow> joins W a1 a2 R"


inductive Beta :: "tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" and reduction_in_one :: "tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" and reduction :: "tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" where
  Beta_AppAbs: "(lc_tm b) \<Longrightarrow> (Value R (a_UAbs rho v)) \<Longrightarrow> Beta (a_App (a_UAbs rho v) (Rho rho) b) (open_tm_wrt_tm v b) R"
| Beta_CAppCAbs: "(lc_tm (a_UCAbs a')) \<Longrightarrow> Beta (a_CApp (a_UCAbs a') g_Triv) (open_tm_wrt_co a' g_Triv) R"
| Beta_Axiom: "(binds F (Ax p b A R1 Rs) toplevel) \<Longrightarrow> (Rename p b p1 b1 ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm p)) D') \<Longrightarrow> (MatchSubst a p1 b1 b') \<Longrightarrow> (SubRole R1 R) \<Longrightarrow> Beta a b' R"
| Beta_PatternTrue: "(lc_tm b2) \<Longrightarrow> (AppsPath Nom a F Apps5) \<Longrightarrow> (ApplyArgs a b1 b1') \<Longrightarrow> (SatApp F Apps') \<Longrightarrow> Beta (a_Pattern Nom a F Apps5 b1 b2) (a_CApp b1' g_Triv) R"
| Beta_PatternFalse: "(lc_tm b1) \<Longrightarrow> (lc_tm b2) \<Longrightarrow> (Value Nom a) \<Longrightarrow> (\<not> (AppsPath Nom a F Apps5)) \<Longrightarrow> Beta (a_Pattern Nom a F Apps5 b1 b2) b2 R"
| E_AbsTerm: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R)) \<Longrightarrow> reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel a') R"
| E_AppLeft: "(lc_tm b) \<Longrightarrow> (reduction_in_one a a' R) \<Longrightarrow> reduction_in_one (a_App a nu b) (a_App a' nu b) R"
| E_CAppLeft: "(reduction_in_one a a' R) \<Longrightarrow> reduction_in_one (a_CApp a g_Triv) (a_CApp a' g_Triv) R"
| E_Pattern: "(lc_tm b1) \<Longrightarrow> (lc_tm b2) \<Longrightarrow> (reduction_in_one a a' Nom) \<Longrightarrow> reduction_in_one (a_Pattern Nom a F Apps5 b1 b2) (a_Pattern Nom a' F Apps5 b1 b2) R"
| E_Prim: "(Beta a b R) \<Longrightarrow> reduction_in_one a b R"
| Equal: "(lc_tm a) \<Longrightarrow> reduction a a R"
| Step: "(reduction_in_one a b R) \<Longrightarrow> (reduction b a' R) \<Longrightarrow> reduction a a' R"


inductive BranchTyping :: "f_ctx \<Rightarrow> Apps \<Rightarrow> role \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> pattern_args \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  BranchTyping_Base: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm A) \<Longrightarrow> (uniq G) \<Longrightarrow> ((open_tm_wrt_co C1 g_Triv) = C2) \<Longrightarrow> BranchTyping G A_nil Nom a A b pattern_args5 A (a_CPi (Eq a (apply_pattern_args b pattern_args5) A Nom) C1) C2"
| BranchTyping_PiRole: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (BranchTyping ([(x, (Tm A))] @ G) Apps5 Nom a A1 b (pattern_args5 @ [(p_Tm (Role R) (a_Var_f x))]) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x)) C')) \<Longrightarrow> BranchTyping G (A_cons (A_Tm (Role R)) Apps5) Nom a A1 b pattern_args5 (a_Pi Rel A B) (a_Pi Rel A C) C'"
| BranchTyping_PiRel: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (BranchTyping ([(x, (Tm A))] @ G) Apps5 Nom a A1 b (pattern_args5 @ [(p_Tm (Rho Rel) (a_Var_f x))]) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x)) C')) \<Longrightarrow> BranchTyping G (A_cons (A_Tm (Rho Rel)) Apps5) Nom a A1 b pattern_args5 (a_Pi Rel A B) (a_Pi Rel A C) C'"
| BranchTyping_PiIrrel: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (BranchTyping ([(x, (Tm A))] @ G) Apps5 Nom a A1 b (pattern_args5 @ [(p_Tm (Rho Irrel) a_Bullet)]) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x)) C')) \<Longrightarrow> BranchTyping G (A_cons (A_Tm (Rho Irrel)) Apps5) Nom a A1 b pattern_args5 (a_Pi Irrel A B) (a_Pi Irrel A C) C'"
| BranchTyping_CPi: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (BranchTyping ([(c, (Co phi))] @ G) Apps5 Nom a A b (pattern_args5 @ [(p_Co g_Triv)]) (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co C (g_Var_f c)) C')) \<Longrightarrow> BranchTyping G (A_cons A_Co Apps5) Nom a A b pattern_args5 (a_CPi phi B) (a_CPi phi C) C'"


inductive PropWff :: "f_ctx \<Rightarrow> f_constraint \<Rightarrow> bool" and Typing :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and Iso :: "f_ctx \<Rightarrow> available_props \<Rightarrow> f_constraint \<Rightarrow> f_constraint \<Rightarrow> bool" and DefEq :: "f_ctx \<Rightarrow> available_props \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" and Ctx :: "f_ctx \<Rightarrow> bool" where
  E_Wff: "(Typing G a A) \<Longrightarrow> (Typing G b A) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> PropWff G (Eq a b A R)"
| E_Star: "(Ctx G) \<Longrightarrow> Typing G a_Star a_Star"
| E_Var: "(Ctx G) \<Longrightarrow> (binds x (Tm A) G) \<Longrightarrow> Typing G (a_Var_f x) A"
| E_Pi: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Typing ([(x, (Tm A))] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> Typing G (a_Pi rho A B) a_Star"
| E_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Typing ([(x, (Tm A))] @ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> Typing G (a_UAbs rho a) (a_Pi rho A B)"
| E_App: "(Typing G b (a_Pi Rel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> Typing G (a_App b (Rho Rel) a) (open_tm_wrt_tm B a)"
| E_TApp: "(Typing G b (a_Pi Rel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> (RolePath b (R # Rs)) \<Longrightarrow> Typing G (a_App b (Role R) a) (open_tm_wrt_tm B a)"
| E_IApp: "(Typing G b (a_Pi Irrel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> Typing G (a_App b (Rho Irrel) a_Bullet) (open_tm_wrt_tm B a)"
| E_Conv: "(Typing G a A) \<Longrightarrow> (DefEq G (ctx_dom G) A B a_Star Rep) \<Longrightarrow> (Typing G B a_Star) \<Longrightarrow> Typing G a B"
| E_CPi: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Typing ([(c, (Co phi))] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star)) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> Typing G (a_CPi phi B) a_Star"
| E_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Typing ([(c, (Co phi))] @ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> Typing G (a_UCAbs a) (a_CPi phi B)"
| E_CApp: "(Typing G a1 (a_CPi (Eq a b A R) B1)) \<Longrightarrow> (DefEq G (ctx_dom G) a b A R) \<Longrightarrow> Typing G (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv)"
| E_Const: "(Ctx G) \<Longrightarrow> (binds F (Cs A Rs) toplevel) \<Longrightarrow> (Typing [] A a_Star) \<Longrightarrow> Typing G (a_Fam F) A"
| E_Fam: "(Ctx G) \<Longrightarrow> (binds F (Ax p a A R1 Rs) toplevel) \<Longrightarrow> (Typing [] A a_Star) \<Longrightarrow> Typing G (a_Fam F) A"
| E_Case: "(Typing G a A) \<Longrightarrow> (Typing G b1 B) \<Longrightarrow> (Typing G b2 C) \<Longrightarrow> (BranchTyping G Apps5 Nom a A (a_Fam F) [] A1 B C) \<Longrightarrow> (Typing G (a_Fam F) A1) \<Longrightarrow> (SatApp F Apps5) \<Longrightarrow> Typing G (a_Pattern Nom a F Apps5 b1 b2) C"
| E_PropCong: "(DefEq G D A1 A2 A R) \<Longrightarrow> (DefEq G D B1 B2 A R) \<Longrightarrow> Iso G D (Eq A1 B1 A R) (Eq A2 B2 A R)"
| E_IsoConv: "(DefEq G D A B a_Star R0) \<Longrightarrow> (PropWff G (Eq A1 A2 A R)) \<Longrightarrow> (PropWff G (Eq A1 A2 B R)) \<Longrightarrow> Iso G D (Eq A1 A2 A R) (Eq A1 A2 B R)"
| E_CPiFst: "(DefEq G D (a_CPi (Eq a1 a2 A R1) B1) (a_CPi (Eq b1 b2 B R2) B2) a_Star R') \<Longrightarrow> Iso G D (Eq a1 a2 A R1) (Eq b1 b2 B R2)"
| E_Assn: "(Ctx G) \<Longrightarrow> (binds c (Co (Eq a b A R)) G) \<Longrightarrow> (c |\<in>| D) \<Longrightarrow> DefEq G D a b A R"
| E_Refl: "(Typing G a A) \<Longrightarrow> DefEq G D a a A R"
| E_Sym: "(DefEq G D b a A R) \<Longrightarrow> DefEq G D a b A R"
| E_Trans: "(DefEq G D a a1 A R) \<Longrightarrow> (DefEq G D a1 b A R) \<Longrightarrow> DefEq G D a b A R"
| E_Sub: "(DefEq G D a b A R1) \<Longrightarrow> (SubRole R1 R2) \<Longrightarrow> DefEq G D a b A R2"
| E_Beta: "(Typing G a1 B) \<Longrightarrow> (Typing G a2 B) \<Longrightarrow> (Beta a1 a2 R) \<Longrightarrow> DefEq G D a1 a2 B R"
| E_PiCong: "(DefEq G D A1 A2 a_Star R') \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (DefEq ([(x, (Tm A1))] @ G) D (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star R')) \<Longrightarrow> (Typing G A1 a_Star) \<Longrightarrow> (Typing G (a_Pi rho A1 B1) a_Star) \<Longrightarrow> (Typing G (a_Pi rho A2 B2) a_Star) \<Longrightarrow> DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star R'"
| E_AbsCong: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (DefEq ([(x, (Tm A1))] @ G) D (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R')) \<Longrightarrow> (Typing G A1 a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm b1 (a_Var_f x)))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm b2 (a_Var_f x)))) \<Longrightarrow> DefEq G D (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B) R'"
| E_AppCong: "(DefEq G D a1 b1 (a_Pi Rel A B) R') \<Longrightarrow> (DefEq G D a2 b2 A Nom) \<Longrightarrow> DefEq G D (a_App a1 (Rho Rel) a2) (a_App b1 (Rho Rel) b2) (open_tm_wrt_tm B a2) R'"
| E_TAppCong: "(DefEq G D a1 b1 (a_Pi Rel A B) R') \<Longrightarrow> (DefEq G D a2 b2 A (param R R')) \<Longrightarrow> (RolePath a1 (R # Rs)) \<Longrightarrow> (RolePath b1 (R # Rs)) \<Longrightarrow> (Typing G (a_App b1 (Role R) b2) (open_tm_wrt_tm B a2)) \<Longrightarrow> DefEq G D (a_App a1 (Role R) a2) (a_App b1 (Role R) b2) (open_tm_wrt_tm B a2) R'"
| E_IAppCong: "(DefEq G D a1 b1 (a_Pi Irrel A B) R) \<Longrightarrow> (Typing G a A) \<Longrightarrow> DefEq G D (a_App a1 (Rho Irrel) a_Bullet) (a_App b1 (Rho Irrel) a_Bullet) (open_tm_wrt_tm B a) R"
| E_PiFst: "(DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star R') \<Longrightarrow> DefEq G D A1 A2 a_Star R'"
| E_PiSnd: "(DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star R) \<Longrightarrow> (DefEq G D a1 a2 A1 Nom) \<Longrightarrow> DefEq G D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star R"
| E_CPiCong: "(Iso G D (Eq a1 b1 A1 R) (Eq a2 b2 A2 R)) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (DefEq ([(c, (Co (Eq a1 b1 A1 R)))] @ G) D (open_tm_wrt_co A (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) a_Star R')) \<Longrightarrow> (PropWff G (Eq a1 b1 A1 R)) \<Longrightarrow> (Typing G (a_CPi (Eq a1 b1 A1 R) A) a_Star) \<Longrightarrow> (Typing G (a_CPi (Eq a2 b2 A2 R) B) a_Star) \<Longrightarrow> DefEq G D (a_CPi (Eq a1 b1 A1 R) A) (a_CPi (Eq a2 b2 A2 R) B) a_Star R'"
| E_CAbsCong: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (DefEq ([(c, (Co phi1))] @ G) D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) R)) \<Longrightarrow> (PropWff G phi1) \<Longrightarrow> DefEq G D (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B) R"
| E_CAppCong: "(DefEq G D a1 b1 (a_CPi (Eq a b A R) B) R') \<Longrightarrow> (DefEq G (ctx_dom G) a b A R) \<Longrightarrow> DefEq G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv) R'"
| E_CPiSnd: "(DefEq G D (a_CPi (Eq a1 a2 A R) B1) (a_CPi (Eq a1' a2' A' R') B2) a_Star R0) \<Longrightarrow> (DefEq G (ctx_dom G) a1 a2 A R) \<Longrightarrow> (DefEq G (ctx_dom G) a1' a2' A' R') \<Longrightarrow> DefEq G D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star R0"
| E_Cast: "(DefEq G D a b A R) \<Longrightarrow> (Iso G D (Eq a b A R) (Eq a' b' A' R')) \<Longrightarrow> DefEq G D a' b' A' R'"
| E_EqConv: "(DefEq G D a b A R) \<Longrightarrow> (DefEq G (ctx_dom G) A B a_Star Rep) \<Longrightarrow> (Typing G B a_Star) \<Longrightarrow> DefEq G D a b B R"
| E_IsoSnd: "(Iso G D (Eq a b A R1) (Eq a' b' A' R1)) \<Longrightarrow> DefEq G D A A' a_Star Rep"
| E_PatCong: "(DefEq G D a a' A Nom) \<Longrightarrow> (DefEq G D b1 b1' B R0) \<Longrightarrow> (DefEq G D b2 b2' C R0) \<Longrightarrow> (BranchTyping G Apps5 Nom a A (a_Fam F) [] A1 B C) \<Longrightarrow> (BranchTyping G Apps5 Nom a' A (a_Fam F) [] A1 B' C) \<Longrightarrow> (DefEq G D B B' a_Star Rep) \<Longrightarrow> (SatApp F Apps5) \<Longrightarrow> (Typing G (a_Fam F) A1) \<Longrightarrow> DefEq G D (a_Pattern Nom a F Apps5 b1 b2) (a_Pattern Nom a' F Apps5 b1' b2') C R0"
| E_LeftRel: "(CasePath R' (a_App a (Role R1) b) F) \<Longrightarrow> (CasePath R' (a_App a' (Role R1) b') F) \<Longrightarrow> (Typing G a (a_Pi Rel A B)) \<Longrightarrow> (Typing G b A) \<Longrightarrow> (Typing G a' (a_Pi Rel A B)) \<Longrightarrow> (Typing G b' A) \<Longrightarrow> (DefEq G D (a_App a (Role R1) b) (a_App a' (Role R1) b') (open_tm_wrt_tm B b) R') \<Longrightarrow> (DefEq G (ctx_dom G) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep) \<Longrightarrow> DefEq G D a a' (a_Pi Rel A B) R'"
| E_LeftIrrel: "(CasePath R' (a_App a (Rho Irrel) a_Bullet) F) \<Longrightarrow> (CasePath R' (a_App a' (Rho Irrel) a_Bullet) F) \<Longrightarrow> (Typing G a (a_Pi Irrel A B)) \<Longrightarrow> (Typing G b A) \<Longrightarrow> (Typing G a' (a_Pi Irrel A B)) \<Longrightarrow> (Typing G b' A) \<Longrightarrow> (DefEq G D (a_App a (Rho Irrel) a_Bullet) (a_App a' (Rho Irrel) a_Bullet) (open_tm_wrt_tm B b) R') \<Longrightarrow> (DefEq G (ctx_dom G) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep) \<Longrightarrow> DefEq G D a a' (a_Pi Irrel A B) R'"
| E_Right: "(CasePath R2 (a_App a (Role R1) b) F) \<Longrightarrow> (CasePath R2 (a_App a' (Role R1) b') F) \<Longrightarrow> (Typing G a (a_Pi Rel A B)) \<Longrightarrow> (Typing G b A) \<Longrightarrow> (Typing G a' (a_Pi Rel A B)) \<Longrightarrow> (Typing G b' A) \<Longrightarrow> (DefEq G D (a_App a (Role R1) b) (a_App a' (Role R1) b') (open_tm_wrt_tm B b) R2) \<Longrightarrow> (DefEq G (ctx_dom G) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep) \<Longrightarrow> DefEq G D b b' A (param R1 R2)"
| E_CLeft: "(CasePath R' (a_CApp a g_Triv) F) \<Longrightarrow> (CasePath R' (a_CApp a' g_Triv) F) \<Longrightarrow> (Typing G a (a_CPi (Eq a1 a2 A R1) B)) \<Longrightarrow> (Typing G a' (a_CPi (Eq a1 a2 A R1) B)) \<Longrightarrow> (DefEq G (ctx_dom G) a1 a2 A (param R1 R')) \<Longrightarrow> (DefEq G D (a_CApp a g_Triv) (a_CApp a' g_Triv) (open_tm_wrt_co B g_Triv) R') \<Longrightarrow> DefEq G D a a' (a_CPi (Eq a1 a2 A R1) B) R'"
| E_Empty: "Ctx []"
| E_ConsTm: "(Ctx G) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> (\<not> (x |\<in>| (ctx_dom G))) \<Longrightarrow> Ctx ([(x, (Tm A))] @ G)"
| E_ConsCo: "(Ctx G) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> (\<not> (c |\<in>| (ctx_dom G))) \<Longrightarrow> Ctx ([(c, (Co phi))] @ G)"


fun ctx_nom where
  "ctx_nom [] = []"
| "ctx_nom ((x, Tm a) # G) = (x, Nom) # ctx_nom G"
| "ctx_nom ((x, Co p) # G) = ctx_nom G"

definition Good where
 "Good G D \<longleftrightarrow> (\<forall>c1 A B1 T1 R. binds c1 (Co (Eq A B1 T1 R)) G \<longrightarrow> c1 |\<in>| D \<longrightarrow>
    (\<exists>C. Par (ctx_nom G) A C R \<and> Par (ctx_nom G) B1 C R))"

definition irrelevant where
 "irrelevant G D a \<longleftrightarrow> (\<forall>x A. binds x (Tm A) G \<longrightarrow> x |\<notin>| fv_tm_tm_tm a) \<and> Good G D"


lemma fresh_nat: "\<exists>x::nat. x |\<notin>| L"
proof (rule ccontr)
  assume "\<not> (\<exists>x::nat. x |\<notin>| L)"
  then have "fset L = UNIV" by auto
  then show False using finite_fset[of L] infinite_UNIV_nat by auto
qed

lemma subrole_iff: "SubRole R S \<longleftrightarrow> R = Nom \<or> S = Rep"
proof
  assume "SubRole R S"
  then show "R = Nom \<or> S = Rep"
    by (induction rule: SubRole.induct) (metis role.exhaust role.distinct)+
next
  assume "R = Nom \<or> S = Rep"
  then show "SubRole R S" by (auto intro: SubRole.NomBot SubRole.RepTop)
qed

lemma role_min_right_Nom [simp]: "role_min r Nom = Nom"
  by (cases r) simp_all

lemma app_role_widen: "SubRole R S \<Longrightarrow> SubRole (app_role nu R) (app_role nu S)"
  apply (cases nu; cases R; cases S; simp_all add: subrole_iff param_def)
  by (metis role.exhaust)

lemma param_nom [simp]: "param Nom R = Nom" by (simp add: param_def)

lemma role_nom [simp]: "app_role (Role Nom) R = Nom"
  by (simp add: param_def)

lemma tm_structural_induct [case_names a_Star a_Var_b a_Var_f a_Abs a_UAbs a_App a_Pi a_CAbs a_UCAbs a_CApp a_CPi a_Conv a_Fam a_Bullet a_Pattern a_DataCon a_Case a_Sub a_Coerce a_SrcApp]:
  assumes "P a_Star"
    and "\<And>i. P (a_Var_b i)"
    and "\<And>x. P (a_Var_f x)"
    and "\<And>r A b. P A \<Longrightarrow> P b \<Longrightarrow> P (a_Abs r A b)"
    and "\<And>r b. P b \<Longrightarrow> P (a_UAbs r b)"
    and "\<And>a n b. P a \<Longrightarrow> P b \<Longrightarrow> P (a_App a n b)"
    and "\<And>r A B. P A \<Longrightarrow> P B \<Longrightarrow> P (a_Pi r A B)"
    and "\<And>a b A r B. P a \<Longrightarrow> P b \<Longrightarrow> P A \<Longrightarrow> P B \<Longrightarrow> P (a_CAbs (Eq a b A r) B)"
    and "\<And>a. P a \<Longrightarrow> P (a_UCAbs a)"
    and "\<And>a g. P a \<Longrightarrow> P (a_CApp a g)"
    and "\<And>a b A r B. P a \<Longrightarrow> P b \<Longrightarrow> P A \<Longrightarrow> P B \<Longrightarrow> P (a_CPi (Eq a b A r) B)"
    and "\<And>a r g. P a \<Longrightarrow> P (a_Conv a r g)"
    and "\<And>F. P (a_Fam F)"
    and "P a_Bullet"
    and "\<And>r a F As b c. P a \<Longrightarrow> P b \<Longrightarrow> P c \<Longrightarrow> P (a_Pattern r a F As b c)"
    and "\<And>K. P (a_DataCon K)"
    and "\<And>a bs. P a \<Longrightarrow> P (a_Case a bs)"
    and "\<And>r a. P a \<Longrightarrow> P (a_Sub r a)"
    and "P a_Coerce"
    and "\<And>a b. P a \<Longrightarrow> P b \<Longrightarrow> P (a_SrcApp a b)"
  shows "P a"
proof (induction a rule: measure_induct_rule[where f=size])
  case (less a)
  then show ?case
    apply (cases a; auto intro!: assms)
     apply (case_tac x81; auto intro!: assms)
    by (case_tac x111; auto intro!: assms)
qed

fun term_scope :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "term_scope n a_Star = True"
| "term_scope n (a_Var_b i) = (i < n)"
| "term_scope n (a_Var_f x) = True"
| "term_scope n (a_UAbs rho a) = term_scope (Suc n) a"
| "term_scope n (a_App a nu b) = (term_scope n a \<and> term_scope n b)"
| "term_scope n (a_Pi rho A B) = (term_scope n A \<and> term_scope (Suc n) B)"
| "term_scope n (a_UCAbs a) = term_scope n a"
| "term_scope n (a_CApp a g) = (g = g_Triv \<and> term_scope n a)"
| "term_scope n (a_CPi (Eq a b A R) B) =
    (term_scope n a \<and> term_scope n b \<and> term_scope n A \<and> term_scope n B)"
| "term_scope n (a_Fam F) = True"
| "term_scope n a_Bullet = True"
| "term_scope n (a_Pattern R a F As b c) =
    (term_scope n a \<and> term_scope n b \<and> term_scope n c)"
| "term_scope n a = False"

lemma term_scope_mono: "term_scope n a \<Longrightarrow> n \<le> m \<Longrightarrow> term_scope m a"
  by (induction a arbitrary: n m rule: tm_structural_induct) auto

lemma term_scope_open_free [simp]:
  "k \<le> n \<Longrightarrow>
   term_scope n (open_tm_wrt_tm_rec k (a_Var_f x) a) = term_scope (Suc n) a"
  apply (induction a arbitrary: n k rule: tm_structural_induct)
  apply (simp_all split: if_splits)
   apply arith
  by (case_tac g; simp_all)

lemma open_co_free_triv [simp]:
  "(open_co_wrt_co_rec k (g_Var_f x) g = g_Triv) = (g = g_Triv)"
  by (cases g) (simp_all split: if_splits)

lemma term_scope_open_co [simp]: 
  "term_scope n (open_tm_wrt_co_rec k (g_Var_f x) a) = term_scope n a"
  by (induction a arbitrary: n k rule: tm_structural_induct) simp_all

lemma term_scope_open_closed:
  "term_scope k a \<Longrightarrow> open_tm_wrt_tm_rec k b a = a"
  by (induction a arbitrary: k rule: tm_structural_induct) auto

lemma term_scope_co_closed:
  "term_scope n a \<Longrightarrow> open_tm_wrt_co_rec k g a = a"
  by (induction a arbitrary: n k rule: tm_structural_induct) auto

lemma roleing_term_scope: "roleing W a R \<Longrightarrow> term_scope 0 a"
  apply (induction rule: roleing.induct; simp_all)
  by (metis fresh_nat)+

lemma term_scope_open:
  "term_scope (Suc n) a \<Longrightarrow> term_scope 0 b \<Longrightarrow> k \<le> n \<Longrightarrow>
   term_scope n (open_tm_wrt_tm_rec k b a)"
  by (induction a arbitrary: n k rule: tm_structural_induct)
     (auto intro: term_scope_mono split: if_splits)

lemma term_scope_subst:
  "term_scope k a \<Longrightarrow> term_scope 0 u \<Longrightarrow> term_scope k (tm_subst_tm_tm u x a)"
  by (induction a arbitrary: k rule: tm_structural_induct)
     (auto intro: term_scope_mono)

lemma term_subst_fresh:
  "term_scope k a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> tm_subst_tm_tm u x a = a"
  by (induction a arbitrary: k rule: tm_structural_induct) auto

lemma term_scope0_open_closed:
  "term_scope 0 a \<Longrightarrow> open_tm_wrt_tm_rec k b a = a"
  by (meson le0 term_scope_mono term_scope_open_closed)

lemma term_subst_open:
  "term_scope (Suc k) a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   tm_subst_tm_tm u x (open_tm_wrt_tm_rec k b a) =
   open_tm_wrt_tm_rec k (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x a)"
  by (induction a arbitrary: k rule: tm_structural_induct)
     (auto simp: term_scope0_open_closed)

lemma term_open_subst:
  assumes "term_scope (Suc k) a" "term_scope 0 u" "x |\<notin>| fv_tm_tm_tm a"
  shows "tm_subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) a) = open_tm_wrt_tm_rec k u a"
  using assms by (simp add: term_subst_open term_subst_fresh)

lemma term_fv_open:
  "term_scope (Suc k) a \<Longrightarrow>
   fv_tm_tm_tm a |\<subseteq>| fv_tm_tm_tm (open_tm_wrt_tm_rec k (a_Var_f x) a)"
  by (induction a arbitrary: k rule: tm_structural_induct)
     (auto simp: fsubset_iff)
 
fun term_close :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" where
  "term_close k x (a_Var_f y) = (if x=y then a_Var_b k else a_Var_f y)"
| "term_close k x (a_UAbs rho a) = a_UAbs rho (term_close (Suc k) x a)"
| "term_close k x (a_App a nu b) = a_App (term_close k x a) nu (term_close k x b)"
| "term_close k x (a_Pi rho A B) = a_Pi rho (term_close k x A) (term_close (Suc k) x B)"
| "term_close k x (a_UCAbs a) = a_UCAbs (term_close k x a)"
| "term_close k x (a_CApp a g) = a_CApp (term_close k x a) g"
| "term_close k x (a_CPi (Eq a b A R) B) =
     a_CPi (Eq (term_close k x a) (term_close k x b) (term_close k x A) R) (term_close k x B)"
| "term_close k x (a_Pattern R a F As b c) =
     a_Pattern R (term_close k x a) F As (term_close k x b) (term_close k x c)"
| "term_close k x a = a"

lemma term_open_close:
  "term_scope k a \<Longrightarrow>
   open_tm_wrt_tm_rec k b (term_close k x a) = tm_subst_tm_tm b x a"
  by (induction a arbitrary: k rule: tm_structural_induct) auto

lemma term_close_open:
  "term_scope (Suc k) a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow>
   term_close k x (open_tm_wrt_tm_rec k (a_Var_f x) a) = a"
  by (induction a arbitrary: k rule: tm_structural_induct) auto

lemma size_open_free:
  "term_scope (Suc k) a \<Longrightarrow> size (open_tm_wrt_tm_rec k (a_Var_f x) a) = size a"
  by (induction a arbitrary: k rule: tm_structural_induct) auto

lemma term_scope_lc:
  "term_scope 0 a \<Longrightarrow> lc_tm a"
proof (induction a rule: measure_induct_rule[where f=size])
  case (less a)
  have open_lc: "\<And>b x. size b < size a \<Longrightarrow> term_scope 1 b \<Longrightarrow> lc_tm (open_tm_wrt_tm b (a_Var_f x))"
    by (rule less.IH) (auto simp: size_open_free)
  show ?case
    using less.prems less.IH open_lc
    apply (cases a; auto intro!: lc_a_Star lc_a_Var_f lc_a_UAbs lc_a_App lc_a_Pi lc_a_UCAbs lc_a_CApp
      lc_a_CPi lc_a_Fam lc_a_Bullet lc_a_Pattern lc_g_Triv lc_Eq simp: term_scope_co_closed[where n=0])
    by (case_tac x111; auto simp: term_scope_co_closed[where n=0] intro!: less.IH lc_Eq)+
qed


lemma no_sat [simp]: "\<not> SatApp F As"
proof
  assume "SatApp F As"
  then show False by cases (auto simp: toplevel_def SubRole.NomBot)
qed

lemma no_appspath [simp]: "\<not> AppsPath R a F As"
  by (rule notI, erule AppsPath.induct) (auto simp: toplevel_def SubRole.NomBot)

abbreviation fix_prefix :: "tm \<Rightarrow> tm" where
  "fix_prefix q \<equiv> a_App (a_Fam Fix) (Rho Irrel) q"

abbreviation fix_call :: "tm \<Rightarrow> tm \<Rightarrow> tm" where
  "fix_call q k \<equiv> a_App (fix_prefix q) (Role Nom) k"

abbreviation fix_unfold :: "tm \<Rightarrow> tm" where
  "fix_unfold k \<equiv> a_App k (Rho Rel) (a_App (fix_prefix a_Bullet) (Rho Rel) k)"

lemma signature_ax:
  "binds F (Ax p b A r rs) toplevel \<longleftrightarrow>
   (F = Fix \<and> p = FixPat \<and> b = FixDef \<and> A = FixTy \<and> r = Nom \<and> rs = [Nom])"
  by (simp add: toplevel_def)

lemma lc_fix_def: "lc_tm FixDef"
  by (auto simp: FixDef_def intro!: lc_a_App lc_a_Fam lc_a_Bullet lc_a_Var_f)

lemma rename_fixD:
  assumes "Rename FixPat FixDef p b D D'"
  obtains y where "p = fix_call a_Bullet (a_Var_f y)" "b = fix_unfold (a_Var_f y)" "y |\<notin>| D"
  using assms unfolding FixPat_def FixDef_def
  by (auto elim!: Rename.cases; blast)

lemma rename_fixI:
  assumes "y |\<notin>| D"
  shows "Rename FixPat FixDef (fix_call a_Bullet (a_Var_f y)) (fix_unfold (a_Var_f y)) D {|y|}"
proof -
  from lc_fix_def have base:
    "Rename (fix_prefix a_Bullet) FixDef (fix_prefix a_Bullet) FixDef D {||}"
    by (intro Rename.Rename_AppIrrel Rename.Rename_Base)
  from Rename.Rename_AppRel[OF base, where y=y and x=FixVar2 and R=Nom] assms
  show ?thesis by (simp add: FixPat_def FixDef_def)
qed

lemma match_fixD:
  assumes "MatchSubst a (fix_call a_Bullet (a_Var_f y)) (fix_unfold (a_Var_f y)) b"
  obtains q k where "a = fix_call q k" "b = fix_unfold k" "lc_tm q" "lc_tm k"
  using assms by (auto elim!: MatchSubst.cases)

lemma match_fixI:
  assumes "lc_tm q" "lc_tm k"
  shows "MatchSubst (fix_call q k) (fix_call a_Bullet (a_Var_f y)) (fix_unfold (a_Var_f y)) (fix_unfold k)"
proof -
  have "lc_tm (fix_unfold (a_Var_f y))" by (auto intro!: lc_a_App lc_a_Fam lc_a_Bullet lc_a_Var_f)
  with assms have "MatchSubst (fix_prefix q) (fix_prefix a_Bullet)
                      (fix_unfold (a_Var_f y)) (fix_unfold (a_Var_f y))"
    by (intro MatchSubst.MatchSubst_AppIrrel MatchSubst.MatchSubst_Const)
  from MatchSubst.MatchSubst_AppRelR[OF assms(2) this, where R=Nom and x=y]
  show ?thesis by simp
qed

inductive_cases pattern_famE: "tm_pattern_agree a (a_Fam F)"
inductive_cases pattern_appE: "tm_pattern_agree a (a_App p f b)"
inductive_cases subpattern_famE: "tm_subpattern_agree a (a_Fam F)"
inductive_cases subpattern_appE: "tm_subpattern_agree a (a_App p f b)"

lemma fix_full:
  "tm_pattern_agree a FixPat \<longleftrightarrow> (\<exists>q k. a = fix_call q k \<and> lc_tm q \<and> lc_tm k)"
  unfolding FixPat_def
  by (auto elim!: pattern_appE pattern_famE intro: tm_pattern_agree.intros)

lemma fix_partial:
  assumes "tm_subpattern_agree a FixPat" "\<not> tm_pattern_agree a FixPat"
  shows "a = a_Fam Fix \<or> (\<exists>q. a = fix_prefix q \<and> lc_tm q)"
  using assms unfolding FixPat_def
  by (auto elim!: subpattern_appE subpattern_famE pattern_appE pattern_famE)

lemma fix_prefix_agree:
  "lc_tm q \<Longrightarrow> tm_subpattern_agree (fix_prefix q) FixPat"
  unfolding FixPat_def
  by (rule tm_subpattern_agree_AppRelR, rule tm_subpattern_agree_Base)
     (auto intro: tm_pattern_agree.intros)

lemma beta_fix:
  "lc_tm q \<Longrightarrow> lc_tm k \<Longrightarrow> Beta (fix_call q k) (fix_unfold k) R"
proof -
  assume lc: "lc_tm q" "lc_tm k"
  obtain y where "y |\<notin>| (fv_tm_tm_tm (fix_call q k) |\<union>| fv_tm_tm_tm FixPat)"
    using fresh_nat by blast
  note rename = rename_fixI[OF this]
  have binding: "binds Fix (Ax FixPat FixDef FixTy Nom [Nom]) toplevel"
    by (simp add: toplevel_def)
  show ?thesis
    by (rule Beta_Axiom[OF binding rename match_fixI[OF lc, of y] SubRole.NomBot])
qed

lemma beta_axiomD:
  "binds F (Ax p b A r rs) toplevel \<Longrightarrow> Rename p b p' b' X D' \<Longrightarrow>
   MatchSubst a p' b' c \<Longrightarrow>
   \<exists>q k. a = fix_call q k \<and> c = fix_unfold k \<and> lc_tm q \<and> lc_tm k"
  by (auto simp: signature_ax elim!: rename_fixD match_fixD)

lemma par_famD: "Par W (a_Fam F) t R \<Longrightarrow> t = a_Fam F"
  by (erule Par.cases) (auto simp: signature_ax FixPat_def)

inductive_cases roleing_rho_appE: "roleing W (a_App a (Rho rho) b) R"

lemmas par_refl_intro = Par_Refl

lemma par_fix_prefixD:
  assumes "Par W (fix_prefix q) t R"
  obtains q' where "t = fix_prefix q'" "Par W q q' Nom"
proof -
  from assms show thesis
  proof (cases rule: Par.cases)
    case Par_Refl
    with that show thesis
      by (blast elim: roleing_rho_appE intro: par_refl_intro)
  next
    case Par_App
    then show thesis using that par_famD by fastforce
  next
    case Par_Beta
    then show thesis using par_famD by fastforce
  next
    case Par_AxiomApp
    then show thesis by (fastforce dest: beta_axiomD)
  qed
qed

lemma par_axiomD:
  assumes "binds F (Ax p b A r rs) toplevel"
    "tm_subpattern_agree a p \<and> \<not> tm_pattern_agree a p"
    "Par W a a' R" "Rename p b p' b' X D'" "MatchSubst (a_App a' nu k') p' b' c"
  obtains q q' where "a = fix_prefix q" "a' = fix_prefix q'" "nu = Role Nom"
    "c = fix_unfold k'" "lc_tm q" "lc_tm q'" "lc_tm k'" "Par W q q' Nom"
proof -
  from assms(2) assms(1) have a: "a = a_Fam Fix \<or> (\<exists>q. a = fix_prefix q \<and> lc_tm q)"
    by (simp add: signature_ax; metis fix_partial)
  from beta_axiomD[OF assms(1,4,5)] obtain q' where out:
    "a' = fix_prefix q'" "nu = Role Nom" "c = fix_unfold k'" "lc_tm q'" "lc_tm k'"
    by auto
  from assms(3) a out obtain q where q: "a = fix_prefix q" "lc_tm q" "Par W q q' Nom"
    by (elim disjE exE conjE; auto dest: par_famD elim: par_fix_prefixD)
  show thesis by (rule that[OF q(1) out(1-3) q(2) out(4,5) q(3)])
qed

lemma par_axiom_capp_impossible:
  "binds F (Ax p b A r rs) toplevel \<Longrightarrow> Rename p b p' b' X D' \<Longrightarrow>
   MatchSubst (a_CApp a' g_Triv) p' b' c \<Longrightarrow> False"
  by (auto dest: beta_axiomD)

lemma par_fixI:
  assumes "lc_tm q" "lc_tm q'" "lc_tm k'"
      and "Par W q q' Nom" "Par W k k' Nom"
  shows "Par W (fix_call q k) (fix_unfold k') R"
proof -
  obtain y where "y |\<notin>| (ctx_dom W |\<union>| fv_tm_tm_tm FixPat)"
    using fresh_nat by blast
  note rename = rename_fixI[OF this]
  have binding: "binds Fix (Ax FixPat FixDef FixTy Nom [Nom]) toplevel"
    by (simp add: toplevel_def)
  have p: "Par W (a_Fam Fix) (a_Fam Fix) R"
    by (rule Par_Refl, rule roleing.role_a_Fam[OF TrueI binding])
  have pf: "Par W (fix_prefix q) (fix_prefix q') R"
    by (rule Par_App) (use p assms in auto)
  have partial: "tm_subpattern_agree (fix_prefix q) FixPat \<and> \<not> tm_pattern_agree (fix_prefix q) FixPat"
    using assms by (simp add: fix_full fix_prefix_agree)
  show ?thesis
    apply (rule Par_AxiomApp[OF binding partial pf _ rename match_fixI[OF assms(2,3),of y] SubRole.NomBot])
    using assms by (simp add: param_def)
qed


lemmas role_leaves =
  roleing.role_a_Bullet[OF TrueI]
  roleing.role_a_Star[OF TrueI]
  roleing.role_a_Var[OF TrueI]
  roleing.role_a_Const[OF TrueI]
  roleing.role_a_Fam[OF TrueI]

lemma roleing_weaken:
  "roleing W a R \<Longrightarrow> set W \<subseteq> set V \<Longrightarrow> roleing V a R"
proof (induction arbitrary: V rule: roleing.induct)
  case (role_a_Abs L W a R rho)
  show ?case
  proof (rule roleing.role_a_Abs[where L=L], intro allI impI)
    fix x assume "x |\<notin>| L"
    moreover have "set ([(x,Nom)]@W) \<subseteq> set ([(x,Nom)]@V)"
      using role_a_Abs.prems by auto
    ultimately show "roleing ([(x,Nom)]@V) (open_tm_wrt_tm a (a_Var_f x)) R"
      using role_a_Abs by blast
  qed
next
  case (role_a_Pi W A R L B rho)
  show ?case
  proof (rule roleing.role_a_Pi[where L=L])
    show "roleing V A R" using role_a_Pi by blast
  next
    show "\<forall>x. x |\<notin>| L \<longrightarrow> roleing ([(x,Nom)]@V) (open_tm_wrt_tm B (a_Var_f x)) R"
    proof (intro allI impI)
      fix x assume "x |\<notin>| L"
      moreover have "set ([(x,Nom)]@W) \<subseteq> set ([(x,Nom)]@V)"
        using role_a_Pi.prems by auto
      ultimately show "roleing ([(x,Nom)]@V) (open_tm_wrt_tm B (a_Var_f x)) R"
        using role_a_Pi by blast
    qed
  qed
next
  case (role_a_CPi W a R1 b A L B R)
  show ?case by (rule roleing.role_a_CPi[where L=L]) (use role_a_CPi in auto)
next
  case (role_a_CAbs L W b R)
  show ?case by (rule roleing.role_a_CAbs[where L=L]) (use role_a_CAbs in auto)
qed (auto intro: role_leaves roleing.intros)

lemma roleing_widen:
  "roleing W a R \<Longrightarrow> SubRole R S \<Longrightarrow> roleing W a S"
proof (induction arbitrary: S rule: roleing.induct)
  case (role_a_Abs L W a R rho)
  show ?case by (rule roleing.role_a_Abs[where L=L]) (use role_a_Abs in auto)
next
  case (role_a_Pi W A R L B rho)
  show ?case by (rule roleing.role_a_Pi[where L=L]) (use role_a_Pi in auto)
next
  case (role_a_CPi W a R1 b A L B R)
  show ?case by (rule roleing.role_a_CPi[where L=L]) (use role_a_CPi in auto)
next
  case (role_a_CAbs L W b R)
  show ?case by (rule roleing.role_a_CAbs[where L=L]) (use role_a_CAbs in auto)
next
  case (role_a_TApp W a R b R1)
  have "SubRole (param R1 R) (param R1 S)"
    using app_role_widen[OF role_a_TApp.prems, of "Role R1"] by simp
  with role_a_TApp show ?case by (auto intro: roleing.role_a_TApp)
qed (auto intro: role_leaves roleing.intros SubRole.Trans)

lemma roleing_app:
  "roleing W a R \<Longrightarrow> roleing W b (app_role nu R) \<Longrightarrow> roleing W (a_App a nu b) R"
  by (cases nu) (auto intro: roleing.intros)

lemma par_scope:
  "Par W a b R \<Longrightarrow> term_scope 0 a \<and> term_scope 0 b"
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case Par_Beta
  then show ?case by (auto intro: term_scope_open[where n=0 and k=0])
next
  case Par_CBeta
  then show ?case by (auto simp: term_scope_co_closed[where n=0])
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then show ?case by (fastforce elim: par_axiomD)
next
  case Par_AxiomCApp
  then show ?case using par_axiom_capp_impossible by blast
next
  case (Par_Abs L W a a' R rho)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  then show ?case using Par_Abs by auto
next
  case (Par_Pi W A A' R L B B' rho)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  then show ?case using Par_Pi by auto
next
  case (Par_CAbs L W a a' R)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  then show ?case using Par_CAbs by auto
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  then show ?case using Par_CPi by auto
qed (auto simp: signature_ax FixPat_def intro: roleing_term_scope)

lemma par_source:
  "Par W a b R \<Longrightarrow> roleing W a R"
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case Par_Beta
  then show ?case by (auto intro: roleing.intros)
next
  case Par_App
  then show ?case by (blast intro: roleing_app)
next
  case (Par_Abs L W a a' R rho)
  show ?case by (rule roleing.role_a_Abs[where L=L]) (use Par_Abs in auto)
next
  case (Par_Pi W A A' R L B B' rho)
  show ?case by (rule roleing.role_a_Pi[where L=L]) (use Par_Pi in auto)
next
  case (Par_CAbs L W a a' R)
  show ?case by (rule roleing.role_a_CAbs[where L=L]) (use Par_CAbs in auto)
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  show ?case by (rule roleing.role_a_CPi[where L=L]) (use Par_CPi in auto)
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then show ?case by (auto intro: roleing_app)
next
  case Par_AxiomCApp
  then show ?case by (auto intro: roleing.intros)
qed (auto simp: signature_ax FixPat_def intro: roleing.intros)

lemmas par_abs_intro = Par_Abs
lemmas par_pi_intro = Par_Pi
lemmas par_cabs_intro = Par_CAbs
lemmas par_cpi_intro = Par_CPi

lemma par_weaken:
  "Par W a b R \<Longrightarrow> set W \<subseteq> set V \<Longrightarrow> Par V a b R"
proof (induction arbitrary: V rule: Par_MultiPar_joins.inducts(1))
  case (Par_Abs L W a a' R rho)
  show ?case
  proof (rule par_abs_intro[where L=L], intro allI impI)
    fix x assume "x |\<notin>| L"
    moreover have "set ([(x,Nom)]@W) \<subseteq> set ([(x,Nom)]@V)"
      using Par_Abs.prems by auto
    ultimately show "Par ([(x,Nom)]@V) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
      using Par_Abs by blast
  qed
next
  case (Par_Pi W A A' R L B B' rho)
  show ?case
  proof (rule par_pi_intro[where L=L])
    show "Par V A A' R" using Par_Pi by blast
  next
    show "\<forall>x. x |\<notin>| L \<longrightarrow> Par ([(x,Nom)]@V)
      (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
    proof (intro allI impI)
      fix x assume "x |\<notin>| L"
      moreover have "set ([(x,Nom)]@W) \<subseteq> set ([(x,Nom)]@V)"
        using Par_Pi.prems by auto
      ultimately show "Par ([(x,Nom)]@V) (open_tm_wrt_tm B (a_Var_f x))
                                         (open_tm_wrt_tm B' (a_Var_f x)) R"
        using Par_Pi by blast
    qed
  qed
next
  case (Par_CAbs L W a a' R)
  show ?case by (rule par_cabs_intro[where L=L]) (use Par_CAbs in auto)
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  show ?case by (rule par_cpi_intro[where L=L]) (use Par_CPi in auto)
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then obtain q q' where shape:
    "a = fix_prefix q" "a' = fix_prefix q'" "nu = Role Nom" "a2 = fix_unfold a1'"
    "lc_tm q" "lc_tm q'" "lc_tm a1'"
    by (blast elim: par_axiomD)
  have left: "Par V (fix_prefix q) (fix_prefix q') R"
    using Par_AxiomApp.IH(1) Par_AxiomApp.prems shape by blast
  have "Par V q q' Nom" using par_fix_prefixD[OF left] by auto
  moreover have "Par V a1 a1' Nom"
    using Par_AxiomApp.IH(2) Par_AxiomApp.prems shape by (auto simp: param_def)
  ultimately show ?case using shape by (simp add: par_fixI)
next
  case Par_AxiomCApp
  then show ?case using par_axiom_capp_impossible by blast
next
  case Par_PatternFalse
  then show ?case by (blast intro: Par_MultiPar_joins.intros no_appspath)
qed (auto simp: signature_ax FixPat_def intro: Par_MultiPar_joins.intros roleing_weaken)

lemma par_widen:
  "Par W a b R \<Longrightarrow> SubRole R S \<Longrightarrow> Par W a b S"
proof (induction arbitrary: S rule: Par_MultiPar_joins.inducts(1))
  case (Par_Abs L W a a' R rho)
  show ?case by (rule par_abs_intro[where L=L]) (use Par_Abs in auto)
next
  case (Par_Pi W A A' R L B B' rho)
  show ?case by (rule par_pi_intro[where L=L]) (use Par_Pi in auto)
next
  case (Par_CAbs L W a a' R)
  show ?case by (rule par_cabs_intro[where L=L]) (use Par_CAbs in auto)
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  show ?case by (rule par_cpi_intro[where L=L]) (use Par_CPi in auto)
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then obtain q q' where shape:
    "a = fix_prefix q" "a' = fix_prefix q'" "nu = Role Nom" "a2 = fix_unfold a1'"
    "lc_tm q" "lc_tm q'" "lc_tm a1'" "Par W q q' Nom"
    by (blast elim: par_axiomD)
  moreover have "Par W a1 a1' Nom"
    using Par_AxiomApp.hyps shape by (auto simp: param_def)
  ultimately show ?case by (simp add: par_fixI)
next
  case Par_AxiomCApp
  then show ?case using par_axiom_capp_impossible by blast
next
  case Par_PatternFalse
  then show ?case by (blast intro: Par_MultiPar_joins.intros no_appspath)
qed (auto simp: signature_ax FixPat_def intro: Par_MultiPar_joins.intros roleing_widen app_role_widen)


inductive rigid_spine :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  spine_fam: "rigid_spine (a_Fam F) (a_Fam F)"
| spine_app: "rigid_spine a a' \<Longrightarrow> lc_tm b \<Longrightarrow> lc_tm b' \<Longrightarrow>
              rigid_spine (a_App a nu b) (a_App a' nu b')"
| spine_capp: "rigid_spine a a' \<Longrightarrow> rigid_spine (a_CApp a g_Triv) (a_CApp a' g_Triv)"

lemma rigid_spine_sym: "rigid_spine a b \<Longrightarrow> rigid_spine b a"
  by (induction rule: rigid_spine.induct) (auto intro: rigid_spine.intros)

inductive_cases valuepath_famE: "ValuePath (a_Fam F) F'"
inductive_cases valuepath_appE: "ValuePath (a_App a nu b) F"
inductive_cases valuepath_cappE: "ValuePath (a_CApp a g) F"
inductive_cases match_famE: "tm_pattern_agree (a_Fam F) p"
inductive_cases match_appE: "tm_pattern_agree (a_App a nu b) p"
inductive_cases match_cappE: "tm_pattern_agree (a_CApp a g) p"
inductive_cases submatch_famE: "subtm_pattern_agree (a_Fam F) p"
inductive_cases submatch_appE: "subtm_pattern_agree (a_App a nu b) p"
inductive_cases submatch_cappE: "subtm_pattern_agree (a_CApp a g) p"

lemma rigid_spine_value:
  "rigid_spine a b \<Longrightarrow> ValuePath a F \<Longrightarrow> ValuePath b F"
  by (induction rule: rigid_spine.induct)
     (auto elim: valuepath_famE valuepath_appE valuepath_cappE intro: ValuePath.intros)

lemma rigid_spine_lam [simp]:
  "\<not> rigid_spine a (a_UAbs r b)" "\<not> rigid_spine a (a_UCAbs b)"
  by (auto elim!: rigid_spine.cases)

lemma rigid_spine_match:
  "rigid_spine a b \<Longrightarrow> tm_pattern_agree a p \<Longrightarrow> tm_pattern_agree b p"
  by (induction arbitrary: p rule: rigid_spine.induct)
     (auto elim!: match_famE match_appE match_cappE intro: tm_pattern_agree.intros)

lemma rigid_spine_submatch:
  "rigid_spine a b \<Longrightarrow> subtm_pattern_agree a p \<Longrightarrow> subtm_pattern_agree b p"
  by (induction arbitrary: p rule: rigid_spine.induct)
     (auto elim: submatch_famE submatch_appE submatch_cappE
           intro: subtm_pattern_agree.intros rigid_spine_match rigid_spine.intros)

lemma rigid_spine_case:
  "rigid_spine a b \<Longrightarrow> CasePath R a F \<Longrightarrow> CasePath R b F"
  by (erule CasePath.cases)
     (metis rigid_spine_value rigid_spine_submatch rigid_spine_sym CasePath.intros)+

lemma rigid_spine_refl: "ValuePath a F \<Longrightarrow> rigid_spine a a"
  by (induction rule: ValuePath.induct) (auto intro: rigid_spine.intros)

lemma rigid_spine_subst:
  "ValuePath a F \<Longrightarrow> term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   rigid_spine a (tm_subst_tm_tm u x a)"
  by (induction rule: ValuePath.induct)
     (auto intro: rigid_spine.intros term_scope_lc term_scope_subst)

lemma value_path_par:
  "ValuePath a F \<Longrightarrow> \<not> subtm_pattern_agree a FixPat \<Longrightarrow>
   Par W a b R \<Longrightarrow> rigid_spine a b"
proof (induction arbitrary: b R rule: ValuePath.induct)
  case ValuePath_AbsConst
  then show ?case by (auto simp: toplevel_def)
next
  case ValuePath_Const
  then show ?case by (auto dest: par_famD intro: rigid_spine.intros)
next
  case (ValuePath_App b' a F nu)
  have unmatched: "\<not> subtm_pattern_agree a FixPat"
    using ValuePath_App by (blast intro: subtm_pattern_agree_App)
  have ih: "\<And>b R. Par W a b R \<Longrightarrow> rigid_spine a b"
    by (rule ValuePath_App.IH[OF unmatched])
  from ValuePath_App.prems(2) show ?case
  proof (cases rule: Par.cases)
    case Par_Refl
    with ValuePath_App show ?thesis
      by (auto intro: rigid_spine_refl ValuePath.ValuePath_App)
  next
    case Par_Beta
    then show ?thesis using ih by fastforce
  next
    case Par_App
    then show ?thesis using ValuePath_App.hyps(1) ih
      by (auto intro!: rigid_spine.spine_app dest: par_scope intro: term_scope_lc)
  next
    case Par_AxiomApp
    then show ?thesis
      using ValuePath_App.prems(1) ValuePath_App.hyps(1)
      by (fastforce elim: par_axiomD intro: subtm_pattern_agree_Base iffD2[OF fix_full])
  qed
next
  case (ValuePath_CApp a F)
  have unmatched: "\<not> subtm_pattern_agree a FixPat"
    using ValuePath_CApp by (blast intro: subtm_pattern_agree_CAppp)
  have ih: "\<And>b R. Par W a b R \<Longrightarrow> rigid_spine a b"
    by (rule ValuePath_CApp.IH[OF unmatched])
  from ValuePath_CApp.prems(2) show ?case
  proof (cases rule: Par.cases)
    case Par_Refl
    with ValuePath_CApp show ?thesis
      by (auto intro: rigid_spine_refl ValuePath.ValuePath_CApp)
  next
    case Par_CBeta
    then show ?thesis using ih by fastforce
  next
    case Par_CApp
    then show ?thesis using ih by (auto intro!: rigid_spine.intros)
  next
    case Par_AxiomCApp
    then show ?thesis using par_axiom_capp_impossible by blast
  qed
qed

lemma case_path_par:
  "CasePath R a F \<Longrightarrow> Par W a b R \<Longrightarrow> rigid_spine a b"
  by (induction rule: CasePath.induct)
     (auto simp: signature_ax toplevel_def SubRole.NomBot intro: value_path_par)

lemma case_path_subst:
  "CasePath R a F \<Longrightarrow> term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   CasePath R (tm_subst_tm_tm u x a) F"
  by (metis CasePath.cases rigid_spine_subst rigid_spine_case)

lemma value_subst:
  "Value R a \<Longrightarrow> term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   Value R (tm_subst_tm_tm u x a)"
proof (induction rule: Value.induct)
  case (Value_UAbsIrrel L a R)
  show ?case
    apply (simp only: tm_subst_tm_tm.simps, rule Value.Value_UAbsIrrel[where L="L |\<union>| {|x|}"])
    using Value_UAbsIrrel by (auto simp: term_subst_open term_scope_open)
next
  case Value_Path
  then show ?case by (metis Value.Value_Path case_path_subst)
next
  case (Value_Pi A rho B R)
  have "lc_tm (tm_subst_tm_tm u x (a_Pi rho A B))"
    using Value_Pi.prems by (meson term_scope_lc term_scope_subst)
  with Value_Pi.prems show ?case
    by (simp, intro Value.Value_Pi) (auto intro: term_scope_lc term_scope_subst)
next
  case (Value_CPi phi B R)
  obtain a b A r where phi: "phi = Eq a b A r" by (cases phi) auto
  have "lc_tm (tm_subst_tm_tm u x (a_CPi phi B))"
    using Value_CPi.prems by (meson term_scope_lc term_scope_subst)
  with Value_CPi.prems show ?case
    unfolding phi by (simp, intro Value.Value_CPi)
      (auto intro!: lc_Eq intro: term_scope_lc term_scope_subst)
next
  case (Value_UAbsRel a R)
  have "lc_tm (tm_subst_tm_tm u x (a_UAbs Rel a))"
    using Value_UAbsRel.prems by (meson term_scope_lc term_scope_subst)
  then show ?case by (auto intro: Value.Value_UAbsRel)
next
  case (Value_UCAbs a R)
  have "lc_tm (tm_subst_tm_tm u x (a_UCAbs a))"
    using Value_UCAbs.prems by (meson term_scope_lc term_scope_subst)
  then show ?case by (auto intro: Value.Value_UCAbs)
qed (auto intro: Value.intros)



definition substitution_context where
  "substitution_context x W V \<longleftrightarrow>
    (\<forall>y r. y \<noteq> x \<longrightarrow> binds y r W \<longrightarrow> binds y r V)"

lemma substitution_context_cons:
  "substitution_context x W V \<Longrightarrow> substitution_context x (p#W) (p#V)"
  by (auto simp: substitution_context_def)

lemma par_roleing_subst:
  assumes "roleing W a R" "Par V u v Nom" "substitution_context x W V"
  shows "Par V (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x a) R"
  using assms
proof (induction arbitrary: V rule: roleing.induct)
  case (role_a_Abs L W a R rho)
  obtain y where fresh: "y |\<notin>| L" using fresh_nat by blast
  have deriv: "roleing ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) R" using role_a_Abs fresh by auto
  have sc: "term_scope 1 a" using roleing_term_scope[OF deriv] by simp+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, rule par_abs_intro[where L="L |\<union>| {|x|}"])
    have "\<forall>y. y |\<notin>| L \<longrightarrow>
      Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm a (a_Var_f y))) R"
    proof (intro allI impI)
      fix y assume "y |\<notin>| L"
      moreover have "Par ((y,Nom)#V) u v Nom" using role_a_Abs.prems(1) by (rule par_weaken) auto
      moreover have "substitution_context x ((y,Nom)#W) ((y,Nom)#V)"
        using role_a_Abs.prems(2) by (rule substitution_context_cons)
      ultimately show "Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm a (a_Var_f y))) R"
        using role_a_Abs by auto
    qed
    then show "\<forall>y. y |\<notin>| L |\<union>| {|x|}
      \<longrightarrow> Par ([(y,Nom)]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))
                                         (open_tm_wrt_tm (tm_subst_tm_tm v x a) (a_Var_f y)) R"
      using sc par_scope[OF role_a_Abs.prems(1)] by (auto simp: term_subst_open)
  qed
next
  case (role_a_Pi W A R L B rho)
  obtain y where fresh: "y |\<notin>| L" using fresh_nat by blast
  have deriv: "roleing ((y,Nom)#W) (open_tm_wrt_tm B (a_Var_f y)) R" using role_a_Pi fresh by auto
  have sc: "term_scope 1 B" using roleing_term_scope[OF deriv] by simp+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, rule par_pi_intro[where L="L |\<union>| {|x|}"])
    show "Par V (tm_subst_tm_tm u x A) (tm_subst_tm_tm v x A) R" using role_a_Pi by blast
  next
    have "\<forall>y. y |\<notin>| L \<longrightarrow>
      Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm B (a_Var_f y))) R"
    proof (intro allI impI)
      fix y assume "y |\<notin>| L"
      moreover have "Par ((y,Nom)#V) u v Nom" using role_a_Pi.prems(1) by (rule par_weaken) auto
      moreover have "substitution_context x ((y,Nom)#W) ((y,Nom)#V)"
        using role_a_Pi.prems(2) by (rule substitution_context_cons)
      ultimately show "Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm B (a_Var_f y))) R"
        using role_a_Pi by auto
    qed
    then show "\<forall>y. y |\<notin>| L |\<union>| {|x|}
      \<longrightarrow> Par ([(y,Nom)]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))
                                         (open_tm_wrt_tm (tm_subst_tm_tm v x B) (a_Var_f y)) R"
      using sc par_scope[OF role_a_Pi.prems(1)] by (auto simp: term_subst_open)
  qed
next
  case (role_a_CAbs L W b R)
  obtain c where new: "c |\<notin>| L" using fresh_nat by blast
  have deriv: "roleing W (open_tm_wrt_co b (g_Var_f c)) R" using role_a_CAbs new by auto
  have sc: "term_scope 0 b" using roleing_term_scope[OF deriv] by simp+
  have "Par V (tm_subst_tm_tm u x (open_tm_wrt_co b (g_Var_f c))) (tm_subst_tm_tm v x (open_tm_wrt_co b (g_Var_f c))) R"
    using role_a_CAbs new by auto
  then have deriv': "Par V (tm_subst_tm_tm u x b) (tm_subst_tm_tm v x b) R"
    using sc by (simp add: term_scope_co_closed[where n=0])
  show ?case
    apply (simp only: tm_subst_tm_tm.simps, rule par_cabs_intro[where L="{||}"])
    using role_a_CAbs deriv' sc par_scope[OF role_a_CAbs.prems(1)]
    by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
next
  case (role_a_CPi W a R1 b A L B R)
  obtain c where new: "c |\<notin>| L" using fresh_nat by blast
  have deriv: "roleing W (open_tm_wrt_co B (g_Var_f c)) R" using role_a_CPi new by auto
  have sc: "term_scope 0 B" using roleing_term_scope[OF deriv] by simp+
  have "Par V (tm_subst_tm_tm u x (open_tm_wrt_co B (g_Var_f c))) (tm_subst_tm_tm v x (open_tm_wrt_co B (g_Var_f c))) R"
    using role_a_CPi new by auto
  then have deriv': "Par V (tm_subst_tm_tm u x B) (tm_subst_tm_tm v x B) R"
    using sc by (simp add: term_scope_co_closed[where n=0])
  show ?case
    apply (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps, rule par_cpi_intro[where L="{||}"])
    using role_a_CPi deriv' sc par_scope[OF role_a_CPi.prems(1)]
    by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
qed (auto simp: substitution_context_def intro: Par_Refl Par_App Par_CApp Par_Pattern
     par_widen role_leaves SubRole.NomBot)

lemma par_subst:
  assumes "Par W a b R" "Par V u v Nom" "substitution_context x W V"
  shows "Par V (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x b) R"
  using assms
proof (induction arbitrary: V rule: Par_MultiPar_joins.inducts(1))
  case Par_Refl
  then show ?case by (blast intro: par_roleing_subst)
next
  case (Par_Beta W a rho a' R b b')
  have sc: "term_scope 1 a'" "term_scope 0 v"
    using par_scope[OF Par_Beta.hyps(1)] par_scope[OF Par_Beta.prems(1)] by auto
  have f: "Par V (tm_subst_tm_tm u x a) (a_UAbs rho (tm_subst_tm_tm v x a')) R"
    using Par_Beta.IH(1)[OF Par_Beta.prems] by simp
  have arg: "Par V (tm_subst_tm_tm u x b) (tm_subst_tm_tm v x b') Nom"
    by (rule Par_Beta.IH(2)[OF Par_Beta.prems])
  have "Par V (a_App (tm_subst_tm_tm u x a) (Rho rho) (tm_subst_tm_tm u x b))
               (open_tm_wrt_tm (tm_subst_tm_tm v x a') (tm_subst_tm_tm v x b')) R"
    by (rule Par_MultiPar_joins.Par_Beta[OF f arg])
  then show ?case using sc by (simp add: term_subst_open)
next
  case (Par_CBeta W a a' R)
  have sc: "term_scope 0 a'" "term_scope 0 v"
    using par_scope[OF Par_CBeta.hyps(1)] par_scope[OF Par_CBeta.prems(1)] by auto
  have f: "Par V (tm_subst_tm_tm u x a) (a_UCAbs (tm_subst_tm_tm v x a')) R"
    using Par_CBeta.IH[OF Par_CBeta.prems] by simp
  have "Par V (a_CApp (tm_subst_tm_tm u x a) g_Triv)
               (open_tm_wrt_co (tm_subst_tm_tm v x a') g_Triv) R"
    by (rule Par_MultiPar_joins.Par_CBeta[OF f])
  then show ?case using sc by (simp add: term_scope_co_closed[where n=0] term_scope_subst)
next
  case (Par_Abs L W a a' R rho)
  obtain y where fresh: "y |\<notin>| L" using fresh_nat by blast
  have deriv: "Par ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm a' (a_Var_f y)) R" using Par_Abs fresh by auto
  have sc: "term_scope 1 a" "term_scope 1 a'" using par_scope[OF deriv] by simp+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, rule par_abs_intro[where L="L |\<union>| {|x|}"])
    have "\<forall>y. y |\<notin>| L \<longrightarrow>
      Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm a' (a_Var_f y))) R"
    proof (intro allI impI)
      fix y assume "y |\<notin>| L"
      moreover have "Par ((y,Nom)#V) u v Nom" using Par_Abs.prems(1) by (rule par_weaken) auto
      moreover have "substitution_context x ((y,Nom)#W) ((y,Nom)#V)"
        using Par_Abs.prems(2) by (rule substitution_context_cons)
      ultimately show "Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm a' (a_Var_f y))) R"
        using Par_Abs by auto
    qed
    then show "\<forall>y. y |\<notin>| L |\<union>| {|x|}
      \<longrightarrow> Par ([(y,Nom)]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))
                                         (open_tm_wrt_tm (tm_subst_tm_tm v x a') (a_Var_f y)) R"
      using sc par_scope[OF Par_Abs.prems(1)] by (auto simp: term_subst_open)
  qed
next
  case (Par_Pi W A A' R L B B' rho)
  obtain y where fresh: "y |\<notin>| L" using fresh_nat by blast
  have deriv: "Par ((y,Nom)#W) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) R" using Par_Pi fresh by auto
  have sc: "term_scope 1 B" "term_scope 1 B'" using par_scope[OF deriv] by simp+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, rule par_pi_intro[where L="L |\<union>| {|x|}"])
    show "Par V (tm_subst_tm_tm u x A) (tm_subst_tm_tm v x A') R" using Par_Pi by blast
  next
    have "\<forall>y. y |\<notin>| L \<longrightarrow>
      Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm B' (a_Var_f y))) R"
    proof (intro allI impI)
      fix y assume "y |\<notin>| L"
      moreover have "Par ((y,Nom)#V) u v Nom" using Par_Pi.prems(1) by (rule par_weaken) auto
      moreover have "substitution_context x ((y,Nom)#W) ((y,Nom)#V)"
        using Par_Pi.prems(2) by (rule substitution_context_cons)
      ultimately show "Par ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y))) (tm_subst_tm_tm v x (open_tm_wrt_tm B' (a_Var_f y))) R"
        using Par_Pi by auto
    qed
    then show "\<forall>y. y |\<notin>| L |\<union>| {|x|}
      \<longrightarrow> Par ([(y,Nom)]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))
                                         (open_tm_wrt_tm (tm_subst_tm_tm v x B') (a_Var_f y)) R"
      using sc par_scope[OF Par_Pi.prems(1)] by (auto simp: term_subst_open)
  qed
next
  case (Par_CAbs L W a a' R)
  obtain c where new: "c |\<notin>| L" using fresh_nat by blast
  have deriv: "Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)) R" using Par_CAbs new by auto
  have sc: "term_scope 0 a" "term_scope 0 a'" using par_scope[OF deriv] by simp+
  have "Par V (tm_subst_tm_tm u x (open_tm_wrt_co a (g_Var_f c))) (tm_subst_tm_tm v x (open_tm_wrt_co a' (g_Var_f c))) R"
    using Par_CAbs new by auto
  then have deriv': "Par V (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x a') R"
    using sc by (simp add: term_scope_co_closed[where n=0])
  show ?case
    apply (simp only: tm_subst_tm_tm.simps, rule par_cabs_intro[where L="{||}"])
    using Par_CAbs deriv' sc par_scope[OF Par_CAbs.prems(1)]
    by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  obtain c where new: "c |\<notin>| L" using fresh_nat by blast
  have deriv: "Par W (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B' (g_Var_f c)) R" using Par_CPi new by auto
  have sc: "term_scope 0 B" "term_scope 0 B'" using par_scope[OF deriv] by simp+
  have "Par V (tm_subst_tm_tm u x (open_tm_wrt_co B (g_Var_f c))) (tm_subst_tm_tm v x (open_tm_wrt_co B' (g_Var_f c))) R"
    using Par_CPi new by auto
  then have deriv': "Par V (tm_subst_tm_tm u x B) (tm_subst_tm_tm v x B') R"
    using sc by (simp add: term_scope_co_closed[where n=0])
  show ?case
    apply (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps, rule par_cpi_intro[where L="{||}"])
    using Par_CPi deriv' sc par_scope[OF Par_CPi.prems(1)]
    by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then obtain q q' where shape:
      "a = fix_prefix q" "a' = fix_prefix q'" "nu = Role Nom" "a2 = fix_unfold a1'"
    by (blast elim: par_axiomD)
  from Par_AxiomApp have "Par V (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x a') R" by blast
  then have "Par V (fix_prefix (tm_subst_tm_tm u x q)) (fix_prefix (tm_subst_tm_tm v x q')) R"
    using shape by simp
  then have pq: "Par V (tm_subst_tm_tm u x q) (tm_subst_tm_tm v x q') Nom"
    by (auto elim: par_fix_prefixD)
  have pk: "Par V (tm_subst_tm_tm u x a1) (tm_subst_tm_tm v x a1') Nom"
    using Par_AxiomApp.IH(2) Par_AxiomApp.prems shape by (simp add: param_def)
  from par_scope[OF pq] par_scope[OF pk] shape
  show ?case by (auto intro: par_fixI pq pk term_scope_lc)
next
  case Par_AxiomCApp
  then show ?case using par_axiom_capp_impossible by blast
next
  case (Par_PatternFalse W a a' b1 b1' R b2 b2' F As)
  have v: "Value Nom (tm_subst_tm_tm v x a')"
    using par_scope[OF Par_PatternFalse.hyps(1)] par_scope[OF Par_PatternFalse.prems(1)] Par_PatternFalse.hyps
    by (auto intro!: value_subst)
  from Par_MultiPar_joins.Par_PatternFalse[OF Par_PatternFalse.IH(1)[OF Par_PatternFalse.prems]
     Par_PatternFalse.IH(2)[OF Par_PatternFalse.prems]
     Par_PatternFalse.IH(3)[OF Par_PatternFalse.prems] v no_appspath]
  have "Par V (a_Pattern Nom (tm_subst_tm_tm u x a) F As (tm_subst_tm_tm u x b1) (tm_subst_tm_tm u x b2))
      (tm_subst_tm_tm v x b2') R" by blast
  then show ?case by simp
qed (auto simp: signature_ax FixPat_def intro: Par_MultiPar_joins.intros)

lemma par_open_bodies:
  assumes "Par ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)) R"
    "Par W u v Nom" "y |\<notin>| fv_tm_tm_tm a" "y |\<notin>| fv_tm_tm_tm b"
  shows "Par W (open_tm_wrt_tm a u) (open_tm_wrt_tm b v) R"
proof -
  have "substitution_context y ((y,Nom)#W) W"
    by (auto simp: substitution_context_def)
  from par_subst[OF assms(1,2) this] par_scope[OF assms(1)] par_scope[OF assms(2)] assms(3,4)
  show ?thesis by (simp add: term_open_subst)
qed


inductive_cases roleing_any_appE: "roleing W (a_App a nu b) R"
inductive_cases roleing_absE: "roleing W (a_UAbs rho a) R"
inductive_cases roleing_piE: "roleing W (a_Pi rho A B) R"
inductive_cases roleing_cabsE: "roleing W (a_UCAbs a) R"
inductive_cases roleing_cpiE: "roleing W (a_CPi phi B) R"
inductive_cases roleing_cappE: "roleing W (a_CApp a g) R"
inductive_cases roleing_patternE: "roleing W (a_Pattern Nom a F As b c) R"
inductive_cases par_appE [case_names Par_Refl Par_Beta Par_App Par_AxiomApp]: "Par W (a_App a nu b) t R"
inductive_cases par_cappE [case_names Par_Refl Par_CBeta Par_CApp Par_AxiomCApp]: "Par W (a_CApp a g_Triv) t R"
inductive_cases par_absE [case_names Par_Refl Par_Abs]: "Par W (a_UAbs rho a) t R"
inductive_cases par_piE [case_names Par_Refl Par_Pi]: "Par W (a_Pi rho A B) t R"
inductive_cases par_cabsE [case_names Par_Refl Par_CAbs]: "Par W (a_UCAbs a) t R"
inductive_cases par_cpiE [case_names Par_Refl Par_CPi]: "Par W (a_CPi (Eq a b A R1) B) t R"
inductive_cases par_patternE [case_names Par_Refl Par_Pattern Par_PatternTrue Par_PatternFalse]: "Par W (a_Pattern Nom a F As b c) t R"



lemma roleing_absD:
  "roleing W (a_UAbs rho a) R \<Longrightarrow>
   \<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> roleing ([(x,Nom)]@W) (open_tm_wrt_tm a (a_Var_f x)) R"
  by (erule roleing_absE; auto)

lemma roleing_piD:
  "roleing W (a_Pi rho A B) R \<Longrightarrow> roleing W A R \<and>
   (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> roleing ([(x,Nom)]@W) (open_tm_wrt_tm B (a_Var_f x)) R)"
  by (erule roleing_piE; auto)

lemma roleing_cabsD:
  "roleing W (a_UCAbs a) R \<Longrightarrow>
   \<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> roleing W (open_tm_wrt_co a (g_Var_f x)) R"
  by (erule roleing_cabsE; blast)

lemma roleing_cpiD:
  "roleing W (a_CPi (Eq a b A R1) B) R \<Longrightarrow> roleing W a R1 \<and> roleing W b R1 \<and> roleing W A Rep \<and>
   (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> roleing W (open_tm_wrt_co B (g_Var_f x)) R)"
  by (erule roleing_cpiE; blast)

lemma par_uabsD:
  assumes "Par W (a_UAbs rho a) t R"
  obtains b L where "t = a_UAbs rho b"
    "\<forall>x. x |\<notin>| L \<longrightarrow>
     Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
proof -
  show thesis
  proof (rule par_absE[OF assms])
    assume refl: "t = a_UAbs rho a" "roleing W (a_UAbs rho a) R"
    from roleing_absD[OF refl(2)] obtain L where L: "\<forall>x. x |\<notin>| L \<longrightarrow> roleing ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) R"
      by (elim exE; simp)
    show thesis by (rule that[OF refl(1), of L]) (use L in \<open>auto intro: par_refl_intro\<close>)
  next
    fix L b
    assume eq: "t = a_UAbs rho b" and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    show thesis by (rule that[OF eq body])
  qed
qed

lemma par_piD:
  assumes "Par W (a_Pi rho A B) t R"
  obtains A' B' L where "t = a_Pi rho A' B'" "Par W A A' R"
    "\<forall>x. x |\<notin>| L \<longrightarrow>
     Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
proof -
  show thesis
  proof (rule par_piE[OF assms])
    assume refl: "t = a_Pi rho A B" "roleing W (a_Pi rho A B) R"
    from roleing_piD[OF refl(2)] obtain L where p: "roleing W A R"
      "\<forall>x. x |\<notin>| L \<longrightarrow> roleing ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) R"
      by (elim conjE exE; simp)
    show thesis by (rule that[OF refl(1) par_refl_intro[OF p(1)], of L])
      (use p(2) in \<open>auto intro: par_refl_intro\<close>)
  next
    fix A' L B'
    assume eq: "t = a_Pi rho A' B'" and dom: "Par W A A' R"
      and body: "\<forall>x. x |\<notin>| L \<longrightarrow> Par ((x,Nom)#W)
         (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
    show thesis by (rule that[OF eq dom body])
  qed
qed

lemma co_open_par:
  "Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) R \<Longrightarrow> Par W a b R"
  using par_scope by (fastforce simp: term_scope_co_closed[where n=0])

lemma par_ucabsD:
  assumes "Par W (a_UCAbs a) t R"
  obtains b where "t = a_UCAbs b" "Par W a b R"
proof -
  show thesis
  proof (rule par_cabsE[OF assms])
    assume refl: "t = a_UCAbs a" "roleing W (a_UCAbs a) R"
    from roleing_cabsD[OF refl(2)] obtain L where L: "\<forall>x. x |\<notin>| L \<longrightarrow> roleing W (open_tm_wrt_co a (g_Var_f x)) R"
      by (elim exE; simp)
    obtain x where "x |\<notin>| L" using fresh_nat by blast
    with L have "roleing W (open_tm_wrt_co a (g_Var_f x)) R" by blast
    from co_open_par[OF par_refl_intro[OF this]] show thesis by (rule that[OF refl(1)])
  next
    fix L b
    assume t: "t = a_UCAbs b" and L: "\<forall>x. x |\<notin>| L \<longrightarrow>
         Par W (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) R"
    from L fresh_nat obtain x where "Par W (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) R" by blast
    from co_open_par[OF this] show thesis by (rule that[OF t])
  qed
qed

lemma par_cpiD:
  assumes "Par W (a_CPi (Eq a b A R1) B) t R"
  obtains a' b' A' B' where "t = a_CPi (Eq a' b' A' R1) B'"
    "Par W a a' R1" "Par W b b' R1" "Par W A A' Rep" "Par W B B' R"
proof -
  show thesis
  proof (rule par_cpiE[OF assms])
    assume refl: "t = a_CPi (Eq a b A R1) B" "roleing W (a_CPi (Eq a b A R1) B) R"
    from roleing_cpiD[OF refl(2)] obtain L where p: "roleing W a R1" "roleing W b R1" "roleing W A Rep"
      "\<forall>x. x |\<notin>| L \<longrightarrow> roleing W (open_tm_wrt_co B (g_Var_f x)) R"
      by (elim conjE exE; simp)
    from p(4) fresh_nat obtain x where b: "roleing W (open_tm_wrt_co B (g_Var_f x)) R" by blast
    show thesis by (rule that[OF refl(1) par_refl_intro[OF p(1)] par_refl_intro[OF p(2)]
                               par_refl_intro[OF p(3)] co_open_par[OF par_refl_intro[OF b]]])
  next
    fix A' a' b' L B'
    assume t: "t = a_CPi (Eq a' b' A' R1) B'" and p:
      "Par W A A' Rep" "Par W a a' R1" "Par W b b' R1"
      and L: "\<forall>x. x |\<notin>| L \<longrightarrow>
         Par W (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co B' (g_Var_f x)) R"
    from L fresh_nat obtain x where "Par W (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co B' (g_Var_f x)) R" by blast
    from co_open_par[OF this] show thesis by (rule that[OF t p(2,3,1)])
  qed
qed

lemma par_cabs_plainI:
  assumes "Par W a b R"
  shows "Par W (a_UCAbs a) (a_UCAbs b) R"
  apply (rule par_cabs_intro[where L="{||}"])
  using par_scope[OF assms] assms by (auto simp: term_scope_co_closed[where n=0])

lemma par_cpi_plainI:
  assumes "Par W A A' Rep" "Par W a a' R1" "Par W b b' R1" "Par W B B' R"
  shows "Par W (a_CPi (Eq a b A R1) B) (a_CPi (Eq a' b' A' R1) B') R"
  apply (rule par_cpi_intro[where L="{||}", OF assms(1-3)])
  using par_scope[OF assms(4)] assms(4) by (auto simp: term_scope_co_closed[where n=0])

lemma par_lam_open:
  assumes "Par W (a_UAbs rho a) (a_UAbs rho b) R" "Par W u v Nom"
  shows "Par W (open_tm_wrt_tm a u) (open_tm_wrt_tm b v) R"
proof -
  obtain L where L: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    using par_uabsD[OF assms(1)] by auto
  obtain x where x: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  show ?thesis using L x assms(2) by (auto intro: par_open_bodies)
qed

lemma par_fix_unfold:
  "Par W k k' Nom \<Longrightarrow> Par W (fix_unfold k) (fix_unfold k') R"
proof -
  assume k: "Par W k k' Nom"
  have f: "Par W (a_Fam Fix) (a_Fam Fix) Nom"
    by (auto intro!: Par_Refl role_leaves simp: toplevel_def)
  have b: "Par W a_Bullet a_Bullet Nom" by (auto intro!: Par_Refl role_leaves)
  have p: "Par W (fix_prefix a_Bullet) (fix_prefix a_Bullet) Nom"
    by (rule Par_App) (auto intro: f b)
  show ?thesis
    using k p par_widen[OF k SubRole.NomBot, of R]
    by (auto intro!: Par_App[where nu="Rho Rel"])
qed

lemma par_target_refl:
  "Par W a b R \<Longrightarrow> Par W b b R"
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case Par_Beta
  then show ?case by (blast intro: par_lam_open)
next
  case (Par_CBeta W a a' R)
  have "Par W (a_UCAbs a') (a_UCAbs a') R" by (rule Par_CBeta.IH)
  from par_ucabsD[OF this] obtain t where "a_UCAbs a' = a_UCAbs t" "Par W a' t R" by blast
  then have p: "Par W a' a' R" by simp
  then show ?case using par_scope[OF p] by (auto simp: term_scope_co_closed[where n=0])
next
  case (Par_AxiomApp F p b A R1 Rs a W a' R a1 a1' nu p' b' D' a2)
  then obtain q q' where p: "nu = Role Nom" "a2 = fix_unfold a1'"
    by (blast elim: par_axiomD)
  have "Par W a1' a1' Nom" using Par_AxiomApp.IH(2) p(1) by simp
  from par_fix_unfold[OF this, of R] show ?case unfolding p(2) .
next
  case Par_AxiomCApp
  then show ?case using par_axiom_capp_impossible by blast
next
  case (Par_Abs L W a a' R rho)
  show ?case by (rule par_abs_intro[where L=L]) (use Par_Abs in auto)
next
  case (Par_Pi W A A' R L B B' rho)
  show ?case by (rule par_pi_intro[where L=L]) (use Par_Pi in auto)
next
  case (Par_CAbs L W a a' R)
  show ?case by (rule par_cabs_intro[where L=L]) (use Par_CAbs in auto)
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  show ?case by (rule par_cpi_intro[where L=L]) (use Par_CPi in auto)
qed (auto simp: signature_ax FixPat_def intro: Par_MultiPar_joins.intros)

lemma value_par:
  "Value R a \<Longrightarrow> Par W a b R \<Longrightarrow> Value R b"
proof (induction arbitrary: W b rule: Value.induct)
  case (Value_UAbsIrrel L R a)
  from par_uabsD[OF Value_UAbsIrrel.prems] obtain a' K where shape: "b = a_UAbs Irrel a'"
     and p: "\<forall>x. x |\<notin>| K \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
    by blast
  show ?case unfolding shape
    using p Value_UAbsIrrel by (intro Value.Value_UAbsIrrel[where L="L |\<union>| K"], auto)
next
  case Value_Path
  then show ?case by (metis Value.Value_Path rigid_spine_case case_path_par)
next
  case (Value_Pi A rho B R)
  from par_piD[OF Value_Pi.prems] obtain A' B' where sh: "b = a_Pi rho A' B'" "Par W A A' R" by blast
  have sc: "term_scope 0 A'" "term_scope 0 (a_Pi rho A' B')"
    using par_scope[OF sh(2)] par_scope[OF Value_Pi.prems] sh(1) by simp_all
  show ?case unfolding sh(1) by (rule Value.Value_Pi[OF term_scope_lc[OF sc(1)] term_scope_lc[OF sc(2)]])
next
  case (Value_CPi phi B R)
  obtain a0 b0 A0 r where sh: "phi = Eq a0 b0 A0 r" by (cases phi; auto)
  show ?case
  proof (rule par_cpiD[OF Value_CPi.prems[unfolded sh]])
    fix a' b' A' B'
    assume out: "b = a_CPi (Eq a' b' A' r) B'" "Par W a0 a' r" "Par W b0 b' r" "Par W A0 A' Rep" "Par W B B' R"
    have sc: "term_scope 0 a'" "term_scope 0 b'" "term_scope 0 A'" "term_scope 0 (a_CPi (Eq a' b' A' r) B')"
      using par_scope[OF out(2)] par_scope[OF out(3)] par_scope[OF out(4)] par_scope[OF Value_CPi.prems]
        out(1) by simp_all
    show "Value R b" unfolding out(1)
      by (rule Value.Value_CPi[OF lc_Eq[OF term_scope_lc[OF sc(1)] term_scope_lc[OF sc(2)] term_scope_lc[OF sc(3)]]
                                      term_scope_lc[OF sc(4)]])
  qed
next
  case (Value_UAbsRel a R)
  from par_uabsD[OF Value_UAbsRel.prems] obtain d where shape: "b = a_UAbs Rel d" by blast
  have "lc_tm b" using par_scope[OF Value_UAbsRel.prems] term_scope_lc by blast
  from this[unfolded shape] show ?case unfolding shape by (rule Value.Value_UAbsRel)
next
  case (Value_UCAbs a R)
  from par_ucabsD[OF Value_UCAbs.prems] obtain d where shape: "b = a_UCAbs d" by blast
  have "lc_tm b" using par_scope[OF Value_UCAbs.prems] term_scope_lc by blast
  from this[unfolded shape] show ?case unfolding shape by (rule Value.Value_UCAbs)
qed (auto elim!: Par.cases intro: Value.intros)

lemma par_app_cases [consumes 1, case_names App Beta Fix]:
  assumes "Par W (a_App a nu b) t R"
  and app: "\<And>a' b'. Par W a a' R \<Longrightarrow> Par W b b' (app_role nu R) \<Longrightarrow> t = a_App a' nu b' \<Longrightarrow> P"
  and beta: "\<And>rho a' b'. nu = Rho rho \<Longrightarrow>
      Par W a (a_UAbs rho a') R \<Longrightarrow> Par W b b' Nom \<Longrightarrow> t = open_tm_wrt_tm a' b' \<Longrightarrow> P"
  and unfold_fix: "\<And>q q' b'. a = fix_prefix q \<Longrightarrow> nu = Role Nom \<Longrightarrow>
      Par W q q' Nom \<Longrightarrow> Par W b b' Nom \<Longrightarrow> t = fix_unfold b' \<Longrightarrow> P"
  shows P
  apply (rule par_appE[OF assms(1)])
  subgoal premises refl
  proof -
    have "roleing W a R \<and> roleing W b (app_role nu R)"
      by (rule roleing_any_appE[OF refl(2)]; simp_all)
    then show P using refl(1) by (auto intro: app par_refl_intro)
  qed
  subgoal premises p by (rule beta[OF p(1,3,4,2)])
  subgoal premises p by (rule app[OF p(2,3,1)])
  subgoal premises p for F pat rhs A rr Rs a' k p' b' D'
  proof (rule par_axiomD[OF p(1) conjI[OF p(7,8)] p(2,4,5)])
    fix q q'
    assume q: "a = fix_prefix q" "a' = fix_prefix q'" "nu = Role Nom" "t = fix_unfold k"
      "lc_tm q" "lc_tm q'" "lc_tm k" "Par W q q' Nom"
    from p(3) q(3) have arg: "Par W b k Nom" by simp
    show P by (rule unfold_fix[OF q(1,3,8) arg q(4)])
  qed
  done

lemma par_capp_cases [consumes 1, case_names App Beta]:
  assumes "Par W (a_CApp a g_Triv) t R"
  and app: "\<And>a'. Par W a a' R \<Longrightarrow> t = a_CApp a' g_Triv \<Longrightarrow> P"
  and beta: "\<And>a'. Par W a (a_UCAbs a') R \<Longrightarrow> term_scope 0 a' \<Longrightarrow> t = a' \<Longrightarrow> P"
  shows P
  apply (rule par_cappE[OF assms(1)])
  subgoal premises refl
  proof -
    have "roleing W a R" using refl(2) by (cases rule: roleing_cappE; auto)
    from par_refl_intro[OF this] refl(1) show P by (rule app)
  qed
  subgoal for a'
    using par_scope[of W a "a_UCAbs a'" R]
    by (auto simp: term_scope_co_closed[where n=0] intro: beta)
  subgoal premises p by (rule app[OF p(2) p(1)])
  subgoal premises p by (rule FalseE[OF par_axiom_capp_impossible[OF p(1,3,4)]])
  done

lemma par_pattern_cases [consumes 1, case_names Cong False]:
  assumes "Par W (a_Pattern Nom a F As b c) t R"
  and cong: "\<And>a' b' c'. Par W a a' Nom \<Longrightarrow> Par W b b' R \<Longrightarrow> Par W c c' R \<Longrightarrow>
    t = a_Pattern Nom a' F As b' c' \<Longrightarrow> P"
  and red: "\<And>a' b' c'. Par W a a' Nom \<Longrightarrow> Par W b b' R \<Longrightarrow> Par W c c' R \<Longrightarrow>
    Value Nom a' \<Longrightarrow> t = c' \<Longrightarrow> P"
  shows P
  using assms(1) by (cases rule: par_patternE)
    (auto elim!: roleing_patternE intro: cong red Par_Refl)


abbreviation parallel_join :: "role_context \<Rightarrow> role \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "parallel_join W R a b \<equiv> \<exists>c. Par W a c R \<and> Par W b c R"

lemma par_join_sym: "parallel_join W R a b \<Longrightarrow> parallel_join W R b a"
  by blast

lemma par_join_app:
  "parallel_join W R f g \<Longrightarrow> parallel_join W (app_role nu R) a b \<Longrightarrow>
   parallel_join W R (a_App f nu a) (a_App g nu b)"
  by (blast intro: Par_App)

lemma par_join_beta_app:
  assumes "parallel_join W R (a_UAbs rho a) g" "parallel_join W Nom b b'"
  shows "parallel_join W R (open_tm_wrt_tm a b) (a_App g (Rho rho) b')"
proof -
  from assms obtain f v where p: "Par W (a_UAbs rho a) f R" "Par W g f R" "Par W b v Nom" "Par W b' v Nom"
    by blast
  from par_uabsD[OF p(1)] obtain a' where f: "f = a_UAbs rho a'" by blast
  have "Par W (open_tm_wrt_tm a b) (open_tm_wrt_tm a' v) R"
    using par_lam_open[OF p(1)[unfolded f] p(3)] .
  moreover have "Par W (a_App g (Rho rho) b') (open_tm_wrt_tm a' v) R"
    by (rule Par_Beta[OF p(2)[unfolded f] p(4)])
  ultimately show ?thesis by blast
qed

lemma par_join_beta_beta:
  assumes "parallel_join W R (a_UAbs rho a) (a_UAbs rho a')" "parallel_join W Nom b b'"
  shows "parallel_join W R (open_tm_wrt_tm a b) (open_tm_wrt_tm a' b')"
proof -
  from assms obtain f v where p: "Par W (a_UAbs rho a) f R" "Par W (a_UAbs rho a') f R" "Par W b v Nom" "Par W b' v Nom"
    by blast
  from par_uabsD[OF p(1)] obtain a'' where f: "f = a_UAbs rho a''" by blast
  from par_lam_open[OF p(1)[unfolded f] p(3)] par_lam_open[OF p(2)[unfolded f] p(4)]
  show ?thesis by blast
qed

lemma prefix_par_cong:
  "Par W q q' Nom \<Longrightarrow> Par W (fix_prefix q) (fix_prefix q') R"
  by (rule Par_App) (auto intro!: Par_Refl role_leaves simp: toplevel_def)

lemma par_join_fix_fix:
  "parallel_join W Nom a b \<Longrightarrow> parallel_join W R (fix_unfold a) (fix_unfold b)"
  by (blast intro: par_fix_unfold)

lemma par_join_fix_app:
  assumes "Par W (fix_prefix q) f R" "parallel_join W R (fix_prefix q1) f" "parallel_join W Nom a b"
  shows "parallel_join W R (fix_unfold a) (a_App f (Role Nom) b)"
proof -
  from assms(2,3) obtain g k where deriv:
    "Par W (fix_prefix q1) g R" "Par W f g R" "Par W a k Nom" "Par W b k Nom"
    by blast
  obtain q2 where sh: "f = fix_prefix q2"
    using par_fix_prefixD[OF assms(1)] by blast
  obtain q3 where sh': "g = fix_prefix q3" "Par W q2 q3 Nom"
    using par_fix_prefixD[OF deriv(2)[unfolded sh]] by blast
  have "Par W (fix_unfold a) (fix_unfold k) R"
    by (rule par_fix_unfold[OF deriv(3)])
  moreover have "Par W (fix_call q2 b) (fix_unfold k) R"
    using par_scope[OF sh'(2)] par_scope[OF deriv(4)]
    by (auto intro: par_fixI sh' deriv term_scope_lc)
  ultimately show ?thesis using sh by blast
qed

lemma par_join_capp:
  "parallel_join W R a b \<Longrightarrow> parallel_join W R (a_CApp a g_Triv) (a_CApp b g_Triv)"
  by (blast intro: Par_CApp)

lemma par_join_cbeta_app:
  assumes "parallel_join W R (a_UCAbs a) b"
  shows "parallel_join W R a (a_CApp b g_Triv)"
proof -
  from assms obtain f where p: "Par W (a_UCAbs a) f R" "Par W b f R" by blast
  from par_ucabsD[OF p(1)] obtain t where f: "f = a_UCAbs t" and dt: "Par W a t R" by blast
  from Par_CBeta[OF p(2)[unfolded f]] dt par_scope[OF dt] show ?thesis
    by (auto simp: term_scope_co_closed[where n=0])
qed

lemma par_join_cbeta_cbeta:
  "parallel_join W R (a_UCAbs a) (a_UCAbs b) \<Longrightarrow> parallel_join W R a b"
  by (auto elim!: par_ucabsD)

lemma par_symmetric_bodies:
  assumes "term_scope 1 a" "term_scope 1 b"
      "\<And>x. x |\<notin>| L \<Longrightarrow> parallel_join ((x,Nom)#W) R
           (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
  obtains c where
    "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm c (a_Var_f y)) R"
    "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm c (a_Var_f y)) R"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  then obtain t where p:
    "Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) t R"
    "Par ((x,Nom)#W) (open_tm_wrt_tm b (a_Var_f x)) t R"
    using assms(3) by force
  have st: "term_scope 0 t" using par_scope[OF p(1)] by simp
  have lift: "\<And>y d. Par ((x,Nom)#W) (open_tm_wrt_tm d (a_Var_f x)) t R \<Longrightarrow>
    term_scope 1 d \<Longrightarrow> x |\<notin>| fv_tm_tm_tm d \<Longrightarrow>
    Par ((y,Nom)#W) (open_tm_wrt_tm d (a_Var_f y)) (open_tm_wrt_tm (term_close 0 x t) (a_Var_f y)) R"
  proof -
    fix y d
    assume pre: "Par ((x,Nom)#W) (open_tm_wrt_tm d (a_Var_f x)) t R"
      "term_scope 1 d" "x |\<notin>| fv_tm_tm_tm d"
    have env: "substitution_context x ((x,Nom)#W) ((y,Nom)#W)"
      by (auto simp: substitution_context_def)
    have replacement: "Par ((y,Nom)#W) (a_Var_f y) (a_Var_f y) Nom"
      by (rule Par_Refl, rule role_leaves(3)) (auto intro: SubRole.NomBot)
    from par_subst[OF pre(1) replacement env] pre(2,3) st show
      "Par ((y,Nom)#W) (open_tm_wrt_tm d (a_Var_f y)) (open_tm_wrt_tm (term_close 0 x t) (a_Var_f y)) R"
      by (simp add: term_open_subst term_open_close)
  qed
  show thesis
    by (rule that[of "term_close 0 x t"]) (use fresh assms p in \<open>auto intro: lift\<close>)
qed


lemma par_join_app_cases:
  assumes p: "Par W (a_App f nu a) b R" "Par W (a_App f nu a) c R"
      and fun_join: "\<And>u v. Par W f u R \<Longrightarrow> Par W f v R \<Longrightarrow> parallel_join W R u v"
      and arg_join: "\<And>S u v. Par W a u S \<Longrightarrow> Par W a v S \<Longrightarrow> parallel_join W S u v"
  shows "parallel_join W R b c"
  using p(1)
proof (cases rule: par_app_cases)
  case (App f1 a1)
  note left = App
  from p(2) show ?thesis
  proof (cases rule: par_app_cases)
    case (App f2 a2)
    show ?thesis unfolding left(3) App(3)
      by (rule par_join_app[OF fun_join[OF left(1) App(1)] arg_join[OF left(2) App(2)]])
  next
    case (Beta rho B a2)
    have jf: "parallel_join W R (a_UAbs rho B) f1"
      by (rule fun_join[OF Beta(2) left(1)])
    have ja: "parallel_join W Nom a2 a1"
      using Beta(1,3) left(2) by (auto intro: arg_join)
    show ?thesis unfolding left(3) Beta(4) Beta(1)
      by (rule par_join_sym[OF par_join_beta_app[OF jf ja]])
  next
    case (Fix q q' a2)
    have prefix: "Par W (fix_prefix q) f1 R" using left(1) Fix(1) by simp
    have jf: "parallel_join W R (fix_prefix q') f1"
      using Fix(1,3) left(1) by (auto intro: fun_join prefix_par_cong)
    have ja: "parallel_join W Nom a2 a1"
      using Fix(2,4) left(2) by (auto intro: arg_join)
    show ?thesis unfolding left(3) Fix(5) Fix(2)
      by (rule par_join_sym[OF par_join_fix_app[OF prefix jf ja]])
  qed
next
  case (Beta rho B a1)
  note left = Beta
  from p(2) show ?thesis
  proof (cases rule: par_app_cases)
    case (App f2 a2)
    have jf: "parallel_join W R (a_UAbs rho B) f2"
      by (rule fun_join[OF left(2) App(1)])
    have ja: "parallel_join W Nom a1 a2" using left(1,3) App(2) by (auto intro: arg_join)
    show ?thesis unfolding left(4) App(3) left(1)
      by (rule par_join_beta_app[OF jf ja])
  next
    case (Beta rho' B' a2)
    then have "rho' = rho" using left(1) by simp
    then have jf: "parallel_join W R (a_UAbs rho B) (a_UAbs rho B')"
      using fun_join[OF left(2) Beta(2)] by simp
    show ?thesis unfolding left(4) Beta(4)
      by (rule par_join_beta_beta[OF jf arg_join[OF left(3) Beta(3)]])
  next
    case Fix
    with left show ?thesis by simp
  qed
next
  case (Fix q q' a1)
  note left = Fix
  from p(2) show ?thesis
  proof (cases rule: par_app_cases)
    case (App f2 a2)
    have prefix: "Par W (fix_prefix q) f2 R" using App(1) left(1) by simp
    have jf: "parallel_join W R (fix_prefix q') f2"
      using left(1,3) App(1) by (auto intro: fun_join prefix_par_cong)
    have ja: "parallel_join W Nom a1 a2" using left(2,4) App(2) by (auto intro: arg_join)
    show ?thesis unfolding left(5) App(3) left(2)
      by (rule par_join_fix_app[OF prefix jf ja])
  next
    case Beta
    with left show ?thesis by simp
  next
    case (Fix s s' a2)
    show ?thesis unfolding left(5) Fix(5)
      by (rule par_join_fix_fix[OF arg_join[OF left(4) Fix(4)]])
  qed
qed

lemma par_join_capp_cases:
  assumes p: "Par W (a_CApp f g_Triv) b R" "Par W (a_CApp f g_Triv) c R"
      and fun_join: "\<And>u v. Par W f u R \<Longrightarrow> Par W f v R \<Longrightarrow> parallel_join W R u v"
  shows "parallel_join W R b c"
  using p(1)
proof (cases rule: par_capp_cases)
  case (App f1)
  note left = App
  from p(2) show ?thesis
  proof (cases rule: par_capp_cases)
    case (App f2)
    show ?thesis unfolding left(2) App(2)
      by (rule par_join_capp[OF fun_join[OF left(1) App(1)]])
  next
    case (Beta f2)
    show ?thesis unfolding left(2) Beta(3)
      by (rule par_join_sym[OF par_join_cbeta_app[OF fun_join[OF Beta(1) left(1)]]])
  qed
next
  case (Beta f1)
  note left = Beta
  from p(2) show ?thesis
  proof (cases rule: par_capp_cases)
    case (App f2)
    show ?thesis unfolding left(3) App(2)
      by (rule par_join_cbeta_app[OF fun_join[OF left(1) App(1)]])
  next
    case (Beta f2)
    show ?thesis unfolding left(3) Beta(3)
      by (rule par_join_cbeta_cbeta[OF fun_join[OF left(1) Beta(1)]])
  qed
qed

lemma par_join_pattern_false_cong:
  assumes a: "parallel_join W Nom a1 a2" and b: "parallel_join W R b1 b2" and c: "parallel_join W R c1 c2"
    and v: "Value Nom a1"
  shows "parallel_join W R c1 (a_Pattern Nom a2 F As b2 c2)"
proof -
  from a obtain a' where a: "Par W a1 a' Nom" "Par W a2 a' Nom" by blast
  from b obtain b' where b: "Par W b2 b' R" by blast
  from c obtain c' where c: "Par W c1 c' R" "Par W c2 c' R" by blast
  have "Value Nom a'" by (rule value_par[OF v a(1)])
  from Par_PatternFalse[OF a(2) b c(2) this no_appspath] c(1)
  show ?thesis by blast
qed

lemma par_join_pattern_cases:
  assumes p: "Par W (a_Pattern Nom a F As b c) t R" "Par W (a_Pattern Nom a F As b c) u R"
  and a: "\<And>x y. Par W a x Nom \<Longrightarrow> Par W a y Nom \<Longrightarrow> parallel_join W Nom x y"
  and b: "\<And>x y. Par W b x R \<Longrightarrow> Par W b y R \<Longrightarrow> parallel_join W R x y"
  and c: "\<And>x y. Par W c x R \<Longrightarrow> Par W c y R \<Longrightarrow> parallel_join W R x y"
  shows "parallel_join W R t u"
  using p(1)
proof (cases rule: par_pattern_cases)
  case (Cong a1 b1 c1)
  note left = Cong
  from p(2) show ?thesis
  proof (cases rule: par_pattern_cases)
    case (Cong a2 b2 c2)
    from a[OF left(1) Cong(1)] b[OF left(2) Cong(2)] c[OF left(3) Cong(3)]
    show ?thesis unfolding left(4) Cong(4) by (blast intro: Par_Pattern)
  next
    case (False a2 b2 c2)
    from a[OF left(1) False(1)] b[OF left(2) False(2)] c[OF left(3) False(3)] False(4)
    show ?thesis unfolding left(4) False(5)
      by (meson par_join_pattern_false_cong par_join_sym)
  qed
next
  case (False a1 b1 c1)
  note left = False
  from p(2) show ?thesis
  proof (cases rule: par_pattern_cases)
    case (Cong a2 b2 c2)
    from a[OF left(1) Cong(1)] b[OF left(2) Cong(2)] c[OF left(3) Cong(3)] left(4)
    show ?thesis unfolding left(5) Cong(4)
      by (rule par_join_pattern_false_cong)
  next
    case (False a2 b2 c2)
    from c[OF left(3) False(3)] show ?thesis unfolding left(5) False(5) .
  qed
qed

lemma par_pattern_nom:
  "Par W (a_Pattern r a F As b c) t R \<Longrightarrow> r = Nom"
proof -
  assume "Par W (a_Pattern r a F As b c) t R"
  from par_source[OF this] show "r = Nom" by (cases rule: roleing.cases; auto)
qed

lemma par_leaf_star: "Par W a_Star b R \<Longrightarrow> b = a_Star"
  by (erule Par.cases; auto simp: signature_ax FixPat_def)

lemma par_leaf_bullet: "Par W a_Bullet b R \<Longrightarrow> b = a_Bullet"
  by (erule Par.cases; auto simp: signature_ax FixPat_def)

lemma par_leaf_var: "Par W (a_Var_f x) b R \<Longrightarrow> b = a_Var_f x"
  by (erule Par.cases; auto simp: signature_ax FixPat_def)

theorem confluence:
 "Par W a a1 R \<Longrightarrow> Par W a a2 R \<Longrightarrow> \<exists>b. Par W a1 b R \<and> Par W a2 b R"
proof (induction a arbitrary: a1 a2 W R rule: measure_induct_rule[where f=size])
  case (less a)
  have source: "term_scope 0 a" using par_scope[OF less.prems(1)] by simp
  show ?case
  proof (cases a)
    case (a_App f nu b)
    from less.prems[unfolded a_App] show ?thesis
    proof (rule par_join_app_cases)
      fix u v assume p: "Par W f u R" "Par W f v R"
      show "parallel_join W R u v" by (rule less.IH[OF _ p]) (simp add: a_App)
    next
      fix S u v assume p: "Par W b u S" "Par W b v S"
      show "parallel_join W S u v" by (rule less.IH[OF _ p]) (simp add: a_App)
    qed
  next
    case (a_CApp f g)
    with source have g: "g = g_Triv" by simp
    from less.prems[unfolded a_CApp g] show ?thesis
    proof (rule par_join_capp_cases)
      fix u v assume p: "Par W f u R" "Par W f v R"
      show "parallel_join W R u v" by (rule less.IH[OF _ p]) (simp add: a_CApp)
    qed
  next
    case (a_UCAbs d)
    from par_ucabsD[OF less.prems(1)[unfolded a_UCAbs]]
    obtain b where b: "a1 = a_UCAbs b" "Par W d b R" by blast
    from par_ucabsD[OF less.prems(2)[unfolded a_UCAbs]]
    obtain c where c: "a2 = a_UCAbs c" "Par W d c R" by blast
    have "parallel_join W R b c" by (rule less.IH[OF _ b(2) c(2)]) (simp add: a_UCAbs)
    then show ?thesis unfolding b(1) c(1) by (blast intro: par_cabs_plainI)
  next
    case (a_CPi phi B)
    obtain a b A r where phi: "phi = Eq a b A r" by (cases phi; auto)
    from par_cpiD[OF less.prems(1)[unfolded a_CPi phi]]
    obtain a1' b1' A1' B1' where l: "a1 = a_CPi (Eq a1' b1' A1' r) B1'"
      "Par W a a1' r" "Par W b b1' r" "Par W A A1' Rep" "Par W B B1' R" by blast
    from par_cpiD[OF less.prems(2)[unfolded a_CPi phi]]
    obtain a2' b2' A2' B2' where r: "a2 = a_CPi (Eq a2' b2' A2' r) B2'"
      "Par W a a2' r" "Par W b b2' r" "Par W A A2' Rep" "Par W B B2' R" by blast
    have a_join: "parallel_join W r a1' a2'" by (rule less.IH[OF _ l(2) r(2)]) (simp add: a_CPi phi)
    have b_join: "parallel_join W r b1' b2'" by (rule less.IH[OF _ l(3) r(3)]) (simp add: a_CPi phi)
    have A_join: "parallel_join W Rep A1' A2'" by (rule less.IH[OF _ l(4) r(4)]) (simp add: a_CPi phi)
    have B_join: "parallel_join W R B1' B2'" by (rule less.IH[OF _ l(5) r(5)]) (simp add: a_CPi phi)
    from a_join b_join A_join B_join show ?thesis unfolding l(1) r(1) by (blast intro: par_cpi_plainI)
  next
    case (a_UAbs rho d)
    from par_uabsD[OF less.prems(1)[unfolded a_UAbs]] obtain b L where l:
      "a1 = a_UAbs rho b" "\<forall>x. x |\<notin>| L \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm d (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R" by blast
    from par_uabsD[OF less.prems(2)[unfolded a_UAbs]] obtain c K where r:
      "a2 = a_UAbs rho c" "\<forall>x. x |\<notin>| K \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm d (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R" by blast
    have sc: "term_scope 1 b" "term_scope 1 c" "term_scope 1 d"
      using par_scope[OF less.prems(1)] par_scope[OF less.prems(2)] l(1) r(1) a_UAbs by simp_all
    have body_join: "\<And>x. x |\<notin>| L |\<union>| K \<Longrightarrow> parallel_join ((x,Nom)#W) R
       (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x))"
      by (rule less.IH[where y="open_tm_wrt_tm d (a_Var_f x)" for x])
         (use sc(3) a_UAbs l(2) r(2) in \<open>auto simp: size_open_free\<close>)
    from par_symmetric_bodies[OF sc(1,2) body_join] obtain mid where m:
      "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm mid (a_Var_f y)) R"
      "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm c (a_Var_f y)) (open_tm_wrt_tm mid (a_Var_f y)) R"
      by blast
    have "Par W a1 (a_UAbs rho mid) R" unfolding l(1)
      by (rule par_abs_intro[where L="{||}"]) (simp add: m(1))
    moreover have "Par W a2 (a_UAbs rho mid) R" unfolding r(1)
      by (rule par_abs_intro[where L="{||}"]) (simp add: m(2))
    ultimately show ?thesis by blast
  next
    case (a_Pi rho A B)
    from par_piD[OF less.prems(1)[unfolded a_Pi]] obtain A1 B1 L where l:
      "a1 = a_Pi rho A1 B1" "Par W A A1 R" "\<forall>x. x |\<notin>| L \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) R" by blast
    from par_piD[OF less.prems(2)[unfolded a_Pi]] obtain A2 B2 K where r:
      "a2 = a_Pi rho A2 B2" "Par W A A2 R" "\<forall>x. x |\<notin>| K \<longrightarrow>
        Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) R" by blast
    have sc: "term_scope 1 B1" "term_scope 1 B2" "term_scope 1 B"
      using par_scope[OF less.prems(1)] par_scope[OF less.prems(2)] l(1) r(1) a_Pi by simp_all
    have A_join: "parallel_join W R A1 A2" by (rule less.IH[OF _ l(2) r(2)]) (simp add: a_Pi)
    have B_join: "\<And>x. x |\<notin>| L |\<union>| K \<Longrightarrow> parallel_join ((x,Nom)#W) R
       (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
      by (rule less.IH[where y="open_tm_wrt_tm B (a_Var_f x)" for x])
         (use sc(3) a_Pi l(3) r(3) in \<open>auto simp: size_open_free\<close>)
    from par_symmetric_bodies[OF sc(1,2) B_join] obtain B0 where m:
      "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm B0 (a_Var_f y)) R"
      "\<And>y. Par ((y,Nom)#W) (open_tm_wrt_tm B2 (a_Var_f y)) (open_tm_wrt_tm B0 (a_Var_f y)) R"
      by blast
    from A_join obtain A0 where j: "Par W A1 A0 R" "Par W A2 A0 R" by blast
    have "Par W a1 (a_Pi rho A0 B0) R" unfolding l(1)
      by (rule par_pi_intro[OF j(1), where L="{||}"]) (simp add: m(1))
    moreover have "Par W a2 (a_Pi rho A0 B0) R" unfolding r(1)
      by (rule par_pi_intro[OF j(2), where L="{||}"]) (simp add: m(2))
    ultimately show ?thesis by blast
  next
    case (a_Pattern r a0 F As b c)
    have r: "r = Nom" using par_pattern_nom[OF less.prems(1)[unfolded a_Pattern]] .
    from less.prems[unfolded a_Pattern r] show ?thesis
    proof (rule par_join_pattern_cases)
      fix u v assume p: "Par W a0 u Nom" "Par W a0 v Nom"
      show "parallel_join W Nom u v" by (rule less.IH[OF _ p]) (simp add: a_Pattern)
    next
      fix u v assume p: "Par W b u R" "Par W b v R"
      show "parallel_join W R u v" by (rule less.IH[OF _ p]) (simp add: a_Pattern)
    next
      fix u v assume p: "Par W c u R" "Par W c v R"
      show "parallel_join W R u v" by (rule less.IH[OF _ p]) (simp add: a_Pattern)
    qed
  next
    case a_Star
    moreover from less.prems[unfolded a_Star] have "a1 = a_Star" "a2 = a_Star" by (auto dest: par_leaf_star)
    ultimately show ?thesis using less.prems by blast
  next
    case a_Bullet
    moreover from less.prems[unfolded a_Bullet] have "a1 = a_Bullet" "a2 = a_Bullet" by (auto dest: par_leaf_bullet)
    ultimately show ?thesis using less.prems by blast
  next
    case (a_Var_f x)
    moreover from less.prems[unfolded a_Var_f] have "a1 = a_Var_f x" "a2 = a_Var_f x" by (auto dest: par_leaf_var)
    ultimately show ?thesis using less.prems by blast
  next
    case (a_Fam F)
    moreover from less.prems[unfolded a_Fam] have "a1 = a_Fam F" "a2 = a_Fam F" by (auto dest: par_famD)
    ultimately show ?thesis using less.prems by blast
  qed (use source in auto)
qed


fun constraint_scope :: "f_constraint \<Rightarrow> bool" where
  "constraint_scope (Eq a b A R) = (term_scope 0 a \<and> term_scope 0 b \<and> term_scope 0 A)"

fun sort_scope :: "f_sort \<Rightarrow> bool" where
  "sort_scope (Tm A) = term_scope 0 A"
| "sort_scope (Co phi) = constraint_scope phi"

lemma cpi_scope [simp]: "term_scope 0 (a_CPi phi B) = (constraint_scope phi \<and> term_scope 0 B)"
  by (cases phi) auto

lemma cofinite_term_scope:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> term_scope 0 (open_tm_wrt_tm a (a_Var_f x))) \<Longrightarrow> term_scope 1 a"
  by (auto; metis fresh_nat)

lemma cofinite_co_scope:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> term_scope 0 (open_tm_wrt_co a (g_Var_f x))) \<Longrightarrow> term_scope 0 a"
  by (auto; metis fresh_nat)

lemma term_scope_open0:
  "term_scope 1 a \<Longrightarrow> term_scope 0 u \<Longrightarrow> term_scope 0 (open_tm_wrt_tm a u)"
  by (rule term_scope_open[where n=0 and k=0]) simp_all

lemma term_scope_co_open0:
  "term_scope 0 a \<Longrightarrow> term_scope 0 (open_tm_wrt_co a g)"
  by (simp add: term_scope_co_closed[where n=0])

lemma Wff_scope: "PropWff G phi \<Longrightarrow> constraint_scope phi"
  and Typing_scope: "Typing G a A \<Longrightarrow> term_scope 0 a \<and> term_scope 0 A"
  and Iso_scope: "Iso G D phi psi \<Longrightarrow> constraint_scope phi \<and> constraint_scope psi"
  and DefEq_scope: "DefEq G D a b A R \<Longrightarrow> term_scope 0 a \<and> term_scope 0 b \<and> term_scope 0 A"
  and Ctx_scope: "Ctx G \<Longrightarrow> \<forall>x s. binds x s G \<longrightarrow> sort_scope s"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Var G x A)
  then have "sort_scope (Tm A)" by blast
  then show ?case by simp
next
  case (E_Assn G c a b A R D)
  then have "sort_scope (Co (Eq a b A R))" by blast
  then show ?case by simp
next
  case (E_Pi L A G B rho)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_Pi by auto
next
  case (E_Abs L A G a B rho)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_Abs by auto
next
  case (E_CPi L phi G B)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_CPi by auto
next
  case (E_CAbs L phi G a B)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_CAbs by auto
next
  case (E_PiCong G D A1 A2 R' L B1 B2 rho)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_PiCong by auto
next
  case (E_AbsCong L A1 G D b1 b2 B R' rho)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_AbsCong by auto
next
  case (E_CPiCong G D a1 b1 A1 R a2 b2 A2 L A B R')
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_CPiCong by auto
next
  case (E_CAbsCong L phi1 G D a b B R)
  obtain y where "y |\<notin>| L" using fresh_nat by blast
  then show ?case using E_CAbsCong by auto
qed (auto intro: term_scope_open0 term_scope_co_open0 simp: toplevel_def split: f_constraint.splits)

lemma Wff_ctx: "PropWff G phi \<Longrightarrow> Ctx G"
  and Typing_ctx: "Typing G a A \<Longrightarrow> Ctx G"
  and Iso_ctx: "Iso G D phi psi \<Longrightarrow> Ctx G"
  and DefEq_ctx: "DefEq G D a b A R \<Longrightarrow> Ctx G"
  and Ctx_ctx: "Ctx G \<Longrightarrow> Ctx G"
  by (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
     (auto intro: E_Empty E_ConsTm[simplified] E_ConsCo[simplified])

lemma Typing_lc:
  "Typing G a A \<Longrightarrow> lc_tm a" "Typing G a A \<Longrightarrow> lc_tm A"
  using Typing_scope term_scope_lc by blast+

lemma ctx_nom_lookup:
  "binds x (Tm A) G \<Longrightarrow> binds x Nom (ctx_nom G)"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y s where p: "p = (y,s)" by (cases p) auto
  then show ?case using Cons by (cases s; auto)
qed

lemma Wff_role:
  "PropWff G phi \<Longrightarrow> (\<forall>a b A R. phi = Eq a b A R \<longrightarrow>
     roleing (ctx_nom G) a Nom \<and> roleing (ctx_nom G) b Nom \<and> roleing (ctx_nom G) A Nom)"
and Typing_role: "Typing G a A \<Longrightarrow> roleing (ctx_nom G) a Nom"
and Iso_role: "Iso G D phi psi \<Longrightarrow> True"
and DefEq_role: "DefEq G D a b A R \<Longrightarrow> True"
and Ctx_role: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Abs L A G a B rho)
  show ?case by (rule roleing.role_a_Abs[where L=L]) (use E_Abs in auto)
next
  case (E_Pi L A G B rho)
  show ?case by (rule roleing.role_a_Pi[where L=L]) (use E_Pi in auto)
next
  case (E_CAbs L phi G a B)
  show ?case by (rule roleing.role_a_CAbs[where L=L]) (use E_CAbs in auto)
next
  case (E_CPi L phi G B)
  obtain a b A R where phi: "phi = Eq a b A R" by (cases phi) auto
  show ?case unfolding phi
    by (rule roleing.role_a_CPi[where L=L])
       (use E_CPi phi in \<open>auto intro: roleing_widen SubRole.NomBot\<close>)
qed (auto simp: param_def intro: role_leaves roleing.intros ctx_nom_lookup SubRole.NomBot)


definition context_extension :: "f_ctx \<Rightarrow> f_ctx \<Rightarrow> bool" where
  "context_extension G V \<longleftrightarrow> set G \<subseteq> set V \<and> Ctx V"

lemma extension_domain: "context_extension G V \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom V"
  by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)

lemmas ctx_cons_tm = E_ConsTm[simplified]
lemmas ctx_cons_co = E_ConsCo[simplified]

lemma extension_term:
  "context_extension G V \<Longrightarrow> Typing V A a_Star \<Longrightarrow> x |\<notin>| ctx_dom V \<Longrightarrow>
   context_extension ([(x,Tm A)]@G) ([(x,Tm A)]@V)"
  by (auto simp: context_extension_def intro: ctx_cons_tm)

lemma extension_co:
  "context_extension G V \<Longrightarrow> PropWff V phi \<Longrightarrow> x |\<notin>| ctx_dom V \<Longrightarrow>
   context_extension ([(x,Co phi)]@G) ([(x,Co phi)]@V)"
  by (auto simp: context_extension_def intro: ctx_cons_co)

lemma extension_under_term:
  assumes "context_extension G V" "Typing V A a_Star"
    "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>V'. context_extension ([(x,Tm A)]@G) V' \<longrightarrow> P x V')"
  shows "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> P x ([(x,Tm A)]@V)"
proof (intro allI impI)
  fix x assume x: "x |\<notin>| L |\<union>| ctx_dom V"
  then have fresh: "x |\<notin>| ctx_dom V" by simp
  from extension_term[OF assms(1,2) fresh] x assms(3) show "P x ([(x,Tm A)]@V)" by blast
qed

lemma extension_under_co:
  assumes "context_extension G V" "PropWff V phi"
    "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>V'. context_extension ([(x,Co phi)]@G) V' \<longrightarrow> P x V')"
  shows "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> P x ([(x,Co phi)]@V)"
proof (intro allI impI)
  fix x assume x: "x |\<notin>| L |\<union>| ctx_dom V"
  then have fresh: "x |\<notin>| ctx_dom V" by simp
  from extension_co[OF assms(1,2) fresh] x assms(3) show "P x ([(x,Co phi)]@V)" by blast
qed

lemma extension_defeq_full:
  assumes ext: "context_extension G V"
    and h: "\<forall>V E. context_extension G V \<longrightarrow> ctx_dom G |\<subseteq>| E \<longrightarrow> DefEq V E a b A R"
  shows "DefEq V (ctx_dom V) a b A R"
  using h ext extension_domain[OF ext] by blast

lemma Wff_weak: "PropWff G phi \<Longrightarrow> \<forall>V. context_extension G V \<longrightarrow> PropWff V phi"
and Typing_weak: "Typing G a A \<Longrightarrow> \<forall>V. context_extension G V \<longrightarrow> Typing V a A"
and Iso_weak: "Iso G D phi psi \<Longrightarrow> \<forall>V E. context_extension G V \<longrightarrow> D |\<subseteq>| E \<longrightarrow> Iso V E phi psi"
and DefEq_weak: "DefEq G D a b A R \<Longrightarrow> \<forall>V E. context_extension G V \<longrightarrow> D |\<subseteq>| E \<longrightarrow> DefEq V E a b A R"
and Ctx_weak: "Ctx G \<Longrightarrow> \<forall>V. context_extension G V \<longrightarrow> Ctx V"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have A: "Typing V A a_Star" using E_Pi ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> Typing ([(x,Tm A)]@V) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
      by (rule extension_under_term[OF ext A]) (use E_Pi  in auto)
    show "Typing V (a_Pi rho A B) a_Star"
      using E_Pi ext A  by (intro PropWff_Typing_Iso_DefEq_Ctx.E_Pi[OF body A]; auto)
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have A: "Typing V A a_Star" using E_Abs ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> Typing ([(x,Tm A)]@V) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      by (rule extension_under_term[OF ext A]) (use E_Abs  in auto)
    show "Typing V (a_UAbs rho a) (a_Pi rho A B)"
      using E_Abs ext A  by (intro PropWff_Typing_Iso_DefEq_Ctx.E_Abs[OF body A]; auto)
  qed
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have A: "PropWff V phi" using E_CPi ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> Typing ([(x,Co phi)]@V) (open_tm_wrt_co B (g_Var_f x)) a_Star"
      by (rule extension_under_co[OF ext A]) (use E_CPi  in auto)
    show "Typing V (a_CPi phi B) a_Star"
      using E_CPi ext A  by (intro PropWff_Typing_Iso_DefEq_Ctx.E_CPi[OF body A]; auto)
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have A: "PropWff V phi" using E_CAbs ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> Typing ([(x,Co phi)]@V) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
      by (rule extension_under_co[OF ext A]) (use E_CAbs  in auto)
    show "Typing V (a_UCAbs a) (a_CPi phi B)"
      using E_CAbs ext A  by (intro PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[OF body A]; auto)
  qed
next
  case (E_PiCong G D A1 A2 R' L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have A: "Typing V A1 a_Star" using E_PiCong ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> DefEq ([(x,Tm A1)]@V) E (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star R'"
      by (rule extension_under_term[OF ext A]) (use E_PiCong inc in auto)
    show "DefEq V E (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star R'"
      using E_PiCong ext A inc by (intro PropWff_Typing_Iso_DefEq_Ctx.E_PiCong[OF _ body A]; auto)
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B R' rho)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have A: "Typing V A1 a_Star" using E_AbsCong ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> DefEq ([(x,Tm A1)]@V) E (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R'"
      by (rule extension_under_term[OF ext A]) (use E_AbsCong inc in auto)
    show "DefEq V E (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B) R'"
      using E_AbsCong ext A inc by (intro PropWff_Typing_Iso_DefEq_Ctx.E_AbsCong[OF body A]; auto)
  qed
next
  case (E_CPiCong G D a1 b1 A1 R a2 b2 A2 L A B R')
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have A: "PropWff V (Eq a1 b1 A1 R)" using E_CPiCong ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> DefEq ([(x,Co (Eq a1 b1 A1 R))]@V) E (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) a_Star R'"
      by (rule extension_under_co[OF ext A]) (use E_CPiCong inc in auto)
    show "DefEq V E (a_CPi (Eq a1 b1 A1 R) A) (a_CPi (Eq a2 b2 A2 R) B) a_Star R'"
      using E_CPiCong ext A inc by (intro PropWff_Typing_Iso_DefEq_Ctx.E_CPiCong[OF _ body A]; auto)
  qed
next
  case (E_CAbsCong L phi1 G D a b B R)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have A: "PropWff V phi1" using E_CAbsCong ext by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom V \<longrightarrow> DefEq ([(x,Co phi1)]@V) E (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) R"
      by (rule extension_under_co[OF ext A]) (use E_CAbsCong inc in auto)
    show "DefEq V E (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B) R"
      using E_CAbsCong ext A inc by (intro PropWff_Typing_Iso_DefEq_Ctx.E_CAbsCong[OF body A]; auto)
  qed
next
  case E_Wff
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Wff)
    using E_Wff by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Star
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Star)
    using E_Star by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Var
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Var)
    using E_Var by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_App
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_App)
    using E_App by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_TApp
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_TApp)
    using E_TApp by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_IApp
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_IApp)
    using E_IApp by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have e1: "DefEq V (ctx_dom V) A B a_Star Rep"
      by (rule E_Conv.IH(2)[rule_format, OF ext extension_domain[OF ext]])
    show "Typing V a B"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF _ e1])
      using E_Conv ext  by auto
  qed
next
  case (E_CApp G a1 a b A R B1)
  show ?case
  proof (intro allI impI)
    fix V assume ext: "context_extension G V"
    have e1: "DefEq V (ctx_dom V) a b A R"
      by (rule E_CApp.IH(2)[rule_format, OF ext extension_domain[OF ext]])
    show "Typing V (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv)"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF _ e1])
      using E_CApp ext  by auto
  qed
next
  case E_Const
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Const)
    using E_Const by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Fam
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Fam)
    using E_Fam by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Case
  then show ?case by simp
next
  case E_PropCong
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_PropCong)
    using E_PropCong by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_IsoConv
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_IsoConv)
    using E_IsoConv by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_CPiFst
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiFst)
    using E_CPiFst by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Assn
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Assn)
    using E_Assn by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Refl
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Refl)
    using E_Refl by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Sym
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sym)
    using E_Sym by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Trans
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Trans)
    using E_Trans by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Sub
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sub)
    using E_Sub by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_Beta
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Beta)
    using E_Beta by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_AppCong
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_AppCong)
    using E_AppCong by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_TAppCong
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_TAppCong)
    using E_TAppCong by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_IAppCong
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_IAppCong)
    using E_IAppCong by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_PiFst
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiFst)
    using E_PiFst by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_PiSnd
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd)
    using E_PiSnd by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case (E_CAppCong G D a1 b1 a b A R B R')
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) a b A R"
      by (rule E_CAppCong.IH(2)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv) R'"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAppCong[OF _ e1])
      using E_CAppCong ext inc by auto
  qed
next
  case (E_CPiSnd G D a1 a2 A R B1 a1' a2' A' R' B2 R0)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) a1 a2 A R"
      by (rule E_CPiSnd.IH(2)[rule_format, OF ext extension_domain[OF ext]])
    have e2: "DefEq V (ctx_dom V) a1' a2' A' R'"
      by (rule E_CPiSnd.IH(3)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star R0"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiSnd[OF _ e1 e2])
      using E_CPiSnd ext inc by auto
  qed
next
  case E_Cast
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Cast)
    using E_Cast by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case (E_EqConv G D a b A R B)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) A B a_Star Rep"
      by (rule E_EqConv.IH(2)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E a b B R"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_EqConv[OF _ e1])
      using E_EqConv ext inc by auto
  qed
next
  case E_IsoSnd
  show ?case
    apply (intro allI impI)
    apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_IsoSnd)
    using E_IsoSnd by (auto simp: context_extension_def fsubset_iff fset_of_list.rep_eq fimage.rep_eq)
next
  case E_PatCong
  then show ?case by simp
next
  case (E_LeftRel R' a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep"
      by (rule E_LeftRel.IH(6)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E a a' (a_Pi Rel A B) R'"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftRel[OF _ _ _ _ _ _ _ e1])
      using E_LeftRel ext inc by auto
  qed
next
  case (E_LeftIrrel R' a F a' G A B b b' D)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep"
      by (rule E_LeftIrrel.IH(6)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E a a' (a_Pi Irrel A B) R'"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftIrrel[OF _ _ _ _ _ _ _ e1])
      using E_LeftIrrel ext inc by auto
  qed
next
  case (E_Right R2 a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm B b) (open_tm_wrt_tm B b') a_Star Rep"
      by (rule E_Right.IH(6)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E b b' A (param R1 R2)"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_Right[OF _ _ _ _ _ _ _ e1])
      using E_Right ext inc by auto
  qed
next
  case (E_CLeft R' a F a' G a1 a2 A R1 B D)
  show ?case
  proof (intro allI impI)
    fix V E assume ext: "context_extension G V" and inc: "D |\<subseteq>| E"
    have e1: "DefEq V (ctx_dom V) a1 a2 A (param R1 R')"
      by (rule E_CLeft.IH(3)[rule_format, OF ext extension_domain[OF ext]])
    show "DefEq V E a a' (a_CPi (Eq a1 a2 A R1) B) R'"
      apply (rule PropWff_Typing_Iso_DefEq_Ctx.E_CLeft[OF _ _ _ _ e1])
      using E_CLeft ext inc by auto
  qed
qed (auto simp: context_extension_def)

lemma extend_Typing:
  "Typing G a A \<Longrightarrow> set G \<subseteq> set V \<Longrightarrow> Ctx V \<Longrightarrow> Typing V a A"
  by (auto simp: context_extension_def intro: Typing_weak[rule_format])

lemma extend_DefEq:
  "DefEq G D a b A R \<Longrightarrow> set G \<subseteq> set V \<Longrightarrow> Ctx V \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> DefEq V E a b A R"
  by (auto simp: context_extension_def intro: DefEq_weak[rule_format])

lemma DefEq_more:
  "DefEq G D a b A R \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> DefEq G E a b A R"
  using DefEq_ctx by (blast intro: extend_DefEq)


lemma fv_open_upper:
  assumes "term_scope (Suc k) a"
  shows "fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) |\<subseteq>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm u"
  using assms
proof (induction a arbitrary: k rule: tm_structural_induct)
  case (a_CPi a b A R B)
  then have sc: "term_scope (Suc k) a" "term_scope (Suc k) b" "term_scope (Suc k) A" "term_scope (Suc k) B" by simp_all
  from a_CPi.IH(1)[OF sc(1)] a_CPi.IH(2)[OF sc(2)] a_CPi.IH(3)[OF sc(3)] a_CPi.IH(4)[OF sc(4)]
  show ?case by (auto simp: fsubset_iff)
next
  case (a_Pattern R a F As b c)
  then have sc: "term_scope (Suc k) a" "term_scope (Suc k) b" "term_scope (Suc k) c" by simp_all
  from a_Pattern.IH(1)[OF sc(1)] a_Pattern.IH(2)[OF sc(2)] a_Pattern.IH(3)[OF sc(3)]
  show ?case by (auto simp: fsubset_iff)
qed (auto simp: fsubset_iff split: if_splits)

lemma fv_subst_upper:
  assumes "term_scope k a"
  shows "fv_tm_tm_tm (tm_subst_tm_tm u x a) |\<subseteq>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm u"
  using assms
proof (induction a arbitrary: k rule: tm_structural_induct)
  case (a_CPi a b A R B)
  then have sc: "term_scope k a" "term_scope k b" "term_scope k A" "term_scope k B" by simp_all
  from a_CPi.IH(1)[OF sc(1)] a_CPi.IH(2)[OF sc(2)] a_CPi.IH(3)[OF sc(3)] a_CPi.IH(4)[OF sc(4)]
  show ?case by (auto simp: fsubset_iff)
next
  case (a_Pattern R a F As b c)
  then have sc: "term_scope k a" "term_scope k b" "term_scope k c" by simp_all
  from a_Pattern.IH(1)[OF sc(1)] a_Pattern.IH(2)[OF sc(2)] a_Pattern.IH(3)[OF sc(3)]
  show ?case by (auto simp: fsubset_iff)
qed (auto simp: fsubset_iff split: if_splits)

lemma fv_open0:
  "term_scope 1 a \<Longrightarrow> fv_tm_tm_tm (open_tm_wrt_tm a u) |\<subseteq>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm u"
  by (rule fv_open_upper[where k=0]) simp_all

lemma fv_open0_lower:
  "term_scope 1 a \<Longrightarrow> fv_tm_tm_tm a |\<subseteq>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f y))"
  by (rule term_fv_open[where k=0]) simp_all

lemma fv_under_binder:
  assumes "term_scope 1 a" "term_scope 1 b"
    "\<forall>y. y |\<notin>| L \<longrightarrow>
      fv_tm_tm_tm (open_tm_wrt_tm b (a_Var_f y)) |\<subseteq>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f y))"
  shows "fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
proof (rule fsubsetI)
  fix x assume x: "x |\<in>| fv_tm_tm_tm b"
  obtain y where y: "y |\<notin>| L |\<union>| {|x|}" using fresh_nat by blast
  have "x |\<in>| fv_tm_tm_tm (open_tm_wrt_tm b (a_Var_f y))"
    using x fv_open0_lower[OF assms(2), of y] by (auto simp: fsubset_iff)
  then have "x |\<in>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f y))"
    using assms(3) y by (auto simp: fsubset_iff)
  then show "x |\<in>| fv_tm_tm_tm a"
    using y fv_open0[OF assms(1), of "a_Var_f y"] by (auto simp: fsubset_iff)
qed

lemma par_fv: "Par W a b R \<Longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case (Par_Beta W a rho a' R b b')
  have sc: "term_scope 1 a'" using par_scope[OF Par_Beta.hyps(1)] by simp
  with Par_Beta show ?case using fv_open0[OF sc, of b'] by (auto simp: fsubset_iff)
next
  case (Par_CBeta W a a' R)
  then show ?case using par_scope[OF Par_CBeta.hyps(1)]
    by (auto simp: term_scope_co_closed[where n=0])
next
  case (Par_Abs L W a a' R rho)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  with Par_Abs have d: "Par ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R" by auto
  have sc: "term_scope 1 a" "term_scope 1 a'" using par_scope[OF d] by simp_all
  show ?case using fv_under_binder[OF sc, of L] Par_Abs by auto
next
  case (Par_Pi W A A' R L B B' rho)
  obtain x where "x |\<notin>| L" using fresh_nat by blast
  with Par_Pi have d: "Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R" by auto
  have sc: "term_scope 1 B" "term_scope 1 B'" using par_scope[OF d] by simp_all
  show ?case using fv_under_binder[OF sc, of L] Par_Pi by (auto simp: fsubset_iff)
next
  case (Par_CAbs L W a a' R)
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  with Par_CAbs have d: "Par W (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co a' (g_Var_f x)) R" by auto
  have sc: "term_scope 0 a" "term_scope 0 a'" using par_scope[OF d] by simp_all
  from x sc Par_CAbs show ?case by (auto simp: term_scope_co_closed[where n=0])
next
  case (Par_CPi W A A' a a' R1 b b' L B B' R)
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  with Par_CPi have d: "Par W (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co B' (g_Var_f x)) R" by auto
  have sc: "term_scope 0 B" "term_scope 0 B'" using par_scope[OF d] by simp_all
  from x sc Par_CPi show ?case by (auto simp: term_scope_co_closed[where n=0] fsubset_iff)
next
  case Par_AxiomApp
  then show ?case by (auto elim!: par_axiomD simp: fsubset_iff)
next
  case Par_AxiomCApp
  show ?case by (rule FalseE[OF par_axiom_capp_impossible[OF Par_AxiomCApp.hyps(1,4,5)]])
qed (auto simp: signature_ax FixPat_def fsubset_iff)

lemma roleing_app_parts:
  "roleing W (a_App a nu b) R \<Longrightarrow> roleing W a R \<and> roleing W b (app_role nu R)"
  by (erule roleing_any_appE; simp)

lemma beta_to_par: "Beta a b R \<Longrightarrow> \<forall>W. roleing W a R \<longrightarrow> Par W a b R"
and step_to_par: "reduction_in_one a b R \<Longrightarrow> \<forall>W. roleing W a R \<longrightarrow> Par W a b R"
and red_to_par_true: "reduction a b R \<Longrightarrow> True"
proof (induction rule: Beta_reduction_in_one_reduction.inducts)
  case (E_AbsTerm L a a' R)
  show ?case
  proof (intro allI impI)
    fix W assume W: "roleing W (a_UAbs Irrel a) R"
    from roleing_absD[OF W] obtain K where K: "\<forall>x. x |\<notin>| K \<longrightarrow>
      roleing ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) R" by auto
    show "Par W (a_UAbs Irrel a) (a_UAbs Irrel a') R"
      by (rule par_abs_intro[where L="L |\<union>| K"]) (use K E_AbsTerm in auto)
  qed
next
  case (Beta_Axiom F p b A R1 Rs p1 b1 a D' b' R)
  from beta_axiomD[OF Beta_Axiom.hyps(1-3)] obtain q k where sh:
    "a = fix_call q k" "b' = fix_unfold k" "lc_tm q" "lc_tm k" by blast
  show ?case unfolding sh(1,2)
  proof (intro allI impI)
    fix W assume W: "roleing W (fix_call q k) R"
    then have "roleing W q Nom" "roleing W k Nom"
      by (auto dest!: roleing_app_parts)+
    from par_refl_intro[OF this(1)] par_refl_intro[OF this(2)] sh(3,4)
    show "Par W (fix_call q k) (fix_unfold k) R" by (blast intro: par_fixI)
  qed
next
  case (Beta_AppAbs b R rho v)
  show ?case
  proof (intro allI impI)
    fix W assume role: "roleing W (a_App (a_UAbs rho v) (Rho rho) b) R"
    from roleing_app_parts[OF role] have a: "roleing W (a_UAbs rho v) R" and b: "roleing W b Nom" by auto
    show "Par W (a_App (a_UAbs rho v) (Rho rho) b) (open_tm_wrt_tm v b) R"
      by (rule Par_Beta[OF Par_Refl[OF a] Par_Refl[OF b]])
  qed
qed (auto dest!: roleing_app_parts elim!: roleing_cappE roleing_patternE
          intro: Par_MultiPar_joins.intros no_appspath
          simp: param_def)

lemma beta_shape:
  assumes "Beta a b R"
  shows "(\<exists>rho d u. a = a_App (a_UAbs rho d) (Rho rho) u \<and> b = open_tm_wrt_tm d u)
       \<or> (\<exists>d. a = a_CApp (a_UCAbs d) g_Triv \<and> b = open_tm_wrt_co d g_Triv)
       \<or> (\<exists>q k. a = fix_call q k \<and> b = fix_unfold k)
       \<or> (\<exists>t F As l r. a = a_Pattern Nom t F As l r \<and> b = r)"
  using assms by (cases; auto dest!: beta_axiomD)

lemma reduction_fv:
  "reduction_in_one a b R \<Longrightarrow> Typing G a A \<Longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  by (meson step_to_par par_fv Typing_role roleing_widen SubRole.NomBot)

lemma lc_substitution:
  "term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow> lc_tm (tm_subst_tm_tm u x a)"
  by (meson term_scope_lc term_scope_subst)

lemma rhocheck_subst:
  "RhoCheck rho y a \<Longrightarrow> term_scope 0 a \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow>
   RhoCheck rho y (tm_subst_tm_tm u x a)"
  apply (erule RhoCheck.cases)
  subgoal by (auto intro: RhoCheck.Rho_Rel)
  subgoal by (auto intro: RhoCheck.Rho_IrrRel dest: fv_subst_upper[THEN fsubsetD])
  done

lemma rolepath_subst:
  "RolePath a Rs \<Longrightarrow> term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   RolePath (tm_subst_tm_tm u x a) Rs"
  by (induction rule: RolePath.induct) (auto intro: RolePath.intros lc_substitution)

lemma Beta_subst:
  "Beta a b R \<Longrightarrow> term_scope 0 a \<Longrightarrow> term_scope 0 u \<Longrightarrow>
   Beta (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) R"
proof (induction rule: Beta_reduction_in_one_reduction.inducts(1))
  case (Beta_AppAbs b R rho v)
  then have sc: "term_scope 1 v" "term_scope 0 b" "term_scope 0 u" by auto
  have V: "Value R (tm_subst_tm_tm u x (a_UAbs rho v))"
    by (rule value_subst) (use Beta_AppAbs sc in auto)
  have "Beta (a_App (a_UAbs rho (tm_subst_tm_tm u x v)) (Rho rho) (tm_subst_tm_tm u x b))
             (open_tm_wrt_tm (tm_subst_tm_tm u x v) (tm_subst_tm_tm u x b)) R"
    by (rule Beta_reduction_in_one_reduction.Beta_AppAbs[OF lc_substitution[OF sc(2,3), of x] V[simplified]])
  then show ?case using sc by (simp add: term_subst_open)
next
  case (Beta_CAppCAbs a' R)
  then show ?case
    using Beta_reduction_in_one_reduction.Beta_CAppCAbs[of "tm_subst_tm_tm u x a'" R]
      lc_substitution[of "a_UCAbs a'" u x]
    by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
next
  case Beta_Axiom
  then show ?case by (auto dest!: beta_axiomD intro!: beta_fix lc_substitution)
next
  case Beta_PatternFalse
  then show ?case by (auto intro!: Beta_reduction_in_one_reduction.Beta_PatternFalse
                             intro: lc_substitution value_subst)
qed auto


definition typing_morphism where
  "typing_morphism x u G V \<longleftrightarrow>
     Ctx V \<and> term_scope 0 u \<and>
     (\<forall>y A. binds y (Tm A) G \<longrightarrow>
       Typing V (tm_subst_tm_tm u x (a_Var_f y)) (tm_subst_tm_tm u x A)) \<and>
     (\<forall>c a b A R. binds c (Co (Eq a b A R)) G \<longrightarrow>
       DefEq V (ctx_dom V) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R)"

definition evidence_morphism where
  "evidence_morphism x u G D V E \<longleftrightarrow>
     (\<forall>c a b A R. binds c (Co (Eq a b A R)) G \<longrightarrow> c |\<in>| D \<longrightarrow>
       DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R)"

lemma morphism_full:
  "typing_morphism x u G V \<Longrightarrow> evidence_morphism x u G (ctx_dom G) V (ctx_dom V)"
  by (auto simp: typing_morphism_def evidence_morphism_def)

lemma morphism_scope: "typing_morphism x u G V \<Longrightarrow> term_scope 0 u"
  by (auto simp: typing_morphism_def)

lemma morphism_ctx: "typing_morphism x u G V \<Longrightarrow> Ctx V"
  by (auto simp: typing_morphism_def)

lemma typing_morphism_weaken:
  assumes "typing_morphism x u G V" "context_extension V V'"
  shows "typing_morphism x u G V'"
proof -
  have ctx: "Ctx V'" using assms(2) unfolding context_extension_def by simp
  have tm: "\<And>y A. binds y (Tm A) G \<Longrightarrow>
    Typing V' (tm_subst_tm_tm u x (a_Var_f y)) (tm_subst_tm_tm u x A)"
    using assms(1) Typing_weak[rule_format, OF _ assms(2)] by (auto simp: typing_morphism_def)
  have co: "\<And>c a b A R. binds c (Co (Eq a b A R)) G \<Longrightarrow>
    DefEq V' (ctx_dom V') (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R"
    using assms(1) DefEq_weak[rule_format, OF _ assms(2) extension_domain[OF assms(2)]]
    by (auto simp: typing_morphism_def)
  show ?thesis using tm co ctx morphism_scope[OF assms(1)] by (auto simp: typing_morphism_def)
qed

lemma typing_morphism_cons_tm:
  assumes mor: "typing_morphism x u G V"
      and wf: "Typing V (tm_subst_tm_tm u x A) a_Star"
      and fresh: "y |\<notin>| ctx_dom V" "y \<noteq> x"
  shows "typing_morphism x u ([(y,Tm A)]@G) ([(y,Tm (tm_subst_tm_tm u x A))]@V)"
proof -
  let ?V = "[(y,Tm (tm_subst_tm_tm u x A))]@V"
  have ctx: "Ctx ?V" by (rule E_ConsTm[OF morphism_ctx[OF mor] wf fresh(1)])
  have ex: "context_extension V ?V" using ctx by (auto simp: context_extension_def)
  have "typing_morphism x u G ?V" by (rule typing_morphism_weaken[OF mor ex])
  moreover have "Typing ?V (a_Var_f y) (tm_subst_tm_tm u x A)"
    using ctx by (auto intro: E_Var)
  ultimately show ?thesis using fresh by (auto simp: typing_morphism_def)
qed

lemma typing_morphism_cons_co:
  assumes mor: "typing_morphism x u G V"
      and wf: "PropWff V (tm_subst_tm_constraint u x phi)"
      and fresh: "y |\<notin>| ctx_dom V"
  shows "typing_morphism x u ([(y,Co phi)]@G) ([(y,Co (tm_subst_tm_constraint u x phi))]@V)"
proof -
  let ?V = "[(y,Co (tm_subst_tm_constraint u x phi))]@V"
  have ctx: "Ctx ?V" by (rule E_ConsCo[OF morphism_ctx[OF mor] wf fresh])
  have ex: "context_extension V ?V" using ctx by (auto simp: context_extension_def)
  have "typing_morphism x u G ?V" by (rule typing_morphism_weaken[OF mor ex])
  moreover have n: "y |\<in>| ctx_dom ?V" by simp
  ultimately show ?thesis using ctx n by (cases phi) (auto simp: typing_morphism_def intro: E_Assn)
qed

lemma evidence_morphism_cons_tm:
  assumes mor: "evidence_morphism x u G D V E" "Ctx ([(y,Tm (tm_subst_tm_tm u x A))]@V)"
  shows "evidence_morphism x u ([(y,Tm A)]@G) D ([(y,Tm (tm_subst_tm_tm u x A))]@V) E"
proof -
  have ex: "context_extension V ([(y,Tm (tm_subst_tm_tm u x A))]@V)" using mor(2)
    by (auto simp: context_extension_def)
  from DefEq_weak[rule_format, OF _ ex] mor(1) show ?thesis by (auto simp: evidence_morphism_def; blast)
qed

lemma evidence_morphism_cons_co:
  assumes mor: "evidence_morphism x u G D V E" "Ctx ([(y,Co (tm_subst_tm_constraint u x phi))]@V)"
      and fresh: "y |\<notin>| D"
  shows "evidence_morphism x u ([(y,Co phi)]@G) D ([(y,Co (tm_subst_tm_constraint u x phi))]@V) E"
proof -
  have ex: "context_extension V ([(y,Co (tm_subst_tm_constraint u x phi))]@V)" using mor(2)
    by (auto simp: context_extension_def)
  from DefEq_weak[rule_format, OF _ ex] mor(1) fresh show ?thesis by (auto simp: evidence_morphism_def; blast)
qed

lemma mapped_variable:
  "typing_morphism x u G V \<Longrightarrow> binds y (Tm A) G \<Longrightarrow>
    Typing V (tm_subst_tm_tm u x (a_Var_f y)) (tm_subst_tm_tm u x A)"
  by (auto simp: typing_morphism_def)

lemma mapped_assumption:
  "evidence_morphism x u G D V E \<Longrightarrow> binds c (Co (Eq a b A R)) G \<Longrightarrow> c |\<in>| D \<Longrightarrow>
    DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R"
  by (auto simp: evidence_morphism_def)

lemma Wff_map:
  "PropWff G phi \<Longrightarrow> \<forall>V. typing_morphism x u G V \<longrightarrow> PropWff V (tm_subst_tm_constraint u x phi)"
and Typing_map:
  "Typing G a A \<Longrightarrow> \<forall>V. typing_morphism x u G V \<longrightarrow>
    Typing V (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x A)"
and Iso_map:
  "Iso G D phi psi \<Longrightarrow> \<forall>V E. typing_morphism x u G V \<longrightarrow> evidence_morphism x u G D V E \<longrightarrow>
    Iso V E (tm_subst_tm_constraint u x phi) (tm_subst_tm_constraint u x psi)"
and DefEq_map:
  "DefEq G D a b A R \<Longrightarrow> \<forall>V E. typing_morphism x u G V \<longrightarrow> evidence_morphism x u G D V E \<longrightarrow>
    DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x A) R"
and Ctx_map:
  "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Pi L A G B rho)
  have sc: "term_scope 1 B"
    using E_Pi Typing_scope fresh_nat by (metis term_scope.simps cofinite_term_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have dom: "Typing V (tm_subst_tm_tm u x A) a_Star"
      using E_Pi.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} \<longrightarrow>
      Typing ([(y,(Tm (tm_subst_tm_tm u x A)))]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y)) a_Star"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|}"

      have mc: "typing_morphism x u ([(y,Tm A)]@G)
                     ([(y,(Tm (tm_subst_tm_tm u x A)))]@V)"
        by (rule typing_morphism_cons_tm[OF m dom]; use y in \<open>auto\<close>)
      show "Typing ([(y,(Tm (tm_subst_tm_tm u x A)))]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y)) a_Star"
        using E_Pi.IH(1) mc y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    show "Typing V (a_Pi rho (tm_subst_tm_tm u x A) (tm_subst_tm_tm u x B)) a_Star"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Pi[OF body dom]; use E_Pi.IH m in \<open>auto\<close>)
  qed
next
  case (E_Abs L A G a B rho)
  have sc: "term_scope 1 a" "term_scope 1 B"
    using E_Abs Typing_scope fresh_nat by (metis term_scope.simps cofinite_term_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have dom: "Typing V (tm_subst_tm_tm u x A) a_Star"
      using E_Abs.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u \<longrightarrow>
      Typing ([(y,(Tm (tm_subst_tm_tm u x A)))]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u"

      have mc: "typing_morphism x u ([(y,Tm A)]@G)
                     ([(y,(Tm (tm_subst_tm_tm u x A)))]@V)"
        by (rule typing_morphism_cons_tm[OF m dom]; use y in \<open>auto\<close>)
      show "Typing ([(y,(Tm (tm_subst_tm_tm u x A)))]@V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))"
        using E_Abs.IH(1) mc y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    have ck0: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u \<longrightarrow> RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u"
      with E_Abs have h: "RhoCheck rho y (open_tm_wrt_tm a (a_Var_f y))" by simp
      have "RhoCheck rho y (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y)))"
        by (rule rhocheck_subst[OF h]; use y sc in \<open>auto\<close>)
      then show "RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))" using y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    show "Typing V (a_UAbs rho (tm_subst_tm_tm u x a)) (a_Pi rho (tm_subst_tm_tm u x A) (tm_subst_tm_tm u x B))"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[OF body dom ck0])
  qed
next
  case (E_CPi L phi G B)
  have sc: "term_scope 0 B"
    using E_CPi Typing_scope fresh_nat by (metis term_scope.simps cofinite_co_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have dom: "PropWff V (tm_subst_tm_constraint u x phi)"
      using E_CPi.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V \<longrightarrow>
      Typing ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) a_Star"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V"

      have mc: "typing_morphism x u ([(y,Co phi)]@G)
                     ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V)"
        by (rule typing_morphism_cons_co[OF m dom]; use y in \<open>auto\<close>)
      show "Typing ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) a_Star"
        using E_CPi.IH(1) mc y sc morphism_scope[OF m] by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
    qed
    show "Typing V (a_CPi (tm_subst_tm_constraint u x phi) (tm_subst_tm_tm u x B)) a_Star"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPi[OF body dom]; use E_CPi.IH m in \<open>auto\<close>)
  qed
next
  case (E_CAbs L phi G a B)
  have sc: "term_scope 0 a" "term_scope 0 B"
    using E_CAbs Typing_scope fresh_nat by (metis term_scope.simps cofinite_co_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have dom: "PropWff V (tm_subst_tm_constraint u x phi)"
      using E_CAbs.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V \<longrightarrow>
      Typing ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V) (open_tm_wrt_co (tm_subst_tm_tm u x a) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V"

      have mc: "typing_morphism x u ([(y,Co phi)]@G)
                     ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V)"
        by (rule typing_morphism_cons_co[OF m dom]; use y in \<open>auto\<close>)
      show "Typing ([(y,(Co (tm_subst_tm_constraint u x phi)))]@V) (open_tm_wrt_co (tm_subst_tm_tm u x a) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y))"
        using E_CAbs.IH(1) mc y sc morphism_scope[OF m] by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
    qed
    show "Typing V (a_UCAbs (tm_subst_tm_tm u x a)) (a_CPi (tm_subst_tm_constraint u x phi) (tm_subst_tm_tm u x B))"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[OF body dom]; use E_CAbs.IH m in \<open>auto\<close>)
  qed
next
  case (E_PiCong G D A1 A2 R' L B1 B2 rho)
  have sc: "term_scope 1 B1" "term_scope 1 B2"
    using E_PiCong DefEq_scope fresh_nat by (metis term_scope.simps cofinite_term_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have dom: "Typing V (tm_subst_tm_tm u x A1) a_Star"
      using E_PiCong.IH(3)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} \<longrightarrow>
      DefEq ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E (open_tm_wrt_tm (tm_subst_tm_tm u x B1) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B2) (a_Var_f y)) a_Star R'"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|}"

      have mc: "typing_morphism x u ([(y,Tm A1)]@G)
                     ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V)"
        by (rule typing_morphism_cons_tm[OF m dom]; use y in \<open>auto\<close>)
      have ec: "evidence_morphism x u ([(y,Tm A1)]@G) D ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E"
        by (rule evidence_morphism_cons_tm[OF e morphism_ctx[OF mc]]; use y in \<open>auto\<close>)
      show "DefEq ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E (open_tm_wrt_tm (tm_subst_tm_tm u x B1) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B2) (a_Var_f y)) a_Star R'"
        using E_PiCong.IH(2) mc ec y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    show "DefEq V E (a_Pi rho (tm_subst_tm_tm u x A1) (tm_subst_tm_tm u x B1)) (a_Pi rho (tm_subst_tm_tm u x A2) (tm_subst_tm_tm u x B2)) a_Star R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiCong[OF _ body dom]; use E_PiCong.IH m e in \<open>auto\<close>)
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B R' rho)
  have sc: "term_scope 1 b1" "term_scope 1 b2" "term_scope 1 B"
    using E_AbsCong DefEq_scope fresh_nat by (metis term_scope.simps cofinite_term_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have dom: "Typing V (tm_subst_tm_tm u x A1) a_Star"
      using E_AbsCong.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u \<longrightarrow>
      DefEq ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E (open_tm_wrt_tm (tm_subst_tm_tm u x b1) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x b2) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y)) R'"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u"

      have mc: "typing_morphism x u ([(y,Tm A1)]@G)
                     ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V)"
        by (rule typing_morphism_cons_tm[OF m dom]; use y in \<open>auto\<close>)
      have ec: "evidence_morphism x u ([(y,Tm A1)]@G) D ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E"
        by (rule evidence_morphism_cons_tm[OF e morphism_ctx[OF mc]]; use y in \<open>auto\<close>)
      show "DefEq ([(y,(Tm (tm_subst_tm_tm u x A1)))]@V) E (open_tm_wrt_tm (tm_subst_tm_tm u x b1) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x b2) (a_Var_f y)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y)) R'"
        using E_AbsCong.IH(1) mc ec y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    have ck0: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u \<longrightarrow> RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x b1) (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u"
      with E_AbsCong have h: "RhoCheck rho y (open_tm_wrt_tm b1 (a_Var_f y))" by simp
      have "RhoCheck rho y (tm_subst_tm_tm u x (open_tm_wrt_tm b1 (a_Var_f y)))"
        by (rule rhocheck_subst[OF h]; use y sc in \<open>auto\<close>)
      then show "RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x b1) (a_Var_f y))" using y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    have ck1: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u \<longrightarrow> RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x b2) (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| {|x|} |\<union>| fv_tm_tm_tm u"
      with E_AbsCong have h: "RhoCheck rho y (open_tm_wrt_tm b2 (a_Var_f y))" by simp
      have "RhoCheck rho y (tm_subst_tm_tm u x (open_tm_wrt_tm b2 (a_Var_f y)))"
        by (rule rhocheck_subst[OF h]; use y sc in \<open>auto\<close>)
      then show "RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm u x b2) (a_Var_f y))" using y sc morphism_scope[OF m] by (auto simp: term_subst_open)
    qed
    show "DefEq V E (a_UAbs rho (tm_subst_tm_tm u x b1)) (a_UAbs rho (tm_subst_tm_tm u x b2)) (a_Pi rho (tm_subst_tm_tm u x A1) (tm_subst_tm_tm u x B)) R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AbsCong[OF body dom ck0 ck1])
  qed
next
  case (E_CPiCong G D a1 b1 A1 R a2 b2 A2 L A B R')
  have sc: "term_scope 0 A" "term_scope 0 B"
    using E_CPiCong DefEq_scope fresh_nat by (metis term_scope.simps cofinite_co_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have dom: "PropWff V (tm_subst_tm_constraint u x (Eq a1 b1 A1 R))"
      using E_CPiCong.IH(3)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| D \<longrightarrow>
      DefEq ([(y,(Co (tm_subst_tm_constraint u x (Eq a1 b1 A1 R))))]@V) E (open_tm_wrt_co (tm_subst_tm_tm u x A) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) a_Star R'"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| D"

      have mc: "typing_morphism x u ([(y,Co (Eq a1 b1 A1 R))]@G)
                     ([(y,(Co (tm_subst_tm_constraint u x (Eq a1 b1 A1 R))))]@V)"
        by (rule typing_morphism_cons_co[OF m dom]; use y in \<open>auto\<close>)
      have ec: "evidence_morphism x u ([(y,Co (Eq a1 b1 A1 R))]@G) D ([(y,(Co (tm_subst_tm_constraint u x (Eq a1 b1 A1 R))))]@V) E"
        by (rule evidence_morphism_cons_co[OF e morphism_ctx[OF mc]]; use y in \<open>auto\<close>)
      show "DefEq ([(y,(Co (tm_subst_tm_constraint u x (Eq a1 b1 A1 R))))]@V) E (open_tm_wrt_co (tm_subst_tm_tm u x A) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) a_Star R'"
        using E_CPiCong.IH(2) mc ec y sc morphism_scope[OF m] by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
    qed
    show "DefEq V E (a_CPi (Eq (tm_subst_tm_tm u x a1) (tm_subst_tm_tm u x b1) (tm_subst_tm_tm u x A1) R) (tm_subst_tm_tm u x A)) (a_CPi (Eq (tm_subst_tm_tm u x a2) (tm_subst_tm_tm u x b2) (tm_subst_tm_tm u x A2) R) (tm_subst_tm_tm u x B)) a_Star R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiCong[OF _ body[unfolded tm_subst_tm_constraint.simps] dom[unfolded tm_subst_tm_constraint.simps]]; use E_CPiCong.IH m e in \<open>auto\<close>)
  qed
next
  case (E_CAbsCong L phi1 G D a b B R)
  have sc: "term_scope 0 a" "term_scope 0 b" "term_scope 0 B"
    using E_CAbsCong DefEq_scope fresh_nat by (metis term_scope.simps cofinite_co_scope)+
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have dom: "PropWff V (tm_subst_tm_constraint u x phi1)"
      using E_CAbsCong.IH(2)[rule_format, OF m] by simp
    have body: "\<forall>y. y |\<notin>| L |\<union>| ctx_dom V |\<union>| D \<longrightarrow>
      DefEq ([(y,(Co (tm_subst_tm_constraint u x phi1)))]@V) E (open_tm_wrt_co (tm_subst_tm_tm u x a) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x b) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) R"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| L |\<union>| ctx_dom V |\<union>| D"

      have mc: "typing_morphism x u ([(y,Co phi1)]@G)
                     ([(y,(Co (tm_subst_tm_constraint u x phi1)))]@V)"
        by (rule typing_morphism_cons_co[OF m dom]; use y in \<open>auto\<close>)
      have ec: "evidence_morphism x u ([(y,Co phi1)]@G) D ([(y,(Co (tm_subst_tm_constraint u x phi1)))]@V) E"
        by (rule evidence_morphism_cons_co[OF e morphism_ctx[OF mc]]; use y in \<open>auto\<close>)
      show "DefEq ([(y,(Co (tm_subst_tm_constraint u x phi1)))]@V) E (open_tm_wrt_co (tm_subst_tm_tm u x a) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x b) (g_Var_f y)) (open_tm_wrt_co (tm_subst_tm_tm u x B) (g_Var_f y)) R"
        using E_CAbsCong.IH(1) mc ec y sc morphism_scope[OF m] by (auto simp: term_scope_co_closed[where n=0] term_scope_subst)
    qed
    show "DefEq V E (a_UCAbs (tm_subst_tm_tm u x a)) (a_UCAbs (tm_subst_tm_tm u x b)) (a_CPi (tm_subst_tm_constraint u x phi1) (tm_subst_tm_tm u x B)) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbsCong[OF body dom]; use E_CAbsCong.IH m e in \<open>auto\<close>)
  qed
next
  case (E_App G f A B w)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have sc: "term_scope 1 B" "term_scope 0 w" "term_scope 0 f"
      using Typing_scope[OF E_App.hyps(1)] Typing_scope[OF E_App.hyps(2)] morphism_scope[OF m] by auto
    have t: "Typing V (a_App (tm_subst_tm_tm u x f) (Rho Rel) (tm_subst_tm_tm u x w)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x w))"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_App[OF E_App.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_App.IH(2)[rule_format, OF m]])
    from t sc morphism_scope[OF m]
    show "Typing V (a_App (tm_subst_tm_tm u x f) (Rho Rel) (tm_subst_tm_tm u x w)) (tm_subst_tm_tm u x (open_tm_wrt_tm B w))" by (simp add: term_subst_open)
  qed
next
  case (E_TApp G f A B w R Rs)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have sc: "term_scope 1 B" "term_scope 0 w" "term_scope 0 f"
      using Typing_scope[OF E_TApp.hyps(1)] Typing_scope[OF E_TApp.hyps(2)] morphism_scope[OF m] by auto
    have path: "RolePath (tm_subst_tm_tm u x f) (R#Rs)" by (rule rolepath_subst[OF E_TApp.hyps(3) sc(3) morphism_scope[OF m]])
    have t: "Typing V (a_App (tm_subst_tm_tm u x f) (Role R) (tm_subst_tm_tm u x w)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x w))"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_TApp[OF E_TApp.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_TApp.IH(2)[rule_format, OF m] path])
    from t sc morphism_scope[OF m]
    show "Typing V (a_App (tm_subst_tm_tm u x f) (Role R) (tm_subst_tm_tm u x w)) (tm_subst_tm_tm u x (open_tm_wrt_tm B w))" by (simp add: term_subst_open)
  qed
next
  case (E_IApp G f A B w)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have sc: "term_scope 1 B" "term_scope 0 w" "term_scope 0 f"
      using Typing_scope[OF E_IApp.hyps(1)] Typing_scope[OF E_IApp.hyps(2)] morphism_scope[OF m] by auto
    have t: "Typing V (a_App (tm_subst_tm_tm u x f) (Rho Irrel) a_Bullet) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x w))"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF E_IApp.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_IApp.IH(2)[rule_format, OF m]])
    from t sc morphism_scope[OF m]
    show "Typing V (a_App (tm_subst_tm_tm u x f) (Rho Irrel) a_Bullet) (tm_subst_tm_tm u x (open_tm_wrt_tm B w))" by (simp add: term_subst_open)
  qed
next
  case (E_CApp G f a b A R B)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    have s: "Typing V (a_CApp (tm_subst_tm_tm u x f) g_Triv) (open_tm_wrt_co (tm_subst_tm_tm u x B) g_Triv)"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF E_CApp.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_CApp.IH(2)[rule_format, OF m morphism_full[OF m]]])
    from s Typing_scope[OF E_CApp.hyps(1)] morphism_scope[OF m]
    show "Typing V (a_CApp (tm_subst_tm_tm u x f) g_Triv) (tm_subst_tm_tm u x (open_tm_wrt_co B g_Triv))" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix V assume m: "typing_morphism x u G V"
    show "Typing V (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x B)"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF E_Conv.IH(1)[rule_format, OF m] E_Conv.IH(2)[rule_format, OF m morphism_full[OF m], unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_Conv.IH(3)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps]])
  qed
next
  case (E_AppCong G D a1 b1 A B R' a2 b2)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have s: "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Rho Rel) (tm_subst_tm_tm u x a2)) (a_App (tm_subst_tm_tm u x b1) (Rho Rel) (tm_subst_tm_tm u x b2)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x a2)) R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AppCong[OF E_AppCong.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_AppCong.IH(2)[rule_format, OF m e]])
    from s DefEq_scope[OF E_AppCong.hyps(1)] DefEq_scope[OF E_AppCong.hyps(2)] morphism_scope[OF m]
    show "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Rho Rel) (tm_subst_tm_tm u x a2)) (a_App (tm_subst_tm_tm u x b1) (Rho Rel) (tm_subst_tm_tm u x b2)) (tm_subst_tm_tm u x (open_tm_wrt_tm B a2)) R'" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_IAppCong G D a1 b1 A B R a)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have s: "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Rho Irrel) a_Bullet) (a_App (tm_subst_tm_tm u x b1) (Rho Irrel) a_Bullet) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x a)) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IAppCong[OF E_IAppCong.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_IAppCong.IH(2)[rule_format, OF m]])
    from s Typing_scope[OF E_IAppCong.hyps(2)] DefEq_scope[OF E_IAppCong.hyps(1)] morphism_scope[OF m]
    show "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Rho Irrel) a_Bullet) (a_App (tm_subst_tm_tm u x b1) (Rho Irrel) a_Bullet) (tm_subst_tm_tm u x (open_tm_wrt_tm B a)) R" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_TAppCong G D a1 b1 A B R' a2 b2 R Rs)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have p: "RolePath (tm_subst_tm_tm u x a1) (R#Rs)" "RolePath (tm_subst_tm_tm u x b1) (R#Rs)"
      using E_TAppCong.hyps(3,4) DefEq_scope[OF E_TAppCong.hyps(1)] morphism_scope[OF m] by (auto intro: rolepath_subst)
    have t: "Typing V (a_App (tm_subst_tm_tm u x b1) (Role R) (tm_subst_tm_tm u x b2)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x a2))"
      using E_TAppCong.IH(3)[rule_format, OF m] DefEq_scope[OF E_TAppCong.hyps(1)] DefEq_scope[OF E_TAppCong.hyps(2)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    have s: "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Role R) (tm_subst_tm_tm u x a2)) (a_App (tm_subst_tm_tm u x b1) (Role R) (tm_subst_tm_tm u x b2)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x a2)) R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_TAppCong[OF E_TAppCong.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_TAppCong.IH(2)[rule_format, OF m e] p t])
    from s DefEq_scope[OF E_TAppCong.hyps(1)] DefEq_scope[OF E_TAppCong.hyps(2)] morphism_scope[OF m]
    show "DefEq V E (a_App (tm_subst_tm_tm u x a1) (Role R) (tm_subst_tm_tm u x a2)) (a_App (tm_subst_tm_tm u x b1) (Role R) (tm_subst_tm_tm u x b2)) (tm_subst_tm_tm u x (open_tm_wrt_tm B a2)) R'" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 R a1 a2)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have s: "DefEq V E (open_tm_wrt_tm (tm_subst_tm_tm u x B1) (tm_subst_tm_tm u x a1)) (open_tm_wrt_tm (tm_subst_tm_tm u x B2) (tm_subst_tm_tm u x a2)) a_Star R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF E_PiSnd.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_PiSnd.IH(2)[rule_format, OF m e]])
    from s DefEq_scope[OF E_PiSnd.hyps(1)] DefEq_scope[OF E_PiSnd.hyps(2)] morphism_scope[OF m]
    show "DefEq V E (tm_subst_tm_tm u x (open_tm_wrt_tm B1 a1)) (tm_subst_tm_tm u x (open_tm_wrt_tm B2 a2)) a_Star R" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_CAppCong G D a1 b1 a b A R B R')
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have s: "DefEq V E (a_CApp (tm_subst_tm_tm u x a1) g_Triv) (a_CApp (tm_subst_tm_tm u x b1) g_Triv) (open_tm_wrt_co (tm_subst_tm_tm u x B) g_Triv) R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAppCong[OF E_CAppCong.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_CAppCong.IH(2)[rule_format, OF m morphism_full[OF m]]])
    from s DefEq_scope[OF E_CAppCong.hyps(1)] morphism_scope[OF m]
    show "DefEq V E (a_CApp (tm_subst_tm_tm u x a1) g_Triv) (a_CApp (tm_subst_tm_tm u x b1) g_Triv) (tm_subst_tm_tm u x (open_tm_wrt_co B g_Triv)) R'" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_CPiSnd G D a1 a2 A R B1 a1' a2' A' R' B2 R0)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have s: "DefEq V E (open_tm_wrt_co (tm_subst_tm_tm u x B1) g_Triv) (open_tm_wrt_co (tm_subst_tm_tm u x B2) g_Triv) a_Star R0"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiSnd[OF E_CPiSnd.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_CPiSnd.IH(2)[rule_format, OF m morphism_full[OF m]] E_CPiSnd.IH(3)[rule_format, OF m morphism_full[OF m]]])
    from s DefEq_scope[OF E_CPiSnd.hyps(1)] morphism_scope[OF m]
    show "DefEq V E (tm_subst_tm_tm u x (open_tm_wrt_co B1 g_Triv)) (tm_subst_tm_tm u x (open_tm_wrt_co B2 g_Triv)) a_Star R0" by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
  qed
next
  case (E_EqConv G D a b A R B)
  show ?case
  proof (intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    show "DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_EqConv[OF E_EqConv.IH(1)[rule_format, OF m e] E_EqConv.IH(2)[rule_format, OF m morphism_full[OF m], unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_EqConv.IH(3)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps]])
  qed
next
  case (E_LeftRel R' a R1 b F a' b' G A B D)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have p: "CasePath R' (a_App (tm_subst_tm_tm u x a) (Role R1) (tm_subst_tm_tm u x b)) F" "CasePath R' (a_App (tm_subst_tm_tm u x a') (Role R1) (tm_subst_tm_tm u x b')) F"
      using case_path_subst[OF E_LeftRel.hyps(1) _ morphism_scope[OF m], of x]
            case_path_subst[OF E_LeftRel.hyps(2) _ morphism_scope[OF m], of x] Typing_scope[OF E_LeftRel.hyps(3)] Typing_scope[OF E_LeftRel.hyps(4)] Typing_scope[OF E_LeftRel.hyps(5)] Typing_scope[OF E_LeftRel.hyps(6)] morphism_scope[OF m] by simp_all
    have d: "DefEq V E (a_App (tm_subst_tm_tm u x a) (Role R1) (tm_subst_tm_tm u x b)) (a_App (tm_subst_tm_tm u x a') (Role R1) (tm_subst_tm_tm u x b')) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) R'"
      using E_LeftRel.IH(5)[rule_format, OF m e] Typing_scope[OF E_LeftRel.hyps(3)] Typing_scope[OF E_LeftRel.hyps(4)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b')) a_Star Rep"
      using E_LeftRel.IH(6)[rule_format, OF m morphism_full[OF m]] Typing_scope[OF E_LeftRel.hyps(3)] Typing_scope[OF E_LeftRel.hyps(4)] Typing_scope[OF E_LeftRel.hyps(6)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    show "DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x a') (a_Pi Rel (tm_subst_tm_tm u x A) (tm_subst_tm_tm u x B)) R'"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftRel[OF p E_LeftRel.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_LeftRel.IH(2)[rule_format, OF m] E_LeftRel.IH(3)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_LeftRel.IH(4)[rule_format, OF m] d e1])
  qed
next
  case (E_LeftIrrel R' a F a' G A B b b' D)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have p: "CasePath R' (a_App (tm_subst_tm_tm u x a) (Rho Irrel) a_Bullet) F" "CasePath R' (a_App (tm_subst_tm_tm u x a') (Rho Irrel) a_Bullet) F"
      using case_path_subst[OF E_LeftIrrel.hyps(1) _ morphism_scope[OF m], of x]
            case_path_subst[OF E_LeftIrrel.hyps(2) _ morphism_scope[OF m], of x] Typing_scope[OF E_LeftIrrel.hyps(3)] Typing_scope[OF E_LeftIrrel.hyps(4)] Typing_scope[OF E_LeftIrrel.hyps(5)] Typing_scope[OF E_LeftIrrel.hyps(6)] morphism_scope[OF m] by simp_all
    have d: "DefEq V E (a_App (tm_subst_tm_tm u x a) (Rho Irrel) a_Bullet) (a_App (tm_subst_tm_tm u x a') (Rho Irrel) a_Bullet) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) R'"
      using E_LeftIrrel.IH(5)[rule_format, OF m e] Typing_scope[OF E_LeftIrrel.hyps(3)] Typing_scope[OF E_LeftIrrel.hyps(4)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b')) a_Star Rep"
      using E_LeftIrrel.IH(6)[rule_format, OF m morphism_full[OF m]] Typing_scope[OF E_LeftIrrel.hyps(3)] Typing_scope[OF E_LeftIrrel.hyps(4)] Typing_scope[OF E_LeftIrrel.hyps(6)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    show "DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x a') (a_Pi Irrel (tm_subst_tm_tm u x A) (tm_subst_tm_tm u x B)) R'"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftIrrel[OF p E_LeftIrrel.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_LeftIrrel.IH(2)[rule_format, OF m] E_LeftIrrel.IH(3)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_LeftIrrel.IH(4)[rule_format, OF m] d e1])
  qed
next
  case (E_Right R2 a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have p: "CasePath R2 (a_App (tm_subst_tm_tm u x a) (Role R1) (tm_subst_tm_tm u x b)) F" "CasePath R2 (a_App (tm_subst_tm_tm u x a') (Role R1) (tm_subst_tm_tm u x b')) F"
      using case_path_subst[OF E_Right.hyps(1) _ morphism_scope[OF m], of x]
            case_path_subst[OF E_Right.hyps(2) _ morphism_scope[OF m], of x] Typing_scope[OF E_Right.hyps(3)] Typing_scope[OF E_Right.hyps(4)] Typing_scope[OF E_Right.hyps(5)] Typing_scope[OF E_Right.hyps(6)] morphism_scope[OF m] by simp_all
    have d: "DefEq V E (a_App (tm_subst_tm_tm u x a) (Role R1) (tm_subst_tm_tm u x b)) (a_App (tm_subst_tm_tm u x a') (Role R1) (tm_subst_tm_tm u x b')) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) R2"
      using E_Right.IH(5)[rule_format, OF m e] Typing_scope[OF E_Right.hyps(3)] Typing_scope[OF E_Right.hyps(4)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    have e1: "DefEq V (ctx_dom V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b)) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (tm_subst_tm_tm u x b')) a_Star Rep"
      using E_Right.IH(6)[rule_format, OF m morphism_full[OF m]] Typing_scope[OF E_Right.hyps(3)] Typing_scope[OF E_Right.hyps(4)] Typing_scope[OF E_Right.hyps(6)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    show "DefEq V E (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x b') (tm_subst_tm_tm u x A) (param R1 R2)"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Right[OF p E_Right.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_Right.IH(2)[rule_format, OF m] E_Right.IH(3)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_Right.IH(4)[rule_format, OF m] d e1])
  qed
next
  case (E_CLeft R' a F a' G a1 a2 A R1 B D)
  show ?case
  proof (simp only: tm_subst_tm_tm.simps tm_subst_tm_constraint.simps tm_subst_tm_co.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    have p: "CasePath R' (a_CApp (tm_subst_tm_tm u x a) g_Triv) F" "CasePath R' (a_CApp (tm_subst_tm_tm u x a') g_Triv) F"
      using case_path_subst[OF E_CLeft.hyps(1) _ morphism_scope[OF m], of x]
            case_path_subst[OF E_CLeft.hyps(2) _ morphism_scope[OF m], of x] Typing_scope[OF E_CLeft.hyps(3)] Typing_scope[OF E_CLeft.hyps(4)] morphism_scope[OF m] by simp_all
    have h: "DefEq V E (a_CApp (tm_subst_tm_tm u x a) g_Triv) (a_CApp (tm_subst_tm_tm u x a') g_Triv) (open_tm_wrt_co (tm_subst_tm_tm u x B) g_Triv) R'"
      using E_CLeft.IH(4)[rule_format, OF m e] Typing_scope[OF E_CLeft.hyps(3)] morphism_scope[OF m] by (auto simp: term_subst_open term_scope_co_closed[where n=0] term_scope_subst)
    show "DefEq V E (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x a') (a_CPi (Eq (tm_subst_tm_tm u x a1) (tm_subst_tm_tm u x a2) (tm_subst_tm_tm u x A) R1) (tm_subst_tm_tm u x B)) R'"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CLeft[OF p E_CLeft.IH(1)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_CLeft.IH(2)[rule_format, OF m, unfolded tm_subst_tm_tm.simps tm_subst_tm_constraint.simps] E_CLeft.IH(3)[rule_format, OF m morphism_full[OF m]] h])
  qed
next
  case E_Star
  then show ?case by (auto intro: PropWff_Typing_Iso_DefEq_Ctx.E_Star morphism_ctx)
next
  case E_Var
  then show ?case by (blast intro: mapped_variable)
next
  case E_Assn
  then show ?case by (blast intro: mapped_assumption)
next
  case (E_Beta G a1 B a2 R D)
  have sc: "term_scope 0 a1" using Typing_scope[OF E_Beta.hyps(1)] by simp
  show ?case
  proof (intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and "evidence_morphism x u G D V E"
    from Beta_subst[OF E_Beta.hyps(3) sc morphism_scope[OF m]]
    show "DefEq V E (tm_subst_tm_tm u x a1) (tm_subst_tm_tm u x a2) (tm_subst_tm_tm u x B) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Beta[OF E_Beta.IH(1)[rule_format, OF m] E_Beta.IH(2)[rule_format, OF m]])
  qed
next
  case E_Const
  then show ?case by (simp add: toplevel_def)
next
  case (E_Fam G F p a A R1 Rs)
  have "A = FixTy" using E_Fam.hyps(2) by (simp add: signature_ax)
  then show ?case using E_Fam.hyps by (auto simp: FixTy_def intro: morphism_ctx PropWff_Typing_Iso_DefEq_Ctx.E_Fam)
next
  case E_Trans
  then show ?case by (blast intro: PropWff_Typing_Iso_DefEq_Ctx.E_Trans)
next
  case (E_Cast G D a b A R a' b' A' R')
  show ?case
  proof (intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    show "DefEq V E (tm_subst_tm_tm u x a') (tm_subst_tm_tm u x b') (tm_subst_tm_tm u x A') R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Cast[OF E_Cast.IH(1)[rule_format, OF m e]
           E_Cast.IH(2)[rule_format, OF m e, unfolded tm_subst_tm_constraint.simps]])
  qed
next
  case E_Sub
  then show ?case by (blast intro: PropWff_Typing_Iso_DefEq_Ctx.E_Sub)
next
  case (E_IsoConv G D A B R0 A1 A2 R)
  show ?case
  proof (simp only: tm_subst_tm_constraint.simps, intro allI impI)
    fix V E assume m: "typing_morphism x u G V" and e: "evidence_morphism x u G D V E"
    show "Iso V E (Eq (tm_subst_tm_tm u x A1) (tm_subst_tm_tm u x A2) (tm_subst_tm_tm u x A) R)
         (Eq (tm_subst_tm_tm u x A1) (tm_subst_tm_tm u x A2) (tm_subst_tm_tm u x B) R)"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IsoConv[OF E_IsoConv.IH(1)[rule_format, OF m e, unfolded tm_subst_tm_tm.simps]
        E_IsoConv.IH(2)[rule_format, OF m, unfolded tm_subst_tm_constraint.simps]
        E_IsoConv.IH(3)[rule_format, OF m, unfolded tm_subst_tm_constraint.simps]])
  qed
qed (auto intro: E_Wff E_PropCong E_CPiFst E_Refl E_Sym E_PiFst E_IsoSnd)

fun annotation_fv :: "f_sort \<Rightarrow> nat fset" where
  "annotation_fv (Tm A) = fv_tm_tm_tm A"
| "annotation_fv (Co (Eq a b A R)) = fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b |\<union>| fv_tm_tm_tm A"

fun context_fv :: "f_ctx \<Rightarrow> nat fset" where
  "context_fv [] = {||}"
| "context_fv (p#G) = annotation_fv (snd p) |\<union>| context_fv G"

lemma fresh_annotation:
  "x |\<notin>| context_fv G \<Longrightarrow> binds y s G \<Longrightarrow> x |\<notin>| annotation_fv s"
  by (induction G) (auto simp: split_beta)

lemma context_subst_term:
  "Ctx G \<Longrightarrow> x |\<notin>| context_fv G \<Longrightarrow> binds y (Tm A) G \<Longrightarrow> tm_subst_tm_tm u x A = A"
  by (metis Ctx_scope fresh_annotation annotation_fv.simps(1) sort_scope.simps(1) term_subst_fresh)

lemma context_subst_constraint:
  assumes "Ctx G" "x |\<notin>| context_fv G" "binds c (Co (Eq a b A R)) G"
  shows "tm_subst_tm_tm u x a = a" "tm_subst_tm_tm u x b = b" "tm_subst_tm_tm u x A = A"
proof -
  have sc: "term_scope 0 a" "term_scope 0 b" "term_scope 0 A"
    using Ctx_scope[rule_format, OF assms(1,3)] by simp_all
  have fr: "x |\<notin>| fv_tm_tm_tm a" "x |\<notin>| fv_tm_tm_tm b" "x |\<notin>| fv_tm_tm_tm A"
    using fresh_annotation[OF assms(2,3)] by simp_all
  show "tm_subst_tm_tm u x a = a" by (rule term_subst_fresh[OF sc(1) fr(1)])
  show "tm_subst_tm_tm u x b = b" by (rule term_subst_fresh[OF sc(2) fr(2)])
  show "tm_subst_tm_tm u x A = A" by (rule term_subst_fresh[OF sc(3) fr(3)])
qed

lemma binds_in_domain:
  "binds x s G \<Longrightarrow> x |\<in>| ctx_dom G"
  by (induction G) (auto simp: fset_of_list.rep_eq split_beta)

lemma term_instantiation_morphism:
  assumes ua: "Typing G u A" and x: "x |\<notin>| ctx_dom G" "x |\<notin>| context_fv G" "x |\<notin>| fv_tm_tm_tm A"
  shows "typing_morphism x u ([(x,Tm A)]@G) G"
proof -
  have g: "Ctx G" and u: "term_scope 0 u" and A: "term_scope 0 A"
    using Typing_ctx[OF ua] Typing_scope[OF ua] by auto
  have a: "tm_subst_tm_tm u x A = A" by (rule term_subst_fresh[OF A x(3)])
  have var: "\<And>y B. binds y (Tm B) ([(x,Tm A)]@G) \<Longrightarrow>
      Typing G (tm_subst_tm_tm u x (a_Var_f y)) (tm_subst_tm_tm u x B)"
  proof -
    fix y B assume b: "binds y (Tm B) ([(x,Tm A)]@G)"
    from b have "y = x \<and> B = A \<or> binds y (Tm B) G" by simp
    then show "Typing G (tm_subst_tm_tm u x (a_Var_f y)) (tm_subst_tm_tm u x B)"
    proof
      assume "y = x \<and> B = A"
      with ua a show ?thesis by simp
    next
      assume b: "binds y (Tm B) G"
      from binds_in_domain[OF b] x(1) have "y \<noteq> x" by blast
      with context_subst_term[OF g x(2) b, of u] E_Var[OF g b] show ?thesis by simp
    qed
  qed
  have co: "\<And>c a b B R. binds c (Co (Eq a b B R)) ([(x,Tm A)]@G) \<Longrightarrow>
      DefEq G (ctx_dom G) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R"
  proof -
    fix c a b B R assume h: "binds c (Co (Eq a b B R)) ([(x,Tm A)]@G)"
    then have b: "binds c (Co (Eq a b B R)) G" by simp
    from E_Assn[OF g b binds_in_domain[OF b]] context_subst_constraint[OF g x(2) b, of u]
    show "DefEq G (ctx_dom G) (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b) (tm_subst_tm_tm u x B) R" by simp
  qed
  show ?thesis using var co g u unfolding typing_morphism_def by blast
qed

lemma instantiate_term:
  assumes ua: "Typing G u A"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A)]@G)
            (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| ctx_dom G |\<union>| context_fv G |\<union>| fv_tm_tm_tm A |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm B"
    using fresh_nat by blast
  with body have t: "Typing ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    by simp
  have sc: "term_scope 1 a" "term_scope 1 B" "term_scope 0 u"
    using Typing_scope[OF t] Typing_scope[OF ua] by auto
  have m: "typing_morphism x u ([(x,Tm A)]@G) G"
    by (rule term_instantiation_morphism[OF ua]) (use x in \<open>auto\<close>)
  from Typing_map[rule_format, OF t m] x sc show ?thesis
    by (auto simp: term_open_subst)
qed

lemma subst_var_self:
  "term_scope n a \<Longrightarrow> tm_subst_tm_tm (a_Var_f x) x a = a"
  by (induction a arbitrary: n rule: tm_structural_induct) auto

lemma co_instantiation_morphism:
  assumes eq: "DefEq G (ctx_dom G) a b A R"
  shows "typing_morphism x (a_Var_f x) ([(c,Co (Eq a b A R))]@G) G"
proof -
  have g: "Ctx G" by (rule DefEq_ctx[OF eq])
  have tm: "\<And>y B. binds y (Tm B) G \<Longrightarrow>
      Typing G (tm_subst_tm_tm (a_Var_f x) x (a_Var_f y)) (tm_subst_tm_tm (a_Var_f x) x B)"
  proof -
    fix y B assume b: "binds y (Tm B) G"
    from Ctx_scope[rule_format, OF g b] have "term_scope 0 B" by simp
    with E_Var[OF g b] show "Typing G (tm_subst_tm_tm (a_Var_f x) x (a_Var_f y)) (tm_subst_tm_tm (a_Var_f x) x B)"
      by (auto simp: subst_var_self)
  qed
  have co: "\<And>y a0 b0 A0 R0. binds y (Co (Eq a0 b0 A0 R0)) G \<Longrightarrow>
    DefEq G (ctx_dom G) (tm_subst_tm_tm (a_Var_f x) x a0) (tm_subst_tm_tm (a_Var_f x) x b0)
      (tm_subst_tm_tm (a_Var_f x) x A0) R0"
  proof -
    fix y a0 b0 A0 R0 assume b: "binds y (Co (Eq a0 b0 A0 R0)) G"
    from Ctx_scope[rule_format, OF g b] E_Assn[OF g b binds_in_domain[OF b]]
    show "DefEq G (ctx_dom G) (tm_subst_tm_tm (a_Var_f x) x a0) (tm_subst_tm_tm (a_Var_f x) x b0)
      (tm_subst_tm_tm (a_Var_f x) x A0) R0" by (auto simp: subst_var_self)
  qed
  have e: "DefEq G (ctx_dom G) (tm_subst_tm_tm (a_Var_f x) x a) (tm_subst_tm_tm (a_Var_f x) x b)
      (tm_subst_tm_tm (a_Var_f x) x A) R"
    using DefEq_scope[OF eq] eq by (auto simp: subst_var_self)
  show ?thesis using tm co e g by (auto simp: typing_morphism_def)
qed

lemma instantiate_co:
  assumes eq: "DefEq G (ctx_dom G) a b A R"
    and body: "\<forall>c. c |\<notin>| L \<longrightarrow> Typing ([(c,Co (Eq a b A R))]@G)
            (open_tm_wrt_co t (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
  shows "Typing G (open_tm_wrt_co t g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  obtain c where c: "c |\<notin>| L" using fresh_nat by blast
  with body have t: "Typing ([(c,Co (Eq a b A R))]@G) (open_tm_wrt_co t (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
    by simp
  have sc: "term_scope 0 t" "term_scope 0 B" using Typing_scope[OF t] by simp_all
  show ?thesis using sc Typing_map[rule_format, OF t co_instantiation_morphism[OF eq, where c=c and x=0]]
    by (simp add: term_scope_co_closed[where n=0] subst_var_self)
qed

lemma opening_occurrence:
  assumes "term_scope 1 a" "\<not> term_scope 0 a"
  shows "x |\<in>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))"
proof -
  have aux: "\<And>n k. term_scope (Suc n) a \<Longrightarrow> \<not> term_scope n a \<Longrightarrow> k = n \<Longrightarrow>
      x |\<in>| fv_tm_tm_tm (open_tm_wrt_tm_rec k (a_Var_f x) a)"
    by (induction a rule: tm_structural_induct) auto
  show ?thesis using aux[of 0 0] assms by simp
qed

lemma irrelevant_binder_closed:
  assumes "term_scope 1 a" "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))"
  shows "term_scope 0 a"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  with assms(2) have "RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))" by simp
  then have "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))"
    by (cases rule: RhoCheck.cases) auto
  from this opening_occurrence[OF assms(1), of x] show ?thesis by blast
qed

lemmas typing_induct = PropWff_Typing_Iso_DefEq_Ctx.inducts(2)[where ?P1.0="\<lambda>_ _. True" and ?P3.0="\<lambda>_ _ _ _. True" and ?P4.0="\<lambda>_ _ _ _ _ _. True" and ?P5.0="\<lambda>_. True"]
lemmas ctx_induct = PropWff_Typing_Iso_DefEq_Ctx.inducts(5)[where ?P1.0="\<lambda>_ _. True" and ?P2.0="\<lambda>_ _ _. True" and ?P3.0="\<lambda>_ _ _ _. True" and ?P4.0="\<lambda>_ _ _ _ _ _. True"]

lemma pi_typing_view:
  "Typing G t T \<Longrightarrow> \<forall>rho A B. t = a_Pi rho A B \<longrightarrow>
   Typing G A a_Star \<and> (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow>
     Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)"
  by (induction rule: typing_induct) auto

lemma cpi_typing_view:
  "Typing G t T \<Longrightarrow> \<forall>phi B. t = a_CPi phi B \<longrightarrow>
   PropWff G phi \<and> (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow>
     Typing ([(x,Co phi)]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star)"
  by (induction rule: typing_induct) auto

lemma ctx_binding_regular_all:
  "Ctx G \<Longrightarrow> \<forall>x A. binds x (Tm A) G \<longrightarrow> Typing G A a_Star"
proof (induction rule: ctx_induct)
  case (E_ConsTm G T y)
  have C: "Ctx ([(y,Tm T)]@G)" using E_ConsTm by (auto intro: ctx_cons_tm)
  show ?case
    using E_ConsTm C by (auto intro: extend_Typing[where G=G])
next
  case (E_ConsCo G phi c)
  have C: "Ctx ([(c,Co phi)]@G)" using E_ConsCo by (auto intro: ctx_cons_co)
  show ?case
    using E_ConsCo C by (auto intro: extend_Typing[where G=G])
qed auto
lemma ctx_binding_regular:
  "Ctx G \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> Typing G A a_Star"
  by (metis ctx_binding_regular_all)

lemma instantiate_pi_type:
  assumes "Typing G (a_Pi rho A B) a_Star" "Typing G u A"
  shows "Typing G (open_tm_wrt_tm B u) a_Star"
proof -
  from pi_typing_view[rule_format, OF assms(1) refl] obtain L where
     "(\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)"
    by blast
  with instantiate_term[OF assms(2), where a=B and B=a_Star] show ?thesis by simp
qed

lemma instantiate_cpi_type:
  assumes "Typing G (a_CPi (Eq a b A R) B) a_Star" "DefEq G (ctx_dom G) a b A R"
  shows "Typing G (open_tm_wrt_co B g_Triv) a_Star"
proof -
  from cpi_typing_view[rule_format, OF assms(1) refl] obtain L where
     "(\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Co (Eq a b A R))]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star)"
    by blast
  with instantiate_co[OF assms(2), where t=B and B=a_Star] show ?thesis by simp
qed

lemma Typing_regular:
  "Typing G a A \<Longrightarrow> Typing G A a_Star"
proof (induction rule: typing_induct)
  case (E_Abs L A G a B rho)
  show ?case by (rule E_Pi[where L=L]) (use E_Abs in \<open>auto\<close>)
next
  case (E_CAbs L phi G a B)
  show ?case by (rule E_CPi[where L=L]) (use E_CAbs in \<open>auto\<close>)
qed (auto intro: E_Star Typing_ctx Wff_ctx ctx_binding_regular instantiate_pi_type instantiate_cpi_type extend_Typing)

abbreviation type_eq where
  "type_eq G A B \<equiv> DefEq G (ctx_dom G) A B a_Star Rep"

lemma abs_typing_view:
  "Typing G t T \<Longrightarrow> \<forall>rho a. t = a_UAbs rho a \<longrightarrow>
     (\<exists>A B L. type_eq G (a_Pi rho A B) T \<and> Typing G A a_Star \<and>
        (\<forall>x. x |\<notin>| L \<longrightarrow>
          Typing ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))
           \<and> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))))"
proof (induction rule: typing_induct)
  case (E_Abs L A G a B rho)
  have src: "Typing G (a_UAbs rho a) (a_Pi rho A B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[where L=L]) (use E_Abs in \<open>auto\<close>)
  have "type_eq G (a_Pi rho A B) (a_Pi rho A B)" by (rule E_Refl[OF Typing_regular[OF src]])
  note eq = this
  have pack: "type_eq G (a_Pi rho A B) (a_Pi rho A B) \<and> Typing G A a_Star \<and>
    (\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))
       \<and> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x)))"
    using eq E_Abs by auto
  then show ?case by (simp; blast)

next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix rho b assume a: "a = a_UAbs rho b"
    note inv = E_Conv.IH(1)[rule_format, OF a]

    from inv obtain U V L where
      e: "type_eq G (a_Pi rho U V) A" and u: "Typing G U a_Star" and
      h: "\<forall>x. x |\<notin>| L \<longrightarrow>
        Typing ([(x,Tm U)]@G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))
        \<and> RhoCheck rho x (open_tm_wrt_tm b (a_Var_f x))" by (elim exE conjE) (rule that)
    from E_Trans[OF e E_Conv.hyps(2)] u h
    show "\<exists>U V L. type_eq G (a_Pi rho U V) B \<and> Typing G U a_Star \<and>
        (\<forall>x. x |\<notin>| L \<longrightarrow>
        Typing ([(x,Tm U)]@G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))
        \<and> RhoCheck rho x (open_tm_wrt_tm b (a_Var_f x)))"
      by blast
  qed
qed auto
lemma cabs_typing_view:
  "Typing G t T \<Longrightarrow> \<forall>a. t = a_UCAbs a \<longrightarrow>
     (\<exists>phi B L. type_eq G (a_CPi phi B) T \<and> PropWff G phi \<and>
        (\<forall>x. x |\<notin>| L \<longrightarrow>
          Typing ([(x,Co phi)]@G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))))"
proof (induction rule: typing_induct)
  case (E_CAbs L phi G a B)
  have src: "Typing G (a_UCAbs a) (a_CPi phi B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[where L=L]) (use E_CAbs in \<open>auto\<close>)
  have "type_eq G (a_CPi phi B) (a_CPi phi B)" by (rule E_Refl[OF Typing_regular[OF src]])
  note eq = this
  have pack: "type_eq G (a_CPi phi B) (a_CPi phi B) \<and> PropWff G phi \<and>
    (\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Co phi)]@G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)))"
    using eq E_CAbs by auto
  then show ?case by (simp; blast)

next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix b assume a: "a = a_UCAbs b"
    note inv = E_Conv.IH(1)[rule_format, OF a]

    from inv obtain phi V L where
      e: "type_eq G (a_CPi phi V) A" and u: "PropWff G phi" and
      h: "\<forall>x. x |\<notin>| L \<longrightarrow>
        Typing ([(x,Co phi)]@G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co V (g_Var_f x))" by (elim exE conjE) (rule that)
    from E_Trans[OF e E_Conv.hyps(2)] u h
    show "\<exists>phi V L. type_eq G (a_CPi phi V) B \<and> PropWff G phi \<and>
        (\<forall>x. x |\<notin>| L \<longrightarrow>
        Typing ([(x,Co phi)]@G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co V (g_Var_f x)))"
      by blast
  qed
qed auto
lemma family_typing_view:
  "Typing G t T \<Longrightarrow> t = a_Fam Fix \<Longrightarrow> type_eq G FixTy T"
proof (induction rule: typing_induct)
  case (E_Fam G F p a A R Rs)
  have ty: "A = FixTy" using E_Fam by (simp add: toplevel_def)
  have ctx: "Ctx G" and t: "Typing [] FixTy a_Star" using E_Fam ty by auto
  have t': "Typing G FixTy a_Star"
    by (rule extend_Typing[OF t _ ctx]) simp
  show ?case unfolding ty by (rule E_Refl[OF t'])

next
  case E_Conv
  show ?case by (rule E_Trans[OF E_Conv.IH(1)[OF E_Conv.prems] E_Conv.hyps(2)])
qed (auto simp: toplevel_def)

lemma irrelevant_application_view:
  "Typing G t T \<Longrightarrow> \<forall>f. t = a_App f (Rho Irrel) a_Bullet \<longrightarrow>
    (\<exists>A B w. Typing G f (a_Pi Irrel A B) \<and> Typing G w A \<and> type_eq G (open_tm_wrt_tm B w) T)"
proof (induction rule: typing_induct)
  case (E_IApp G f A B w)
  have "Typing G (open_tm_wrt_tm B w) a_Star"
    by (rule instantiate_pi_type[OF Typing_regular[OF E_IApp.hyps(1)] E_IApp.hyps(2)])
  from E_Refl[OF this] E_IApp.hyps show ?case
    by (simp; blast)

next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix f assume a: "a = a_App f (Rho Irrel) a_Bullet"
    note inv = E_Conv.IH(1)[rule_format, OF a]

    from inv obtain U V w where e: "type_eq G (open_tm_wrt_tm V w) A"
      and u: "Typing G f (a_Pi Irrel U V)" "Typing G w U" by blast
    from E_Trans[OF e E_Conv.hyps(2)] u show "\<exists>U V w. Typing G f (a_Pi Irrel U V) \<and>
      Typing G w U \<and> type_eq G (open_tm_wrt_tm V w) B" by blast
  qed
qed auto
lemma Iso_sym:
  "Iso G D phi psi \<Longrightarrow> Iso G D psi phi"
  by (erule Iso.cases; auto intro: E_PropCong E_IsoConv E_CPiFst E_Sym)

lemma beta_abs_typing:
  assumes f: "Typing G (a_UAbs rho a) (a_Pi rho A B)" and u: "Typing G u A"
  shows "Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
    and "rho = Irrel \<Longrightarrow> Typing G (open_tm_wrt_tm a a_Bullet) (open_tm_wrt_tm B u)"
proof -
  from abs_typing_view[rule_format, OF f refl] obtain A0 B0 L where
    p: "type_eq G (a_Pi rho A0 B0) (a_Pi rho A B)" "Typing G A0 a_Star"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Tm A0)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))
       \<and> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
    by blast
  have u0: "Typing G u A0"
    by (rule E_Conv[OF u E_Sym[OF E_PiFst[OF p(1)]] p(2)])
  have T: "Typing G (open_tm_wrt_tm B u) a_Star"
    by (rule instantiate_pi_type[OF Typing_regular[OF f] u])
  have e: "type_eq G (open_tm_wrt_tm B0 u) (open_tm_wrt_tm B u)"
    by (rule E_PiSnd[OF p(1) E_Refl[OF u0]])
  have "Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B0 u)"
    by (rule instantiate_term[OF u0, where L=L]) (use body in auto)
  then show t: "Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
    by (rule E_Conv[OF _ e T])
  assume rho: "rho = Irrel"
  have sc: "term_scope 1 a" using Typing_scope[OF f] by simp
  have closed: "term_scope 0 a"
    using body sc rho by (intro irrelevant_binder_closed[where L=L]) auto
  show "Typing G (open_tm_wrt_tm a a_Bullet) (open_tm_wrt_tm B u)"
    using t by (simp add: term_scope0_open_closed[OF closed])
qed

lemma beta_cabs_typing:
  assumes f: "Typing G (a_UCAbs a) (a_CPi (Eq a1 a2 A R) B)"
      and e: "DefEq G (ctx_dom G) a1 a2 A R"
  shows "Typing G (open_tm_wrt_co a g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  from cabs_typing_view[rule_format, OF f refl] obtain phi B0 L where
    p: "type_eq G (a_CPi phi B0) (a_CPi (Eq a1 a2 A R) B)"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       Typing ([(x,Co phi)]@G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B0 (g_Var_f x))"
    by blast
  obtain b1 b2 A0 R0 where phi: "phi = Eq b1 b2 A0 R0" by (cases phi) auto
  have e0: "DefEq G (ctx_dom G) b1 b2 A0 R0"
    by (rule E_Cast[OF e Iso_sym[OF E_CPiFst[OF p[unfolded phi]]]])
  have out: "Typing G (open_tm_wrt_co a g_Triv) (open_tm_wrt_co B0 g_Triv)"
    by (rule instantiate_co[OF e0 body[unfolded phi]])
  have T: "Typing G (open_tm_wrt_co B g_Triv) a_Star"
    by (rule instantiate_cpi_type[OF Typing_regular[OF f] e])
  show ?thesis by (rule E_Conv[OF out E_CPiSnd[OF p[unfolded phi] e0 e] T])
qed

lemma fix_family_wf:
  "Typing G t T \<Longrightarrow> t = a_Fam Fix \<Longrightarrow> Typing [] FixTy a_Star"
  by (induction rule: typing_induct) (auto simp: signature_ax toplevel_def)

lemma fix_prefix_view:
  assumes f: "Typing G (fix_prefix a_Bullet) T"
  obtains A where "Typing G A a_Star"
    "Typing G (fix_prefix a_Bullet) (a_Pi Rel (a_Pi Rel A A) A)"
    "type_eq G (a_Pi Rel (a_Pi Rel A A) A) T"
proof -
  from irrelevant_application_view[rule_format, OF f refl]
  obtain U B A where w: "Typing G (a_Fam Fix) (a_Pi Irrel U B)" "Typing G A U"
    "type_eq G (open_tm_wrt_tm B A) T" by blast
  have ctx: "Ctx G" by (rule Typing_ctx[OF f])
  have E: "type_eq G FixTy (a_Pi Irrel U B)" by (rule family_typing_view[OF w(1) refl])
  have Ea: "type_eq G a_Star U" using E_PiFst[OF E[unfolded FixTy_def]] .
  have A: "Typing G A a_Star" by (rule E_Conv[OF w(2) E_Sym[OF Ea] E_Star[OF ctx]])
  have binding: "binds Fix (Ax FixPat FixDef FixTy Nom [Nom]) toplevel" by (simp add: toplevel_def)
  have F: "Typing G (a_Fam Fix) FixTy" by (rule E_Fam[OF ctx binding fix_family_wf[OF w(1) refl]])
  have sc: "term_scope 0 A" using Typing_scope[OF A] by simp
  have T: "Typing G (fix_prefix a_Bullet) (a_Pi Rel (a_Pi Rel A A) A)"
    using E_IApp[OF F[unfolded FixTy_def] A] by (simp add: term_scope0_open_closed[OF sc])
  have E1: "type_eq G (a_Pi Rel (a_Pi Rel A A) A) (open_tm_wrt_tm B A)"
    using E_PiSnd[OF E[unfolded FixTy_def] E_Refl[OF A]] by (simp add: term_scope0_open_closed[OF sc])
  show thesis by (rule that[OF A T E_Trans[OF E1 w(3)]])
qed

lemma beta_fix_typing:
  assumes f: "Typing G (fix_prefix a_Bullet) (a_Pi Rel A B)" and k: "Typing G k A"
  shows "Typing G (fix_unfold k) (open_tm_wrt_tm B k)"
proof -
  from fix_prefix_view[OF f] obtain T where t: "Typing G T a_Star"
    "Typing G (fix_prefix a_Bullet) (a_Pi Rel (a_Pi Rel T T) T)"
    "type_eq G (a_Pi Rel (a_Pi Rel T T) T) (a_Pi Rel A B)" by blast
  have kt: "Typing G (a_Pi Rel T T) a_Star"
    using pi_typing_view[rule_format, OF Typing_regular[OF t(2)] refl] by blast
  have k0: "Typing G k (a_Pi Rel T T)" by (rule E_Conv[OF k E_Sym[OF E_PiFst[OF t(3)]] kt])
  have sc: "term_scope 0 T" using Typing_scope[OF t(1)] by simp
  have arg: "Typing G (a_App (fix_prefix a_Bullet) (Rho Rel) k) T"
    using E_App[OF t(2) k0] by (simp add: term_scope0_open_closed[OF sc])
  have out: "Typing G (fix_unfold k) T"
    using E_App[OF k0 arg] by (simp add: term_scope0_open_closed[OF sc])
  have e: "type_eq G T (open_tm_wrt_tm B k)"
    using E_PiSnd[OF t(3) E_Refl[OF k0]] by (simp add: term_scope0_open_closed[OF sc])
  show ?thesis by (rule E_Conv[OF out e instantiate_pi_type[OF Typing_regular[OF f] k]])
qed

lemma fix_prefix_typed_bullet:
  "Typing G t T \<Longrightarrow> (\<forall>q. t = fix_prefix q \<longrightarrow> q = a_Bullet)"
  by (induction rule: typing_induct) auto

inductive pending_fix :: "tm \<Rightarrow> bool" where
  pending_fam: "pending_fix (a_Fam Fix)"
| pending_irrel: "pending_fix a \<Longrightarrow> pending_fix (a_App a (Rho Irrel) a_Bullet)"
| pending_co: "pending_fix a \<Longrightarrow> pending_fix (a_CApp a g_Triv)"

lemma role_path_pending:
  "RolePath a Rs \<Longrightarrow> Rs = [] \<or> (Rs = [Nom] \<and> pending_fix a)"
  by (induction rule: RolePath.induct) (auto simp: toplevel_def intro: pending_fix.intros)

lemma pending_fix_no_beta:
  "pending_fix a \<Longrightarrow> \<not> Beta a b R"
proof
  assume pending: "pending_fix a" and beta: "Beta a b R"
  have "\<not> pending_fix (a_UAbs rho u)" "\<not> pending_fix (a_UCAbs v)"
       "\<not> pending_fix (a_App f (Role S) w)" "\<not> pending_fix (a_Pattern T t F As l r)"
    by (auto elim: pending_fix.cases)
  from this beta_shape[OF beta] pending show False
    by (elim disjE exE conjE; auto elim: pending_fix.cases)
qed

lemma pending_fix_no_step:
  "pending_fix a \<Longrightarrow> \<not> reduction_in_one a b R"
proof (induction arbitrary: b R rule: pending_fix.induct)
  case pending_fam
  show ?case
  proof
    assume "reduction_in_one (a_Fam Fix) b R"
    then show False by (cases rule: reduction_in_one.cases)
      (use pending_fix_no_beta[OF pending_fix.pending_fam] in auto)
  qed
next
  case (pending_irrel a)
  show ?case
  proof
    assume "reduction_in_one (a_App a (Rho Irrel) a_Bullet) b R"
    then show False by (cases rule: reduction_in_one.cases)
      (use pending_irrel.IH pending_fix_no_beta[OF pending_fix.pending_irrel[OF pending_irrel.hyps]] in auto)
  qed
next
  case (pending_co a)
  show ?case
  proof
    assume "reduction_in_one (a_CApp a g_Triv) b R"
    then show False by (cases rule: reduction_in_one.cases)
      (use pending_co.IH pending_fix_no_beta[OF pending_fix.pending_co[OF pending_co.hyps]] in auto)
  qed
qed

lemma role_application_left_cannot_step:
  "RolePath a (r # rs) \<Longrightarrow> \<not> reduction_in_one a b R"
  using role_path_pending pending_fix_no_step by blast

lemma step_shape:
  "reduction_in_one a b R \<Longrightarrow> (\<exists>d. a = a_UAbs Irrel d)
       \<or> (\<exists>f nu u. a = a_App f nu u)
       \<or> (\<exists>f. a = a_CApp f g_Triv)
       \<or> (\<exists>t F As l r. a = a_Pattern Nom t F As l r)"
  by (erule reduction_in_one.cases; auto dest!: beta_shape)

lemma step_abs:
  "reduction_in_one (a_UAbs rho a) b R \<Longrightarrow>
   \<exists>a' L. rho = Irrel \<and> b = a_UAbs rho a' \<and>
       (\<forall>x. x |\<notin>| L \<longrightarrow> reduction_in_one
          (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R)"
  by (erule reduction_in_one.cases; auto dest!: beta_shape)

lemma step_app:
  "reduction_in_one (a_App f nu u) b R \<Longrightarrow>
     (\<exists>f'. reduction_in_one f f' R \<and> b = a_App f' nu u)
   \<or> (\<exists>rho a. nu = Rho rho \<and> f = a_UAbs rho a \<and> b = open_tm_wrt_tm a u \<and> Beta (a_App f nu u) b R)
   \<or> (\<exists>q. nu = Role Nom \<and> f = fix_prefix q \<and> b = fix_unfold u)"
  by (erule reduction_in_one.cases; auto dest!: beta_shape)

lemma step_capp:
  "reduction_in_one (a_CApp f g_Triv) b R \<Longrightarrow>
     (\<exists>f'. reduction_in_one f f' R \<and> b = a_CApp f' g_Triv)
   \<or> (\<exists>a. f = a_UCAbs a \<and> b = open_tm_wrt_co a g_Triv \<and> Beta (a_CApp f g_Triv) b R)"
  by (erule reduction_in_one.cases; auto dest!: beta_shape)

lemma irrelevant_fv_down:
  assumes r: "RhoCheck Irrel x a" and sub: "fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  shows "RhoCheck Irrel x b"
proof -
  from r have "x |\<notin>| fv_tm_tm_tm a" by (cases rule: RhoCheck.cases) auto
  then have "x |\<notin>| fv_tm_tm_tm b" using sub by (auto simp: fsubset_iff)
  then show ?thesis by (rule RhoCheck.Rho_IrrRel)
qed

lemma typing_preserves_step:
  "Typing G a A \<Longrightarrow> \<forall>b R D. reduction_in_one a b R \<longrightarrow> Typing G b A \<and> DefEq G D a b A R"
proof (induction rule: typing_induct)
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix b R D assume step: "reduction_in_one (a_UAbs rho a) b R"
    from step_abs[OF step] obtain a' K where sh: "rho = Irrel" "b = a_UAbs rho a'"
      and red: "\<forall>x. x |\<notin>| K \<longrightarrow> reduction_in_one
          (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R" by blast
    have body: "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
      Typing ([(x,Tm A)]@G) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) \<and>
      DefEq ([(x,Tm A)]@G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))
          (open_tm_wrt_tm B (a_Var_f x)) R"
      using E_Abs red by fastforce
    have check: "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
      using E_Abs by simp
    have check': "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a' (a_Var_f x))"
    proof (intro allI impI)
      fix x assume "x |\<notin>| L |\<union>| K"
      with check red E_Abs have p:
         "RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
         "reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
         "Typing ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
        by auto
      show "RhoCheck rho x (open_tm_wrt_tm a' (a_Var_f x))"
        unfolding sh(1) by (rule irrelevant_fv_down[OF p(1)[unfolded sh(1)] reduction_fv[OF p(2,3)]])
    qed
    have dom: "Typing G A a_Star" using E_Abs by blast
    have "Typing G b (a_Pi rho A B)" unfolding sh(2)
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[OF _ dom check']) (use body in auto)
    moreover have "DefEq G D (a_UAbs rho a) b (a_Pi rho A B) R" unfolding sh(2)
      by (rule E_AbsCong[OF _ dom check check']) (use body in auto)
    ultimately show "Typing G b (a_Pi rho A B) \<and> DefEq G D (a_UAbs rho a) b (a_Pi rho A B) R" by blast
  qed
next
  case (E_App G f A B u)
  have f: "Typing G f (a_Pi Rel A B)" and u: "Typing G u A" using E_App by auto
  show ?case
  proof (intro allI impI)
    fix b R D assume step: "reduction_in_one (a_App f (Rho Rel) u) b R"
    from step_app[OF step] have "(\<exists>f'. reduction_in_one f f' R \<and> b = (a_App f' (Rho Rel) u)) \<or> (\<exists>a0. f = (a_UAbs Rel a0) \<and> b = (open_tm_wrt_tm a0 u) \<and> Beta (a_App f (Rho Rel) u) b R)" by auto
    then show "Typing G b (open_tm_wrt_tm B u) \<and> DefEq G D (a_App f (Rho Rel) u) b (open_tm_wrt_tm B u) R"
    proof
      assume "\<exists>f'. reduction_in_one f f' R \<and> b = (a_App f' (Rho Rel) u)"
      then obtain f' where red: "reduction_in_one f f' R" and sh: "b = (a_App f' (Rho Rel) u)" by blast
      from E_App.IH(1) red have tf: "Typing G f' (a_Pi Rel A B)" and ef: "DefEq G D f f' (a_Pi Rel A B) R" by blast+
      show ?thesis unfolding sh
        using PropWff_Typing_Iso_DefEq_Ctx.E_App[OF tf u] E_AppCong[OF ef E_Refl[OF u]] by blast
    next
      assume "\<exists>a0. f = (a_UAbs Rel a0) \<and> b = (open_tm_wrt_tm a0 u) \<and> Beta (a_App f (Rho Rel) u) b R"
      then obtain a0 where af: "f = (a_UAbs Rel a0)" and sh: "b = (open_tm_wrt_tm a0 u)" and b: "Beta (a_App f (Rho Rel) u) b R" by blast
      have out: "Typing G b (open_tm_wrt_tm B u)" unfolding sh
        by (rule beta_abs_typing(1)[OF f[unfolded af] u])
      show ?thesis using out E_Beta[OF PropWff_Typing_Iso_DefEq_Ctx.E_App[OF f u] out b] by blast
    qed
  qed
next
  case (E_TApp G f A B u Rf Rs)
  have f: "Typing G f (a_Pi Rel A B)" and u: "Typing G u A"
    and path: "RolePath f (Rf#Rs)" using E_TApp by auto
  show ?case
  proof (intro allI impI)
    fix b R D assume step: "reduction_in_one (a_App f (Role Rf) u) b R"
    from step_app[OF step] role_application_left_cannot_step[OF path]
    obtain q where sh: "f = fix_prefix q" "Rf = Nom" "b = fix_unfold u" by auto
    have "q = a_Bullet" by (rule fix_prefix_typed_bullet[rule_format, OF f sh(1)])
    with sh(1) have f0: "f = fix_prefix a_Bullet" by simp
    have out: "Typing G b (open_tm_wrt_tm B u)"
      unfolding sh(3) by (rule beta_fix_typing[OF f[unfolded f0] u])
    have e: "Beta (a_App f (Role Rf) u) b R"
      unfolding f0 sh(2,3) by (rule beta_fix[OF lc_a_Bullet Typing_lc(1)[OF u]])
    show "Typing G b (open_tm_wrt_tm B u) \<and> DefEq G D (a_App f (Role Rf) u) b (open_tm_wrt_tm B u) R"
      using out E_Beta[OF PropWff_Typing_Iso_DefEq_Ctx.E_TApp[OF f u path] out e] by blast
  qed
next
  case (E_IApp G f A B u)
  have f: "Typing G f (a_Pi Irrel A B)" and u: "Typing G u A" using E_IApp by auto
  show ?case
  proof (intro allI impI)
    fix b R D assume step: "reduction_in_one (a_App f (Rho Irrel) a_Bullet) b R"
    from step_app[OF step] have "(\<exists>f'. reduction_in_one f f' R \<and> b = (a_App f' (Rho Irrel) a_Bullet)) \<or> (\<exists>a0. f = (a_UAbs Irrel a0) \<and> b = (open_tm_wrt_tm a0 a_Bullet) \<and> Beta (a_App f (Rho Irrel) a_Bullet) b R)" by auto
    then show "Typing G b (open_tm_wrt_tm B u) \<and> DefEq G D (a_App f (Rho Irrel) a_Bullet) b (open_tm_wrt_tm B u) R"
    proof
      assume "\<exists>f'. reduction_in_one f f' R \<and> b = (a_App f' (Rho Irrel) a_Bullet)"
      then obtain f' where red: "reduction_in_one f f' R" and sh: "b = (a_App f' (Rho Irrel) a_Bullet)" by blast
      from E_IApp.IH(1) red have tf: "Typing G f' (a_Pi Irrel A B)" and ef: "DefEq G D f f' (a_Pi Irrel A B) R" by blast+
      show ?thesis unfolding sh
        using PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF tf u] E_IAppCong[OF ef u] by blast
    next
      assume "\<exists>a0. f = (a_UAbs Irrel a0) \<and> b = (open_tm_wrt_tm a0 a_Bullet) \<and> Beta (a_App f (Rho Irrel) a_Bullet) b R"
      then obtain a0 where af: "f = (a_UAbs Irrel a0)" and sh: "b = (open_tm_wrt_tm a0 a_Bullet)" and b: "Beta (a_App f (Rho Irrel) a_Bullet) b R" by blast
      have out: "Typing G b (open_tm_wrt_tm B u)" unfolding sh
        by (rule beta_abs_typing(2)[OF f[unfolded af] u refl])
      show ?thesis using out E_Beta[OF PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF f u] out b] by blast
    qed
  qed
next
  case (E_CApp G f a b A R1 B)
  have f: "Typing G f (a_CPi (Eq a b A R1) B)" and u: "DefEq G (ctx_dom G) a b A R1" using E_CApp by auto
  show ?case
  proof (intro allI impI)
    fix t R D assume step: "reduction_in_one (a_CApp f g_Triv) t R"
    from step_capp[OF step] have "(\<exists>f'. reduction_in_one f f' R \<and> t = (a_CApp f' g_Triv)) \<or> (\<exists>a0. f = (a_UCAbs a0) \<and> t = (open_tm_wrt_co a0 g_Triv) \<and> Beta (a_CApp f g_Triv) t R)" by auto
    then show "Typing G t (open_tm_wrt_co B g_Triv) \<and> DefEq G D (a_CApp f g_Triv) t (open_tm_wrt_co B g_Triv) R"
    proof
      assume "\<exists>f'. reduction_in_one f f' R \<and> t = (a_CApp f' g_Triv)"
      then obtain f' where red: "reduction_in_one f f' R" and sh: "t = (a_CApp f' g_Triv)" by blast
      from E_CApp.IH(1) red have tf: "Typing G f' (a_CPi (Eq a b A R1) B)" and ef: "DefEq G D f f' (a_CPi (Eq a b A R1) B) R" by blast+
      show ?thesis unfolding sh
        using PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF tf u] E_CAppCong[OF ef u] by blast
    next
      assume "\<exists>a0. f = (a_UCAbs a0) \<and> t = (open_tm_wrt_co a0 g_Triv) \<and> Beta (a_CApp f g_Triv) t R"
      then obtain a0 where af: "f = (a_UCAbs a0)" and sh: "t = (open_tm_wrt_co a0 g_Triv)" and b: "Beta (a_CApp f g_Triv) t R" by blast
      have out: "Typing G t (open_tm_wrt_co B g_Triv)" unfolding sh
        by (rule beta_cabs_typing[OF f[unfolded af] u])
      show ?thesis using out E_Beta[OF PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF f u] out b] by blast
    qed
  qed
next
  case E_Conv
  then show ?case by (meson PropWff_Typing_Iso_DefEq_Ctx.E_Conv E_EqConv)
qed (auto dest!: step_shape)

theorem reduction_preservation:
 "reduction_in_one a a' R \<Longrightarrow> Typing G a A \<Longrightarrow> Typing G a' A \<and> DefEq G D a a' A R"
  by (blast dest: typing_preserves_step)

abbreviation par_star where
  "par_star W R a b \<equiv> rtranclp (\<lambda>a b. Par W a b R) a b"

lemma par_strip:
  assumes "par_star W R a b" "Par W a c R"
  shows "\<exists>d. Par W b d R \<and> par_star W R c d"
  using assms
proof (induction arbitrary: c rule: converse_rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step s t)
  from confluence[OF step.hyps(1) step.prems] obtain e where e: "Par W t e R" "Par W c e R" by blast
  from step.IH[OF e(1)] e(2) show ?case by (blast intro: converse_rtranclp_into_rtranclp)
qed

lemma par_star_diamond:
  assumes "par_star W R a b" "par_star W R a c"
  shows "\<exists>d. par_star W R b d \<and> par_star W R c d"
  using assms
proof (induction arbitrary: c rule: converse_rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step s t)
  from par_strip[OF step.prems step.hyps(1)] obtain e where e: "Par W c e R" "par_star W R t e" by blast
  from step.IH[OF e(2)] e(1) show ?case by (blast intro: converse_rtranclp_into_rtranclp)
qed

lemma closure_map:
  "rtranclp r a b \<Longrightarrow> (\<And>x y. r x y \<Longrightarrow> s (f x) (f y)) \<Longrightarrow> rtranclp s (f a) (f b)"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl)

lemma par_star_role:
  "par_star W R a b \<Longrightarrow> roleing W a R \<Longrightarrow> roleing W b R"
  by (induction rule: rtranclp_induct) (auto intro: par_target_refl par_source)

definition sem_eq where
  "sem_eq W R a b \<longleftrightarrow> roleing W a R \<and> roleing W b R
    \<and> (\<exists>c. par_star W R a c \<and> par_star W R b c)"

lemma sem_eqI:
  "roleing W a R \<Longrightarrow> roleing W b R \<Longrightarrow> par_star W R a c \<Longrightarrow>
   par_star W R b c \<Longrightarrow> sem_eq W R a b"
  by (auto simp: sem_eq_def)

lemma sem_eqE:
  assumes "sem_eq W R a b"
  obtains c where "roleing W a R" "roleing W b R" "par_star W R a c" "par_star W R b c"
  using assms by (auto simp: sem_eq_def)

lemma sem_eq_refl: "roleing W a R \<Longrightarrow> sem_eq W R a a"
  by (auto simp: sem_eq_def)

lemma sem_eq_sym: "sem_eq W R a b \<Longrightarrow> sem_eq W R b a"
  by (auto simp: sem_eq_def)

lemma sem_eq_trans:
  assumes ab: "sem_eq W R a b" and bc: "sem_eq W R b c"
  shows "sem_eq W R a c"
proof -
  from ab obtain p where A: "roleing W a R" and AP: "par_star W R a p" and BP: "par_star W R b p"
    by (rule sem_eqE)
  from bc obtain q where C: "roleing W c R" and BQ: "par_star W R b q" and CQ: "par_star W R c q"
    by (rule sem_eqE)
  from par_star_diamond[OF BP BQ] obtain t where pt: "par_star W R p t" and qt: "par_star W R q t" by blast
  show ?thesis by (rule sem_eqI[OF A C rtranclp_trans[OF AP pt] rtranclp_trans[OF CQ qt]])
qed

lemma sem_eq_par:
  "Par W a b R \<Longrightarrow> sem_eq W R a b"
  by (intro sem_eqI[where c=b]) (auto intro: par_source par_target_refl r_into_rtranclp)

lemma par_star_widen:
  "par_star W R a b \<Longrightarrow> SubRole R S \<Longrightarrow> par_star W S a b"
  by (induction rule: rtranclp_induct) (auto intro: rtranclp.rtrancl_into_rtrancl par_widen)

lemma sem_eq_widen:
  assumes "sem_eq W R a b" "SubRole R S"
  shows "sem_eq W S a b"
proof -
  from assms(1) obtain c where c: "roleing W a R" "roleing W b R" "par_star W R a c" "par_star W R b c"
    by (rule sem_eqE)
  show ?thesis by (rule sem_eqI[OF roleing_widen[OF c(1) assms(2)] roleing_widen[OF c(2) assms(2)]
       par_star_widen[OF c(3) assms(2)] par_star_widen[OF c(4) assms(2)]])
qed

lemma sem_eq_context:
  assumes p: "sem_eq W R a b"
    and cong: "\<And>a b. Par W a b R \<Longrightarrow> Par V (f a) (f b) S"
  shows "sem_eq V S (f a) (f b)"
proof -
  from p obtain c where c: "roleing W a R" "roleing W b R" "par_star W R a c" "par_star W R b c"
    by (rule sem_eqE)
  show ?thesis by (rule sem_eqI[OF par_source[OF cong[OF Par_Refl[OF c(1)]]]
     par_source[OF cong[OF Par_Refl[OF c(2)]]]
     closure_map[OF c(3), where f=f and s="\<lambda>a b. Par V a b S", OF cong] closure_map[OF c(4), where f=f and s="\<lambda>a b. Par V a b S", OF cong]])
qed

lemma sem_eq_role:
  "sem_eq W R a b \<Longrightarrow> roleing W a R"
  "sem_eq W R a b \<Longrightarrow> roleing W b R"
  by (simp_all add: sem_eq_def)

lemma sem_eq_app:
  assumes f: "sem_eq W R a b" and u: "sem_eq W (app_role nu R) c d"
  shows "sem_eq W R (a_App a nu c) (a_App b nu d)"
proof -
  have l: "sem_eq W R (a_App a nu c) (a_App b nu c)"
    by (rule sem_eq_context[OF f, where f="\<lambda>t. a_App t nu c"])
       (auto intro: Par_App Par_Refl sem_eq_role[OF u])
  have r: "sem_eq W R (a_App b nu c) (a_App b nu d)"
    by (rule sem_eq_context[OF u, where f="\<lambda>t. a_App b nu t"])
       (auto intro: Par_App Par_Refl sem_eq_role[OF f])
  show ?thesis by (rule sem_eq_trans[OF l r])
qed

lemma sem_eq_capp:
  "sem_eq W R a b \<Longrightarrow> sem_eq W R (a_CApp a g_Triv) (a_CApp b g_Triv)"
  by (rule sem_eq_context[where f="\<lambda>t. a_CApp t g_Triv"]; auto intro: Par_CApp)

lemma sem_eq_cabs:
  "sem_eq W R a b \<Longrightarrow> sem_eq W R (a_UCAbs a) (a_UCAbs b)"
  by (rule sem_eq_context[where f=a_UCAbs]; auto intro: par_cabs_plainI)

lemma close_par:
  assumes p: "Par ((x,Nom)#W) a b R"
  shows "Par ((y,Nom)#W) (open_tm_wrt_tm (term_close 0 x a) (a_Var_f y))
                          (open_tm_wrt_tm (term_close 0 x b) (a_Var_f y)) R"
proof -
  have d: "Par ((y,Nom)#W) (a_Var_f y) (a_Var_f y) Nom"
    by (intro Par_Refl role_leaves) (auto intro: SubRole.NomBot)
  have e: "substitution_context x ((x,Nom)#W) ((y,Nom)#W)"
    by (auto simp: substitution_context_def)
  from par_subst[OF p d e] par_scope[OF p] show ?thesis by (simp add: term_open_close)
qed

lemma close_abs_par:
  "Par ((x,Nom)#W) a b R \<Longrightarrow>
   Par W (a_UAbs rho (term_close 0 x a)) (a_UAbs rho (term_close 0 x b)) R"
  by (rule par_abs_intro[where L="{||}"]; auto intro: close_par)

lemma close_pi_par:
  "Par ((x,Nom)#W) a b R \<Longrightarrow> roleing W A R \<Longrightarrow>
    Par W (a_Pi rho A (term_close 0 x a)) (a_Pi rho A (term_close 0 x b)) R"
  by (rule par_pi_intro[where L="{||}"]; auto intro: close_par Par_Refl)

abbreviation binder_sem_eq where
  "binder_sem_eq W R L a b \<equiv> \<forall>x. x |\<notin>| L \<longrightarrow>
    sem_eq ((x,Nom)#W) R (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"

lemma binder_sem_close:
  assumes "binder_sem_eq W R L a b"
  obtains x where
    "sem_eq ((x,Nom)#W) R (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    "term_close 0 x (open_tm_wrt_tm a (a_Var_f x)) = a"
    "term_close 0 x (open_tm_wrt_tm b (a_Var_f x)) = b"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b"
    using fresh_nat by blast
  then have d: "sem_eq ((x,Nom)#W) R (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    using assms by auto
  have c: "term_close 0 x (open_tm_wrt_tm a (a_Var_f x)) = a"
     "term_close 0 x (open_tm_wrt_tm b (a_Var_f x)) = b"
    using x roleing_term_scope[OF sem_eq_role(1)[OF d]] roleing_term_scope[OF sem_eq_role(2)[OF d]]
    by (auto intro: term_close_open)
  show thesis by (rule that[OF d c])
qed

lemma sem_eq_abs:
  assumes "binder_sem_eq W R L a b"
  shows "sem_eq W R (a_UAbs rho a) (a_UAbs rho b)"
proof -
  from binder_sem_close[OF assms] obtain x where p:
    "sem_eq ((x,Nom)#W) R (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    "term_close 0 x (open_tm_wrt_tm a (a_Var_f x)) = a"
    "term_close 0 x (open_tm_wrt_tm b (a_Var_f x)) = b" by blast
  show ?thesis using sem_eq_context[OF p(1), where f="\<lambda>t. a_UAbs rho (term_close 0 x t)", OF close_abs_par] p(2,3)
    by simp
qed

lemma sem_eq_pi:
  assumes d: "sem_eq W R A A'" and b: "binder_sem_eq W R L B B'"
  shows "sem_eq W R (a_Pi rho A B) (a_Pi rho A' B')"
proof -
  have left: "sem_eq W R (a_Pi rho A B) (a_Pi rho A' B)"
    by (rule sem_eq_context[OF d, where f="\<lambda>t. a_Pi rho t B"],
        rule par_pi_intro[where L=L]; use b in \<open>auto intro: Par_Refl dest: sem_eq_role(1)\<close>)
  from binder_sem_close[OF b] obtain x where p:
    "sem_eq ((x,Nom)#W) R (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    "term_close 0 x (open_tm_wrt_tm B (a_Var_f x)) = B"
    "term_close 0 x (open_tm_wrt_tm B' (a_Var_f x)) = B'" by blast
  have right: "sem_eq W R (a_Pi rho A' B) (a_Pi rho A' B')"
    using sem_eq_context[OF p(1), where f="\<lambda>t. a_Pi rho A' (term_close 0 x t)",
         OF close_pi_par[OF _ sem_eq_role(2)[OF d]]] p(2,3) by simp
  show ?thesis by (rule sem_eq_trans[OF left right])
qed

lemma sem_eq_cpi:
  assumes a: "sem_eq W R a a'" and b: "sem_eq W R b b'"
      and A: "sem_eq W Rep A A'" and B: "sem_eq W S B B'"
  shows "sem_eq W S (a_CPi (Eq a b A R) B) (a_CPi (Eq a' b' A' R) B')"
proof -
  have p: "sem_eq W S (a_CPi (Eq a b A R) B) (a_CPi (Eq a' b A R) B)"
    by (rule sem_eq_context[OF a, where f="\<lambda>t. a_CPi (Eq t b A R) B"])
       (auto intro: par_cpi_plainI Par_Refl sem_eq_role(1)[OF b] sem_eq_role(1)[OF A] sem_eq_role(1)[OF B])
  have q: "sem_eq W S (a_CPi (Eq a' b A R) B) (a_CPi (Eq a' b' A R) B)"
    by (rule sem_eq_context[OF b, where f="\<lambda>t. a_CPi (Eq a' t A R) B"])
       (auto intro: par_cpi_plainI Par_Refl sem_eq_role(2)[OF a] sem_eq_role(1)[OF A] sem_eq_role(1)[OF B])
  have r: "sem_eq W S (a_CPi (Eq a' b' A R) B) (a_CPi (Eq a' b' A' R) B)"
    by (rule sem_eq_context[OF A, where f="\<lambda>t. a_CPi (Eq a' b' t R) B"])
       (auto intro: par_cpi_plainI Par_Refl sem_eq_role(2)[OF a] sem_eq_role(2)[OF b] sem_eq_role(1)[OF B])
  have t: "sem_eq W S (a_CPi (Eq a' b' A' R) B) (a_CPi (Eq a' b' A' R) B')"
    by (rule sem_eq_context[OF B, where f="\<lambda>t. a_CPi (Eq a' b' A' R) t"])
       (auto intro: par_cpi_plainI Par_Refl sem_eq_role(2)[OF a] sem_eq_role(2)[OF b] sem_eq_role(2)[OF A])
  show ?thesis by (rule sem_eq_trans[OF p sem_eq_trans[OF q sem_eq_trans[OF r t]]])
qed

lemma par_pi_open:
  assumes p: "Par W (a_Pi rho A B) (a_Pi rho A' B') R" and u: "Par W u v Nom"
  shows "Par W (open_tm_wrt_tm B u) (open_tm_wrt_tm B' v) R"
proof -
  from par_piD[OF p] obtain L where
    L: "\<forall>x. x |\<notin>| L \<longrightarrow> Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
    by auto
  obtain x where x: "x |\<notin>| L |\<union>| fv_tm_tm_tm B |\<union>| fv_tm_tm_tm B'" using fresh_nat by blast
  with L have b: "Par ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R" by simp
  show ?thesis by (rule par_open_bodies[OF b u]) (use x in auto)
qed

lemma par_star_pi:
  assumes "par_star W R (a_Pi rho A B) t"
  shows "\<exists>C D. t = a_Pi rho C D \<and> par_star W R A C \<and>
       (\<forall>u. roleing W u Nom \<longrightarrow> par_star W R (open_tm_wrt_tm B u) (open_tm_wrt_tm D u))"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step s t)
  from step.IH obtain C D where s: "s = a_Pi rho C D" and ac: "par_star W R A C"
    and bd: "\<forall>u. roleing W u Nom \<longrightarrow> par_star W R (open_tm_wrt_tm B u) (open_tm_wrt_tm D u)" by blast
  from par_piD[OF step.hyps(2)[unfolded s]] obtain E F where t: "t = a_Pi rho E F" and ce: "Par W C E R" by blast
  have df: "\<And>u. roleing W u Nom \<Longrightarrow> Par W (open_tm_wrt_tm D u) (open_tm_wrt_tm F u) R"
    by (rule par_pi_open[OF step.hyps(2)[unfolded s t] Par_Refl])
  from t ac ce bd df show ?case by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

lemma par_star_cpi:
  "par_star W S (a_CPi (Eq a b A R) B) t \<Longrightarrow>
   \<exists>c d C D. t = a_CPi (Eq c d C R) D \<and> par_star W R a c \<and> par_star W R b d
           \<and> par_star W Rep A C \<and> par_star W S B D"
  by (induction rule: rtranclp_induct; blast elim: par_cpiD intro: rtranclp.rtrancl_into_rtrancl)

lemma sem_eq_pi_fst:
  "sem_eq W R (a_Pi rho A B) (a_Pi rho' A' B') \<Longrightarrow> rho = rho' \<and> sem_eq W R A A'"
  by (elim sem_eqE; frule par_star_pi; drule par_star_pi)
     (auto intro: sem_eqI dest: roleing_piD)

lemma sem_eq_pi_snd:
  assumes p: "sem_eq W R (a_Pi rho A B) (a_Pi rho A' B')" and uv: "sem_eq W Nom u v"
  shows "sem_eq W R (open_tm_wrt_tm B u) (open_tm_wrt_tm B' v)"
proof -
  obtain t where j: "roleing W (a_Pi rho A B) R" "roleing W (a_Pi rho A' B') R"
       "par_star W R (a_Pi rho A B) t" "par_star W R (a_Pi rho A' B') t"
    using p by (rule sem_eqE)
  obtain w where k: "roleing W u Nom" "roleing W v Nom" "par_star W Nom u w" "par_star W Nom v w"
    using uv by (rule sem_eqE)
  obtain C D where t: "t = a_Pi rho C D" and body:
     "par_star W R (open_tm_wrt_tm B u) (open_tm_wrt_tm D u)"
     "par_star W R (open_tm_wrt_tm B' v) (open_tm_wrt_tm D v)"
    using par_star_pi[OF j(3)] par_star_pi[OF j(4)] k(1,2) by auto
  have dst: "roleing W (a_Pi rho C D) R"
    using par_star_role[OF j(3,1)] unfolding t .
  have u: "roleing W (open_tm_wrt_tm B u) R" and v: "roleing W (open_tm_wrt_tm B' v) R"
    by (rule par_source, rule par_pi_open[OF Par_Refl[OF j(1)] Par_Refl[OF k(1)]],
        rule par_source, rule par_pi_open[OF Par_Refl[OF j(2)] Par_Refl[OF k(2)]])
  have lift: "\<And>a b. Par W a b Nom \<Longrightarrow> Par W (open_tm_wrt_tm D a) (open_tm_wrt_tm D b) R"
    by (rule par_pi_open[OF Par_Refl[OF dst]])
  from k(3) have ujoin: "par_star W R (open_tm_wrt_tm D u) (open_tm_wrt_tm D w)"
    by (induction rule: rtranclp_induct) (auto intro: lift rtranclp.rtrancl_into_rtrancl)
  from k(4) have vjoin: "par_star W R (open_tm_wrt_tm D v) (open_tm_wrt_tm D w)"
    by (induction rule: rtranclp_induct) (auto intro: lift rtranclp.rtrancl_into_rtrancl)
  show ?thesis by (rule sem_eqI[OF u v rtranclp_trans[OF body(1) ujoin] rtranclp_trans[OF body(2) vjoin]])
qed

lemma cpi_body_role:
  "roleing W (a_CPi (Eq a b A R) B) S \<Longrightarrow> roleing W B S"
  by (metis par_cpiD par_source Par_Refl)

lemma sem_eq_cpi_components:
  assumes "sem_eq W S (a_CPi (Eq a b A R) B) (a_CPi (Eq a' b' A' R') B')"
  shows "R = R' \<and> sem_eq W R a a' \<and> sem_eq W R b b' \<and> sem_eq W Rep A A' \<and> sem_eq W S B B'"
proof -
  from assms obtain t where r:
     "roleing W (a_CPi (Eq a b A R) B) S" "roleing W (a_CPi (Eq a' b' A' R') B') S"
     "par_star W S (a_CPi (Eq a b A R) B) t" "par_star W S (a_CPi (Eq a' b' A' R') B') t"
    by (rule sem_eqE)
  from par_star_cpi[OF r(3)] par_star_cpi[OF r(4)] r(1,2)
  show ?thesis by (auto dest: roleing_cpiD cpi_body_role intro: sem_eqI)
qed

lemma case_path_unmatched:
  "CasePath R a F \<Longrightarrow> \<not> subtm_pattern_agree a FixPat"
  by (erule CasePath.cases) (auto simp: signature_ax toplevel_def SubRole.NomBot)

lemma value_path_of_case: "CasePath R a F \<Longrightarrow> ValuePath a F"
  by (erule CasePath.cases) auto

inductive_cases value_path_appE: "ValuePath (a_App f nu u) F"
inductive_cases value_path_cappE: "ValuePath (a_CApp f g_Triv) F"

lemma case_path_appD:
  assumes p: "Par W (a_App f nu u) t R" and q: "CasePath R (a_App f nu u) F"
  obtains g v where "t = a_App g nu v" "Par W f g R" "Par W u v (app_role nu R)"
proof -
  from value_path_of_case[OF q] have vf: "ValuePath f F" and lc: "lc_tm u"
    by (cases rule: ValuePath.cases; auto)+
  have un: "\<not> subtm_pattern_agree f FixPat"
    using case_path_unmatched[OF q] lc by (blast intro: subtm_pattern_agree_App)
  show thesis
    using p
  proof (cases rule: par_app_cases)
    case App
    show thesis by (rule that[OF App(3,1,2)])
  next
    case Beta
    then show thesis using value_path_par[OF vf un] by fastforce
  next
    case Fix
    from Fix q show thesis using case_path_unmatched
      by (metis fix_full roleing_term_scope par_source term_scope_lc subtm_pattern_agree_Base)
  qed
qed

lemma case_path_cappD:
  assumes p: "Par W (a_CApp f g_Triv) t R" and q: "CasePath R (a_CApp f g_Triv) F"
  obtains g where "t = a_CApp g g_Triv" "Par W f g R"
proof -
  from value_path_of_case[OF q] have vf: "ValuePath f F"
    by (cases rule: ValuePath.cases) auto
  have un: "\<not> subtm_pattern_agree f FixPat"
    using case_path_unmatched[OF q] by (blast intro: subtm_pattern_agree_CAppp)
  from p show thesis
  proof (cases rule: par_capp_cases)
    case App
    show thesis by (rule that[OF App(2,1)])
  next
    case Beta
    from value_path_par[OF vf un Beta(1)] show thesis by simp
  qed
qed

lemma case_path_star:
  "par_star W R a b \<Longrightarrow> CasePath R a F \<Longrightarrow> CasePath R b F"
  by (induction rule: rtranclp_induct) (auto intro: case_path_par rigid_spine_case)

lemma par_star_appD:
  assumes "par_star W R (a_App f nu u) t" "CasePath R (a_App f nu u) F"
  shows "\<exists>g v. t = a_App g nu v \<and> par_star W R f g \<and> par_star W (app_role nu R) u v"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step s t)
  from step.IH[OF step.prems] obtain g v where p:
    "s = a_App g nu v" "par_star W R f g" "par_star W (app_role nu R) u v" by blast
  from case_path_appD[OF step.hyps(2)[unfolded p(1)] case_path_star[OF step.hyps(1) step.prems, unfolded p(1)]]
  obtain h w where "t = a_App h nu w" "Par W g h R" "Par W v w (app_role nu R)" by blast
  then show ?case using p by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

lemma par_star_cappD:
  assumes "par_star W R (a_CApp f g_Triv) t" "CasePath R (a_CApp f g_Triv) F"
  shows "\<exists>g. t = a_CApp g g_Triv \<and> par_star W R f g"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step s t)
  from step.IH[OF step.prems] obtain g where p: "s = a_CApp g g_Triv" "par_star W R f g" by blast
  from case_path_cappD[OF step.hyps(2)[unfolded p(1)] case_path_star[OF step.hyps(1) step.prems, unfolded p(1)]]
  obtain h where "t = a_CApp h g_Triv" "Par W g h R" by blast
  then show ?case using p by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

lemma sem_eq_app_proj:
  "sem_eq W R (a_App f nu u) (a_App g nu v) \<Longrightarrow>
    CasePath R (a_App f nu u) F \<Longrightarrow> CasePath R (a_App g nu v) F \<Longrightarrow>
    sem_eq W R f g \<and> sem_eq W (app_role nu R) u v"
  by (elim sem_eqE)
     (auto dest!: roleing_app_parts elim!: par_star_appD[THEN exE] intro: sem_eqI)

lemma sem_eq_capp_proj:
  "sem_eq W R (a_CApp f g_Triv) (a_CApp g g_Triv) \<Longrightarrow>
    CasePath R (a_CApp f g_Triv) F \<Longrightarrow> CasePath R (a_CApp g g_Triv) F \<Longrightarrow> sem_eq W R f g"
  by (elim sem_eqE)
     (auto dest!: par_star_cappD elim: roleing_cappE intro: sem_eqI)

lemma good_term:
  "Good G D \<Longrightarrow> Good ((x,Tm A)#G) D"
proof -
  assume good: "Good G D"
  show ?thesis unfolding Good_def
  proof (intro allI impI)
    fix c a b T R assume h: "binds c (Co (Eq a b T R)) ((x,Tm A)#G)" "c |\<in>| D"
    from h(1) have b: "binds c (Co (Eq a b T R)) G" by simp
    from good[unfolded Good_def, rule_format, OF b h(2)] obtain t where p: "Par (ctx_nom G) a t R" "Par (ctx_nom G) b t R"
      by blast
    show "\<exists>t. Par (ctx_nom ((x,Tm A)#G)) a t R \<and> Par (ctx_nom ((x,Tm A)#G)) b t R"
      using par_weaken[OF p(1), of "(x,Nom)#ctx_nom G"] par_weaken[OF p(2), of "(x,Nom)#ctx_nom G"] by auto
  qed
qed

lemma good_co:
  assumes "Good G D" "c |\<notin>| D"
  shows "Good ((c,Co phi)#G) D"
proof (unfold Good_def, intro allI impI)
  fix d a b T R
  assume b: "binds d (Co (Eq a b T R)) ((c,Co phi)#G)" and d: "d |\<in>| D"
  from b d assms(2) have "binds d (Co (Eq a b T R)) G" by auto
  from assms(1)[unfolded Good_def, rule_format, OF this d]
  show "parallel_join (ctx_nom ((c,Co phi)#G)) R a b" by simp
qed

lemma good_assumption:
  "Good G D \<Longrightarrow> binds c (Co (Eq a b A R)) G \<Longrightarrow> c |\<in>| D \<Longrightarrow> sem_eq (ctx_nom G) R a b"
  unfolding Good_def sem_eq_def by (blast intro: par_source r_into_rtranclp)

lemma ctx_nom_roles: "(x,r) \<in> set (ctx_nom G) \<Longrightarrow> r = Nom"
  by (induction G rule: ctx_nom.induct) auto

lemma roleing_nom_context:
  "roleing W a R \<Longrightarrow> (\<forall>x r. (x,r) \<in> set W \<longrightarrow> r = Nom) \<Longrightarrow> roleing W a S"
proof (induction arbitrary: S rule: roleing.induct)
  case (role_a_Abs L W a R rho)
  show ?case by (rule roleing.role_a_Abs[where L=L]) (use role_a_Abs in auto)
next
  case (role_a_Pi W A R L B rho)
  show ?case by (rule roleing.role_a_Pi[where L=L]) (use role_a_Pi in auto)
next
  case (role_a_CAbs L W a R)
  show ?case by (rule roleing.role_a_CAbs[where L=L]) (use role_a_CAbs in auto)
next
  case (role_a_CPi W a R1 b A L B R)
  show ?case by (rule roleing.role_a_CPi[where L=L]) (use role_a_CPi in auto)
qed (auto simp: param_def intro: roleing.intros SubRole.NomBot)

lemma roleing_ctx_change:
  "roleing (ctx_nom G) a R \<Longrightarrow> roleing (ctx_nom G) a S"
  by (blast intro: roleing_nom_context ctx_nom_roles)

lemma typed_at_role:
  "Typing G a A \<Longrightarrow> roleing (ctx_nom G) a R"
  by (rule roleing_ctx_change[OF Typing_role])

lemma role_pi_open:
  "roleing W (a_Pi rho A B) R \<Longrightarrow> roleing W u Nom \<Longrightarrow> roleing W (open_tm_wrt_tm B u) R"
  by (rule par_source[OF par_pi_open[OF Par_Refl Par_Refl]])

lemma role_co_inert:
  "roleing W (open_tm_wrt_co a (g_Var_f x)) R \<Longrightarrow> roleing W a R"
  by (rule par_source[OF co_open_par[OF Par_Refl]])

lemma role_co_open:
  "roleing W a R \<Longrightarrow> roleing W (open_tm_wrt_co a g) R"
  by (simp add: roleing_term_scope term_scope_co_closed[where n=0])

lemma role_cpi_plain:
  assumes a: "roleing W a R" and b: "roleing W b R" and A: "roleing W A Rep" and B: "roleing W B S"
  shows "roleing W (a_CPi (Eq a b A R) B) S"
  by (rule roleing.role_a_CPi[where L="{||}", OF a b A]) (auto intro: role_co_open B)

lemma wff_role_cpi:
  assumes wf: "PropWff G phi" and b: "roleing (ctx_nom G) B S"
  shows "roleing (ctx_nom G) (a_CPi phi B) S"
proof -
  obtain a1 a2 A R where p: "phi = Eq a1 a2 A R" by (cases phi) simp
  from Wff_role[rule_format, OF wf p] have roles:
    "roleing (ctx_nom G) a1 Nom" "roleing (ctx_nom G) a2 Nom" "roleing (ctx_nom G) A Nom"
    by auto
  show ?thesis unfolding p by (rule role_cpi_plain[OF roleing_ctx_change[OF roles(1)]
       roleing_ctx_change[OF roles(2)] roleing_ctx_change[OF roles(3)] b])
qed

lemma sem_co_inert:
  assumes p: "sem_eq W R (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
  shows "sem_eq W R a b"
proof -
  have "term_scope 0 a" "term_scope 0 b"
    using roleing_term_scope[OF sem_eq_role(1)[OF p]] roleing_term_scope[OF sem_eq_role(2)[OF p]] by simp_all
  with p show ?thesis by (simp add: term_scope_co_closed[where n=0])
qed

lemma sem_co_open:
  assumes p: "sem_eq W R a b"
  shows "sem_eq W R (open_tm_wrt_co a g) (open_tm_wrt_co b g)"
  using roleing_term_scope[OF sem_eq_role(1)[OF p]] roleing_term_scope[OF sem_eq_role(2)[OF p]] p
  by (simp add: term_scope_co_closed[where n=0])

fun sort_role :: "role_context \<Rightarrow> f_sort \<Rightarrow> bool" where
  "sort_role W (Tm A) = roleing W A Rep"
| "sort_role W (Co (Eq a b A R)) = roleing W A Rep"

lemma sort_role_weaken:
  assumes "sort_role W s" "set W \<subseteq> set V"
  shows "sort_role V s"
proof (cases s)
  case (Tm A)
  with assms show ?thesis by (auto intro: roleing_weaken[where W=W])
next
  case (Co phi)
  obtain a b A R where p: "phi = Eq a b A R" by (cases phi) simp
  from assms show ?thesis unfolding Co p by (auto intro: roleing_weaken[where W=W])
qed

fun sem_iso :: "role_context \<Rightarrow> f_constraint \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "sem_iso W (Eq a b A R) (Eq a' b' A' R') =
    (R = R' \<and> sem_eq W R a a' \<and> sem_eq W R b b' \<and> sem_eq W Rep A A')"

lemma sem_eq_star: "sem_eq W R a_Star a_Star"
  by (rule sem_eq_refl) (rule role_leaves)

lemma sem_eq_bullet: "sem_eq W R a_Bullet a_Bullet"
  by (rule sem_eq_refl) (rule role_leaves)

lemma semantic_wff:
  "PropWff G phi \<Longrightarrow> True"
and semantic_type:
  "Typing G a A \<Longrightarrow> roleing (ctx_nom G) A Rep"
and semantic_iso:
  "Iso G D phi psi \<Longrightarrow> Good G D \<longrightarrow> sem_iso (ctx_nom G) phi psi"
and semantic_equality:
  "DefEq G D a b A R \<Longrightarrow> Good G D \<longrightarrow> sem_eq (ctx_nom G) R a b \<and> roleing (ctx_nom G) A Rep"
and semantic_context:
  "Ctx G \<Longrightarrow> \<forall>x s. binds x s G \<longrightarrow> sort_role (ctx_nom G) s"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Abs L A G a B rho)

  show ?case by (rule roleing.role_a_Pi[where L=L])
    (use E_Abs in \<open>auto intro: typed_at_role\<close>)
next
  case (E_CAbs L phi G a B)

  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  with E_CAbs have "roleing (ctx_nom G) (open_tm_wrt_co B (g_Var_f x)) Rep" by simp
  with E_CAbs show ?case by (auto intro: wff_role_cpi role_co_inert)
next
  case (E_Var G x A)

  then have "sort_role (ctx_nom G) (Tm A)" by blast
  then show ?case by simp
next
  case (E_Assn G c a b A R D)

  then have "sort_role (ctx_nom G) (Co (Eq a b A R))" by blast
  with E_Assn show ?case by (auto intro: good_assumption)
next
  case (E_ConsTm G A x)

  then show ?case by (auto intro: sort_role_weaken[where W="ctx_nom G"] roleing_weaken[where W="ctx_nom G"] typed_at_role)
next
  case (E_ConsCo G phi c)

  obtain a b A R where ph: "phi = Eq a b A R" by (cases phi) simp
  from E_ConsCo Wff_role[rule_format, OF E_ConsCo.hyps(2) ph] show ?case
    unfolding ph by (auto intro: roleing_ctx_change)
next
  case (E_CPiFst G D a1 a2 A R1 B1 b1 b2 B R2 B2 R')

  then show ?case by (auto dest: sem_eq_cpi_components)
next
  case (E_PiCong G D A1 A2 R' L B1 B2 rho)

  show ?case
  proof
    assume good: "Good G D"
    have dom: "sem_eq (ctx_nom G) R' A1 A2" using good E_PiCong by blast
    have body: "binder_sem_eq (ctx_nom G) R' L B1 B2"
      using good_term[OF good] E_PiCong by fastforce
    show "sem_eq (ctx_nom G) R' (a_Pi rho A1 B1) (a_Pi rho A2 B2) \<and> roleing (ctx_nom G) a_Star Rep"
      by (simp add: sem_eq_pi[OF dom body] role_leaves)
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B R' rho)

  show ?case
  proof
    assume good: "Good G D"
    have body: "binder_sem_eq (ctx_nom G) R' L b1 b2"
      using good_term[OF good] E_AbsCong by fastforce
    have body_role: "\<forall>x. x |\<notin>| L \<longrightarrow>
        roleing ((x,Nom)#ctx_nom G) (open_tm_wrt_tm B (a_Var_f x)) Rep"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| L"
      have good_x: "Good ([(x,Tm A1)]@G) D" using good_term[OF good, of x A1] by simp
      from E_AbsCong.IH(1)[rule_format, OF x, THEN conjunct2, rule_format, OF good_x]
      show "roleing ((x,Nom)#ctx_nom G) (open_tm_wrt_tm B (a_Var_f x)) Rep" by simp
    qed
    have ar: "roleing (ctx_nom G) A1 Rep" using E_AbsCong by (blast intro: typed_at_role)
    have dom: "roleing (ctx_nom G) (a_Pi rho A1 B) Rep"
      by (rule roleing.role_a_Pi[where L=L, OF ar]; use body_role in simp)
    show "sem_eq (ctx_nom G) R' (a_UAbs rho b1) (a_UAbs rho b2) \<and> roleing (ctx_nom G) (a_Pi rho A1 B) Rep"
      using sem_eq_abs[OF body] dom by blast
  qed
next
  case (E_CPiCong G D a1 b1 A1 R a2 b2 A2 L A B R')

  show ?case
  proof
    assume good: "Good G D"
    have iso: "sem_iso (ctx_nom G) (Eq a1 b1 A1 R) (Eq a2 b2 A2 R)" using good E_CPiCong by blast
    obtain x where x: "x |\<notin>| L |\<union>| D" using fresh_nat by blast
    from good_co[OF good, of x "Eq a1 b1 A1 R"] E_CPiCong x
    have "sem_eq (ctx_nom G) R' (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))" by force
    with iso show "sem_eq (ctx_nom G) R' (a_CPi (Eq a1 b1 A1 R) A) (a_CPi (Eq a2 b2 A2 R) B) \<and>
       roleing (ctx_nom G) a_Star Rep" by (auto intro: sem_co_inert sem_eq_cpi role_leaves)
  qed
next
  case (E_CAbsCong L phi G D a b B R)

  show ?case
  proof
    assume good: "Good G D"
    obtain x where x: "x |\<notin>| L |\<union>| D" using fresh_nat by blast
    from good_co[OF good, of x phi] E_CAbsCong x
    have "sem_eq (ctx_nom G) R (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
      "roleing (ctx_nom G) (open_tm_wrt_co B (g_Var_f x)) Rep" by force+
    then show "sem_eq (ctx_nom G) R (a_UCAbs a) (a_UCAbs b) \<and> roleing (ctx_nom G) (a_CPi phi B) Rep"
      using E_CAbsCong by (auto intro: sem_eq_cabs sem_co_inert wff_role_cpi role_co_inert)
  qed
next
  case (E_LeftRel R' a R1 b F a' b' G A B D)

  then show ?case by (auto dest: sem_eq_app_proj)
next
  case (E_LeftIrrel R' a F a' G A B b b' D)

  then show ?case by (auto dest: sem_eq_app_proj)
next
  case (E_Right R2 a R1 b F a' b' G A B D)

  then show ?case by (auto dest: sem_eq_app_proj simp: param_def)
next
  case (E_CLeft R' a F a' G a1 a2 A R1 B D)

  then show ?case by (auto dest: sem_eq_capp_proj)
next
  case (E_AppCong G D a1 b1 A B R' a2 b2)

  then show ?case by (auto intro: role_pi_open sem_eq_app dest: sem_eq_role simp: param_def)
next
  case (E_TAppCong G D a1 b1 A B R' a2 b2 R Rs)

  then show ?case by (auto intro: role_pi_open sem_eq_app elim: roleing_ctx_change dest: sem_eq_role simp: param_def)
next
  case (E_IAppCong G D a1 b1 A B R a)

  then show ?case by (auto intro: role_pi_open sem_eq_app sem_eq_bullet typed_at_role)
next
  case (E_CAppCong G D a1 b1 a b A R B R')

  then show ?case by (auto intro: sem_eq_capp role_co_open cpi_body_role)
next
  case (E_CPiSnd G D a1 a2 A R B1 a1' a2' A' R' B2 R0)

  then show ?case by (auto intro: sem_co_open role_leaves dest: sem_eq_cpi_components)
next
  case (E_IsoConv G D A B R0 a b R)

  have t: "roleing (ctx_nom G) a R" "roleing (ctx_nom G) b R"
  proof -
    have nom: "roleing (ctx_nom G) a Nom" "roleing (ctx_nom G) b Nom"
      using Wff_role[rule_format, OF E_IsoConv.hyps(2) refl] by simp_all
    show "roleing (ctx_nom G) a R" "roleing (ctx_nom G) b R"
      by (rule roleing_ctx_change[OF nom(1)]) (rule roleing_ctx_change[OF nom(2)])
  qed
  show ?case
  proof
    assume good: "Good G D"
    have e: "sem_eq (ctx_nom G) R0 A B" using E_IsoConv good by blast
    show "sem_iso (ctx_nom G) (Eq a b A R) (Eq a b B R)"
      using sem_eq_refl[OF t(1)] sem_eq_refl[OF t(2)] sem_eq_widen[OF e SubRole.RepTop] by simp
  qed
next
  case E_Cast
  then show ?case
    by (auto intro: sem_eq_trans sem_eq_sym dest: sem_eq_role split: f_constraint.splits)
qed (auto intro: sem_eq_refl typed_at_role role_leaves sem_eq_sym sem_eq_trans sem_eq_widen
          sem_eq_par beta_to_par[rule_format] role_pi_open role_co_open cpi_body_role
          sem_eq_pi_snd roleing_weaken
          dest: sem_eq_pi_fst sem_eq_role)

datatype type_head = HeadStar | HeadPi relflag | HeadCPi

fun head_of_type :: "tm \<Rightarrow> type_head option" where
  "head_of_type a_Star = Some HeadStar"
| "head_of_type (a_Pi rho A B) = Some (HeadPi rho)"
| "head_of_type (a_CPi phi B) = Some HeadCPi"
| "head_of_type _ = None"

fun head_matches :: "type_head \<Rightarrow> tm \<Rightarrow> bool" where
  "head_matches HeadStar a = True"
| "head_matches (HeadPi rho) a = (\<exists>b. a = a_UAbs rho b)"
| "head_matches HeadCPi a = (\<exists>b. a = a_UCAbs b)"

lemma parallel_type_head:
  assumes p: "Par W A B R" and h: "head_of_type A = Some h"
  shows "head_of_type B = Some h"
  using p h
proof (cases A)
  case (a_CPi phi C)
  obtain a b T S where phi: "phi = Eq a b T S" by (cases phi) simp
  from p[unfolded a_CPi phi] obtain a' b' T' C' where "B = a_CPi (Eq a' b' T' S) C'"
    by (elim par_cpiD) blast
  with h a_CPi show ?thesis by simp
qed (auto dest: par_leaf_star elim!: par_piD)

lemma closure_type_head:
  "par_star W R A B \<Longrightarrow> head_of_type A = Some h \<Longrightarrow> head_of_type B = Some h"
  by (induction rule: rtranclp_induct) (auto intro: parallel_type_head)

lemma sem_eq_head:
  "sem_eq W R A B \<Longrightarrow> head_of_type A = Some h \<Longrightarrow> head_of_type B = Some k \<Longrightarrow> h = k"
  by (metis sem_eqE closure_type_head option.inject)


lemma typed_value_head:
  "Typing G a A \<Longrightarrow>
    \<forall>R. Value R a \<longrightarrow> Good G (ctx_dom G) \<longrightarrow> (\<exists>F. ValuePath a F) \<or>
      (\<exists>T h. head_of_type T = Some h \<and> head_matches h a \<and> sem_eq (ctx_nom G) Rep T A)"
proof (induction rule: typing_induct)
  case E_Star
  have "head_of_type a_Star = Some HeadStar \<and> head_matches HeadStar a_Star" by simp
  from this sem_eq_star show ?case by blast
next
  case (E_Pi L A G B rho)
  have "head_of_type a_Star = Some HeadStar \<and> head_matches HeadStar (a_Pi rho A B)" by simp
  from this sem_eq_star show ?case by blast
next
  case (E_CPi L phi G B)
  have "head_of_type a_Star = Some HeadStar \<and> head_matches HeadStar (a_CPi phi B)" by simp
  from this sem_eq_star show ?case by blast
next
  case (E_Abs L A G a B rho)
  have t: "Typing G (a_UAbs rho a) (a_Pi rho A B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[where L=L]) (use E_Abs in auto)
  have "head_of_type (a_Pi rho A B) = Some (HeadPi rho) \<and> head_matches (HeadPi rho) (a_UAbs rho a)" by simp
  from this sem_eq_refl[OF semantic_type[OF t]] show ?case by blast
next
  case (E_CAbs L phi G a B)
  have t: "Typing G (a_UCAbs a) (a_CPi phi B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[where L=L]) (use E_CAbs in auto)
  have "head_of_type (a_CPi phi B) = Some HeadCPi \<and> head_matches HeadCPi (a_UCAbs a)" by simp
  from this sem_eq_refl[OF semantic_type[OF t]] show ?case by blast
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix R assume v: "Value R a" and good: "Good G (ctx_dom G)"
    have e: "sem_eq (ctx_nom G) Rep A B" using semantic_equality[OF E_Conv.hyps(2)] good by blast
    from E_Conv.IH(1)[rule_format, OF v good] show "(\<exists>F. ValuePath a F) \<or>
      (\<exists>T h. head_of_type T = Some h \<and> head_matches h a \<and> sem_eq (ctx_nom G) Rep T B)"
      using sem_eq_trans[OF _ e] by blast
  qed
qed (fastforce elim: Value.cases dest: value_path_of_case)+

lemma canonical_pi:
  assumes t: "Typing G a (a_Pi rho A B)" and v: "Value R a" and good: "Good G (ctx_dom G)"
  shows "(\<exists>b. a = a_UAbs rho b) \<or> (\<exists>F. ValuePath a F)"
  using typed_value_head[rule_format, OF t v good]
proof
  assume "\<exists>F. ValuePath a F"
  then show ?thesis by blast
next
  assume "\<exists>T h. head_of_type T = Some h \<and> head_matches h a \<and> sem_eq (ctx_nom G) Rep T (a_Pi rho A B)"
  then obtain T h where h: "head_of_type T = Some h" "head_matches h a" "sem_eq (ctx_nom G) Rep T (a_Pi rho A B)"
    by blast
  have k: "head_of_type (a_Pi rho A B) = Some (HeadPi rho)" by simp
  from h(2) sem_eq_head[OF h(3,1) k] show ?thesis by auto
qed

lemma canonical_cpi:
  assumes t: "Typing G a (a_CPi phi B)" and v: "Value R a" and good: "Good G (ctx_dom G)"
  shows "(\<exists>b. a = a_UCAbs b) \<or> (\<exists>F. ValuePath a F)"
  using typed_value_head[rule_format, OF t v good]
proof
  assume "\<exists>F. ValuePath a F"
  then show ?thesis by blast
next
  assume "\<exists>T h. head_of_type T = Some h \<and> head_matches h a \<and> sem_eq (ctx_nom G) Rep T (a_CPi phi B)"
  then obtain T h where h: "head_of_type T = Some h" "head_matches h a" "sem_eq (ctx_nom G) Rep T (a_CPi phi B)"
    by blast
  have k: "head_of_type (a_CPi phi B) = Some HeadCPi" by simp
  from h(2) sem_eq_head[OF h(3,1) k] show ?thesis by auto
qed

lemma good_term_full:
  assumes "Good G (ctx_dom G)"
  shows "Good ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G))"
proof -
  have p: "Good ((x,Tm A)#G) (ctx_dom G)" by (rule good_term[OF assms])
  show ?thesis unfolding Good_def
  proof (intro allI impI)
    fix c a b T R assume h: "binds c (Co (Eq a b T R)) ((x,Tm A)#G)"
      and "c |\<in>| ctx_dom ((x,Tm A)#G)"
    from h have b: "binds c (Co (Eq a b T R)) G" by simp
    show "parallel_join (ctx_nom ((x,Tm A)#G)) R a b"
      by (rule p[unfolded Good_def, rule_format, OF h binds_in_domain[OF b]])
  qed
qed

lemma irrelevant_smaller:
  "irrelevant G D a \<Longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a \<Longrightarrow> irrelevant G D b"
  by (auto simp: irrelevant_def fsubset_iff)

lemma submatch_reduces:
  "subtm_pattern_agree a FixPat \<Longrightarrow> \<exists>b. reduction_in_one a b R"
proof (induction a "FixPat" rule: subtm_pattern_agree.induct)
  case (subtm_pattern_agree_Base a)
  then obtain q k where "a = fix_call q k" "lc_tm q" "lc_tm k" using fix_full by blast
  then show ?case by (auto intro: E_Prim beta_fix)
qed (auto intro: Beta_reduction_in_one_reduction.intros)

lemma value_path_progress:
  assumes p: "ValuePath a F"
  shows "Value R a \<or> (\<exists>b. reduction_in_one a b R)"
proof -
  have F: "F = Fix" using p by (induction rule: ValuePath.induct) (auto simp: toplevel_def)
  have b: "binds F (Ax FixPat FixDef FixTy Nom [Nom]) toplevel" unfolding F by (simp add: toplevel_def)
  show ?thesis
  proof (cases "subtm_pattern_agree a FixPat")
    case True
    then show ?thesis by (blast dest: submatch_reduces)
  next
    case False
    from CasePath.CasePath_UnMatch[OF p b False] show ?thesis by (blast intro: Value.Value_Path)
  qed
qed

lemma role_uses_valuepath:
  "RolePath a Rs \<Longrightarrow> \<exists>F. ValuePath a F"
  by (induction rule: RolePath.induct) (auto intro: ValuePath.intros lc_a_Bullet)

lemma constraint_lc:
  assumes "PropWff G phi"
  shows "lc_constraint phi"
  using Wff_scope[OF assms] by (cases phi) (auto intro!: lc_Eq term_scope_lc)

lemma typing_progress:
  "Typing G a A \<Longrightarrow> \<forall>R. irrelevant G (ctx_dom G) a \<longrightarrow> Value R a \<or> (\<exists>b. reduction_in_one a b R)"
proof (induction rule: typing_induct)
  case (E_Abs L A G a B rho)
  have src: "Typing G (a_UAbs rho a) (a_Pi rho A B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[where L=L]) (use E_Abs in auto)
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_UAbs rho a)"
    show "Value R (a_UAbs rho a) \<or> (\<exists>b. reduction_in_one (a_UAbs rho a) b R)"
    proof (cases rho)
      case Rel
      then show ?thesis using Typing_lc(1)[OF src] by (auto intro: Value.Value_UAbsRel)
    next
      case Irrel
      have sc1: "term_scope 1 a" using Typing_scope[OF src] by simp
      have sc: "term_scope 0 a"
        using Irrel E_Abs sc1 by (intro irrelevant_binder_closed[where L=L]) auto
      have ope: "\<And>x. open_tm_wrt_tm a (a_Var_f x) = a" by (rule term_scope0_open_closed[OF sc])
      obtain x where x: "x |\<notin>| L |\<union>| fv_tm_tm_tm a" using fresh_nat by blast
      have irr': "irrelevant ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) a"
        using x irr good_term_full[where x=x and A=A] by (auto simp: irrelevant_def)
      have ta: "Typing ((x,Tm A)#G) a (open_tm_wrt_tm B (a_Var_f x))"
        using E_Abs x by (auto simp: ope)
      from E_Abs x irr' have "Value R a \<or> (\<exists>b. reduction_in_one a b R)" by (auto simp: ope)
      then show ?thesis
      proof
        assume "Value R a"
        then show ?thesis unfolding Irrel by (auto intro!: Value.Value_UAbsIrrel[where L="{||}"] simp: ope)
      next
        assume "\<exists>b. reduction_in_one a b R"
        then obtain b where b: "reduction_in_one a b R" by blast
        have scb: "term_scope 0 b"
          using par_scope[OF step_to_par[rule_format, OF b typed_at_role[OF ta]]] by blast
        have "reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel b) R"
          by (rule E_AbsTerm[where L="{||}"]) (simp add: ope b term_scope0_open_closed[OF scb])
        then show ?thesis unfolding Irrel by blast
      qed
    qed
  qed
next
  case (E_App G f A B u)
  have ft: "Typing G f (a_Pi Rel A B)" using E_App by blast
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_App f (Rho Rel) u)"
    have sub: "irrelevant G (ctx_dom G) f" using irr by (auto intro: irrelevant_smaller simp: fsubset_iff)
    from E_App.IH(1) sub have "Value R f \<or> (\<exists>b. reduction_in_one f b R)" by blast
    then show "Value R (a_App f (Rho Rel) u) \<or> (\<exists>b. reduction_in_one (a_App f (Rho Rel) u) b R)"
    proof
      assume V: "Value R f"
      have good: "Good G (ctx_dom G)" using irr by (simp add: irrelevant_def)
      from canonical_pi[OF ft V good] show ?thesis
      proof
        assume "\<exists>a0. f = (a_UAbs Rel a0)"
        then obtain a0 where sh: "f = (a_UAbs Rel a0)" by blast
        show ?thesis unfolding sh using Typing_lc(1)[OF E_App.hyps(2)] V[unfolded sh]
          by (blast intro: E_Prim Beta_AppAbs)
      next
        assume "\<exists>F. ValuePath f F"
        then obtain F where p: "ValuePath f F" by blast
        show ?thesis by (rule value_path_progress[OF ValuePath.ValuePath_App[OF Typing_lc(1)[OF E_App.hyps(2)] p]])
      qed
    next
      assume "\<exists>b. reduction_in_one f b R"
      then show ?thesis using Typing_lc(1)[OF E_App.hyps(2)] by (blast intro: E_AppLeft)
    qed
  qed
next
  case (E_IApp G f A B u)
  have ft: "Typing G f (a_Pi Irrel A B)" using E_IApp by blast
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_App f (Rho Irrel) a_Bullet)"
    have sub: "irrelevant G (ctx_dom G) f" using irr by (auto intro: irrelevant_smaller simp: fsubset_iff)
    from E_IApp.IH(1) sub have "Value R f \<or> (\<exists>b. reduction_in_one f b R)" by blast
    then show "Value R (a_App f (Rho Irrel) a_Bullet) \<or> (\<exists>b. reduction_in_one (a_App f (Rho Irrel) a_Bullet) b R)"
    proof
      assume V: "Value R f"
      have good: "Good G (ctx_dom G)" using irr by (simp add: irrelevant_def)
      from canonical_pi[OF ft V good] show ?thesis
      proof
        assume "\<exists>a0. f = (a_UAbs Irrel a0)"
        then obtain a0 where sh: "f = (a_UAbs Irrel a0)" by blast
        show ?thesis unfolding sh using lc_a_Bullet V[unfolded sh]
          by (blast intro: E_Prim Beta_AppAbs)
      next
        assume "\<exists>F. ValuePath f F"
        then obtain F where p: "ValuePath f F" by blast
        show ?thesis by (rule value_path_progress[OF ValuePath.ValuePath_App[OF lc_a_Bullet p]])
      qed
    next
      assume "\<exists>b. reduction_in_one f b R"
      then show ?thesis using lc_a_Bullet by (blast intro: E_AppLeft)
    qed
  qed
next
  case (E_CApp G f a b A R1 B)
  have ft: "Typing G f (a_CPi (Eq a b A R1) B)" using E_CApp by blast
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_CApp f g_Triv)"
    have sub: "irrelevant G (ctx_dom G) f" using irr by (auto intro: irrelevant_smaller simp: fsubset_iff)
    from E_CApp.IH(1) sub have "Value R f \<or> (\<exists>b. reduction_in_one f b R)" by blast
    then show "Value R (a_CApp f g_Triv) \<or> (\<exists>b. reduction_in_one (a_CApp f g_Triv) b R)"
    proof
      assume V: "Value R f"
      have good: "Good G (ctx_dom G)" using irr by (simp add: irrelevant_def)
      from canonical_cpi[OF ft V good] show ?thesis
      proof
        assume "\<exists>a0. f = (a_UCAbs a0)"
        then obtain a0 where sh: "f = (a_UCAbs a0)" by blast
        show ?thesis unfolding sh using Typing_lc(1)[OF ft, unfolded sh]
          by (blast intro: E_Prim Beta_CAppCAbs)
      next
        assume "\<exists>F. ValuePath f F"
        then obtain F where p: "ValuePath f F" by blast
        show ?thesis by (rule value_path_progress[OF ValuePath.ValuePath_CApp[OF p]])
      qed
    next
      assume "\<exists>b. reduction_in_one f b R"
      then show ?thesis by (blast intro: E_CAppLeft)
    qed
  qed
next
  case (E_TApp G f A B u Rf Rs)
  have p: "RolePath f (Rf#Rs)" and t: "Typing G u A" using E_TApp by auto
  from role_uses_valuepath[OF p] obtain F where "ValuePath f F" by blast
  from ValuePath.ValuePath_App[OF Typing_lc(1)[OF t] this, of "Role Rf"]
  show ?case using value_path_progress by blast
next
  case (E_CPi L phi G B)
  have t: "Typing G (a_CPi phi B) a_Star"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPi[where L=L]) (use E_CPi in auto)
  then show ?case
    using E_CPi by (auto intro: Value.Value_CPi Typing_lc constraint_lc)
next
  case (E_Pi L A G B rho)
  have t: "Typing G (a_Pi rho A B) a_Star"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Pi[where L=L]) (use E_Pi in auto)
  then show ?case
    using E_Pi by (auto intro: Value.Value_Pi Typing_lc)
next
  case E_Var
  then show ?case by (auto simp: irrelevant_def)
next
  case (E_Fam G F p a A R Rs)
  have "ValuePath (a_Fam F) F" using E_Fam by (blast intro: ValuePath.ValuePath_Const)
  from value_path_progress[OF this] show ?case by blast
next
  case (E_CAbs L phi G a B)
  have t: "Typing G (a_UCAbs a) (a_CPi phi B)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[where L=L]) (use E_CAbs in auto)
  show ?case using Value.Value_UCAbs[OF Typing_lc(1)[OF t]] by blast
qed (auto simp: toplevel_def intro: Value.intros Typing_lc)

theorem progress:
 "Typing G a A \<Longrightarrow> irrelevant G (ctx_dom G) a \<Longrightarrow> Value R a \<or> (\<exists>a'. reduction_in_one a a' R)"
  by (metis typing_progress)

end
