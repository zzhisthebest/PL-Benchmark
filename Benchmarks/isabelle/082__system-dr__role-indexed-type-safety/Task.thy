theory Task
  imports Main "HOL-Library.FSet"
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


inductive RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"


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

theorem confluence:
 "Par W a a1 R \<Longrightarrow> Par W a a2 R \<Longrightarrow> \<exists>b. Par W a1 b R \<and> Par W a2 b R"
 sorry

theorem reduction_preservation:
 "reduction_in_one a a' R \<Longrightarrow> Typing G a A \<Longrightarrow> Typing G a' A \<and> DefEq G D a a' A R"
 sorry

theorem progress:
 "Typing G a A \<Longrightarrow> irrelevant G (ctx_dom G) a \<Longrightarrow> Value R a \<or> (\<exists>a'. reduction_in_one a a' R)"
 sorry

end
