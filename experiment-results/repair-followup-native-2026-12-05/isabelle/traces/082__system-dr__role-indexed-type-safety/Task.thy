theory Task
  imports Main "HOL-Library.FSet"
  keywords "inductive_no_ind" :: thy_decl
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


ML \<open>
  fun add_inductive_no_ind
      ({quiet_mode, verbose, alt_name, coind, no_elim, skip_mono, ...}: Inductive.flags) =
    Inductive.add_ind_def
      {quiet_mode = quiet_mode, verbose = verbose, alt_name = alt_name,
       coind = coind, no_elim = no_elim, no_ind = true, skip_mono = skip_mono};

  val _ =
    Outer_Syntax.local_theory \<^command_keyword>\<open>inductive_no_ind\<close>
      "define inductive predicate and derive cases"
      (Inductive.gen_ind_decl add_inductive_no_ind false);
\<close>

inductive_no_ind RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"


lemma RhoCheck_induct [consumes 1, case_names Rho_Rel Rho_IrrRel, induct pred: RhoCheck]:
  assumes "RhoCheck rho x A"
    and "\<And>x A. True \<Longrightarrow> P Rel x A"
    and "\<And>x A. x |\<notin>| fv_tm_tm_tm A \<Longrightarrow> P Irrel x A"
  shows "P rho x A"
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

subsection \<open>The signature and its fixed-point axiom\<close>

lemma subrole_iff [simp]: "SubRole r s \<longleftrightarrow> r = Nom \<or> s = Rep"
proof
  assume "SubRole r s"
  then have "r = Rep \<longrightarrow> s = Rep" by (induction rule: SubRole.induct) auto
  then show "r = Nom \<or> s = Rep" by (cases r) auto
next
  show "r = Nom \<or> s = Rep \<Longrightarrow> SubRole r s"
    by (auto intro: SubRole.NomBot SubRole.RepTop)
qed

lemma no_apps_path [simp]: "\<not> AppsPath R a F as"
  by (rule notI, induction rule: AppsPath.induct) (auto simp: toplevel_def)

lemma no_sat_app [simp]: "\<not> SatApp F as"
  by (auto elim: SatApp.cases simp: toplevel_def)

abbreviation fix_prefix where
  "fix_prefix t \<equiv> a_App (a_Fam Fix) (Rho Irrel) t"

abbreviation fix_redex where
  "fix_redex t b \<equiv> a_App (fix_prefix t) (Role Nom) b"

abbreviation fix_unfold where
  "fix_unfold b \<equiv> a_App b (Rho Rel)
    (a_App (fix_prefix a_Bullet) (Rho Rel) b)"

lemma fix_in_signature:
  "binds Fix (Ax FixPat FixDef FixTy Nom [Nom]) toplevel"
  by (simp add: toplevel_def)

lemma lc_fix_definition [intro]: "lc_tm FixDef"
  unfolding FixDef_def by (intro lc_co_lc_brs_lc_tm_lc_constraint.intros)

inductive_cases
  rename_appE: "Rename (a_App a nu t) b c d D E" and
  rename_famE: "Rename (a_Fam F) b c d D E" and
  match_appE: "MatchSubst a (a_App b nu t) c d" and
  match_famE: "MatchSubst a (a_Fam F) b c" and
  pattern_appE: "tm_pattern_agree a (a_App b nu t)" and
  pattern_famE: "tm_pattern_agree a (a_Fam F)" and
  subpattern_appE: "tm_subpattern_agree a (a_App b nu t)" and
  subpattern_famE: "tm_subpattern_agree a (a_Fam F)"

lemma rename_fix:
  "Rename FixPat FixDef p b D D' \<longleftrightarrow>
    (\<exists>y. y |\<notin>| D \<and> p = fix_redex a_Bullet (a_Var_f y) \<and>
      b = fix_unfold (a_Var_f y) \<and> D' = {|y|})"
proof
  assume "Rename FixPat FixDef p b D D'"
  then show "\<exists>y. y |\<notin>| D \<and> p = fix_redex a_Bullet (a_Var_f y) \<and>
      b = fix_unfold (a_Var_f y) \<and> D' = {|y|}"
    by (auto simp: FixPat_def FixDef_def elim!: rename_appE rename_famE)
next
  assume "\<exists>y. y |\<notin>| D \<and> p = fix_redex a_Bullet (a_Var_f y) \<and>
      b = fix_unfold (a_Var_f y) \<and> D' = {|y|}"
  then obtain y where y: "y |\<notin>| D" "p = fix_redex a_Bullet (a_Var_f y)"
    "b = fix_unfold (a_Var_f y)" "D' = {|y|}" by blast
  have base: "Rename (fix_prefix a_Bullet) FixDef (fix_prefix a_Bullet) FixDef D {||}"
    by (intro Rename.Rename_AppIrrel Rename.Rename_Base lc_fix_definition)
  have "Rename (fix_redex a_Bullet (a_Var_f FixVar2)) FixDef
    (fix_redex a_Bullet (a_Var_f y)) (tm_subst_tm_tm (a_Var_f y) FixVar2 FixDef) D ({|y|} |\<union>| {||})"
    by (rule Rename.Rename_AppRel[OF base]) (simp add: y)
  then show "Rename FixPat FixDef p b D D'"
    by (simp add: y FixPat_def FixDef_def)
qed

lemma match_fix:
  "MatchSubst a (fix_redex a_Bullet (a_Var_f x)) b z \<longleftrightarrow>
   (\<exists>t u. a = fix_redex t u \<and> lc_tm t \<and> lc_tm u \<and> lc_tm b \<and>
      z = tm_subst_tm_tm u x b)"
  by (force elim!: match_appE match_famE intro: MatchSubst.intros)

lemma pattern_fix:
  "tm_pattern_agree a FixPat \<longleftrightarrow>
    (\<exists>t u. a = fix_redex t u \<and> lc_tm t \<and> lc_tm u)"
  by (force simp: FixPat_def elim!: pattern_appE pattern_famE
      intro: tm_pattern_agree.intros)

lemma proper_prefix_fix:
  "tm_subpattern_agree a FixPat \<and> \<not> tm_pattern_agree a FixPat \<longleftrightarrow>
    (a = a_Fam Fix \<or> (\<exists>t. a = fix_prefix t \<and> lc_tm t))"
  unfolding FixPat_def
  by (force elim!: subpattern_appE subpattern_famE pattern_appE pattern_famE
      intro: tm_pattern_agree.intros tm_subpattern_agree.intros)

lemma fresh_nat: "\<exists>x :: nat. x |\<notin>| S"
  by (metis finite_fset infinite_UNIV_nat subsetI finite_subset)

lemma cofinite_has:
  "(\<forall>x :: nat. x |\<notin>| S \<longrightarrow> P x) \<Longrightarrow> \<exists>x. P x"
  using fresh_nat by blast

subsection \<open>Local closure and binder opening\<close>

fun scoped :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "scoped n a_Star = True"
| "scoped n (a_Var_b i) = (i < n)"
| "scoped n (a_Var_f x) = True"
| "scoped n (a_UAbs r a) = scoped (Suc n) a"
| "scoped n (a_App a nu b) = (scoped n a \<and> scoped n b)"
| "scoped n (a_Pi r A B) = (scoped n A \<and> scoped (Suc n) B)"
| "scoped n (a_UCAbs a) = scoped n a"
| "scoped n (a_CApp a g) = (scoped n a \<and> g = g_Triv)"
| "scoped n (a_CPi (Eq a b A R) B) =
    (scoped n a \<and> scoped n b \<and> scoped n A \<and> scoped n B)"
| "scoped n (a_Fam f) = True"
| "scoped n a_Bullet = True"
| "scoped n (a_Pattern R a f ps b c) = (R = Nom \<and> scoped n a \<and> scoped n b \<and> scoped n c)"
| "scoped n _ = False"

lemma scoped_mono: "scoped n a \<Longrightarrow> n \<le> m \<Longrightarrow> scoped m a"
  by (induction n a arbitrary: m rule: scoped.induct) auto

lemma open_co_triv_f [simp]:
  "open_co_wrt_co_rec k (g_Var_f x) g = g_Triv \<longleftrightarrow> g = g_Triv"
  by (cases g) auto

lemma open_tm_triv [simp]:
  "open_co_wrt_tm_rec k v g = g_Triv \<longleftrightarrow> g = g_Triv"
  by (cases g) auto

lemma scoped_co_open_f [simp]:
  "scoped n (open_tm_wrt_co_rec k (g_Var_f c) a) \<longleftrightarrow> scoped n a"
  by (induction n a arbitrary: k rule: scoped.induct) auto

lemma scoped_co_identity:
  "scoped n a \<Longrightarrow> open_tm_wrt_co_rec k g a = a"
  by (induction n a arbitrary: k rule: scoped.induct) auto

lemma scoped_tm_open_f [simp]:
  "k \<le> n \<Longrightarrow> scoped n (open_tm_wrt_tm_rec k (a_Var_f x) a) \<longleftrightarrow> scoped (Suc n) a"
  by (induction n a arbitrary: k rule: scoped.induct) (auto split: if_splits)

lemma scoped_tm_open:
  "scoped (Suc n) a \<Longrightarrow> scoped n v \<Longrightarrow> k \<le> n \<Longrightarrow>
      scoped n (open_tm_wrt_tm_rec k v a)"
proof (induction "Suc n" a arbitrary: n k rule: scoped.induct)
  case (4 r a)
  then show ?case by (auto intro: scoped_mono[OF _ le_SucI[OF le_refl]])
next
  case (6 r A B)
  then show ?case by (auto intro: scoped_mono[OF _ le_SucI[OF le_refl]])
qed (auto split: if_splits)

lemma scoped_tm_identity:
  "scoped n a \<Longrightarrow> n \<le> k \<Longrightarrow> open_tm_wrt_tm_rec k v a = a"
  by (induction n a arbitrary: k rule: scoped.induct) auto

lemma scoped_subst:
  "scoped n a \<Longrightarrow> scoped 0 v \<Longrightarrow> scoped n (tm_subst_tm_tm v x a)"
  by (induction n a rule: scoped.induct) (auto intro: scoped_mono)

lemma scoped_subst_open_tm:
  "scoped n a \<Longrightarrow> scoped 0 v \<Longrightarrow>
    tm_subst_tm_tm v x (open_tm_wrt_tm_rec k w a) =
      open_tm_wrt_tm_rec k (tm_subst_tm_tm v x w) (tm_subst_tm_tm v x a)"
  by (induction n a arbitrary: k rule: scoped.induct)
    (auto simp: scoped_tm_identity split: if_splits)

lemma scoped_open_f_subst:
  "scoped n a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow>
    tm_subst_tm_tm v x (open_tm_wrt_tm_rec k (a_Var_f x) a) =
      open_tm_wrt_tm_rec k v a"
  by (induction n a arbitrary: k rule: scoped.induct) (auto split: if_splits)

lemma scoped_open_size [simp]:
  "scoped n a \<Longrightarrow> size (open_tm_wrt_tm_rec k (a_Var_f x) a) = size a"
  by (induction n a arbitrary: k rule: scoped.induct) (auto split: if_splits)

lemma scoped_CPiE:
  assumes "scoped n (a_CPi p B)"
  obtains a b A R where "p = Eq a b A R"
    "scoped n a" "scoped n b" "scoped n A" "scoped n B"
  using assms by (cases p) auto

lemma scoped_lc:
  assumes "scoped 0 a"
  shows "lc_tm a"
  using assms
proof (induction a rule: measure_induct_rule[where f=size])
  fix a :: tm
  assume IH: "\<And>b. size b < size a \<Longrightarrow> scoped 0 b \<Longrightarrow> lc_tm b"
    and sc: "scoped 0 a"
  show "lc_tm a"
    using sc
    apply (cases a)
    apply (auto split: f_constraint.splits simp: scoped_co_identity
        intro!: lc_a_Star lc_a_Var_f lc_a_UAbs lc_a_App lc_a_Pi lc_a_UCAbs
          lc_a_CApp lc_a_CPi lc_a_Fam lc_a_Bullet lc_a_Pattern lc_Eq lc_g_Triv
        intro: IH elim!: scoped_CPiE)
    done
qed

lemma roleing_scoped: "roleing W a R \<Longrightarrow> scoped 0 a"
  by (induction rule: roleing.induct) (auto dest: cofinite_has)

lemma par_scoped:
  assumes "Par W a b R"
  shows "scoped 0 a \<and> scoped 0 b"
  using assms
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case Par_Beta
  then show ?case by (auto intro: scoped_tm_open)
next
  case Par_CBeta
  then show ?case by (auto simp: scoped_co_identity)
next
  case Par_AxiomBase
  then show ?case by (simp add: toplevel_def FixPat_def)
next
  case Par_AxiomApp
  then show ?case
    by (clarsimp simp add: toplevel_def rename_fix match_fix)
next
  case Par_AxiomCApp
  then show ?case
    by (clarsimp simp add: toplevel_def rename_fix match_fix)
qed (auto dest: cofinite_has roleing_scoped)

subsection \<open>An equivalent presentation of parallel reduction\<close>

inductive P :: "role_context \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> role \<Rightarrow> bool" where
  Star: "P W a_Star a_Star R"
| Bullet: "P W a_Bullet a_Bullet R"
| Var: "(x,r) \<in> set W \<Longrightarrow> SubRole r R \<Longrightarrow> P W (a_Var_f x) (a_Var_f x) R"
| Fam: "P W (a_Fam Fix) (a_Fam Fix) R"
| Abs: "(\<forall>x. x |\<notin>| L \<longrightarrow> P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R)
    \<Longrightarrow> P W (a_UAbs rho a) (a_UAbs rho b) R"
| App: "P W a b R \<Longrightarrow> P W t u (app_role nu R) \<Longrightarrow> P W (a_App a nu t) (a_App b nu u) R"
| Beta: "P W a (a_UAbs rho b) R \<Longrightarrow> P W t u Nom \<Longrightarrow> P W (a_App a (Rho rho) t) (open_tm_wrt_tm b u) R"
| Pi: "P W A A' R
    \<Longrightarrow> (\<forall>x. x |\<notin>| L \<longrightarrow> P ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R)
    \<Longrightarrow> P W (a_Pi rho A B) (a_Pi rho A' B') R"
| CAbs: "P W a b R \<Longrightarrow> P W (a_UCAbs a) (a_UCAbs b) R"
| CApp: "P W a b R \<Longrightarrow> P W (a_CApp a g_Triv) (a_CApp b g_Triv) R"
| CBeta: "P W a (a_UCAbs b) R \<Longrightarrow> P W (a_CApp a g_Triv) b R"
| CPi: "P W a a' r \<Longrightarrow> P W b b' r \<Longrightarrow> P W A A' Rep \<Longrightarrow> P W B B' R
    \<Longrightarrow> P W (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r) B') R"
| Fix: "P W t t' Nom \<Longrightarrow> P W u u' Nom \<Longrightarrow> P W (fix_redex t u) (fix_unfold u') R"
| Pattern: "P W a a' Nom \<Longrightarrow> P W b b' R \<Longrightarrow> P W c c' R
    \<Longrightarrow> P W (a_Pattern Nom a F ps b c) (a_Pattern Nom a' F ps b' c') R"
| PatternFalse: "P W a a' Nom \<Longrightarrow> P W b b' R \<Longrightarrow> P W c c' R \<Longrightarrow> Value Nom a'
    \<Longrightarrow> P W (a_Pattern Nom a F ps b c) c' R"

lemma P_scoped:
  "P W a b R \<Longrightarrow> scoped 0 a \<and> scoped 0 b"
  by (induction rule: P.induct) (auto intro: scoped_tm_open dest: cofinite_has)

lemma role_min_Nom2 [simp]: "role_min R Nom = Nom" by (cases R) auto
lemma role_min_Rep2 [simp]: "role_min R Rep = R" by (cases R) auto

lemma app_role_mono:
  assumes "SubRole R S"
  shows "SubRole (app_role nu R) (app_role nu S)"
proof -
  have a: "app_role nu Nom = Nom" by (cases nu) (simp_all add: param_def)
  from assms have "R = Nom \<or> R = S" by (metis role.exhaust subrole_iff)
  then show ?thesis using a by (metis SubRole.NomBot SubRole.Refl)
qed

lemma P_weaken:
  assumes "P W a b R" "set W \<subseteq> set V" "SubRole R S"
  shows "P V a b S"
  using assms
proof (induction arbitrary: V S rule: P.induct)
  case (Abs L W a b R rho)
  have inc: "\<And>x. set ((x,Nom)#W) \<subseteq> set ((x,Nom)#V)" using Abs.prems by auto
  show ?case using Abs inc by (intro P.Abs[where L=L]) blast
next
  case (Pi W A A' R L B B' rho)
  have inc: "\<And>x. set ((x,Nom)#W) \<subseteq> set ((x,Nom)#V)" using Pi.prems by auto
  show ?case using Pi inc by (intro P.Pi[where L=L]) blast+
next
  case App
  have rs: "SubRole (app_role nu R) (app_role nu S)" if "SubRole R S" for nu R S
    by (rule app_role_mono[OF that])
  show ?case
    using App.IH(1)[OF App.prems] App.IH(2)[OF App.prems(1) rs[OF App.prems(2)]]
    by (rule P.App)
next
  case Beta
  show ?case
    using Beta.IH(1)[OF Beta.prems] Beta.IH(2)[OF Beta.prems(1) SubRole.Refl]
    by (rule P.Beta)
next
  case CPi
  show ?case
    using CPi.IH(1)[OF CPi.prems(1) SubRole.Refl]
          CPi.IH(2)[OF CPi.prems(1) SubRole.Refl]
          CPi.IH(3)[OF CPi.prems(1) SubRole.Refl]
          CPi.IH(4)[OF CPi.prems]
    by (rule P.CPi)
next
  case Fix
  show ?case
    using Fix.IH(1)[OF Fix.prems(1) SubRole.Refl] Fix.IH(2)[OF Fix.prems(1) SubRole.Refl]
    by (rule P.Fix)
next
  case Pattern
  show ?case
    using Pattern.IH(1)[OF Pattern.prems(1) SubRole.Refl]
          Pattern.IH(2)[OF Pattern.prems] Pattern.IH(3)[OF Pattern.prems]
    by (rule P.Pattern)
next
  case PatternFalse
  show ?case
    using PatternFalse.IH(1)[OF PatternFalse.prems(1) SubRole.Refl]
          PatternFalse.IH(2)[OF PatternFalse.prems] PatternFalse.IH(3)[OF PatternFalse.prems]
          PatternFalse.hyps(4)
    by (rule P.PatternFalse)

qed (auto simp del: subrole_iff intro: P.Star P.Bullet P.Var P.Fam
     P.CAbs P.CApp P.CBeta SubRole.Refl SubRole.Trans subsetD)

lemma P_weaken_ctx:
  "P W a b R \<Longrightarrow> set W \<subseteq> set V \<Longrightarrow> P V a b R"
  by (rule P_weaken[OF _ _ SubRole.Refl])

lemma P_weaken_role:
  "P W a b Nom \<Longrightarrow> P W a b R"
  by (meson P_weaken SubRole.NomBot subset_eq)

inductive_cases
  P_absE: "P W (a_UAbs rho a) b R" and
  P_cabsE: "P W (a_UCAbs a) b R" and
  P_appE: "P W (a_App a nu b) c R" and
  P_cappE: "P W (a_CApp a g_Triv) b R" and
  P_famE: "P W (a_Fam F) b R" and
  P_piE: "P W (a_Pi rho A B) c R" and
  P_cpiE: "P W (a_CPi phi B) c R" and
  P_patE: "P W (a_Pattern R0 a F ps b c) z R"

lemma P_prefix:
  "P W (fix_prefix s) a R \<longleftrightarrow> (\<exists>t. a = fix_prefix t \<and> P W s t Nom)"
  by (force elim!: P_appE P_famE intro: P.App P.Fam)

lemma par_fix_step:
  assumes t: "Par W t t' Nom" and u: "Par W u u' Nom"
  shows "Par W (fix_redex t u) (fix_unfold u') R"
proof -
  obtain y where fresh: "y |\<notin>| (ctx_dom W |\<union>| fv_tm_tm_tm FixPat)"
    using fresh_nat by blast
  have rn: "Rename FixPat FixDef (fix_redex a_Bullet (a_Var_f y))
      (fix_unfold (a_Var_f y)) (ctx_dom W |\<union>| fv_tm_tm_tm FixPat) {|y|}"
    using fresh by (simp add: rename_fix)
  have mt: "MatchSubst (fix_redex t' u') (fix_redex a_Bullet (a_Var_f y))
      (fix_unfold (a_Var_f y)) (fix_unfold u')"
    using t u by (auto simp: match_fix intro!: scoped_lc lc_co_lc_brs_lc_tm_lc_constraint.intros
        dest: par_scoped)
  have fam: "Par W (a_Fam Fix) (a_Fam Fix) R"
    by (intro Par_MultiPar_joins.Par_Refl roleing.role_a_Fam[where uniq="\<lambda>_. True"])
       (simp_all add: toplevel_def)
  have prefix: "Par W (fix_prefix t) (fix_prefix t') R"
    using t fam by (auto intro: Par_MultiPar_joins.Par_App)
  have lt: "lc_tm t" using t by (auto dest: par_scoped intro: scoped_lc)
  have pp: "tm_subpattern_agree (fix_prefix t) FixPat \<and>
       \<not> tm_pattern_agree (fix_prefix t) FixPat"
    using lt by (simp add: proper_prefix_fix)
  have arg: "Par W u u' (app_role (Role Nom) R)" using u by (simp add: param_def)
  show ?thesis
    by (rule Par_MultiPar_joins.Par_AxiomApp[OF fix_in_signature pp prefix arg rn mt SubRole.NomBot])
qed

lemma P_co_open [simp]:
  "P W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) R
    \<longleftrightarrow> P W a b R"
  by (metis P_scoped scoped_co_identity scoped_co_open_f)

lemma Par_co_open [simp]:
  "Par W (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) R
    \<longleftrightarrow> Par W a b R"
  by (metis par_scoped scoped_co_identity scoped_co_open_f)

lemma roleing_P:
  assumes "roleing W a R"
  shows "P W a a R"
  using assms
  by (induction rule: roleing.induct)
    (auto simp: toplevel_def intro: P.Star P.Bullet P.Var P.Abs P.App P.Pi
       P.CAbs P.CApp P.CPi P.Fam P.Pattern dest: cofinite_has)

lemma P_Par:
  assumes "P W a b R"
  shows "Par W a b R"
  using assms
proof (induction rule: P.induct)
  case Star
  then show ?case
    by (intro Par_MultiPar_joins.Par_Refl roleing.role_a_Star[where uniq="\<lambda>_. True"]) simp
next
  case Bullet
  then show ?case
    by (intro Par_MultiPar_joins.Par_Refl roleing.role_a_Bullet[where uniq="\<lambda>_. True"]) simp
next
  case Var
  then show ?case
    by (intro Par_MultiPar_joins.Par_Refl roleing.role_a_Var[where uniq="\<lambda>_. True"]) auto
next
  case Fam
  then show ?case
    by (intro Par_MultiPar_joins.Par_Refl roleing.role_a_Fam[where uniq="\<lambda>_. True"])
       (simp_all add: toplevel_def)
next
  case (CBeta W a b R)
  have sb: "scoped 0 b" using CBeta.IH by (auto dest: par_scoped)
  have eq: "open_tm_wrt_co b g_Triv = b" by (rule scoped_co_identity[OF sb])
  from Par_MultiPar_joins.Par_CBeta[OF CBeta.IH] show ?case by (simp only: eq)
next
  case (Abs L W a b R rho)
  show ?case
  proof (intro Par_MultiPar_joins.Par_Abs[where L=L] allI impI)
    fix x assume "x |\<notin>| L"
    with spec[OF Abs.IH, of x] show
      "Par ([(x,Nom)] @ W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
      by auto
  qed
next
  case (Pi W A A' R L B B' rho)
  show ?case
  proof (intro Par_MultiPar_joins.Par_Pi[where L=L, OF Pi.IH(1)] allI impI)
    fix x assume "x |\<notin>| L"
    with spec[OF Pi.IH(2), of x] show
      "Par ([(x,Nom)] @ W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
      by auto
  qed
next
  case App
  then show ?case by (intro Par_MultiPar_joins.Par_App) simp_all
next
  case Beta
  then show ?case by (intro Par_MultiPar_joins.Par_Beta) simp_all
next
  case CAbs
  then show ?case by (intro Par_MultiPar_joins.Par_CAbs[where L="{||}"]) simp
next
  case CApp
  then show ?case by (intro Par_MultiPar_joins.Par_CApp) simp
next
  case CPi
  then show ?case by (intro Par_MultiPar_joins.Par_CPi[where L="{||}"]) simp_all
next
  case Fix
  then show ?case by (intro par_fix_step) simp_all
next
  case Pattern
  then show ?case by (intro Par_MultiPar_joins.Par_Pattern) simp_all
next
  case PatternFalse
  then show ?case by (intro Par_MultiPar_joins.Par_PatternFalse) simp_all
qed

lemma Par_P:
  assumes "Par W a b R"
  shows "P W a b R"
  using assms
proof (induction rule: Par_MultiPar_joins.inducts(1))
  case (Par_CBeta W a b R)
  have sb: "scoped 0 b" using Par_CBeta.IH by (auto dest: P_scoped)
  have eq: "open_tm_wrt_co b g_Triv = b" by (rule scoped_co_identity[OF sb])
  from P.CBeta[OF Par_CBeta.IH] show ?case by (simp only: eq)
next
  case Par_AxiomApp
  then show ?case
    by (clarsimp simp: toplevel_def rename_fix match_fix proper_prefix_fix param_def)
       (fastforce simp: P_prefix elim: P_famE intro: P.Fix)+
next
  case Par_AxiomCApp
  then show ?case by (clarsimp simp add: toplevel_def rename_fix match_fix)
next
  case Par_AxiomBase
  then show ?case by (simp add: toplevel_def FixPat_def)
next
  case (Par_Abs L W a a' R rho)
  show ?case
  proof (intro P.Abs[where L=L] allI impI)
    fix x assume "x |\<notin>| L"
    with spec[OF Par_Abs.IH, of x] show
      "P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
      by auto
  qed
next
  case (Par_Pi W A A' R L B B' rho)
  show ?case
  proof (intro P.Pi[where L=L, OF Par_Pi.IH(1)] allI impI)
    fix x assume "x |\<notin>| L"
    with spec[OF Par_Pi.IH(2), of x] show
      "P ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
      by auto
  qed
next
  case (Par_CAbs L W a a' R)
  obtain c where fresh: "c |\<notin>| L" using fresh_nat by blast
  from spec[OF Par_CAbs.IH, of c] fresh have "P W a a' R" by auto
  then show ?case by (rule P.CAbs)
next
  case (Par_CPi W A A' a a' r b b' L B B' R)
  obtain c where fresh: "c |\<notin>| L" using fresh_nat by blast
  from spec[OF Par_CPi.IH(4), of c] fresh have "P W B B' R" by auto
  then show ?case using Par_CPi.IH(1-3) by (auto intro: P.CPi)
qed (auto intro: roleing_P P.App P.Beta P.CApp P.CAbs P.CPi
   P.Pattern P.PatternFalse dest: cofinite_has)

subsection \<open>Family applications and stability of values\<close>

fun spine :: "tm \<Rightarrow> appflag option list option" where
  "spine (a_Fam f) = (if f = Fix then Some [] else None)"
| "spine (a_App a nu b) = map_option ((#) (Some nu)) (spine a)"
| "spine (a_CApp a g) = (if g = g_Triv then map_option ((#) None) (spine a) else None)"
| "spine _ = None"

abbreviation fix_flags where
  "fix_flags \<equiv> [Some (Role Nom), Some (Rho Irrel)]"

definition clear_spine where
  "clear_spine s \<longleftrightarrow> (\<forall>p. s \<noteq> p @ fix_flags)"

lemma clear_spine_tail:
  "clear_spine (f # fs) \<Longrightarrow> clear_spine fs"
  unfolding clear_spine_def by (metis append_Cons)

lemma spine_subst:
  "spine a = Some fs \<Longrightarrow> spine (tm_subst_tm_tm u x a) = Some fs"
  by (induction a arbitrary: fs rule: spine.induct) (auto split: option.splits if_splits)

lemma value_path_spine:
  "ValuePath a F \<Longrightarrow> F = Fix \<and> spine a \<noteq> None"
  by (induction rule: ValuePath.induct) (auto simp: toplevel_def split: option.splits)

lemma spine_value_path:
  "scoped 0 a \<Longrightarrow> spine a = Some fs \<Longrightarrow> ValuePath a Fix"
  by (induction a arbitrary: fs rule: spine.induct)
    (auto simp: toplevel_def split: option.splits if_splits intro: ValuePath.intros scoped_lc)

lemma match_spine:
  "tm_pattern_agree a FixPat \<Longrightarrow> spine a = Some fix_flags"
  by (auto simp: pattern_fix)

lemma subterm_spine:
  "subtm_pattern_agree a FixPat \<Longrightarrow> \<exists>p. spine a = Some (p @ fix_flags)"
  by (induction a "FixPat" rule: subtm_pattern_agree.induct)
    (auto dest: match_spine simp: Cons_eq_append_conv)

lemma spine_base: "spine a = Some [] \<Longrightarrow> a = a_Fam Fix"
  by (cases a) (auto split: option.splits if_splits)

lemma spine_prefix:
  "spine a = Some [Some (Rho Irrel)] \<Longrightarrow> \<exists>t. a = fix_prefix t"
  by (cases a) (auto split: option.splits if_splits dest: spine_base)

lemma spine_redex:
  "spine a = Some fix_flags \<Longrightarrow> \<exists>t u. a = fix_redex t u"
  by (cases a) (auto split: option.splits if_splits dest: spine_prefix)

lemma spine_subterm:
  assumes "scoped 0 a" "spine a = Some (p @ fix_flags)"
  shows "subtm_pattern_agree a FixPat"
  using assms
proof (induction p arbitrary: a)
  case Nil
  then show ?case
    by (auto dest!: spine_redex simp: pattern_fix
        intro!: subtm_pattern_agree.subtm_pattern_agree_Base scoped_lc)
next
  case (Cons f p t)
  have app: "(\<exists>a nu b. t = a_App a nu b \<and> spine a = Some (p @ fix_flags)) \<or>
    (\<exists>a. t = a_CApp a g_Triv \<and> spine a = Some (p @ fix_flags))"
    using Cons.prems(2) by (cases t) (auto split: option.splits if_splits)
  then show ?case
    using Cons.prems(1) Cons.IH
    by (auto intro: subtm_pattern_agree.intros scoped_lc; meson scoped_lc subtm_pattern_agree.subtm_pattern_agree_App)
qed

lemma case_path_spine:
  assumes "CasePath R a F" "scoped 0 a"
  shows "F = Fix \<and> (\<exists>s. spine a = Some s \<and> clear_spine s)"
proof -
  from assms obtain "F = Fix" "ValuePath a Fix" "\<not> subtm_pattern_agree a FixPat"
    by (auto elim: CasePath.cases simp: toplevel_def)
  then show ?thesis
    by (metis assms(2) clear_spine_def option.exhaust spine_subterm value_path_spine)
qed

lemma spine_case_path:
  assumes "scoped 0 a" "spine a = Some s" "clear_spine s"
  shows "CasePath R a Fix"
proof -
  have path: "ValuePath a Fix" by (rule spine_value_path[OF assms(1,2)])
  have "\<not> subtm_pattern_agree a FixPat" using assms
    by (metis clear_spine_def option.inject subterm_spine)
  then show ?thesis by (rule CasePath.CasePath_UnMatch[OF path fix_in_signature])
qed

lemma P_spine:
  assumes "P W a b R" "spine a = Some s" "clear_spine s"
  shows "spine b = Some s"
  using assms
proof (induction arbitrary: s rule: P.induct)
  case Fix
  then have "clear_spine fix_flags" by simp
  hence False unfolding clear_spine_def by (metis append_Nil)
  thus ?case ..
next
  case (App W a b R t u nu s)
  then obtain zs where "spine a = Some zs" "clear_spine zs" "s = Some nu # zs"
    by (auto split: option.splits dest: clear_spine_tail)
  with App.IH(1) show ?case by auto
next
  case (Beta W a rho b R t u s)
  then obtain zs where "spine a = Some zs" "clear_spine zs"
    by (auto split: option.splits dest: clear_spine_tail)
  from Beta.IH(1)[OF this] show ?case by simp
next
  case (CApp W a b R s)
  then obtain zs where "spine a = Some zs" "clear_spine zs" "s = None # zs"
    by (auto split: option.splits dest: clear_spine_tail)
  with CApp.IH show ?case by auto
next
  case (CBeta W a b R s)
  then obtain zs where "spine a = Some zs" "clear_spine zs"
    by (auto split: option.splits dest: clear_spine_tail)
  from CBeta.IH[OF this] show ?case by simp
qed auto

lemma P_with_value:
  assumes "Value R a" "P W a b R"
  shows "Value R b"
  using assms
proof (induction arbitrary: W b rule: Value.induct)
  case (Value_UAbsIrrel L R a)
  from Value_UAbsIrrel.prems obtain b' M where
    bb: "b = a_UAbs Irrel b'" and
    red: "\<forall>x. x |\<notin>| M \<longrightarrow>
      P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x)) R"
    by (auto elim: P_absE)
  show ?case unfolding bb
    using Value_UAbsIrrel.IH red
    by (intro Value.Value_UAbsIrrel[where L="L |\<union>| M"]) (fastforce)
next
  case Value_Path
  then show ?case
    by (meson P_scoped P_spine case_path_spine spine_case_path Value.Value_Path)
next
  case (Value_Pi A rho B R W b)
  have sc: "scoped 0 b" using Value_Pi.prems by (meson P_scoped)
  hence lc: "lc_tm b" by (rule scoped_lc)
  from Value_Pi.prems obtain A' B' where "b = a_Pi rho A' B'"
    by (auto elim: P_piE)
  then show ?case using sc lc by (auto intro!: Value.Value_Pi scoped_lc)
next
  case (Value_CPi phi B R W b)
  have sc: "scoped 0 b" using Value_CPi.prems by (meson P_scoped)
  hence lc: "lc_tm b" by (rule scoped_lc)
  from Value_CPi.prems obtain a' b' A' r B' where "b = a_CPi (Eq a' b' A' r) B'"
    by (auto elim: P_cpiE)
  then show ?case using sc lc by (auto intro!: Value.Value_CPi lc_Eq scoped_lc)
next
  case (Value_UAbsRel a R W b)
  have lc: "lc_tm b" using Value_UAbsRel.prems by (meson P_scoped scoped_lc)
  from Value_UAbsRel.prems obtain a' where "b = a_UAbs Rel a'"
    by (auto elim: P_absE)
  then show ?case using lc by (auto intro: Value.Value_UAbsRel)
next
  case (Value_UCAbs a R W b)
  have lc: "lc_tm b" using Value_UCAbs.prems by (meson P_scoped scoped_lc)
  from Value_UCAbs.prems obtain a' where "b = a_UCAbs a'"
    by (auto elim: P_cabsE)
  then show ?case using lc by (auto intro: Value.Value_UCAbs)
qed (auto elim: P.cases intro: Value.Value_Star)

lemma value_subst:
  assumes "Value R a" "scoped 0 a" "scoped 0 v"
  shows "Value R (tm_subst_tm_tm v x a)"
  using assms
proof (induction rule: Value.induct)
  case (Value_UAbsIrrel L R a)
  have sa: "scoped 1 a" using Value_UAbsIrrel.prems by simp
  have sv: "scoped 0 v" using Value_UAbsIrrel.prems by simp
  show ?case
    unfolding tm_subst_tm_tm.simps
  proof (intro Value.Value_UAbsIrrel[where L="L |\<union>| {|x|}"] allI impI)
    fix y assume hy: "y |\<notin>| (L |\<union>| {|x|})"
    have "Value R (tm_subst_tm_tm v x (open_tm_wrt_tm a (a_Var_f y)))"
      using Value_UAbsIrrel.IH hy sv sa by simp
    then show "Value R (open_tm_wrt_tm (tm_subst_tm_tm v x a) (a_Var_f y))"
      using hy sa sv by (simp add: scoped_subst_open_tm)
  qed
next
  case Value_Path
  then show ?case
    by (meson case_path_spine spine_case_path spine_subst scoped_subst Value.Value_Path)
next
  case (Value_Pi A rho B R)
  have sc: "scoped 0 (tm_subst_tm_tm v x (a_Pi rho A B))"
    using Value_Pi.prems by (rule scoped_subst)
  then show ?case by (unfold tm_subst_tm_tm.simps) (auto intro!: Value.Value_Pi scoped_lc)
next
  case (Value_CPi phi B R)
  have sc: "scoped 0 (tm_subst_tm_tm v x (a_CPi phi B))"
    using Value_CPi.prems by (rule scoped_subst)
  then show ?case
    by (unfold tm_subst_tm_tm.simps) (auto elim!: scoped_CPiE intro!: Value.Value_CPi scoped_lc lc_Eq)
next
  case (Value_UAbsRel a R)
  have "scoped 0 (tm_subst_tm_tm v x (a_UAbs Rel a))"
    using Value_UAbsRel.prems by (rule scoped_subst)
  hence "lc_tm (tm_subst_tm_tm v x (a_UAbs Rel a))" by (rule scoped_lc)
  then show ?case unfolding tm_subst_tm_tm.simps by (rule Value.Value_UAbsRel)
next
  case (Value_UCAbs a R)
  have "scoped 0 (tm_subst_tm_tm v x (a_UCAbs a))"
    using Value_UCAbs.prems by (rule scoped_subst)
  hence "lc_tm (tm_subst_tm_tm v x (a_UCAbs a))" by (rule scoped_lc)
  then show ?case unfolding tm_subst_tm_tm.simps by (rule Value.Value_UCAbs)
qed (auto intro: Value.Value_Star)

subsection \<open>Substitution and binder renaming\<close>

lemma P_subst:
  assumes "P W a b R" "set W \<subseteq> insert (x,Nom) (set V)" "P V u v Nom"
  shows "P V (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x b) R"
  using assms
proof (induction arbitrary: V rule: P.induct)
  case (Var y r W R)
  then show ?case
    by (cases "x=y") (auto intro: P.Var P_weaken_role)
next
  case (Abs L W a b R rho)
  obtain z where "z |\<notin>| L" using fresh_nat by blast
  with Abs.IH have
    "P ((z,Nom)#W) (open_tm_wrt_tm a (a_Var_f z)) (open_tm_wrt_tm b (a_Var_f z)) R"
    by blast
  then have sa: "scoped 1 a" "scoped 1 b" by (auto dest: P_scoped)
  from Abs.prems have sv: "scoped 0 u" "scoped 0 v" by (auto dest: P_scoped)
  have "\<forall>y. y |\<notin>| (L |\<union>| {|x|}) \<longrightarrow>
    P ((y,Nom)#V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))
        (open_tm_wrt_tm (tm_subst_tm_tm v x b) (a_Var_f y)) R"
  proof (intro allI impI)
    fix y assume fresh: "y |\<notin>| (L |\<union>| {|x|})"
    have inc: "set ((y,Nom)#W) \<subseteq> insert (x,Nom) (set ((y,Nom)#V))"
      using Abs.prems by auto
    have arg: "P ((y,Nom)#V) u v Nom" using Abs.prems by (auto intro: P_weaken_ctx)
    have hy: "P ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm a (a_Var_f y)))
      (tm_subst_tm_tm v x (open_tm_wrt_tm b (a_Var_f y))) R"
      using Abs.IH fresh inc arg by blast
    show "P ((y,Nom)#V) (open_tm_wrt_tm (tm_subst_tm_tm u x a) (a_Var_f y))
        (open_tm_wrt_tm (tm_subst_tm_tm v x b) (a_Var_f y)) R"
      using sa sv fresh hy by (simp add: scoped_subst_open_tm)
  qed
  then show ?case unfolding tm_subst_tm_tm.simps
    by (rule P.Abs[where L="L |\<union>| {|x|}"])
next
  case (Pi W A A' R L B B' rho)
  obtain z where "z |\<notin>| L" using fresh_nat by blast
  with Pi.IH have
    "P ((z,Nom)#W) (open_tm_wrt_tm B (a_Var_f z)) (open_tm_wrt_tm B' (a_Var_f z)) R"
    by blast
  then have sb: "scoped 1 B" "scoped 1 B'" by (auto dest: P_scoped)
  from Pi.prems have sv: "scoped 0 u" "scoped 0 v" by (auto dest: P_scoped)
  have dom: "P V (tm_subst_tm_tm u x A) (tm_subst_tm_tm v x A') R"
    using Pi.IH Pi.prems by blast
  have "\<forall>y. y |\<notin>| (L |\<union>| {|x|}) \<longrightarrow>
    P ((y,Nom)#V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))
        (open_tm_wrt_tm (tm_subst_tm_tm v x B') (a_Var_f y)) R"
  proof (intro allI impI)
    fix y assume fresh: "y |\<notin>| (L |\<union>| {|x|})"
    have inc: "set ((y,Nom)#W) \<subseteq> insert (x,Nom) (set ((y,Nom)#V))"
      using Pi.prems by auto
    have arg: "P ((y,Nom)#V) u v Nom" using Pi.prems by (auto intro: P_weaken_ctx)
    have hy: "P ((y,Nom)#V) (tm_subst_tm_tm u x (open_tm_wrt_tm B (a_Var_f y)))
      (tm_subst_tm_tm v x (open_tm_wrt_tm B' (a_Var_f y))) R"
      using Pi.IH fresh inc arg by blast
    show "P ((y,Nom)#V) (open_tm_wrt_tm (tm_subst_tm_tm u x B) (a_Var_f y))
        (open_tm_wrt_tm (tm_subst_tm_tm v x B') (a_Var_f y)) R"
      using sb sv fresh hy by (simp add: scoped_subst_open_tm)
  qed
  then show ?case unfolding tm_subst_tm_tm.simps
    by (rule P.Pi[OF dom, where L="L |\<union>| {|x|}"])
next
  case (Beta W a rho b R s t)
  have sa: "scoped 1 b" using Beta.hyps by (auto dest: P_scoped)
  have sv: "scoped 0 v" using Beta.prems by (auto dest: P_scoped)
  have head: "P V (tm_subst_tm_tm u x a) (a_UAbs rho (tm_subst_tm_tm v x b)) R"
    using Beta.IH Beta.prems by force
  have arg: "P V (tm_subst_tm_tm u x s) (tm_subst_tm_tm v x t) Nom"
    using Beta.IH Beta.prems by blast
  have eq: "tm_subst_tm_tm v x (open_tm_wrt_tm b t) =
       open_tm_wrt_tm (tm_subst_tm_tm v x b) (tm_subst_tm_tm v x t)"
    by (rule scoped_subst_open_tm[OF sa sv])
  show ?case using P.Beta[OF head arg] by (simp only: tm_subst_tm_tm.simps eq)
next
  case PatternFalse
  then show ?case
    by (simp only: tm_subst_tm_tm.simps) 
       (meson P.PatternFalse P_scoped value_subst)
qed (auto intro: P.Star P.Bullet P.Fam P.App P.CAbs P.CApp P.CBeta P.CPi P.Fix P.Pattern)

lemma P_abs_apply:
  assumes "P W (a_UAbs rho a) (a_UAbs rho b) R" "P W u v Nom"
  shows "P W (open_tm_wrt_tm a u) (open_tm_wrt_tm b v) R"
proof -
  from assms(1) obtain L where
    body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    by (auto elim: P_absE)
  obtain x where fresh: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  with body have step: "P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    by auto
  from assms(1) have sc: "scoped 1 a" "scoped 1 b" by (auto dest: P_scoped)
  have inc: "set ((x,Nom)#W) \<subseteq> insert (x,Nom) (set W)" by auto
  from P_subst[OF step inc assms(2)] fresh sc show ?thesis by (simp add: scoped_open_f_subst)
qed

fun close_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" where
  "close_tm k x (a_Var_f y) = (if x = y then a_Var_b k else a_Var_f y)"
| "close_tm k x (a_UAbs rho a) = a_UAbs rho (close_tm (Suc k) x a)"
| "close_tm k x (a_App a nu b) = a_App (close_tm k x a) nu (close_tm k x b)"
| "close_tm k x (a_Pi rho A B) = a_Pi rho (close_tm k x A) (close_tm (Suc k) x B)"
| "close_tm k x (a_UCAbs a) = a_UCAbs (close_tm k x a)"
| "close_tm k x (a_CApp a g) = a_CApp (close_tm k x a) g"
| "close_tm k x (a_CPi (Eq a b A R) B) =
     a_CPi (Eq (close_tm k x a) (close_tm k x b) (close_tm k x A) R) (close_tm k x B)"
| "close_tm k x (a_Pattern R a f ps b c) =
     a_Pattern R (close_tm k x a) f ps (close_tm k x b) (close_tm k x c)"
| "close_tm k x a = a"

lemma scoped_close:
  "scoped k a \<Longrightarrow> scoped (Suc k) (close_tm k x a)"
  by (induction k a rule: scoped.induct) auto

lemma scoped_open_close:
  "scoped k a \<Longrightarrow> open_tm_wrt_tm_rec k (a_Var_f x) (close_tm k x a) = a"
  by (induction k a rule: scoped.induct) auto

lemma scoped_close_fresh:
  "scoped n a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (close_tm k x a)"
  by (induction n a arbitrary: k rule: scoped.induct) auto

lemma P_open_rename:
  assumes "P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    "x |\<notin>| fv_tm_tm_tm a" "x |\<notin>| fv_tm_tm_tm b"
  shows "P ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)) R"
proof -
  have arg: "P ((y,Nom)#W) (a_Var_f y) (a_Var_f y) Nom" by (auto intro: P.Var)
  from assms(1) have "scoped 1 a" "scoped 1 b" by (auto dest: P_scoped)
  have sa: "scoped 1 a" and sb: "scoped 1 b"
    using assms(1) by (auto dest: P_scoped)
  have inc: "set ((x,Nom)#W) \<subseteq> insert (x,Nom) (set ((y,Nom)#W))" by auto
  from P_subst[OF assms(1) inc arg] assms sa sb
  show ?thesis by (simp add: scoped_open_f_subst)
qed

subsection \<open>Joining parallel reductions\<close>

definition P_join where
  "P_join W a b R \<longleftrightarrow> (\<exists>c. P W a c R \<and> P W b c R)"

lemma P_join_sym: "P_join W a b R \<Longrightarrow> P_join W b a R"
  unfolding P_join_def by blast

lemma P_join_app:
  "P_join W a b R \<Longrightarrow> P_join W t u (app_role nu R) \<Longrightarrow>
     P_join W (a_App a nu t) (a_App b nu u) R"
  unfolding P_join_def by (meson P.App)

lemma P_join_beta:
  assumes "P_join W (a_UAbs rho a) (a_UAbs rho b) R" "P_join W t u Nom"
  shows "P_join W (open_tm_wrt_tm a t) (open_tm_wrt_tm b u) R"
proof -
  from assms(1) obtain d where da: "P W (a_UAbs rho a) d R" and db: "P W (a_UAbs rho b) d R"
    unfolding P_join_def by blast
  from db obtain q where d: "d = a_UAbs rho q" by (auto elim: P_absE)
  from assms(2) obtain s where ts: "P W t s Nom" and us: "P W u s Nom"
    unfolding P_join_def by blast
  have "P W (open_tm_wrt_tm a t) (open_tm_wrt_tm q s) R"
    by (rule P_abs_apply[OF da[unfolded d] ts])
  moreover have "P W (open_tm_wrt_tm b u) (open_tm_wrt_tm q s) R"
    by (rule P_abs_apply[OF db[unfolded d] us])
  ultimately show ?thesis unfolding P_join_def by blast
qed

lemma P_join_app_beta:
  assumes "P_join W a (a_UAbs rho b) R" "P_join W t u Nom"
  shows "P_join W (a_App a (Rho rho) t) (open_tm_wrt_tm b u) R"
proof -
  from assms(1) obtain d where da: "P W a d R" and db: "P W (a_UAbs rho b) d R"
    unfolding P_join_def by blast
  from db obtain q where d: "d = a_UAbs rho q" by (auto elim: P_absE)
  from assms(2) obtain s where ts: "P W t s Nom" and us: "P W u s Nom"
    unfolding P_join_def by blast
  have "P W (a_App a (Rho rho) t) (open_tm_wrt_tm q s) R"
    by (rule P.Beta[OF da[unfolded d] ts])
  moreover have "P W (open_tm_wrt_tm b u) (open_tm_wrt_tm q s) R"
    by (rule P_abs_apply[OF db[unfolded d] us])
  ultimately show ?thesis unfolding P_join_def by blast
qed

lemma P_unfold_cong:
  "P W a b Nom \<Longrightarrow> P W (fix_unfold a) (fix_unfold b) R"
  by (intro P.App) (auto intro: P_weaken_role P.Bullet P.Fam)

lemma P_join_unfold:
  "P_join W t u Nom \<Longrightarrow> P_join W (fix_unfold t) (fix_unfold u) R"
  unfolding P_join_def by (meson P_unfold_cong)

lemma P_join_app_fix:
  assumes "P_join W (fix_prefix s) (fix_prefix t) R" "P_join W v u Nom"
  shows "P_join W (fix_redex s v) (fix_unfold u) R"
proof -
  from assms(1) obtain d where a: "P W (fix_prefix s) d R" "P W (fix_prefix t) d R"
    unfolding P_join_def by blast
  from a(1) obtain s' where ss: "P W s s' Nom" by (auto simp: P_prefix)
  from assms(2) obtain u' where vu: "P W v u' Nom" and uu: "P W u u' Nom"
    unfolding P_join_def by blast
  from P.Fix[OF ss vu, of R] P_unfold_cong[OF uu, of R]
  show ?thesis unfolding P_join_def by blast
qed

lemma P_join_capp:
  "P_join W a b R \<Longrightarrow> P_join W (a_CApp a g_Triv) (a_CApp b g_Triv) R"
  unfolding P_join_def by (meson P.CApp)

lemma P_join_cabs:
  "P_join W a b R \<Longrightarrow> P_join W (a_UCAbs a) (a_UCAbs b) R"
  unfolding P_join_def by (meson P.CAbs)

lemma P_join_cbeta:
  assumes "P_join W (a_UCAbs a) (a_UCAbs b) R"
  shows "P_join W a b R"
proof -
  from assms obtain d where pa: "P W (a_UCAbs a) d R" and pb: "P W (a_UCAbs b) d R"
    unfolding P_join_def by blast
  from pb obtain q where "d = a_UCAbs q" by (auto elim: P_cabsE)
  with pa pb show ?thesis unfolding P_join_def by (auto elim: P_cabsE)
qed

lemma P_join_capp_beta:
  assumes "P_join W a (a_UCAbs b) R"
  shows "P_join W (a_CApp a g_Triv) b R"
proof -
  from assms obtain d where pa: "P W a d R" and pb: "P W (a_UCAbs b) d R"
    unfolding P_join_def by blast
  from pb obtain q where d: "d = a_UCAbs q" and "P W b q R" by (auto elim: P_cabsE)
  with P.CBeta[OF pa[unfolded d]] show ?thesis unfolding P_join_def by blast
qed

lemma P_join_pattern:
  "P_join W a a' Nom \<Longrightarrow> P_join W b b' R \<Longrightarrow> P_join W c c' R \<Longrightarrow>
    P_join W (a_Pattern Nom a F ps b c) (a_Pattern Nom a' F ps b' c') R"
  unfolding P_join_def by (meson P.Pattern)

lemma P_join_pattern_false:
  "P_join W a a' Nom \<Longrightarrow> P_join W b b' R \<Longrightarrow> P_join W c c' R \<Longrightarrow>
    Value Nom a' \<Longrightarrow> P_join W (a_Pattern Nom a F ps b c) c' R"
  unfolding P_join_def by (meson P.PatternFalse P_with_value)

lemma P_join_cpi:
  "P_join W a a' r \<Longrightarrow> P_join W b b' r \<Longrightarrow> P_join W A A' Rep \<Longrightarrow>
    P_join W B B' R \<Longrightarrow> P_join W (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r) B') R"
  unfolding P_join_def by (meson P.CPi)

lemma P_join_bind:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    P_join ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
  obtains c where
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
proof -
  obtain x where hx: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  have xl: "x |\<notin>| L" using hx by simp
  have j: "P_join ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
    using spec[OF assms, of x] xl by simp
  from j obtain z where za:
     "P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) z R"
    and zb: "P ((x,Nom)#W) (open_tm_wrt_tm b (a_Var_f x)) z R"
    unfolding P_join_def by blast
  let ?c = "close_tm 0 x z"
  have sc: "scoped 0 z" using za by (auto dest: P_scoped)
  have e: "open_tm_wrt_tm ?c (a_Var_f x) = z"
    by (rule scoped_open_close[OF sc])
  have fr: "x |\<notin>| fv_tm_tm_tm ?c"
    by (rule scoped_close_fresh[OF sc])
  have za': "P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm ?c (a_Var_f x)) R"
    using za e by simp
  have zb': "P ((x,Nom)#W) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm ?c (a_Var_f x)) R"
    using zb e by simp
  have ha: "x |\<notin>| fv_tm_tm_tm a" and hb: "x |\<notin>| fv_tm_tm_tm b" using hx by auto
  show thesis by (rule that[of ?c])
    (intro allI P_open_rename[OF za' ha fr] P_open_rename[OF zb' hb fr])+
qed

lemma P_join_abs:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    P_join ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) R"
  shows "P_join W (a_UAbs rho a) (a_UAbs rho b) R"
proof -
  obtain c where
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
    by (rule P_join_bind[OF assms])
  then have "P W (a_UAbs rho a) (a_UAbs rho c) R" "P W (a_UAbs rho b) (a_UAbs rho c) R"
    by (intro P.Abs[where L="{||}"]; blast)+
  then show ?thesis unfolding P_join_def by blast
qed

lemma P_join_pi:
  assumes "P_join W A A' R"
    "\<forall>x. x |\<notin>| L \<longrightarrow>
    P_join ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) R"
  shows "P_join W (a_Pi rho A B) (a_Pi rho A' B') R"
proof -
  obtain D where dom: "P W A D R" "P W A' D R"
    using assms(1) unfolding P_join_def by blast
  obtain c where
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
    "\<forall>x. P ((x,Nom)#W) (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm c (a_Var_f x)) R"
    by (rule P_join_bind[OF assms(2)])
  then have "P W (a_Pi rho A B) (a_Pi rho D c) R" "P W (a_Pi rho A' B') (a_Pi rho D c) R"
    using dom by (intro P.Pi[where L="{||}"]; blast)+
  then show ?thesis unfolding P_join_def by blast
qed

lemma P_join_prefix:
  "P_join W a b Nom \<Longrightarrow> P_join W (fix_prefix a) (fix_prefix b) R"
  unfolding P_join_def using P_prefix by blast

inductive_cases
  P_starE: "P W a_Star b R" and
  P_bulletE: "P W a_Bullet b R" and
  P_varE: "P W (a_Var_f x) b R"

lemma P_diamond:
  assumes "P W a b R" "P W a c R"
  shows "P_join W b c R"
  using assms
proof (induction arbitrary: c rule: P.induct)
  case (Abs L W a b R rho c)
  from Abs.prems obtain d M where c: "c = a_UAbs rho d" and
    red: "\<forall>x. x |\<notin>| M \<longrightarrow>
       P ((x,Nom)#W) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm d (a_Var_f x)) R"
    by (auto elim: P_absE)
  show ?case unfolding c
    by (intro P_join_abs[where L="L |\<union>| M"]) (use Abs.IH red in fastforce)
next
  case (Pi W A A' R L B B' rho c)
  from Pi.prems obtain A'' B'' M where c: "c = a_Pi rho A'' B''" and
    dom: "P W A A'' R" and
    red: "\<forall>x. x |\<notin>| M \<longrightarrow>
       P ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B'' (a_Var_f x)) R"
    by (auto elim: P_piE)
  show ?case unfolding c
    by (intro P_join_pi[where L="L |\<union>| M"]) (use Pi.IH dom red in fastforce)+
next
  case App
  then show ?case
    by (elim P_appE)
       (auto intro: P_join_app P_join_app_beta P_join_app_fix simp: param_def P_prefix)
next
  case Beta
  then show ?case
    by (elim P_appE)
       (auto intro: P_join_beta P_join_sym[OF P_join_app_beta] dest: P_join_sym)
next
  case Fix
  then show ?case
    by (elim P_appE)
       (auto simp: P_prefix param_def intro: P_join_unfold P_join_sym[OF P_join_app_fix]
          dest: P_join_sym intro: P_join_prefix elim!: P_famE)
next
  case CApp
  then show ?case
    by (elim P_cappE) (auto intro: P_join_capp P_join_capp_beta)
next
  case CBeta
  then show ?case
    by (elim P_cappE)
       (auto intro: P_join_cbeta P_join_sym[OF P_join_capp_beta] dest: P_join_sym)
next
  case Pattern
  then show ?case
    by (elim P_patE) (auto intro: P_join_pattern P_join_pattern_false)
next
  case PatternFalse
  then show ?case
    by (elim P_patE)
       (meson P_join_sym P_join_pattern_false)+
next
  case CAbs
  then show ?case by (elim P_cabsE) (auto intro: P_join_cabs)
next
  case CPi
  then show ?case by (elim P_cpiE) (auto intro: P_join_cpi)
qed (auto elim: P_starE P_bulletE P_varE P_famE
       intro: P.Star P.Bullet P.Var P.Fam simp: P_join_def)

theorem confluence:
 "Par W a a1 R \<Longrightarrow> Par W a a2 R \<Longrightarrow> \<exists>b. Par W a1 b R \<and> Par W a2 b R"
proof -
  assume a1: "Par W a a1 R" and a2: "Par W a a2 R"
  have join: "P_join W a1 a2 R" by (rule P_diamond[OF Par_P[OF a1] Par_P[OF a2]])
  then obtain b where b1: "P W a1 b R" and b2: "P W a2 b R" unfolding P_join_def by blast
  show "\<exists>b. Par W a1 b R \<and> Par W a2 b R"
    by (intro exI[of _ b] conjI P_Par b1 b2)
qed

subsection \<open>Scope of typing and equality judgments\<close>

fun scoped_constraint where
  "scoped_constraint (Eq a b A R) = (scoped 0 a \<and> scoped 0 b \<and> scoped 0 A)"

fun scoped_sort where
  "scoped_sort (Tm A) = scoped 0 A"
| "scoped_sort (Co p) = scoped_constraint p"

lemma scoped_CPi [simp]: "scoped 0 (a_CPi p B) \<longleftrightarrow> scoped_constraint p \<and> scoped 0 B"
  by (cases p) auto

lemma PropWff_scoped: "PropWff G p \<Longrightarrow> scoped_constraint p"
  and Typing_scoped: "Typing G a A \<Longrightarrow> scoped 0 a \<and> scoped 0 A"
  and Iso_scoped: "Iso G D p q \<Longrightarrow> scoped_constraint p \<and> scoped_constraint q"
  and DefEq_scoped: "DefEq G D a b A R \<Longrightarrow> scoped 0 a \<and> scoped 0 b \<and> scoped 0 A"
  and Ctx_scoped: "Ctx G \<Longrightarrow> \<forall>x s. binds x s G \<longrightarrow> scoped_sort s"
  apply (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  apply (auto simp: scoped_co_identity dest: cofinite_has intro: scoped_tm_open elim!: scoped_CPiE)
  by (metis scoped_sort.simps scoped_constraint.simps)+

lemma PropWff_ctx: "PropWff G p \<Longrightarrow> Ctx G"
  and Typing_ctx: "Typing G a A \<Longrightarrow> Ctx G"
  and Iso_ctx_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_ctx_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_ctx_aux: "Ctx G \<Longrightarrow> True"
  by (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts) auto

lemma Typing_no_pattern_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_no_pattern: "Typing G a A \<Longrightarrow> (\<forall>r b F ps c d. a \<noteq> a_Pattern r b F ps c d)"
  and Iso_no_pattern_aux: "Iso G D p q \<Longrightarrow> True"
  and Eq_no_pattern_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_no_pattern_aux: "Ctx G \<Longrightarrow> True"
  by (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts) auto

subsection \<open>Primitive contraction and reduction scope\<close>

lemma beta_cases:
  assumes "Beta a b R"
  obtains (Term) h rho u where "a = a_App (a_UAbs rho h) (Rho rho) u" "b = open_tm_wrt_tm h u"
    "Value R (a_UAbs rho h)" "lc_tm u"
  | (Coer) h where "a = a_CApp (a_UCAbs h) g_Triv" "b = open_tm_wrt_co h g_Triv"
  | (Fix) t u where "a = fix_redex t u" "b = fix_unfold u"
  | (Pat) s F ps t u where "a = a_Pattern Nom s F ps t u" "b = u"
  using assms by (cases rule: Beta.cases)
    (auto simp: toplevel_def rename_fix match_fix intro: Term Coer Fix Pat)

lemma scoped_beta_imp: "Beta a b R \<Longrightarrow> scoped 0 a \<longrightarrow> scoped 0 b"
  and scoped_reduction_imp: "reduction_in_one a b R \<Longrightarrow> scoped 0 a \<longrightarrow> scoped 0 b"
  and scoped_reductions_imp: "reduction a b R \<Longrightarrow> scoped 0 a \<longrightarrow> scoped 0 b"
  by (induction rule: Beta_reduction_in_one_reduction.inducts)
     (auto simp: toplevel_def rename_fix match_fix scoped_co_identity
       dest: cofinite_has intro: scoped_tm_open)

lemma scoped_reduction_target:
  "reduction_in_one a b R \<Longrightarrow> scoped 0 a \<Longrightarrow> scoped 0 b"
  by (rule scoped_reduction_imp[rule_format])

subsection \<open>Free variables and unsaturated paths\<close>

lemma scoped_fv_open_member:
  "scoped n a \<Longrightarrow>
    (z |\<in>| fv_tm_tm_tm a \<longrightarrow> z |\<in>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u a)) \<and>
    (z |\<in>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) \<longrightarrow>
      z |\<in>| fv_tm_tm_tm a \<or> z |\<in>| fv_tm_tm_tm u)"
  by (induction n a arbitrary: k rule: scoped.induct) (auto split: if_splits)

lemma scoped_fv_open:
  assumes "scoped n a"
  shows "fv_tm_tm_tm a |\<subseteq>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) \<and>
    fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) |\<subseteq>| (fv_tm_tm_tm a |\<union>| fv_tm_tm_tm u)"
  using scoped_fv_open_member[OF assms, of _ k u] by (auto simp: fsubset_iff)

lemma Beta_fv:
  assumes "Beta a b R" "scoped 0 a"
  shows "fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  using assms(1)
proof (cases rule: beta_cases)
  case (Term h rho u)
  from assms(2) Term(1) have "scoped 1 h" by simp
  from scoped_fv_open[OF this, of 0 u] show ?thesis using Term(1,2)
    by (auto simp: fsubset_iff)
next
  case (Coer h)
  then show ?thesis using assms(2) by (auto simp: scoped_co_identity fsubset_iff)
next
  case Fix then show ?thesis by (auto simp: fsubset_iff)
next
  case Pat then show ?thesis by (auto simp: fsubset_iff)
qed

lemma beta_fv_subset: "Beta a b R \<Longrightarrow> scoped 0 a \<longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  by (intro impI Beta_fv)

lemma step_fv_subset: "reduction_in_one a b R \<Longrightarrow>
    scoped 0 a \<longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  and reduction_fv_subset: "reduction a b R \<Longrightarrow>
    scoped 0 a \<longrightarrow> fv_tm_tm_tm b |\<subseteq>| fv_tm_tm_tm a"
  and beta_fv_aux: "Beta a b R \<Longrightarrow> True"
proof (induction rule: Beta_reduction_in_one_reduction.inducts(2,3,1))
  case (E_AbsTerm L a a' R)
  show ?case
  proof
    assume a: "scoped 0 (a_UAbs Irrel a)"
    show "fv_tm_tm_tm (a_UAbs Irrel a') |\<subseteq>| fv_tm_tm_tm (a_UAbs Irrel a)"
      unfolding fv_tm_tm_tm.simps fsubset_iff
    proof (intro allI impI)
      fix z assume z: "z |\<in>| fv_tm_tm_tm a'"
      obtain x where fresh: "x |\<notin>| (L |\<union>| {|z|})" using fresh_nat by blast
      have sa: "scoped 0 (open_tm_wrt_tm a (a_Var_f x))" using a by simp
      have p: "reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
        using spec[OF E_AbsTerm.IH, of x] fresh by simp
      have sa': "scoped 1 a'" using scoped_reduction_target[OF p sa] by simp
      have sub: "fv_tm_tm_tm (open_tm_wrt_tm a' (a_Var_f x)) |\<subseteq>|
                fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))"
        using spec[OF E_AbsTerm.IH, of x] fresh sa by simp
      from scoped_fv_open[OF sa', of 0 "a_Var_f x"] z sub
      have zz: "z |\<in>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))"
        by (auto simp: fsubset_iff)
      have "scoped 1 a" using a by simp
      from scoped_fv_open[OF this, of 0 "a_Var_f x"] zz fresh
      show "z |\<in>| fv_tm_tm_tm a" by (auto simp: fsubset_iff)
    qed
  qed
next
  case E_Prim show ?case by (rule beta_fv_subset[OF E_Prim.hyps(1)])
qed (auto simp: fsubset_iff dest: scoped_reduction_target intro: Beta_fv)

lemma RolePath_length: "RolePath a rs \<Longrightarrow> length rs \<le> 1"
  by (induction rule: RolePath.induct) (auto simp: toplevel_def)

lemma RolePath_not_abs [simp]: "\<not> RolePath (a_UAbs rho a) rs"
  by (auto elim: RolePath.cases)

lemma RolePath_not_cabs [simp]: "\<not> RolePath (a_UCAbs a) rs"
  by (auto elim: RolePath.cases)

inductive_cases
  reduction_famE: "reduction_in_one (a_Fam F) b R" and
  reduction_appE: "reduction_in_one (a_App a nu b) t R" and
  reduction_cappE: "reduction_in_one (a_CApp a g_Triv) t R"

lemma unsaturated_role_path_stuck:
  assumes "RolePath a rs"
  shows "rs \<noteq> [] \<longrightarrow> (\<forall>b R. \<not> reduction_in_one a b R)"
  using assms
proof (induction rule: RolePath.induct)
  case (RolePath_IApp a Rs)
  show ?case
  proof (intro impI allI notI)
    fix b R
    assume ne: "Rs \<noteq> []" and p: "reduction_in_one (a_App a (Rho Irrel) a_Bullet) b R"
    from p RolePath_IApp.IH ne RolePath_IApp.hyps
    show False by (elim reduction_appE beta_cases) auto
  qed
next
  case (RolePath_CApp a Rs)
  show ?case
  proof (intro impI allI notI)
    fix b R
    assume ne: "Rs \<noteq> []" and p: "reduction_in_one (a_CApp a g_Triv) b R"
    from p RolePath_CApp.IH ne RolePath_CApp.hyps
    show False by (elim reduction_cappE beta_cases) auto
  qed
next
  case RolePath_Const
  then show ?case by (auto elim: reduction_famE beta_cases)
qed (auto simp: toplevel_def dest: RolePath_length)

subsection \<open>Types before conversion\<close>

definition type_conversion where
  "type_conversion G A B \<longleftrightarrow>
    (A = B \<or> (DefEq G (ctx_dom G) A B a_Star Rep \<and> Typing G B a_Star))"

lemma type_conversion_refl [simp]: "type_conversion G A A"
  by (simp add: type_conversion_def)

lemma type_conversion_step:
  "type_conversion G A B \<Longrightarrow> DefEq G (ctx_dom G) B C a_Star Rep \<Longrightarrow>
     Typing G C a_Star \<Longrightarrow> type_conversion G A C"
  unfolding type_conversion_def by (blast intro: PropWff_Typing_Iso_DefEq_Ctx.E_Trans)

lemma typing_after_conversion:
  "Typing G a A \<Longrightarrow> type_conversion G A B \<Longrightarrow> Typing G a B"
  unfolding type_conversion_def by (blast intro: PropWff_Typing_Iso_DefEq_Ctx.E_Conv)

lemma DefEq_after_conversion:
  "DefEq G D a b A R \<Longrightarrow> type_conversion G A B \<Longrightarrow> DefEq G D a b B R"
  unfolding type_conversion_def by (blast intro: PropWff_Typing_Iso_DefEq_Ctx.E_EqConv)

fun typing_shape :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "typing_shape G (a_App f (Rho Rel) t) T =
    (\<exists>A B. T = open_tm_wrt_tm B t \<and> Typing G f (a_Pi Rel A B) \<and> Typing G t A)"
| "typing_shape G (a_App f (Rho Irrel) t) T =
    (t = a_Bullet \<and> (\<exists>A B u. T = open_tm_wrt_tm B u \<and> Typing G f (a_Pi Irrel A B) \<and> Typing G u A))"
| "typing_shape G (a_App f (Role r) t) T =
    (\<exists>A B rs. T = open_tm_wrt_tm B t \<and> Typing G f (a_Pi Rel A B) \<and>
       Typing G t A \<and> RolePath f (r#rs))"
| "typing_shape G (a_CApp f g) T =
    (g = g_Triv \<and> (\<exists>a b A r B. T = open_tm_wrt_co B g_Triv \<and>
       Typing G f (a_CPi (Eq a b A r) B) \<and> DefEq G (ctx_dom G) a b A r))"
| "typing_shape G (a_UAbs rho a) T =
    (\<exists>A B L. T = a_Pi rho A B \<and> Typing G A a_Star \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow>
        Typing ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) \<and>
      (\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))))"
| "typing_shape G (a_UCAbs a) T =
    (\<exists>p B L. T = a_CPi p B \<and> PropWff G p \<and>
       (\<forall>x. x |\<notin>| L \<longrightarrow>
          Typing ((x,Co p)#G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))))"
| "typing_shape G (a_Pi rho A B) T =
    (T = a_Star \<and> Typing G A a_Star \<and>
       (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ((x,Tm A)#G) (open_tm_wrt_tm B (a_Var_f x)) a_Star))"
| "typing_shape G (a_CPi p B) T =
    (T = a_Star \<and> PropWff G p \<and>
       (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ((x,Co p)#G) (open_tm_wrt_co B (g_Var_f x)) a_Star))"
| "typing_shape G (a_Fam F) T = (F = Fix \<and> T = FixTy \<and> Ctx G \<and> Typing [] FixTy a_Star)"
| "typing_shape G a T = True"

lemma typing_shape_witness:
  "typing_shape G a B \<Longrightarrow> \<exists>C. typing_shape G a C \<and> type_conversion G C B"
  by (intro exI[of _ B]) simp

lemma PropWff_shape_aux: "PropWff G p \<Longrightarrow> True"
  and typing_generation:
    "Typing G a B \<Longrightarrow> \<exists>C. typing_shape G a C \<and> type_conversion G C B"
  and Iso_shape_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_shape_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_shape_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Pi L A G B rho)
  have "typing_shape G (a_Pi rho A B) a_Star" using E_Pi.IH(1) E_Pi.hyps
    by (simp; intro exI[of _ L]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case (E_Abs L A G a B rho)
  have "typing_shape G (a_UAbs rho a) (a_Pi rho A B)" using E_Abs.IH(1) E_Abs.hyps
    by (simp; intro exI[of _ L]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case (E_CPi L p G B)
  have "typing_shape G (a_CPi p B) a_Star" using E_CPi.IH(1) E_CPi.hyps
    by (simp; intro exI[of _ L]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case (E_CAbs L p G a B)
  have "typing_shape G (a_UCAbs a) (a_CPi p B)" using E_CAbs.IH(1) E_CAbs.hyps
    by (simp; intro exI[of _ L]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case E_Conv
  then show ?case by (blast intro: type_conversion_step)
next
  case (E_Star G)
  have "typing_shape G a_Star a_Star" by simp
  then show ?case by (rule typing_shape_witness)
next
  case (E_Var G x A)
  have "typing_shape G (a_Var_f x) A" by simp
  then show ?case by (rule typing_shape_witness)
next
  case (E_App G f A B b)
  have "typing_shape G (a_App f (Rho Rel) b) (open_tm_wrt_tm B b)"
    using E_App.hyps by (simp; intro exI[of _ A] exI[of _ B]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case (E_TApp G f A B b r Rs)
  have "typing_shape G (a_App f (Role r) b) (open_tm_wrt_tm B b)"
    unfolding typing_shape.simps
    apply (rule exI[of _ A])
    apply (rule exI[of _ B])
    apply (rule exI[of _ Rs])
    using E_TApp.hyps by simp
  then show ?case by (rule typing_shape_witness)
next
  case (E_IApp G f A B b)
  have "typing_shape G (a_App f (Rho Irrel) a_Bullet) (open_tm_wrt_tm B b)"
    using E_IApp.hyps by (simp; intro exI[of _ A] exI[of _ B] exI[of _ b]; simp)
  then show ?case by (rule typing_shape_witness)
next
  case (E_CApp G f a b A r B)
  have "typing_shape G (a_CApp f g_Triv) (open_tm_wrt_co B g_Triv)"
    using E_CApp.hyps by (simp; intro exI[of _ a] exI[of _ b] exI[of _ A] exI[of _ r] exI[of _ B]; simp)
  then show ?case by (rule typing_shape_witness)
qed (auto simp: toplevel_def intro!: typing_shape_witness)


subsection \<open>Lifting primitive preservation through evaluation contexts\<close>

lemma preservation_conversion:
  assumes "Typing G b B" "DefEq G D a b B R" "type_conversion G B A"
  shows "Typing G b A \<and> DefEq G D a b A R"
  by (intro conjI typing_after_conversion[OF assms(1,3)] DefEq_after_conversion[OF assms(2,3)])

lemma primitive_typing_implies_step_preservation:
  assumes beta: "\<And>a b R G A. Beta a b R \<Longrightarrow> Typing G a A \<Longrightarrow> Typing G b A"
  shows primitive_typing_step_aux: "Beta a b R \<Longrightarrow> True"
    and step_preservation_general: "reduction_in_one a b R \<Longrightarrow>
      (\<forall>G A D. Typing G a A \<longrightarrow> Typing G b A \<and> DefEq G D a b A R)"
    and primitive_typing_reduction_aux: "reduction a b R \<Longrightarrow> True"
proof (induction rule: Beta_reduction_in_one_reduction.inducts)
  case (E_AbsTerm L a a' R)
  show ?case
  proof (intro allI impI)
    fix G A D assume t: "Typing G (a_UAbs Irrel a) A"
    from typing_generation[OF t] obtain C where m: "type_conversion G C A"
      and u: "typing_shape G (a_UAbs Irrel a) C" by blast
    from u obtain U B N where e: "C = a_Pi Irrel U B" and d: "Typing G U a_Star"
      and old: "\<forall>x. x |\<notin>| N \<longrightarrow>
          Typing ((x,Tm U)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      and irr: "\<forall>x. x |\<notin>| N \<longrightarrow> RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))" by auto
    let ?M = "L |\<union>| N"
    have sub: "\<forall>x. x |\<notin>| ?M \<longrightarrow>
      Typing ((x,Tm U)#G) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) \<and>
      DefEq ((x,Tm U)#G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R \<and>
      RhoCheck Irrel x (open_tm_wrt_tm a' (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fr: "x |\<notin>| ?M"
      from spec[OF old, of x] fr have ty: "Typing ((x,Tm U)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))" by simp
      with spec[OF E_AbsTerm.IH, of x] fr have red:
        "reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) R"
        and aft: "Typing ((x,Tm U)#G) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
        and eq: "DefEq ((x,Tm U)#G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R"
        by simp_all
      from spec[OF irr, of x] fr have r: "RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))" by simp
      then have no: "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))" by (cases rule: RhoCheck.cases) auto
      have sc: "scoped 0 (open_tm_wrt_tm a (a_Var_f x))" using Typing_scoped[OF ty] by blast
      have "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm a' (a_Var_f x))"
        using step_fv_subset[OF red, rule_format, OF sc] no by (auto simp: fsubset_iff)
      with aft eq show "Typing ((x,Tm U)#G) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) \<and>
        DefEq ((x,Tm U)#G) D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) R \<and>
        RhoCheck Irrel x (open_tm_wrt_tm a' (a_Var_f x))" by (auto intro: RhoCheck.Rho_IrrRel)
    qed
    have typed: "Typing G (a_UAbs Irrel a') (a_Pi Irrel U B)"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Abs[where L="?M", OF _ d]) (use sub in \<open>simp_all\<close>)
    have deq: "DefEq G D (a_UAbs Irrel a) (a_UAbs Irrel a') (a_Pi Irrel U B) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AbsCong[where L="?M", OF _ d])
         (use sub irr in \<open>auto\<close>)
    show "Typing G (a_UAbs Irrel a') A \<and> DefEq G D (a_UAbs Irrel a) (a_UAbs Irrel a') A R"
      by (rule preservation_conversion[OF typed deq m[unfolded e]])
  qed
next
  case (E_AppLeft t f f' R nu)
  show ?case
  proof (intro allI impI)
    fix G A D assume ty: "Typing G (a_App f nu t) A"
    from typing_generation[OF ty] obtain C where conv: "type_conversion G C A"
      and s: "typing_shape G (a_App f nu t) C" by blast
    show "Typing G (a_App f' nu t) A \<and> DefEq G D (a_App f nu t) (a_App f' nu t) A R"
    proof (cases nu)
      case (Rho rho)
      then show ?thesis
      proof (cases rho)
        case Rel
        from s Rho Rel obtain U B where e: "C = open_tm_wrt_tm B t"
          and ft: "Typing G f (a_Pi Rel U B)" and at: "Typing G t U" by auto
        from E_AppLeft.IH ft have ff: "Typing G f' (a_Pi Rel U B)"
          and eq: "DefEq G D f f' (a_Pi Rel U B) R" by blast+
        have typed: "Typing G (a_App f' (Rho Rel) t) C"
          unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_App[OF ff at])
        have deq: "DefEq G D (a_App f (Rho Rel) t) (a_App f' (Rho Rel) t) C R"
          unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AppCong[OF eq PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF at]])
        show ?thesis unfolding Rho Rel by (rule preservation_conversion[OF typed deq conv])
      next
        case Irrel
        from s Rho Irrel obtain U B u where e: "C = open_tm_wrt_tm B u" "t = a_Bullet"
          and ft: "Typing G f (a_Pi Irrel U B)" and at: "Typing G u U" by auto
        from E_AppLeft.IH ft have ff: "Typing G f' (a_Pi Irrel U B)"
          and eq: "DefEq G D f f' (a_Pi Irrel U B) R" by blast+
        have typed: "Typing G (a_App f' (Rho Irrel) a_Bullet) C"
          unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF ff at])
        have deq: "DefEq G D (a_App f (Rho Irrel) a_Bullet) (a_App f' (Rho Irrel) a_Bullet) C R"
          unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IAppCong[OF eq at])
        show ?thesis unfolding Rho Irrel e(2) by (rule preservation_conversion[OF typed deq conv])
      qed
    next
      case (Role r)
      with s obtain rs where rp: "RolePath f (r#rs)" by auto
      from unsaturated_role_path_stuck[OF rp] E_AppLeft.hyps show ?thesis by simp
    qed
  qed
next
  case (E_CAppLeft f f' R)
  show ?case
  proof (intro allI impI)
    fix G A D assume ty: "Typing G (a_CApp f g_Triv) A"
    from typing_generation[OF ty] obtain C where conv: "type_conversion G C A"
      and s: "typing_shape G (a_CApp f g_Triv) C" by blast
    from s obtain a b U r B where e: "C = open_tm_wrt_co B g_Triv"
      and ft: "Typing G f (a_CPi (Eq a b U r) B)"
      and at: "DefEq G (ctx_dom G) a b U r" by auto
    from E_CAppLeft.IH ft have ff: "Typing G f' (a_CPi (Eq a b U r) B)"
      and eq: "DefEq G D f f' (a_CPi (Eq a b U r) B) R" by blast+
    have typed: "Typing G (a_CApp f' g_Triv) C"
      unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF ff at])
    have deq: "DefEq G D (a_CApp f g_Triv) (a_CApp f' g_Triv) C R"
      unfolding e by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAppCong[OF eq at])
    show "Typing G (a_CApp f' g_Triv) A \<and> DefEq G D (a_CApp f g_Triv) (a_CApp f' g_Triv) A R"
      by (rule preservation_conversion[OF typed deq conv])
  qed
next
  case E_Pattern
  then show ?case by (auto dest: Typing_no_pattern)
next
  case E_Prim
  then show ?case by (auto intro: beta PropWff_Typing_Iso_DefEq_Ctx.E_Beta)
qed auto

lemma beta_fix:
  assumes "lc_tm t" "lc_tm u"
  shows "Beta (fix_redex t u) (fix_unfold u) R"
proof -
  obtain y where "y |\<notin>| (fv_tm_tm_tm (fix_redex t u) |\<union>| fv_tm_tm_tm FixPat)"
    using fresh_nat by blast
  then have rn: "Rename FixPat FixDef (fix_redex a_Bullet (a_Var_f y))
     (fix_unfold (a_Var_f y)) (fv_tm_tm_tm (fix_redex t u) |\<union>| fv_tm_tm_tm FixPat) {|y|}"
    by (simp add: rename_fix)
  have mt: "MatchSubst (fix_redex t u) (fix_redex a_Bullet (a_Var_f y))
     (fix_unfold (a_Var_f y)) (fix_unfold u)"
    using assms by (simp add: match_fix lc_co_lc_brs_lc_tm_lc_constraint.intros)
  show ?thesis by (rule Beta_reduction_in_one_reduction.Beta_Axiom[OF fix_in_signature rn mt SubRole.NomBot])
qed

lemma ctx_dom_mem [simp]: "x |\<in>| ctx_dom G \<longleftrightarrow> (\<exists>b. binds x b G)"
  by (induction G) (auto split: prod.splits)

subsection \<open>Weakening the set of available assumptions\<close>

lemma PropWff_avail_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_avail_aux: "Typing G a A \<Longrightarrow> True"
  and Iso_avail: "Iso G D p q \<Longrightarrow> (\<forall>E. D |\<subseteq>| E \<longrightarrow> Iso G E p q)"
  and DefEq_avail: "DefEq G D a b A R \<Longrightarrow> (\<forall>E. D |\<subseteq>| E \<longrightarrow> DefEq G E a b A R)"
  and Ctx_avail_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_PiCong G D A1 A2 r L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    have d: "DefEq G F A1 A2 a_Star r" using spec[OF E_PiCong.IH(1), of F] f by simp
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow> DefEq ([(x,Tm A1)]@G) F
       (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star r"
      using E_PiCong.IH(2) f by blast
    show "DefEq G F (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star r"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiCong[OF d body E_PiCong.hyps(2-4)])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B r rho)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow> DefEq ([(x,Tm A1)]@G) F
       (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))
       (open_tm_wrt_tm B (a_Var_f x)) r"
      using E_AbsCong.IH(1) f by blast
    show "DefEq G F (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B) r"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AbsCong[OF body E_AbsCong.hyps(1-3)])
  qed
next
  case (E_CPiCong G D a1 b1 A1 r a2 b2 A2 L A B r')
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    have d: "Iso G F (Eq a1 b1 A1 r) (Eq a2 b2 A2 r)" using spec[OF E_CPiCong.IH(1), of F] f by simp
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow> DefEq ([(x,Co (Eq a1 b1 A1 r))]@G) F
      (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) a_Star r'"
      using E_CPiCong.IH(2) f by blast
    show "DefEq G F (a_CPi (Eq a1 b1 A1 r) A) (a_CPi (Eq a2 b2 A2 r) B) a_Star r'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiCong[OF d body E_CPiCong.hyps(2-4)])
  qed
next
  case (E_CAbsCong L p G D a b B r)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow> DefEq ([(x,Co p)]@G) F
      (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) r"
      using E_CAbsCong.IH(1) f by blast
    show "DefEq G F (a_UCAbs a) (a_UCAbs b) (a_CPi p B) r"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAbsCong[OF body E_CAbsCong.hyps(1)])
  qed
next
  case (E_Trans G D a a1 A R b)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    from E_Trans.IH f have "DefEq G F a a1 A R" "DefEq G F a1 b A R" by simp_all
    then show "DefEq G F a b A R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Trans)
  qed
next
  case (E_Sub G D a b A R1 R2)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    from E_Sub.IH f have "DefEq G F a b A R1" by simp
    then show "DefEq G F a b A R2" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sub[OF _ E_Sub.hyps(2)])
  qed
next
  case (E_CAppCong G D a1 b1 a b A R B R')
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    from E_CAppCong.IH(1) f have "DefEq G F a1 b1 (a_CPi (Eq a b A R) B) R'" by simp
    then show "DefEq G F (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv) R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CAppCong[OF _ E_CAppCong.hyps(2)])
  qed
next
  case (E_CPiSnd G D a1 a2 A R B1 a1' a2' A' R' B2 R0)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    from E_CPiSnd.IH(1) f have "DefEq G F (a_CPi (Eq a1 a2 A R) B1) (a_CPi (Eq a1' a2' A' R') B2) a_Star R0" by simp
    then show "DefEq G F (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star R0"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiSnd[OF _ E_CPiSnd.hyps(2,3)])
  qed
next
  case (E_EqConv G D a b A R B)
  show ?case
  proof (intro allI impI)
    fix F assume f: "D |\<subseteq>| F"
    from E_EqConv.IH(1) f have "DefEq G F a b A R" by simp
    then show "DefEq G F a b B R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_EqConv[OF _ E_EqConv.hyps(2,3)])
  qed
next
  case (E_PropCong G D A1 A2 A R B1 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_PropCong.IH(1)[rule_format, OF ext]
    note d2 = E_PropCong.IH(2)[rule_format, OF ext]
    show "Iso G H (Eq A1 B1 A R) (Eq A2 B2 A R)" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PropCong[OF d1 d2])
  qed
next
  case (E_IsoConv G D A B R0 A1 A2 R)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_IsoConv.IH(1)[rule_format, OF ext]
    show "Iso G H (Eq A1 A2 A R) (Eq A1 A2 B R)" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IsoConv[OF d1 E_IsoConv.hyps(2) E_IsoConv.hyps(3)])
  qed
next
  case (E_CPiFst G D a1 a2 A R1 B1 b1 b2 B R2 B2 R')
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_CPiFst.IH(1)[rule_format, OF ext]
    show "Iso G H (Eq a1 a2 A R1) (Eq b1 b2 B R2)" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiFst[OF d1])
  qed
next
  case (E_Assn G c a b A R D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    from ext E_Assn.hyps(3) have available: "c |\<in>| H" by (rule fsubsetD)
    show "DefEq G H a b A R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Assn[OF E_Assn.hyps(1) E_Assn.hyps(2) available])
  qed
next
  case (E_Refl G a A D R)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    show "DefEq G H a a A R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF E_Refl.hyps(1)])
  qed
next
  case (E_Sym G D b a A R)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_Sym.IH(1)[rule_format, OF ext]
    show "DefEq G H a b A R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sym[OF d1])
  qed
next
  case (E_Beta G a1 B a2 R D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    show "DefEq G H a1 a2 B R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Beta[OF E_Beta.hyps(1) E_Beta.hyps(2) E_Beta.hyps(3)])
  qed
next
  case (E_AppCong G D a1 b1 A B R' a2 b2)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_AppCong.IH(1)[rule_format, OF ext]
    note d2 = E_AppCong.IH(2)[rule_format, OF ext]
    show "DefEq G H (a_App a1 (Rho Rel) a2) (a_App b1 (Rho Rel) b2) (open_tm_wrt_tm B a2) R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_AppCong[OF d1 d2])
  qed
next
  case (E_TAppCong G D a1 b1 A B R' a2 b2 R Rs)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_TAppCong.IH(1)[rule_format, OF ext]
    note d2 = E_TAppCong.IH(2)[rule_format, OF ext]
    show "DefEq G H (a_App a1 (Role R) a2) (a_App b1 (Role R) b2) (open_tm_wrt_tm B a2) R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_TAppCong[OF d1 d2 E_TAppCong.hyps(3) E_TAppCong.hyps(4) E_TAppCong.hyps(5)])
  qed
next
  case (E_IAppCong G D a1 b1 A B R a)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_IAppCong.IH(1)[rule_format, OF ext]
    show "DefEq G H (a_App a1 (Rho Irrel) a_Bullet) (a_App b1 (Rho Irrel) a_Bullet) (open_tm_wrt_tm B a) R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IAppCong[OF d1 E_IAppCong.hyps(2)])
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2 R')
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_PiFst.IH(1)[rule_format, OF ext]
    show "DefEq G H A1 A2 a_Star R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiFst[OF d1])
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 R a1 a2)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_PiSnd.IH(1)[rule_format, OF ext]
    note d2 = E_PiSnd.IH(2)[rule_format, OF ext]
    show "DefEq G H (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star R" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF d1 d2])
  qed
next
  case (E_Cast G D a b A R a' b' A' R')
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_Cast.IH(1)[rule_format, OF ext]
    note d2 = E_Cast.IH(2)[rule_format, OF ext]
    show "DefEq G H a' b' A' R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Cast[OF d1 d2])
  qed
next
  case (E_IsoSnd G D a b A R1 a' b' A')
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_IsoSnd.IH(1)[rule_format, OF ext]
    show "DefEq G H A A' a_Star Rep" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_IsoSnd[OF d1])
  qed
next
  case (E_PatCong G D a a' A b1 b1' B R0 b2 b2' C Apps5 F A1 B')
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d1 = E_PatCong.IH(1)[rule_format, OF ext]
    note d2 = E_PatCong.IH(2)[rule_format, OF ext]
    note d3 = E_PatCong.IH(3)[rule_format, OF ext]
    note d4 = E_PatCong.IH(4)[rule_format, OF ext]
    show "DefEq G H (a_Pattern Nom a F Apps5 b1 b2) (a_Pattern Nom a' F Apps5 b1' b2') C R0" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PatCong[OF d1 d2 d3 E_PatCong.hyps(4) E_PatCong.hyps(5) d4 E_PatCong.hyps(7) E_PatCong.hyps(8)])
  qed
next
  case (E_LeftRel R' a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d5 = E_LeftRel.IH(5)[rule_format, OF ext]
    show "DefEq G H a a' (a_Pi Rel A B) R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftRel[OF E_LeftRel.hyps(1) E_LeftRel.hyps(2) E_LeftRel.hyps(3) E_LeftRel.hyps(4) E_LeftRel.hyps(5) E_LeftRel.hyps(6) d5 E_LeftRel.hyps(8)])
  qed
next
  case (E_LeftIrrel R' a F a' G A B b b' D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d5 = E_LeftIrrel.IH(5)[rule_format, OF ext]
    show "DefEq G H a a' (a_Pi Irrel A B) R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_LeftIrrel[OF E_LeftIrrel.hyps(1) E_LeftIrrel.hyps(2) E_LeftIrrel.hyps(3) E_LeftIrrel.hyps(4) E_LeftIrrel.hyps(5) E_LeftIrrel.hyps(6) d5 E_LeftIrrel.hyps(8)])
  qed
next
  case (E_Right R2 a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d5 = E_Right.IH(5)[rule_format, OF ext]
    show "DefEq G H b b' A (param R1 R2)" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Right[OF E_Right.hyps(1) E_Right.hyps(2) E_Right.hyps(3) E_Right.hyps(4) E_Right.hyps(5) E_Right.hyps(6) d5 E_Right.hyps(8)])
  qed
next
  case (E_CLeft R' a F a' G a1 a2 A R1 B D)
  show ?case
  proof (intro allI impI)
    fix H assume ext: "D |\<subseteq>| H"
    note d4 = E_CLeft.IH(4)[rule_format, OF ext]
    show "DefEq G H a a' (a_CPi (Eq a1 a2 A R1) B) R'" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CLeft[OF E_CLeft.hyps(1) E_CLeft.hyps(2) E_CLeft.hyps(3) E_CLeft.hyps(4) E_CLeft.hyps(5) d4])
  qed
qed auto

lemma DefEq_available:
  "DefEq G D a b A R \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> DefEq G E a b A R"
  using DefEq_avail by blast



subsection \<open>Single-variable substitution on erased syntax\<close>

type_synonym substitution = "(nat \<times> tm) option"

fun tm_instance :: "substitution \<Rightarrow> tm \<Rightarrow> tm" where
  "tm_instance None a = a"
| "tm_instance (Some (x,u)) a = tm_subst_tm_tm u x a"

fun instance_constraint where
  "instance_constraint s (Eq a b A r) = Eq (tm_instance s a) (tm_instance s b) (tm_instance s A) r"

fun substitution_scope where
  "substitution_scope None = True"
| "substitution_scope (Some (x,u)) = scoped 0 u"

fun substitution_names where
  "substitution_names None = {||}"
| "substitution_names (Some (x,u)) = ({|x|} |\<union>| fv_tm_tm_tm u)"

lemma substitution_cases:
  obtains (identity) "s = None" | (single) x u where "s = Some (x,u)"
  by (cases s) (auto split: prod.splits)

lemma instance_CPi [simp]:
  "tm_instance s (a_CPi p B) = a_CPi (instance_constraint s p) (tm_instance s B)"
  by (cases s rule: substitution_cases; cases p; simp)

lemma instance_simps [simp]:
  "tm_instance s a_Star = a_Star"
  "tm_instance s a_Bullet = a_Bullet"
  "tm_instance s (a_Fam F) = a_Fam F"
  "tm_instance s (a_UAbs rho a) = a_UAbs rho (tm_instance s a)"
  "tm_instance s (a_App a nu b) = a_App (tm_instance s a) nu (tm_instance s b)"
  "tm_instance s (a_Pi rho A B) = a_Pi rho (tm_instance s A) (tm_instance s B)"
  "tm_instance s (a_UCAbs a) = a_UCAbs (tm_instance s a)"
  "tm_instance s (a_CApp a g_Triv) = a_CApp (tm_instance s a) g_Triv"
  "tm_instance s (a_Pattern r a F ps b c) = a_Pattern r (tm_instance s a) F ps (tm_instance s b) (tm_instance s c)"
  by (cases s rule: substitution_cases; simp)+

lemma instance_constraint_None [simp]: "instance_constraint None p = p" by (cases p) simp
lemma instance_Var_b [simp]: "tm_instance s (a_Var_b n) = a_Var_b n"
proof (cases s)
  case None then show ?thesis by simp
next
  case (Some z)
  obtain x u where "z = (x,u)" by (cases z) auto
  with Some show ?thesis by simp
qed

lemma instance_FixTy [simp]: "tm_instance s FixTy = FixTy"
  by (simp add: FixTy_def)

lemma instance_fresh [simp]:
  "x |\<notin>| substitution_names s \<Longrightarrow> tm_instance s (a_Var_f x) = a_Var_f x"
  by (cases s) (auto split: prod.splits)

lemma instance_scope:
  "substitution_scope s \<Longrightarrow> scoped n a \<Longrightarrow> scoped n (tm_instance s a)"
  by (cases s) (auto split: prod.splits intro: scoped_subst)

lemma instance_open:
  "substitution_scope s \<Longrightarrow> scoped n a \<Longrightarrow>
   tm_instance s (open_tm_wrt_tm_rec k u a) =
     open_tm_wrt_tm_rec k (tm_instance s u) (tm_instance s a)"
  by (cases s) (auto split: prod.splits intro: scoped_subst_open_tm)

lemma instance_open_free:
  assumes "substitution_scope s" "scoped n a" "x |\<notin>| substitution_names s"
  shows "tm_instance s (open_tm_wrt_tm_rec k (a_Var_f x) a) =
    open_tm_wrt_tm_rec k (a_Var_f x) (tm_instance s a)"
  using instance_open[OF assms(1,2)] assms(3) by simp

lemma instance_co_open:
  assumes "substitution_scope s" "scoped 0 a"
  shows "tm_instance s (open_tm_wrt_co a g) = open_tm_wrt_co (tm_instance s a) g"
  using scoped_co_identity[OF assms(2)] scoped_co_identity[OF instance_scope[OF assms]]
  by simp

lemma scoped_subst_fresh:
  "scoped n a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> tm_subst_tm_tm u x a = a"
  by (induction n a rule: scoped.induct) auto

lemma scoped_subst_fv:
  "scoped n a \<Longrightarrow> y |\<notin>| fv_tm_tm_tm a \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow>
   y |\<notin>| fv_tm_tm_tm (tm_subst_tm_tm u x a)"
  by (induction n a rule: scoped.induct) (auto split: if_splits)

lemma instance_RhoCheck:
  assumes "RhoCheck rho y a" "scoped 0 a" "y |\<notin>| substitution_names s"
  shows "RhoCheck rho y (tm_instance s a)"
proof (cases rho)
  case Rel
  then show ?thesis by (simp add: RhoCheck.Rho_Rel)
next
  case Irrel
  with assms(1) have f: "y |\<notin>| fv_tm_tm_tm a" by (cases rule: RhoCheck.cases) auto
  have "y |\<notin>| fv_tm_tm_tm (tm_instance s a)"
  proof (cases s rule: substitution_cases)
    case identity
    with f show ?thesis by simp
  next
    case (single x u)
    with assms(3) have u: "y |\<notin>| fv_tm_tm_tm u" by simp
    from scoped_subst_fv[OF assms(2) f u, of x] single show ?thesis by simp
  qed
  with Irrel show ?thesis by (simp add: RhoCheck.Rho_IrrRel)
qed

lemma instance_RolePath:
  assumes p: "RolePath a rs" and sc: "scoped 0 a" and s: "substitution_scope s"
  shows "RolePath (tm_instance s a) rs"
  using p sc
  by (induction rule: RolePath.induct) (auto intro: RolePath.intros scoped_lc instance_scope[OF s])

lemma instance_CasePath:
  assumes p: "CasePath R a F" and sc: "scoped 0 a" and s: "substitution_scope s"
  shows "CasePath R (tm_instance s a) F"
proof -
  from case_path_spine[OF p sc] obtain fs where "F = Fix" and a: "spine a = Some fs" "clear_spine fs" by blast
  moreover have "spine (tm_instance s a) = Some fs" using a(1)
    by (cases s) (auto split: prod.splits intro: spine_subst)
  ultimately show ?thesis using instance_scope[OF s sc] by (auto intro: spine_case_path)
qed

lemma instance_Value:
  "Value R a \<Longrightarrow> scoped 0 a \<Longrightarrow> substitution_scope s \<Longrightarrow> Value R (tm_instance s a)"
  by (cases s) (auto split: prod.splits intro: value_subst)

lemma instance_Beta:
  assumes p: "Beta a b R" and sc: "scoped 0 a" and s: "substitution_scope s"
  shows "Beta (tm_instance s a) (tm_instance s b) R"
  using p
proof (cases rule: beta_cases)
  case (Term h rho u)
  have sc': "scoped 1 h" "scoped 0 u" "scoped 0 (a_UAbs rho h)" using sc Term(1) by simp_all
  have val: "Value R (a_UAbs rho (tm_instance s h))" using instance_Value[OF Term(3) sc'(3) s] by simp
  have lc: "lc_tm (tm_instance s u)" by (rule scoped_lc[OF instance_scope[OF s sc'(2)]])
  have b: "tm_instance s (open_tm_wrt_tm h u) = open_tm_wrt_tm (tm_instance s h) (tm_instance s u)"
    by (rule instance_open[OF s sc'(1)])
  show ?thesis unfolding Term(1,2) b
    using Beta_reduction_in_one_reduction.Beta_AppAbs[OF lc val] by simp
next
  case (Coer h)
  have s0: "scoped 0 h" using sc Coer(1) by simp
  have lc: "lc_tm (a_UCAbs (tm_instance s h))" using instance_scope[OF s s0] by (auto intro!: scoped_lc)
  show ?thesis unfolding Coer(1,2) instance_co_open[OF s s0]
    using Beta_reduction_in_one_reduction.Beta_CAppCAbs[OF lc, of R] by simp
next
  case (Fix t u)
  have s0: "scoped 0 t" "scoped 0 u" using sc Fix(1) by simp_all
  show ?thesis unfolding Fix(1,2)
    using beta_fix[OF scoped_lc[OF instance_scope[OF s s0(1)]] scoped_lc[OF instance_scope[OF s s0(2)]], of R]
    by simp
next
  case (Pat a F ps t u)
  have s0: "scoped 0 a" "scoped 0 t" "scoped 0 u" using sc Pat(1) by simp_all
  from p Pat(1) have val: "Value Nom a"
    by (cases rule: Beta.cases) (auto simp: toplevel_def rename_fix match_fix)
  show ?thesis unfolding Pat(1,2)
    using instance_Value[OF val s0(1) s] scoped_lc[OF instance_scope[OF s s0(2)]]
      scoped_lc[OF instance_scope[OF s s0(3)]]
    by (simp add: Beta_reduction_in_one_reduction.Beta_PatternFalse)
qed

subsection \<open>Transport between typing contexts\<close>

definition extends_context where
  "extends_context G H \<longleftrightarrow> Ctx H \<and> set G \<subseteq> set H"

lemma extends_refl: "Ctx G \<Longrightarrow> extends_context G G"
  unfolding extends_context_def by simp

lemma extends_trans: "extends_context G H \<Longrightarrow> extends_context H K \<Longrightarrow> extends_context G K"
  unfolding extends_context_def by auto

lemma extends_ctx: "extends_context G H \<Longrightarrow> Ctx H"
  unfolding extends_context_def by blast

lemma extends_member: "extends_context G H \<Longrightarrow> a \<in> set G \<Longrightarrow> a \<in> set H"
  unfolding extends_context_def by blast

lemma extends_domain: "extends_context G H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  unfolding fsubset_iff ctx_dom_mem by (meson extends_member)

lemma extends_domain_member: "(x,b) \<in> set G \<Longrightarrow> x |\<in>| ctx_dom G"
  unfolding ctx_dom_mem by blast

lemma extends_cons: "Ctx (b#G) \<Longrightarrow> extends_context G (b#G)"
  unfolding extends_context_def by auto

fun evidence where
  "evidence G D (Eq a b A R) = DefEq G D a b A R"

lemma assumption_evidence:
  "Ctx G \<Longrightarrow> (x,Co p) \<in> set G \<Longrightarrow> x |\<in>| D \<Longrightarrow> evidence G D p"
  by (cases p) (auto intro: PropWff_Typing_Iso_DefEq_Ctx.E_Assn)

lemma evidence_available:
  "evidence G D p \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> evidence G E p"
  by (cases p) (auto intro: DefEq_available)

text \<open>
  A context image interprets each source binding in every well-formed
  extension of the target context. This lets the interpretation survive
  the fresh extensions introduced by the binder rules.
\<close>

definition context_image where
  "context_image s G H \<longleftrightarrow>
    Ctx H \<and>
    (\<forall>x A K. (x,Tm A) \<in> set G \<longrightarrow> extends_context H K \<longrightarrow>
       Typing K (tm_instance s (a_Var_f x)) (tm_instance s A)) \<and>
    (\<forall>x p K. (x,Co p) \<in> set G \<longrightarrow> extends_context H K \<longrightarrow>
       evidence K (ctx_dom H) (instance_constraint s p))"

definition available_image where
  "available_image s G D H E \<longleftrightarrow>
    (\<forall>x p K. (x,Co p) \<in> set G \<longrightarrow> x |\<in>| D \<longrightarrow> extends_context H K \<longrightarrow>
       evidence K E (instance_constraint s p))"

lemma image_ctx: "context_image s G H \<Longrightarrow> Ctx H"
  unfolding context_image_def by blast

lemma image_lookup:
  "context_image s G H \<Longrightarrow> (x,Tm A) \<in> set G \<Longrightarrow>
     Typing H (tm_instance s (a_Var_f x)) (tm_instance s A)"
  unfolding context_image_def by (blast intro: extends_refl)

lemma image_assn:
  "context_image s G H \<Longrightarrow> available_image s G D H E \<Longrightarrow>
    (x,Co p) \<in> set G \<Longrightarrow> x |\<in>| D \<Longrightarrow> evidence H E (instance_constraint s p)"
  unfolding context_image_def available_image_def by (blast intro: extends_refl)

lemma image_full:
  "context_image s G H \<Longrightarrow> available_image s G D H (ctx_dom H)"
  unfolding context_image_def available_image_def by blast

lemma image_extend_target:
  assumes im: "context_image s G H" and he: "extends_context H H'"
  shows "context_image s G H'"
proof -
  have c: "Ctx H'" using he by (rule extends_ctx)
  have t: "\<forall>x A K. (x,Tm A) \<in> set G \<longrightarrow> extends_context H' K \<longrightarrow>
         Typing K (tm_instance s (a_Var_f x)) (tm_instance s A)"
    using im he unfolding context_image_def by (blast intro: extends_trans)
  have coe: "\<forall>x p K. (x,Co p) \<in> set G \<longrightarrow> extends_context H' K \<longrightarrow>
        evidence K (ctx_dom H') (instance_constraint s p)"
  proof (intro allI impI)
    fix x p K assume b: "(x,Co p) \<in> set G" and ke: "extends_context H' K"
    have "extends_context H K" by (rule extends_trans[OF he ke])
    with im b have "evidence K (ctx_dom H) (instance_constraint s p)"
      unfolding context_image_def by blast
    then show "evidence K (ctx_dom H') (instance_constraint s p)"
      by (rule evidence_available[OF _ extends_domain[OF he]])
  qed
  show ?thesis unfolding context_image_def using c t coe by blast
qed

lemma image_add_source_Tm:
  assumes im: "context_image s G H"
    and t: "\<And>K. extends_context H K \<Longrightarrow> Typing K (tm_instance s (a_Var_f x)) (tm_instance s A)"
  shows "context_image s ((x,Tm A)#G) H"
  using im unfolding context_image_def by (auto intro: t)

lemma image_add_source_Co:
  assumes im: "context_image s G H"
    and t: "\<And>K. extends_context H K \<Longrightarrow> evidence K (ctx_dom H) (instance_constraint s p)"
  shows "context_image s ((x,Co p)#G) H"
  using im unfolding context_image_def by (auto simp del: fset_of_list_map intro: t)

lemma image_Tm_binder:
  assumes im: "context_image s G H" and ty: "Typing H (tm_instance s A) a_Star"
    and f: "x |\<notin>| ctx_dom H" "x |\<notin>| substitution_names s"
  shows "context_image s ((x,Tm A)#G) ((x,Tm (tm_instance s A))#H)"
proof -
  let ?J = "(x,Tm (tm_instance s A))#H"
  have c': "Ctx ?J" using PropWff_Typing_Iso_DefEq_Ctx.E_ConsTm[OF image_ctx[OF im] ty f(1)] by simp
  have ex: "extends_context H ?J" by (rule extends_cons[OF c'])
  have im': "context_image s G ?J" by (rule image_extend_target[OF im ex])
  show ?thesis
  proof (rule image_add_source_Tm[OF im'])
    fix K assume k: "extends_context ?J K"
    have b: "(x,Tm (tm_instance s A)) \<in> set K" by (intro extends_member[OF k]) simp
    show "Typing K (tm_instance s (a_Var_f x)) (tm_instance s A)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Var[OF extends_ctx[OF k] b] f(2) by simp
  qed
qed

lemma image_Co_binder:
  assumes im: "context_image s G H" and ty: "PropWff H (instance_constraint s p)"
    and f: "x |\<notin>| ctx_dom H"
  shows "context_image s ((x,Co p)#G) ((x,Co (instance_constraint s p))#H)"
proof -
  let ?J = "(x,Co (instance_constraint s p))#H"
  have c': "Ctx ?J" using PropWff_Typing_Iso_DefEq_Ctx.E_ConsCo[OF image_ctx[OF im] ty f] by simp
  have ex: "extends_context H ?J" by (rule extends_cons[OF c'])
  have im': "context_image s G ?J" by (rule image_extend_target[OF im ex])
  show ?thesis
  proof (rule image_add_source_Co[OF im'])
    fix K assume k: "extends_context ?J K"
    have b: "(x,Co (instance_constraint s p)) \<in> set K" by (intro extends_member[OF k]) simp
    have d: "x |\<in>| ctx_dom ?J" by (rule extends_domain_member[of _ "Co (instance_constraint s p)"]) simp
    show "evidence K (ctx_dom ?J) (instance_constraint s p)" by (rule assumption_evidence[OF extends_ctx[OF k] b d])
  qed
qed

lemma available_Tm_binder:
  assumes e: "available_image s G D H E" and k: "Ctx (b#H)"
  shows "available_image s ((x,Tm A)#G) D (b#H) E"
  using e extends_cons[OF k] unfolding available_image_def by (auto intro: extends_trans)

lemma available_Co_binder:
  assumes e: "available_image s G D H E" and k: "Ctx (b#H)" and x: "x |\<notin>| D"
  shows "available_image s ((x,Co p)#G) D (b#H) E"
  using e extends_cons[OF k] x unfolding available_image_def by (auto intro: extends_trans)

lemma translate_Tm_cofinite:
  assumes im: "context_image s G H" "Typing H (tm_instance s A) a_Star"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Tm A)#G) H \<longrightarrow> q x H)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H |\<union>| substitution_names s) \<longrightarrow>
       q x ((x,Tm (tm_instance s A))#H)"
proof (intro allI impI)
  fix x assume f: "x |\<notin>| (L |\<union>| ctx_dom H |\<union>| substitution_names s)"
  then have fr: "x |\<notin>| L" "x |\<notin>| ctx_dom H" "x |\<notin>| substitution_names s" by auto
  from spec[OF ih, of x] fr(1) image_Tm_binder[OF im fr(2,3)]
  show "q x ((x,Tm (tm_instance s A))#H)" by blast
qed

lemma translate_Co_cofinite:
  assumes im: "context_image s G H" "PropWff H (instance_constraint s p)"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Co p)#G) H \<longrightarrow> q x H)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
       q x ((x,Co (instance_constraint s p))#H)"
proof (intro allI impI)
  fix x assume f: "x |\<notin>| (L |\<union>| ctx_dom H)"
  then have fr: "x |\<notin>| L" "x |\<notin>| ctx_dom H" by auto
  from spec[OF ih, of x] fr(1) image_Co_binder[OF im fr(2)]
  show "q x ((x,Co (instance_constraint s p))#H)" by blast
qed

lemma translate_Tm_eq_cofinite:
  assumes im: "context_image s G H" "Typing H (tm_instance s A) a_Star" and e: "available_image s G D H E"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Tm A)#G) H \<longrightarrow>
         available_image s ((x,Tm A)#G) D H E \<longrightarrow> q x H E)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H |\<union>| substitution_names s) \<longrightarrow>
       q x ((x,Tm (tm_instance s A))#H) E"
proof (intro allI impI)
  fix x assume f: "x |\<notin>| (L |\<union>| ctx_dom H |\<union>| substitution_names s)"
  then have fr: "x |\<notin>| L" "x |\<notin>| ctx_dom H" "x |\<notin>| substitution_names s" by auto
  have im': "context_image s ((x,Tm A)#G) ((x,Tm (tm_instance s A))#H)"
    by (rule image_Tm_binder[OF im fr(2,3)])
  have e': "available_image s ((x,Tm A)#G) D ((x,Tm (tm_instance s A))#H) E"
    by (rule available_Tm_binder[OF e image_ctx[OF im']])
  from spec[OF ih, of x] fr(1) im' e'
  show "q x ((x,Tm (tm_instance s A))#H) E" by blast
qed

lemma translate_Co_eq_cofinite:
  assumes im: "context_image s G H" "PropWff H (instance_constraint s p)" and e: "available_image s G D H E"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Co p)#G) H \<longrightarrow>
         available_image s ((x,Co p)#G) D H E \<longrightarrow> q x H E)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
       q x ((x,Co (instance_constraint s p))#H) E"
proof (intro allI impI)
  fix x assume f: "x |\<notin>| (L |\<union>| ctx_dom H |\<union>| D)"
  then have fr: "x |\<notin>| L" "x |\<notin>| ctx_dom H" "x |\<notin>| D" by auto
  have im': "context_image s ((x,Co p)#G) ((x,Co (instance_constraint s p))#H)"
    by (rule image_Co_binder[OF im fr(2)])
  have e': "available_image s ((x,Co p)#G) D ((x,Co (instance_constraint s p))#H) E"
    by (rule available_Co_binder[OF e image_ctx[OF im'] fr(3)])
  from spec[OF ih, of x] fr(1) im' e'
  show "q x ((x,Co (instance_constraint s p))#H) E" by blast
qed

lemma RhoCheck_open_instance:
  assumes "substitution_scope s" "scoped 1 a" "x |\<notin>| substitution_names s"
    "RhoCheck r x (open_tm_wrt_tm a (a_Var_f x))"
  shows "RhoCheck r x (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))"
proof -
  have sc: "scoped 0 (open_tm_wrt_tm a (a_Var_f x))" using assms(2) by simp
  from instance_RhoCheck[OF assms(4) sc assms(3)] show ?thesis
    by (simp only: instance_open_free[OF assms(1-3)])
qed

lemma PropWff_instance:
  assumes s: "substitution_scope s"
  shows "PropWff G p \<Longrightarrow> (\<forall>H. context_image s G H \<longrightarrow> PropWff H (instance_constraint s p))"
    and Typing_instance:
      "Typing G a A \<Longrightarrow> (\<forall>H. context_image s G H \<longrightarrow> Typing H (tm_instance s a) (tm_instance s A))"
    and Iso_instance:
      "Iso G D p q \<Longrightarrow> (\<forall>H E. context_image s G H \<longrightarrow> available_image s G D H E \<longrightarrow>
        Iso H E (instance_constraint s p) (instance_constraint s q))"
    and DefEq_instance:
      "DefEq G D a b A R \<Longrightarrow> (\<forall>H E. context_image s G H \<longrightarrow> available_image s G D H E \<longrightarrow>
        DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s A) R)"
    and Ctx_instance_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Pi L A G B rho)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have so: "scoped 1 B"
    using Typing_scoped spec[OF E_Pi.IH(1), of y] y by fastforce
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have ty: "Typing H (tm_instance s A) a_Star"
      using spec[OF E_Pi.IH(2), of H] im by simp
    let ?L = "L |\<union>| ctx_dom H |\<union>| substitution_names s"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Tm A)#G) H \<longrightarrow>
       Typing H (tm_instance s (open_tm_wrt_tm B (a_Var_f x))) a_Star)"
      using E_Pi.IH(1) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
       Typing ((x,Tm (tm_instance s A))#H) (tm_instance s (open_tm_wrt_tm B (a_Var_f x))) a_Star"
      by (rule translate_Tm_cofinite[OF im ty ih])
    hence body: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
       Typing ([(x,Tm (tm_instance s A))]@H) (open_tm_wrt_tm (tm_instance s B) (a_Var_f x)) a_Star"
      by (simp add: instance_open_free[OF s so])
    show "Typing H (tm_instance s (a_Pi rho A B)) (tm_instance s a_Star)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Pi[OF body ty, of rho] by simp
  qed
next
  case (E_Abs L A G a B rho)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have sa: "scoped 1 a" and sb: "scoped 1 B"
    using Typing_scoped spec[OF E_Abs.IH(1), of y] y by fastforce+
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have ty: "Typing H (tm_instance s A) a_Star"
      using spec[OF E_Abs.IH(2), of H] im by simp
    let ?L = "L |\<union>| ctx_dom H |\<union>| substitution_names s"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Tm A)#G) H \<longrightarrow>
       Typing H (tm_instance s (open_tm_wrt_tm a (a_Var_f x))) (tm_instance s (open_tm_wrt_tm B (a_Var_f x))))"
      using E_Abs.IH(1) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
       Typing ((x,Tm (tm_instance s A))#H) (tm_instance s (open_tm_wrt_tm a (a_Var_f x))) (tm_instance s (open_tm_wrt_tm B (a_Var_f x)))"
      by (rule translate_Tm_cofinite[OF im ty ih])
    hence body: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
       Typing ([(x,Tm (tm_instance s A))]@H) (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))
        (open_tm_wrt_tm (tm_instance s B) (a_Var_f x))"
      by (simp add: instance_open_free[OF s sa] instance_open_free[OF s sb])
    have irr: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fr: "x |\<notin>| ?L"
      from E_Abs.hyps fr have q: "RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))" by auto
      have sa': "scoped 0 (open_tm_wrt_tm a (a_Var_f x))" using sa by simp
      have fr': "x |\<notin>| substitution_names s" using fr by simp
      from instance_RhoCheck[OF q sa' fr'] show "RhoCheck rho x (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))"
        by (simp add: instance_open_free[OF s sa fr'])
    qed
    show "Typing H (tm_instance s (a_UAbs rho a)) (tm_instance s (a_Pi rho A B))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Abs[OF body ty irr] by simp
  qed
next
  case (E_CPi L p G B)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have sb: "scoped 0 B"
    using Typing_scoped spec[OF E_CPi.IH(1), of y] y by fastforce
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have ty: "PropWff H (instance_constraint s p)" using E_CPi.IH(2) im by blast
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Co p)#G) H \<longrightarrow>
       Typing H (tm_instance s (open_tm_wrt_co B (g_Var_f x))) a_Star)"
      using E_CPi.IH(1) by simp
    have "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
       Typing ((x,Co (instance_constraint s p))#H) (tm_instance s (open_tm_wrt_co B (g_Var_f x))) a_Star"
      by (rule translate_Co_cofinite[OF im ty ih])
    hence body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
       Typing ([(x,Co (instance_constraint s p))]@H) (open_tm_wrt_co (tm_instance s B) (g_Var_f x)) a_Star"
      by (simp add: instance_co_open[OF s sb])
    show "Typing H (tm_instance s (a_CPi p B)) (tm_instance s a_Star)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CPi[OF body ty] by simp
  qed
next
  case (E_CAbs L p G a B)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have sa: "scoped 0 a" and sb: "scoped 0 B"
    using Typing_scoped spec[OF E_CAbs.IH(1), of y] y by fastforce+
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have ty: "PropWff H (instance_constraint s p)" using E_CAbs.IH(2) im by blast
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H. context_image s ((x,Co p)#G) H \<longrightarrow>
       Typing H (tm_instance s (open_tm_wrt_co a (g_Var_f x))) (tm_instance s (open_tm_wrt_co B (g_Var_f x))))"
      using E_CAbs.IH(1) by simp
    have "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
       Typing ((x,Co (instance_constraint s p))#H) (tm_instance s (open_tm_wrt_co a (g_Var_f x)))
        (tm_instance s (open_tm_wrt_co B (g_Var_f x)))"
      by (rule translate_Co_cofinite[OF im ty ih])
    hence body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
       Typing ([(x,Co (instance_constraint s p))]@H) (open_tm_wrt_co (tm_instance s a) (g_Var_f x))
        (open_tm_wrt_co (tm_instance s B) (g_Var_f x))"
      by (simp add: instance_co_open[OF s sa] instance_co_open[OF s sb])
    show "Typing H (tm_instance s (a_UCAbs a)) (tm_instance s (a_CPi p B))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CAbs[OF body ty] by simp
  qed
next
  case (E_PiCong G D A1 A2 r L B1 B2 rho)
  have sb: "scoped 1 B1" "scoped 1 B2" using E_PiCong.hyps by (auto dest: Typing_scoped)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have d: "DefEq H E (tm_instance s A1) (tm_instance s A2) a_Star r"
      using E_PiCong.IH(1) im av by simp
    have ty: "Typing H (tm_instance s A1) a_Star" using E_PiCong.IH(3) im by simp
    have ps: "Typing H (a_Pi rho (tm_instance s A1) (tm_instance s B1)) a_Star"
      "Typing H (a_Pi rho (tm_instance s A2) (tm_instance s B2)) a_Star"
      using E_PiCong.IH(4,5) im by simp_all
    let ?L = "L |\<union>| ctx_dom H |\<union>| substitution_names s"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Tm A1)#G) H \<longrightarrow>
         available_image s ((x,Tm A1)#G) D H E \<longrightarrow>
         DefEq H E (tm_instance s (open_tm_wrt_tm B1 (a_Var_f x))) (tm_instance s (open_tm_wrt_tm B2 (a_Var_f x))) a_Star r)"
      using E_PiCong.IH(2) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ((x,Tm (tm_instance s A1))#H) E (tm_instance s (open_tm_wrt_tm B1 (a_Var_f x)))
       (tm_instance s (open_tm_wrt_tm B2 (a_Var_f x))) a_Star r"
      by (rule translate_Tm_eq_cofinite[OF im ty av ih])
    hence b: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ([(x,Tm (tm_instance s A1))]@H) E (open_tm_wrt_tm (tm_instance s B1) (a_Var_f x))
       (open_tm_wrt_tm (tm_instance s B2) (a_Var_f x)) a_Star r"
      by (simp add: instance_open_free[OF s sb(1)] instance_open_free[OF s sb(2)])
    show "DefEq H E (tm_instance s (a_Pi rho A1 B1)) (tm_instance s (a_Pi rho A2 B2)) (tm_instance s a_Star) r"
      using PropWff_Typing_Iso_DefEq_Ctx.E_PiCong[OF d b ty ps] by simp
  qed
next
  case (E_AbsCong L A G D a b B r rho)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have sc: "scoped 1 a" "scoped 1 b" "scoped 1 B"
    using DefEq_scoped spec[OF E_AbsCong.IH(1), of y] y by fastforce+
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have ty: "Typing H (tm_instance s A) a_Star" using E_AbsCong.IH(2) im by simp
    let ?L = "L |\<union>| ctx_dom H |\<union>| substitution_names s"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Tm A)#G) H \<longrightarrow>
         available_image s ((x,Tm A)#G) D H E \<longrightarrow>
         DefEq H E (tm_instance s (open_tm_wrt_tm a (a_Var_f x))) (tm_instance s (open_tm_wrt_tm b (a_Var_f x)))
           (tm_instance s (open_tm_wrt_tm B (a_Var_f x))) r)"
      using E_AbsCong.IH(1) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ((x,Tm (tm_instance s A))#H) E (tm_instance s (open_tm_wrt_tm a (a_Var_f x)))
       (tm_instance s (open_tm_wrt_tm b (a_Var_f x))) (tm_instance s (open_tm_wrt_tm B (a_Var_f x))) r"
      by (rule translate_Tm_eq_cofinite[OF im ty av ih])
    hence bd: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ([(x,Tm (tm_instance s A))]@H) E (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))
       (open_tm_wrt_tm (tm_instance s b) (a_Var_f x)) (open_tm_wrt_tm (tm_instance s B) (a_Var_f x)) r"
      by (simp add: instance_open_free[OF s sc(1)] instance_open_free[OF s sc(2)] instance_open_free[OF s sc(3)])
    have rc:
      "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (tm_instance s a) (a_Var_f x))"
      "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (tm_instance s b) (a_Var_f x))"
      using E_AbsCong.hyps
      by (auto intro: RhoCheck_open_instance[OF s sc(1)] RhoCheck_open_instance[OF s sc(2)])
    show "DefEq H E (tm_instance s (a_UAbs rho a)) (tm_instance s (a_UAbs rho b)) (tm_instance s (a_Pi rho A B)) r"
      using PropWff_Typing_Iso_DefEq_Ctx.E_AbsCong[OF bd ty rc] by simp
  qed
next
  case (E_CPiCong G D a1 b1 A1 r a2 b2 A2 L A B r')
  let ?p = "Eq a1 b1 A1 r" and ?q = "Eq a2 b2 A2 r"
  have sc: "scoped 0 A" "scoped 0 B" using E_CPiCong.hyps by (auto dest: Typing_scoped)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have p: "Iso H E (instance_constraint s ?p) (instance_constraint s ?q)"
      using E_CPiCong.IH(1) im av by auto
    have ty: "PropWff H (instance_constraint s ?p)" using E_CPiCong.IH(3) im by simp
    have ps: "Typing H (a_CPi (instance_constraint s ?p) (tm_instance s A)) a_Star"
      "Typing H (a_CPi (instance_constraint s ?q) (tm_instance s B)) a_Star"
      using E_CPiCong.IH(4,5) im by simp_all
    let ?L = "L |\<union>| ctx_dom H |\<union>| D"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Co ?p)#G) H \<longrightarrow>
         available_image s ((x,Co ?p)#G) D H E \<longrightarrow>
         DefEq H E (tm_instance s (open_tm_wrt_co A (g_Var_f x))) (tm_instance s (open_tm_wrt_co B (g_Var_f x))) a_Star r')"
      using E_CPiCong.IH(2) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ((x,Co (instance_constraint s ?p))#H) E (tm_instance s (open_tm_wrt_co A (g_Var_f x)))
       (tm_instance s (open_tm_wrt_co B (g_Var_f x))) a_Star r'"
      by (rule translate_Co_eq_cofinite[OF im ty av ih])
    hence b: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ([(x,Co (instance_constraint s ?p))]@H) E (open_tm_wrt_co (tm_instance s A) (g_Var_f x))
       (open_tm_wrt_co (tm_instance s B) (g_Var_f x)) a_Star r'"
      by (simp add: instance_co_open[OF s sc(1)] instance_co_open[OF s sc(2)])
    show "DefEq H E (tm_instance s (a_CPi ?p A)) (tm_instance s (a_CPi ?q B)) (tm_instance s a_Star) r'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CPiCong[OF p[unfolded instance_constraint.simps] b[unfolded instance_constraint.simps] ty[unfolded instance_constraint.simps] ps[unfolded instance_constraint.simps]] by simp
  qed
next
  case (E_CAbsCong L p G D a b B r)
  obtain y where y: "y |\<notin>| L" using fresh_nat by blast
  have sc: "scoped 0 a" "scoped 0 b" "scoped 0 B"
    using DefEq_scoped spec[OF E_CAbsCong.IH(1), of y] y by fastforce+
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have ty: "PropWff H (instance_constraint s p)" using E_CAbsCong.IH(2) im by simp
    let ?L = "L |\<union>| ctx_dom H |\<union>| D"
    have ih: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<forall>H E. context_image s ((x,Co p)#G) H \<longrightarrow>
         available_image s ((x,Co p)#G) D H E \<longrightarrow>
         DefEq H E (tm_instance s (open_tm_wrt_co a (g_Var_f x))) (tm_instance s (open_tm_wrt_co b (g_Var_f x)))
          (tm_instance s (open_tm_wrt_co B (g_Var_f x))) r)"
      using E_CAbsCong.IH(1) by simp
    have "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ((x,Co (instance_constraint s p))#H) E (tm_instance s (open_tm_wrt_co a (g_Var_f x)))
       (tm_instance s (open_tm_wrt_co b (g_Var_f x))) (tm_instance s (open_tm_wrt_co B (g_Var_f x))) r"
      by (rule translate_Co_eq_cofinite[OF im ty av ih])
    hence b: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
      DefEq ([(x,Co (instance_constraint s p))]@H) E (open_tm_wrt_co (tm_instance s a) (g_Var_f x))
       (open_tm_wrt_co (tm_instance s b) (g_Var_f x)) (open_tm_wrt_co (tm_instance s B) (g_Var_f x)) r"
      by (simp add: instance_co_open[OF s sc(1)] instance_co_open[OF s sc(2)] instance_co_open[OF s sc(3)])
    show "DefEq H E (tm_instance s (a_UCAbs a)) (tm_instance s (a_UCAbs b)) (tm_instance s (a_CPi p B)) r"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CAbsCong[OF b ty] by simp
  qed
next
  case (E_Trans G D a a1 A R b)
  show ?case
  proof (intro allI impI)
    fix H E assume e: "context_image s G H" "available_image s G D H E"
    have "DefEq H E (tm_instance s a) (tm_instance s a1) (tm_instance s A) R"
      "DefEq H E (tm_instance s a1) (tm_instance s b) (tm_instance s A) R"
      using E_Trans.IH e by simp_all
    then show "DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s A) R"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Trans)
  qed
next
  case E_Sym
  then show ?case by (auto intro: PropWff_Typing_Iso_DefEq_Ctx.E_Sym)
next
  case (E_Sub G D a b A R1 R2)
  show ?case
  proof (intro allI impI)
    fix H E assume e: "context_image s G H" "available_image s G D H E"
    have d: "DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s A) R1" using E_Sub.IH e by simp
    show "DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s A) R2"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sub[OF d E_Sub.hyps(2)])
  qed
next
  case (E_Assn G c a b A R D)
  show ?case
  proof (intro allI impI)
    fix H E assume e: "context_image s G H" "available_image s G D H E"
    from image_assn[OF e E_Assn.hyps(2,3)]
    show "DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s A) R" by simp
  qed
next
  case (E_Cast G D a b A R a' b' A' R')
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note eq = E_Cast.IH(1)[rule_format, OF im av]
    note iso = E_Cast.IH(2)[rule_format, OF im av, simplified]
    show "DefEq H E (tm_instance s a') (tm_instance s b') (tm_instance s A') R'"
      by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Cast[OF eq iso])
  qed
next
  case (E_LeftRel R' a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_LeftRel.hyps(3)] by simp
    have path_sc1: "scoped 0 (a_App a (Role R1) b)" using DefEq_scoped[OF E_LeftRel.hyps(7)] by simp
    note p1 = instance_CasePath[OF E_LeftRel.hyps(1) path_sc1 s, simplified]
    have path_sc2: "scoped 0 (a_App a' (Role R1) b')" using DefEq_scoped[OF E_LeftRel.hyps(7)] by simp
    note p2 = instance_CasePath[OF E_LeftRel.hyps(2) path_sc2 s, simplified]
    note p3 = E_LeftRel.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p4 = E_LeftRel.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p5 = E_LeftRel.IH(3)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p6 = E_LeftRel.IH(4)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p7 = E_LeftRel.IH(5)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p8 = E_LeftRel.IH(6)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s a) (tm_instance s a') (tm_instance s (a_Pi Rel A B)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_LeftRel[OF p1 p2 p3 p4 p5 p6 p7 p8] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_LeftIrrel R' a F a' G A B b b' D)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_LeftIrrel.hyps(3)] by simp
    have path_sc1: "scoped 0 (a_App a (Rho Irrel) a_Bullet)" using DefEq_scoped[OF E_LeftIrrel.hyps(7)] by simp
    note p1 = instance_CasePath[OF E_LeftIrrel.hyps(1) path_sc1 s, simplified]
    have path_sc2: "scoped 0 (a_App a' (Rho Irrel) a_Bullet)" using DefEq_scoped[OF E_LeftIrrel.hyps(7)] by simp
    note p2 = instance_CasePath[OF E_LeftIrrel.hyps(2) path_sc2 s, simplified]
    note p3 = E_LeftIrrel.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p4 = E_LeftIrrel.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p5 = E_LeftIrrel.IH(3)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p6 = E_LeftIrrel.IH(4)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p7 = E_LeftIrrel.IH(5)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p8 = E_LeftIrrel.IH(6)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s a) (tm_instance s a') (tm_instance s (a_Pi Irrel A B)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_LeftIrrel[OF p1 p2 p3 p4 p5 p6 p7 p8] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_Right R2 a R1 b F a' b' G A B D)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_Right.hyps(3)] by simp
    have path_sc1: "scoped 0 (a_App a (Role R1) b)" using DefEq_scoped[OF E_Right.hyps(7)] by simp
    note p1 = instance_CasePath[OF E_Right.hyps(1) path_sc1 s, simplified]
    have path_sc2: "scoped 0 (a_App a' (Role R1) b')" using DefEq_scoped[OF E_Right.hyps(7)] by simp
    note p2 = instance_CasePath[OF E_Right.hyps(2) path_sc2 s, simplified]
    note p3 = E_Right.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p4 = E_Right.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p5 = E_Right.IH(3)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p6 = E_Right.IH(4)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p7 = E_Right.IH(5)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p8 = E_Right.IH(6)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s b) (tm_instance s b') (tm_instance s A) (param R1 R2)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Right[OF p1 p2 p3 p4 p5 p6 p7 p8] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_CLeft R' a F a' G a1 a2 A R1 B D)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 0 B" using Typing_scoped[OF E_CLeft.hyps(3)] by simp
    have path_sc1: "scoped 0 (a_CApp a g_Triv)" using DefEq_scoped[OF E_CLeft.hyps(6)] by simp
    note p1 = instance_CasePath[OF E_CLeft.hyps(1) path_sc1 s, simplified]
    have path_sc2: "scoped 0 (a_CApp a' g_Triv)" using DefEq_scoped[OF E_CLeft.hyps(6)] by simp
    note p2 = instance_CasePath[OF E_CLeft.hyps(2) path_sc2 s, simplified]
    note p3 = E_CLeft.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    note p4 = E_CLeft.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    note p5 = E_CLeft.IH(3)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    note p6 = E_CLeft.IH(4)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    show "DefEq H E (tm_instance s a) (tm_instance s a') (tm_instance s (a_CPi (Eq a1 a2 A R1) B)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CLeft[OF p1 p2 p3 p4 p5 p6] by (simp add: instance_co_open[OF s sc1])
  qed
next
  case (E_Wff G a A b R)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    note p1 = E_Wff.IH(1)[rule_format, OF im, simplified]
    note p2 = E_Wff.IH(2)[rule_format, OF im, simplified]
    note p3 = E_Wff.IH(3)[rule_format, OF im, simplified]
    show "PropWff H (instance_constraint s (Eq a b A R))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Wff[OF p1 p2 p3] by simp
  qed
next
  case (E_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    note p1 = image_ctx[OF im]
    show "Typing H (tm_instance s a_Star) (tm_instance s a_Star)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Star[OF p1] by simp
  qed
next
  case (E_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    show "Typing H (tm_instance s (a_Var_f x)) (tm_instance s A)"
      using image_lookup[OF im E_Var.hyps(2)] by simp
  qed
next
  case (E_App G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_App.hyps(1)] by simp
    note p1 = E_App.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_App.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "Typing H (tm_instance s (a_App b (Rho Rel) a)) (tm_instance s (open_tm_wrt_tm B a))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_App[OF p1 p2] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_TApp G b A B a R Rs)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_TApp.hyps(1)] by simp
    note p1 = E_TApp.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_TApp.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    have path_sc3: "scoped 0 b" using Typing_scoped[OF E_TApp.hyps(1)] by simp
    note p3 = instance_RolePath[OF E_TApp.hyps(3) path_sc3 s, simplified]
    show "Typing H (tm_instance s (a_App b (Role R) a)) (tm_instance s (open_tm_wrt_tm B a))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_TApp[OF p1 p2 p3] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_IApp G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have sc1: "scoped 1 B" using Typing_scoped[OF E_IApp.hyps(1)] by simp
    note p1 = E_IApp.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_IApp.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "Typing H (tm_instance s (a_App b (Rho Irrel) a_Bullet)) (tm_instance s (open_tm_wrt_tm B a))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF p1 p2] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    note p1 = E_Conv.IH(1)[rule_format, OF im, simplified]
    note p2 = E_Conv.IH(2)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps]
    note p3 = E_Conv.IH(3)[rule_format, OF im, simplified]
    show "Typing H (tm_instance s a) (tm_instance s B)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF p1 p2 p3] by simp
  qed
next
  case (E_CApp G a1 a b A R B1)
  show ?case
  proof (intro allI impI)
    fix H assume im: "context_image s G H"
    have sc1: "scoped 0 B1" using Typing_scoped[OF E_CApp.hyps(1)] by simp
    note p1 = E_CApp.IH(1)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    note p2 = E_CApp.IH(2)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    show "Typing H (tm_instance s (a_CApp a1 g_Triv)) (tm_instance s (open_tm_wrt_co B1 g_Triv))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CApp[OF p1 p2] by (simp add: instance_co_open[OF s sc1])
  qed
next
  case E_Fam
  then show ?case
    by (auto simp: toplevel_def instance_open[OF s] instance_co_open[OF s]
      dest: Typing_scoped DefEq_scoped Iso_scoped intro!: PropWff_Typing_Iso_DefEq_Ctx.E_Fam[OF _ fix_in_signature] image_ctx)
next
  case (E_PropCong G D A1 A2 A R B1 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_PropCong.IH(1)[rule_format, OF im av, simplified]
    note p2 = E_PropCong.IH(2)[rule_format, OF im av, simplified]
    show "Iso H E (instance_constraint s (Eq A1 B1 A R)) (instance_constraint s (Eq A2 B2 A R))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_PropCong[OF p1 p2] by simp
  qed
next
  case (E_IsoConv G D A B R0 A1 A2 R)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_IsoConv.IH(1)[rule_format, OF im av, simplified]
    note p2 = E_IsoConv.IH(2)[rule_format, OF im, simplified]
    note p3 = E_IsoConv.IH(3)[rule_format, OF im, simplified]
    show "Iso H E (instance_constraint s (Eq A1 A2 A R)) (instance_constraint s (Eq A1 A2 B R))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_IsoConv[OF p1 p2 p3] by simp
  qed
next
  case (E_CPiFst G D a1 a2 A R1 B1 b1 b2 B R2 B2 R')
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_CPiFst.IH(1)[rule_format, OF im av, simplified]
    show "Iso H E (instance_constraint s (Eq a1 a2 A R1)) (instance_constraint s (Eq b1 b2 B R2))"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CPiFst[OF p1] by simp
  qed
next
  case (E_Refl G a A D R)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_Refl.IH(1)[rule_format, OF im, simplified]
    show "DefEq H E (tm_instance s a) (tm_instance s a) (tm_instance s A) R"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF p1] by simp
  qed
next
  case (E_Beta G a1 B a2 R D)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_Beta.IH(1)[rule_format, OF im, simplified]
    note p2 = E_Beta.IH(2)[rule_format, OF im, simplified]
    have path_sc3: "scoped 0 a1" using Typing_scoped[OF E_Beta.hyps(1)] by simp
    note p3 = instance_Beta[OF E_Beta.hyps(3) path_sc3 s, simplified]
    show "DefEq H E (tm_instance s a1) (tm_instance s a2) (tm_instance s B) R"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Beta[OF p1 p2 p3] by simp
  qed
next
  case (E_AppCong G D a1 b1 A B R' a2 b2)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using DefEq_scoped[OF E_AppCong.hyps(1)] by simp
    note p1 = E_AppCong.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_AppCong.IH(2)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s (a_App a1 (Rho Rel) a2)) (tm_instance s (a_App b1 (Rho Rel) b2)) (tm_instance s (open_tm_wrt_tm B a2)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_AppCong[OF p1 p2] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_TAppCong G D a1 b1 A B R' a2 b2 R Rs)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using DefEq_scoped[OF E_TAppCong.hyps(1)] by simp
    note p1 = E_TAppCong.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_TAppCong.IH(2)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    have path_sc3: "scoped 0 a1" using DefEq_scoped[OF E_TAppCong.hyps(1)] by simp
    note p3 = instance_RolePath[OF E_TAppCong.hyps(3) path_sc3 s, simplified]
    have path_sc4: "scoped 0 b1" using DefEq_scoped[OF E_TAppCong.hyps(1)] by simp
    note p4 = instance_RolePath[OF E_TAppCong.hyps(4) path_sc4 s, simplified]
    note p5 = E_TAppCong.IH(3)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s (a_App a1 (Role R) a2)) (tm_instance s (a_App b1 (Role R) b2)) (tm_instance s (open_tm_wrt_tm B a2)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_TAppCong[OF p1 p2 p3 p4 p5] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_IAppCong G D a1 b1 A B R a)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B" using DefEq_scoped[OF E_IAppCong.hyps(1)] by simp
    note p1 = E_IAppCong.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    note p2 = E_IAppCong.IH(2)[rule_format, OF im, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1]]
    show "DefEq H E (tm_instance s (a_App a1 (Rho Irrel) a_Bullet)) (tm_instance s (a_App b1 (Rho Irrel) a_Bullet)) (tm_instance s (open_tm_wrt_tm B a)) R"
      using PropWff_Typing_Iso_DefEq_Ctx.E_IAppCong[OF p1 p2] by (simp add: instance_open[OF s sc1])
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2 R')
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_PiFst.IH(1)[rule_format, OF im av, simplified]
    show "DefEq H E (tm_instance s A1) (tm_instance s A2) (tm_instance s a_Star) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_PiFst[OF p1] by simp
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 R a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 1 B1" using DefEq_scoped[OF E_PiSnd.hyps(1)] by simp
    have sc2: "scoped 1 B2" using DefEq_scoped[OF E_PiSnd.hyps(1)] by simp
    note p1 = E_PiSnd.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1] instance_open[OF s sc2]]
    note p2 = E_PiSnd.IH(2)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_open[OF s sc1] instance_open[OF s sc2]]
    show "DefEq H E (tm_instance s (open_tm_wrt_tm B1 a1)) (tm_instance s (open_tm_wrt_tm B2 a2)) (tm_instance s a_Star) R"
      using PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF p1 p2] by (simp add: instance_open[OF s sc1] instance_open[OF s sc2])
  qed
next
  case (E_CAppCong G D a1 b1 a b A R B R')
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 0 B" using DefEq_scoped[OF E_CAppCong.hyps(1)] by simp
    note p1 = E_CAppCong.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    note p2 = E_CAppCong.IH(2)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1]]
    show "DefEq H E (tm_instance s (a_CApp a1 g_Triv)) (tm_instance s (a_CApp b1 g_Triv)) (tm_instance s (open_tm_wrt_co B g_Triv)) R'"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CAppCong[OF p1 p2] by (simp add: instance_co_open[OF s sc1])
  qed
next
  case (E_CPiSnd G D a1 a2 A R B1 a1' a2' A' R' B2 R0)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    have sc1: "scoped 0 B1" using DefEq_scoped[OF E_CPiSnd.hyps(1)] by simp
    have sc2: "scoped 0 B2" using DefEq_scoped[OF E_CPiSnd.hyps(1)] by simp
    note p1 = E_CPiSnd.IH(1)[rule_format, OF im av, simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1] instance_co_open[OF s sc2]]
    note p2 = E_CPiSnd.IH(2)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1] instance_co_open[OF s sc2]]
    note p3 = E_CPiSnd.IH(3)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps instance_co_open[OF s sc1] instance_co_open[OF s sc2]]
    show "DefEq H E (tm_instance s (open_tm_wrt_co B1 g_Triv)) (tm_instance s (open_tm_wrt_co B2 g_Triv)) (tm_instance s a_Star) R0"
      using PropWff_Typing_Iso_DefEq_Ctx.E_CPiSnd[OF p1 p2 p3] by (simp add: instance_co_open[OF s sc1] instance_co_open[OF s sc2])
  qed
next
  case (E_EqConv G D a b A R B)
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_EqConv.IH(1)[rule_format, OF im av, simplified]
    note p2 = E_EqConv.IH(2)[rule_format, OF im image_full[OF im], simplified instance_simps instance_CPi instance_constraint.simps]
    note p3 = E_EqConv.IH(3)[rule_format, OF im, simplified]
    show "DefEq H E (tm_instance s a) (tm_instance s b) (tm_instance s B) R"
      using PropWff_Typing_Iso_DefEq_Ctx.E_EqConv[OF p1 p2 p3] by simp
  qed
next
  case (E_IsoSnd G D a b A R1 a' b' A')
  show ?case
  proof (intro allI impI)
    fix H E assume im: "context_image s G H" and av: "available_image s G D H E"
    note p1 = E_IsoSnd.IH(1)[rule_format, OF im av, simplified]
    show "DefEq H E (tm_instance s A) (tm_instance s A') (tm_instance s a_Star) Rep"
      using PropWff_Typing_Iso_DefEq_Ctx.E_IsoSnd[OF p1] by simp
  qed
qed (auto simp: toplevel_def)

lemma image_identity_extension:
  assumes ex: "extends_context G H"
  shows "context_image None G H"
  unfolding context_image_def
proof (intro conjI allI impI)
  show "Ctx H" by (rule extends_ctx[OF ex])
next
  fix x A K assume d: "(x,Tm A) \<in> set G" and e: "extends_context H K"
  have k: "(x,Tm A) \<in> set K" by (rule extends_member[OF extends_trans[OF ex e] d])
  show "Typing K (tm_instance None (a_Var_f x)) (tm_instance None A)"
    using PropWff_Typing_Iso_DefEq_Ctx.E_Var[OF extends_ctx[OF e] k] by simp
next
  fix x p K assume d: "(x,Co p) \<in> set G" and e: "extends_context H K"
  have h: "(x,Co p) \<in> set H" by (rule extends_member[OF ex d])
  have k: "(x,Co p) \<in> set K" by (rule extends_member[OF e h])
  show "evidence K (ctx_dom H) (instance_constraint None p)"
    using assumption_evidence[OF extends_ctx[OF e] k extends_domain_member[OF h]] by simp
qed

lemma available_identity_extension:
  assumes ex: "extends_context G H"
  shows "available_image None G D H D"
  unfolding available_image_def
proof (intro allI impI)
  fix x p K assume d: "(x,Co p) \<in> set G" and f: "x |\<in>| D" and e: "extends_context H K"
  have k: "(x,Co p) \<in> set K" by (rule extends_member[OF extends_trans[OF ex e] d])
  show "evidence K D (instance_constraint None p)"
    using assumption_evidence[OF extends_ctx[OF e] k f] by simp
qed

lemma Typing_context_weaken:
  assumes t: "Typing G a A" and ex: "extends_context G H"
  shows "Typing H a A"
proof -
  have sc: "substitution_scope None" by simp
  from Typing_instance[OF sc t, rule_format, OF image_identity_extension[OF ex]]
  show ?thesis by simp
qed

lemma DefEq_context_weaken:
  assumes d: "DefEq G D a b A R" and ex: "extends_context G H"
  shows "DefEq H D a b A R"
proof -
  have sc: "substitution_scope None" by simp
  from DefEq_instance[OF sc d, rule_format,
    OF image_identity_extension[OF ex] available_identity_extension[OF ex]]
  show ?thesis by simp
qed

fun sort_fv where
  "sort_fv (Tm A) = fv_tm_tm_tm A"
| "sort_fv (Co p) = fv_tm_tm_constraint p"

fun context_fv where
  "context_fv [] = {||}"
| "context_fv ((x,b)#G) = sort_fv b |\<union>| context_fv G"

lemma context_fresh_member:
  "binds y b G \<Longrightarrow> x |\<notin>| context_fv G \<Longrightarrow> x |\<notin>| sort_fv b"
  by (induction G) (auto split: prod.splits)

lemma substitution_image:
  fixes x :: nat
  assumes ty: "Typing G u A"
    and fresh: "x |\<notin>| ctx_dom G" "x |\<notin>| context_fv G" "x |\<notin>| fv_tm_tm_tm A"
  shows "context_image (Some (x,u)) ((x,Tm A)#G) G"
proof -
  let ?s = "Some (x,u)"
  have ctx: "Ctx G" by (rule Typing_ctx[OF ty])
  have base: "context_image ?s G G"
    unfolding context_image_def
  proof (intro conjI allI impI)
    show "Ctx G" by (rule ctx)
  next
    fix y B K assume b: "(y,Tm B) \<in> set G" and e: "extends_context G K"
    have y: "y \<noteq> x" using extends_domain_member[OF b] fresh(1) by blast
    have n: "x |\<notin>| fv_tm_tm_tm B" using context_fresh_member[OF b fresh(2)] by simp
    have sc: "scoped 0 B" using Ctx_scoped[OF ctx] b by (metis scoped_sort.simps(1))
    show "Typing K (tm_instance ?s (a_Var_f y)) (tm_instance ?s B)"
      using PropWff_Typing_Iso_DefEq_Ctx.E_Var[OF extends_ctx[OF e] extends_member[OF e b]] y
      by (simp add: scoped_subst_fresh[OF sc n])
  next
    fix y p K assume b: "(y,Co p) \<in> set G" and e: "extends_context G K"
    have n: "x |\<notin>| fv_tm_tm_constraint p" using context_fresh_member[OF b fresh(2)] by simp
    have sc: "scoped_constraint p" using Ctx_scoped[OF ctx] b by (metis scoped_sort.simps(2))
    have pr: "instance_constraint ?s p = p"
      using n sc by (cases p) (auto simp: scoped_subst_fresh)
    show "evidence K (ctx_dom G) (instance_constraint ?s p)"
      unfolding pr by (rule assumption_evidence[OF extends_ctx[OF e] extends_member[OF e b] extends_domain_member[OF b]])
  qed
  show ?thesis
  proof (rule image_add_source_Tm[OF base])
    fix K assume e: "extends_context G K"
    have s: "scoped 0 A" using Typing_scoped[OF ty] by blast
    show "Typing K (tm_instance ?s (a_Var_f x)) (tm_instance ?s A)"
      using Typing_context_weaken[OF ty e] by (simp add: scoped_subst_fresh[OF s fresh(3)])
  qed
qed

lemma typing_open_term:
  assumes ty: "Typing G u A"
    and b: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "Typing G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
proof -
  obtain x where f: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| context_fv G |\<union>|
     fv_tm_tm_tm A |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm B)"
    using fresh_nat by blast
  have fr: "x |\<notin>| L" "x |\<notin>| ctx_dom G" "x |\<notin>| context_fv G" "x |\<notin>| fv_tm_tm_tm A"
     "x |\<notin>| fv_tm_tm_tm a" "x |\<notin>| fv_tm_tm_tm B" using f by auto
  have h: "Typing ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    using spec[OF b, of x] fr(1) by simp
  have sc: "scoped 1 a" "scoped 1 B" using Typing_scoped[OF h] by simp_all
  have scu: "substitution_scope (Some (x,u))" using Typing_scoped[OF ty] by simp
  have im: "context_image (Some (x,u)) ((x,Tm A)#G) G" by (rule substitution_image[OF ty fr(2-4)])
  from Typing_instance[OF scu h, rule_format, OF im] show ?thesis
    by (simp add: scoped_open_f_subst[OF sc(1) fr(5)] scoped_open_f_subst[OF sc(2) fr(6)])
qed

lemma coercion_elimination_image:
  assumes ct: "Ctx G" and e: "evidence G (ctx_dom G) p"
  shows "context_image None ((c,Co p)#G) G"
proof (rule image_add_source_Co[OF image_identity_extension[OF extends_refl[OF ct]]])
  fix K assume k: "extends_context G K"
  show "evidence K (ctx_dom G) (instance_constraint None p)"
    using e k by (cases p) (auto intro: DefEq_context_weaken)
qed

lemma typing_open_coercion:
  assumes ct: "Ctx G" and e: "evidence G (ctx_dom G) p"
    and b: "\<forall>c. c |\<notin>| L \<longrightarrow>
      Typing ((c,Co p)#G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
  shows "Typing G (open_tm_wrt_co a g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  obtain c where c: "c |\<notin>| L" using fresh_nat by blast
  have h: "Typing ((c,Co p)#G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
    using spec[OF b, of c] c by simp
  have sc: "scoped 0 a" "scoped 0 B" using Typing_scoped[OF h] by simp_all
  have sy: "substitution_scope None" by simp
  from Typing_instance[OF sy h, rule_format, OF coercion_elimination_image[OF ct e]]
  show ?thesis by (simp add: scoped_co_identity[OF sc(1)] scoped_co_identity[OF sc(2)])
qed

subsection \<open>Well-formed types and primitive contractions\<close>

lemma PropWff_binding_kind_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_binding_kind_aux: "Typing G a A \<Longrightarrow> True"
  and Iso_binding_kind_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_binding_kind_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and ctx_binding_kind:
  "Ctx G \<Longrightarrow> (\<forall>x A. (x,Tm A) \<in> set G \<longrightarrow> Typing G A a_Star)"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case E_Empty then show ?case by simp
next
  case (E_ConsTm G A x)
  have e: "extends_context G ((x,Tm A)#G)"
    using PropWff_Typing_Iso_DefEq_Ctx.E_ConsTm[OF E_ConsTm.hyps] by (simp add: extends_cons)
  show ?case using E_ConsTm.IH E_ConsTm.hyps(2)
    by (auto intro: Typing_context_weaken[OF _ e])
next
  case (E_ConsCo G p c)
  have e: "extends_context G ((c,Co p)#G)"
    using PropWff_Typing_Iso_DefEq_Ctx.E_ConsCo[OF E_ConsCo.hyps] by (simp add: extends_cons)
  show ?case using E_ConsCo.IH by (auto intro: Typing_context_weaken[OF _ e])
qed simp_all

lemma typing_pi_kind:
  assumes k: "Typing G (a_Pi rho A B) a_Star" and t: "Typing G a A"
  shows "Typing G (open_tm_wrt_tm B a) a_Star"
proof -
  from typing_generation[OF k] obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Typing ((x,Tm A)#G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    by auto
  have body': "\<forall>x. x |\<notin>| L \<longrightarrow>
    Typing ((x,Tm A)#G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using body by simp
  from typing_open_term[OF t body'] show ?thesis by simp
qed

lemma typing_cpi_kind:
  assumes k: "Typing G (a_CPi p B) a_Star" and e: "evidence G (ctx_dom G) p"
  shows "Typing G (open_tm_wrt_co B g_Triv) a_Star"
proof -
  from typing_generation[OF k] obtain L where body: "\<forall>c. c |\<notin>| L \<longrightarrow>
    Typing ((c,Co p)#G) (open_tm_wrt_co B (g_Var_f c)) a_Star" by auto
  have body': "\<forall>c. c |\<notin>| L \<longrightarrow>
    Typing ((c,Co p)#G) (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co a_Star (g_Var_f c))"
    using body by simp
  from typing_open_coercion[OF Typing_ctx[OF k] e body'] show ?thesis by simp
qed

lemma PropWff_regular_aux: "PropWff G p \<Longrightarrow> True"
  and typing_regular: "Typing G a A \<Longrightarrow> Typing G A a_Star"
  and Iso_regular_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_regular_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_regular_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Abs L A G a B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using E_Abs.IH(1) by simp
  show ?case by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Pi[OF body E_Abs.hyps(1)])
next
  case (E_CAbs L p G a B)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Typing ([(x,Co p)]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using E_CAbs.IH(1) by simp
  show ?case by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPi[OF body E_CAbs.hyps(1)])
next
  case E_CApp
  then show ?case by (auto intro: typing_cpi_kind)
next
  case (E_Fam G F p a A R rs)
  have "extends_context [] G" using E_Fam.hyps(1) unfolding extends_context_def by simp
  then show ?case by (rule Typing_context_weaken[OF E_Fam.hyps(3)])
qed (auto simp: toplevel_def dest: Typing_ctx PropWff_ctx ctx_binding_kind
     intro: PropWff_Typing_Iso_DefEq_Ctx.E_Star typing_pi_kind)

lemma type_conversion_equality:
  "type_conversion G A B \<Longrightarrow> Typing G B a_Star \<Longrightarrow> DefEq G (ctx_dom G) A B a_Star Rep"
  unfolding type_conversion_def by (auto intro: PropWff_Typing_Iso_DefEq_Ctx.E_Refl)

lemma typing_lambda_instance:
  assumes h: "Typing G (a_UAbs rho h) (a_Pi rho A B)" and v: "Typing G u A"
  shows "Typing G (open_tm_wrt_tm h u) (open_tm_wrt_tm B u)"
proof -
  from typing_generation[OF h] obtain A0 B0 L where
    cv: "type_conversion G (a_Pi rho A0 B0) (a_Pi rho A B)"
    and k0: "Typing G A0 a_Star"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
     Typing ((x,Tm A0)#G) (open_tm_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))"
    by auto
  have k: "Typing G (a_Pi rho A B) a_Star" by (rule typing_regular[OF h])
  have d: "DefEq G (ctx_dom G) (a_Pi rho A0 B0) (a_Pi rho A B) a_Star Rep"
    by (rule type_conversion_equality[OF cv k])
  have da: "DefEq G (ctx_dom G) A A0 a_Star Rep"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Sym[OF PropWff_Typing_Iso_DefEq_Ctx.E_PiFst[OF d]])
  have vu: "Typing G u A0" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF v da k0])
  have old: "Typing G (open_tm_wrt_tm h u) (open_tm_wrt_tm B0 u)"
    by (rule typing_open_term[OF vu body])
  have eq: "DefEq G (ctx_dom G) (open_tm_wrt_tm B0 u) (open_tm_wrt_tm B u) a_Star Rep"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF d PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF vu]])
  show ?thesis by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF old eq typing_pi_kind[OF k v]])
qed

lemma typing_co_lambda_instance:
  assumes h: "Typing G (a_UCAbs h) (a_CPi (Eq a b A r) B)"
      and ev: "DefEq G (ctx_dom G) a b A r"
  shows "Typing G (open_tm_wrt_co h g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  from typing_generation[OF h] obtain p0 B0 L where
    cv: "type_conversion G (a_CPi p0 B0) (a_CPi (Eq a b A r) B)"
    and body: "\<forall>c. c |\<notin>| L \<longrightarrow>
      Typing ((c,Co p0)#G) (open_tm_wrt_co h (g_Var_f c)) (open_tm_wrt_co B0 (g_Var_f c))"
    by auto
  obtain a0 b0 A0 r0 where p0: "p0 = Eq a0 b0 A0 r0" by (cases p0) auto
  have k: "Typing G (a_CPi (Eq a b A r) B) a_Star" by (rule typing_regular[OF h])
  have d: "DefEq G (ctx_dom G) (a_CPi (Eq a0 b0 A0 r0) B0) (a_CPi (Eq a b A r) B) a_Star Rep"
    by (rule type_conversion_equality[OF cv[unfolded p0] k])
  have iso: "Iso G (ctx_dom G) (Eq a b A r) (Eq a0 b0 A0 r0)"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiFst[OF PropWff_Typing_Iso_DefEq_Ctx.E_Sym[OF d]])
  have ev0: "DefEq G (ctx_dom G) a0 b0 A0 r0"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Cast[OF ev iso])
  have old: "Typing G (open_tm_wrt_co h g_Triv) (open_tm_wrt_co B0 g_Triv)"
  proof (rule typing_open_coercion[OF Typing_ctx[OF h] _ body])
    show "evidence G (ctx_dom G) p0" unfolding p0 evidence.simps by (rule ev0)
  qed
  have eq: "DefEq G (ctx_dom G) (open_tm_wrt_co B0 g_Triv) (open_tm_wrt_co B g_Triv) a_Star Rep"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_CPiSnd[OF d ev0 ev])
  show ?thesis
  proof (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF old eq typing_cpi_kind[OF k]])
    show "evidence G (ctx_dom G) (Eq a b A r)" unfolding evidence.simps by (rule ev)
  qed
qed

lemma irrelevant_lambda_open:
  assumes t: "Typing G (a_UAbs Irrel h) T"
  shows "open_tm_wrt_tm h a = open_tm_wrt_tm h b"
proof -
  from typing_generation[OF t] obtain L where h:
    "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck Irrel x (open_tm_wrt_tm h (a_Var_f x))" by auto
  obtain x where f: "x |\<notin>| (L |\<union>| fv_tm_tm_tm h)" using fresh_nat by blast
  have fr: "x |\<notin>| fv_tm_tm_tm h" using f by simp
  have "RhoCheck Irrel x (open_tm_wrt_tm h (a_Var_f x))" using f spec[OF h, of x] by simp
  then have fr': "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm h (a_Var_f x))"
    by (cases rule: RhoCheck.cases) auto
  have sh: "scoped 1 h" using Typing_scoped[OF t] by simp
  have sc: "scoped 0 (open_tm_wrt_tm h (a_Var_f x))" using sh by simp
  have opened: "\<And>u. open_tm_wrt_tm h u = open_tm_wrt_tm h (a_Var_f x)"
    using scoped_subst_fresh[OF sc fr'] by (simp add: scoped_open_f_subst[OF sh fr])
  show ?thesis by (rule trans[OF opened[of a] sym[OF opened[of b]]])
qed

lemma ordinary_beta_typing:
  assumes ty: "Typing G (a_App (a_UAbs rho h) (Rho rho) u) T"
  shows "Typing G (open_tm_wrt_tm h u) T"
proof -
  from typing_generation[OF ty] obtain B where cv: "type_conversion G B T"
    and shp: "typing_shape G (a_App (a_UAbs rho h) (Rho rho) u) B" by blast
  from shp obtain A C v where
    l: "Typing G (a_UAbs rho h) (a_Pi rho A C)" and t: "Typing G v A"
    and b: "B = open_tm_wrt_tm C v" and rv: "rho = Rel \<Longrightarrow> v = u"
    by (cases rho) auto
  have e: "open_tm_wrt_tm h v = open_tm_wrt_tm h u"
  proof (cases rho)
    case Rel then show ?thesis using rv by simp
  next
    case Irrel then show ?thesis using irrelevant_lambda_open l by blast
  qed
  from typing_lambda_instance[OF l t, unfolded e]
  show ?thesis by (rule typing_after_conversion[OF _ cv[unfolded b]])
qed

lemma coercion_beta_typing:
  assumes ty: "Typing G (a_CApp (a_UCAbs h) g_Triv) T"
  shows "Typing G (open_tm_wrt_co h g_Triv) T"
proof -
  from typing_generation[OF ty] obtain B where cv: "type_conversion G B T"
    and shp: "typing_shape G (a_CApp (a_UCAbs h) g_Triv) B" by blast
  from shp obtain a b A r C where
    l: "Typing G (a_UCAbs h) (a_CPi (Eq a b A r) C)"
    and ev: "DefEq G (ctx_dom G) a b A r" and e: "B = open_tm_wrt_co C g_Triv" by auto
  from typing_co_lambda_instance[OF l ev] show ?thesis by (rule typing_after_conversion[OF _ cv[unfolded e]])
qed

lemma arrow_kind:
  assumes u: "Typing G u a_Star"
  shows "Typing G (a_Pi Rel u u) a_Star"
proof -
  have sc: "scoped 0 u" using Typing_scoped[OF u] by simp
  have "\<forall>x. x |\<notin>| ctx_dom G \<longrightarrow>
    Typing ([(x,Tm u)]@G) (open_tm_wrt_tm u (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x assume f: "x |\<notin>| ctx_dom G"
    have ctx: "Ctx ([(x,Tm u)]@G)" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_ConsTm[OF Typing_ctx[OF u] u f])
    have ex: "extends_context G ([(x,Tm u)]@G)" using ctx by (simp add: extends_cons)
    show "Typing ([(x,Tm u)]@G) (open_tm_wrt_tm u (a_Var_f x)) a_Star"
      using Typing_context_weaken[OF u ex] by (simp add: scoped_tm_identity[OF sc])
  qed
  then show ?thesis by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Pi[OF _ u])
qed

abbreviation fix_codomain where
  "fix_codomain \<equiv> a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)"

lemma fix_beta_typing:
  assumes ty: "Typing G (fix_redex t u) T"
  shows "Typing G (fix_unfold u) T"
proof -
  from typing_generation[OF ty] obtain S where cv: "type_conversion G S T"
    and sh: "typing_shape G (fix_redex t u) S" by blast
  from sh obtain A B where ft: "Typing G (fix_prefix t) (a_Pi Rel A B)"
    and arg: "Typing G u A" and e: "S = open_tm_wrt_tm B u" by auto
  from typing_generation[OF ft] obtain W where pw: "type_conversion G W (a_Pi Rel A B)"
     and pshape: "typing_shape G (fix_prefix t) W" by blast
  from pshape obtain C D v where f: "Typing G (a_Fam Fix) (a_Pi Irrel C D)"
    and a: "Typing G v C" and w: "W = open_tm_wrt_tm D v" by auto
  from typing_generation[OF f] obtain X where x: "type_conversion G X (a_Pi Irrel C D)"
    and shx: "typing_shape G (a_Fam Fix) X" by blast
  from shx have fx: "X = FixTy" and kind: "Typing [] FixTy a_Star" and ct: "Ctx G" by simp_all
  have ec: "DefEq G (ctx_dom G) (a_Pi Irrel a_Star fix_codomain) (a_Pi Irrel C D) a_Star Rep"
    using type_conversion_equality[OF x typing_regular[OF f]] by (simp add: fx FixTy_def)
  have v: "Typing G v a_Star"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF a
        PropWff_Typing_Iso_DefEq_Ctx.E_Sym[OF PropWff_Typing_Iso_DefEq_Ctx.E_PiFst[OF ec]]
        PropWff_Typing_Iso_DefEq_Ctx.E_Star[OF ct]])
  let ?U = "a_Pi Rel v v"
  let ?F = "a_Pi Rel ?U v"
  have eq1: "DefEq G (ctx_dom G) ?F W a_Star Rep"
    using PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF ec PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF v]]
    by (simp add: w)
  have eq2: "DefEq G (ctx_dom G) W (a_Pi Rel A B) a_Star Rep"
    by (rule type_conversion_equality[OF pw typing_regular[OF ft]])
  have eqf: "DefEq G (ctx_dom G) ?F (a_Pi Rel A B) a_Star Rep"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Trans[OF eq1 eq2])
  have u: "Typing G u ?U"
    by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF arg
       PropWff_Typing_Iso_DefEq_Ctx.E_Sym[OF PropWff_Typing_Iso_DefEq_Ctx.E_PiFst[OF eqf]]
       arrow_kind[OF v]])
  have f0: "Typing G (a_Fam Fix) (a_Pi Irrel a_Star fix_codomain)"
    using PropWff_Typing_Iso_DefEq_Ctx.E_Fam[OF ct fix_in_signature kind] by (simp add: FixTy_def)
  have f1: "Typing G (fix_prefix a_Bullet) ?F"
    using PropWff_Typing_Iso_DefEq_Ctx.E_IApp[OF f0 v] by simp
  have sc: "scoped 0 v" using Typing_scoped[OF v] by simp
  have self: "Typing G (a_App (fix_prefix a_Bullet) (Rho Rel) u) v"
    using PropWff_Typing_Iso_DefEq_Ctx.E_App[OF f1 u] by (simp add: scoped_tm_identity[OF sc])
  have body: "Typing G (fix_unfold u) v"
    using PropWff_Typing_Iso_DefEq_Ctx.E_App[OF u self] by (simp add: scoped_tm_identity[OF sc])
  have deq: "DefEq G (ctx_dom G) v S a_Star Rep"
    using PropWff_Typing_Iso_DefEq_Ctx.E_PiSnd[OF eqf PropWff_Typing_Iso_DefEq_Ctx.E_Refl[OF u]]
    by (simp add: e scoped_tm_identity[OF sc])
  have sk: "Typing G S a_Star"
    unfolding e by (rule typing_pi_kind[OF typing_regular[OF ft] arg])
  have "Typing G (fix_unfold u) S" by (rule PropWff_Typing_Iso_DefEq_Ctx.E_Conv[OF body deq sk])
  then show ?thesis by (rule typing_after_conversion[OF _ cv])
qed

lemma primitive_typing:
  assumes r: "Beta a b R" and ty: "Typing G a A"
  shows "Typing G b A"
  using r
proof (cases rule: beta_cases)
  case (Term h rho u)
  from ty[unfolded Term(1)] show ?thesis unfolding Term(2) by (rule ordinary_beta_typing)
next
  case (Coer h)
  from ty[unfolded Coer(1)] show ?thesis unfolding Coer(2) by (rule coercion_beta_typing)
next
  case (Fix t u)
  from ty[unfolded Fix(1)] show ?thesis unfolding Fix(2) by (rule fix_beta_typing)
next
  case Pat
  with Typing_no_pattern[OF ty] show ?thesis by metis
qed

theorem reduction_preservation:
 "reduction_in_one a a' R \<Longrightarrow> Typing G a A \<Longrightarrow> Typing G a' A \<and> DefEq G D a a' A R"
proof -
  assume step: "reduction_in_one a a' R" and ty: "Typing G a A"
  have preservation: "\<forall>G A D. Typing G a A \<longrightarrow> Typing G a' A \<and> DefEq G D a a' A R"
  proof (rule step_preservation_general[OF _ step])
    fix b c S H B
    assume "Beta b c S" "Typing H b B"
    then show "Typing H c B" by (rule primitive_typing)
  qed
  from preservation ty show "Typing G a' A \<and> DefEq G D a a' A R" by blast
qed

subsection \<open>Unindexed parallel steps\<close>

lemma app_role_Nom [simp]: "app_role nu Nom = Nom" by (cases nu) (simp_all add: param_def)

lemma P_nominal_context:
  assumes "P W a b R" "\<forall>x r. binds x r W \<longrightarrow> binds x Nom V"
  shows "P V a b S"
  using assms
proof (induction arbitrary: V S rule: P.induct)
  case (Abs L W a b R rho V S)
  have inc: "\<And>y. \<forall>x r. binds x r ((y,Nom)#W) \<longrightarrow> binds x Nom ((y,Nom)#V)"
    using Abs.prems by auto
  show ?case
  proof (rule P.Abs[where L=L], intro allI impI)
    fix y assume fresh: "y |\<notin>| L"
    from spec[OF Abs.IH, of y] fresh inc[of y] show
      "P ((y,Nom)#V) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)) S"
      by blast
  qed
next
  case (Pi W A A' R L B B' rho V S)
  have inc: "\<And>y. \<forall>x r. binds x r ((y,Nom)#W) \<longrightarrow> binds x Nom ((y,Nom)#V)"
    using Pi.prems by auto
  have dom: "P V A A' S" by (rule Pi.IH(1)[OF Pi.prems])
  show ?case
  proof (rule P.Pi[OF dom, where L=L], intro allI impI)
    fix y assume fresh: "y |\<notin>| L"
    from spec[OF Pi.IH(2), of y] fresh inc[of y] show
      "P ((y,Nom)#V) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) S"
      by blast
  qed
qed (fastforce intro: P.Star P.Bullet P.Var P.Fam P.App P.Beta P.CAbs P.CApp P.CBeta
   P.CPi P.Fix P.Pattern P.PatternFalse)+

lemma P_source:
  "P W a b R \<Longrightarrow> P W a a R"
proof (induction rule: P.induct)
  case (Abs L W a b R rho)
  show ?case
  proof (intro P.Abs[where L=L] allI impI)
    fix y assume "y |\<notin>| L"
    with spec[OF Abs.IH, of y] show
      "P ((y, Nom) # W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) R" by blast
  qed
next
  case (Pi W A A' R L B B' rho)
  show ?case
  proof (intro P.Pi[OF Pi.IH(1), where L=L] allI impI)
    fix y assume "y |\<notin>| L"
    with spec[OF Pi.IH(2), of y] show
      "P ((y, Nom) # W) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y)) R" by blast
  qed
next
  case Fix
  then show ?case by (intro P.App P.Fam) (simp_all add: param_def)
qed (auto simp: param_def intro: P.Star P.Bullet P.Var P.Fam P.App P.CAbs P.CApp P.CPi P.Pattern)

lemma P_target:
  "P W a b R \<Longrightarrow> P W b b R"
proof (induction rule: P.induct)
  case (Abs L W a b R rho)
  show ?case
  proof (intro P.Abs[where L=L] allI impI)
    fix y assume "y |\<notin>| L"
    with spec[OF Abs.IH, of y] show
      "P ((y, Nom) # W) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)) R" by blast
  qed
next
  case (Pi W A A' R L B B' rho)
  show ?case
  proof (intro P.Pi[OF Pi.IH(1), where L=L] allI impI)
    fix y assume "y |\<notin>| L"
    with spec[OF Pi.IH(2), of y] show
      "P ((y, Nom) # W) (open_tm_wrt_tm B' (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) R" by blast
  qed
next
  case Beta
  show ?case by (rule P_abs_apply[OF Beta.IH])
next
  case CBeta
  then show ?case by (auto elim: P_cabsE)
next
  case Fix
  then show ?case by (auto intro: P_unfold_cong)
qed (auto intro: P.Star P.Bullet P.Var P.Fam P.App P.CAbs P.CApp P.CPi P.Pattern)

definition Q where "Q a b \<longleftrightarrow> (\<exists>W. P W a b Nom)"
abbreviation steps where "steps \<equiv> rtranclp Q"

lemma P_Q: "P W a b R \<Longrightarrow> Q a b"
proof -
  let ?V = "map (\<lambda>(x,r). (x,Nom)) W"
  assume h: "P W a b R"
  have "\<forall>x r. binds x r W \<longrightarrow> binds x Nom ?V" by force
  from P_nominal_context[OF h this, of Nom] show ?thesis unfolding Q_def by blast
qed

lemma Q_source: "Q a b \<Longrightarrow> Q a a" unfolding Q_def by (meson P_source)
lemma Q_target: "Q a b \<Longrightarrow> Q b b" unfolding Q_def by (meson P_target)
lemma Q_scoped: "Q a b \<Longrightarrow> scoped 0 a \<and> scoped 0 b" unfolding Q_def by (meson P_scoped)

lemma Q_diamond: "Q a b \<Longrightarrow> Q a c \<Longrightarrow> \<exists>d. Q b d \<and> Q c d"
proof -
  assume "Q a b" "Q a c"
  then obtain W V where pa: "P W a b Nom" and pb: "P V a c Nom" unfolding Q_def by blast
  have "P (W@V) a b Nom" "P (W@V) a c Nom"
    by (intro P_weaken_ctx[OF pa] P_weaken_ctx[OF pb]; simp)+
  from P_diamond[OF this] show ?thesis
    unfolding P_join_def Q_def by blast
qed

lemma Q_strip:
  assumes "steps a c" "Q a b"
  shows "\<exists>d. Q c d \<and> steps b d"
  using assms
proof (induction rule: rtranclp_induct)
  case base then show ?case by blast
next
  case (step y z)
  then obtain d where "Q y d" "steps b d" by blast
  with Q_diamond[OF step.hyps(2)] show ?case
    by (meson rtranclp.rtrancl_into_rtrancl)
qed

lemma steps_diamond:
  assumes "steps a b" "steps a c"
  shows "\<exists>d. steps b d \<and> steps c d"
  using assms
proof (induction rule: rtranclp_induct)
  case base then show ?case by blast
next
  case (step y z)
  then obtain d where yd: "steps y d" and cd: "steps c d" by blast
  from Q_strip[OF yd step.hyps(2)] obtain e where "Q d e" "steps z e" by blast
  with cd show ?case by (meson rtranclp.rtrancl_into_rtrancl)
qed

definition convertible where
  "convertible a b \<longleftrightarrow> (\<exists>c. steps a c \<and> steps b c)"

lemma convertible_refl [simp]: "convertible a a"
  unfolding convertible_def by blast

lemma convertible_sym: "convertible a b \<Longrightarrow> convertible b a"
  unfolding convertible_def by blast

lemma convertible_trans:
  "convertible a b \<Longrightarrow> convertible b c \<Longrightarrow> convertible a c"
  unfolding convertible_def by (meson steps_diamond rtranclp_trans)

lemma step_convertible: "steps a b \<Longrightarrow> convertible a b"
  unfolding convertible_def by blast

lemma Q_convertible: "Q a b \<Longrightarrow> convertible a b"
  by (blast intro: step_convertible)

lemma steps_into_Q_refl:
  "steps a b \<Longrightarrow> Q a a \<Longrightarrow> Q b b"
  by (induction rule: rtranclp_induct) (auto dest: Q_target)

lemma Q_common:
  assumes "list_all (case_prod Q) ps"
  obtains W where "\<And>a b. (a,b) \<in> set ps \<Longrightarrow> P W a b Nom"
proof -
  have "\<exists>W. \<forall>a b. (a,b) \<in> set ps \<longrightarrow> P W a b Nom"
    using assms
  proof (induction ps)
    case Nil then show ?case by simp
  next
    case (Cons p ps)
    then obtain a b where p: "p = (a,b)" and "Q a b" by (cases p) auto
    then obtain V where pv: "P V a b Nom" unfolding Q_def by blast
    from Cons obtain W where pw: "\<forall>a b. (a,b) \<in> set ps \<longrightarrow> P W a b Nom" by auto
    have "\<forall>a b. (a,b) \<in> set (p # ps) \<longrightarrow> P (W@V) a b Nom"
    proof (intro allI impI)
      fix s t assume "(s,t) \<in> set (p#ps)"
      then consider "(s,t) = p" | "(s,t) \<in> set ps" by auto
      then show "P (W@V) s t Nom"
      proof cases
        case 1 then show ?thesis using pv p by (auto intro: P_weaken_ctx)
      next
        case 2
        then have "P W s t Nom" using pw by blast
        then show ?thesis by (rule P_weaken_ctx) simp
      qed
    qed
    then show ?case by blast
  qed
  then show thesis using that by blast
qed

lemma Q_bundle:
  "list_all (case_prod Q) ps \<Longrightarrow> \<exists>W. \<forall>a b. (a,b) \<in> set ps \<longrightarrow> P W a b Nom"
  by (erule Q_common) blast

lemma Q_var [intro]: "Q (a_Var_f x) (a_Var_f x)"
  unfolding Q_def by (auto intro!: exI[of _ "[(x,Nom)]"] P.Var)

lemma Q_base [intro]:
  "Q a_Star a_Star" "Q a_Bullet a_Bullet" "Q (a_Fam Fix) (a_Fam Fix)"
  unfolding Q_def by (auto intro: P.Star P.Bullet P.Fam)

lemma Q_app:
  assumes "Q a b" "Q t u"
  shows "Q (a_App a nu t) (a_App b nu u)"
proof -
  have ls: "list_all (case_prod Q) [(a,b),(t,u)]" using assms by simp
  from Q_bundle[OF ls] obtain W where "P W a b Nom" "P W t u Nom" by auto
  then have "P W (a_App a nu t) (a_App b nu u) Nom" by (intro P.App) simp_all
  then show ?thesis unfolding Q_def by blast
qed

lemma Q_capp: "Q a b \<Longrightarrow> Q (a_CApp a g_Triv) (a_CApp b g_Triv)"
  unfolding Q_def by (blast intro: P.CApp)

lemma Q_cabs: "Q a b \<Longrightarrow> Q (a_UCAbs a) (a_UCAbs b)"
  unfolding Q_def by (blast intro: P.CAbs)

lemma Q_cpi:
  "Q a a' \<Longrightarrow> Q b b' \<Longrightarrow> Q A A' \<Longrightarrow> Q B B' \<Longrightarrow>
    Q (a_CPi (Eq a b A R) B) (a_CPi (Eq a' b' A' R) B')"
  by (rule Q_common[of "[(a,a'),(b,b'),(A,A'),(B,B')]"])
    (auto simp: Q_def intro!: P.CPi intro: P_weaken_role)

lemma Q_subst:
  "Q a b \<Longrightarrow> Q u v \<Longrightarrow> Q (tm_subst_tm_tm u x a) (tm_subst_tm_tm v x b)"
  by (rule Q_common[of "[(a,b),(u,v)]"])
     (auto simp: Q_def intro!: P_subst)

lemma Q_abs:
  assumes "Q (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    "x |\<notin>| fv_tm_tm_tm a" "x |\<notin>| fv_tm_tm_tm b"
  shows "Q (a_UAbs rho a) (a_UAbs rho b)"
proof -
  from assms(1) obtain W where
    p: "P W (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) Nom"
    unfolding Q_def by blast
  have inc: "set W \<subseteq> set ((x,Nom)#W)" by auto
  from P_weaken_ctx[OF p inc] assms(2,3)
  have "\<And>y. P ((y,Nom)#W) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)) Nom"
    by (rule P_open_rename)
  then have "P W (a_UAbs rho a) (a_UAbs rho b) Nom"
    by (intro P.Abs[where L="{||}"]) simp
  then show ?thesis unfolding Q_def by blast
qed

lemma Q_pi:
  assumes "Q A A'" "Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
     "x |\<notin>| fv_tm_tm_tm B" "x |\<notin>| fv_tm_tm_tm B'"
  shows "Q (a_Pi rho A B) (a_Pi rho A' B')"
proof -
  from assms(1,2) have ls:
    "list_all (case_prod Q) [(A,A'),(open_tm_wrt_tm B (a_Var_f x),open_tm_wrt_tm B' (a_Var_f x))]"
    by simp
  from Q_bundle[OF ls] obtain W where
    D: "P W A A' Nom" and
    p: "P W (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) Nom" by auto
  have inc: "set W \<subseteq> set ((x,Nom)#W)" by auto
  from P_weaken_ctx[OF p inc] assms(3,4)
  have "\<And>y. P ((y,Nom)#W) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)) Nom"
    by (rule P_open_rename)
  then have "P W (a_Pi rho A B) (a_Pi rho A' B') Nom"
    by (intro P.Pi[OF D,where L="{||}"]) simp
  then show ?thesis unfolding Q_def by blast
qed

lemma Q_abs_cofinite:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
  shows "Q (a_UAbs rho a) (a_UAbs rho b)"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  then show ?thesis using spec[OF assms, of x] by (auto intro: Q_abs)
qed

lemma Q_pi_cofinite:
  assumes "Q A A'" "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
  shows "Q (a_Pi rho A B) (a_Pi rho A' B')"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| fv_tm_tm_tm B |\<union>| fv_tm_tm_tm B')"
    using fresh_nat by blast
  then show ?thesis using assms(1) spec[OF assms(2), of x] by (auto intro: Q_pi)
qed

lemma Q_pi_inv:
  assumes "Q (a_Pi rho A B) q"
  obtains A' B' L where "q = a_Pi rho A' B'"
    "Q A A'" "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
proof -
  from assms obtain W where "P W (a_Pi rho A B) q Nom" unfolding Q_def by blast
  then obtain A' B' L where e: "q = a_Pi rho A' B'" and d: "P W A A' Nom" and b:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
     P ((x,Nom)#W) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) Nom"
    by (auto elim: P_piE)
  have "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    using b by (auto intro: P_Q)
  then show thesis by (rule that[OF e P_Q[OF d]])
qed

lemma Q_cpi_inv:
  assumes "Q (a_CPi (Eq a b A R) B) q"
  obtains a' b' A' B' where "q = a_CPi (Eq a' b' A' R) B'"
    "Q a a'" "Q b b'" "Q A A'" "Q B B'"
  using assms unfolding Q_def by (auto elim!: P_cpiE intro: that P_Q)

lemma Q_open_cofinite:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
     Q (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    and arg: "Q t u"
  shows "Q (open_tm_wrt_tm a t) (open_tm_wrt_tm b u)"
proof -
  obtain x where f: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  then have p: "Q (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    using spec[OF assms(1), of x] by simp
  then have "scoped 1 a" "scoped 1 b" by (auto dest: Q_scoped)
  with f Q_subst[OF p arg, of x] show ?thesis
    by (simp add: scoped_open_f_subst)
qed

lemma Q_open_pi:
  "Q (a_Pi rho A B) (a_Pi rho A' B') \<Longrightarrow> Q t u
    \<Longrightarrow> Q (open_tm_wrt_tm B t) (open_tm_wrt_tm B' u)"
  by (erule Q_pi_inv) (auto intro: Q_open_cofinite)

lemma Q_self_cpi:
  assumes "Q (a_CPi phi B) (a_CPi phi B)"
  shows "Q B B"
  using assms by (cases phi) (auto elim!: Q_cpi_inv)

lemma Q_self_cpi_components:
  "Q (a_CPi (Eq a b A R) B) (a_CPi (Eq a b A R) B) \<Longrightarrow> Q a a \<and> Q b b \<and> Q A A"
  by (auto elim!: Q_cpi_inv)

lemma Q_self_pi_dom:
  "Q (a_Pi rho A B) (a_Pi rho A B) \<Longrightarrow> Q A A"
  by (auto elim!: Q_pi_inv)

fun Q_constraint where
  "Q_constraint (Eq a b A R) = (Q a a \<and> Q b b \<and> Q A A)"

fun Q_sort where
  "Q_sort (Tm A) = Q A A"
| "Q_sort (Co p) = Q_constraint p"

lemma Q_cpi_self:
  "Q_constraint p \<Longrightarrow> Q B B \<Longrightarrow> Q (a_CPi p B) (a_CPi p B)"
  by (cases p) (auto intro: Q_cpi)

lemma co_open_Q_refl [simp]:
  "Q (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) \<longleftrightarrow> Q B B"
proof
  assume h: "Q (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
  then have "scoped 0 B" by (auto dest: Q_scoped)
  with h show "Q B B" by (simp add: scoped_co_identity)
next
  assume h: "Q B B"
  hence "scoped 0 B" by (auto dest: Q_scoped)
  with h show "Q (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
    by (simp add: scoped_co_identity)
qed

lemma Q_open_co:
  assumes "Q B B"
  shows "Q (open_tm_wrt_co B g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  have "scoped 0 B" using assms by (auto dest: Q_scoped)
  then show ?thesis using assms by (simp add: scoped_co_identity)
qed

lemma PropWff_Q: "PropWff G p \<Longrightarrow> Q_constraint p"
  and Typing_Q: "Typing G a A \<Longrightarrow> Q a a \<and> Q A A"
  and Iso_Q: "Iso G D p q \<Longrightarrow> Q_constraint p \<and> Q_constraint q"
  and DefEq_Q: "DefEq G D a b A R \<Longrightarrow> Q a a \<and> Q b b \<and> Q A A"
  and Ctx_Q: "Ctx G \<Longrightarrow> \<forall>x s. binds x s G \<longrightarrow> Q_sort s"
  apply (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  apply (auto simp: toplevel_def dest: cofinite_has Q_self_cpi_components
    intro: Q_abs_cofinite Q_pi_cofinite Q_app Q_cabs Q_capp Q_cpi_self Q_open_pi Q_open_co
      Q_self_cpi Q_self_pi_dom)
  by (metis Q_sort.simps Q_constraint.simps)+


subsection \<open>Compatibility of the join relation with syntax\<close>

lemma steps_map:
  assumes "steps a b" "\<And>x y. Q x y \<Longrightarrow> Q (f x) (f y)"
  shows "steps (f a) (f b)"
  using assms(1) by (induction rule: rtranclp_induct)
    (auto intro: assms(2) rtranclp.rtrancl_into_rtrancl)

lemma steps_binary:
  assumes "steps a b" "steps c d" "Q a a" "Q c c"
    and comp: "\<And>x y u v. Q x y \<Longrightarrow> Q u v \<Longrightarrow> Q (f x u) (f y v)"
  shows "steps (f a c) (f b d)"
proof -
  have "steps (f a c) (f b c)"
    by (rule steps_map[OF assms(1)]) (blast intro: comp assms(4))
  moreover have "steps (f b c) (f b d)"
    by (rule steps_map[OF assms(2)]) (blast intro: comp steps_into_Q_refl[OF assms(1,3)])
  ultimately show ?thesis by (rule rtranclp_trans)
qed

lemma convertible_binary:
  assumes "convertible a b" "convertible c d" "Q a a" "Q b b" "Q c c" "Q d d"
    and comp: "\<And>x y u v. Q x y \<Longrightarrow> Q u v \<Longrightarrow> Q (f x u) (f y v)"
  shows "convertible (f a c) (f b d)"
proof -
  from assms(1,2) obtain p q where ab: "steps a p" "steps b p" and cd: "steps c q" "steps d q"
    unfolding convertible_def by blast
  from steps_binary[where f=f, OF ab(1) cd(1) assms(3,5) comp]
       steps_binary[where f=f, OF ab(2) cd(2) assms(4,6) comp]
  show ?thesis unfolding convertible_def by blast
qed

lemma convertible_unary:
  assumes "convertible a b" "\<And>x y. Q x y \<Longrightarrow> Q (f x) (f y)"
  shows "convertible (f a) (f b)"
  using assms(1) unfolding convertible_def by (meson steps_map assms(2))

lemma close_tm_open:
  assumes "scoped (Suc k) a" "x |\<notin>| fv_tm_tm_tm a"
  shows "close_tm k x (open_tm_wrt_tm_rec k (a_Var_f x) a) = a"
  using assms
  by (induction "Suc k" a arbitrary: k rule: scoped.induct)
     (auto split: if_splits)

lemma join_abs_cofinite:
  assumes h: "\<forall>x. x |\<notin>| L \<longrightarrow>
    convertible (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    and sc: "scoped 1 a" "scoped 1 b"
  shows "convertible (a_UAbs rho a) (a_UAbs rho b)"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b)"
    using fresh_nat by blast
  have "convertible (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    using spec[OF h, of x] fresh by simp
  then have "convertible
      (a_UAbs rho (close_tm 0 x (open_tm_wrt_tm a (a_Var_f x))))
      (a_UAbs rho (close_tm 0 x (open_tm_wrt_tm b (a_Var_f x))))"
  proof (rule convertible_unary)
    fix t u assume q: "Q t u"
    then have sc': "scoped 0 t" "scoped 0 u" by (auto dest: Q_scoped)
    show "Q (a_UAbs rho (close_tm 0 x t)) (a_UAbs rho (close_tm 0 x u))"
      by (rule Q_abs[where x=x])
        (simp_all add: scoped_open_close sc' q scoped_close_fresh[OF sc'(1)] scoped_close_fresh[OF sc'(2)])
  qed
  with fresh sc show ?thesis by (simp add: close_tm_open)
qed

lemma convertible_pi:
  assumes d: "convertible A A'" and b: "\<forall>x. x |\<notin>| L \<longrightarrow>
    convertible (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    and a: "Q A A" "Q A' A'" and body: "scoped 1 B" "scoped 1 B'"
    and refl: "\<forall>x. x |\<notin>| M \<longrightarrow> Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) \<and>
       Q (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
  shows "convertible (a_Pi rho A B) (a_Pi rho A' B')"
proof -
  obtain x where f: "x |\<notin>| (L |\<union>| M |\<union>| fv_tm_tm_tm B |\<union>| fv_tm_tm_tm B')"
    using fresh_nat by blast
  let ?B = "open_tm_wrt_tm B (a_Var_f x)" and ?B' = "open_tm_wrt_tm B' (a_Var_f x)"
  have bb: "convertible ?B ?B'" using spec[OF b, of x] f by simp
  have rr: "Q ?B ?B" "Q ?B' ?B'" using spec[OF refl, of x] f by auto
  have comp: "Q (a_Pi rho U (close_tm 0 x t)) (a_Pi rho V (close_tm 0 x u))"
    if "Q U V" "Q t u" for U V t u
  proof -
    have sc: "scoped 0 t" "scoped 0 u" using that(2) by (auto dest: Q_scoped)
    show ?thesis
      by (rule Q_pi[OF that(1), where x=x])
         (simp_all add: scoped_open_close sc that scoped_close_fresh[OF sc(1)] scoped_close_fresh[OF sc(2)])
  qed
  from convertible_binary[where f="\<lambda>U t. a_Pi rho U (close_tm 0 x t)", OF d bb a rr comp] body f show ?thesis
    by (simp add: close_tm_open)
qed

lemma steps_pi_inv:
  assumes "steps (a_Pi rho A B) t"
  obtains A' B' L where "t = a_Pi rho A' B'" "steps A A'"
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      steps (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
proof -
  have "\<exists>A' B' L. t = a_Pi rho A' B' \<and> steps A A' \<and>
    (\<forall>x. x |\<notin>| L \<longrightarrow>
      steps (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)))"
    using assms
  proof (induction rule: rtranclp_induct)
    case base then show ?case by blast
  next
    case (step y z)
    then obtain A' B' L where y: "y = a_Pi rho A' B'" and d: "steps A A'"
      and bd: "\<forall>x. x |\<notin>| L \<longrightarrow>
        steps (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))" by blast
    from Q_pi_inv[OF step.hyps(2)[unfolded y]] obtain A'' B'' M where
      z: "z = a_Pi rho A'' B''" and dd: "Q A' A''" and
      bdd: "\<forall>x. x |\<notin>| M \<longrightarrow>
        Q (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B'' (a_Var_f x))" .
    have us: "\<forall>x. x |\<notin>| (L |\<union>| M) \<longrightarrow>
        steps (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B'' (a_Var_f x))"
      using bd bdd by (auto intro: rtranclp.rtrancl_into_rtrancl)
    from z us rtranclp.rtrancl_into_rtrancl[OF d dd] show ?case by blast
  qed
  with that show thesis by blast
qed

lemma convertible_pi_inv:
  assumes "convertible (a_Pi rho A B) (a_Pi rho' A' B')"
  obtains L where "rho = rho'" "convertible A A'"
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      convertible (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
proof -
  from assms obtain t where
    t: "steps (a_Pi rho A B) t" "steps (a_Pi rho' A' B') t" unfolding convertible_def by blast
  from steps_pi_inv[OF t(1)] obtain A1 B1 L where eq: "t = a_Pi rho A1 B1"
    and aa: "steps A A1" and bb: "\<forall>x. x |\<notin>| L \<longrightarrow>
      steps (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x))" .
  from steps_pi_inv[OF t(2)] obtain A2 B2 M where eq': "t = a_Pi rho' A2 B2"
    and aa': "steps A' A2" and bb': "\<forall>x. x |\<notin>| M \<longrightarrow>
      steps (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))" .
  have eqs: "rho = rho'" "A1 = A2" "B1 = B2" using eq eq' by simp_all
  have joins_A: "convertible A A'" using aa aa' eqs by (auto simp: convertible_def)
  have joins_B: "\<forall>x. x |\<notin>| (L |\<union>| M) \<longrightarrow>
      convertible (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    using bb bb' eqs by (auto simp: convertible_def)
  show thesis by (rule that[OF eqs(1) joins_A joins_B])
qed

lemma convertible_open_pi:
  assumes p: "convertible (a_Pi rho A B) (a_Pi rho A' B')" and arg: "convertible t u"
    and s: "Q (a_Pi rho A B) (a_Pi rho A B)" "Q (a_Pi rho A' B') (a_Pi rho A' B')"
       "Q t t" "Q u u"
  shows "convertible (open_tm_wrt_tm B t) (open_tm_wrt_tm B' u)"
proof -
  from convertible_pi_inv[OF p] obtain L where b:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
       convertible (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))" by blast
  from Q_pi_inv[OF s(1)] obtain M where m:
    "\<forall>x. x |\<notin>| M \<longrightarrow> Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    by auto
  from Q_pi_inv[OF s(2)] obtain N where n:
    "\<forall>x. x |\<notin>| N \<longrightarrow> Q (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    by auto
  obtain x where f: "x |\<notin>| (L |\<union>| M |\<union>| N |\<union>| fv_tm_tm_tm B |\<union>| fv_tm_tm_tm B')"
    using fresh_nat by blast
  let ?B = "open_tm_wrt_tm B (a_Var_f x)" and ?B' = "open_tm_wrt_tm B' (a_Var_f x)"
  have bb: "convertible ?B ?B'" using spec[OF b, of x] f by simp
  have rr: "Q ?B ?B" "Q ?B' ?B'" using spec[OF m, of x] spec[OF n, of x] f by auto
  have sc: "scoped 1 B" "scoped 1 B'" using s(1,2) by (auto dest: Q_scoped)
  have fresh: "x |\<notin>| fv_tm_tm_tm B" "x |\<notin>| fv_tm_tm_tm B'" using f by auto
  from convertible_binary[where f="\<lambda>b v. tm_subst_tm_tm v x b", OF bb arg rr s(3,4) Q_subst[where x=x]]
  show ?thesis by (simp only: scoped_open_f_subst[OF sc(1) fresh(1)] scoped_open_f_subst[OF sc(2) fresh(2)])
qed


lemma steps_cpi:
  assumes sa: "steps a a'" and sb: "steps b b'" and sA: "steps A A'" and sB: "steps B B'"
    and q: "Q a a" "Q b b" "Q A A" "Q B B"
  shows "steps (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r) B')"
proof -
  have qa: "Q a' a'" using sa q(1) by (rule steps_into_Q_refl)
  have qb: "Q b' b'" using sb q(2) by (rule steps_into_Q_refl)
  have qA: "Q A' A'" using sA q(3) by (rule steps_into_Q_refl)
  have "steps (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b A r) B)"
    by (rule steps_map[OF sa, where f="\<lambda>a. a_CPi (Eq a b A r) B"])
       (blast intro: Q_cpi q)
  moreover have "steps (a_CPi (Eq a' b A r) B) (a_CPi (Eq a' b' A r) B)"
    by (rule steps_map[OF sb, where f="\<lambda>b. a_CPi (Eq a' b A r) B"])
       (blast intro: Q_cpi q qa)
  moreover have "steps (a_CPi (Eq a' b' A r) B) (a_CPi (Eq a' b' A' r) B)"
    by (rule steps_map[OF sA, where f="\<lambda>A. a_CPi (Eq a' b' A r) B"])
       (blast intro: Q_cpi q qa qb)
  moreover have "steps (a_CPi (Eq a' b' A' r) B) (a_CPi (Eq a' b' A' r) B')"
    by (rule steps_map[OF sB, where f="\<lambda>B. a_CPi (Eq a' b' A' r) B"])
       (blast intro: Q_cpi qa qb qA)
  ultimately show ?thesis by (meson rtranclp_trans)
qed

lemma convertible_cpi:
  assumes "convertible a a'" "convertible b b'" "convertible A A'" "convertible B B'"
    and q: "Q a a" "Q b b" "Q A A" "Q B B" "Q a' a'" "Q b' b'" "Q A' A'" "Q B' B'"
  shows "convertible (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r) B')"
proof -
  from assms(1-4) obtain xa xb xA xB where j:
    "steps a xa" "steps b xb" "steps A xA" "steps B xB"
    "steps a' xa" "steps b' xb" "steps A' xA" "steps B' xB"
    unfolding convertible_def by blast
  show ?thesis using steps_cpi[OF j(1-4) q(1-4), of r] steps_cpi[OF j(5-8) q(5-8), of r]
    unfolding convertible_def by blast
qed

lemma steps_cpi_inv:
  assumes "steps (a_CPi (Eq a b A r) B) t"
  obtains a' b' A' B' where "t = a_CPi (Eq a' b' A' r) B'"
    "steps a a'" "steps b b'" "steps A A'" "steps B B'"
proof -
  have "\<exists>a' b' A' B'. t = a_CPi (Eq a' b' A' r) B' \<and>
         steps a a' \<and> steps b b' \<and> steps A A' \<and> steps B B'"
    using assms
  proof (induction rule: rtranclp_induct)
    case base then show ?case by blast
  next
    case (step y z)
    then obtain a' b' A' B' where y: "y = a_CPi (Eq a' b' A' r) B'" and s:
      "steps a a'" "steps b b'" "steps A A'" "steps B B'" by blast
    from Q_cpi_inv[OF step.hyps(2)[unfolded y]] obtain a'' b'' A'' B'' where
      z: "z = a_CPi (Eq a'' b'' A'' r) B''" and d:
      "Q a' a''" "Q b' b''" "Q A' A''" "Q B' B''" .
    show ?case using z by (blast intro: rtranclp.rtrancl_into_rtrancl[OF s(1) d(1)]
      rtranclp.rtrancl_into_rtrancl[OF s(2) d(2)] rtranclp.rtrancl_into_rtrancl[OF s(3) d(3)]
      rtranclp.rtrancl_into_rtrancl[OF s(4) d(4)])
  qed
  with that show thesis by blast
qed

lemma convertible_cpi_inv:
  assumes "convertible (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r') B')"
  shows "r = r' \<and> convertible a a' \<and> convertible b b' \<and> convertible A A' \<and> convertible B B'"
proof -
  from assms obtain d where p: "steps (a_CPi (Eq a b A r) B) d" "steps (a_CPi (Eq a' b' A' r') B') d"
    unfolding convertible_def by blast
  from steps_cpi_inv[OF p(1)] obtain xa xb xA xB where "d = a_CPi (Eq xa xb xA r) xB"
    "steps a xa" "steps b xb" "steps A xA" "steps B xB" .
  moreover from steps_cpi_inv[OF p(2)] obtain ya yb yA yB where "d = a_CPi (Eq ya yb yA r') yB"
    "steps a' ya" "steps b' yb" "steps A' yA" "steps B' yB" .
  ultimately show ?thesis unfolding convertible_def by auto
qed

lemma Q_spine:
  "Q a b \<Longrightarrow> spine a = Some s \<Longrightarrow> clear_spine s \<Longrightarrow> spine b = Some s"
  unfolding Q_def by (blast intro: P_spine)

lemma steps_spine:
  "steps a b \<Longrightarrow> spine a = Some s \<Longrightarrow> clear_spine s \<Longrightarrow> spine b = Some s"
  by (induction rule: rtranclp_induct) (auto intro: Q_spine)

definition neutral where "neutral a \<longleftrightarrow> (\<exists>s. spine a = Some s \<and> clear_spine s)"

lemma Q_neutral: "Q a b \<Longrightarrow> neutral a \<Longrightarrow> neutral b"
  unfolding neutral_def by (blast intro: Q_spine)

lemma steps_neutral: "steps a b \<Longrightarrow> neutral a \<Longrightarrow> neutral b"
  by (induction rule: rtranclp_induct) (auto intro: Q_neutral)

lemma neutral_app: "neutral (a_App a nu b) \<Longrightarrow> neutral a"
  unfolding neutral_def by (auto split: option.splits dest: clear_spine_tail)

lemma neutral_capp: "neutral (a_CApp a g_Triv) \<Longrightarrow> neutral a"
  unfolding neutral_def by (auto split: option.splits dest: clear_spine_tail)

lemma clear_spine_fix_flags [simp]: "\<not> clear_spine fix_flags"
  unfolding clear_spine_def by (metis append_Nil)

lemma neutral_fix [simp]: "\<not> neutral (fix_redex t u)"
  unfolding neutral_def clear_spine_def by (simp add: exI[where x="[]"])

lemma P_neutral:
  "P W a b R \<Longrightarrow> neutral a \<Longrightarrow> neutral b"
  by (blast intro: Q_neutral P_Q)

lemma Q_neutral_app_inv:
  assumes "Q (a_App a nu b) t" "neutral (a_App a nu b)"
  obtains a' b' where "t = a_App a' nu b'" "Q a a'" "Q b b'"
proof -
  from assms(2) have na: "neutral a" by (rule neutral_app)
  from assms(1) obtain W where p: "P W (a_App a nu b) t Nom" unfolding Q_def by blast
  from p assms(2) na show thesis
    apply (elim P_appE)
      apply (fastforce intro: that P_Q)
     apply (auto simp: neutral_def dest: P_spine)
    done
qed

lemma Q_neutral_capp_inv:
  assumes "Q (a_CApp a g_Triv) t" "neutral (a_CApp a g_Triv)"
  obtains a' where "t = a_CApp a' g_Triv" "Q a a'"
proof -
  from assms(2) have na: "neutral a" by (rule neutral_capp)
  from assms(1) obtain W where p: "P W (a_CApp a g_Triv) t Nom" unfolding Q_def by blast
  from p na show thesis
    apply (elim P_cappE)
     apply (fastforce intro: that P_Q)
    apply (auto simp: neutral_def dest: P_spine)
    done
qed

lemma steps_neutral_app_inv:
  assumes "steps (a_App a nu b) t" "neutral (a_App a nu b)"
  obtains a' b' where "t = a_App a' nu b'" "steps a a'" "steps b b'"
proof -
  have "\<exists>a' b'. t = a_App a' nu b' \<and> steps a a' \<and> steps b b'"
    using assms(1)
  proof (induction rule: rtranclp_induct)
    case base then show ?case by blast
  next
    case (step y z)
    then obtain a' b' where y: "y = a_App a' nu b'" and ab: "steps a a'" "steps b b'" by blast
    have "neutral y" using step.hyps(1) assms(2) by (rule steps_neutral)
    from Q_neutral_app_inv[OF step.hyps(2)[unfolded y] this[unfolded y]] obtain a'' b'' where
      z: "z = a_App a'' nu b''" and ab': "Q a' a''" "Q b' b''" .
    show ?case using z by (blast intro: rtranclp.rtrancl_into_rtrancl[OF ab(1) ab'(1)]
        rtranclp.rtrancl_into_rtrancl[OF ab(2) ab'(2)])
  qed
  with that show thesis by blast
qed

lemma steps_neutral_capp_inv:
  assumes "steps (a_CApp a g_Triv) t" "neutral (a_CApp a g_Triv)"
  obtains a' where "t = a_CApp a' g_Triv" "steps a a'"
proof -
  have "\<exists>a'. t = a_CApp a' g_Triv \<and> steps a a'"
    using assms(1)
  proof (induction rule: rtranclp_induct)
    case base then show ?case by blast
  next
    case (step y z)
    then obtain a' where y: "y = a_CApp a' g_Triv" and a: "steps a a'" by blast
    have "neutral y" using step.hyps(1) assms(2) by (rule steps_neutral)
    from Q_neutral_capp_inv[OF step.hyps(2)[unfolded y] this[unfolded y]] obtain a'' where
      z: "z = a_CApp a'' g_Triv" and a': "Q a' a''" .
    show ?case using z by (blast intro: rtranclp.rtrancl_into_rtrancl[OF a a'])
  qed
  with that show thesis by blast
qed

lemma case_path_neutral:
  "CasePath R a F \<Longrightarrow> scoped 0 a \<Longrightarrow> neutral a"
  unfolding neutral_def by (blast dest: case_path_spine)

lemma convertible_neutral_app_inv:
  assumes "convertible (a_App a nu b) (a_App a' nu b')" "neutral (a_App a nu b)" "neutral (a_App a' nu b')"
  shows "convertible a a' \<and> convertible b b'"
proof -
  from assms(1) obtain z where p: "steps (a_App a nu b) z" "steps (a_App a' nu b') z"
    unfolding convertible_def by blast
  from steps_neutral_app_inv[OF p(1) assms(2)] obtain s t where "z = a_App s nu t" "steps a s" "steps b t" .
  moreover from steps_neutral_app_inv[OF p(2) assms(3)] obtain s' t' where "z = a_App s' nu t'" "steps a' s'" "steps b' t'" .
  ultimately show ?thesis unfolding convertible_def by auto
qed

lemma convertible_neutral_capp_inv:
  assumes "convertible (a_CApp a g_Triv) (a_CApp b g_Triv)" "neutral (a_CApp a g_Triv)" "neutral (a_CApp b g_Triv)"
  shows "convertible a b"
proof -
  from assms(1) obtain z where p: "steps (a_CApp a g_Triv) z" "steps (a_CApp b g_Triv) z"
    unfolding convertible_def by blast
  from steps_neutral_capp_inv[OF p(1) assms(2)] obtain t where "z = a_CApp t g_Triv" "steps a t" .
  moreover from steps_neutral_capp_inv[OF p(2) assms(3)] obtain t' where "z = a_CApp t' g_Triv" "steps b t'" .
  ultimately show ?thesis unfolding convertible_def by auto
qed


subsection \<open>Soundness of definitional equality in good contexts\<close>

lemma Q_app_parts:
  assumes "Q (a_App a nu b) (a_App a nu b)"
  shows "Q a a \<and> Q b b"
proof -
  from assms obtain W where "P W (a_App a nu b) (a_App a nu b) Nom" unfolding Q_def by blast
  then show ?thesis by (cases rule: P_appE) (auto intro: P_Q P_source)
qed

lemma Q_capp_part: "Q (a_CApp a g_Triv) (a_CApp a g_Triv) \<Longrightarrow> Q a a"
  unfolding Q_def by (auto elim!: P_cappE intro: P_source)

lemma Q_prefix_part:
  "Q (fix_prefix t) (fix_prefix t) \<Longrightarrow> Q t t" unfolding Q_def by (auto simp: P_prefix)

lemma Q_beta_App:
  assumes "Q (a_UAbs rho h) (a_UAbs rho h)" "Q u u"
  shows "Q (a_App (a_UAbs rho h) (Rho rho) u) (open_tm_wrt_tm h u)"
proof -
  have "list_all (case_prod Q) [(a_UAbs rho h,a_UAbs rho h),(u,u)]"
    using assms by simp
  from Q_bundle[OF this] obtain W where "P W (a_UAbs rho h) (a_UAbs rho h) Nom" "P W u u Nom"
    by auto
  then show ?thesis unfolding Q_def by (blast intro: P.Beta)
qed

lemma Q_beta_CApp:
  assumes "Q (a_UCAbs h) (a_UCAbs h)"
  shows "Q (a_CApp (a_UCAbs h) g_Triv) (open_tm_wrt_co h g_Triv)"
proof -
  have "scoped 0 h" using assms by (auto dest: Q_scoped)
  moreover have "Q (a_CApp (a_UCAbs h) g_Triv) h"
    using assms unfolding Q_def by (blast intro: P.CBeta)
  ultimately show ?thesis by (simp add: scoped_co_identity)
qed

lemma Q_beta_Fix:
  assumes "Q t t" "Q u u"
  shows "Q (fix_redex t u) (fix_unfold u)"
proof -
  have "list_all (case_prod Q) [(t,t),(u,u)]" using assms by simp
  from Q_bundle[OF this] obtain W where "P W t t Nom" "P W u u Nom" by auto
  then show ?thesis unfolding Q_def by (blast intro: P.Fix)
qed

lemma Beta_Q:
  assumes "Beta a b R" "Typing G a A"
  shows "Q a b"
  using assms(1)
proof (cases rule: beta_cases)
  case (Term h rho u)
  from Typing_Q[OF assms(2), unfolded Term(1)] have
    "Q (a_UAbs rho h) (a_UAbs rho h) \<and> Q u u"
    by (auto dest: Q_app_parts)
  then show ?thesis unfolding Term(1,2) by (auto intro: Q_beta_App)
next
  case (Coer h)
  from Typing_Q[OF assms(2), unfolded Coer(1)] have "Q (a_UCAbs h) (a_UCAbs h)"
    by (auto dest: Q_capp_part)
  then show ?thesis unfolding Coer(1,2) by (rule Q_beta_CApp)
next
  case (Fix t u)
  from Typing_Q[OF assms(2), unfolded Fix(1)] have "Q t t" "Q u u"
    by (auto dest: Q_app_parts Q_prefix_part)
  then show ?thesis unfolding Fix(1,2) by (rule Q_beta_Fix)
next
  case Pat
  with Typing_no_pattern[OF assms(2)] show ?thesis by metis
qed

lemma Par_context_inclusion:
  assumes "Par W a b R" "set W \<subseteq> set V"
  shows "Par V a b R"
  by (rule P_Par[OF P_weaken_ctx[OF Par_P[OF assms(1)] assms(2)]])

lemma Par_add_binding:
  "Par W a b R \<Longrightarrow> Par (p#W) a b R"
  by (rule Par_context_inclusion) auto

lemma Good_term_binder:
  assumes "Good G D"
  shows "Good ((x,Tm A)#G) D"
  unfolding Good_def ctx_nom.simps
proof (intro allI impI)
  fix c a b T r
  assume "binds c (Co (Eq a b T r)) ((x,Tm A)#G)" "c |\<in>| D"
  then have "binds c (Co (Eq a b T r)) G" "c |\<in>| D" by auto
  with assms obtain u where d: "Par (ctx_nom G) a u r" "Par (ctx_nom G) b u r"
    unfolding Good_def by blast
  show "\<exists>u. Par ((x,Nom)#ctx_nom G) a u r \<and> Par ((x,Nom)#ctx_nom G) b u r"
    by (intro exI[of _ u] conjI Par_add_binding d)
qed

lemma Good_co_binder:
  "Good G D \<Longrightarrow> x |\<notin>| D \<Longrightarrow> Good ((x,Co p)#G) D"
  unfolding Good_def by (auto simp: ctx_nom.simps)

lemma Good_full_any:
  assumes "Good G (ctx_dom G)"
  shows "Good G D"
  unfolding Good_def
proof (intro allI impI)
  fix c a b T r
  assume d: "binds c (Co (Eq a b T r)) G"
  have "c |\<in>| ctx_dom G" by (rule ctx_dom_mem[THEN iffD2]) (use d in \<open>blast\<close>)
  with d assms show "\<exists>u. Par (ctx_nom G) a u r \<and> Par (ctx_nom G) b u r"
    unfolding Good_def by blast
qed

lemma Good_term_full:
  "Good G (ctx_dom G) \<Longrightarrow> Good ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G))"
  by (rule Good_term_binder[OF Good_full_any])

lemma Good_assumption:
  assumes "Good G D" "binds c (Co (Eq a b A R)) G" "c |\<in>| D"
  shows "convertible a b"
proof -
  from assms obtain d where p: "Par (ctx_nom G) a d R" "Par (ctx_nom G) b d R"
    unfolding Good_def by blast
  from r_into_rtranclp[where r=Q, OF P_Q[OF Par_P[OF p(1)]]] r_into_rtranclp[where r=Q, OF P_Q[OF Par_P[OF p(2)]]]
  show ?thesis unfolding convertible_def by blast
qed

fun compatible_constraints where
  "compatible_constraints (Eq a b A R) (Eq a' b' A' R') =
    (R = R' \<and> convertible a a' \<and> convertible b b' \<and> convertible A A')"

lemma convertible_Pi_parts:
  assumes d: "convertible A A'" and b: "\<forall>x. x |\<notin>| L \<longrightarrow>
    convertible (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    and p: "Q (a_Pi rho A B) (a_Pi rho A B)" "Q (a_Pi rho A' B') (a_Pi rho A' B')"
  shows "convertible (a_Pi rho A B) (a_Pi rho A' B')"
proof -
  from Q_pi_inv[OF p(1)] obtain M where m:
    "\<forall>x. x |\<notin>| M \<longrightarrow> Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    by auto
  from Q_pi_inv[OF p(2)] obtain N where n:
    "\<forall>x. x |\<notin>| N \<longrightarrow> Q (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    by auto
  have s: "scoped 1 B" "scoped 1 B'" using p by (auto dest: Q_scoped)
  have r: "\<forall>x. x |\<notin>| (M |\<union>| N) \<longrightarrow>
     Q (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) \<and>
     Q (open_tm_wrt_tm B' (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    using m n by auto
  from convertible_pi[OF d b Q_self_pi_dom[OF p(1)] Q_self_pi_dom[OF p(2)] s r]
  show ?thesis .
qed

lemma co_body_convertible:
  assumes "\<forall>c. c |\<notin>| L \<longrightarrow>
    (Good ((c,Co p)#G) D \<longrightarrow>
      convertible (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)))"
    "Good G D" "scoped 0 a" "scoped 0 b"
  shows "convertible a b"
proof -
  obtain c where "c |\<notin>| (L |\<union>| D)" using fresh_nat by blast
  with spec[OF assms(1), of c] assms(2-) show ?thesis
    by (auto simp: scoped_co_identity intro: Good_co_binder)
qed

lemma convertible_app:
  "convertible a a' \<Longrightarrow> convertible b b' \<Longrightarrow> Q a a \<Longrightarrow> Q a' a'
     \<Longrightarrow> Q b b \<Longrightarrow> Q b' b' \<Longrightarrow>
       convertible (a_App a nu b) (a_App a' nu b')"
  by (rule convertible_binary[where f="\<lambda>a b. a_App a nu b"]) (auto intro: Q_app)

lemma convertible_CPi_body:
  assumes "convertible (a_CPi (Eq a b A r) B) (a_CPi (Eq a' b' A' r') B')"
    "scoped 0 B" "scoped 0 B'"
  shows "convertible (open_tm_wrt_co B g_Triv) (open_tm_wrt_co B' g_Triv)"
  using assms convertible_cpi_inv[OF assms(1)] by (simp add: scoped_co_identity)

lemma convertible_pi_dom:
  "convertible (a_Pi rho A B) (a_Pi rho' A' B') \<Longrightarrow> convertible A A'"
  by (erule convertible_pi_inv) assumption

lemma convertible_eq_casepath_app:
  assumes eq: "DefEq G D (a_App a nu b) (a_App a' nu b') T r"
    and p: "CasePath R (a_App a nu b) F" "CasePath R (a_App a' nu b') F"
    and c: "convertible (a_App a nu b) (a_App a' nu b')"
  shows "convertible a a' \<and> convertible b b'"
proof -
  from DefEq_scoped[OF eq] have sa: "scoped 0 (a_App a nu b)" and sb: "scoped 0 (a_App a' nu b')" by blast+
  show ?thesis by (rule convertible_neutral_app_inv[OF c case_path_neutral[OF p(1) sa] case_path_neutral[OF p(2) sb]])
qed

lemma convertible_eq_casepath_capp:
  assumes eq: "DefEq G D (a_CApp a g_Triv) (a_CApp a' g_Triv) T r"
    and p: "CasePath R (a_CApp a g_Triv) F" "CasePath R (a_CApp a' g_Triv) F"
    and c: "convertible (a_CApp a g_Triv) (a_CApp a' g_Triv)"
  shows "convertible a a'"
proof -
  from DefEq_scoped[OF eq] have sa: "scoped 0 (a_CApp a g_Triv)" and sb: "scoped 0 (a_CApp a' g_Triv)" by blast+
  show ?thesis by (rule convertible_neutral_capp_inv[OF c case_path_neutral[OF p(1) sa] case_path_neutral[OF p(2) sb]])
qed

lemma PropWff_convertible_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_convertible_aux: "Typing G a A \<Longrightarrow> True"
  and Iso_convertible: "Iso G D p q \<Longrightarrow> Good G D \<longrightarrow> compatible_constraints p q"
  and DefEq_convertible: "DefEq G D a b A R \<Longrightarrow> Good G D \<longrightarrow> convertible a b"
  and Ctx_convertible_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_PiCong G D A1 A2 r L B1 B2 rho)
  show ?case
  proof
    assume g: "Good G D"
    have dom: "convertible A1 A2" using E_PiCong.IH(1) g by simp
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       convertible (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fr: "x |\<notin>| L"
      have gx: "Good ((x,Tm A1)#G) D" by (rule Good_term_binder[OF g])
      with spec[OF E_PiCong.IH(2), of x] fr show
         "convertible (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))" by simp
    qed
    from E_PiCong.hyps have q: "Q (a_Pi rho A1 B1) (a_Pi rho A1 B1)" "Q (a_Pi rho A2 B2) (a_Pi rho A2 B2)"
      by (auto dest: Typing_Q)
    show "convertible (a_Pi rho A1 B1) (a_Pi rho A2 B2)"
      by (rule convertible_Pi_parts[OF dom body q])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B r rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  hence "DefEq ((x,Tm A1)#G) D (open_tm_wrt_tm b1 (a_Var_f x))
     (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) r"
    using spec[OF E_AbsCong.IH(1), of x] by simp
  then have s: "scoped 1 b1" "scoped 1 b2" by (auto dest: DefEq_scoped)
  show ?case
  proof
    assume g: "Good G D"
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
        convertible (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fr: "x |\<notin>| L"
      have gx: "Good ((x,Tm A1)#G) D" by (rule Good_term_binder[OF g])
      with spec[OF E_AbsCong.IH(1), of x] fr show
         "convertible (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))" by simp
    qed
    show "convertible (a_UAbs rho b1) (a_UAbs rho b2)" by (rule join_abs_cofinite[OF body s])
  qed
next
  case E_PiFst
  then show ?case by (auto intro: convertible_pi_dom)
next
  case (E_CPiCong G D a1 b1 A1 r a2 b2 A2 L A B r')
  have tsc: "scoped 0 A" "scoped 0 B" using E_CPiCong.hyps by (auto dest: Typing_scoped)
  have q: "Q (a_CPi (Eq a1 b1 A1 r) A) (a_CPi (Eq a1 b1 A1 r) A)"
    "Q (a_CPi (Eq a2 b2 A2 r) B) (a_CPi (Eq a2 b2 A2 r) B)"
    using E_CPiCong.hyps by (auto dest: Typing_Q)
  show ?case
  proof
    assume g: "Good G D"
    have con: "convertible a1 a2" "convertible b1 b2" "convertible A1 A2"
      using E_CPiCong.IH(1) g by auto
    have body: "convertible A B"
      by (rule co_body_convertible[OF _ g tsc, where L=L and p="Eq a1 b1 A1 r"])
         (use E_CPiCong.IH(2) in \<open>simp\<close>)
    show "convertible (a_CPi (Eq a1 b1 A1 r) A) (a_CPi (Eq a2 b2 A2 r) B)"
      using Q_self_cpi[OF q(1)] Q_self_cpi[OF q(2)]
        Q_self_cpi_components[OF q(1)] Q_self_cpi_components[OF q(2)]
      by (auto intro!: convertible_cpi[OF con body])
  qed
next
  case (E_CAbsCong L p G D a b B R)
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  with spec[OF E_CAbsCong.IH(1), of x]
  have "DefEq ((x,Co p)#G) D (open_tm_wrt_co a (g_Var_f x))
       (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) R" by simp
  then have s: "scoped 0 a" "scoped 0 b" by (auto dest: DefEq_scoped)
  show ?case
  proof
    assume g: "Good G D"
    have "convertible a b"
      by (rule co_body_convertible[OF _ g s, where L=L and p=p])
         (use E_CAbsCong.IH(1) in \<open>simp\<close>)
    then show "convertible (a_UCAbs a) (a_UCAbs b)" by (rule convertible_unary) (rule Q_cabs)
  qed
next
  case (E_CPiSnd G D a b A R B a' b' A' R' B' R0)
  from DefEq_scoped[OF E_CPiSnd.hyps(1)] have sc: "scoped 0 B" "scoped 0 B'" by simp_all
  show ?case
  proof
    assume g: "Good G D"
    from E_CPiSnd.IH(1) g
    have "convertible (a_CPi (Eq a b A R) B) (a_CPi (Eq a' b' A' R') B')" by simp
    then show "convertible (open_tm_wrt_co B g_Triv) (open_tm_wrt_co B' g_Triv)"
      by (rule convertible_CPi_body[OF _ sc])
  qed
next
  case E_LeftRel
  then show ?case by (auto dest: convertible_eq_casepath_app)
next
  case E_LeftIrrel
  then show ?case by (auto dest: convertible_eq_casepath_app)
next
  case E_Right
  then show ?case by (auto dest: convertible_eq_casepath_app)
next
  case E_CLeft
  then show ?case by (auto intro: convertible_eq_casepath_capp)
next
  case (E_Sym G D b a A R)
  show ?case
  proof
    assume g: "Good G D"
    from E_Sym.IH g have "convertible b a" by simp
    then show "convertible a b" by (rule convertible_sym)
  qed
next
  case (E_Trans G D a a1 A R b)
  show ?case
  proof
    assume g: "Good G D"
    have "convertible a a1" "convertible a1 b" using E_Trans.IH g by simp_all
    then show "convertible a b" by (rule convertible_trans)
  qed
next
  case (E_Cast G D a b A R a' b' A' R')
  show ?case
  proof
    assume g: "Good G D"
    have eq: "convertible a b" using E_Cast.IH(1) g by simp
    have l: "convertible a a'" and r: "convertible b b'" using E_Cast.IH(2) g by simp_all
    show "convertible a' b'" by (rule convertible_trans[OF convertible_sym[OF l] convertible_trans[OF eq r]])
  qed
qed (auto dest: DefEq_Q DefEq_scoped Typing_Q Typing_scoped
      intro: Good_assumption
        convertible_app convertible_cpi convertible_open_pi
        convertible_unary[where f=a_UCAbs] convertible_unary[where f="\<lambda>a. a_CApp a g_Triv"]
        Q_cabs Q_capp
      dest: convertible_cpi_inv Beta_Q Q_convertible)


subsection \<open>Canonical forms and progress\<close>

datatype head_sort = SortStar | SortPi relflag | SortCPi | SortOther

fun type_head where
  "type_head a_Star = SortStar"
| "type_head (a_Pi rho A B) = SortPi rho"
| "type_head (a_CPi p B) = SortCPi"
| "type_head _ = SortOther"

fun introduced_head where
  "introduced_head a_Star = SortStar"
| "introduced_head (a_Pi rho A B) = SortStar"
| "introduced_head (a_CPi p B) = SortStar"
| "introduced_head (a_UAbs rho a) = SortPi rho"
| "introduced_head (a_UCAbs a) = SortCPi"
| "introduced_head _ = SortOther"

lemma Q_type_head:
  "Q a b \<Longrightarrow> type_head a \<noteq> SortOther \<Longrightarrow> type_head b = type_head a"
  unfolding Q_def by (auto elim: P.cases)

lemma steps_type_head:
  "steps a b \<Longrightarrow> type_head a \<noteq> SortOther \<Longrightarrow> type_head b = type_head a"
  by (induction rule: rtranclp_induct) (auto dest: Q_type_head)

lemma convertible_type_head:
  "convertible a b \<Longrightarrow> type_head a \<noteq> SortOther \<Longrightarrow>
       type_head b \<noteq> SortOther \<Longrightarrow> type_head a = type_head b"
  unfolding convertible_def by (metis steps_type_head)

lemma type_head_witness:
  "type_head A = h \<Longrightarrow> \<exists>T. convertible A T \<and> type_head T = h"
  using convertible_refl by blast

lemma PropWff_head_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_head: "Typing G a A \<Longrightarrow> Good G (ctx_dom G) \<longrightarrow>
    introduced_head a \<noteq> SortOther \<longrightarrow>
    (\<exists>T. convertible A T \<and> type_head T = introduced_head a)"
  and Iso_head_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_head_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_head_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Conv G a A B)
  show ?case
  proof (intro impI)
    assume g: "Good G (ctx_dom G)" and h: "introduced_head a \<noteq> SortOther"
    from E_Conv.IH(1) g h obtain T where t: "convertible A T" "type_head T = introduced_head a"
      by blast
    have c: "convertible A B" using DefEq_convertible[OF E_Conv.hyps(2)] g by blast
    from convertible_trans[OF convertible_sym[OF c] t(1)] t(2)
    show "\<exists>T. convertible B T \<and> type_head T = introduced_head a" by blast
  qed
qed (auto intro: type_head_witness)

lemma value_function_form:
  assumes "Typing G t (a_Pi rho A B)" "Good G (ctx_dom G)" "Value R t"
  shows "(\<exists>b. t = a_UAbs rho b) \<or> (\<exists>F. CasePath R t F)"
proof -
  have sc: "scoped 0 t" using Typing_scoped[OF assms(1)] by blast
  have ch: "introduced_head t \<noteq> SortOther \<Longrightarrow> introduced_head t = SortPi rho"
  proof -
    assume h: "introduced_head t \<noteq> SortOther"
    from Typing_head[OF assms(1)] assms(2) h obtain B' where c: "convertible (a_Pi rho A B) B'"
      and e: "type_head B' = introduced_head t" by blast
    have "type_head (a_Pi rho A B) \<noteq> SortOther" by simp
    moreover have "type_head B' \<noteq> SortOther" using h e by simp
    ultimately show ?thesis using convertible_type_head[OF c] e by simp
  qed
  from assms(3) show ?thesis using sc ch by cases auto
qed

lemma value_co_function_form:
  assumes "Typing G t (a_CPi p B)" "Good G (ctx_dom G)" "Value R t"
  shows "(\<exists>b. t = a_UCAbs b) \<or> (\<exists>F. CasePath R t F)"
proof -
  have sc: "scoped 0 t" using Typing_scoped[OF assms(1)] by blast
  have ch: "introduced_head t \<noteq> SortOther \<Longrightarrow> introduced_head t = SortCPi"
  proof -
    assume h: "introduced_head t \<noteq> SortOther"
    from Typing_head[OF assms(1)] assms(2) h obtain B' where c: "convertible (a_CPi p B) B'"
      and e: "type_head B' = introduced_head t" by blast
    have "type_head (a_CPi p B) \<noteq> SortOther" by simp
    moreover have "type_head B' \<noteq> SortOther" using h e by simp
    ultimately show ?thesis using convertible_type_head[OF c] e by simp
  qed
  from assms(3) show ?thesis using sc ch by cases auto
qed

lemma stable_spine_extend:
  "clear_spine s \<Longrightarrow> \<not> clear_spine (f # s) \<Longrightarrow> f # s = fix_flags"
  unfolding clear_spine_def
  by (metis Cons_eq_append_conv)

lemma progress_path_app:
  assumes path: "CasePath R a F" and s: "scoped 0 a" "scoped 0 b"
  shows "Value R (a_App a nu b) \<or>
     (\<exists>a'. reduction_in_one (a_App a nu b) a' R)"
proof -
  from case_path_spine[OF path s(1)] obtain sp where sp: "spine a = Some sp"
    and cl: "clear_spine sp" by blast
  then have sp': "spine (a_App a nu b) = Some (Some nu # sp)" by simp
  show ?thesis
  proof (cases "clear_spine (Some nu # sp)")
    case True
    then have "CasePath R (a_App a nu b) Fix"
      by (intro spine_case_path[OF _ sp' True]) (simp add: s)
    then show ?thesis by (auto intro: Value.Value_Path)
  next
    case False
    from stable_spine_extend[OF cl False] sp' have "spine (a_App a nu b) = Some fix_flags" by simp
    from spine_redex[OF this] obtain t u where e: "a_App a nu b = fix_redex t u" by blast
    have "scoped 0 (a_App a nu b)" using s by simp
    then have lc: "lc_tm t" "lc_tm u" unfolding e by (auto intro: scoped_lc)
    from beta_fix[OF lc, of R] show ?thesis unfolding e
      by (auto intro: Beta_reduction_in_one_reduction.E_Prim)
  qed
qed

lemma progress_path_capp:
  assumes p: "CasePath R a F" and s: "scoped 0 a"
  shows "Value R (a_CApp a g_Triv)"
proof -
  from case_path_spine[OF p s] obtain sp where sp: "spine a = Some sp" "clear_spine sp" by blast
  have "clear_spine (None # sp)" using stable_spine_extend[OF sp(2), of None] by auto
  then have "CasePath R (a_CApp a g_Triv) Fix"
    by (rule spine_case_path[where s="None # sp", rotated 2]) (simp_all add: sp s)
  then show ?thesis by (rule Value.Value_Path)
qed

lemma scoped_beta_target:
  assumes "Beta a b R" "scoped 0 a"
  shows "scoped 0 b"
  using assms(1)
proof (cases rule: beta_cases)
  case (Term h rho u)
  then show ?thesis using assms(2) by (auto intro: scoped_tm_open)
next
  case (Coer h)
  then show ?thesis using assms(2) by (auto simp: scoped_co_identity)
next
  case Fix
  then show ?thesis using assms(2) by simp
next
  case Pat
  then show ?thesis using assms(2) by simp
qed

lemma close_tm_identity:
  "scoped n a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> close_tm k x a = a"
  by (induction n a arbitrary: k rule: scoped.induct) auto

lemma irrelevant_open_identity:
  assumes sc: "scoped 1 a" and fr: "x |\<notin>| fv_tm_tm_tm a"
    and nh: "RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))"
  shows "open_tm_wrt_tm a (a_Var_f x) = a \<and> scoped 0 a"
proof -
  from nh have fr': "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm a (a_Var_f x))"
    by (cases rule: RhoCheck.cases) auto
  have so: "scoped 0 (open_tm_wrt_tm a (a_Var_f x))" using sc by simp
  from close_tm_identity[OF so fr', of 0] close_tm_open[where k=0, of a x] sc fr so
  show ?thesis by simp
qed

lemma irrelevant_term_binder:
  assumes "irrelevant G (ctx_dom G) a" "x |\<notin>| fv_tm_tm_tm a"
  shows "irrelevant ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) a"
  unfolding irrelevant_def
proof
  show "\<forall>y B. binds y (Tm B) ((x,Tm A)#G) \<longrightarrow> y |\<notin>| fv_tm_tm_tm a"
    using assms unfolding irrelevant_def by auto
  have "Good G (ctx_dom G)" using assms(1) unfolding irrelevant_def by blast
  then show "Good ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G))" by (rule Good_term_full)
qed

lemma irrelevant_app_head:
  "irrelevant G D (a_App a nu b) \<Longrightarrow> irrelevant G D a"
  unfolding irrelevant_def by auto

lemma irrelevant_capp_head:
  "irrelevant G D (a_CApp a g_Triv) \<Longrightarrow> irrelevant G D a"
  unfolding irrelevant_def by auto

lemma role_path_not_lambda: "\<not> RolePath (a_UAbs rho a) Rs"
  by (auto elim: RolePath.cases)

abbreviation ready where
  "ready R a \<equiv> Value R a \<or> (\<exists>b. reduction_in_one a b R)"

lemma ready_app:
  assumes w: "ready R f" and sc: "scoped 0 f" "scoped 0 b"
    and form: "Value R f \<Longrightarrow> (\<exists>F. CasePath R f F) \<or>
                     (\<exists>rho h. nu = Rho rho \<and> f = a_UAbs rho h)"
  shows "ready R (a_App f nu b)"
  using w progress_path_app[OF _ sc] scoped_lc[OF sc(2)] form
  by (blast intro: Beta_reduction_in_one_reduction.E_AppLeft
                   Beta_reduction_in_one_reduction.E_Prim Beta_reduction_in_one_reduction.Beta_AppAbs)

lemma ready_capp:
  assumes w: "ready R f" and sc: "scoped 0 f"
    and form: "Value R f \<Longrightarrow> (\<exists>F. CasePath R f F) \<or> (\<exists>h. f = a_UCAbs h)"
  shows "ready R (a_CApp f g_Triv)"
  using w progress_path_capp[OF _ sc] scoped_lc[OF sc] form
  by (blast intro: Beta_reduction_in_one_reduction.E_CAppLeft
                   Beta_reduction_in_one_reduction.E_Prim Beta_reduction_in_one_reduction.Beta_CAppCAbs)

lemma PropWff_progress_aux: "PropWff G p \<Longrightarrow> True"
  and Typing_progress:
    "Typing G a A \<Longrightarrow> (\<forall>R. irrelevant G (ctx_dom G) a \<longrightarrow> ready R a)"
  and Iso_progress_aux: "Iso G D p q \<Longrightarrow> True"
  and DefEq_progress_aux: "DefEq G D a b A R \<Longrightarrow> True"
  and Ctx_progress_aux: "Ctx G \<Longrightarrow> True"
proof (induction rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Abs L A G a B rho)
  obtain x where f: "x |\<notin>| (L |\<union>| fv_tm_tm_tm a)" using fresh_nat by blast
  have xl: "x |\<notin>| L" and xa: "x |\<notin>| fv_tm_tm_tm a" using f by auto
  from spec[OF E_Abs.IH(1), of x] xl have
    ty: "Typing ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and ih: "\<forall>R. irrelevant ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) (open_tm_wrt_tm a (a_Var_f x))
       \<longrightarrow> ready R (open_tm_wrt_tm a (a_Var_f x))" by simp_all
  have s: "scoped 1 a" using Typing_scoped[OF ty] by simp
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_UAbs rho a)"
    show "ready R (a_UAbs rho a)"
    proof (cases rho)
      case Rel
      then show ?thesis using s by (auto intro!: Value.Value_UAbsRel scoped_lc)
    next
      case Irrel
      have ck: "RhoCheck Irrel x (open_tm_wrt_tm a (a_Var_f x))"
        using E_Abs.hyps Irrel xl by blast
      from irrelevant_open_identity[OF s xa ck] have op: "open_tm_wrt_tm a (a_Var_f x) = a"
        and sa: "scoped 0 a" by blast+
      have "irrelevant G (ctx_dom G) a" using irr by (simp add: irrelevant_def)
      from irrelevant_term_binder[OF this xa] ih op have "ready R a" by simp
      then show ?thesis
      proof
        assume v: "Value R a"
        have "Value R (a_UAbs Irrel a)"
          by (intro Value.Value_UAbsIrrel[where L="{||}"])
             (simp add: scoped_tm_identity[OF sa] v)
        then show ?thesis by (simp add: Irrel)
      next
        assume "\<exists>b. reduction_in_one a b R"
        then obtain b where red: "reduction_in_one a b R" by blast
        have sb: "scoped 0 b" by (rule scoped_reduction_target[OF red sa])
        have "reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel b) R"
          by (intro Beta_reduction_in_one_reduction.E_AbsTerm[where L="{||}"])
             (simp add: scoped_tm_identity[OF sa] scoped_tm_identity[OF sb] red)
        then show ?thesis unfolding Irrel by blast
      qed
    qed
  qed
next
  case (E_App G f A B b)
  have sf: "scoped 0 f" and sb: "scoped 0 b"
    using E_App.hyps by (auto dest: Typing_scoped)
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_App f (Rho Rel) b)"
    have g: "Good G (ctx_dom G)" using irr unfolding irrelevant_def by blast
    have q: "ready R f" using spec[OF E_App.IH(1), of R] irrelevant_app_head[OF irr] by simp
    show "ready R (a_App f (Rho Rel) b)"
      by (rule ready_app[OF q sf sb]) (use value_function_form[OF E_App.hyps(1) g] in \<open>fastforce\<close>)
  qed
next
  case (E_TApp G f A B b r Rs)
  have sf: "scoped 0 f" and sb: "scoped 0 b"
    using E_TApp.hyps by (auto dest: Typing_scoped)
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_App f (Role r) b)"
    have g: "Good G (ctx_dom G)" using irr unfolding irrelevant_def by blast
    have q: "ready R f" using spec[OF E_TApp.IH(1), of R] irrelevant_app_head[OF irr] by simp
    show "ready R (a_App f (Role r) b)"
    proof (rule ready_app[OF q sf sb])
      assume v: "Value R f"
      from value_function_form[OF E_TApp.hyps(1) g v] E_TApp.hyps(3)
      have "\<exists>F. CasePath R f F" by (metis role_path_not_lambda)
      then show "(\<exists>F. CasePath R f F) \<or> (\<exists>rho h. Role r = Rho rho \<and> f = a_UAbs rho h)" by blast
    qed
  qed
next
  case (E_IApp G f A B b)
  have sf: "scoped 0 f" using E_IApp.hyps by (auto dest: Typing_scoped)
  have sb: "scoped 0 a_Bullet" by simp
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_App f (Rho Irrel) a_Bullet)"
    have g: "Good G (ctx_dom G)" using irr unfolding irrelevant_def by blast
    have q: "ready R f" using spec[OF E_IApp.IH(1), of R] irrelevant_app_head[OF irr] by simp
    show "ready R (a_App f (Rho Irrel) a_Bullet)"
      by (rule ready_app[OF q sf sb]) (use value_function_form[OF E_IApp.hyps(1) g] in \<open>fastforce\<close>)
  qed
next
  case (E_CApp G f a b A r B)
  have sf: "scoped 0 f" using E_CApp.hyps by (auto dest: Typing_scoped)
  show ?case
  proof (intro allI impI)
    fix R assume irr: "irrelevant G (ctx_dom G) (a_CApp f g_Triv)"
    have g: "Good G (ctx_dom G)" using irr unfolding irrelevant_def by blast
    have q: "ready R f" using spec[OF E_CApp.IH(1), of R] irrelevant_capp_head[OF irr] by simp
    show "ready R (a_CApp f g_Triv)"
      by (rule ready_capp[OF q sf]) (use value_co_function_form[OF E_CApp.hyps(1) g] in \<open>blast\<close>)
  qed
next
  case E_Fam
  then show ?case by (auto simp: toplevel_def clear_spine_def
     intro!: Value.Value_Path[OF spine_case_path[where s="[]"]])
next
  case (E_Pi L A G B rho)
  obtain x where fr: "x |\<notin>| L" using fresh_nat by blast
  from spec[OF E_Pi.IH(1), of x] fr have ty:
    "Typing ((x,Tm A)#G) (open_tm_wrt_tm B (a_Var_f x)) a_Star" by simp
  have b: "scoped 1 B" using Typing_scoped[OF ty] by simp
  have a: "scoped 0 A" using E_Pi.hyps by (auto dest: Typing_scoped)
  have sc: "scoped 0 (a_Pi rho A B)" using a b by simp
  show ?case using Value.Value_Pi[OF scoped_lc[OF a] scoped_lc[OF sc]] by blast
next
  case (E_CPi L p G B)
  obtain c where fr: "c |\<notin>| L" using fresh_nat by blast
  from spec[OF E_CPi.IH(1), of c] fr have ty:
    "Typing ((c,Co p)#G) (open_tm_wrt_co B (g_Var_f c)) a_Star" by simp
  have b: "scoped 0 B" using Typing_scoped[OF ty] by simp
  have a: "scoped_constraint p" using E_CPi.hyps by (auto dest: PropWff_scoped)
  have lp: "lc_constraint p" using a by (cases p) (auto intro!: lc_Eq scoped_lc)
  have sc: "scoped 0 (a_CPi p B)" using a b by simp
  show ?case using Value.Value_CPi[OF lp scoped_lc[OF sc]] by blast
next
  case (E_CAbs L p G a B)
  obtain c where fr: "c |\<notin>| L" using fresh_nat by blast
  from spec[OF E_CAbs.IH(1), of c] fr have ty:
    "Typing ((c,Co p)#G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))" by simp
  have sa: "scoped 0 (a_UCAbs a)" using Typing_scoped[OF ty] by simp
  show ?case by (auto intro: Value.Value_UCAbs[OF scoped_lc[OF sa]])

qed (auto simp: irrelevant_def toplevel_def dest: Typing_scoped PropWff_scoped cofinite_has
    intro: Value.Value_Star Value.Value_Pi Value.Value_CPi Value.Value_UCAbs
      scoped_lc lc_Eq elim!: scoped_CPiE)

theorem progress:
 "Typing G a A \<Longrightarrow> irrelevant G (ctx_dom G) a \<Longrightarrow> Value R a \<or> (\<exists>a'. reduction_in_one a a' R)"
proof -
  assume t: "Typing G a A" and i: "irrelevant G (ctx_dom G) a"
  from spec[OF Typing_progress[OF t], of R] i
  show "Value R a \<or> (\<exists>a'. reduction_in_one a a' R)" by simp
qed

end