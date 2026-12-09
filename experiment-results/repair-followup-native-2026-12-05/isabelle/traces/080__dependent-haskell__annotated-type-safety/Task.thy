theory Task
  imports Main "HOL-Library.FSet"
begin

datatype relflag =
  Rel
| Irrel

datatype tm =
  a_Star
| a_Var_b nat
| a_Var_f nat
| a_Abs relflag tm tm
| a_UAbs relflag tm
| a_App tm relflag tm
| a_Fam nat
| a_Const nat
| a_Pi relflag tm tm
| a_Conv tm co
| a_CPi f_constraint tm
| a_CAbs f_constraint tm
| a_UCAbs tm
| a_CApp tm co
| a_Bullet
| a_DataCon nat
| a_Case tm brs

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
| g_PiCong relflag co co
| g_AbsCong relflag co co
| g_AppCong co relflag co
| g_PiFst co
| g_CPiFst co
| g_IsoSnd co
| g_PiSnd co co
| g_CPiCong co co
| g_CAbsCong co co co
| g_CAppCong co co co
| g_CPiSnd co co co
| g_Cast co co
| g_EqCong co tm co
| g_IsoConv f_constraint f_constraint co
| g_Eta tm
| g_Left co co
| g_Right co co

and f_constraint =
  Eq tm tm tm

datatype f_sort =
  Tm tm
| Co f_constraint

datatype sig_sort =
  Cs tm
| Ax tm tm


type_synonym f_ctx = "(nat \<times> f_sort) list"
type_synonym available_props = "nat fset"
type_synonym f_sig = "(nat \<times> sig_sort) list"

abbreviation binds where "binds x v g \<equiv> (x,v) \<in> set g"
abbreviation ctx_dom where "ctx_dom g \<equiv> fset_of_list (map fst g)"

fun open_brs_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> brs \<Rightarrow> brs" and open_tm_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm" and open_constraint_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> f_constraint \<Rightarrow> f_constraint" and open_co_wrt_tm_rec :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> co" where
  "open_brs_wrt_tm_rec k a5 (br_None) = (br_None)"
| "open_brs_wrt_tm_rec k a5 (br_One K a brs5) = (br_One K (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5))"
| "open_tm_wrt_tm_rec k a5 (a_Star) = (a_Star)"
| "open_tm_wrt_tm_rec k a5 (a_Var_b idx) = (if idx < k then a_Var_b idx else if idx = k then a5 else a_Var_b (idx - 1))"
| "open_tm_wrt_tm_rec k a5 (a_Var_f x) = (a_Var_f x)"
| "open_tm_wrt_tm_rec k a5 (a_Abs rho A b) = (a_Abs rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Suc k) a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_UAbs rho b) = (a_UAbs rho (open_tm_wrt_tm_rec (Suc k) a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_App a rho b) = (a_App (open_tm_wrt_tm_rec k a5 a) rho (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_Fam F) = (a_Fam F)"
| "open_tm_wrt_tm_rec k a5 (a_Const T) = (a_Const T)"
| "open_tm_wrt_tm_rec k a5 (a_Pi rho A B) = (a_Pi rho (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Suc k) a5 B))"
| "open_tm_wrt_tm_rec k a5 (a_Conv a g) = (a_Conv (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g))"
| "open_tm_wrt_tm_rec k a5 (a_CPi phi B) = (a_CPi (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 B))"
| "open_tm_wrt_tm_rec k a5 (a_CAbs phi b) = (a_CAbs (open_constraint_wrt_tm_rec k a5 phi) (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_UCAbs b) = (a_UCAbs (open_tm_wrt_tm_rec k a5 b))"
| "open_tm_wrt_tm_rec k a5 (a_CApp a g) = (a_CApp (open_tm_wrt_tm_rec k a5 a) (open_co_wrt_tm_rec k a5 g))"
| "open_tm_wrt_tm_rec k a5 (a_Bullet) = (a_Bullet)"
| "open_tm_wrt_tm_rec k a5 (a_DataCon K) = (a_DataCon K)"
| "open_tm_wrt_tm_rec k a5 (a_Case a brs5) = (a_Case (open_tm_wrt_tm_rec k a5 a) (open_brs_wrt_tm_rec k a5 brs5))"
| "open_constraint_wrt_tm_rec k a5 (Eq a b A) = (Eq (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_tm_wrt_tm_rec k a5 A))"
| "open_co_wrt_tm_rec k a5 (g_Triv) = (g_Triv)"
| "open_co_wrt_tm_rec k a5 (g_Var_b idx) = (g_Var_b idx)"
| "open_co_wrt_tm_rec k a5 (g_Var_f c) = (g_Var_f c)"
| "open_co_wrt_tm_rec k a5 (g_Beta a b) = (g_Beta (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b))"
| "open_co_wrt_tm_rec k a5 (g_Refl a) = (g_Refl (open_tm_wrt_tm_rec k a5 a))"
| "open_co_wrt_tm_rec k a5 (g_Refl2 a b g) = (g_Refl2 (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Sym g) = (g_Sym (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Trans g1 g2) = (g_Trans (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_PiCong rho g1 g2) = (g_PiCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Suc k) a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_AbsCong rho g1 g2) = (g_AbsCong rho (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec (Suc k) a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_AppCong g1 rho g2) = (g_AppCong (open_co_wrt_tm_rec k a5 g1) rho (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_PiFst g) = (g_PiFst (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_CPiFst g) = (g_CPiFst (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_IsoSnd g) = (g_IsoSnd (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_PiSnd g1 g2) = (g_PiSnd (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_CPiCong g1 g3) = (g_CPiCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3))"
| "open_co_wrt_tm_rec k a5 (g_CAbsCong g1 g3 g4) = (g_CAbsCong (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g3) (open_co_wrt_tm_rec k a5 g4))"
| "open_co_wrt_tm_rec k a5 (g_CAppCong g g1 g2) = (g_CAppCong (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_CPiSnd g g1 g2) = (g_CPiSnd (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_Cast g1 g2) = (g_Cast (open_co_wrt_tm_rec k a5 g1) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_EqCong g1 A g2) = (g_EqCong (open_co_wrt_tm_rec k a5 g1) (open_tm_wrt_tm_rec k a5 A) (open_co_wrt_tm_rec k a5 g2))"
| "open_co_wrt_tm_rec k a5 (g_IsoConv phi1 phi2 g) = (g_IsoConv (open_constraint_wrt_tm_rec k a5 phi1) (open_constraint_wrt_tm_rec k a5 phi2) (open_co_wrt_tm_rec k a5 g))"
| "open_co_wrt_tm_rec k a5 (g_Eta a) = (g_Eta (open_tm_wrt_tm_rec k a5 a))"
| "open_co_wrt_tm_rec k a5 (g_Left g g') = (g_Left (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g'))"
| "open_co_wrt_tm_rec k a5 (g_Right g g') = (g_Right (open_co_wrt_tm_rec k a5 g) (open_co_wrt_tm_rec k a5 g'))"

fun open_brs_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> brs \<Rightarrow> brs" and open_tm_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm" and open_constraint_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> f_constraint \<Rightarrow> f_constraint" and open_co_wrt_co_rec :: "nat \<Rightarrow> co \<Rightarrow> co \<Rightarrow> co" where
  "open_brs_wrt_co_rec k g5 (br_None) = (br_None)"
| "open_brs_wrt_co_rec k g5 (br_One K a brs5) = (br_One K (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5))"
| "open_tm_wrt_co_rec k g5 (a_Star) = (a_Star)"
| "open_tm_wrt_co_rec k g5 (a_Var_b idx) = (a_Var_b idx)"
| "open_tm_wrt_co_rec k g5 (a_Var_f x) = (a_Var_f x)"
| "open_tm_wrt_co_rec k g5 (a_Abs rho A b) = (a_Abs rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_UAbs rho b) = (a_UAbs rho (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_App a rho b) = (a_App (open_tm_wrt_co_rec k g5 a) rho (open_tm_wrt_co_rec k g5 b))"
| "open_tm_wrt_co_rec k g5 (a_Fam F) = (a_Fam F)"
| "open_tm_wrt_co_rec k g5 (a_Const T) = (a_Const T)"
| "open_tm_wrt_co_rec k g5 (a_Pi rho A B) = (a_Pi rho (open_tm_wrt_co_rec k g5 A) (open_tm_wrt_co_rec k g5 B))"
| "open_tm_wrt_co_rec k g5 (a_Conv a g) = (a_Conv (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g))"
| "open_tm_wrt_co_rec k g5 (a_CPi phi B) = (a_CPi (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Suc k) g5 B))"
| "open_tm_wrt_co_rec k g5 (a_CAbs phi b) = (a_CAbs (open_constraint_wrt_co_rec k g5 phi) (open_tm_wrt_co_rec (Suc k) g5 b))"
| "open_tm_wrt_co_rec k g5 (a_UCAbs b) = (a_UCAbs (open_tm_wrt_co_rec (Suc k) g5 b))"
| "open_tm_wrt_co_rec k g5 (a_CApp a g) = (a_CApp (open_tm_wrt_co_rec k g5 a) (open_co_wrt_co_rec k g5 g))"
| "open_tm_wrt_co_rec k g5 (a_Bullet) = (a_Bullet)"
| "open_tm_wrt_co_rec k g5 (a_DataCon K) = (a_DataCon K)"
| "open_tm_wrt_co_rec k g5 (a_Case a brs5) = (a_Case (open_tm_wrt_co_rec k g5 a) (open_brs_wrt_co_rec k g5 brs5))"
| "open_constraint_wrt_co_rec k g5 (Eq a b A) = (Eq (open_tm_wrt_co_rec k g5 a) (open_tm_wrt_co_rec k g5 b) (open_tm_wrt_co_rec k g5 A))"
| "open_co_wrt_co_rec k g_5 (g_Triv) = (g_Triv)"
| "open_co_wrt_co_rec k g_5 (g_Var_b idx) = (if idx < k then g_Var_b idx else if idx = k then g_5 else g_Var_b (idx - 1))"
| "open_co_wrt_co_rec k g_5 (g_Var_f c) = (g_Var_f c)"
| "open_co_wrt_co_rec k g_5 (g_Beta a b) = (g_Beta (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b))"
| "open_co_wrt_co_rec k g_5 (g_Refl a) = (g_Refl (open_tm_wrt_co_rec k g_5 a))"
| "open_co_wrt_co_rec k g_5 (g_Refl2 a b g) = (g_Refl2 (open_tm_wrt_co_rec k g_5 a) (open_tm_wrt_co_rec k g_5 b) (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Sym g) = (g_Sym (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Trans g1 g2) = (g_Trans (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_PiCong rho g1 g2) = (g_PiCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_AbsCong rho g1 g2) = (g_AbsCong rho (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_AppCong g1 rho g2) = (g_AppCong (open_co_wrt_co_rec k g_5 g1) rho (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_PiFst g) = (g_PiFst (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_CPiFst g) = (g_CPiFst (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_IsoSnd g) = (g_IsoSnd (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_PiSnd g1 g2) = (g_PiSnd (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_CPiCong g1 g3) = (g_CPiCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Suc k) g_5 g3))"
| "open_co_wrt_co_rec k g_5 (g_CAbsCong g1 g3 g4) = (g_CAbsCong (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec (Suc k) g_5 g3) (open_co_wrt_co_rec k g_5 g4))"
| "open_co_wrt_co_rec k g_5 (g_CAppCong g g1 g2) = (g_CAppCong (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_CPiSnd g g1 g2) = (g_CPiSnd (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_Cast g1 g2) = (g_Cast (open_co_wrt_co_rec k g_5 g1) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_EqCong g1 A g2) = (g_EqCong (open_co_wrt_co_rec k g_5 g1) (open_tm_wrt_co_rec k g_5 A) (open_co_wrt_co_rec k g_5 g2))"
| "open_co_wrt_co_rec k g_5 (g_IsoConv phi1 phi2 g) = (g_IsoConv (open_constraint_wrt_co_rec k g_5 phi1) (open_constraint_wrt_co_rec k g_5 phi2) (open_co_wrt_co_rec k g_5 g))"
| "open_co_wrt_co_rec k g_5 (g_Eta a) = (g_Eta (open_tm_wrt_co_rec k g_5 a))"
| "open_co_wrt_co_rec k g_5 (g_Left g g') = (g_Left (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g'))"
| "open_co_wrt_co_rec k g_5 (g_Right g g') = (g_Right (open_co_wrt_co_rec k g_5 g) (open_co_wrt_co_rec k g_5 g'))"
abbreviation open_tm_wrt_co where "open_tm_wrt_co g5 a5 \<equiv> open_tm_wrt_co_rec 0 a5 g5"
abbreviation open_co_wrt_tm where "open_co_wrt_tm a5 g_5 \<equiv> open_co_wrt_tm_rec 0 g_5 a5"
abbreviation open_tm_wrt_tm where "open_tm_wrt_tm a5 a_6 \<equiv> open_tm_wrt_tm_rec 0 a_6 a5"
abbreviation open_co_wrt_co where "open_co_wrt_co g_5 g__6 \<equiv> open_co_wrt_co_rec 0 g__6 g_5"

fun fv_tm_tm_co :: "co \<Rightarrow> nat fset" and fv_tm_tm_brs :: "brs \<Rightarrow> nat fset" and fv_tm_tm_tm :: "tm \<Rightarrow> nat fset" and fv_tm_tm_constraint :: "f_constraint \<Rightarrow> nat fset" where
  "fv_tm_tm_co (g_Triv) = ({||})"
| "fv_tm_tm_co (g_Var_b idx) = ({||})"
| "fv_tm_tm_co (g_Var_f c) = ({||})"
| "fv_tm_tm_co (g_Beta a b) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_co (g_Refl a) = ((fv_tm_tm_tm a))"
| "fv_tm_tm_co (g_Refl2 a b g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_co (g_Sym g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_Trans g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_PiCong rho g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_AbsCong rho g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_AppCong g1 rho g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_PiFst g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_CPiFst g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_IsoSnd g) = ((fv_tm_tm_co g))"
| "fv_tm_tm_co (g_PiSnd g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_CPiCong g1 g3) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g3))"
| "fv_tm_tm_co (g_CAbsCong g1 g3 g4) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g3) |\<union>| (fv_tm_tm_co g4))"
| "fv_tm_tm_co (g_CAppCong g g1 g2) = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_CPiSnd g g1 g2) = ((fv_tm_tm_co g) |\<union>| (fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
| "fv_tm_tm_co (g_Cast g1 g2) = ((fv_tm_tm_co g1) |\<union>| (fv_tm_tm_co g2))"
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
| "fv_tm_tm_tm (a_App a rho b) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_Fam F) = ({||})"
| "fv_tm_tm_tm (a_Const T) = ({||})"
| "fv_tm_tm_tm (a_Pi rho A B) = ((fv_tm_tm_tm A) |\<union>| (fv_tm_tm_tm B))"
| "fv_tm_tm_tm (a_Conv a g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_tm (a_CPi phi B) = ((fv_tm_tm_constraint phi) |\<union>| (fv_tm_tm_tm B))"
| "fv_tm_tm_tm (a_CAbs phi b) = ((fv_tm_tm_constraint phi) |\<union>| (fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_UCAbs b) = ((fv_tm_tm_tm b))"
| "fv_tm_tm_tm (a_CApp a g) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_co g))"
| "fv_tm_tm_tm (a_Bullet) = ({||})"
| "fv_tm_tm_tm (a_DataCon K) = ({||})"
| "fv_tm_tm_tm (a_Case a brs5) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_brs brs5))"
| "fv_tm_tm_constraint (Eq a b A) = ((fv_tm_tm_tm a) |\<union>| (fv_tm_tm_tm b) |\<union>| (fv_tm_tm_tm A))"

fun erase_tm :: "tm \<Rightarrow> tm" and erase_brs :: "brs \<Rightarrow> brs" and erase_constraint :: "f_constraint \<Rightarrow> f_constraint" where
  "erase_tm (a_Star) = (a_Star)"
| "erase_tm (a_Var_b n) = (a_Var_b n)"
| "erase_tm (a_Var_f x) = (a_Var_f x)"
| "erase_tm (a_Abs rho A b) = (a_UAbs rho (erase_tm b))"
| "erase_tm (a_UAbs rho b) = (a_UAbs rho (erase_tm b))"
| "erase_tm (a_App a Rel b) = (a_App (erase_tm a) Rel (erase_tm b))"
| "erase_tm (a_App a Irrel b) = (a_App (erase_tm a) Irrel a_Bullet)"
| "erase_tm (a_Const T) = (a_Const T)"
| "erase_tm (a_Fam F) = (a_Fam F)"
| "erase_tm (a_Pi rho A B) = (a_Pi rho (erase_tm A) (erase_tm B))"
| "erase_tm (a_Conv a _) = (erase_tm a)"
| "erase_tm (a_CPi phi B) = (a_CPi (erase_constraint phi) (erase_tm B))"
| "erase_tm (a_CAbs phi b) = (a_UCAbs (erase_tm b))"
| "erase_tm (a_UCAbs b) = (a_UCAbs (erase_tm b))"
| "erase_tm (a_CApp a g) = (a_CApp (erase_tm a) g_Triv)"
| "erase_tm (a_DataCon K) = (a_Star)"
| "erase_tm (a_Case a brs) = (a_Star)"
| "erase_tm (a_Bullet) = (a_Bullet)"
| "erase_brs (br_None) = (br_None)"
| "erase_brs (br_One k a y) = (br_One k (erase_tm a) (erase_brs y))"
| "erase_constraint (Eq A B A1) = (Eq (erase_tm A) (erase_tm B) (erase_tm A1))"

fun erase_sort where "erase_sort (Tm a) = Tm (erase_tm a)" | "erase_sort (Co c) = Co (erase_constraint c)"

fun erase_csort where "erase_csort (Cs a) = Cs (erase_tm a)" | "erase_csort (Ax a A) = Ax (erase_tm a) (erase_tm A)"
definition erase_context where "erase_context G = map (map_prod id erase_sort) G"
definition erase_sig where "erase_sig S = map (map_prod id erase_csort) S"

definition Fix :: nat where "Fix = 0"
definition FixDef :: tm where "FixDef = (a_Abs Irrel a_Star (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0)))))"
definition FixTy :: tm where "FixTy = a_Pi Irrel a_Star (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))"
definition an_toplevel :: f_sig where "an_toplevel = [(Fix, Ax FixDef FixTy)]"
definition toplevel :: f_sig where "toplevel = erase_sig an_toplevel"

inductive lc_constraint :: "f_constraint \<Rightarrow> bool" and lc_co :: "co \<Rightarrow> bool" and lc_brs :: "brs \<Rightarrow> bool" and lc_tm :: "tm \<Rightarrow> bool" where
  lc_Eq: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_tm A) \<Longrightarrow> lc_constraint (Eq a b A)"
| lc_g_Triv: "lc_co g_Triv"
| lc_g_Var_f: "lc_co (g_Var_f c)"
| lc_g_Beta: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> lc_co (g_Beta a b)"
| lc_g_Refl: "(lc_tm a) \<Longrightarrow> lc_co (g_Refl a)"
| lc_g_Refl2: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_co (g_Refl2 a b g)"
| lc_g_Sym: "(lc_co g) \<Longrightarrow> lc_co (g_Sym g)"
| lc_g_Trans: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_Trans g1 g2)"
| lc_g_PiCong: "(lc_co g1) \<Longrightarrow> (\<forall>x. (lc_co (open_co_wrt_tm g2 (a_Var_f x)))) \<Longrightarrow> lc_co (g_PiCong rho g1 g2)"
| lc_g_AbsCong: "(lc_co g1) \<Longrightarrow> (\<forall>x. (lc_co (open_co_wrt_tm g2 (a_Var_f x)))) \<Longrightarrow> lc_co (g_AbsCong rho g1 g2)"
| lc_g_AppCong: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_AppCong g1 rho g2)"
| lc_g_PiFst: "(lc_co g) \<Longrightarrow> lc_co (g_PiFst g)"
| lc_g_CPiFst: "(lc_co g) \<Longrightarrow> lc_co (g_CPiFst g)"
| lc_g_IsoSnd: "(lc_co g) \<Longrightarrow> lc_co (g_IsoSnd g)"
| lc_g_PiSnd: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_PiSnd g1 g2)"
| lc_g_CPiCong: "(lc_co g1) \<Longrightarrow> (\<forall>c. (lc_co (open_co_wrt_co g3 (g_Var_f c)))) \<Longrightarrow> lc_co (g_CPiCong g1 g3)"
| lc_g_CAbsCong: "(lc_co g1) \<Longrightarrow> (\<forall>c. (lc_co (open_co_wrt_co g3 (g_Var_f c)))) \<Longrightarrow> (lc_co g4) \<Longrightarrow> lc_co (g_CAbsCong g1 g3 g4)"
| lc_g_CAppCong: "(lc_co g) \<Longrightarrow> (lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_CAppCong g g1 g2)"
| lc_g_CPiSnd: "(lc_co g) \<Longrightarrow> (lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_CPiSnd g g1 g2)"
| lc_g_Cast: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> lc_co (g_Cast g1 g2)"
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
| lc_a_App: "(lc_tm a) \<Longrightarrow> (lc_tm b) \<Longrightarrow> lc_tm (a_App a rho b)"
| lc_a_Fam: "lc_tm (a_Fam F)"
| lc_a_Const: "lc_tm (a_Const T)"
| lc_a_Pi: "(lc_tm A) \<Longrightarrow> (\<forall>x. (lc_tm (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> lc_tm (a_Pi rho A B)"
| lc_a_Conv: "(lc_tm a) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_tm (a_Conv a g)"
| lc_a_CPi: "(lc_constraint phi) \<Longrightarrow> (\<forall>c. (lc_tm (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> lc_tm (a_CPi phi B)"
| lc_a_CAbs: "(lc_constraint phi) \<Longrightarrow> (\<forall>c. (lc_tm (open_tm_wrt_co b (g_Var_f c)))) \<Longrightarrow> lc_tm (a_CAbs phi b)"
| lc_a_UCAbs: "(\<forall>c. (lc_tm (open_tm_wrt_co b (g_Var_f c)))) \<Longrightarrow> lc_tm (a_UCAbs b)"
| lc_a_CApp: "(lc_tm a) \<Longrightarrow> (lc_co g) \<Longrightarrow> lc_tm (a_CApp a g)"
| lc_a_Bullet: "lc_tm a_Bullet"
| lc_a_DataCon: "lc_tm (a_DataCon K)"
| lc_a_Case: "(lc_tm a) \<Longrightarrow> (lc_brs brs5) \<Longrightarrow> lc_tm (a_Case a brs5)"

inductive CoercedValue :: "tm \<Rightarrow> bool" and Value :: "tm \<Rightarrow> bool" and value_type :: "tm \<Rightarrow> bool" where
  CV: "(Value a) \<Longrightarrow> CoercedValue a"
| CC: "(lc_co g) \<Longrightarrow> (Value a) \<Longrightarrow> CoercedValue (a_Conv a g)"
| Value_Star: "Value a_Star"
| Value_Pi: "(lc_tm A) \<Longrightarrow> (lc_tm (a_Pi rho A B)) \<Longrightarrow> Value (a_Pi rho A B)"
| Value_CPi: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CPi phi B)) \<Longrightarrow> Value (a_CPi phi B)"
| Value_AbsRel: "(lc_tm A) \<Longrightarrow> (lc_tm (a_Abs Rel A a)) \<Longrightarrow> Value (a_Abs Rel A a)"
| Value_UAbsRel: "(lc_tm (a_UAbs Rel a)) \<Longrightarrow> Value (a_UAbs Rel a)"
| Value_UAbsIrrel: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Value (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> Value (a_UAbs Irrel a)"
| Value_AbsIrrel: "(lc_tm A) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (CoercedValue (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> Value (a_Abs Irrel A a)"
| Value_CAbs: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CAbs phi a)) \<Longrightarrow> Value (a_CAbs phi a)"
| Value_UCAbs: "(lc_tm (a_UCAbs a)) \<Longrightarrow> Value (a_UCAbs a)"
| value_type_Star: "value_type a_Star"
| value_type_Pi: "(lc_tm A) \<Longrightarrow> (lc_tm (a_Pi rho A B)) \<Longrightarrow> value_type (a_Pi rho A B)"
| value_type_CPi: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CPi phi B)) \<Longrightarrow> value_type (a_CPi phi B)"

inductive erased_tm :: "tm \<Rightarrow> bool" where
  erased_a_Bullet: "erased_tm a_Bullet"
| erased_a_Star: "erased_tm a_Star"
| erased_a_Var: "erased_tm (a_Var_f x)"
| erased_a_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (erased_tm (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> erased_tm (a_UAbs rho a)"
| erased_a_App: "(erased_tm a) \<Longrightarrow> (erased_tm b) \<Longrightarrow> erased_tm (a_App a rho b)"
| erased_a_Pi: "(erased_tm A) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (erased_tm (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> erased_tm (a_Pi rho A B)"
| erased_a_CPi: "(erased_tm a) \<Longrightarrow> (erased_tm b) \<Longrightarrow> (erased_tm A) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (erased_tm (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> erased_tm (a_CPi (Eq a b A) B)"
| erased_a_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (erased_tm (open_tm_wrt_co b (g_Var_f c)))) \<Longrightarrow> erased_tm (a_UCAbs b)"
| erased_a_CApp: "(erased_tm a) \<Longrightarrow> erased_tm (a_CApp a g_Triv)"
| erased_a_Fam: "erased_tm (a_Fam F)"
| erased_a_Const: "erased_tm (a_Const T)"

text \<open>The rules for relevance have no recursive premises. The explicit
  \<^term>\<open>True\<close> premise in the first rule is retained, and the case rule
  suffices for reasoning about the predicate.\<close>

local_setup \<open>
  fn lthy =>
    let
      val name = Binding.name "RhoCheck"
      val decl = (name, SOME "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool", NoSyn)
      val rules =
        [((Binding.name "Rho_Rel", []), "True \<Longrightarrow> RhoCheck Rel x A"),
         ((Binding.name "Rho_IrrRel", []),
          "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A")]
      val ((predicates, introductions), _) =
        Specification.read_multi_specs [decl] (map (fn r => (r, [], [])) rules) lthy
    in
      #2 (Inductive.gen_add_inductive Inductive.add_ind_def
        {quiet_mode = true, verbose = false, alt_name = Binding.empty,
         coind = false, no_elim = false, no_ind = true, skip_mono = false}
        predicates [] introductions [] lthy)
    end
\<close>

inductive Par :: "f_ctx \<Rightarrow> available_props \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and MultiPar :: "f_ctx \<Rightarrow> available_props \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and joins :: "f_ctx \<Rightarrow> available_props \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  Par_Refl: "(lc_tm a) \<Longrightarrow> Par G D a a"
| Par_Beta: "(Par G D a (a_UAbs rho a')) \<Longrightarrow> (Par G D b b') \<Longrightarrow> Par G D (a_App a rho b) (open_tm_wrt_tm a' b')"
| Par_App: "(Par G D a a') \<Longrightarrow> (Par G D b b') \<Longrightarrow> Par G D (a_App a rho b) (a_App a' rho b')"
| Par_CBeta: "(Par G D a (a_UCAbs a')) \<Longrightarrow> Par G D (a_CApp a g_Triv) (open_tm_wrt_co a' g_Triv)"
| Par_CApp: "(Par G D a a') \<Longrightarrow> Par G D (a_CApp a g_Triv) (a_CApp a' g_Triv)"
| Par_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Par G D (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)))) \<Longrightarrow> Par G D (a_UAbs rho a) (a_UAbs rho a')"
| Par_Pi: "(Par G D A A') \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Par G D (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)))) \<Longrightarrow> Par G D (a_Pi rho A B) (a_Pi rho A' B')"
| Par_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Par G D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)))) \<Longrightarrow> Par G D (a_UCAbs a) (a_UCAbs a')"
| Par_CPi: "(Par G D A A') \<Longrightarrow> (Par G D B B') \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Par G D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)))) \<Longrightarrow> (Par G D A1 A1') \<Longrightarrow> Par G D (a_CPi (Eq A B A1) a) (a_CPi (Eq A' B' A1') a')"
| Par_Axiom: "(binds F (Ax a A) toplevel) \<Longrightarrow> Par G D (a_Fam F) a"
| MP_Refl: "(lc_tm a) \<Longrightarrow> MultiPar G D a a"
| MP_Step: "(Par G D a b) \<Longrightarrow> (MultiPar G D b a') \<Longrightarrow> MultiPar G D a a'"
| join: "(MultiPar G D a1 b) \<Longrightarrow> (MultiPar G D a2 b) \<Longrightarrow> joins G D a1 a2"

inductive Beta :: "tm \<Rightarrow> tm \<Rightarrow> bool" and reduction_in_one :: "tm \<Rightarrow> tm \<Rightarrow> bool" and reduction :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  Beta_AppAbs: "(lc_tm b) \<Longrightarrow> (Value (a_UAbs rho v)) \<Longrightarrow> Beta (a_App (a_UAbs rho v) rho b) (open_tm_wrt_tm v b)"
| Beta_CAppCAbs: "(lc_tm (a_UCAbs a')) \<Longrightarrow> Beta (a_CApp (a_UCAbs a') g_Triv) (open_tm_wrt_co a' g_Triv)"
| Beta_Axiom: "(binds F (Ax a A) toplevel) \<Longrightarrow> Beta (a_Fam F) a"
| E_AbsTerm: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (reduction_in_one (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)))) \<Longrightarrow> reduction_in_one (a_UAbs Irrel a) (a_UAbs Irrel a')"
| E_AppLeft: "(lc_tm b) \<Longrightarrow> (reduction_in_one a a') \<Longrightarrow> reduction_in_one (a_App a rho b) (a_App a' rho b)"
| E_CAppLeft: "(reduction_in_one a a') \<Longrightarrow> reduction_in_one (a_CApp a g_Triv) (a_CApp a' g_Triv)"
| E_AppAbs: "(lc_tm a) \<Longrightarrow> (Value (a_UAbs rho v)) \<Longrightarrow> reduction_in_one (a_App (a_UAbs rho v) rho a) (open_tm_wrt_tm v a)"
| E_CAppCAbs: "(lc_tm (a_UCAbs b)) \<Longrightarrow> reduction_in_one (a_CApp (a_UCAbs b) g_Triv) (open_tm_wrt_co b g_Triv)"
| E_Axiom: "(binds F (Ax a A) toplevel) \<Longrightarrow> reduction_in_one (a_Fam F) a"
| Equal: "(lc_tm a) \<Longrightarrow> reduction a a"
| Step: "(reduction_in_one a b) \<Longrightarrow> (reduction b a') \<Longrightarrow> reduction a a'"

inductive AnnPropWff :: "f_ctx \<Rightarrow> f_constraint \<Rightarrow> bool" and AnnTyping :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and AnnIso :: "f_ctx \<Rightarrow> available_props \<Rightarrow> co \<Rightarrow> f_constraint \<Rightarrow> f_constraint \<Rightarrow> bool" and AnnDefEq :: "f_ctx \<Rightarrow> available_props \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and AnnCtx :: "f_ctx \<Rightarrow> bool" and AnnSig :: "f_sig \<Rightarrow> bool" where
  An_Wff: "(AnnTyping G a A) \<Longrightarrow> (AnnTyping G b B) \<Longrightarrow> ((erase_tm A) = (erase_tm B)) \<Longrightarrow> AnnPropWff G (Eq a b A)"
| An_Star: "(AnnCtx G) \<Longrightarrow> AnnTyping G a_Star a_Star"
| An_Var: "(AnnCtx G) \<Longrightarrow> (binds x (Tm A) G) \<Longrightarrow> AnnTyping G (a_Var_f x) A"
| An_Pi: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (AnnTyping ([(x, (Tm A))] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)) \<Longrightarrow> (AnnTyping G A a_Star) \<Longrightarrow> AnnTyping G (a_Pi rho A B) a_Star"
| An_Abs: "(AnnTyping G A a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (AnnTyping ([(x, (Tm A))] @ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x))))) \<Longrightarrow> AnnTyping G (a_Abs rho A a) (a_Pi rho A B)"
| An_App: "(AnnTyping G b (a_Pi rho A B)) \<Longrightarrow> (AnnTyping G a A) \<Longrightarrow> AnnTyping G (a_App b rho a) (open_tm_wrt_tm B a)"
| An_Conv: "(AnnTyping G a A) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g A B) \<Longrightarrow> (AnnTyping G B a_Star) \<Longrightarrow> AnnTyping G (a_Conv a g) B"
| An_CPi: "(AnnPropWff G phi) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (AnnTyping ([(c, (Co phi))] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star)) \<Longrightarrow> AnnTyping G (a_CPi phi B) a_Star"
| An_CAbs: "(AnnPropWff G phi) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (AnnTyping ([(c, (Co phi))] @ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> AnnTyping G (a_CAbs phi a) (a_CPi phi B)"
| An_CApp: "(AnnTyping G a1 (a_CPi (Eq a b A1) B)) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g a b) \<Longrightarrow> AnnTyping G (a_CApp a1 g) (open_tm_wrt_co B g)"
| An_Fam: "(AnnCtx G) \<Longrightarrow> (binds F (Ax a A) an_toplevel) \<Longrightarrow> (AnnTyping [] A a_Star) \<Longrightarrow> AnnTyping G (a_Fam F) A"
| An_PropCong: "(AnnDefEq G D g1 A1 A2) \<Longrightarrow> (AnnDefEq G D g2 B1 B2) \<Longrightarrow> (AnnPropWff G (Eq A1 B1 A)) \<Longrightarrow> (AnnPropWff G (Eq A2 B2 A)) \<Longrightarrow> AnnIso G D (g_EqCong g1 A g2) (Eq A1 B1 A) (Eq A2 B2 A)"
| An_CPiFst: "(AnnDefEq G D g (a_CPi phi1 A2) (a_CPi phi2 B2)) \<Longrightarrow> AnnIso G D (g_CPiFst g) phi1 phi2"
| An_IsoSym: "(AnnIso G D g phi1 phi2) \<Longrightarrow> AnnIso G D (g_Sym g) phi2 phi1"
| An_IsoConv: "(AnnDefEq G D g A B) \<Longrightarrow> (AnnPropWff G (Eq a1 a2 A)) \<Longrightarrow> (AnnPropWff G (Eq a1' a2' B)) \<Longrightarrow> ((erase_tm a1) = (erase_tm a1')) \<Longrightarrow> ((erase_tm a2) = (erase_tm a2')) \<Longrightarrow> AnnIso G D (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) (Eq a1 a2 A) (Eq a1' a2' B)"
| An_Assn: "(AnnCtx G) \<Longrightarrow> (binds c (Co (Eq a b A)) G) \<Longrightarrow> (c |\<in>| D) \<Longrightarrow> AnnDefEq G D (g_Var_f c) a b"
| An_Refl: "(AnnTyping G a A) \<Longrightarrow> AnnDefEq G D (g_Refl a) a a"
| An_EraseEq: "(AnnTyping G a A) \<Longrightarrow> (AnnTyping G b B) \<Longrightarrow> ((erase_tm a) = (erase_tm b)) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g A B) \<Longrightarrow> AnnDefEq G D (g_Refl2 a b g) a b"
| An_Sym: "(AnnTyping G b B) \<Longrightarrow> (AnnTyping G a A) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g1 B A) \<Longrightarrow> (AnnDefEq G D g b a) \<Longrightarrow> AnnDefEq G D (g_Sym g) a b"
| An_Trans: "(AnnDefEq G D g1 a a1) \<Longrightarrow> (AnnDefEq G D g2 a1 b) \<Longrightarrow> (AnnTyping G a A) \<Longrightarrow> (AnnTyping G a1 A1) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g3 A A1) \<Longrightarrow> AnnDefEq G D (g_Trans g1 g2) a b"
| An_Beta: "(AnnTyping G a1 B0) \<Longrightarrow> (AnnTyping G a2 B1) \<Longrightarrow> ((erase_tm B0) = (erase_tm B1)) \<Longrightarrow> (Beta (erase_tm a1) (erase_tm a2)) \<Longrightarrow> AnnDefEq G D (g_Beta a1 a2) a1 a2"
| An_PiCong: "(AnnDefEq G D g1 A1 A2) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (AnnDefEq ([(x, (Tm A1))] @ G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> ((open_tm_wrt_tm B3 (a_Var_f x)) = (open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))))) \<Longrightarrow> (AnnTyping G (a_Pi rho A1 B1) a_Star) \<Longrightarrow> (AnnTyping G (a_Pi rho A1 B2) a_Star) \<Longrightarrow> (AnnTyping G (a_Pi rho A2 B3) a_Star) \<Longrightarrow> AnnDefEq G D (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
| An_AbsCong: "(AnnDefEq G D g1 A1 A2) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (AnnDefEq ([(x, (Tm A1))] @ G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> ((open_tm_wrt_tm b3 (a_Var_f x)) = (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))))) \<Longrightarrow> (AnnTyping G A1 a_Star) \<Longrightarrow> (AnnTyping G A2 a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x))))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x))))) \<Longrightarrow> (AnnTyping G (a_Abs rho A1 b2) B) \<Longrightarrow> AnnDefEq G D (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
| An_AppCong: "(AnnDefEq G D g1 a1 b1) \<Longrightarrow> (AnnDefEq G D g2 a2 b2) \<Longrightarrow> (AnnTyping G (a_App a1 rho a2) A) \<Longrightarrow> (AnnTyping G (a_App b1 rho b2) B) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g3 A B) \<Longrightarrow> AnnDefEq G D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)"
| An_PiFst: "(AnnDefEq G D g (a_Pi rho A1 B1) (a_Pi rho A2 B2)) \<Longrightarrow> AnnDefEq G D (g_PiFst g) A1 A2"
| An_PiSnd: "(AnnDefEq G D g1 (a_Pi rho A1 B1) (a_Pi rho A2 B2)) \<Longrightarrow> (AnnDefEq G D g2 a1 a2) \<Longrightarrow> (AnnTyping G a1 A1) \<Longrightarrow> (AnnTyping G a2 A2) \<Longrightarrow> AnnDefEq G D (g_PiSnd g1 g2) (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
| An_CPiCong: "(AnnIso G D g1 phi1 phi2) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (AnnDefEq ([(c, (Co phi1))] @ G) D (open_co_wrt_co g3 (g_Var_f c)) (open_tm_wrt_co B1 (g_Var_f c)) (open_tm_wrt_co B2 (g_Var_f c)))) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> ((open_tm_wrt_co B3 (g_Var_f c)) = (open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))))) \<Longrightarrow> (AnnTyping G (a_CPi phi1 B1) a_Star) \<Longrightarrow> (AnnTyping G (a_CPi phi2 B3) a_Star) \<Longrightarrow> (AnnTyping G (a_CPi phi1 B2) a_Star) \<Longrightarrow> AnnDefEq G D (g_CPiCong g1 g3) (a_CPi phi1 B1) (a_CPi phi2 B3)"
| An_CAbsCong: "(AnnIso G D g1 phi1 phi2) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (AnnDefEq ([(c, (Co phi1))] @ G) D (open_co_wrt_co g3 (g_Var_f c)) (open_tm_wrt_co a1 (g_Var_f c)) (open_tm_wrt_co a2 (g_Var_f c)))) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> ((open_tm_wrt_co a3 (g_Var_f c)) = (open_tm_wrt_co a2 (g_Cast (g_Var_f c) (g_Sym g1))))) \<Longrightarrow> (AnnTyping G (a_CAbs phi1 a1) (a_CPi phi1 B1)) \<Longrightarrow> (AnnTyping G (a_CAbs phi1 a2) B) \<Longrightarrow> (AnnTyping G (a_CAbs phi2 a3) (a_CPi phi2 B2)) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g4 (a_CPi phi1 B1) (a_CPi phi2 B2)) \<Longrightarrow> AnnDefEq G D (g_CAbsCong g1 g3 g4) (a_CAbs phi1 a1) (a_CAbs phi2 a3)"
| An_CAppCong: "(AnnDefEq G D g1 a1 b1) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g2 a2 b2) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g3 a3 b3) \<Longrightarrow> (AnnTyping G (a_CApp a1 g2) A) \<Longrightarrow> (AnnTyping G (a_CApp b1 g3) B) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g4 A B) \<Longrightarrow> AnnDefEq G D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)"
| An_CPiSnd: "(AnnDefEq G D g1 (a_CPi (Eq a a' A) B1) (a_CPi (Eq b b' B) B2)) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g2 a a') \<Longrightarrow> (AnnDefEq G (ctx_dom G) g3 b b') \<Longrightarrow> AnnDefEq G D (g_CPiSnd g1 g2 g3) (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
| An_Cast: "(AnnDefEq G D g1 a a') \<Longrightarrow> (AnnIso G D g2 (Eq a a' A) (Eq b b' B)) \<Longrightarrow> AnnDefEq G D (g_Cast g1 g2) b b'"
| An_IsoSnd: "(AnnIso G D g (Eq a a' A) (Eq b b' B)) \<Longrightarrow> AnnDefEq G D (g_IsoSnd g) A B"
| An_Empty: "AnnCtx []"
| An_ConsTm: "(AnnCtx G) \<Longrightarrow> (AnnTyping G A a_Star) \<Longrightarrow> (\<not> (x |\<in>| (ctx_dom G))) \<Longrightarrow> AnnCtx ([(x, (Tm A))] @ G)"
| An_ConsCo: "(AnnCtx G) \<Longrightarrow> (AnnPropWff G phi) \<Longrightarrow> (\<not> (c |\<in>| (ctx_dom G))) \<Longrightarrow> AnnCtx ([(c, (Co phi))] @ G)"
| An_Sig_Empty: "AnnSig []"
| An_Sig_ConsAx: "(AnnSig sg) \<Longrightarrow> (AnnTyping [] A a_Star) \<Longrightarrow> (AnnTyping [] a A) \<Longrightarrow> (\<not> (F |\<in>| (ctx_dom sg))) \<Longrightarrow> AnnSig ([(F, (Ax a A))] @ sg)"

inductive head_reduction :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  An_AppLeft: "(lc_tm b) \<Longrightarrow> (head_reduction G a a') \<Longrightarrow> head_reduction G (a_App a rho b) (a_App a' rho b)"
| An_AppAbs: "(lc_tm a) \<Longrightarrow> (Value (a_Abs rho A w)) \<Longrightarrow> head_reduction G (a_App (a_Abs rho A w) rho a) (open_tm_wrt_tm w a)"
| An_CAppLeft: "(lc_co g) \<Longrightarrow> (head_reduction G a a') \<Longrightarrow> head_reduction G (a_CApp a g) (a_CApp a' g)"
| An_CAppCAbs: "(lc_constraint phi) \<Longrightarrow> (lc_tm (a_CAbs phi b)) \<Longrightarrow> (lc_co g) \<Longrightarrow> head_reduction G (a_CApp (a_CAbs phi b) g) (open_tm_wrt_co b g)"
| An_AbsTerm: "(AnnTyping G A a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (head_reduction ([(x, (Tm A))] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x)))) \<Longrightarrow> head_reduction G (a_Abs Irrel A b) (a_Abs Irrel A b')"
| An_Axiom: "(binds F (Ax a A) an_toplevel) \<Longrightarrow> head_reduction G (a_Fam F) a"
| An_ConvTerm: "(lc_co g) \<Longrightarrow> (head_reduction G a a') \<Longrightarrow> head_reduction G (a_Conv a g) (a_Conv a' g)"
| An_Combine: "(lc_co g1) \<Longrightarrow> (lc_co g2) \<Longrightarrow> (Value v) \<Longrightarrow> head_reduction G (a_Conv (a_Conv v g1) g2) (a_Conv v (g_Trans g1 g2))"
| An_Push: "(Value v) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g (a_Pi rho A1 B1) (a_Pi rho A2 B2)) \<Longrightarrow> (b' = (a_Conv b (g_Sym (g_PiFst g)))) \<Longrightarrow> (g' = (g_PiSnd g (g_Refl2 b' b (g_PiFst g)))) \<Longrightarrow> head_reduction G (a_App (a_Conv v g) rho b) (a_Conv (a_App v rho b') g')"
| An_CPush: "(Value v) \<Longrightarrow> (AnnDefEq G (ctx_dom G) g (a_CPi phi1 A1) (a_CPi phi2 A2)) \<Longrightarrow> (g1' = (g_Cast g1 (g_Sym (g_CPiFst g)))) \<Longrightarrow> (g' = (g_CPiSnd g g1' g1)) \<Longrightarrow> head_reduction G (a_CApp (a_Conv v g) g1) (a_Conv (a_CApp v g1') g')"


inductive erased_sort where
  erased_Tm: "erased_tm a \<Longrightarrow> erased_sort (Tm a)"
| erased_Co: "erased_tm a \<Longrightarrow> erased_tm b \<Longrightarrow> erased_tm A \<Longrightarrow> erased_sort (Co (Eq a b A))"

definition erased_context where "erased_context G \<longleftrightarrow> list_all (\<lambda>(x,s). erased_sort s) G"
definition Good where
 "Good G D \<longleftrightarrow> erased_context G \<and>
  (\<forall>c1 A B1 T1. binds c1 (Co (Eq A B1 T1)) G \<longrightarrow> c1 |\<in>| D \<longrightarrow>
    (\<exists>C. Par G D A C \<and> Par G D B1 C))"
definition AnnGood where "AnnGood G D \<longleftrightarrow> Good (erase_context G) D"
definition irrelevant where
 "irrelevant G D a \<longleftrightarrow> (\<forall>x A. binds x (Tm A) G \<longrightarrow> x |\<notin>| fv_tm_tm_tm (erase_tm a)) \<and> AnnGood G D"

lemma fresh_fset: "\<exists>x::nat. x |\<notin>| L"
  using finite_fset[of L] by (metis infinite_UNIV_nat subsetI subset_UNIV finite_subset)

fun scope_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool"
and scope_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool"
and scope_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool"
and scope_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "scope_tm m n (a_Star) = True"
| "scope_tm m n (a_Var_b idx) = (idx < m)"
| "scope_tm m n (a_Var_f x) = True"
| "scope_tm m n (a_Abs rho A b) = (scope_tm m n A \<and> scope_tm (Suc m) n b)"
| "scope_tm m n (a_UAbs rho b) = (scope_tm (Suc m) n b)"
| "scope_tm m n (a_App a rho b) = (scope_tm m n a \<and> scope_tm m n b)"
| "scope_tm m n (a_Fam F) = True"
| "scope_tm m n (a_Const T) = True"
| "scope_tm m n (a_Pi rho A B) = (scope_tm m n A \<and> scope_tm (Suc m) n B)"
| "scope_tm m n (a_Conv a g) = (scope_tm m n a \<and> scope_co m n g)"
| "scope_tm m n (a_CPi phi B) = (scope_constraint m n phi \<and> scope_tm m (Suc n) B)"
| "scope_tm m n (a_CAbs phi b) = (scope_constraint m n phi \<and> scope_tm m (Suc n) b)"
| "scope_tm m n (a_UCAbs b) = (scope_tm m (Suc n) b)"
| "scope_tm m n (a_CApp a g) = (scope_tm m n a \<and> scope_co m n g)"
| "scope_tm m n (a_Bullet) = True"
| "scope_tm m n (a_DataCon K) = True"
| "scope_tm m n (a_Case a brs5) = (scope_tm m n a \<and> scope_brs m n brs5)"
| "scope_brs m n (br_None) = True"
| "scope_brs m n (br_One K a brs5) = (scope_tm m n a \<and> scope_brs m n brs5)"
| "scope_co m n (g_Triv) = True"
| "scope_co m n (g_Var_b idx) = (idx < n)"
| "scope_co m n (g_Var_f c) = True"
| "scope_co m n (g_Beta a b) = (scope_tm m n a \<and> scope_tm m n b)"
| "scope_co m n (g_Refl a) = (scope_tm m n a)"
| "scope_co m n (g_Refl2 a b g) = (scope_tm m n a \<and> scope_tm m n b \<and> scope_co m n g)"
| "scope_co m n (g_Sym g) = (scope_co m n g)"
| "scope_co m n (g_Trans g1 g2) = (scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_PiCong rho g1 g2) = (scope_co m n g1 \<and> scope_co (Suc m) n g2)"
| "scope_co m n (g_AbsCong rho g1 g2) = (scope_co m n g1 \<and> scope_co (Suc m) n g2)"
| "scope_co m n (g_AppCong g1 rho g2) = (scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_PiFst g) = (scope_co m n g)"
| "scope_co m n (g_CPiFst g) = (scope_co m n g)"
| "scope_co m n (g_IsoSnd g) = (scope_co m n g)"
| "scope_co m n (g_PiSnd g1 g2) = (scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_CPiCong g1 g3) = (scope_co m n g1 \<and> scope_co m (Suc n) g3)"
| "scope_co m n (g_CAbsCong g1 g3 g4) = (scope_co m n g1 \<and> scope_co m (Suc n) g3 \<and> scope_co m n g4)"
| "scope_co m n (g_CAppCong g g1 g2) = (scope_co m n g \<and> scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_CPiSnd g g1 g2) = (scope_co m n g \<and> scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_Cast g1 g2) = (scope_co m n g1 \<and> scope_co m n g2)"
| "scope_co m n (g_EqCong g1 A g2) = (scope_co m n g1 \<and> scope_tm m n A \<and> scope_co m n g2)"
| "scope_co m n (g_IsoConv phi1 phi2 g) = (scope_constraint m n phi1 \<and> scope_constraint m n phi2 \<and> scope_co m n g)"
| "scope_co m n (g_Eta a) = (scope_tm m n a)"
| "scope_co m n (g_Left g g') = (scope_co m n g \<and> scope_co m n g')"
| "scope_co m n (g_Right g g') = (scope_co m n g \<and> scope_co m n g')"
| "scope_constraint m n (Eq a b A) = (scope_tm m n a \<and> scope_tm m n b \<and> scope_tm m n A)"

fun subst_tm :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm"
and subst_brs :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> brs \<Rightarrow> brs"
and subst_co :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> co \<Rightarrow> co"
and subst_constraint :: "nat \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "subst_tm z u h (a_Star) = (a_Star)"
| "subst_tm z u h (a_Var_b idx) = (a_Var_b idx)"
| "subst_tm z u h (a_Var_f x) = (if x = z then u else a_Var_f x)"
| "subst_tm z u h (a_Abs rho A b) = (a_Abs rho (subst_tm z u h A) (subst_tm z u h b))"
| "subst_tm z u h (a_UAbs rho b) = (a_UAbs rho (subst_tm z u h b))"
| "subst_tm z u h (a_App a rho b) = (a_App (subst_tm z u h a) rho (subst_tm z u h b))"
| "subst_tm z u h (a_Fam F) = (a_Fam F)"
| "subst_tm z u h (a_Const T) = (a_Const T)"
| "subst_tm z u h (a_Pi rho A B) = (a_Pi rho (subst_tm z u h A) (subst_tm z u h B))"
| "subst_tm z u h (a_Conv a g) = (a_Conv (subst_tm z u h a) (subst_co z u h g))"
| "subst_tm z u h (a_CPi phi B) = (a_CPi (subst_constraint z u h phi) (subst_tm z u h B))"
| "subst_tm z u h (a_CAbs phi b) = (a_CAbs (subst_constraint z u h phi) (subst_tm z u h b))"
| "subst_tm z u h (a_UCAbs b) = (a_UCAbs (subst_tm z u h b))"
| "subst_tm z u h (a_CApp a g) = (a_CApp (subst_tm z u h a) (subst_co z u h g))"
| "subst_tm z u h (a_Bullet) = (a_Bullet)"
| "subst_tm z u h (a_DataCon K) = (a_DataCon K)"
| "subst_tm z u h (a_Case a brs5) = (a_Case (subst_tm z u h a) (subst_brs z u h brs5))"
| "subst_brs z u h (br_None) = (br_None)"
| "subst_brs z u h (br_One K a brs5) = (br_One K (subst_tm z u h a) (subst_brs z u h brs5))"
| "subst_co z u h (g_Triv) = (g_Triv)"
| "subst_co z u h (g_Var_b idx) = (g_Var_b idx)"
| "subst_co z u h (g_Var_f c) = (if c = z then h else g_Var_f c)"
| "subst_co z u h (g_Beta a b) = (g_Beta (subst_tm z u h a) (subst_tm z u h b))"
| "subst_co z u h (g_Refl a) = (g_Refl (subst_tm z u h a))"
| "subst_co z u h (g_Refl2 a b g) = (g_Refl2 (subst_tm z u h a) (subst_tm z u h b) (subst_co z u h g))"
| "subst_co z u h (g_Sym g) = (g_Sym (subst_co z u h g))"
| "subst_co z u h (g_Trans g1 g2) = (g_Trans (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_PiCong rho g1 g2) = (g_PiCong rho (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_AbsCong rho g1 g2) = (g_AbsCong rho (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_AppCong g1 rho g2) = (g_AppCong (subst_co z u h g1) rho (subst_co z u h g2))"
| "subst_co z u h (g_PiFst g) = (g_PiFst (subst_co z u h g))"
| "subst_co z u h (g_CPiFst g) = (g_CPiFst (subst_co z u h g))"
| "subst_co z u h (g_IsoSnd g) = (g_IsoSnd (subst_co z u h g))"
| "subst_co z u h (g_PiSnd g1 g2) = (g_PiSnd (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_CPiCong g1 g3) = (g_CPiCong (subst_co z u h g1) (subst_co z u h g3))"
| "subst_co z u h (g_CAbsCong g1 g3 g4) = (g_CAbsCong (subst_co z u h g1) (subst_co z u h g3) (subst_co z u h g4))"
| "subst_co z u h (g_CAppCong g g1 g2) = (g_CAppCong (subst_co z u h g) (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_CPiSnd g g1 g2) = (g_CPiSnd (subst_co z u h g) (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_Cast g1 g2) = (g_Cast (subst_co z u h g1) (subst_co z u h g2))"
| "subst_co z u h (g_EqCong g1 A g2) = (g_EqCong (subst_co z u h g1) (subst_tm z u h A) (subst_co z u h g2))"
| "subst_co z u h (g_IsoConv phi1 phi2 g) = (g_IsoConv (subst_constraint z u h phi1) (subst_constraint z u h phi2) (subst_co z u h g))"
| "subst_co z u h (g_Eta a) = (g_Eta (subst_tm z u h a))"
| "subst_co z u h (g_Left g g') = (g_Left (subst_co z u h g) (subst_co z u h g'))"
| "subst_co z u h (g_Right g g') = (g_Right (subst_co z u h g) (subst_co z u h g'))"
| "subst_constraint z u h (Eq a b A) = (Eq (subst_tm z u h a) (subst_tm z u h b) (subst_tm z u h A))"

lemma scope_open_tm:
  "k \<le> m \<Longrightarrow> scope_tm m n (open_tm_wrt_tm_rec k (a_Var_f x) tm) = scope_tm (Suc m) n tm"
  "k \<le> m \<Longrightarrow> scope_brs m n (open_brs_wrt_tm_rec k (a_Var_f x) brs) = scope_brs (Suc m) n brs"
  "k \<le> m \<Longrightarrow> scope_co m n (open_co_wrt_tm_rec k (a_Var_f x) co) = scope_co (Suc m) n co"
  "k \<le> m \<Longrightarrow> scope_constraint m n (open_constraint_wrt_tm_rec k (a_Var_f x) constraint) = scope_constraint (Suc m) n constraint"
  apply (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto split: if_splits)
  done

lemma scope_no_open_tm:
  "scope_tm m n tm \<Longrightarrow> m \<le> k \<Longrightarrow> open_tm_wrt_tm_rec k u tm = tm"
  "scope_brs m n brs \<Longrightarrow> m \<le> k \<Longrightarrow> open_brs_wrt_tm_rec k u brs = brs"
  "scope_co m n co \<Longrightarrow> m \<le> k \<Longrightarrow> open_co_wrt_tm_rec k u co = co"
  "scope_constraint m n constraint \<Longrightarrow> m \<le> k \<Longrightarrow> open_constraint_wrt_tm_rec k u constraint = constraint"
  by (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma size_open_tm:
  "size (open_tm_wrt_tm_rec k (a_Var_f x) tm) = size tm"
  "size (open_brs_wrt_tm_rec k (a_Var_f x) brs) = size brs"
  "size (open_co_wrt_tm_rec k (a_Var_f x) co) = size co"
  "size (open_constraint_wrt_tm_rec k (a_Var_f x) constraint) = size constraint"
  by (induction tm and brs and co and constraint arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma scope_open_co:
  "k \<le> n \<Longrightarrow> scope_tm m n (open_tm_wrt_co_rec k (g_Var_f x) tm) = scope_tm m (Suc n) tm"
  "k \<le> n \<Longrightarrow> scope_brs m n (open_brs_wrt_co_rec k (g_Var_f x) brs) = scope_brs m (Suc n) brs"
  "k \<le> n \<Longrightarrow> scope_co m n (open_co_wrt_co_rec k (g_Var_f x) co) = scope_co m (Suc n) co"
  "k \<le> n \<Longrightarrow> scope_constraint m n (open_constraint_wrt_co_rec k (g_Var_f x) constraint) = scope_constraint m (Suc n) constraint"
  apply (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto split: if_splits)
  done

lemma scope_no_open_co:
  "scope_tm m n tm \<Longrightarrow> n \<le> k \<Longrightarrow> open_tm_wrt_co_rec k u tm = tm"
  "scope_brs m n brs \<Longrightarrow> n \<le> k \<Longrightarrow> open_brs_wrt_co_rec k u brs = brs"
  "scope_co m n co \<Longrightarrow> n \<le> k \<Longrightarrow> open_co_wrt_co_rec k u co = co"
  "scope_constraint m n constraint \<Longrightarrow> n \<le> k \<Longrightarrow> open_constraint_wrt_co_rec k u constraint = constraint"
  by (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma size_open_co:
  "size (open_tm_wrt_co_rec k (g_Var_f x) tm) = size tm"
  "size (open_brs_wrt_co_rec k (g_Var_f x) brs) = size brs"
  "size (open_co_wrt_co_rec k (g_Var_f x) co) = size co"
  "size (open_constraint_wrt_co_rec k (g_Var_f x) constraint) = size constraint"
  by (induction tm and brs and co and constraint arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma scope_mono:
  "scope_tm m n tm \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scope_tm m' n' tm"
  "scope_brs m n brs \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scope_brs m' n' brs"
  "scope_co m n co \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scope_co m' n' co"
  "scope_constraint m n constraint \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scope_constraint m' n' constraint"
  by (induction tm and brs and co and constraint arbitrary: m n m' n' and m n m' n' and m n m' n' and m n m' n' rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scope_open_tm_subst:
  "k \<le> m \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_tm (Suc m) n tm \<Longrightarrow> scope_tm m n (open_tm_wrt_tm_rec k u tm)"
  "k \<le> m \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_brs (Suc m) n brs \<Longrightarrow> scope_brs m n (open_brs_wrt_tm_rec k u brs)"
  "k \<le> m \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_co (Suc m) n co \<Longrightarrow> scope_co m n (open_co_wrt_tm_rec k u co)"
  "k \<le> m \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_constraint (Suc m) n constraint \<Longrightarrow> scope_constraint m n (open_constraint_wrt_tm_rec k u constraint)"
  by (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scope_mono split: if_splits)

lemma scope_open_co_subst:
  "k \<le> n \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_tm m (Suc n) tm \<Longrightarrow> scope_tm m n (open_tm_wrt_co_rec k g tm)"
  "k \<le> n \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_brs m (Suc n) brs \<Longrightarrow> scope_brs m n (open_brs_wrt_co_rec k g brs)"
  "k \<le> n \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_co m (Suc n) co \<Longrightarrow> scope_co m n (open_co_wrt_co_rec k g co)"
  "k \<le> n \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_constraint m (Suc n) constraint \<Longrightarrow> scope_constraint m n (open_constraint_wrt_co_rec k g constraint)"
  by (induction tm and brs and co and constraint arbitrary: m n k and m n k and m n k and m n k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scope_mono split: if_splits)

lemma subst_open_tm:
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_tm z u g (open_tm_wrt_tm_rec k v tm) = open_tm_wrt_tm_rec k (subst_tm z u g v) (subst_tm z u g tm)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_brs z u g (open_brs_wrt_tm_rec k v brs) = open_brs_wrt_tm_rec k (subst_tm z u g v) (subst_brs z u g brs)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_co z u g (open_co_wrt_tm_rec k v co) = open_co_wrt_tm_rec k (subst_tm z u g v) (subst_co z u g co)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_constraint z u g (open_constraint_wrt_tm_rec k v constraint) = open_constraint_wrt_tm_rec k (subst_tm z u g v) (subst_constraint z u g constraint)"
  by (induction tm and brs and co and constraint arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: scope_no_open_tm split: if_splits)

lemma subst_open_co:
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_tm z u g (open_tm_wrt_co_rec k h tm) = open_tm_wrt_co_rec k (subst_co z u g h) (subst_tm z u g tm)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_brs z u g (open_brs_wrt_co_rec k h brs) = open_brs_wrt_co_rec k (subst_co z u g h) (subst_brs z u g brs)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_co z u g (open_co_wrt_co_rec k h co) = open_co_wrt_co_rec k (subst_co z u g h) (subst_co z u g co)"
  "scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> subst_constraint z u g (open_constraint_wrt_co_rec k h constraint) = open_constraint_wrt_co_rec k (subst_co z u g h) (subst_constraint z u g constraint)"
  by (induction tm and brs and co and constraint arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: scope_no_open_co split: if_splits)

lemma lc_scope:
  "lc_constraint phi \<Longrightarrow> scope_constraint 0 0 phi"
  "lc_co g \<Longrightarrow> scope_co 0 0 g"
  "lc_brs vs \<Longrightarrow> scope_brs 0 0 vs"
  "lc_tm a \<Longrightarrow> scope_tm 0 0 a"
  apply (induction rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts)
  apply (auto simp: scope_open_tm scope_open_co)
  done

lemma scope_lc_aux:
  "(\<forall>a. size a = s \<longrightarrow> scope_tm 0 0 a \<longrightarrow> lc_tm a) \<and>
   (\<forall>bs. size bs = s \<longrightarrow> scope_brs 0 0 bs \<longrightarrow> lc_brs bs) \<and>
   (\<forall>g. size g = s \<longrightarrow> scope_co 0 0 g \<longrightarrow> lc_co g) \<and>
   (\<forall>phi. size phi = s \<longrightarrow> scope_constraint 0 0 phi \<longrightarrow> lc_constraint phi)"

proof (induction s rule: less_induct)
  case (less s)
  have
    "\<And>t. size t < s \<Longrightarrow> scope_tm 0 0 t \<Longrightarrow> lc_tm t"
    using less.IH by blast
  moreover have
    "\<And>t. size t < s \<Longrightarrow> scope_brs 0 0 t \<Longrightarrow> lc_brs t"
    using less.IH by blast
  moreover have
    "\<And>t. size t < s \<Longrightarrow> scope_co 0 0 t \<Longrightarrow> lc_co t"
    using less.IH by blast
  moreover have
    "\<And>t. size t < s \<Longrightarrow> scope_constraint 0 0 t \<Longrightarrow> lc_constraint t"
    using less.IH by blast

  ultimately show ?case
    apply (intro conjI allI impI)
    apply (case_tac a; auto simp: scope_open_tm scope_open_co size_open_tm size_open_co
          intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros)
    apply (case_tac bs; auto simp: scope_open_tm scope_open_co size_open_tm size_open_co
          intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros)
    apply (case_tac g; auto simp: scope_open_tm scope_open_co size_open_tm size_open_co
          intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros)
    apply (case_tac phi; auto simp: scope_open_tm scope_open_co size_open_tm size_open_co
          intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros)
    done
qed

lemma scope_lc:
  "scope_tm 0 0 a \<Longrightarrow> lc_tm a"
  "scope_brs 0 0 bs \<Longrightarrow> lc_brs bs"
  "scope_co 0 0 g \<Longrightarrow> lc_co g"
  "scope_constraint 0 0 phi \<Longrightarrow> lc_constraint phi"
  using scope_lc_aux[of "size a"] apply blast
  using scope_lc_aux[of "size bs"] apply blast
  using scope_lc_aux[of "size g"] apply blast
  using scope_lc_aux[of "size phi"] apply blast
  done

lemma ctx_tail: "AnnCtx (b # G) \<Longrightarrow> AnnCtx G"
  by (cases rule: AnnCtx.cases) auto

lemma fset_of_list_set [simp]: "fset (fset_of_list xs) = set xs"
  by (rule set_eqI) (simp only: fset_of_list_elem)

lemma fresh_ctx_iff: "x |\<notin>| ctx_dom G \<longleftrightarrow> x \<notin> fst ` set G"
  by (metis image_iff set_map fset_of_list_elem)

lemma cofinite_constant:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> P) = P"
  for L :: "nat fset"
  using fresh_fset[of L] by blast

lemma scope_tm_converted:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm b (a_Var_f x) =
    open_tm_wrt_tm b' (a_Conv (a_Var_f x) (g_Sym g))) \<Longrightarrow>
   scope_tm (Suc 0) 0 b' \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_tm (Suc 0) 0 b"
proof -
  assume eq: "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm b (a_Var_f x) =
    open_tm_wrt_tm b' (a_Conv (a_Var_f x) (g_Sym g))"
  assume sc: "scope_tm (Suc 0) 0 b'" "scope_co 0 0 g"
  obtain x where "x |\<notin>| L" using fresh_fset by blast
  then have "scope_tm 0 0 (open_tm_wrt_tm b (a_Var_f x))"
    using eq sc by (auto intro!: scope_open_tm_subst)
  then show "scope_tm (Suc 0) 0 b" by (simp add: scope_open_tm)
qed

lemma not_all_fmember [simp]:
  "(\<forall>x::nat. x |\<in>| L) = False"
  using fresh_fset by blast

lemma ann_basic:
  "AnnPropWff G phi \<Longrightarrow> AnnCtx G \<and> scope_constraint 0 0 phi"
  "AnnTyping G a A \<Longrightarrow> AnnCtx G \<and> scope_tm 0 0 a \<and> scope_tm 0 0 A"
  "AnnIso G D g phi1 phi2 \<Longrightarrow>
     AnnCtx G \<and> scope_co 0 0 g \<and> scope_constraint 0 0 phi1 \<and> scope_constraint 0 0 phi2"
  "AnnDefEq G D g a b \<Longrightarrow>
     AnnCtx G \<and> scope_co 0 0 g \<and> scope_tm 0 0 a \<and> scope_tm 0 0 b"
  "AnnCtx G \<Longrightarrow>
     distinct (map fst G) \<and>
     (\<forall>x A. binds x (Tm A) G \<longrightarrow> scope_tm 0 0 A) \<and>
     (\<forall>x phi. binds x (Co phi) G \<longrightarrow> scope_constraint 0 0 phi)"
  "AnnSig S \<Longrightarrow> True"
  apply (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  apply (auto simp: scope_open_tm scope_open_co fresh_ctx_iff cofinite_constant imp_conjR all_conj_distrib
       dest: ctx_tail
       intro: scope_open_tm_subst scope_open_co_subst scope_tm_converted)
  apply (metis scope_constraint.simps)+
  done

lemmas ann_ctx = ann_basic(1-4)[THEN conjunct1]
lemmas ann_typing_scope = ann_basic(2)[THEN conjunct2]
lemmas ann_eq_scope = ann_basic(4)[THEN conjunct2]

lemma ann_typing_lc: "AnnTyping G a A \<Longrightarrow> lc_tm a"
  by (meson ann_typing_scope scope_lc)

lemma ann_defeq_lc: "AnnDefEq G D g a b \<Longrightarrow> lc_co g"
  by (meson ann_eq_scope scope_lc)

lemma ann_prop_lc: "AnnPropWff G phi \<Longrightarrow> lc_constraint phi"
  by (meson ann_basic(1) scope_lc)

lemma ctx_dom_subset:
  "set G \<subseteq> set H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  by (auto simp: fsubset_iff)

lemma ctx_dom_cons [simp]: "ctx_dom ((x,s) # G) = finsert x (ctx_dom G)"
  by simp

lemmas typing_piI = An_Pi
lemmas typing_absI = An_Abs
lemmas typing_cpiI = An_CPi
lemmas typing_cabsI = An_CAbs
lemmas eq_pi_congI = An_PiCong
lemmas eq_abs_congI = An_AbsCong
lemmas eq_cpi_congI = An_CPiCong
lemmas eq_cabs_congI = An_CAbsCong
lemma ctx_extend_tm:
  "AnnCtx H \<Longrightarrow> AnnTyping H A a_Star \<Longrightarrow> x \<notin> fst ` set H \<Longrightarrow>
   AnnCtx ((x,Tm A) # H)"
  by (auto simp: fresh_ctx_iff intro: An_ConsTm[simplified])

lemma ctx_extend_co:
  "AnnCtx H \<Longrightarrow> AnnPropWff H phi \<Longrightarrow> x \<notin> fst ` set H \<Longrightarrow>
   AnnCtx ((x,Co phi) # H)"
  by (auto simp: fresh_ctx_iff intro: An_ConsCo[simplified])

inductive_cases ctx_consE: "AnnCtx (u # G)"
inductive_cases typing_piE: "AnnTyping G (a_Pi rho A B) T"
inductive_cases typing_cpiE: "AnnTyping G (a_CPi phi B) T"
inductive_cases typing_cabsE: "AnnTyping G (a_CAbs phi b) T"

lemmas ann_rules = AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.intros

lemma ann_weaken:
  "AnnPropWff G phi \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> AnnPropWff H phi"
  "AnnTyping G a A \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> AnnTyping H a A"
  "AnnIso G D g phi1 phi2 \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow>
     D |\<subseteq>| E \<Longrightarrow> AnnIso H E g phi1 phi2"
  "AnnDefEq G D g a b \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow>
     D |\<subseteq>| E \<Longrightarrow> AnnDefEq H E g a b"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction arbitrary: H and H and H E and H E rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  have domain: "AnnTyping H A a_Star"
    using An_Pi.IH(2) An_Pi.prems by blast
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Tm A) # H) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Tm A) # H)"
      using An_Pi.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_tm)
    have inc: "set ((x,Tm A) # G) \<subseteq> set ((x,Tm A) # H)"
      using An_Pi.prems by auto
    from An_Pi.IH(1) An_Pi.prems fresh ctx inc
    show "AnnTyping ((x,Tm A) # H) (open_tm_wrt_tm B (a_Var_f x)) a_Star" by (simp only: append_Cons append_Nil) blast
  qed
  show ?case
    apply (rule typing_piI[where L="L |\<union>| ctx_dom H"])
    using domain body An_Pi.IH An_Pi.hyps An_Pi.prems
    apply (simp only: append_Cons append_Nil; (assumption | blast intro: ctx_dom_subset))+
    done
next
  case (An_Abs G A L a B rho)
  have domain: "AnnTyping H A a_Star"
    using An_Abs.IH(1) An_Abs.prems by blast
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Tm A) # H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Tm A) # H)"
      using An_Abs.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_tm)
    have inc: "set ((x,Tm A) # G) \<subseteq> set ((x,Tm A) # H)"
      using An_Abs.prems by auto
    from An_Abs.IH(2) An_Abs.prems fresh ctx inc
    show "AnnTyping ((x,Tm A) # H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  show ?case
    apply (rule typing_absI[where L="L |\<union>| ctx_dom H"])
    using domain body An_Abs.IH An_Abs.hyps An_Abs.prems
    apply (simp only: append_Cons append_Nil; (assumption | blast intro: ctx_dom_subset))+
    done
next
  case (An_CPi G phi L B)
  have domain: "AnnPropWff H phi"
    using An_CPi.IH(1) An_CPi.prems by blast
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Co phi) # H) (open_tm_wrt_co B (g_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Co phi) # H)"
      using An_CPi.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_co)
    have inc: "set ((x,Co phi) # G) \<subseteq> set ((x,Co phi) # H)"
      using An_CPi.prems by auto
    from An_CPi.IH(2) An_CPi.prems fresh ctx inc
    show "AnnTyping ((x,Co phi) # H) (open_tm_wrt_co B (g_Var_f x)) a_Star" by (simp only: append_Cons append_Nil) blast
  qed
  show ?case
    apply (rule typing_cpiI[where L="L |\<union>| ctx_dom H"])
    using domain body An_CPi.IH An_CPi.hyps An_CPi.prems
    apply (simp only: append_Cons append_Nil; (assumption | blast intro: ctx_dom_subset))+
    done
next
  case (An_CAbs G phi L a B)
  have domain: "AnnPropWff H phi"
    using An_CAbs.IH(1) An_CAbs.prems by blast
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Co phi) # H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Co phi) # H)"
      using An_CAbs.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_co)
    have inc: "set ((x,Co phi) # G) \<subseteq> set ((x,Co phi) # H)"
      using An_CAbs.prems by auto
    from An_CAbs.IH(2) An_CAbs.prems fresh ctx inc
    show "AnnTyping ((x,Co phi) # H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  show ?case
    apply (rule typing_cabsI[where L="L |\<union>| ctx_dom H"])
    using domain body An_CAbs.IH An_CAbs.hyps An_CAbs.prems
    apply (simp only: append_Cons append_Nil; (assumption | blast intro: ctx_dom_subset))+
    done
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have first_type: "AnnTyping H (a_Pi rho A1 B1) a_Star"
    by (rule An_PiCong.IH(3)[OF An_PiCong.prems(1,2)])
  have domain: "AnnTyping H A1 a_Star"
    using first_type by (elim typing_piE) assumption
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x,Tm A1) # H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Tm A1) # H)"
      using An_PiCong.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_tm)
    have inc: "set ((x,Tm A1) # G) \<subseteq> set ((x,Tm A1) # H)"
      using An_PiCong.prems by auto
    from An_PiCong.IH(2) An_PiCong.prems fresh ctx inc
    show "AnnDefEq ((x,Tm A1) # H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  note conditions = An_PiCong.prems
  let ?L = "L |\<union>| ctx_dom H"
  have first: "AnnDefEq H E g1 A1 A2" by (rule An_PiCong.IH(1)[OF conditions])
  have adjust: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))"
    using An_PiCong.hyps by auto
  show ?case
    by (rule eq_pi_congI[unfolded append_Cons append_Nil, OF first body adjust first_type An_PiCong.IH(4)[OF conditions(1,2)] An_PiCong.IH(5)[OF conditions(1,2)]])
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have domain: "AnnTyping H A1 a_Star"
    using An_AbsCong.IH(3) An_AbsCong.prems by blast
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x,Tm A1) # H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Tm A1) # H)"
      using An_AbsCong.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_tm)
    have inc: "set ((x,Tm A1) # G) \<subseteq> set ((x,Tm A1) # H)"
      using An_AbsCong.prems by auto
    from An_AbsCong.IH(2) An_AbsCong.prems fresh ctx inc
    show "AnnDefEq ((x,Tm A1) # H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  note conditions = An_AbsCong.prems
  let ?L = "L |\<union>| ctx_dom H"
  have first: "AnnDefEq H E g1 A1 A2" by (rule An_AbsCong.IH(1)[OF conditions])
  have adjust: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
    using An_AbsCong.hyps by auto
  have c1: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
    and c3: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
    using An_AbsCong.hyps by auto
  show ?case
    by (rule eq_abs_congI[unfolded append_Cons append_Nil, OF first body adjust domain An_AbsCong.IH(4)[OF conditions(1,2)] c1 c3 An_AbsCong.IH(5)[OF conditions(1,2)]])
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  have first_type: "AnnTyping H (a_CPi phi1 B1) a_Star"
    by (rule An_CPiCong.IH(3)[OF An_CPiCong.prems(1,2)])
  have domain: "AnnPropWff H phi1"
    using first_type by (elim typing_cpiE) assumption
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x,Co phi1) # H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Co phi1) # H)"
      using An_CPiCong.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_co)
    have inc: "set ((x,Co phi1) # G) \<subseteq> set ((x,Co phi1) # H)"
      using An_CPiCong.prems by auto
    from An_CPiCong.IH(2) An_CPiCong.prems fresh ctx inc
    show "AnnDefEq ((x,Co phi1) # H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  note conditions = An_CPiCong.prems
  let ?L = "L |\<union>| ctx_dom H"
  have first: "AnnIso H E g1 phi1 phi2" by (rule An_CPiCong.IH(1)[OF conditions])
  have adjust: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1))"
    using An_CPiCong.hyps by auto
  show ?case
    by (rule eq_cpi_congI[unfolded append_Cons append_Nil, OF first body adjust first_type An_CPiCong.IH(4)[OF conditions(1,2)] An_CPiCong.IH(5)[OF conditions(1,2)]])
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  have first_type: "AnnTyping H (a_CAbs phi1 a1) (a_CPi phi1 B1)"
    by (rule An_CAbsCong.IH(3)[OF An_CAbsCong.prems(1,2)])
  have domain: "AnnPropWff H phi1"
    using first_type by (elim typing_cabsE) assumption
  have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x,Co phi1) # H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
    have ctx: "AnnCtx ((x,Co phi1) # H)"
      using An_CAbsCong.prems domain fresh by (auto simp: fresh_ctx_iff intro: ctx_extend_co)
    have inc: "set ((x,Co phi1) # G) \<subseteq> set ((x,Co phi1) # H)"
      using An_CAbsCong.prems by auto
    from An_CAbsCong.IH(2) An_CAbsCong.prems fresh ctx inc
    show "AnnDefEq ((x,Co phi1) # H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))" by (simp only: append_Cons append_Nil) blast
  qed
  note conditions = An_CAbsCong.prems
  let ?L = "L |\<union>| ctx_dom H"
  have first: "AnnIso H E g1 phi1 phi2" by (rule An_CAbsCong.IH(1)[OF conditions])
  have adjust: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))"
    using An_CAbsCong.hyps by auto
  have types: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_dom_subset[OF conditions(2)])
  show ?case
    by (rule eq_cabs_congI[unfolded append_Cons append_Nil, OF first body adjust first_type An_CAbsCong.IH(4)[OF conditions(1,2)] An_CAbsCong.IH(5)[OF conditions(1,2)] An_CAbsCong.IH(6)[OF conditions(1,2) types]])next
  case An_Wff
  then show ?case by (meson ann_rules(1))
next
  case An_Star
  then show ?case by (meson ann_rules(2))
next
  case An_Var
  then show ?case by (meson ann_rules(3) subsetD fsubsetD)
next
  case An_App
  then show ?case by (meson ann_rules(6))
next
  case An_Conv
  then show ?case by (meson ann_rules(7) ctx_dom_subset)
next
  case An_CApp
  then show ?case by (meson ann_rules(10) ctx_dom_subset)
next
  case An_Fam
  then show ?case by (meson ann_rules(11))
next
  case An_PropCong
  then show ?case by (meson ann_rules(12))
next
  case An_CPiFst
  then show ?case by (meson ann_rules(13))
next
  case An_IsoSym
  then show ?case by (meson ann_rules(14))
next
  case An_IsoConv
  then show ?case by (meson ann_rules(15))
next
  case An_Assn
  then show ?case by (meson ann_rules(16) subsetD fsubsetD)
next
  case An_Refl
  then show ?case by (meson ann_rules(17))
next
  case An_EraseEq
  then show ?case by (meson ann_rules(18) ctx_dom_subset)
next
  case An_Sym
  then show ?case by (meson ann_rules(19) ctx_dom_subset)
next
  case An_Trans
  then show ?case by (meson ann_rules(20) ctx_dom_subset)
next
  case An_Beta
  then show ?case by (meson ann_rules(21))
next
  case An_AppCong
  then show ?case by (meson ann_rules(24) ctx_dom_subset)
next
  case An_PiFst
  then show ?case by (meson ann_rules(25))
next
  case An_PiSnd
  then show ?case by (meson ann_rules(26))
next
  case An_CAppCong
  then show ?case by (meson ann_rules(29) ctx_dom_subset)
next
  case An_CPiSnd
  then show ?case by (meson ann_rules(30) ctx_dom_subset)
next
  case An_Cast
  then show ?case by (meson ann_rules(31))
next
  case An_IsoSnd
  then show ?case by (meson ann_rules(32))
qed simp_all

lemma ann_binding_tm:
  "AnnCtx G \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> AnnTyping G A a_Star"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons b G)
  have tail: "AnnCtx G" using Cons.prems(1) by (rule ctx_tail)
  consider (here) "b = (x, Tm A)" | (there) "binds x (Tm A) G"
    using Cons.prems(2) by auto
  then have "AnnTyping G A a_Star"
  proof cases
    case here
    with Cons.prems(1) show ?thesis by (auto elim!: ctx_consE)
  next
    case there
    from Cons.IH[OF tail there] show ?thesis .
  qed
  then show "AnnTyping (b # G) A a_Star"
    by (rule ann_weaken(2)[OF _ Cons.prems(1)]) auto
qed

lemmas value_uabs_irrelI = Value_UAbsIrrel
lemmas value_abs_irrelI = Value_AbsIrrel

lemma erase_open_tm:
  "erase_tm (open_tm_wrt_tm_rec k u a) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm a)"
  "erase_brs (open_brs_wrt_tm_rec k u bs) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs bs)"
  "(c::co) = c"
  "erase_constraint (open_constraint_wrt_tm_rec k u phi) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint phi)"
  apply (induction a and bs and c and phi arbitrary: k and k and  and k rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto split: if_splits)
  apply (case_tac x2; simp_all)
  done

lemma erase_open_co:
  "erase_tm (open_tm_wrt_co_rec k g a) = erase_tm a"
  "erase_brs (open_brs_wrt_co_rec k g bs) = erase_brs bs"
  "(c::co) = c"
  "erase_constraint (open_constraint_wrt_co_rec k g phi) = erase_constraint phi"
  apply (induction a and bs and c and phi arbitrary: k and k and  and k rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto split: if_splits)
  apply (case_tac x2; simp_all)
  done

lemma erase_subst:
  "erase_tm (subst_tm z u g a) = subst_tm z (erase_tm u) (g_Var_f z) (erase_tm a)"
  "erase_brs (subst_brs z u g bs) = subst_brs z (erase_tm u) (g_Var_f z) (erase_brs bs)"
  "(c::co) = c"
  "erase_constraint (subst_constraint z u g phi) = subst_constraint z (erase_tm u) (g_Var_f z) (erase_constraint phi)"
  apply (induction a and bs and c and phi rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto split: if_splits)
  apply (case_tac x2; simp_all)
  done

lemma subst_scope:
  "scope_tm m n a \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_tm m n (subst_tm z u g a)"
  "scope_brs m n bs \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_brs m n (subst_brs z u g bs)"
  "scope_co m n g1 \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_co m n (subst_co z u g g1)"
  "scope_constraint m n phi \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> scope_constraint m n (subst_constraint z u g phi)"
  by (induction a and bs and g1 and phi arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: scope_mono)

lemma subst_fv_tm:
  "y \<noteq> z \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow> y |\<notin>| fv_tm_tm_co g \<Longrightarrow> y |\<notin>| fv_tm_tm_tm a \<Longrightarrow> y |\<notin>| fv_tm_tm_tm (subst_tm z u g a)"
  "y \<noteq> z \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow> y |\<notin>| fv_tm_tm_co g \<Longrightarrow> y |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> y |\<notin>| fv_tm_tm_brs (subst_brs z u g bs)"
  "y \<noteq> z \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow> y |\<notin>| fv_tm_tm_co g \<Longrightarrow> y |\<notin>| fv_tm_tm_co g1 \<Longrightarrow> y |\<notin>| fv_tm_tm_co (subst_co z u g g1)"
  "y \<noteq> z \<Longrightarrow> y |\<notin>| fv_tm_tm_tm u \<Longrightarrow> y |\<notin>| fv_tm_tm_co g \<Longrightarrow> y |\<notin>| fv_tm_tm_constraint phi \<Longrightarrow> y |\<notin>| fv_tm_tm_constraint (subst_constraint z u g phi)"
  by (induction a and bs and g1 and phi rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemma fv_open_tm_subset:
  "y |\<in>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) \<Longrightarrow> y |\<in>| fv_tm_tm_tm a \<or> y |\<in>| fv_tm_tm_tm u"
  "y |\<in>| fv_tm_tm_brs (open_brs_wrt_tm_rec k u bs) \<Longrightarrow> y |\<in>| fv_tm_tm_brs bs \<or> y |\<in>| fv_tm_tm_tm u"
  "y |\<in>| fv_tm_tm_co (open_co_wrt_tm_rec k u g) \<Longrightarrow> y |\<in>| fv_tm_tm_co g \<or> y |\<in>| fv_tm_tm_tm u"
  "y |\<in>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u phi) \<Longrightarrow> y |\<in>| fv_tm_tm_constraint phi \<or> y |\<in>| fv_tm_tm_tm u"
  by (induction a and bs and g and phi arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto split: if_splits)

lemma fv_open_tm_superset:
  "y |\<in>| fv_tm_tm_tm a \<Longrightarrow> y |\<in>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u a)"
  "y |\<in>| fv_tm_tm_brs bs \<Longrightarrow> y |\<in>| fv_tm_tm_brs (open_brs_wrt_tm_rec k u bs)"
  "y |\<in>| fv_tm_tm_co g \<Longrightarrow> y |\<in>| fv_tm_tm_co (open_co_wrt_tm_rec k u g)"
  "y |\<in>| fv_tm_tm_constraint phi \<Longrightarrow> y |\<in>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u phi)"
  by (induction a and bs and g and phi arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto split: if_splits)

lemma fv_open_tm_unused:
  "z |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm_rec k (a_Var_f z) a) \<Longrightarrow> fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) = fv_tm_tm_tm a"
  "z |\<notin>| fv_tm_tm_brs (open_brs_wrt_tm_rec k (a_Var_f z) bs) \<Longrightarrow> fv_tm_tm_brs (open_brs_wrt_tm_rec k u bs) = fv_tm_tm_brs bs"
  "z |\<notin>| fv_tm_tm_co (open_co_wrt_tm_rec k (a_Var_f z) g) \<Longrightarrow> fv_tm_tm_co (open_co_wrt_tm_rec k u g) = fv_tm_tm_co g"
  "z |\<notin>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k (a_Var_f z) phi) \<Longrightarrow> fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u phi) = fv_tm_tm_constraint phi"
  by (induction a and bs and g and phi arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: fset_eqI split: if_splits)

lemma subst_lc:
  "lc_tm u \<Longrightarrow> lc_co g \<Longrightarrow> lc_tm a \<Longrightarrow> lc_tm (subst_tm z u g a)"
  "lc_tm u \<Longrightarrow> lc_co g \<Longrightarrow> lc_co h \<Longrightarrow> lc_co (subst_co z u g h)"
  "lc_tm u \<Longrightarrow> lc_co g \<Longrightarrow> lc_constraint phi \<Longrightarrow> lc_constraint (subst_constraint z u g phi)"
  using subst_scope lc_scope scope_lc by metis+

lemma subst_value:
  "CoercedValue a \<Longrightarrow> lc_tm u \<Longrightarrow> lc_co g \<Longrightarrow> CoercedValue (subst_tm z u g a)"
  "Value a \<Longrightarrow> lc_tm u \<Longrightarrow> lc_co g \<Longrightarrow> Value (subst_tm z u g a)"
  "value_type a \<Longrightarrow> True"
proof (induction rule: CoercedValue_Value_value_type.inducts)
  case (Value_UAbsIrrel L a)
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule value_uabs_irrelI[where L="finsert z L"])
    using Value_UAbsIrrel by (auto simp: subst_open_tm lc_scope)
next
  case (Value_AbsIrrel A L a)
  then show ?case
    apply (simp only: subst_tm.simps)
    apply (rule value_abs_irrelI[where L="finsert z L"])
     apply (meson subst_lc)
    by (auto simp: subst_open_tm lc_scope)
next
  case (Value_Pi A rho B)
  have whole: "lc_tm (subst_tm z u g (a_Pi rho A B))"
    by (rule subst_lc(1)[OF Value_Pi.prems Value_Pi.hyps(2)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(4))
    using whole Value_Pi by (auto intro: subst_lc)
next
  case (Value_CPi phi B)
  have whole: "lc_tm (subst_tm z u g (a_CPi phi B))"
    by (rule subst_lc(1)[OF Value_CPi.prems Value_CPi.hyps(2)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(5))
    using whole Value_CPi by (auto intro: subst_lc)
next
  case (Value_AbsRel A a)
  have whole: "lc_tm (subst_tm z u g (a_Abs Rel A a))"
    by (rule subst_lc(1)[OF Value_AbsRel.prems Value_AbsRel.hyps(2)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(6))
    using whole Value_AbsRel by (auto intro: subst_lc)
next
  case (Value_UAbsRel a)
  have whole: "lc_tm (subst_tm z u g (a_UAbs Rel a))"
    by (rule subst_lc(1)[OF Value_UAbsRel.prems Value_UAbsRel.hyps(1)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(7))
    using whole Value_UAbsRel by (auto intro: subst_lc)
next
  case (Value_CAbs phi a)
  have whole: "lc_tm (subst_tm z u g (a_CAbs phi a))"
    by (rule subst_lc(1)[OF Value_CAbs.prems Value_CAbs.hyps(2)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(10))
    using whole Value_CAbs by (auto intro: subst_lc)
next
  case (Value_UCAbs a)
  have whole: "lc_tm (subst_tm z u g (a_UCAbs a))"
    by (rule subst_lc(1)[OF Value_UCAbs.prems Value_UCAbs.hyps(1)])
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule CoercedValue_Value_value_type.intros(11))
    using whole Value_UCAbs by (auto intro: subst_lc)
qed (auto intro: subst_lc CoercedValue_Value_value_type.intros)

lemmas beta_appI = Beta_AppAbs and beta_cappI = Beta_CAppCAbs and beta_axiomI = Beta_Axiom

lemma subst_beta:
  assumes step: "Beta a b" and lc: "lc_tm u" "lc_co g"
  shows "Beta (subst_tm z u g a) (subst_tm z u g b)"
  using step
proof cases
  case (Beta_AppAbs v rho body)
  have sc: "lc_tm (subst_tm z u g v)" using lc Beta_AppAbs by (auto intro: subst_lc)
  have "Value (subst_tm z u g (a_UAbs rho body))"
    using lc Beta_AppAbs by (meson subst_value(2))
  with sc Beta_AppAbs lc show ?thesis
    by (simp add: subst_open_tm lc_scope beta_appI)
next
  case (Beta_CAppCAbs body)
  have "lc_tm (subst_tm z u g (a_UCAbs body))"
    using lc Beta_CAppCAbs by (meson subst_lc(1))
  with Beta_CAppCAbs lc show ?thesis
    by (simp add: subst_open_co lc_scope beta_cappI)
next
  case Beta_Axiom
  have ax: "Beta (a_Fam Fix) (erase_tm FixDef)"
    by (rule beta_axiomI[of Fix "erase_tm FixDef" "erase_tm FixTy"])
       (simp add: an_toplevel_def toplevel_def erase_sig_def)
  from Beta_Axiom ax show ?thesis
    by (auto simp: an_toplevel_def toplevel_def erase_sig_def FixDef_def)
qed

lemma scope_tm_co_extend: "scope_tm m 0 a \<Longrightarrow> scope_tm m (Suc 0) a"
  by (rule scope_mono(1)[OF _ le_refl zero_le])

lemma erase_scope:
  "scope_tm m n a \<Longrightarrow> scope_tm m 0 (erase_tm a)"
  "scope_brs m n bs \<Longrightarrow> scope_brs m 0 (erase_brs bs)"
  "(g::co) = g"
  "scope_constraint m n phi \<Longrightarrow> scope_constraint m 0 (erase_constraint phi)"
  apply (induction a and bs and g and phi arbitrary: m n and m n and and m n
      rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply (auto intro: scope_tm_co_extend)
  apply (case_tac x2; simp_all)
  done

lemma erase_lc: "lc_tm a \<Longrightarrow> lc_tm (erase_tm a)"
  by (meson erase_scope(1) lc_scope scope_lc)

lemma subst_rho:
  assumes rho: "RhoCheck rho x (erase_tm a)"
    and fresh: "x \<noteq> z" "x |\<notin>| fv_tm_tm_tm (erase_tm u)"
  shows "RhoCheck rho x (erase_tm (subst_tm z u g a))"
proof (cases rho)
  case Rel
  then show ?thesis by (simp add: Rho_Rel)
next
  case Irrel
  with rho have "x |\<notin>| fv_tm_tm_tm (erase_tm a)" by (cases rule: RhoCheck.cases) auto
  from subst_fv_tm(1)[OF fresh _ this, of "g_Var_f z"]
  have "x |\<notin>| fv_tm_tm_tm (erase_tm (subst_tm z u g a))"
    by (simp add: erase_subst)
  with Irrel show ?thesis by (simp add: Rho_IrrRel)
qed

definition subst_avail :: "nat \<Rightarrow> available_props \<Rightarrow> available_props \<Rightarrow> available_props" where
  "subst_avail z E D = (if z |\<in>| D then (D |-| {|z|}) |\<union>| E else D)"

lemma subst_avail_insert [simp]:
  "x \<noteq> z \<Longrightarrow> subst_avail z E (finsert x D) = finsert x (subst_avail z E D)"
  by (auto simp: subst_avail_def intro: fset_eqI)

lemma subst_avail_mono:
  "D |\<subseteq>| F \<Longrightarrow> subst_avail z E D |\<subseteq>| subst_avail z E F"
  by (auto simp: subst_avail_def fsubset_iff)

lemma subst_avail_singleton [simp]:
  "subst_avail z E {|z|} = E"
  "x \<noteq> z \<Longrightarrow> subst_avail z E {|x|} = {|x|}"
  by (simp_all add: subst_avail_def)

definition subst_context where
  "subst_context z u g E G H \<longleftrightarrow>
    AnnCtx H \<and> scope_tm 0 0 u \<and> scope_co 0 0 g \<and>
    ctx_dom H = subst_avail z E (ctx_dom G) \<and>
    (\<forall>x A. binds x (Tm A) G \<longrightarrow>
      AnnTyping H (subst_tm z u g (a_Var_f x)) (subst_tm z u g A)) \<and>
    (\<forall>c a b A. binds c (Co (Eq a b A)) G \<longrightarrow>
      AnnDefEq H (subst_avail z E {|c|}) (subst_co z u g (g_Var_f c))
        (subst_tm z u g a) (subst_tm z u g b))"

lemma subst_contextD:
  "subst_context z u g E G H \<Longrightarrow> AnnCtx H"
  "subst_context z u g E G H \<Longrightarrow> scope_tm 0 0 u"
  "subst_context z u g E G H \<Longrightarrow> scope_co 0 0 g"
  "subst_context z u g E G H \<Longrightarrow> subst_avail z E (ctx_dom G) = ctx_dom H"
  by (simp_all add: subst_context_def)

fun subst_sort where
  "subst_sort z u g (Tm A) = Tm (subst_tm z u g A)"
| "subst_sort z u g (Co phi) = Co (subst_constraint z u g phi)"

lemma subst_avail_empty [simp]: "subst_avail z E {||} = {||}"
  by (simp add: subst_avail_def)

lemma subst_context_extend:
  assumes ctx: "subst_context z u g E G H"
    and fresh: "x \<noteq> z"
    and ext: "AnnCtx ((x, subst_sort z u g s) # H)"
  shows "subst_context z u g E ((x,s) # G) ((x,subst_sort z u g s) # H)"
proof -
  let ?J = "(x, subst_sort z u g s) # H"
  have dom: "ctx_dom ?J = subst_avail z E (ctx_dom ((x,s) # G))"
    by (simp only: ctx_dom_cons subst_avail_insert[OF fresh] subst_contextD(4)[OF ctx])
  have old_t: "AnnTyping ?J (subst_tm z u g (a_Var_f y)) (subst_tm z u g T)"
    if bind: "binds y (Tm T) G" for y T
  proof -
    have "AnnTyping H (subst_tm z u g (a_Var_f y)) (subst_tm z u g T)"
      using bind ctx unfolding subst_context_def by blast
    then show ?thesis by (rule ann_weaken(2)[OF _ ext]) auto
  qed
  have old_c: "AnnDefEq ?J (subst_avail z E {|c|}) (subst_co z u g (g_Var_f c))
      (subst_tm z u g a) (subst_tm z u g b)"
    if bind: "binds c (Co (Eq a b A)) G" for c a b A
  proof -
    have "AnnDefEq H (subst_avail z E {|c|}) (subst_co z u g (g_Var_f c))
      (subst_tm z u g a) (subst_tm z u g b)"
      using bind ctx unfolding subst_context_def by blast
    then show ?thesis by (rule ann_weaken(4)[OF _ ext]) auto
  qed
  have here_tm:
    "s = Tm A \<Longrightarrow> AnnTyping ?J (subst_tm z u g (a_Var_f x)) (subst_tm z u g A)" for A
    using ext fresh by (auto intro!: An_Var)
  have here_co: "s = Co (Eq a b A) \<Longrightarrow>
    AnnDefEq ?J (subst_avail z E {|x|}) (subst_co z u g (g_Var_f x))
      (subst_tm z u g a) (subst_tm z u g b)" for a b A
    using ext fresh by (auto intro!: An_Assn)
  show ?thesis
    unfolding subst_context_def
    using dom ext subst_contextD(2,3)[OF ctx] here_tm here_co old_t old_c
    by (auto simp only: list.set prod.inject mem_Collect_eq)
qed

lemma subst_context_tm:
  assumes "subst_context z u g E G H" "x \<noteq> z" "x |\<notin>| ctx_dom H"
    "AnnTyping H (subst_tm z u g A) a_Star"
  shows "subst_context z u g E ((x,Tm A) # G) ((x,Tm (subst_tm z u g A)) # H)"
  using subst_context_extend[OF assms(1,2), of "Tm A"] assms(3,4) subst_contextD(1)[OF assms(1)]
  by (auto intro: ctx_extend_tm)

lemma subst_context_co:
  assumes "subst_context z u g E G H" "c \<noteq> z" "c |\<notin>| ctx_dom H"
    "AnnPropWff H (subst_constraint z u g phi)"
  shows "subst_context z u g E ((c,Co phi) # G) ((c,Co (subst_constraint z u g phi)) # H)"
  using subst_context_extend[OF assms(1,2), of "Co phi"] assms(3,4) subst_contextD(1)[OF assms(1)]
  by (auto intro: ctx_extend_co)

lemma subst_context_assn:
  assumes relation: "subst_context z u g E G H"
    and binding: "binds c (Co (Eq a b A)) G" "c |\<in>| D"
  shows "AnnDefEq H (subst_avail z E D) (subst_co z u g (g_Var_f c))
        (subst_tm z u g a) (subst_tm z u g b)"
proof -
  have first: "AnnDefEq H (subst_avail z E {|c|}) (subst_co z u g (g_Var_f c))
        (subst_tm z u g a) (subst_tm z u g b)"
    using relation binding(1) unfolding subst_context_def by blast
  have inc: "subst_avail z E {|c|} |\<subseteq>| subst_avail z E D"
    using binding(2) by (auto intro!: subst_avail_mono fsubsetI)
  show ?thesis by (rule ann_weaken(4)[OF first subst_contextD(1)[OF relation] subset_refl inc])
qed

lemma subst_context_var:
  "subst_context z u g E G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow>
     AnnTyping H (subst_tm z u g (a_Var_f x)) (subst_tm z u g A)"
  unfolding subst_context_def by blast

lemma ann_subst:
  "AnnPropWff G phi \<Longrightarrow> subst_context z u g E G H \<Longrightarrow>
    AnnPropWff H (subst_constraint z u g phi)"
  "AnnTyping G a A \<Longrightarrow> subst_context z u g E G H \<Longrightarrow>
    AnnTyping H (subst_tm z u g a) (subst_tm z u g A)"
  "AnnIso G D h phi1 phi2 \<Longrightarrow> subst_context z u g E G H \<Longrightarrow>
    AnnIso H (subst_avail z E D) (subst_co z u g h) (subst_constraint z u g phi1) (subst_constraint z u g phi2)"
  "AnnDefEq G D h a b \<Longrightarrow> subst_context z u g E G H \<Longrightarrow>
    AnnDefEq H (subst_avail z E D) (subst_co z u g h) (subst_tm z u g a) (subst_tm z u g b)"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction arbitrary: H and H and H and H rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_Pi.prems]
  have domain: "AnnTyping H (subst_tm z u g A) a_Star" using An_Pi.IH(2)[OF An_Pi.prems] by simp
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ((x,Tm (subst_tm z u g A)) # H) (open_tm_wrt_tm (subst_tm z u g B) (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Tm A) # G) ((x,Tm (subst_tm z u g A)) # H)"
      using An_Pi.prems fresh domain by (auto intro: subst_context_tm simp: fresh_ctx_iff)
    have "AnnTyping ((x,Tm (subst_tm z u g A)) # H) (subst_tm z u g (open_tm_wrt_tm B (a_Var_f x))) (subst_tm z u g a_Star)"
      using cx An_Pi.IH(1) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnTyping ((x,Tm (subst_tm z u g A)) # H) (open_tm_wrt_tm (subst_tm z u g B) (a_Var_f x)) a_Star"
      using fresh by (simp add: subst_open_tm local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule typing_piI[unfolded append_Cons append_Nil, OF body domain])
next
  case (An_Abs G A L a B rho)
  let ?L = "finsert z (L |\<union>| ctx_dom H |\<union>| fv_tm_tm_tm (erase_tm u))"
  note local_scope = subst_contextD(2,3)[OF An_Abs.prems]
  have domain: "AnnTyping H (subst_tm z u g A) a_Star" using An_Abs.IH(1)[OF An_Abs.prems] by simp
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ((x,Tm (subst_tm z u g A)) # H) (open_tm_wrt_tm (subst_tm z u g a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B) (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Tm A) # G) ((x,Tm (subst_tm z u g A)) # H)"
      using An_Abs.prems fresh domain by (auto intro: subst_context_tm simp: fresh_ctx_iff)
    have "AnnTyping ((x,Tm (subst_tm z u g A)) # H) (subst_tm z u g (open_tm_wrt_tm a (a_Var_f x))) (subst_tm z u g (open_tm_wrt_tm B (a_Var_f x)))"
      using cx An_Abs.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnTyping ((x,Tm (subst_tm z u g A)) # H) (open_tm_wrt_tm (subst_tm z u g a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B) (a_Var_f x))"
      using fresh by (simp add: subst_open_tm local_scope)
  qed
  have rho0: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g a) (a_Var_f x)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have original: "RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
      using An_Abs.hyps fresh by blast
    from subst_rho[where z=z and u=u and g=g, OF original] fresh show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g a) (a_Var_f x)))"
      by (auto simp: subst_open_tm local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule typing_absI[unfolded append_Cons append_Nil, OF domain body rho0])
next
  case (An_CPi G phi L B)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_CPi.prems]
  have domain: "AnnPropWff H (subst_constraint z u g phi)" using An_CPi.IH(1)[OF An_CPi.prems] by simp
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (open_tm_wrt_co (subst_tm z u g B) (g_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Co phi) # G) ((x,Co (subst_constraint z u g phi)) # H)"
      using An_CPi.prems fresh domain by (auto intro: subst_context_co simp: fresh_ctx_iff)
    have "AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (subst_tm z u g (open_tm_wrt_co B (g_Var_f x))) (subst_tm z u g a_Star)"
      using cx An_CPi.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (open_tm_wrt_co (subst_tm z u g B) (g_Var_f x)) a_Star"
      using fresh by (simp add: subst_open_co local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule typing_cpiI[unfolded append_Cons append_Nil, OF domain body])
next
  case (An_CAbs G phi L a B)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_CAbs.prems]
  have domain: "AnnPropWff H (subst_constraint z u g phi)" using An_CAbs.IH(1)[OF An_CAbs.prems] by simp
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (open_tm_wrt_co (subst_tm z u g a) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B) (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Co phi) # G) ((x,Co (subst_constraint z u g phi)) # H)"
      using An_CAbs.prems fresh domain by (auto intro: subst_context_co simp: fresh_ctx_iff)
    have "AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (subst_tm z u g (open_tm_wrt_co a (g_Var_f x))) (subst_tm z u g (open_tm_wrt_co B (g_Var_f x)))"
      using cx An_CAbs.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnTyping ((x,Co (subst_constraint z u g phi)) # H) (open_tm_wrt_co (subst_tm z u g a) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B) (g_Var_f x))"
      using fresh by (simp add: subst_open_co local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule typing_cabsI[unfolded append_Cons append_Nil, OF domain body])
next
  case (An_PiCong G D k A1 A2 L h B1 B2 B3 rho)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_PiCong.prems]
  have ty: "AnnTyping H (subst_tm z u g (a_Pi rho A1 B1)) (a_Star)" using An_PiCong.IH(3)[OF An_PiCong.prems] by simp
  have domain: "AnnTyping H (subst_tm z u g A1) a_Star" using ty by (simp only: subst_tm.simps; elim typing_piE) assumption
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (open_co_wrt_tm (subst_co z u g h) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B2) (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Tm A1) # G) ((x,Tm (subst_tm z u g A1)) # H)"
      using An_PiCong.prems fresh domain by (auto intro: subst_context_tm simp: fresh_ctx_iff)
    have "AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (subst_co z u g (open_co_wrt_tm h (a_Var_f x))) (subst_tm z u g (open_tm_wrt_tm B1 (a_Var_f x))) (subst_tm z u g (open_tm_wrt_tm B2 (a_Var_f x)))"
      using cx An_PiCong.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (open_co_wrt_tm (subst_co z u g h) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g B2) (a_Var_f x))"
      using fresh by (simp add: subst_open_tm local_scope)
  qed
  have first: "AnnDefEq H (subst_avail z E D) (subst_co z u g k) (subst_tm z u g A1) (subst_tm z u g A2)"
    by (rule An_PiCong.IH(1)[OF An_PiCong.prems])
  have adjusted: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_tm (subst_tm z u g B3) (a_Var_f x) = open_tm_wrt_tm (subst_tm z u g B2) (a_Conv (a_Var_f x) (g_Sym (subst_co z u g k)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym k))"
      using An_PiCong.hyps fresh by blast
    from arg_cong[where f="subst_tm z u g", OF this] fresh
    show "open_tm_wrt_tm (subst_tm z u g B3) (a_Var_f x) = open_tm_wrt_tm (subst_tm z u g B2) (a_Conv (a_Var_f x) (g_Sym (subst_co z u g k)))" by (simp add: subst_open_tm local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule eq_pi_congI[unfolded append_Cons append_Nil, OF first body adjusted ty[unfolded subst_tm.simps] An_PiCong.IH(4)[OF An_PiCong.prems, simplified] An_PiCong.IH(5)[OF An_PiCong.prems, simplified]])
next
  case (An_AbsCong G D k A1 A2 L h b1 b2 b3 rho B)
  let ?L = "finsert z (L |\<union>| ctx_dom H |\<union>| fv_tm_tm_tm (erase_tm u))"
  note local_scope = subst_contextD(2,3)[OF An_AbsCong.prems]
  have domain: "AnnTyping H (subst_tm z u g A1) a_Star" using An_AbsCong.IH(3)[OF An_AbsCong.prems] by simp
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (open_co_wrt_tm (subst_co z u g h) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g b2) (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Tm A1) # G) ((x,Tm (subst_tm z u g A1)) # H)"
      using An_AbsCong.prems fresh domain by (auto intro: subst_context_tm simp: fresh_ctx_iff)
    have "AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (subst_co z u g (open_co_wrt_tm h (a_Var_f x))) (subst_tm z u g (open_tm_wrt_tm b1 (a_Var_f x))) (subst_tm z u g (open_tm_wrt_tm b2 (a_Var_f x)))"
      using cx An_AbsCong.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnDefEq ((x,Tm (subst_tm z u g A1)) # H) (subst_avail z E D) (open_co_wrt_tm (subst_co z u g h) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm z u g b2) (a_Var_f x))"
      using fresh by (simp add: subst_open_tm local_scope)
  qed
  have rho0: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g b1) (a_Var_f x)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have original: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
      using An_AbsCong.hyps fresh by blast
    from subst_rho[where z=z and u=u and g=g, OF original] fresh show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g b1) (a_Var_f x)))"
      by (auto simp: subst_open_tm local_scope)
  qed
  have rho1: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g b3) (a_Var_f x)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have original: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
      using An_AbsCong.hyps fresh by blast
    from subst_rho[where z=z and u=u and g=g, OF original] fresh show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm z u g b3) (a_Var_f x)))"
      by (auto simp: subst_open_tm local_scope)
  qed
  have first: "AnnDefEq H (subst_avail z E D) (subst_co z u g k) (subst_tm z u g A1) (subst_tm z u g A2)"
    by (rule An_AbsCong.IH(1)[OF An_AbsCong.prems])
  have adjusted: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_tm (subst_tm z u g b3) (a_Var_f x) = open_tm_wrt_tm (subst_tm z u g b2) (a_Conv (a_Var_f x) (g_Sym (subst_co z u g k)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym k))"
      using An_AbsCong.hyps fresh by blast
    from arg_cong[where f="subst_tm z u g", OF this] fresh
    show "open_tm_wrt_tm (subst_tm z u g b3) (a_Var_f x) = open_tm_wrt_tm (subst_tm z u g b2) (a_Conv (a_Var_f x) (g_Sym (subst_co z u g k)))" by (simp add: subst_open_tm local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule eq_abs_congI[unfolded append_Cons append_Nil, OF first body adjusted domain An_AbsCong.IH(4)[OF An_AbsCong.prems, simplified] rho0 rho1 An_AbsCong.IH(5)[OF An_AbsCong.prems, simplified]])
next
  case (An_CPiCong G D k phi1 phi2 L h B1 B2 B3)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_CPiCong.prems]
  have ty: "AnnTyping H (subst_tm z u g (a_CPi phi1 B1)) (a_Star)" using An_CPiCong.IH(3)[OF An_CPiCong.prems] by simp
  have domain: "AnnPropWff H (subst_constraint z u g phi1)" using ty by (simp only: subst_tm.simps; elim typing_cpiE) assumption
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (open_co_wrt_co (subst_co z u g h) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B1) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B2) (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Co phi1) # G) ((x,Co (subst_constraint z u g phi1)) # H)"
      using An_CPiCong.prems fresh domain by (auto intro: subst_context_co simp: fresh_ctx_iff)
    have "AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (subst_co z u g (open_co_wrt_co h (g_Var_f x))) (subst_tm z u g (open_tm_wrt_co B1 (g_Var_f x))) (subst_tm z u g (open_tm_wrt_co B2 (g_Var_f x)))"
      using cx An_CPiCong.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (open_co_wrt_co (subst_co z u g h) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B1) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g B2) (g_Var_f x))"
      using fresh by (simp add: subst_open_co local_scope)
  qed
  have first: "AnnIso H (subst_avail z E D) (subst_co z u g k) (subst_constraint z u g phi1) (subst_constraint z u g phi2)"
    by (rule An_CPiCong.IH(1)[OF An_CPiCong.prems])
  have adjusted: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_co (subst_tm z u g B3) (g_Var_f x) = open_tm_wrt_co (subst_tm z u g B2) (g_Cast (g_Var_f x) (g_Sym (subst_co z u g k)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym k))"
      using An_CPiCong.hyps fresh by blast
    from arg_cong[where f="subst_tm z u g", OF this] fresh
    show "open_tm_wrt_co (subst_tm z u g B3) (g_Var_f x) = open_tm_wrt_co (subst_tm z u g B2) (g_Cast (g_Var_f x) (g_Sym (subst_co z u g k)))" by (simp add: subst_open_co local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule eq_cpi_congI[unfolded append_Cons append_Nil, OF first body adjusted ty[unfolded subst_tm.simps] An_CPiCong.IH(4)[OF An_CPiCong.prems, simplified] An_CPiCong.IH(5)[OF An_CPiCong.prems, simplified]])
next
  case (An_CAbsCong G D k phi1 phi2 L h a1 a2 a3 B1 B B2 h4)
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note local_scope = subst_contextD(2,3)[OF An_CAbsCong.prems]
  have ty: "AnnTyping H (subst_tm z u g (a_CAbs phi1 a1)) (subst_tm z u g (a_CPi phi1 B1))" using An_CAbsCong.IH(3)[OF An_CAbsCong.prems] by simp
  have domain: "AnnPropWff H (subst_constraint z u g phi1)" using ty by (simp only: subst_tm.simps; elim typing_cabsE) assumption
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (open_co_wrt_co (subst_co z u g h) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g a1) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g a2) (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have cx: "subst_context z u g E ((x,Co phi1) # G) ((x,Co (subst_constraint z u g phi1)) # H)"
      using An_CAbsCong.prems fresh domain by (auto intro: subst_context_co simp: fresh_ctx_iff)
    have "AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (subst_co z u g (open_co_wrt_co h (g_Var_f x))) (subst_tm z u g (open_tm_wrt_co a1 (g_Var_f x))) (subst_tm z u g (open_tm_wrt_co a2 (g_Var_f x)))"
      using cx An_CAbsCong.IH(2) fresh by (simp only: append_Cons append_Nil) blast
    then show "AnnDefEq ((x,Co (subst_constraint z u g phi1)) # H) (subst_avail z E D) (open_co_wrt_co (subst_co z u g h) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g a1) (g_Var_f x)) (open_tm_wrt_co (subst_tm z u g a2) (g_Var_f x))"
      using fresh by (simp add: subst_open_co local_scope)
  qed
  have first: "AnnIso H (subst_avail z E D) (subst_co z u g k) (subst_constraint z u g phi1) (subst_constraint z u g phi2)"
    by (rule An_CAbsCong.IH(1)[OF An_CAbsCong.prems])
  have adjusted: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_co (subst_tm z u g a3) (g_Var_f x) = open_tm_wrt_co (subst_tm z u g a2) (g_Cast (g_Var_f x) (g_Sym (subst_co z u g k)))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym k))"
      using An_CAbsCong.hyps fresh by blast
    from arg_cong[where f="subst_tm z u g", OF this] fresh
    show "open_tm_wrt_co (subst_tm z u g a3) (g_Var_f x) = open_tm_wrt_co (subst_tm z u g a2) (g_Cast (g_Var_f x) (g_Sym (subst_co z u g k)))" by (simp add: subst_open_co local_scope)
  qed
  show ?case unfolding subst_tm.simps subst_co.simps
    by (rule eq_cabs_congI[unfolded append_Cons append_Nil, OF first body adjusted ty[unfolded subst_tm.simps] An_CAbsCong.IH(4)[OF An_CAbsCong.prems, simplified] An_CAbsCong.IH(5)[OF An_CAbsCong.prems, simplified] An_CAbsCong.IH(6)[OF An_CAbsCong.prems, simplified subst_contextD(4)[OF An_CAbsCong.prems], unfolded subst_tm.simps]])
next
  case (An_Wff G a A b B)
  note mapped = An_Wff.IH[OF An_Wff.prems]
  have same: "erase_tm (subst_tm z u g A) = erase_tm (subst_tm z u g B)"
    using An_Wff.hyps by (simp add: erase_subst)
  from ann_rules(1)[OF mapped same] show ?case by simp
next
  case An_Star
  then show ?case by (auto intro: subst_contextD(1) ann_rules(2))
next
  case An_Var
  then show ?case by (meson subst_context_var)
next
  case An_Assn
  then show ?case by (meson subst_context_assn)
next
  case An_Fam
  then show ?case
    by (auto simp: an_toplevel_def FixTy_def intro: subst_contextD(1) ann_rules(11))
next
  case (An_EraseEq G a A b B h D)
  note mapped = An_EraseEq.IH[OF An_EraseEq.prems, simplified subst_contextD(4)[OF An_EraseEq.prems]]
  have same: "erase_tm (subst_tm z u g a) = erase_tm (subst_tm z u g b)"
    using An_EraseEq.hyps by (simp add: erase_subst)
  from ann_rules(18)[OF mapped(1,2) same mapped(3)] show ?case by simp
next
  case (An_IsoConv G D h A B a1 a2 a1' a2')
  note mapped = An_IsoConv.IH[OF An_IsoConv.prems, unfolded subst_constraint.simps]
  have same:
    "erase_tm (subst_tm z u g a1) = erase_tm (subst_tm z u g a1')"
    "erase_tm (subst_tm z u g a2) = erase_tm (subst_tm z u g a2')"
    using An_IsoConv.hyps by (simp add: erase_subst)+
  from ann_rules(15)[OF mapped same] show ?case by simp
next
  case (An_Beta G a1 B0 a2 B1 D)
  note mapped = An_Beta.IH[OF An_Beta.prems]
  have same: "erase_tm (subst_tm z u g B0) = erase_tm (subst_tm z u g B1)"
    using An_Beta.hyps by (simp add: erase_subst)
  have red: "Beta (erase_tm (subst_tm z u g a1)) (erase_tm (subst_tm z u g a2))"
    using An_Beta.hyps subst_contextD(2)[OF An_Beta.prems]
    unfolding erase_subst by (meson subst_beta scope_lc(1) erase_lc lc_g_Var_f)
  from ann_rules(21)[OF mapped same red] show ?case by simp
next
  case An_App
  note mapped = An_App.IH[OF An_App.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_App.prems]]
  from ann_rules(6)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_App.prems])
next
  case An_Conv
  note mapped = An_Conv.IH[OF An_Conv.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_Conv.prems]]
  from ann_rules(7)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_Conv.prems])
next
  case An_CApp
  note mapped = An_CApp.IH[OF An_CApp.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_CApp.prems]]
  from ann_rules(10)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_CApp.prems])
next
  case An_PropCong
  note mapped = An_PropCong.IH[OF An_PropCong.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_PropCong.prems]]
  from ann_rules(12)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_PropCong.prems])
next
  case An_CPiFst
  note mapped = An_CPiFst.IH[OF An_CPiFst.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_CPiFst.prems]]
  from ann_rules(13)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_CPiFst.prems])
next
  case An_IsoSym
  note mapped = An_IsoSym.IH[OF An_IsoSym.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_IsoSym.prems]]
  from ann_rules(14)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_IsoSym.prems])
next
  case An_Refl
  note mapped = An_Refl.IH[OF An_Refl.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_Refl.prems]]
  from ann_rules(17)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_Refl.prems])
next
  case An_Sym
  note mapped = An_Sym.IH[OF An_Sym.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_Sym.prems]]
  from ann_rules(19)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_Sym.prems])
next
  case An_Trans
  note mapped = An_Trans.IH[OF An_Trans.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_Trans.prems]]
  from ann_rules(20)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_Trans.prems])
next
  case An_AppCong
  note mapped = An_AppCong.IH[OF An_AppCong.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_AppCong.prems]]
  from ann_rules(24)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_AppCong.prems])
next
  case An_PiFst
  note mapped = An_PiFst.IH[OF An_PiFst.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_PiFst.prems]]
  from ann_rules(25)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_PiFst.prems])
next
  case An_PiSnd
  note mapped = An_PiSnd.IH[OF An_PiSnd.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_PiSnd.prems]]
  from ann_rules(26)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_PiSnd.prems])
next
  case An_CAppCong
  note mapped = An_CAppCong.IH[OF An_CAppCong.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_CAppCong.prems]]
  from ann_rules(29)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_CAppCong.prems])
next
  case An_CPiSnd
  note mapped = An_CPiSnd.IH[OF An_CPiSnd.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_CPiSnd.prems]]
  from ann_rules(30)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_CPiSnd.prems])
next
  case An_Cast
  note mapped = An_Cast.IH[OF An_Cast.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_Cast.prems]]
  from ann_rules(31)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_Cast.prems])
next
  case An_IsoSnd
  note mapped = An_IsoSnd.IH[OF An_IsoSnd.prems,
      unfolded subst_tm.simps subst_co.simps subst_constraint.simps,
      simplified subst_contextD(4)[OF An_IsoSnd.prems]]
  from ann_rules(32)[OF mapped] show ?case
    by (simp add: subst_open_tm subst_open_co subst_contextD(2,3)[OF An_IsoSnd.prems])
qed simp_all

fun vars_tm :: "tm \<Rightarrow> nat fset"
and vars_brs :: "brs \<Rightarrow> nat fset"
and vars_co :: "co \<Rightarrow> nat fset"
and vars_constraint :: "f_constraint \<Rightarrow> nat fset" where
  "vars_tm (a_Star) = {||}"
| "vars_tm (a_Var_b idx) = {||}"
| "vars_tm (a_Var_f x) = {|x|}"
| "vars_tm (a_Abs rho A b) = ( vars_tm A |\<union>| vars_tm b )"
| "vars_tm (a_UAbs rho b) = ( vars_tm b )"
| "vars_tm (a_App a rho b) = ( vars_tm a |\<union>| vars_tm b )"
| "vars_tm (a_Fam F) = {||}"
| "vars_tm (a_Const T) = {||}"
| "vars_tm (a_Pi rho A B) = ( vars_tm A |\<union>| vars_tm B )"
| "vars_tm (a_Conv a g) = ( vars_tm a |\<union>| vars_co g )"
| "vars_tm (a_CPi phi B) = ( vars_constraint phi |\<union>| vars_tm B )"
| "vars_tm (a_CAbs phi b) = ( vars_constraint phi |\<union>| vars_tm b )"
| "vars_tm (a_UCAbs b) = ( vars_tm b )"
| "vars_tm (a_CApp a g) = ( vars_tm a |\<union>| vars_co g )"
| "vars_tm (a_Bullet) = {||}"
| "vars_tm (a_DataCon K) = {||}"
| "vars_tm (a_Case a brs5) = ( vars_tm a |\<union>| vars_brs brs5 )"
| "vars_brs (br_None) = {||}"
| "vars_brs (br_One K a brs5) = ( vars_tm a |\<union>| vars_brs brs5 )"
| "vars_co (g_Triv) = {||}"
| "vars_co (g_Var_b idx) = {||}"
| "vars_co (g_Var_f c) = {|c|}"
| "vars_co (g_Beta a b) = ( vars_tm a |\<union>| vars_tm b )"
| "vars_co (g_Refl a) = ( vars_tm a )"
| "vars_co (g_Refl2 a b g) = ( vars_tm a |\<union>| vars_tm b |\<union>| vars_co g )"
| "vars_co (g_Sym g) = ( vars_co g )"
| "vars_co (g_Trans g1 g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_PiCong rho g1 g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_AbsCong rho g1 g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_AppCong g1 rho g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_PiFst g) = ( vars_co g )"
| "vars_co (g_CPiFst g) = ( vars_co g )"
| "vars_co (g_IsoSnd g) = ( vars_co g )"
| "vars_co (g_PiSnd g1 g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_CPiCong g1 g3) = ( vars_co g1 |\<union>| vars_co g3 )"
| "vars_co (g_CAbsCong g1 g3 g4) = ( vars_co g1 |\<union>| vars_co g3 |\<union>| vars_co g4 )"
| "vars_co (g_CAppCong g g1 g2) = ( vars_co g |\<union>| vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_CPiSnd g g1 g2) = ( vars_co g |\<union>| vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_Cast g1 g2) = ( vars_co g1 |\<union>| vars_co g2 )"
| "vars_co (g_EqCong g1 A g2) = ( vars_co g1 |\<union>| vars_tm A |\<union>| vars_co g2 )"
| "vars_co (g_IsoConv phi1 phi2 g) = ( vars_constraint phi1 |\<union>| vars_constraint phi2 |\<union>| vars_co g )"
| "vars_co (g_Eta a) = ( vars_tm a )"
| "vars_co (g_Left g g') = ( vars_co g |\<union>| vars_co g' )"
| "vars_co (g_Right g g') = ( vars_co g |\<union>| vars_co g' )"
| "vars_constraint (Eq a b A) = ( vars_tm a |\<union>| vars_tm b |\<union>| vars_tm A )"

lemma vars_open_tm:
  "z |\<notin>| vars_tm a \<Longrightarrow> z |\<notin>| vars_tm u \<Longrightarrow> z |\<notin>| vars_tm (open_tm_wrt_tm_rec k u a)"
  "z |\<notin>| vars_brs bs \<Longrightarrow> z |\<notin>| vars_tm u \<Longrightarrow> z |\<notin>| vars_brs (open_brs_wrt_tm_rec k u bs)"
  "z |\<notin>| vars_co g \<Longrightarrow> z |\<notin>| vars_tm u \<Longrightarrow> z |\<notin>| vars_co (open_co_wrt_tm_rec k u g)"
  "z |\<notin>| vars_constraint p \<Longrightarrow> z |\<notin>| vars_tm u \<Longrightarrow> z |\<notin>| vars_constraint (open_constraint_wrt_tm_rec k u p)"
  by (induction a and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma vars_open_inverse_tm:
  "z |\<notin>| vars_tm (open_tm_wrt_tm_rec k u a) \<Longrightarrow> z |\<notin>| vars_tm a"
  "z |\<notin>| vars_brs (open_brs_wrt_tm_rec k u bs) \<Longrightarrow> z |\<notin>| vars_brs bs"
  "z |\<notin>| vars_co (open_co_wrt_tm_rec k u g) \<Longrightarrow> z |\<notin>| vars_co g"
  "z |\<notin>| vars_constraint (open_constraint_wrt_tm_rec k u p) \<Longrightarrow> z |\<notin>| vars_constraint p"
  by (induction a and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma vars_open_co:
  "z |\<notin>| vars_tm a \<Longrightarrow> z |\<notin>| vars_co u \<Longrightarrow> z |\<notin>| vars_tm (open_tm_wrt_co_rec k u a)"
  "z |\<notin>| vars_brs bs \<Longrightarrow> z |\<notin>| vars_co u \<Longrightarrow> z |\<notin>| vars_brs (open_brs_wrt_co_rec k u bs)"
  "z |\<notin>| vars_co g \<Longrightarrow> z |\<notin>| vars_co u \<Longrightarrow> z |\<notin>| vars_co (open_co_wrt_co_rec k u g)"
  "z |\<notin>| vars_constraint p \<Longrightarrow> z |\<notin>| vars_co u \<Longrightarrow> z |\<notin>| vars_constraint (open_constraint_wrt_co_rec k u p)"
  by (induction a and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma vars_open_inverse_co:
  "z |\<notin>| vars_tm (open_tm_wrt_co_rec k u a) \<Longrightarrow> z |\<notin>| vars_tm a"
  "z |\<notin>| vars_brs (open_brs_wrt_co_rec k u bs) \<Longrightarrow> z |\<notin>| vars_brs bs"
  "z |\<notin>| vars_co (open_co_wrt_co_rec k u g) \<Longrightarrow> z |\<notin>| vars_co g"
  "z |\<notin>| vars_constraint (open_constraint_wrt_co_rec k u p) \<Longrightarrow> z |\<notin>| vars_constraint p"
  by (induction a and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma subst_unused:
  "z |\<notin>| vars_tm a \<Longrightarrow> subst_tm z u h a = a"
  "z |\<notin>| vars_brs bs \<Longrightarrow> subst_brs z u h bs = bs"
  "z |\<notin>| vars_co g \<Longrightarrow> subst_co z u h g = g"
  "z |\<notin>| vars_constraint p \<Longrightarrow> subst_constraint z u h p = p"
  by (induction a and bs and g and p rule: tm.induct brs.induct co.induct f_constraint.induct)
     auto

lemma fresh_distinct:
  "\<exists>x::nat. x |\<notin>| L \<and> x \<noteq> z"
  using fresh_fset[of "finsert z L"] by auto

lemma vars_adjust_tm:
  "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g)) \<Longrightarrow>
    z |\<notin>| vars_tm b \<Longrightarrow> z |\<notin>| vars_co g \<Longrightarrow> z |\<notin>| vars_tm a"
proof -
  assume h: "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g))"
    "z |\<notin>| vars_tm b" "z |\<notin>| vars_co g"
  obtain x where x: "x |\<notin>| L" "x \<noteq> z" using fresh_distinct by blast
  have z: "z |\<notin>| vars_tm (a_Conv (a_Var_f x) (g_Sym g))"
    using x(2) h(3) by auto
  have "z |\<notin>| vars_tm (open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g)))"
    by (rule vars_open_tm(1)[OF h(2) z])
  with h(1)[rule_format, OF x(1)] have "z |\<notin>| vars_tm (open_tm_wrt_tm a (a_Var_f x))"
    by simp
  then show "z |\<notin>| vars_tm a" by (rule vars_open_inverse_tm(1))
qed

lemma vars_open_tmD:
  "z |\<in>| vars_tm (open_tm_wrt_tm_rec k u a) \<Longrightarrow>
    z |\<in>| vars_tm a \<or> z |\<in>| vars_tm u"
  by (metis vars_open_tm(1))

lemma vars_open_coD:
  "z |\<in>| vars_tm (open_tm_wrt_co_rec k g a) \<Longrightarrow>
    z |\<in>| vars_tm a \<or> z |\<in>| vars_co g"
  by (metis vars_open_co(1))

lemma ctx_has_var: "binds x s G \<Longrightarrow> x \<in> fst ` set G"
  by force

lemma vars_context:
  "AnnPropWff G phi \<Longrightarrow> z |\<notin>| ctx_dom G \<Longrightarrow> z |\<notin>| vars_constraint phi"
  "AnnTyping G a A \<Longrightarrow> z |\<notin>| ctx_dom G \<Longrightarrow> z |\<notin>| vars_tm a \<and> z |\<notin>| vars_tm A"
  "AnnIso G D g p q \<Longrightarrow> z |\<notin>| ctx_dom G \<Longrightarrow>
     z |\<notin>| vars_co g \<and> z |\<notin>| vars_constraint p \<and> z |\<notin>| vars_constraint q"
  "AnnDefEq G D g a b \<Longrightarrow> z |\<notin>| ctx_dom G \<Longrightarrow>
     z |\<notin>| vars_co g \<and> z |\<notin>| vars_tm a \<and> z |\<notin>| vars_tm b"
  "AnnCtx G \<Longrightarrow> z |\<notin>| ctx_dom G \<Longrightarrow>
     (\<forall>x A. binds x (Tm A) G \<longrightarrow> z |\<notin>| vars_tm A) \<and>
     (\<forall>x p. binds x (Co p) G \<longrightarrow> z |\<notin>| vars_constraint p)"
  "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Tm A) # G)"
    using An_Pi.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_tm (open_tm_wrt_tm B (a_Var_f x))"
    using An_Pi.IH(1) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_tm B"
    by (rule vars_open_inverse_tm(1)[OF parts(1)])+
  show ?case using An_Pi.IH An_Pi.prems pieces by auto
next
  case (An_Abs G A L a B rho)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Tm A) # G)"
    using An_Abs.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_tm (open_tm_wrt_tm a (a_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_tm B (a_Var_f x))"
    using An_Abs.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_tm a"
    "z |\<notin>| vars_tm B"
    by (rule vars_open_inverse_tm(1)[OF parts(1)] vars_open_inverse_tm(1)[OF parts(2)])+
  show ?case using An_Abs.IH An_Abs.prems pieces by auto
next
  case (An_CPi G phi L B)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Co phi) # G)"
    using An_CPi.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_tm (open_tm_wrt_co B (g_Var_f x))"
    using An_CPi.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_tm B"
    by (rule vars_open_inverse_co(1)[OF parts(1)])+
  show ?case using An_CPi.IH An_CPi.prems pieces by auto
next
  case (An_CAbs G phi L a B)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Co phi) # G)"
    using An_CAbs.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_tm (open_tm_wrt_co a (g_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_co B (g_Var_f x))"
    using An_CAbs.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_tm a"
    "z |\<notin>| vars_tm B"
    by (rule vars_open_inverse_co(1)[OF parts(1)] vars_open_inverse_co(1)[OF parts(2)])+
  show ?case using An_CAbs.IH An_CAbs.prems pieces by auto
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Tm A1) # G)"
    using An_PiCong.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_co (open_co_wrt_tm g2 (a_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_tm B1 (a_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_tm B2 (a_Var_f x))"
    using An_PiCong.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_co g2"
    "z |\<notin>| vars_tm B1"
    "z |\<notin>| vars_tm B2"
    by (rule vars_open_inverse_tm(3)[OF parts(1)] vars_open_inverse_tm(1)[OF parts(2)] vars_open_inverse_tm(1)[OF parts(3)])+
  show ?case using An_PiCong.IH An_PiCong.prems pieces by auto
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Tm A1) # G)"
    using An_AbsCong.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_co (open_co_wrt_tm g2 (a_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_tm b1 (a_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_tm b2 (a_Var_f x))"
    using An_AbsCong.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_co g2"
    "z |\<notin>| vars_tm b1"
    "z |\<notin>| vars_tm b2"
    by (rule vars_open_inverse_tm(3)[OF parts(1)] vars_open_inverse_tm(1)[OF parts(2)] vars_open_inverse_tm(1)[OF parts(3)])+
  have gf: "z |\<notin>| vars_co g1" using An_AbsCong.IH(1) An_AbsCong.prems by blast
  have "z |\<notin>| vars_tm b3" by (rule vars_adjust_tm[OF An_AbsCong.hyps(2) pieces(3) gf])
  with An_AbsCong.IH An_AbsCong.prems pieces show ?case by auto
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Co phi1) # G)"
    using An_CPiCong.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_co (open_co_wrt_co g3 (g_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_co B1 (g_Var_f x))"
    "z |\<notin>| vars_tm (open_tm_wrt_co B2 (g_Var_f x))"
    using An_CPiCong.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_co g3"
    "z |\<notin>| vars_tm B1"
    "z |\<notin>| vars_tm B2"
    by (rule vars_open_inverse_co(3)[OF parts(1)] vars_open_inverse_co(1)[OF parts(2)] vars_open_inverse_co(1)[OF parts(3)])+
  show ?case using An_CPiCong.IH An_CPiCong.prems pieces by auto
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  obtain x where fresh: "x |\<notin>| L" "x \<noteq> z"
    using fresh_distinct[of L z] by blast
  have ctx: "z |\<notin>| ctx_dom ((x,Co phi1) # G)"
    using An_CAbsCong.prems fresh(2) by auto
  have parts: "z |\<notin>| vars_co (open_co_wrt_co g3 (g_Var_f x))"
    using An_CAbsCong.IH(2) fresh(1) ctx unfolding append_Cons append_Nil by blast+
  have pieces: "z |\<notin>| vars_co g3"
    by (rule vars_open_inverse_co(3)[OF parts(1)])+
  show ?case using An_CAbsCong.IH An_CAbsCong.prems pieces by auto
next
  case (An_Assn G c a b A D)
  have "z |\<notin>| vars_constraint (Eq a b A)"
    using An_Assn.IH[OF An_Assn.prems] An_Assn.hyps(2) by blast
  then show ?case using An_Assn.prems An_Assn.hyps(2) by (auto simp: fresh_ctx_iff dest: ctx_has_var)
qed (auto simp: an_toplevel_def FixTy_def fresh_ctx_iff
    intro: vars_open_tm vars_open_co dest: vars_open_tmD vars_open_coD ctx_has_var)

lemma fresh_binding:
  "z |\<notin>| ctx_dom G \<Longrightarrow> \<not> binds z v G"
  by (auto simp: fresh_ctx_iff dest: ctx_has_var)

lemma vars_ctx_eq:
  assumes "AnnCtx G" "z |\<notin>| ctx_dom G" "binds c (Co (Eq a b A)) G"
  shows "z |\<notin>| vars_tm a" "z |\<notin>| vars_tm b"
proof -
  have "z |\<notin>| vars_constraint (Eq a b A)"
    using vars_context(5)[OF assms(1,2)] assms(3) by blast
  then show "z |\<notin>| vars_tm a" "z |\<notin>| vars_tm b" by auto
qed

lemma subst_ctx_beta_tm:
  assumes "AnnTyping G u A" "z |\<notin>| ctx_dom G"
  shows "subst_context z u (g_Var_f z) {||} ((z,Tm A) # G) G"
proof -
  have ctx: "AnnCtx G" and closed: "scope_tm 0 0 u"
    using ann_basic(2)[OF assms(1)] by auto
  have unchanged: "subst_tm z u (g_Var_f z) T = T" if bind: "binds y (Tm T) G" for y T
  proof (rule subst_unused(1))
    show "z |\<notin>| vars_tm T" using vars_context(5)[OF ctx assms(2)] bind by blast
  qed
  have unchanged_co: "subst_tm z u (g_Var_f z) a = a \<and> subst_tm z u (g_Var_f z) b = b"
    if bind: "binds c (Co (Eq a b T)) G" for c a b T
    using subst_unused(1)[OF vars_ctx_eq(1)[OF ctx assms(2) bind]]
          subst_unused(1)[OF vars_ctx_eq(2)[OF ctx assms(2) bind]]
    by blast

  have ty: "subst_tm z u (g_Var_f z) A = A"
    using vars_context(2)[OF assms] by (auto intro: subst_unused)
  show ?thesis
    using assms ctx closed unchanged unchanged_co ty
    by (auto simp: subst_context_def subst_avail_def intro!: An_Var An_Assn
       dest: fresh_binding ctx_has_var)
qed

lemma subst_ctx_beta_co:
  assumes "AnnDefEq G (ctx_dom G) g a b" "z |\<notin>| ctx_dom G"
  shows "subst_context z (a_Var_f z) g (ctx_dom G) ((z,Co (Eq a b A)) # G) G"
proof -
  have ctx: "AnnCtx G" and closed: "scope_co 0 0 g"
    using ann_basic(4)[OF assms(1)] by auto
  have unchanged: "subst_tm z (a_Var_f z) g T = T" if bind: "binds y (Tm T) G" for y T
  proof (rule subst_unused(1))
    show "z |\<notin>| vars_tm T" using vars_context(5)[OF ctx assms(2)] bind by blast
  qed
  have unchanged_co: "subst_tm z (a_Var_f z) g a = a \<and> subst_tm z (a_Var_f z) g b = b"
    if bind: "binds c (Co (Eq a b T)) G" for c a b T
    using subst_unused(1)[OF vars_ctx_eq(1)[OF ctx assms(2) bind]]
          subst_unused(1)[OF vars_ctx_eq(2)[OF ctx assms(2) bind]]
    by blast

  have endpoints: "subst_tm z (a_Var_f z) g a = a" "subst_tm z (a_Var_f z) g b = b"
    using vars_context(4)[OF assms] by (auto intro: subst_unused)
  show ?thesis
    using assms ctx closed unchanged unchanged_co endpoints
    by (auto simp: subst_context_def subst_avail_def intro!: An_Var An_Assn subst_unused
       dest: fresh_binding ctx_has_var)
qed

lemma ann_open_beta_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    "AnnTyping G u A"
  shows "AnnTyping G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
proof -
  obtain z where fresh: "z |\<notin>| L" "z |\<notin>| ctx_dom G" "z |\<notin>| vars_tm a" "z |\<notin>| vars_tm B"
    using fresh_fset[of "L |\<union>| ctx_dom G |\<union>| vars_tm a |\<union>| vars_tm B"] by auto
  have scoped: "scope_tm 0 0 u"
    using ann_typing_scope assms(2) by blast
  have "AnnTyping ((z, Tm A) # G) (open_tm_wrt_tm a (a_Var_f z)) (open_tm_wrt_tm B (a_Var_f z))"
    using assms(1) fresh(1) by blast
  from ann_subst(2)[OF this subst_ctx_beta_tm[OF assms(2) fresh(2)]]
  show ?thesis by (simp add: subst_open_tm subst_unused fresh scoped)
qed

lemma ann_open_beta_co:
  assumes "\<forall>c. c |\<notin>| L \<longrightarrow>
    AnnTyping ((c, Co (Eq x y A)) # G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
    "AnnDefEq G (ctx_dom G) g x y"
  shows "AnnTyping G (open_tm_wrt_co a g) (open_tm_wrt_co B g)"
proof -
  obtain z where fresh: "z |\<notin>| L" "z |\<notin>| ctx_dom G" "z |\<notin>| vars_tm a" "z |\<notin>| vars_tm B"
    using fresh_fset[of "L |\<union>| ctx_dom G |\<union>| vars_tm a |\<union>| vars_tm B"] by auto
  have scoped: "scope_co 0 0 g"
    using ann_eq_scope assms(2) by blast
  have "AnnTyping ((z, Co (Eq x y A)) # G) (open_tm_wrt_co a (g_Var_f z)) (open_tm_wrt_co B (g_Var_f z))"
    using assms(1) fresh(1) by blast
  from ann_subst(2)[OF this subst_ctx_beta_co[OF assms(2) fresh(2)]]
  show ?thesis by (simp add: subst_open_co subst_unused fresh scoped)
qed

fun close_tm_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_brs_tm :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_co_tm :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_constraint_tm :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_tm k z (a_Star) = (a_Star)"
| "close_tm_tm k z (a_Var_b idx) = (if idx < k then a_Var_b idx else a_Var_b (Suc idx))"
| "close_tm_tm k z (a_Var_f x) = (if x = z then a_Var_b k else a_Var_f x)"
| "close_tm_tm k z (a_Abs rho A b) = (a_Abs rho (close_tm_tm k z A) (close_tm_tm (Suc k) z b))"
| "close_tm_tm k z (a_UAbs rho b) = (a_UAbs rho (close_tm_tm (Suc k) z b))"
| "close_tm_tm k z (a_App a rho b) = (a_App (close_tm_tm k z a) rho (close_tm_tm k z b))"
| "close_tm_tm k z (a_Fam F) = (a_Fam F)"
| "close_tm_tm k z (a_Const T) = (a_Const T)"
| "close_tm_tm k z (a_Pi rho A B) = (a_Pi rho (close_tm_tm k z A) (close_tm_tm (Suc k) z B))"
| "close_tm_tm k z (a_Conv a g) = (a_Conv (close_tm_tm k z a) (close_co_tm k z g))"
| "close_tm_tm k z (a_CPi phi B) = (a_CPi (close_constraint_tm k z phi) (close_tm_tm k z B))"
| "close_tm_tm k z (a_CAbs phi b) = (a_CAbs (close_constraint_tm k z phi) (close_tm_tm k z b))"
| "close_tm_tm k z (a_UCAbs b) = (a_UCAbs (close_tm_tm k z b))"
| "close_tm_tm k z (a_CApp a g) = (a_CApp (close_tm_tm k z a) (close_co_tm k z g))"
| "close_tm_tm k z (a_Bullet) = (a_Bullet)"
| "close_tm_tm k z (a_DataCon K) = (a_DataCon K)"
| "close_tm_tm k z (a_Case a brs5) = (a_Case (close_tm_tm k z a) (close_brs_tm k z brs5))"
| "close_brs_tm k z (br_None) = (br_None)"
| "close_brs_tm k z (br_One K a brs5) = (br_One K (close_tm_tm k z a) (close_brs_tm k z brs5))"
| "close_co_tm k z (g_Triv) = (g_Triv)"
| "close_co_tm k z (g_Var_b idx) = (g_Var_b idx)"
| "close_co_tm k z (g_Var_f c) = (g_Var_f c)"
| "close_co_tm k z (g_Beta a b) = (g_Beta (close_tm_tm k z a) (close_tm_tm k z b))"
| "close_co_tm k z (g_Refl a) = (g_Refl (close_tm_tm k z a))"
| "close_co_tm k z (g_Refl2 a b g) = (g_Refl2 (close_tm_tm k z a) (close_tm_tm k z b) (close_co_tm k z g))"
| "close_co_tm k z (g_Sym g) = (g_Sym (close_co_tm k z g))"
| "close_co_tm k z (g_Trans g1 g2) = (g_Trans (close_co_tm k z g1) (close_co_tm k z g2))"
| "close_co_tm k z (g_PiCong rho g1 g2) = (g_PiCong rho (close_co_tm k z g1) (close_co_tm (Suc k) z g2))"
| "close_co_tm k z (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_co_tm k z g1) (close_co_tm (Suc k) z g2))"
| "close_co_tm k z (g_AppCong g1 rho g2) = (g_AppCong (close_co_tm k z g1) rho (close_co_tm k z g2))"
| "close_co_tm k z (g_PiFst g) = (g_PiFst (close_co_tm k z g))"
| "close_co_tm k z (g_CPiFst g) = (g_CPiFst (close_co_tm k z g))"
| "close_co_tm k z (g_IsoSnd g) = (g_IsoSnd (close_co_tm k z g))"
| "close_co_tm k z (g_PiSnd g1 g2) = (g_PiSnd (close_co_tm k z g1) (close_co_tm k z g2))"
| "close_co_tm k z (g_CPiCong g1 g3) = (g_CPiCong (close_co_tm k z g1) (close_co_tm k z g3))"
| "close_co_tm k z (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_co_tm k z g1) (close_co_tm k z g3) (close_co_tm k z g4))"
| "close_co_tm k z (g_CAppCong g g1 g2) = (g_CAppCong (close_co_tm k z g) (close_co_tm k z g1) (close_co_tm k z g2))"
| "close_co_tm k z (g_CPiSnd g g1 g2) = (g_CPiSnd (close_co_tm k z g) (close_co_tm k z g1) (close_co_tm k z g2))"
| "close_co_tm k z (g_Cast g1 g2) = (g_Cast (close_co_tm k z g1) (close_co_tm k z g2))"
| "close_co_tm k z (g_EqCong g1 A g2) = (g_EqCong (close_co_tm k z g1) (close_tm_tm k z A) (close_co_tm k z g2))"
| "close_co_tm k z (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_constraint_tm k z phi1) (close_constraint_tm k z phi2) (close_co_tm k z g))"
| "close_co_tm k z (g_Eta a) = (g_Eta (close_tm_tm k z a))"
| "close_co_tm k z (g_Left g g') = (g_Left (close_co_tm k z g) (close_co_tm k z g'))"
| "close_co_tm k z (g_Right g g') = (g_Right (close_co_tm k z g) (close_co_tm k z g'))"
| "close_constraint_tm k z (Eq a b A) = (Eq (close_tm_tm k z a) (close_tm_tm k z b) (close_tm_tm k z A))"

lemma close_open_tm:
  "z |\<notin>| vars_tm a \<Longrightarrow> close_tm_tm k z (open_tm_wrt_tm_rec k (a_Var_f z) a) = a"
  "z |\<notin>| vars_brs bs \<Longrightarrow> close_brs_tm k z (open_brs_wrt_tm_rec k (a_Var_f z) bs) = bs"
  "z |\<notin>| vars_co g \<Longrightarrow> close_co_tm k z (open_co_wrt_tm_rec k (a_Var_f z) g) = g"
  "z |\<notin>| vars_constraint phi \<Longrightarrow> close_constraint_tm k z (open_constraint_wrt_tm_rec k (a_Var_f z) phi) = phi"
  by (induction a and bs and g and phi arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma cofinite_open_tm_tm_eq:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| M \<Longrightarrow>
    open_tm_wrt_tm_rec k (a_Var_f x) a = open_tm_wrt_tm_rec k (a_Var_f x) b"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| L" "x |\<notin>| M" "x |\<notin>| vars_tm a" "x |\<notin>| vars_tm b"
    using fresh_fset[of "L |\<union>| M |\<union>| vars_tm a |\<union>| vars_tm b"] by auto
  then show ?thesis using assms close_open_tm by metis
qed

fun close_tm_co :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_brs_co :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_co_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_constraint_co :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_co k z (a_Star) = (a_Star)"
| "close_tm_co k z (a_Var_b idx) = (a_Var_b idx)"
| "close_tm_co k z (a_Var_f x) = (a_Var_f x)"
| "close_tm_co k z (a_Abs rho A b) = (a_Abs rho (close_tm_co k z A) (close_tm_co k z b))"
| "close_tm_co k z (a_UAbs rho b) = (a_UAbs rho (close_tm_co k z b))"
| "close_tm_co k z (a_App a rho b) = (a_App (close_tm_co k z a) rho (close_tm_co k z b))"
| "close_tm_co k z (a_Fam F) = (a_Fam F)"
| "close_tm_co k z (a_Const T) = (a_Const T)"
| "close_tm_co k z (a_Pi rho A B) = (a_Pi rho (close_tm_co k z A) (close_tm_co k z B))"
| "close_tm_co k z (a_Conv a g) = (a_Conv (close_tm_co k z a) (close_co_co k z g))"
| "close_tm_co k z (a_CPi phi B) = (a_CPi (close_constraint_co k z phi) (close_tm_co (Suc k) z B))"
| "close_tm_co k z (a_CAbs phi b) = (a_CAbs (close_constraint_co k z phi) (close_tm_co (Suc k) z b))"
| "close_tm_co k z (a_UCAbs b) = (a_UCAbs (close_tm_co (Suc k) z b))"
| "close_tm_co k z (a_CApp a g) = (a_CApp (close_tm_co k z a) (close_co_co k z g))"
| "close_tm_co k z (a_Bullet) = (a_Bullet)"
| "close_tm_co k z (a_DataCon K) = (a_DataCon K)"
| "close_tm_co k z (a_Case a brs5) = (a_Case (close_tm_co k z a) (close_brs_co k z brs5))"
| "close_brs_co k z (br_None) = (br_None)"
| "close_brs_co k z (br_One K a brs5) = (br_One K (close_tm_co k z a) (close_brs_co k z brs5))"
| "close_co_co k z (g_Triv) = (g_Triv)"
| "close_co_co k z (g_Var_b idx) = (if idx < k then g_Var_b idx else g_Var_b (Suc idx))"
| "close_co_co k z (g_Var_f c) = (if c = z then g_Var_b k else g_Var_f c)"
| "close_co_co k z (g_Beta a b) = (g_Beta (close_tm_co k z a) (close_tm_co k z b))"
| "close_co_co k z (g_Refl a) = (g_Refl (close_tm_co k z a))"
| "close_co_co k z (g_Refl2 a b g) = (g_Refl2 (close_tm_co k z a) (close_tm_co k z b) (close_co_co k z g))"
| "close_co_co k z (g_Sym g) = (g_Sym (close_co_co k z g))"
| "close_co_co k z (g_Trans g1 g2) = (g_Trans (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_PiCong rho g1 g2) = (g_PiCong rho (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_AppCong g1 rho g2) = (g_AppCong (close_co_co k z g1) rho (close_co_co k z g2))"
| "close_co_co k z (g_PiFst g) = (g_PiFst (close_co_co k z g))"
| "close_co_co k z (g_CPiFst g) = (g_CPiFst (close_co_co k z g))"
| "close_co_co k z (g_IsoSnd g) = (g_IsoSnd (close_co_co k z g))"
| "close_co_co k z (g_PiSnd g1 g2) = (g_PiSnd (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_CPiCong g1 g3) = (g_CPiCong (close_co_co k z g1) (close_co_co (Suc k) z g3))"
| "close_co_co k z (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_co_co k z g1) (close_co_co (Suc k) z g3) (close_co_co k z g4))"
| "close_co_co k z (g_CAppCong g g1 g2) = (g_CAppCong (close_co_co k z g) (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_CPiSnd g g1 g2) = (g_CPiSnd (close_co_co k z g) (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_Cast g1 g2) = (g_Cast (close_co_co k z g1) (close_co_co k z g2))"
| "close_co_co k z (g_EqCong g1 A g2) = (g_EqCong (close_co_co k z g1) (close_tm_co k z A) (close_co_co k z g2))"
| "close_co_co k z (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_constraint_co k z phi1) (close_constraint_co k z phi2) (close_co_co k z g))"
| "close_co_co k z (g_Eta a) = (g_Eta (close_tm_co k z a))"
| "close_co_co k z (g_Left g g') = (g_Left (close_co_co k z g) (close_co_co k z g'))"
| "close_co_co k z (g_Right g g') = (g_Right (close_co_co k z g) (close_co_co k z g'))"
| "close_constraint_co k z (Eq a b A) = (Eq (close_tm_co k z a) (close_tm_co k z b) (close_tm_co k z A))"

lemma close_open_co:
  "z |\<notin>| vars_tm a \<Longrightarrow> close_tm_co k z (open_tm_wrt_co_rec k (g_Var_f z) a) = a"
  "z |\<notin>| vars_brs bs \<Longrightarrow> close_brs_co k z (open_brs_wrt_co_rec k (g_Var_f z) bs) = bs"
  "z |\<notin>| vars_co g \<Longrightarrow> close_co_co k z (open_co_wrt_co_rec k (g_Var_f z) g) = g"
  "z |\<notin>| vars_constraint phi \<Longrightarrow> close_constraint_co k z (open_constraint_wrt_co_rec k (g_Var_f z) phi) = phi"
  by (induction a and bs and g and phi arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma cofinite_open_tm_co_eq:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| M \<Longrightarrow>
    open_tm_wrt_co_rec k (g_Var_f x) a = open_tm_wrt_co_rec k (g_Var_f x) b"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| L" "x |\<notin>| M" "x |\<notin>| vars_tm a" "x |\<notin>| vars_tm b"
    using fresh_fset[of "L |\<union>| M |\<union>| vars_tm a |\<union>| vars_tm b"] by auto
  then show ?thesis using assms close_open_co by metis
qed

inductive_cases typing_inv:
  "AnnTyping G a_Star T"
  "AnnTyping G (a_Var_f x) T"
  "AnnTyping G (a_Pi rho A B) T"
  "AnnTyping G (a_Abs rho A b) T"
  "AnnTyping G (a_App a rho b) T"
  "AnnTyping G (a_Conv a g) T"
  "AnnTyping G (a_CPi phi B) T"
  "AnnTyping G (a_CAbs phi b) T"
  "AnnTyping G (a_CApp a g) T"
  "AnnTyping G (a_Fam F) T"

inductive_cases iso_inv:
  "AnnIso G D (g_EqCong g1 A g2) p q"
  "AnnIso G D (g_CPiFst g) p q"
  "AnnIso G D (g_Sym g) p q"
  "AnnIso G D (g_IsoConv p0 q0 g) p q"

inductive_cases defeq_inv:
  "AnnDefEq G D (g_Var_f c) a b"
  "AnnDefEq G D (g_Refl a0) a b"
  "AnnDefEq G D (g_Refl2 a0 b0 h) a b"
  "AnnDefEq G D (g_Sym g) a b"
  "AnnDefEq G D (g_Trans g1 g2) a b"
  "AnnDefEq G D (g_Beta a0 b0) a b"
  "AnnDefEq G D (g_PiCong rho g1 g2) a b"
  "AnnDefEq G D (g_AbsCong rho g1 g2) a b"
  "AnnDefEq G D (g_AppCong g1 rho g2) a b"
  "AnnDefEq G D (g_PiFst g) a b"
  "AnnDefEq G D (g_PiSnd g1 g2) a b"
  "AnnDefEq G D (g_CPiCong g1 g2) a b"
  "AnnDefEq G D (g_CAbsCong g1 g2 g3) a b"
  "AnnDefEq G D (g_CAppCong g1 g2 g3) a b"
  "AnnDefEq G D (g_CPiSnd g1 g2 g3) a b"
  "AnnDefEq G D (g_Cast g1 g2) a b"
  "AnnDefEq G D (g_IsoSnd g) a b"

lemma binding_unique:
  "distinct (map fst G) \<Longrightarrow> binds x u G \<Longrightarrow> binds x v G \<Longrightarrow> u = v"
  apply (induction G)
  apply auto
  apply (metis fst_conv imageI)+
  done

lemma ann_unique:
  "AnnPropWff G phi \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> AnnTyping G a T \<Longrightarrow> A = T"
  "AnnIso G D g p q \<Longrightarrow> AnnIso G D g p' q' \<Longrightarrow> p = p' \<and> q = q'"
  "AnnDefEq G D g a b \<Longrightarrow> AnnDefEq G D g a' b' \<Longrightarrow> a = a' \<and> b = b'"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction arbitrary: and T and p' q' and a' b' rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Abs G A L a B rho)
  from An_Abs.prems obtain C M where target: "T = a_Pi rho A C"
    and rival: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))"
    by (auto elim!: typing_inv(4))
  have "B = C"
    apply (rule cofinite_open_tm_tm_eq[of L M 0])
    using An_Abs.IH rival unfolding append_Cons append_Nil by blast
  with target show ?case by simp
next
  case (An_CAbs G phi L a B)
  from An_CAbs.prems obtain C M where target: "T = a_CPi phi C"
    and rival: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnTyping ((x,Co phi) # G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co C (g_Var_f x))"
    by (auto elim!: typing_inv(8))
  have "B = C"
    apply (rule cofinite_open_tm_co_eq[of L M 0])
    using An_CAbs.IH rival unfolding append_Cons append_Nil by blast
  with target show ?case by simp
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  from An_PiCong.prems obtain S1 S2 Y1 Y2 Y3 M where
    ends: "a' = a_Pi rho S1 Y1" "b' = a_Pi rho S2 Y3"
    and first: "AnnDefEq G D g1 S1 S2"
    and rivals: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnDefEq ((x,Tm S1) # G) D (open_co_wrt_tm g2 (a_Var_f x))
        (open_tm_wrt_tm Y1 (a_Var_f x)) (open_tm_wrt_tm Y2 (a_Var_f x))"
    and y3: "\<forall>x. x |\<notin>| M \<longrightarrow>
      open_tm_wrt_tm Y3 (a_Var_f x) = open_tm_wrt_tm Y2 (a_Conv (a_Var_f x) (g_Sym g1))"
    by (auto elim!: defeq_inv(7))
  have dom: "A1 = S1" "A2 = S2" using An_PiCong.IH(1)[OF first] by simp_all
  have body_eq: "B1 = Y1" "B2 = Y2"
    by (rule cofinite_open_tm_tm_eq[of L M 0];
         use An_PiCong.IH(2) rivals dom in \<open>simp only: append_Cons append_Nil; blast\<close>)+
  have "B3 = Y3"
  proof (rule cofinite_open_tm_tm_eq[of L M 0])
    fix x
    assume lx: "x |\<notin>| L" and mx: "x |\<notin>| M"
    from An_PiCong.hyps(2)[rule_format, OF lx] y3[rule_format, OF mx] body_eq(2)
    show "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm Y3 (a_Var_f x)"
      by simp
  qed
  with ends dom body_eq show ?case by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  from An_AbsCong.prems obtain S1 S2 Y1 Y2 Y3 M where
    ends: "a' = a_Abs rho S1 Y1" "b' = a_Abs rho S2 Y3"
    and first: "AnnDefEq G D g1 S1 S2"
    and rivals: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnDefEq ((x,Tm S1) # G) D (open_co_wrt_tm g2 (a_Var_f x))
        (open_tm_wrt_tm Y1 (a_Var_f x)) (open_tm_wrt_tm Y2 (a_Var_f x))"
    and y3: "\<forall>x. x |\<notin>| M \<longrightarrow>
      open_tm_wrt_tm Y3 (a_Var_f x) = open_tm_wrt_tm Y2 (a_Conv (a_Var_f x) (g_Sym g1))"
    by (auto elim!: defeq_inv(8))
  have dom: "A1 = S1" "A2 = S2" using An_AbsCong.IH(1)[OF first] by simp_all
  have body_eq: "b1 = Y1" "b2 = Y2"
    by (rule cofinite_open_tm_tm_eq[of L M 0];
         use An_AbsCong.IH(2) rivals dom in \<open>simp only: append_Cons append_Nil; blast\<close>)+
  have "b3 = Y3"
  proof (rule cofinite_open_tm_tm_eq[of L M 0])
    fix x
    assume lx: "x |\<notin>| L" and mx: "x |\<notin>| M"
    from An_AbsCong.hyps(2)[rule_format, OF lx] y3[rule_format, OF mx] body_eq(2)
    show "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm Y3 (a_Var_f x)"
      by simp
  qed
  with ends dom body_eq show ?case by simp
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  from An_CPiCong.prems obtain S1 S2 Y1 Y2 Y3 M where
    ends: "a' = a_CPi S1 Y1" "b' = a_CPi S2 Y3"
    and first: "AnnIso G D g1 S1 S2"
    and rivals: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnDefEq ((x,Co S1) # G) D (open_co_wrt_co g3 (g_Var_f x))
        (open_tm_wrt_co Y1 (g_Var_f x)) (open_tm_wrt_co Y2 (g_Var_f x))"
    and y3: "\<forall>x. x |\<notin>| M \<longrightarrow>
      open_tm_wrt_co Y3 (g_Var_f x) = open_tm_wrt_co Y2 (g_Cast (g_Var_f x) (g_Sym g1))"
    by (auto elim!: defeq_inv(12))
  have dom: "phi1 = S1" "phi2 = S2" using An_CPiCong.IH(1)[OF first] by simp_all
  have body_eq: "B1 = Y1" "B2 = Y2"
    by (rule cofinite_open_tm_co_eq[of L M 0];
         use An_CPiCong.IH(2) rivals dom in \<open>simp only: append_Cons append_Nil; blast\<close>)+
  have "B3 = Y3"
  proof (rule cofinite_open_tm_co_eq[of L M 0])
    fix x
    assume lx: "x |\<notin>| L" and mx: "x |\<notin>| M"
    from An_CPiCong.hyps(2)[rule_format, OF lx] y3[rule_format, OF mx] body_eq(2)
    show "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co Y3 (g_Var_f x)"
      by simp
  qed
  with ends dom body_eq show ?case by simp
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  from An_CAbsCong.prems obtain S1 S2 Y1 Y2 Y3 M where
    ends: "a' = a_CAbs S1 Y1" "b' = a_CAbs S2 Y3"
    and first: "AnnIso G D g1 S1 S2"
    and rivals: "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnDefEq ((x,Co S1) # G) D (open_co_wrt_co g3 (g_Var_f x))
        (open_tm_wrt_co Y1 (g_Var_f x)) (open_tm_wrt_co Y2 (g_Var_f x))"
    and y3: "\<forall>x. x |\<notin>| M \<longrightarrow>
      open_tm_wrt_co Y3 (g_Var_f x) = open_tm_wrt_co Y2 (g_Cast (g_Var_f x) (g_Sym g1))"
    by (auto elim!: defeq_inv(13))
  have dom: "phi1 = S1" "phi2 = S2" using An_CAbsCong.IH(1)[OF first] by simp_all
  have body_eq: "a1 = Y1" "a2 = Y2"
    by (rule cofinite_open_tm_co_eq[of L M 0];
         use An_CAbsCong.IH(2) rivals dom in \<open>simp only: append_Cons append_Nil; blast\<close>)+
  have "a3 = Y3"
  proof (rule cofinite_open_tm_co_eq[of L M 0])
    fix x
    assume lx: "x |\<notin>| L" and mx: "x |\<notin>| M"
    from An_CAbsCong.hyps(2)[rule_format, OF lx] y3[rule_format, OF mx] body_eq(2)
    show "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co Y3 (g_Var_f x)"
      by simp
  qed
  with ends dom body_eq show ?case by simp
next
  case An_Star
  then show ?case by (fastforce elim!: typing_inv(1))
next
  case (An_Var G x A)
  have target: "binds x (Tm T) G" using An_Var.prems by (auto elim!: typing_inv(2))
  have distinct: "distinct (map fst G)" using ann_basic(5)[OF An_Var.hyps(1)] by simp
  from binding_unique[OF distinct An_Var.hyps(2) target] show ?case by simp
next
  case An_Pi
  then show ?case by (fastforce elim!: typing_inv(3))
next
  case (An_App G b rho A B a)
  from An_App.prems obtain C E where t: "AnnTyping G b (a_Pi rho C E)" "T = open_tm_wrt_tm E a"
    by (auto elim!: typing_inv(5))
  from An_App.IH(1)[OF t(1)] t(2) show ?case by simp
next
  case (An_Conv G a A g B)
  from An_Conv.prems obtain C where t: "AnnDefEq G (ctx_dom G) g C T"
    by (auto elim!: typing_inv(6))
  from An_Conv.IH(2)[OF t] show ?case by simp
next
  case An_CPi
  then show ?case by (fastforce elim!: typing_inv(7))
next
  case (An_CApp G a1 a b A1 B g)
  from An_CApp.prems obtain p q C E where t: "AnnTyping G a1 (a_CPi (Eq p q C) E)" "T = open_tm_wrt_co E g"
    by (auto elim!: typing_inv(9))
  from An_CApp.IH(1)[OF t(1)] t(2) show ?case by simp
next
  case An_Fam
  then show ?case by (auto elim!: typing_inv(10) simp: an_toplevel_def)
next
  case An_PropCong
  then show ?case by (fastforce elim!: iso_inv(1))
next
  case An_CPiFst
  then show ?case by (fastforce elim!: iso_inv(2))
next
  case An_IsoSym
  then show ?case by (fastforce elim!: iso_inv(3))
next
  case An_IsoConv
  then show ?case by (fastforce elim!: iso_inv(4))
next
  case (An_Assn G c a b A D)
  obtain B where target: "binds c (Co (Eq a' b' B)) G" using An_Assn.prems by (auto elim!: defeq_inv(1))
  have distinct: "distinct (map fst G)" using ann_basic(5)[OF An_Assn.hyps(1)] by simp
  from binding_unique[OF distinct An_Assn.hyps(2) target] show ?case by simp
next
  case An_Refl
  then show ?case by (fastforce elim!: defeq_inv(2))
next
  case An_EraseEq
  then show ?case by (fastforce elim!: defeq_inv(3))
next
  case An_Sym
  show ?case
    apply (insert An_Sym.prems)
    apply (erule defeq_inv(4))
    using An_Sym.IH(4) by (blast)
next
  case An_Trans
  show ?case
    apply (insert An_Trans.prems)
    apply (erule defeq_inv(5))
    using An_Trans.IH(1,2) by (blast)
next
  case An_Beta
  then show ?case by (fastforce elim!: defeq_inv(6))
next
  case An_AppCong
  show ?case
    apply (insert An_AppCong.prems)
    apply (erule defeq_inv(9))
    using An_AppCong.IH(1,2) by (metis)
next
  case An_PiFst
  show ?case
    apply (insert An_PiFst.prems)
    apply (erule defeq_inv(10))
    using An_PiFst.IH(1) by (metis tm.inject)
next
  case An_PiSnd
  show ?case
    apply (insert An_PiSnd.prems)
    apply (erule defeq_inv(11))
    using An_PiSnd.IH(1,2) by (metis tm.inject)
next
  case An_CAppCong
  show ?case
    apply (insert An_CAppCong.prems)
    apply (erule defeq_inv(14))
    using An_CAppCong.IH(1) by (metis)
next
  case An_CPiSnd
  show ?case
    apply (insert An_CPiSnd.prems)
    apply (erule defeq_inv(15))
    using An_CPiSnd.IH(1) by (metis tm.inject)
next
  case An_Cast
  show ?case
    apply (insert An_Cast.prems)
    apply (erule defeq_inv(16))
    using An_Cast.IH(2) by (metis f_constraint.inject)
next
  case An_IsoSnd
  show ?case
    apply (insert An_IsoSnd.prems)
    apply (erule defeq_inv(17))
    using An_IsoSnd.IH(1) by (metis f_constraint.inject)
qed (rule TrueI)+

lemma ann_type:
  "AnnPropWff G phi \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> AnnTyping G A a_Star"
  "AnnIso G D g phi psi \<Longrightarrow> True"
  "AnnDefEq G D g a b \<Longrightarrow> True"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Abs
  then show ?case by (meson An_Pi)
next
  case An_CAbs
  then show ?case by (meson An_CPi)
next
  case (An_App G b rho A B a)
  from An_App.IH(1) obtain L where
    body: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    by (auto elim!: typing_piE)
  have body': "\<forall>x. x |\<notin>| L \<longrightarrow>
     AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using body by simp
  from ann_open_beta_tm[OF body' An_App.hyps(2)] show ?case by simp
next
  case (An_CApp G a1 a b A1 B g)
  from An_CApp.IH(1) obtain L where body:
    "\<forall>c. c |\<notin>| L \<longrightarrow>
      AnnTyping ((c,Co (Eq a b A1)) # G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
    by (auto elim!: typing_cpiE)
  have body': "\<forall>c. c |\<notin>| L \<longrightarrow>
      AnnTyping ((c,Co (Eq a b A1)) # G) (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co a_Star (g_Var_f c))"
    using body by simp
  from ann_open_beta_co[OF body' An_CApp.hyps(2)] show ?case by simp
next
  case An_Fam
  show ?case by (rule ann_weaken(2)[OF An_Fam.hyps(3) An_Fam.hyps(1)]) simp
qed (auto intro: An_Star ann_ctx ann_binding_tm)

lemma ann_pi_ctx:
  assumes "AnnTyping G A a_Star"
    "\<And>x. x |\<notin>| ctx_dom G \<Longrightarrow>
      AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  shows "AnnTyping G (a_Pi rho A B) a_Star"
  apply (rule typing_piI[unfolded append_Cons append_Nil, where L="ctx_dom G"])
  using assms by blast+

lemma ann_abs_ctx:
  assumes "AnnTyping G A a_Star"
    "\<And>x. x |\<notin>| ctx_dom G \<Longrightarrow>
      AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    "\<And>x. x |\<notin>| ctx_dom G \<Longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
  shows "AnnTyping G (a_Abs rho A b) (a_Pi rho A B)"
  apply (rule typing_absI[unfolded append_Cons append_Nil, where L="ctx_dom G"])
  using assms by blast+

lemma ann_fix_ety:
  assumes "AnnCtx G" "binds x (Tm a_Star) G"
  shows "AnnTyping G (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star"
  by (rule ann_pi_ctx) (use assms in \<open>auto intro!: An_Var An_ConsTm[simplified]\<close>)

lemma ann_fix_type:
  assumes ctx: "AnnCtx G"
  shows "AnnTyping G FixTy a_Star"
  unfolding FixTy_def
proof (rule ann_pi_ctx)
  show "AnnTyping G a_Star a_Star" by (rule An_Star[OF ctx])
next
  fix x
  let ?H = "(x,Tm a_Star) # G"
  let ?T = "a_Pi Rel (a_Var_f x) (a_Var_f x)"
  assume x: "x |\<notin>| ctx_dom G"
  have H: "AnnCtx ?H" using An_ConsTm[OF ctx An_Star[OF ctx] x] by simp
  have T: "AnnTyping ?H ?T a_Star" using H by (auto intro: ann_fix_ety)
  have "AnnTyping ?H (a_Pi Rel ?T (a_Var_f x)) a_Star"
  proof (rule ann_pi_ctx[OF T])
    fix y
    assume "y |\<notin>| ctx_dom ?H"
    from An_ConsTm[OF H T this] show "AnnTyping ((y,Tm ?T) # ?H)
      (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) a_Star"
      by (auto intro: An_Var)
  qed
  then show "AnnTyping ?H
    (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x)) a_Star"
    by simp
qed

lemma ann_fix_symbol: "AnnCtx G \<Longrightarrow> AnnTyping G (a_Fam Fix) FixTy"
  by (rule An_Fam[of G Fix FixDef FixTy])
     (auto simp: an_toplevel_def intro: ann_fix_type An_Empty)

lemma ann_fix_def:
  assumes ctx: "AnnCtx G"
  shows "AnnTyping G FixDef FixTy"
proof -
  let ?body = "a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
    (a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0)))"
  let ?result = "a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)"
  have "AnnTyping G (a_Abs Irrel a_Star ?body) (a_Pi Irrel a_Star ?result)"
  proof (rule ann_abs_ctx[OF An_Star[OF ctx]])
    fix x
    let ?H = "(x,Tm a_Star) # G"
    let ?T = "a_Pi Rel (a_Var_f x) (a_Var_f x)"
    let ?b = "a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_b 0))"
    assume x: "x |\<notin>| ctx_dom G"
    have H: "AnnCtx ?H" using An_ConsTm[OF ctx An_Star[OF ctx] x] by simp
    have T: "AnnTyping ?H ?T a_Star" using H by (auto intro: ann_fix_ety)
    have "AnnTyping ?H (a_Abs Rel ?T ?b) (a_Pi Rel ?T (a_Var_f x))"
    proof (rule ann_abs_ctx[OF T])
      fix f
      let ?J = "(f,Tm ?T) # ?H"
      assume f: "f |\<notin>| ctx_dom ?H"
      have J: "AnnCtx ?J" using An_ConsTm[OF H T f] by simp
      have arg: "AnnTyping ?J (a_Var_f x) a_Star" "AnnTyping ?J (a_Var_f f) ?T"
        using J by (auto intro: An_Var)
      have sym: "AnnTyping ?J (a_App (a_Fam Fix) Irrel (a_Var_f x)) (a_Pi Rel ?T (a_Var_f x))"
        using An_App[OF ann_fix_symbol[OF J, unfolded FixTy_def] arg(1)] by simp
      have "AnnTyping ?J (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_f f)) (a_Var_f x)"
        using An_App[OF sym arg(2)] by simp
      from An_App[OF arg(2) this] show "AnnTyping ?J
        (open_tm_wrt_tm ?b (a_Var_f f)) (open_tm_wrt_tm (a_Var_f x) (a_Var_f f))"
        by simp
    qed (simp add: Rho_Rel)
    then show "AnnTyping ?H (open_tm_wrt_tm ?body (a_Var_f x)) (open_tm_wrt_tm ?result (a_Var_f x))"
      by simp
  qed (simp add: Rho_IrrRel)
  then show ?thesis by (simp add: FixDef_def FixTy_def)
qed

lemma erase_app_general:
  "erase_tm (a_App a rho b) =
    a_App (erase_tm a) rho (case rho of Rel \<Rightarrow> erase_tm b | Irrel \<Rightarrow> a_Bullet)"
  by (cases rho) simp_all

lemma head_fv:
  assumes "head_reduction G a a'" "AnnTyping G a A"
  shows "fv_tm_tm_tm (erase_tm a') |\<subseteq>| fv_tm_tm_tm (erase_tm a)"
  using assms
proof (induction arbitrary: A rule: head_reduction.induct)
  case (An_AppAbs a rho T w)
  show ?case
  proof (cases rho)
    case Rel
    then show ?thesis using fv_open_tm_subset(1)
      by (auto simp: fsubset_iff erase_open_tm)
  next
    case Irrel
    with An_AppAbs.prems obtain L where
      irr: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck Irrel x (erase_tm (open_tm_wrt_tm w (a_Var_f x)))"
      by (auto elim!: typing_inv)
    obtain x where "x |\<notin>| L" using fresh_fset by blast
    with irr have unused: "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm (erase_tm w) (a_Var_f x))"
      by (auto simp: erase_open_tm elim!: RhoCheck.cases)
    from fv_open_tm_unused(1)[OF unused, of "erase_tm a"] Irrel
    show ?thesis by (simp add: erase_open_tm)
  qed
next
  case (An_AbsTerm G T L b b')
  from An_AbsTerm.prems obtain M B where body:
    "\<forall>x. x |\<notin>| M \<longrightarrow>
      AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    by (auto elim!: typing_inv)
  show ?case
  proof (rule fsubsetI)
    fix y
    assume hy: "y |\<in>| fv_tm_tm_tm (erase_tm (a_Abs Irrel T b'))"
    obtain x where choose: "x |\<notin>| finsert y (L |\<union>| M)"
      using fresh_fset[of "finsert y (L |\<union>| M)"] by blast
    have hx: "x |\<notin>| L" "x |\<notin>| M" "x \<noteq> y" using choose by simp_all
    have ty: "AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      by (rule body[rule_format, OF hx(2)])
    have "fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b' (a_Var_f x))) |\<subseteq>|
          fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
      using An_AbsTerm.IH[rule_format, OF hx(1)] ty
      unfolding append_Cons append_Nil by blast
    then have subset: "fv_tm_tm_tm (open_tm_wrt_tm (erase_tm b') (a_Var_f x)) |\<subseteq>|
       fv_tm_tm_tm (open_tm_wrt_tm (erase_tm b) (a_Var_f x))"
      by (simp add: erase_open_tm)
    have hy': "y |\<in>| fv_tm_tm_tm (erase_tm b')" using hy by simp
    have "y |\<in>| fv_tm_tm_tm (open_tm_wrt_tm (erase_tm b') (a_Var_f x))"
      by (rule fv_open_tm_superset(1)[OF hy'])
    from fv_open_tm_subset(1)[OF fsubsetD[OF subset this]] hx(3)
    show "y |\<in>| fv_tm_tm_tm (erase_tm (a_Abs Irrel T b))" by auto
  qed
qed (auto simp: erase_app_general erase_open_co an_toplevel_def FixDef_def fsubset_iff
          elim!: typing_inv split: relflag.splits)

lemma ann_conv_eq:
  "AnnTyping G (a_Conv a g) B \<Longrightarrow>
    \<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) g A B \<and> AnnTyping G B a_Star"
  by (auto elim!: typing_inv)

theorem preservation:
 "AnnTyping G a A \<Longrightarrow> head_reduction G a a' \<Longrightarrow> AnnTyping G a' A"
proof -
  assume assms: "AnnTyping G a A" "head_reduction G a a'"
  show "AnnTyping G a' A"
    using assms(2,1)
  proof (induction arbitrary: A rule: head_reduction.induct)
    case (An_AppLeft b G a a' rho)
    from An_AppLeft.prems obtain S T where ty: "AnnTyping G a (a_Pi rho S T)"
      and arg: "AnnTyping G b S" and out: "A = open_tm_wrt_tm T b"
      by (auto elim!: typing_inv(5))
    from An_App[OF An_AppLeft.IH[OF ty] arg] out show ?case by simp
  next
    case (An_AppAbs a rho T w G)
    from An_AppAbs.prems obtain S B where ty: "AnnTyping G (a_Abs rho T w) (a_Pi rho S B)"
      and arg: "AnnTyping G a S" and out: "A = open_tm_wrt_tm B a"
      by (auto elim!: typing_inv(5))
    from ty obtain L where dom: "S = T"
      and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
        AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm w (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      by (auto elim!: typing_inv(4))
    from ann_open_beta_tm[OF body arg[unfolded dom]] out show ?case by simp
  next
    case (An_CAppLeft g G a a')
    from An_CAppLeft.prems obtain x y S T where ty: "AnnTyping G a (a_CPi (Eq x y S) T)"
      and arg: "AnnDefEq G (ctx_dom G) g x y" and out: "A = open_tm_wrt_co T g"
      by (auto elim!: typing_inv(9))
    from An_CApp[OF An_CAppLeft.IH[OF ty] arg] out show ?case by simp
  next
    case (An_CAppCAbs phi b g G)
    from An_CAppCAbs.prems obtain x y S T where ty: "AnnTyping G (a_CAbs phi b) (a_CPi (Eq x y S) T)"
      and arg: "AnnDefEq G (ctx_dom G) g x y" and out: "A = open_tm_wrt_co T g"
      by (auto elim!: typing_inv(9))
    from ty obtain L where body: "\<forall>c. c |\<notin>| L \<longrightarrow>
      AnnTyping ((c,Co (Eq x y S)) # G) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co T (g_Var_f c))"
      by (auto elim!: typing_inv(8))
    from ann_open_beta_co[OF body arg] out show ?case by simp
  next
    case (An_AbsTerm G T L b b')
    from An_AbsTerm.prems obtain B M where result: "A = a_Pi Irrel T B"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
        AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      and rho: "\<forall>x. x |\<notin>| M \<longrightarrow> RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
      by (auto elim!: typing_inv(4))
    have new_body: "\<forall>x. x |\<notin>| (L |\<union>| M) \<longrightarrow>
        AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm b' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      using An_AbsTerm.IH body by auto
    have new_rho: "\<forall>x. x |\<notin>| (L |\<union>| M) \<longrightarrow> RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b' (a_Var_f x)))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| (L |\<union>| M)"
      then have x: "x |\<notin>| L" "x |\<notin>| M" by simp_all
      have red: "head_reduction ((x,Tm T) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))"
        using An_AbsTerm.IH[rule_format, OF x(1)] by simp
      have ty: "AnnTyping ((x,Tm T) # G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
        by (rule body[rule_format, OF x(2)])
      have unused: "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
        using rho[rule_format, OF x(2)] by (auto elim!: RhoCheck.cases)
      from head_fv[OF red ty] unused show "RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b' (a_Var_f x)))"
        by (meson fsubsetD Rho_IrrRel)
    qed
    show ?case unfolding result
      by (rule typing_absI[unfolded append_Cons append_Nil, OF An_AbsTerm.hyps(1) new_body new_rho])
  next
    case An_Axiom
    then show ?case
      by (auto simp: an_toplevel_def intro: ann_fix_def elim!: typing_inv(10))
  next
    case (An_ConvTerm g G a a')
    from An_ConvTerm.prems obtain T where ty: "AnnTyping G a T"
      and co: "AnnDefEq G (ctx_dom G) g T A" and out: "AnnTyping G A a_Star"
      by (auto elim!: typing_inv(6))
    from An_Conv[OF An_ConvTerm.IH[OF ty] co out] show ?case .
  next
    case (An_Combine g1 g2 v G)
    from An_Combine.prems obtain S T where typed: "AnnTyping G v S"
      and g1: "AnnDefEq G (ctx_dom G) g1 S T"
      and g2: "AnnDefEq G (ctx_dom G) g2 T A"
      and sty: "AnnTyping G A a_Star" "AnnTyping G T a_Star"
      by (fastforce elim!: typing_inv(6))
    have refl: "AnnDefEq G (ctx_dom G) (g_Refl a_Star) a_Star a_Star"
      by (meson An_Refl An_Star ann_ctx(2) typed)
    show ?case
      by (rule An_Conv[OF typed An_Trans[OF g1 g2 ann_type(2)[OF typed] sty(2) refl] sty(1)])
  next
    case (An_Push v G g rho A1 B1 A2 B2 b' b g')
    from An_Push.prems obtain T S U where source: "AnnTyping G v T"
      and co: "AnnDefEq G (ctx_dom G) g T (a_Pi rho S U)"
      and arg: "AnnTyping G b S" and out: "A = open_tm_wrt_tm U b"
      and pi: "AnnTyping G (a_Pi rho S U) a_Star"
      by (fastforce elim!: typing_inv(5,6))
    have ends: "T = a_Pi rho A1 B1" "S = A2" "U = B2"
      using ann_unique(4)[OF co An_Push.hyps(2)] by simp_all
    have pi1: "AnnTyping G (a_Pi rho A1 B1) a_Star"
      using ends source ann_type(2) by metis
    have pi2: "AnnTyping G (a_Pi rho A2 B2) a_Star"
      using pi ends by simp
    have domains: "AnnTyping G A1 a_Star" "AnnTyping G A2 a_Star"
      using pi1 pi2 by (auto elim!: typing_piE)
    have refl: "AnnDefEq G (ctx_dom G) (g_Refl a_Star) a_Star a_Star"
      by (meson An_Refl An_Star ann_ctx(2) source)
    have eqA: "AnnDefEq G (ctx_dom G) (g_PiFst g) A1 A2"
      using An_Push.hyps(2) by (rule An_PiFst)
    have f: "AnnDefEq G (ctx_dom G) (g_Sym (g_PiFst g)) A2 A1"
      using domains refl eqA by (rule An_Sym)
    have b': "AnnTyping G b' A1"
      using An_Conv[OF arg[unfolded ends] f domains(1)] An_Push.hyps(3) by simp
    have er: "erase_tm b' = erase_tm b" using An_Push.hyps(3) by simp
    have refl2: "AnnDefEq G (ctx_dom G) (g_Refl2 b' b (g_PiFst g)) b' b"
      by (rule An_EraseEq[OF b' arg[unfolded ends] er eqA])
    have eqB: "AnnDefEq G (ctx_dom G) g' (open_tm_wrt_tm B1 b') (open_tm_wrt_tm B2 b)"
      using An_PiSnd[OF An_Push.hyps(2) refl2 b' arg[unfolded ends]] An_Push.hyps(4) by simp
    have app: "AnnTyping G (a_App v rho b') (open_tm_wrt_tm B1 b')"
      using source[unfolded ends] b' by (rule An_App)
    have res: "AnnTyping G (open_tm_wrt_tm B2 b) a_Star"
      using ann_type(2)[OF An_Push.prems] out ends by simp
    show ?case unfolding out ends by (rule An_Conv[OF app eqB res])
  next
    case (An_CPush v G g phi1 A1 phi2 A2 g1' g1 g')
    from An_CPush.prems obtain T x y C B where source: "AnnTyping G v T"
      and co: "AnnDefEq G (ctx_dom G) g T (a_CPi (Eq x y C) B)"
      and arg: "AnnDefEq G (ctx_dom G) g1 x y" and out: "A = open_tm_wrt_co B g1"
      by (fastforce elim!: typing_inv(9,6))
    have ends: "T = a_CPi phi1 A1" "phi2 = Eq x y C" "B = A2"
      using ann_unique(4)[OF co An_CPush.hyps(2)] by simp_all
    obtain u w U where phi1: "phi1 = Eq u w U" by (cases phi1) auto
    have iso: "AnnIso G (ctx_dom G) (g_Sym (g_CPiFst g)) (Eq x y C) (Eq u w U)"
      using An_CPush.hyps(2) unfolding phi1 ends by (intro An_IsoSym An_CPiFst)
    have arg': "AnnDefEq G (ctx_dom G) g1' u w"
      using An_Cast[OF arg iso] An_CPush.hyps(3) by simp
    have app: "AnnTyping G (a_CApp v g1') (open_tm_wrt_co A1 g1')"
      using source[unfolded ends phi1] arg' by (rule An_CApp)
    have eq: "AnnDefEq G (ctx_dom G) g' (open_tm_wrt_co A1 g1') (open_tm_wrt_co A2 g1)"
      using An_CPiSnd[OF An_CPush.hyps(2)[unfolded phi1 ends] arg' arg] An_CPush.hyps(4) by simp
    have res: "AnnTyping G (open_tm_wrt_co A2 g1) a_Star"
      using ann_type(2)[OF An_CPush.prems] out ends by simp
    show ?case unfolding out ends by (rule An_Conv[OF app eq res])
  qed
qed

section \<open>Conversion of erased terms\<close>

text \<open>We use ordinary de Bruijn lambda terms as a model for erased conversion.
  The lambda substitution and parallel reduction lemmas below are adapted from
  Tobias Nipkow's @{text "HOL/Proofs/Lambda/Lambda.thy"} and
  @{text "HOL/Proofs/Lambda/ParRed.thy"} in the Isabelle distribution.\<close>

datatype dB =
    Var nat
  | App dB dB (infixl \<open>\<degree>\<close> 200)
  | Abs dB

primrec
  lift :: "[dB, nat] => dB"
where
    "lift (Var i) k = (if i < k then Var i else Var (i + 1))"
  | "lift (s \<degree> t) k = lift s k \<degree> lift t k"
  | "lift (Abs s) k = Abs (lift s (k + 1))"

primrec
  subst :: "[dB, dB, nat] => dB"  (\<open>_[_'/_]\<close> [300, 0, 0] 300)
where (* FIXME base names *)
    subst_Var: "(Var i)[s/k] =
      (if k < i then Var (i - 1) else if i = k then s else Var i)"
  | subst_App: "(t \<degree> u)[s/k] = t[s/k] \<degree> u[s/k]"
  | subst_Abs: "(Abs t)[s/k] = Abs (t[lift s 0 / k+1])"

declare subst_Var [simp del]

inductive beta :: "[dB, dB] => bool"  (infixl \<open>\<rightarrow>\<^sub>\<beta>\<close> 50)
  where
    beta [simp, intro!]: "Abs s \<degree> t \<rightarrow>\<^sub>\<beta> s[t/0]"
  | appL [simp, intro!]: "s \<rightarrow>\<^sub>\<beta> t \<Longrightarrow> s \<degree> u \<rightarrow>\<^sub>\<beta> t \<degree> u"
  | appR [simp, intro!]: "s \<rightarrow>\<^sub>\<beta> t \<Longrightarrow> u \<degree> s \<rightarrow>\<^sub>\<beta> u \<degree> t"
  | abs [simp, intro!]: "s \<rightarrow>\<^sub>\<beta> t \<Longrightarrow> Abs s \<rightarrow>\<^sub>\<beta> Abs t"

abbreviation
  beta_reds :: "[dB, dB] => bool"  (infixl \<open>\<rightarrow>\<^sub>\<beta>\<^sup>*\<close> 50) where
  "s \<rightarrow>\<^sub>\<beta>\<^sup>* t == beta\<^sup>*\<^sup>* s t"

inductive_cases beta_cases [elim!]:
  "Var i \<rightarrow>\<^sub>\<beta> t"
  "Abs r \<rightarrow>\<^sub>\<beta> s"
  "s \<degree> t \<rightarrow>\<^sub>\<beta> u"

declare if_not_P [simp] not_less_eq [simp]
  \<comment> \<open>don't add \<open>r_into_rtrancl[intro!]\<close>\<close>

subsection \<open>Congruence rules\<close>

lemma rtrancl_beta_Abs [intro!]:
    "s \<rightarrow>\<^sub>\<beta>\<^sup>* s' \<Longrightarrow> Abs s \<rightarrow>\<^sub>\<beta>\<^sup>* Abs s'"
  by (induct set: rtranclp) (blast intro: rtranclp.rtrancl_into_rtrancl)+

lemma rtrancl_beta_AppL:
    "s \<rightarrow>\<^sub>\<beta>\<^sup>* s' \<Longrightarrow> s \<degree> t \<rightarrow>\<^sub>\<beta>\<^sup>* s' \<degree> t"
  by (induct set: rtranclp) (blast intro: rtranclp.rtrancl_into_rtrancl)+

lemma rtrancl_beta_AppR:
    "t \<rightarrow>\<^sub>\<beta>\<^sup>* t' \<Longrightarrow> s \<degree> t \<rightarrow>\<^sub>\<beta>\<^sup>* s \<degree> t'"
  by (induct set: rtranclp) (blast intro: rtranclp.rtrancl_into_rtrancl)+

lemma rtrancl_beta_App [intro]:
    "\<lbrakk>s \<rightarrow>\<^sub>\<beta>\<^sup>* s'; t \<rightarrow>\<^sub>\<beta>\<^sup>* t'\<rbrakk> \<Longrightarrow> s \<degree> t \<rightarrow>\<^sub>\<beta>\<^sup>* s' \<degree> t'"
  by (blast intro!: rtrancl_beta_AppL rtrancl_beta_AppR intro: rtranclp_trans)

subsection \<open>Substitution-lemmas\<close>

lemma subst_eq [simp]: "(Var k)[u/k] = u"
  by (simp add: subst_Var)

lemma subst_gt [simp]: "i < j \<Longrightarrow> (Var j)[u/i] = Var (j - 1)"
  by (simp add: subst_Var)

lemma subst_lt [simp]: "j < i \<Longrightarrow> (Var j)[u/i] = Var j"
  by (simp add: subst_Var)

lemma lift_lift:
    "i < k + 1 \<Longrightarrow> lift (lift t i) (Suc k) = lift (lift t k) i"
  by (induct t arbitrary: i k) auto

lemma lift_subst [simp]:
    "j < i + 1 \<Longrightarrow> lift (t[s/j]) i = (lift t (i + 1)) [lift s i / j]"
  by (induct t arbitrary: i j s)
    (simp_all add: diff_Suc subst_Var lift_lift split: nat.split)

lemma lift_subst_lt:
    "i < j + 1 \<Longrightarrow> lift (t[s/j]) i = (lift t i) [lift s i / j + 1]"
  by (induct t arbitrary: i j s) (simp_all add: subst_Var lift_lift)

lemma subst_lift [simp]:
    "(lift t k)[s/k] = t"
  by (induct t arbitrary: k s) simp_all

lemma subst_subst:
    "i < j + 1 \<Longrightarrow> t[lift v i / Suc j][u[v/j]/i] = t[u/i][v/j]"
  by (induct t arbitrary: i j u v)
    (simp_all add: diff_Suc subst_Var lift_lift [symmetric] lift_subst_lt
      split: nat.split)

inductive par_beta :: "[dB, dB] => bool"  (infixl \<open>=>\<close> 50)
  where
    var [simp, intro!]: "Var n => Var n"
  | abs [simp, intro!]: "s => t ==> Abs s => Abs t"
  | app [simp, intro!]: "[| s => s'; t => t' |] ==> s \<degree> t => s' \<degree> t'"
  | beta [simp, intro!]: "[| s => s'; t => t' |] ==> (Abs s) \<degree> t => s'[t'/0]"

inductive_cases par_beta_cases [elim!]:
  "Var n => t"
  "Abs s => Abs t"
  "(Abs s) \<degree> t => u"
  "s \<degree> t => u"
  "Abs s => t"

subsection \<open>Inclusions\<close>

text \<open>\<open>beta \<subseteq> par_beta \<subseteq> beta\<^sup>*\<close> \medskip\<close>

lemma par_beta_varL [simp]:
    "(Var n => t) = (t = Var n)"
  by blast

lemma par_beta_refl [simp]: "t => t"  (* par_beta_refl [intro!] causes search to blow up *)
  by (induct t) simp_all

lemma beta_subset_par_beta: "beta <= par_beta"
  apply (rule predicate2I)
  apply (erule beta.induct)
     apply (blast intro!: par_beta_refl)+
  done

lemma par_beta_subset_beta: "par_beta \<le> beta\<^sup>*\<^sup>*"
  apply (rule predicate2I)
  apply (erule par_beta.induct)
     apply blast
    apply (blast del: rtranclp.rtrancl_refl intro: rtranclp.rtrancl_into_rtrancl)+
      \<comment> \<open>@{thm[source] rtrancl_refl} complicates the proof by increasing the branching factor\<close>
  done

subsection \<open>Misc properties of \<open>par_beta\<close>\<close>

lemma par_beta_lift [simp]:
    "t => t' \<Longrightarrow> lift t n => lift t' n"
  by (induct t arbitrary: t' n) fastforce+

lemma par_beta_subst:
    "s => s' \<Longrightarrow> t => t' \<Longrightarrow> t[s/n] => t'[s'/n]"
  apply (induct t arbitrary: s s' t' n)
    apply (simp add: subst_Var)
   apply (erule par_beta_cases)
    apply simp
   apply (simp add: subst_subst [symmetric])
   apply (fastforce intro!: par_beta_lift)
  apply fastforce
  done

lemma lambda_parallel_diamond_aux:
  "\<forall>a b. par_beta a b \<longrightarrow> (\<forall>c. par_beta a c \<longrightarrow> (\<exists>d. par_beta b d \<and> par_beta c d))"
  apply (rule impI[THEN allI[THEN allI]])
  apply (erule par_beta.induct)
     apply (blast intro!: par_beta_subst)+
  done

lemma lambda_parallel_diamond:
  "par_beta a b \<Longrightarrow> par_beta a c \<Longrightarrow> \<exists>d. par_beta b d \<and> par_beta c d"
  using lambda_parallel_diamond_aux by blast

lemma lambda_parallel_strip:
  assumes "par_beta\<^sup>*\<^sup>* a c" "par_beta a b"
  shows "\<exists>d. par_beta\<^sup>*\<^sup>* b d \<and> par_beta c d"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step c c')
  then obtain d where "par_beta\<^sup>*\<^sup>* b d" "par_beta c d" by blast
  with step.hyps obtain d' where "par_beta d d'" "par_beta c' d'"
    using lambda_parallel_diamond by blast
  with \<open>par_beta\<^sup>*\<^sup>* b d\<close> show ?case
    by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

lemma lambda_parallel_confluent:
  assumes "par_beta\<^sup>*\<^sup>* a b" "par_beta\<^sup>*\<^sup>* a c"
  shows "\<exists>d. par_beta\<^sup>*\<^sup>* b d \<and> par_beta\<^sup>*\<^sup>* c d"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by blast
next
  case (step b b')
  then obtain d where "par_beta\<^sup>*\<^sup>* b d" "par_beta\<^sup>*\<^sup>* c d" by blast
  from lambda_parallel_strip[OF this(1) step.hyps(2)] obtain d'
    where "par_beta\<^sup>*\<^sup>* b' d'" "par_beta d d'" by blast
  with \<open>par_beta\<^sup>*\<^sup>* c d\<close> show ?case
    by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

lemma lambda_beta_confluent:
  "beta\<^sup>*\<^sup>* a b \<Longrightarrow> beta\<^sup>*\<^sup>* a c \<Longrightarrow>
    \<exists>d. beta\<^sup>*\<^sup>* b d \<and> beta\<^sup>*\<^sup>* c d"
proof -
  assume b: "beta\<^sup>*\<^sup>* a b" and c: "beta\<^sup>*\<^sup>* a c"
  have to_par: "\<And>a b. beta\<^sup>*\<^sup>* a b \<Longrightarrow> par_beta\<^sup>*\<^sup>* a b"
    by (rule predicate2D[OF rtranclp_mono[OF beta_subset_par_beta]])
  have from_par: "\<And>a b. par_beta\<^sup>*\<^sup>* a b \<Longrightarrow> beta\<^sup>*\<^sup>* a b"
    using predicate2D[OF rtranclp_mono[OF par_beta_subset_beta]] by simp
  show ?thesis
    using lambda_parallel_confluent[OF to_par[OF b] to_par[OF c]] from_par by blast
qed

definition lambda_join where
  "lambda_join a b \<longleftrightarrow> (\<exists>c. beta\<^sup>*\<^sup>* a c \<and> beta\<^sup>*\<^sup>* b c)"

lemma lambda_join_refl [simp]: "lambda_join a a"
  unfolding lambda_join_def by auto

lemma lambda_join_sym: "lambda_join a b \<Longrightarrow> lambda_join b a"
  unfolding lambda_join_def by blast

lemma lambda_join_trans: "lambda_join a b \<Longrightarrow> lambda_join b c \<Longrightarrow> lambda_join a c"
  unfolding lambda_join_def by (meson lambda_beta_confluent rtranclp_trans)

lemma lambda_join_steps: "beta\<^sup>*\<^sup>* a b \<Longrightarrow> lambda_join a b"
  unfolding lambda_join_def by blast

lemma lambda_join_Abs: "lambda_join a b \<Longrightarrow> lambda_join (Abs a) (Abs b)"
  unfolding lambda_join_def by blast

lemma lambda_join_App:
  "lambda_join a b \<Longrightarrow> lambda_join c d \<Longrightarrow> lambda_join (a \<degree> c) (b \<degree> d)"
  unfolding lambda_join_def by (meson rtrancl_beta_App)

fun lambda_spine where
  "lambda_spine h [] = h"
| "lambda_spine h (a # as) = lambda_spine (h \<degree> a) as"

lemma spine_append [simp]:
  "lambda_spine h (xs @ ys) = lambda_spine (lambda_spine h xs) ys"
  by (induction xs arbitrary: h) auto

lemma spine_var_shape [simp]: "lambda_spine (Var i) xs \<noteq> Abs a"
  by (induction xs rule: rev_induct) auto

lemma spine_var_inject:
  "lambda_spine (Var i) xs = lambda_spine (Var j) ys \<Longrightarrow> i = j \<and> xs = ys"
proof (induction xs arbitrary: ys rule: rev_induct)
  case Nil
  then show ?case by (cases ys rule: rev_cases) auto
next
  case (snoc x xs)
  then show ?case by (cases ys rule: rev_cases) auto
qed

lemma lambda_spine_step:
  "beta (lambda_spine (Var i) xs) b \<Longrightarrow>
    \<exists>ys. b = lambda_spine (Var i) ys \<and> list_all2 (beta\<^sup>*\<^sup>*) xs ys"
proof (induction xs arbitrary: b rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc x xs)
  have step: "beta (lambda_spine (Var i) xs \<degree> x) b" using snoc.prems by simp
  from step consider
    (left) t where "beta (lambda_spine (Var i) xs) t" "b = t \<degree> x"
  | (right) t where "beta x t" "b = lambda_spine (Var i) xs \<degree> t"
    by (auto elim!: beta_cases)
  then show ?case
  proof cases
    case (left t)
    from snoc.IH[OF left(1)] obtain ys where ys:
      "t = lambda_spine (Var i) ys" "list_all2 (beta\<^sup>*\<^sup>*) xs ys" by blast
    show ?thesis
      apply (rule exI[of _ "ys @ [x]"])
      using left(2) ys by (auto intro: list_all2_appendI)
  next
    case (right t)
    show ?thesis
      apply (rule exI[of _ "xs @ [t]"])
      using right by (auto intro: list_all2_appendI r_into_rtranclp simp: list_all2_refl)
  qed
qed

lemma lambda_spine_steps:
  "beta\<^sup>*\<^sup>* (lambda_spine (Var i) xs) b \<Longrightarrow>
    \<exists>ys. b = lambda_spine (Var i) ys \<and> list_all2 (beta\<^sup>*\<^sup>*) xs ys"
  by (induction rule: rtranclp_induct)
     (auto simp: list_all2_refl dest!: lambda_spine_step
       intro: list_all2_trans[OF rtranclp_trans])

lemma lambda_join_spineD:
  assumes "lambda_join (lambda_spine (Var i) xs) (lambda_spine (Var j) ys)"
  shows "i = j \<and> list_all2 lambda_join xs ys"
proof -
  obtain u where left: "beta\<^sup>*\<^sup>* (lambda_spine (Var i) xs) u"
    and right: "beta\<^sup>*\<^sup>* (lambda_spine (Var j) ys) u"
    using assms unfolding lambda_join_def by blast
  obtain us vs where a: "u = lambda_spine (Var i) us" "list_all2 (beta\<^sup>*\<^sup>*) xs us"
    and b: "u = lambda_spine (Var j) vs" "list_all2 (beta\<^sup>*\<^sup>*) ys vs"
    using lambda_spine_steps[OF left] lambda_spine_steps[OF right] by blast
  have "i = j" "us = vs" using a(1) b(1) by (metis spine_var_inject)+
  with a(2) b(2) show ?thesis
    by (auto simp: list_all2_conv_all_nth lambda_join_def; blast)
qed

definition fix_delta where "fix_delta = Abs (Var 1 \<degree> (Var 0 \<degree> Var 0))"
definition fix_lambda where "fix_lambda = Abs (Abs (fix_delta \<degree> fix_delta))"

fun pi_tag :: "relflag \<Rightarrow> nat" where
  "pi_tag Rel = 1"
| "pi_tag Irrel = 2"

fun encode :: "nat \<Rightarrow> (nat \<Rightarrow> dB) \<Rightarrow> tm \<Rightarrow> dB"
and encode_constraint :: "nat \<Rightarrow> (nat \<Rightarrow> dB) \<Rightarrow> f_constraint \<Rightarrow> dB list" where
  "encode d F a_Star = Var d"
| "encode d F (a_Var_b i) = Var i"
| "encode d F (a_Var_f x) = F x"
| "encode d F (a_Abs rho A b) = Abs (encode (Suc d) (\<lambda>x. lift (F x) 0) b)"
| "encode d F (a_UAbs rho b) = Abs (encode (Suc d) (\<lambda>x. lift (F x) 0) b)"
| "encode d F (a_App a rho b) = (encode d F a \<degree> encode d F b)"
| "encode d F (a_Fam i) = (if i = Fix then fix_lambda else Var (d + i + 5))"
| "encode d F (a_Const i) = Var (d + i + 5)"
| "encode d F (a_Pi rho A B) = lambda_spine (Var (d + pi_tag rho))
    [encode d F A, Abs (encode (Suc d) (\<lambda>x. lift (F x) 0) B)]"
| "encode d F (a_Conv a g) = encode d F a"
| "encode d F (a_CPi phi B) = lambda_spine (Var (d + 3)) (encode_constraint d F phi @ [encode d F B])"
| "encode d F (a_CAbs phi b) = encode d F b"
| "encode d F (a_UCAbs b) = encode d F b"
| "encode d F (a_CApp a g) = encode d F a"
| "encode d F a_Bullet = Var (d + 4)"
| "encode d F (a_DataCon i) = Var d"
| "encode d F (a_Case a bs) = Var d"
| "encode_constraint d F (Eq a b A) = [encode d F a, encode d F b, encode d F A]"

lemma lift_spine [simp]:
  "lift (lambda_spine h xs) k = lambda_spine (lift h k) (map (\<lambda>a. lift a k) xs)"
  by (induction xs arbitrary: h) simp_all

lemma subst_spine [simp]:
  "(lambda_spine h xs)[a/k] = lambda_spine (h[a/k]) (map (\<lambda>b. b[a/k]) xs)"
  by (induction xs arbitrary: h) simp_all

lemma lift_fix_lambda [simp]: "lift fix_lambda k = fix_lambda"
  by (simp add: fix_lambda_def fix_delta_def)

lemma encode_lift:
  "scope_tm k n a \<Longrightarrow> k \<le> d \<Longrightarrow>
   lift (encode d F a) k = encode (Suc d) (\<lambda>x. lift (F x) k) a"
  "(bs::brs) = bs"
  "(g::co) = g"
  "scope_constraint k n phi \<Longrightarrow> k \<le> d \<Longrightarrow>
   map (\<lambda>a. lift a k) (encode_constraint d F phi) =
     encode_constraint (Suc d) (\<lambda>x. lift (F x) k) phi"
  by (induction a and bs and g and phi arbitrary: k n d F and and and k n d F
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: lift_lift[of 0, simplified] split: relflag.splits)

lemma encode_open_tm:
  "scope_tm 0 n u \<Longrightarrow> k \<le> d \<Longrightarrow>
   encode d F (open_tm_wrt_tm_rec k u a) =
   (encode (Suc d) (\<lambda>x. lift (F x) k) a)[encode d F u/k]"
  "(bs::brs) = bs"
  "(g::co) = g"
  "scope_tm 0 n u \<Longrightarrow> k \<le> d \<Longrightarrow>
    encode_constraint d F (open_constraint_wrt_tm_rec k u phi) =
    map (\<lambda>a. a[encode d F u/k]) (encode_constraint (Suc d) (\<lambda>x. lift (F x) k) phi)"
  by (induction a and bs and g and phi arbitrary: k d F and and and k d F
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: encode_lift lift_lift[of 0, simplified] fix_lambda_def fix_delta_def subst_Var add.commute
        split: if_splits relflag.splits)

lemma encode_open_co:
  "encode d F (open_tm_wrt_co_rec k g a) = encode d F a"
  "(bs::brs) = bs"
  "(h::co) = h"
  "encode_constraint d F (open_constraint_wrt_co_rec k g phi) = encode_constraint d F phi"
  by (induction a and bs and h and phi arbitrary: k d F and and and k d F
      rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma lift_env_update:
  "(\<lambda>y. lift (if y = x then v else F y) 0) = ((\<lambda>y. lift (F y) 0)(x := lift v 0))"
  by (rule ext) simp

lemma encode_fresh:
  "x |\<notin>| vars_tm a \<Longrightarrow> encode d (F(x := v)) a = encode d F a"
  "(bs::brs) = bs"
  "(g::co) = g"
  "x |\<notin>| vars_constraint phi \<Longrightarrow>
    encode_constraint d (F(x := v)) phi = encode_constraint d F phi"
  by (induction a and bs and g and phi arbitrary: d F v and and and d F v
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: lift_env_update)

lemma encode_open_as_bound:
  "scope_tm (Suc k) n a \<Longrightarrow> F x = Var k \<Longrightarrow>
   encode d F (open_tm_wrt_tm_rec k (a_Var_f x) a) = encode d F a"
  "(bs::brs) = bs"
  "(g::co) = g"
  "scope_constraint (Suc k) n phi \<Longrightarrow> F x = Var k \<Longrightarrow>
   encode_constraint d F (open_constraint_wrt_tm_rec k (a_Var_f x) phi) = encode_constraint d F phi"
  by (induction a and bs and g and phi arbitrary: k n d F and and and k n d F
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

definition converted where
  "converted a b \<longleftrightarrow> (\<forall>d F. lambda_join (encode d F a) (encode d F b))"

lemma converted_refl [simp]: "converted a a"
  by (simp add: converted_def)

lemma converted_sym: "converted a b \<Longrightarrow> converted b a"
  by (auto simp: converted_def intro: lambda_join_sym)

lemma converted_trans: "converted a b \<Longrightarrow> converted b c \<Longrightarrow> converted a c"
  unfolding converted_def by (meson lambda_join_trans)

lemma converted_app:
  "converted a a' \<Longrightarrow> converted b b' \<Longrightarrow>
   converted (a_App a rho b) (a_App a' rho b')"
  by (auto simp: converted_def intro: lambda_join_App)

lemma converted_body:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    converted (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))"
    and sc: "scope_tm 1 0 b" "scope_tm 1 0 b'"
  shows "lambda_join (encode (Suc d) (\<lambda>y. lift (F y) 0) b)
     (encode (Suc d) (\<lambda>y. lift (F y) 0) b')"
proof -
  obtain x where fresh: "x |\<notin>| L" "x |\<notin>| vars_tm b" "x |\<notin>| vars_tm b'"
    using fresh_fset[of "L |\<union>| vars_tm b |\<union>| vars_tm b'"] by auto
  let ?E = "(\<lambda>y. lift (F y) 0)(x := Var 0)"
  from body fresh have "lambda_join
    (encode (Suc d) ?E (open_tm_wrt_tm b (a_Var_f x)))
    (encode (Suc d) ?E (open_tm_wrt_tm b' (a_Var_f x)))"
    by (auto simp: converted_def)
  then show ?thesis using fresh sc
    by (simp add: encode_open_as_bound encode_fresh)
qed

lemma converted_abs:
  "(\<forall>x. x |\<notin>| L \<longrightarrow>
     converted (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm b' (a_Var_f x))) \<Longrightarrow>
    scope_tm 1 0 b \<Longrightarrow> scope_tm 1 0 b' \<Longrightarrow> converted (a_UAbs rho b) (a_UAbs rho b')"
  by (auto simp: converted_def[of "a_UAbs rho b" "a_UAbs rho b'"]
     intro!: lambda_join_Abs converted_body)

lemma converted_pi:
  "converted A A' \<Longrightarrow>
    (\<forall>x. x |\<notin>| L \<longrightarrow>
      converted (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) \<Longrightarrow>
    scope_tm 1 0 B \<Longrightarrow> scope_tm 1 0 B' \<Longrightarrow>
    converted (a_Pi rho A B) (a_Pi rho A' B')"
  by (auto simp: converted_def[of "a_Pi rho A B" "a_Pi rho A' B'"]
       intro!: lambda_join_App lambda_join_Abs converted_body dest: converted_def[THEN iffD1])

lemma converted_cpi:
  "converted a a' \<Longrightarrow> converted b b' \<Longrightarrow> converted A A' \<Longrightarrow> converted B B' \<Longrightarrow>
   converted (a_CPi (Eq a b A) B) (a_CPi (Eq a' b' A') B')"
  by (auto simp: converted_def intro!: lambda_join_App)

lemma converted_pi_fst:
  assumes cv: "converted (a_Pi rho A B) (a_Pi sig A' B')"
  shows "rho = sig" and "converted A A'"
proof -
  have parts: "d + pi_tag rho = d + pi_tag sig \<and> lambda_join (encode d F A) (encode d F A')" for d F
  proof -
    have j: "lambda_join
      (lambda_spine (Var (d + pi_tag rho)) [encode d F A, Abs (encode (Suc d) (\<lambda>x. lift (F x) 0) B)])
      (lambda_spine (Var (d + pi_tag sig)) [encode d F A', Abs (encode (Suc d) (\<lambda>x. lift (F x) 0) B')])"
      using cv[unfolded converted_def, rule_format, of d F] by (simp only: encode.simps)
    from lambda_join_spineD[OF j] show ?thesis by simp
  qed
  then show "rho = sig" by (cases rho; cases sig) simp_all
  from parts show "converted A A'" unfolding converted_def by blast
qed

lemma converted_pi_snd:
  assumes conv: "converted (a_Pi rho A B) (a_Pi rho A' B')"
    and arg: "converted a a'" "scope_tm 0 0 a" "scope_tm 0 0 a'"
  shows "converted (open_tm_wrt_tm B a) (open_tm_wrt_tm B' a')"
proof (unfold converted_def, intro allI)
  fix d :: nat and F :: "nat \<Rightarrow> dB"
  let ?E = "\<lambda>x. lift (F x) 0"
  have j: "lambda_join
    (lambda_spine (Var (d + pi_tag rho)) [encode d F A, Abs (encode (Suc d) ?E B)])
    (lambda_spine (Var (d + pi_tag rho)) [encode d F A', Abs (encode (Suc d) ?E B')])"
    using conv[unfolded converted_def, rule_format, of d F] by (simp only: encode.simps)
  from lambda_join_spineD[OF j]
  have abs: "lambda_join (Abs (encode (Suc d) ?E B)) (Abs (encode (Suc d) ?E B'))" by simp
  have "lambda_join (Abs (encode (Suc d) ?E B) \<degree> encode d F a)
                    (Abs (encode (Suc d) ?E B') \<degree> encode d F a')"
    using abs arg(1) by (auto simp: converted_def intro: lambda_join_App)
  then show "lambda_join (encode d F (open_tm_wrt_tm B a)) (encode d F (open_tm_wrt_tm B' a'))"
    using arg(2,3) unfolding encode_open_tm(1)[OF arg(2) zero_le]
      encode_open_tm(1)[OF arg(3) zero_le]
    by (meson beta.beta r_into_rtranclp lambda_join_steps lambda_join_trans lambda_join_sym)
qed

lemma converted_cpiD:
  assumes cv: "converted (a_CPi (Eq a b A) B) (a_CPi (Eq a' b' A') B')"
  shows "converted a a'" "converted b b'" "converted A A'" "converted B B'"
proof -
  have parts: "lambda_join (encode d F a) (encode d F a') \<and> lambda_join (encode d F b) (encode d F b') \<and>
    lambda_join (encode d F A) (encode d F A') \<and> lambda_join (encode d F B) (encode d F B')" for d F
  proof -
    have j: "lambda_join
      (lambda_spine (Var (d + 3)) [encode d F a, encode d F b, encode d F A, encode d F B])
      (lambda_spine (Var (d + 3)) [encode d F a', encode d F b', encode d F A', encode d F B'])"
      using cv[unfolded converted_def, rule_format, of d F]
      by (simp only: encode.simps encode_constraint.simps append_Cons append_Nil)
    from lambda_join_spineD[OF j] show ?thesis by simp
  qed
  show "converted a a'" "converted b b'" "converted A A'" "converted B B'"
    using parts unfolding converted_def by blast+
qed

lemma converted_pi_not_star: "converted (a_Pi rho A B) a_Star \<Longrightarrow> False"
proof -
  assume cv: "converted (a_Pi rho A B) a_Star"
  have j: "lambda_join (lambda_spine (Var (0 + pi_tag rho))
      [encode 0 Var A, Abs (encode (Suc 0) (\<lambda>x. lift (Var x) 0) B)])
      (lambda_spine (Var 0) [])"
    using cv[unfolded converted_def, rule_format, of 0 Var]
    by (simp only: encode.simps lambda_spine.simps(1))
  from lambda_join_spineD[OF j] show False by (cases rho) auto
qed

lemma converted_cpi_not_star: "converted (a_CPi phi B) a_Star \<Longrightarrow> False"
proof -
  assume cv: "converted (a_CPi phi B) a_Star"
  have j: "lambda_join (lambda_spine (Var (0 + 3)) (encode_constraint 0 Var phi @ [encode 0 Var B]))
      (lambda_spine (Var 0) [])"
    using cv[unfolded converted_def, rule_format, of 0 Var]
    by (simp only: encode.simps lambda_spine.simps(1))
  from lambda_join_spineD[OF j] show False by simp
qed

lemma converted_pi_not_cpi: "converted (a_Pi rho A B) (a_CPi phi B') \<Longrightarrow> False"
proof -
  assume cv: "converted (a_Pi rho A B) (a_CPi phi B')"
  have j: "lambda_join (lambda_spine (Var (0 + pi_tag rho))
      [encode 0 Var A, Abs (encode (Suc 0) (\<lambda>x. lift (Var x) 0) B)])
      (lambda_spine (Var (0 + 3)) (encode_constraint 0 Var phi @ [encode 0 Var B']))"
    using cv[unfolded converted_def, rule_format, of 0 Var]
    by (simp only: encode.simps)
  from lambda_join_spineD[OF j] show False by (cases rho) auto
qed

lemmas converted_outer = converted_pi_not_star converted_cpi_not_star converted_pi_not_cpi

lemma converted_beta_app:
  "scope_tm 0 n b \<Longrightarrow>
   converted (a_App (a_UAbs rho a) rho b) (open_tm_wrt_tm a b)"
  by (auto simp: converted_def encode_open_tm
       intro!: lambda_join_steps r_into_rtranclp beta.beta)

lemma fix_unfolding_db:
  "lambda_join fix_lambda
    (Abs (Abs (Var 0 \<degree> ((fix_lambda \<degree> v) \<degree> Var 0))))"
proof -
  have one: "beta (fix_delta \<degree> fix_delta) (Var 0 \<degree> (fix_delta \<degree> fix_delta))"
    using beta.beta[of "Var 1 \<degree> (Var 0 \<degree> Var 0)" fix_delta]
    by (simp add: fix_delta_def subst_Var)
  have two: "beta (fix_lambda \<degree> v) (Abs (fix_delta \<degree> fix_delta))"
    using beta.beta[of "Abs (fix_delta \<degree> fix_delta)" v]
    by (simp add: fix_lambda_def fix_delta_def subst_Var)
  have three: "beta (Abs (fix_delta \<degree> fix_delta) \<degree> Var 0) (fix_delta \<degree> fix_delta)"
    using beta.beta[of "fix_delta \<degree> fix_delta" "Var 0"]
    by (simp add: fix_delta_def subst_Var)
  let ?target = "Abs (Abs (Var 0 \<degree> (fix_delta \<degree> fix_delta)))"
  have left: "beta\<^sup>*\<^sup>* fix_lambda ?target"
    unfolding fix_lambda_def by (intro r_into_rtranclp beta.abs one)
  have mid: "beta\<^sup>*\<^sup>* ((fix_lambda \<degree> v) \<degree> Var 0) (fix_delta \<degree> fix_delta)"
    using beta.appL[OF two, of "Var 0"] three by (meson r_into_rtranclp rtranclp.rtrancl_into_rtrancl)
  have right: "beta\<^sup>*\<^sup>* (Abs (Abs (Var 0 \<degree> ((fix_lambda \<degree> v) \<degree> Var 0)))) ?target"
    using mid by (intro rtrancl_beta_Abs rtrancl_beta_AppR)
  show ?thesis using left right unfolding lambda_join_def by blast
qed

lemma converted_fix:
  "converted (a_Fam Fix) (erase_tm FixDef)"
  by (simp add: converted_def FixDef_def fix_unfolding_db)

lemma par_converted:
  "Par G D a b \<Longrightarrow> scope_tm 0 0 a \<and> scope_tm 0 0 b \<and> converted a b"
  "MultiPar G D a b \<Longrightarrow> True"
  "joins G D a b \<Longrightarrow> True"
proof (induction rule: Par_MultiPar_joins.inducts)
  case (Par_Beta G D a rho a' b b')
  then have h: "converted a (a_UAbs rho a')" "converted b b'" "scope_tm 0 0 b'"
    by auto
  have "converted (a_App a rho b) (open_tm_wrt_tm a' b')"
    by (rule converted_trans[OF converted_app[OF h(1,2)] converted_beta_app[OF h(3)]])
  with Par_Beta show ?case by (auto intro: scope_open_tm_subst)
next
  case (Par_Abs L G D a a' rho)
  then have s: "scope_tm (Suc 0) 0 a" "scope_tm (Suc 0) 0 a'"
    by (auto simp: scope_open_tm imp_conjR all_conj_distrib cofinite_constant)
  with Par_Abs show ?case by (auto intro: converted_abs)
next
  case (Par_Pi G D A A' L B B' rho)
  then have s: "scope_tm (Suc 0) 0 B" "scope_tm (Suc 0) 0 B'"
    by (auto simp: scope_open_tm imp_conjR all_conj_distrib cofinite_constant)
  with Par_Pi show ?case by (auto intro: converted_pi)
next
  case (Par_CAbs L G D a a')
  then show ?case
    by (auto simp: scope_open_co converted_def encode_open_co imp_conjR all_conj_distrib cofinite_constant)
next
  case Par_CPi
  then show ?case
    by (auto simp: scope_open_co converted_def encode_open_co imp_conjR all_conj_distrib cofinite_constant
         intro!: lambda_join_App)
next
  case Par_Axiom
  then show ?case using converted_fix
    by (auto simp: toplevel_def erase_sig_def an_toplevel_def FixDef_def)
qed (auto simp: converted_def encode_open_co
      intro: lc_scope scope_open_co_subst lambda_join_App)

lemma beta_converted:
  assumes "Beta a b"
  shows "converted a b"
  using assms
proof cases
  case Beta_AppAbs
  then show ?thesis by (auto intro: converted_beta_app lc_scope)
next
  case Beta_CAppCAbs
  then show ?thesis by (auto simp: converted_def encode_open_co)
next
  case Beta_Axiom
  then show ?thesis by (auto simp: toplevel_def erase_sig_def an_toplevel_def intro: converted_fix)
qed

definition sound_context where
  "sound_context G D \<longleftrightarrow>
    (\<forall>c a b T. binds c (Co (Eq a b T)) G \<longrightarrow> c |\<in>| D \<longrightarrow>
      converted (erase_tm a) (erase_tm b))"

lemma good_sound_context:
  assumes "AnnGood G D"
  shows "sound_context G D"
proof (unfold sound_context_def, intro allI impI)
  fix c a b T
  assume "binds c (Co (Eq a b T)) G"
  then have "binds c (Co (Eq (erase_tm a) (erase_tm b) (erase_tm T))) (erase_context G)"
    unfolding erase_context_def by force
  moreover assume "c |\<in>| D"
  ultimately obtain e where "Par (erase_context G) D (erase_tm a) e"
                        "Par (erase_context G) D (erase_tm b) e"
    using assms unfolding AnnGood_def Good_def by blast
  then show "converted (erase_tm a) (erase_tm b)"
    by (meson converted_sym converted_trans par_converted(1))
qed

lemma erase_term_adjust:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm b' (a_Var_f x) =
     open_tm_wrt_tm b (a_Conv (a_Var_f x) g)) \<Longrightarrow> erase_tm b' = erase_tm b"
  by (rule cofinite_open_tm_tm_eq[where k=0 and L=L and M="{||}"])
     (metis erase_open_tm erase_tm.simps(3,11))

lemma erase_co_adjust:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_co b' (g_Var_f x) = open_tm_wrt_co b (f x)"
  shows "erase_tm b' = erase_tm b"
proof -
  obtain x where "x |\<notin>| L" using fresh_fset by blast
  from assms[rule_format, OF this]
  show ?thesis by (metis erase_open_co(1))
qed

fun converted_constraint where
  "converted_constraint (Eq a b A) (Eq a' b' A') =
    (converted (erase_tm a) (erase_tm a') \<and>
     converted (erase_tm b) (erase_tm b') \<and>
     converted (erase_tm A) (erase_tm A'))"

lemma ann_converted:
  "AnnPropWff G phi \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> True"
  "AnnIso G D g p q \<Longrightarrow> sound_context G D \<Longrightarrow> converted_constraint p q"
  "AnnDefEq G D g a b \<Longrightarrow> sound_context G D \<Longrightarrow> converted (erase_tm a) (erase_tm b)"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_CPiFst G D g p A q B)
  obtain a b T where p: "p = Eq a b T" by (cases p) auto
  obtain c d U where q: "q = Eq c d U" by (cases q) auto
  have j: "converted (a_CPi (Eq (erase_tm a) (erase_tm b) (erase_tm T)) (erase_tm A))
      (a_CPi (Eq (erase_tm c) (erase_tm d) (erase_tm U)) (erase_tm B))"
    using An_CPiFst.IH[OF An_CPiFst.prems] by (simp add: p q)
  from converted_cpiD(1-3)[OF j] show ?case by (simp add: p q)
next
  case (An_IsoSym G D g phi1 phi2)
  obtain a b T where p: "phi1 = Eq a b T" by (cases phi1) auto
  obtain c d U where q: "phi2 = Eq c d U" by (cases phi2) auto
  have components:
    "converted (erase_tm a) (erase_tm c)" "converted (erase_tm b) (erase_tm d)" "converted (erase_tm T) (erase_tm U)"
    using An_IsoSym.IH[OF An_IsoSym.prems] by (simp add: p q)+
  from converted_sym[OF components(1)] converted_sym[OF components(2)] converted_sym[OF components(3)]
  show ?case by (simp add: p q)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have eras: "erase_tm B3 = erase_tm B2"
    using An_PiCong.hyps by (meson erase_term_adjust)
  have sc: "scope_tm 1 0 (erase_tm B1)" "scope_tm 1 0 (erase_tm B2)"
    using An_PiCong.hyps ann_typing_scope erase_scope(1)
    by (fastforce simp: One_nat_def)+
  have eq: "\<forall>x. x |\<notin>| L \<longrightarrow>
    converted (open_tm_wrt_tm (erase_tm B1) (a_Var_f x))
              (open_tm_wrt_tm (erase_tm B2) (a_Var_f x))"
    using An_PiCong.IH An_PiCong.prems by (auto simp: sound_context_def erase_open_tm)
  show ?case using converted_pi[OF _ eq sc] An_PiCong.IH(1) An_PiCong.prems eras by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have eras: "erase_tm b3 = erase_tm b2"
    using An_AbsCong.hyps by (meson erase_term_adjust)
  have eq: "\<forall>x. x |\<notin>| L \<longrightarrow>
    converted (open_tm_wrt_tm (erase_tm b1) (a_Var_f x))
              (open_tm_wrt_tm (erase_tm b2) (a_Var_f x))"
    using An_AbsCong.IH An_AbsCong.prems by (auto simp: sound_context_def erase_open_tm)
  obtain x where x: "x |\<notin>| L" using fresh_fset by blast
  have obs: "AnnDefEq ((x,Tm A1) # G) D (open_co_wrt_tm g2 (a_Var_f x))
      (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    using An_AbsCong.IH(2)[rule_format, OF x]
    unfolding append_Cons append_Nil by blast
  have shape: "scope_tm 1 0 b1" "scope_tm 1 0 b2"
    using ann_eq_scope[OF obs] by (simp add: One_nat_def scope_open_tm)+
  have sc: "scope_tm 1 0 (erase_tm b1)" "scope_tm 1 0 (erase_tm b2)"
    using erase_scope(1)[OF shape(1)] erase_scope(1)[OF shape(2)] by auto
  show ?case using converted_abs[OF eq sc, of rho] eras by simp
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  have eras: "erase_tm B3 = erase_tm B2"
    by (rule erase_co_adjust[where f="\<lambda>c. g_Cast (g_Var_f c) (g_Sym g1)", OF An_CPiCong.hyps(2)])
  obtain c where fresh: "c |\<notin>| L" "c |\<notin>| D"
    using fresh_fset[of "L |\<union>| D"] by auto
  then have "converted (erase_tm B1) (erase_tm B2)"
    using An_CPiCong.IH An_CPiCong.prems by (auto simp: sound_context_def erase_open_co)
  with An_CPiCong.IH(1) An_CPiCong.prems eras show ?case
    by (cases phi1; cases phi2) (auto intro: converted_cpi)
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  have eras: "erase_tm a3 = erase_tm a2"
    by (rule erase_co_adjust[where f="\<lambda>c. g_Cast (g_Var_f c) (g_Sym g1)", OF An_CAbsCong.hyps(2)])
  obtain c where fresh: "c |\<notin>| L" "c |\<notin>| D"
    using fresh_fset[of "L |\<union>| D"] by auto
  have good: "sound_context ((c,Co phi1) # G) D"
    using An_CAbsCong.prems fresh(2) by (auto simp: sound_context_def)
  have "converted (erase_tm a1) (erase_tm a2)"
    using An_CAbsCong.IH(2)[rule_format, OF fresh(1)] good
    by (auto simp: append_Cons erase_open_co)
  with eras show ?case by (simp add: converted_def)
next
  case An_PiSnd
  then show ?case
    by (auto simp: erase_open_tm intro: converted_pi_snd dest: ann_typing_scope[THEN conjunct1] erase_scope(1))
next
  case An_PropCong
  then show ?case by simp
next
  case An_IsoConv
  then show ?case by simp
next
  case An_Assn
  then show ?case by (auto simp: sound_context_def)
next
  case An_Refl
  then show ?case by simp
next
  case An_EraseEq
  then show ?case by simp
next
  case An_Sym
  from converted_sym[OF An_Sym.IH(4)[OF An_Sym.prems]] show ?case .
next
  case An_Trans
  from converted_trans[OF An_Trans.IH(1,2)[OF An_Trans.prems]] show ?case .
next
  case An_Beta
  then show ?case by (meson beta_converted)
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (cases rho)
    case Rel
    with converted_app[OF An_AppCong.IH(1,2)[OF An_AppCong.prems], of Rel]
    show ?thesis by simp
  next
    case Irrel
    with converted_app[OF An_AppCong.IH(1)[OF An_AppCong.prems] converted_refl[of a_Bullet], of Irrel]
    show ?thesis by simp
  qed
next
  case An_PiFst
  from An_PiFst.IH[OF An_PiFst.prems, unfolded erase_tm.simps]
  show ?case by (rule converted_pi_fst(2))
next
  case An_CAppCong
  from An_CAppCong.IH(1)[OF An_CAppCong.prems] show ?case by (simp add: converted_def)
next
  case An_CPiSnd
  from converted_cpiD(4)[OF An_CPiSnd.IH(1)[OF An_CPiSnd.prems,
      unfolded erase_tm.simps erase_constraint.simps]]
  show ?case by (simp add: erase_open_co)
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  from An_Cast.IH(2)[OF An_Cast.prems]
  have left: "converted (erase_tm b) (erase_tm a)" and right: "converted (erase_tm a') (erase_tm b')"
    by (auto intro: converted_sym)
  from converted_trans[OF converted_trans[OF left An_Cast.IH(1)[OF An_Cast.prems]] right]
  show ?case .
next
  case An_IsoSnd
  from An_IsoSnd.IH[OF An_IsoSnd.prems] show ?case by simp
qed (rule TrueI)+

lemma subst_head:
  "head_reduction G a b \<Longrightarrow> subst_context z u g E G H \<Longrightarrow>
    head_reduction H (subst_tm z u g a) (subst_tm z u g b)"
proof (induction arbitrary: H rule: head_reduction.induct)
  case (An_AbsTerm G A L b b')
  have t: "AnnTyping H (subst_tm z u g A) a_Star"
    using An_AbsTerm.hyps(1) An_AbsTerm.prems by (metis ann_subst(2) subst_tm.simps(1))
  let ?L = "finsert z (L |\<union>| ctx_dom H)"
  note scope = subst_contextD(2,3)[OF An_AbsTerm.prems]
  have body: "\<forall>x. x |\<notin>| ?L \<longrightarrow>
    head_reduction ((x,Tm (subst_tm z u g A)) # H) (open_tm_wrt_tm (subst_tm z u g b) (a_Var_f x))
       (open_tm_wrt_tm (subst_tm z u g b') (a_Var_f x))"
  proof (intro allI impI)
    fix x
    assume fresh: "x |\<notin>| ?L"
    have ctx: "subst_context z u g E ((x,Tm A) # G) ((x,Tm (subst_tm z u g A)) # H)"
      using An_AbsTerm.prems fresh t by (auto intro: subst_context_tm)
    have "head_reduction ((x,Tm (subst_tm z u g A)) # H)
         (subst_tm z u g (open_tm_wrt_tm b (a_Var_f x)))
         (subst_tm z u g (open_tm_wrt_tm b' (a_Var_f x)))"
      using An_AbsTerm.IH ctx fresh by (simp only: append_Cons append_Nil) blast
    then show "head_reduction ((x,Tm (subst_tm z u g A)) # H)
        (open_tm_wrt_tm (subst_tm z u g b) (a_Var_f x))
        (open_tm_wrt_tm (subst_tm z u g b') (a_Var_f x))"
      using fresh by (simp add: subst_open_tm scope)
  qed
  show ?case
    unfolding subst_tm.simps
    by (rule head_reduction.An_AbsTerm[unfolded append_Cons append_Nil, OF t body])
next
  case (An_AppLeft b G a a' rho)
  have lc: "lc_tm (subst_tm z u g b)"
    by (rule subst_lc(1)[OF scope_lc(1)[OF subst_contextD(2)[OF An_AppLeft.prems]]
       scope_lc(3)[OF subst_contextD(3)[OF An_AppLeft.prems]] An_AppLeft.hyps(1)])
  from head_reduction.An_AppLeft[OF lc An_AppLeft.IH[OF An_AppLeft.prems]]
  show ?case by simp
next
  case (An_AppAbs a rho A w G)
  note subscope = subst_contextD(2,3)[OF An_AppAbs.prems]
  note closed = scope_lc(1)[OF subscope(1)] scope_lc(3)[OF subscope(2)]
  have a: "lc_tm (subst_tm z u g a)"
    by (rule subst_lc(1)[OF closed An_AppAbs.hyps(1)])
  have v: "Value (a_Abs rho (subst_tm z u g A) (subst_tm z u g w))"
    using subst_value(2)[OF An_AppAbs.hyps(2) closed] by simp
  from head_reduction.An_AppAbs[OF a v] show ?case by (simp add: subst_open_tm subscope)
next
  case (An_CAppLeft g0 G a a')
  have lc: "lc_co (subst_co z u g g0)"
    by (rule subst_lc(2)[OF scope_lc(1)[OF subst_contextD(2)[OF An_CAppLeft.prems]]
       scope_lc(3)[OF subst_contextD(3)[OF An_CAppLeft.prems]] An_CAppLeft.hyps(1)])
  from head_reduction.An_CAppLeft[OF lc An_CAppLeft.IH[OF An_CAppLeft.prems]]
  show ?case by simp
next
  case (An_CAppCAbs phi b g0 G)
  note subscope = subst_contextD(2,3)[OF An_CAppCAbs.prems]
  note closed = scope_lc(1)[OF subscope(1)] scope_lc(3)[OF subscope(2)]
  have cl: "lc_constraint (subst_constraint z u g phi)"
    by (rule subst_lc(3)[OF closed An_CAppCAbs.hyps(1)])
  have tm: "lc_tm (a_CAbs (subst_constraint z u g phi) (subst_tm z u g b))"
    using subst_lc(1)[OF closed An_CAppCAbs.hyps(2)] by simp
  note co = subst_lc(2)[OF closed An_CAppCAbs.hyps(3)]
  from head_reduction.An_CAppCAbs[OF cl tm co] show ?case by (simp add: subst_open_co subscope)
next
  case (An_Axiom F a A G)
  have "head_reduction H (a_Fam F) a" by (rule head_reduction.An_Axiom[OF An_Axiom.hyps])
  with An_Axiom.hyps show ?case by (auto simp: an_toplevel_def FixDef_def)
next
  case (An_ConvTerm g0 G a a')
  have lc: "lc_co (subst_co z u g g0)"
    by (rule subst_lc(2)[OF scope_lc(1)[OF subst_contextD(2)[OF An_ConvTerm.prems]]
       scope_lc(3)[OF subst_contextD(3)[OF An_ConvTerm.prems]] An_ConvTerm.hyps(1)])
  from head_reduction.An_ConvTerm[OF lc An_ConvTerm.IH[OF An_ConvTerm.prems]]
  show ?case by simp
next
  case (An_Combine g1 g2 v G)
  note subscope = subst_contextD(2,3)[OF An_Combine.prems]
  note closed = scope_lc(1)[OF subscope(1)] scope_lc(3)[OF subscope(2)]
  from head_reduction.An_Combine[OF subst_lc(2)[OF closed An_Combine.hyps(1)]
      subst_lc(2)[OF closed An_Combine.hyps(2)] subst_value(2)[OF An_Combine.hyps(3) closed], of H]
  show ?case by simp
next
  case (An_Push v G g0 rho A1 B1 A2 B2 b' b g')
  note subscope = subst_contextD(2,3)[OF An_Push.prems]
  note closed = scope_lc(1)[OF subscope(1)] scope_lc(3)[OF subscope(2)]
  note v = subst_value(2)[OF An_Push.hyps(1) closed]
  have eq: "AnnDefEq H (ctx_dom H) (subst_co z u g g0)
    (a_Pi rho (subst_tm z u g A1) (subst_tm z u g B1))
    (a_Pi rho (subst_tm z u g A2) (subst_tm z u g B2))"
    using ann_subst(4)[OF An_Push.hyps(2) An_Push.prems, unfolded subst_contextD(4)[OF An_Push.prems]] by simp
  from head_reduction.An_Push[where b="subst_tm z u g b", OF v eq refl refl] An_Push.hyps(3,4)
  show ?case by simp
next
  case (An_CPush v G g0 phi1 A1 phi2 A2 g1' g1 g')
  note subscope = subst_contextD(2,3)[OF An_CPush.prems]
  note closed = scope_lc(1)[OF subscope(1)] scope_lc(3)[OF subscope(2)]
  note v = subst_value(2)[OF An_CPush.hyps(1) closed]
  have eq: "AnnDefEq H (ctx_dom H) (subst_co z u g g0)
    (a_CPi (subst_constraint z u g phi1) (subst_tm z u g A1))
    (a_CPi (subst_constraint z u g phi2) (subst_tm z u g A2))"
    using ann_subst(4)[OF An_CPush.hyps(2) An_CPush.prems, unfolded subst_contextD(4)[OF An_CPush.prems]] by simp
  show ?case
    unfolding An_CPush.hyps(3,4) subst_tm.simps subst_co.simps
    by (rule head_reduction.An_CPush[OF v eq refl refl])
qed

lemma subst_ctx_rename:
  assumes t: "AnnTyping G A a_Star"
    and fresh: "x |\<notin>| ctx_dom G" "z |\<notin>| ctx_dom G" "x \<noteq> z"
  shows "subst_context x (a_Var_f z) (g_Var_f x) {|z|} ((x,Tm A) # G) ((z,Tm A) # G)"
proof -
  have ctx: "AnnCtx G" by (rule ann_ctx(2)[OF t])
  have unchanged: "subst_tm x (a_Var_f z) (g_Var_f x) T = T" if bind: "binds y (Tm T) G" for y T
  proof (rule subst_unused(1))
    show "x |\<notin>| vars_tm T" using vars_context(5)[OF ctx fresh(1)] bind by blast
  qed
  have unchanged_co: "subst_tm x (a_Var_f z) (g_Var_f x) a = a \<and> subst_tm x (a_Var_f z) (g_Var_f x) b = b"
    if bind: "binds c (Co (Eq a b T)) G" for c a b T
    using subst_unused(1)[OF vars_ctx_eq(1)[OF ctx fresh(1) bind]]
          subst_unused(1)[OF vars_ctx_eq(2)[OF ctx fresh(1) bind]]
    by blast

  have A: "subst_tm x (a_Var_f z) (g_Var_f x) A = A"
    using vars_context(2)[OF t fresh(1)] by (auto intro: subst_unused)
  show ?thesis using t ctx fresh unchanged unchanged_co A
    by (auto simp: subst_context_def subst_avail_def
         intro!: fset_eqI An_Var An_Assn An_ConsTm[simplified] dest: fresh_binding ctx_has_var)
qed

lemma open_close_rename:
  "open_tm_wrt_tm_rec k (a_Var_f z) (close_tm_tm k x a) = subst_tm x (a_Var_f z) (g_Var_f x) a"
  "open_brs_wrt_tm_rec k (a_Var_f z) (close_brs_tm k x bs) = subst_brs x (a_Var_f z) (g_Var_f x) bs"
  "open_co_wrt_tm_rec k (a_Var_f z) (close_co_tm k x g) = subst_co x (a_Var_f z) (g_Var_f x) g"
  "open_constraint_wrt_tm_rec k (a_Var_f z) (close_constraint_tm k x phi) =
    subst_constraint x (a_Var_f z) (g_Var_f x) phi"
  by (induction a and bs and g and phi arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma progress_irrel_abs:
  assumes A: "AnnTyping G A a_Star" and xf: "x |\<notin>| ctx_dom G" "x |\<notin>| vars_tm b"
    and p: "CoercedValue (open_tm_wrt_tm b (a_Var_f x)) \<or>
      (\<exists>c. head_reduction ((x,Tm A) # G) (open_tm_wrt_tm b (a_Var_f x)) c)"
  shows "CoercedValue (a_Abs Irrel A b) \<or> (\<exists>c. head_reduction G (a_Abs Irrel A b) c)"
  using p
proof
  let ?L = "finsert x (ctx_dom G)"
  assume val: "CoercedValue (open_tm_wrt_tm b (a_Var_f x))"
  have body: "\<forall>z. z |\<notin>| ?L \<longrightarrow> CoercedValue (open_tm_wrt_tm b (a_Var_f z))"
  proof (intro allI impI)
    fix z
    assume "z |\<notin>| ?L"
    from subst_value(1)[where z=x, OF val lc_a_Var_f[of z] lc_g_Var_f[of x]]
    show "CoercedValue (open_tm_wrt_tm b (a_Var_f z))"
      by (simp add: subst_open_tm subst_unused xf)
  qed
  from CV[OF value_abs_irrelI[OF ann_typing_lc[OF A] body]] show ?thesis by blast
next
  let ?L = "finsert x (ctx_dom G)"
  assume "\<exists>c. head_reduction ((x,Tm A) # G) (open_tm_wrt_tm b (a_Var_f x)) c"
  then obtain c where red: "head_reduction ((x,Tm A) # G) (open_tm_wrt_tm b (a_Var_f x)) c" by blast
  have body: "\<forall>z. z |\<notin>| ?L \<longrightarrow>
    head_reduction ((z,Tm A) # G) (open_tm_wrt_tm b (a_Var_f z))
      (open_tm_wrt_tm (close_tm_tm 0 x c) (a_Var_f z))"
  proof (intro allI impI)
    fix z
    assume fresh: "z |\<notin>| ?L"
    have ctx: "subst_context x (a_Var_f z) (g_Var_f x) {|z|} ((x,Tm A) # G) ((z,Tm A) # G)"
      using fresh by (auto intro!: subst_ctx_rename[OF A xf(1)])
    from subst_head[OF red ctx]
    show "head_reduction ((z,Tm A) # G) (open_tm_wrt_tm b (a_Var_f z))
      (open_tm_wrt_tm (close_tm_tm 0 x c) (a_Var_f z))"
      by (simp add: subst_open_tm subst_unused xf open_close_rename)
  qed
  from head_reduction.An_AbsTerm[unfolded append_Cons append_Nil, OF A body] show ?thesis by blast
qed

inductive_cases unannotated_typingE:
  "AnnTyping G (a_UAbs rho b) T"
  "AnnTyping G (a_UCAbs b) T"

lemma typed_value:
  "CoercedValue v \<Longrightarrow> True"
  "Value v \<Longrightarrow> AnnTyping G v T \<Longrightarrow>
    T = a_Star \<or>
    (\<exists>rho A B b. T = a_Pi rho A B \<and> v = a_Abs rho A b) \<or>
    (\<exists>phi B b. T = a_CPi phi B \<and> v = a_CAbs phi b)"
  "value_type v \<Longrightarrow> True"
  by (induction rule: CoercedValue_Value_value_type.inducts)
     (auto elim!: unannotated_typingE typing_inv)

lemma converted_rev_outer:
  "converted a_Star (a_Pi rho A B) \<Longrightarrow> False"
  "converted a_Star (a_CPi phi B) \<Longrightarrow> False"
  "converted (a_CPi phi B) (a_Pi rho A B') \<Longrightarrow> False"
  by (meson converted_sym converted_outer)+

lemma converted_pi_source:
  assumes "Value v" "AnnTyping G v T"
    "converted (erase_tm T) (erase_tm (a_Pi rho A B))"
  obtains A' B' where "T = a_Pi rho A' B'"
  using typed_value(2)[OF assms(1,2)] assms(3)
  by (auto dest: converted_pi_fst(1) converted_outer converted_rev_outer; metis converted_pi_fst(1))

lemma converted_cpi_source:
  assumes "Value v" "AnnTyping G v T"
    "converted (erase_tm T) (erase_tm (a_CPi phi B))"
  obtains phi' B' where "T = a_CPi phi' B'"
  using typed_value(2)[OF assms(1,2)] assms(3)
  by (auto dest: converted_outer converted_rev_outer)

lemma progress_app:
  assumes t: "AnnTyping G a (a_Pi rho A B)" "AnnTyping G b A"
    and good: "sound_context G (ctx_dom G)"
    and p: "CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
  shows "\<exists>c. head_reduction G (a_App a rho b) c"
  using p
proof
  assume "CoercedValue a"
  then show ?thesis
  proof (cases rule: CoercedValue.cases)
    case CV
    with t show ?thesis using typed_value(2) ann_typing_lc
      by (fastforce intro: head_reduction.An_AppAbs)
  next
    case (CC g v)
    with t obtain T where tv: "AnnTyping G v T"
      and eq: "AnnDefEq G (ctx_dom G) g T (a_Pi rho A B)" by (meson ann_conv_eq)
    have v: "Value v" using CC by blast
    obtain A' B' where "T = a_Pi rho A' B'"
      using converted_pi_source[OF v tv ann_converted(4)[OF eq good]] by blast
    with eq CC show ?thesis by (fastforce intro: head_reduction.An_Push)
  qed
next
  assume "\<exists>a'. head_reduction G a a'"
  then show ?thesis by (meson t(2) ann_typing_lc head_reduction.An_AppLeft)
qed

lemma progress_capp:
  assumes t: "AnnTyping G a (a_CPi (Eq u v A) B)" "AnnDefEq G (ctx_dom G) g u v"
    and good: "sound_context G (ctx_dom G)"
    and p: "CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
  shows "\<exists>c. head_reduction G (a_CApp a g) c"
  using p
proof
  assume "CoercedValue a"
  then show ?thesis
  proof (cases rule: CoercedValue.cases)
    case CV
    then have val: "Value a" by simp
    from typed_value(2)[OF val t(1)] obtain b where abs: "a = a_CAbs (Eq u v A) b" by auto
    have lc: "lc_tm (a_CAbs (Eq u v A) b)" using ann_typing_lc[OF t(1)] abs by simp
    have phi: "lc_constraint (Eq u v A)" using lc_scope(4)[OF lc] by (simp add: scope_lc(4))
    from head_reduction.An_CAppCAbs[OF phi lc ann_defeq_lc[OF t(2)], of G] abs
    show ?thesis by blast
  next
    case (CC g0 w)
    with t obtain T where tv: "AnnTyping G w T"
      and eq: "AnnDefEq G (ctx_dom G) g0 T (a_CPi (Eq u v A) B)" by (meson ann_conv_eq)
    have v: "Value w" using CC by blast
    obtain p B' where "T = a_CPi p B'"
      using converted_cpi_source[OF v tv ann_converted(4)[OF eq good]] by blast
    with eq CC show ?thesis by (fastforce intro: head_reduction.An_CPush)
  qed
next
  assume "\<exists>a'. head_reduction G a a'"
  then show ?thesis by (meson t(2) ann_defeq_lc head_reduction.An_CAppLeft)
qed

definition unused_context where
  "unused_context G a \<longleftrightarrow>
    (\<forall>x A. binds x (Tm A) G \<longrightarrow> x |\<notin>| fv_tm_tm_tm (erase_tm a))"

lemma ann_progress:
  "AnnPropWff G phi \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> unused_context G a \<Longrightarrow> sound_context G (ctx_dom G) \<Longrightarrow>
   CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
  "AnnIso G D g p q \<Longrightarrow> True"
  "AnnDefEq G D g a b \<Longrightarrow> True"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Abs G A L a B rho)
  show ?case
  proof (cases rho)
    case Rel
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      using An_Abs.IH(2) by (simp only: append_Cons append_Nil) blast
    have ty: "AnnTyping G (a_Abs rho A a) (a_Pi rho A B)"
      by (rule typing_absI[unfolded append_Cons append_Nil, OF An_Abs.hyps(1) body An_Abs.hyps(2)])
    have lc: "lc_tm (a_Abs Rel A a)" using ann_typing_lc[OF ty] Rel by simp
    from CV[OF Value_AbsRel[OF ann_typing_lc[OF An_Abs.hyps(1)] lc]] Rel show ?thesis by blast
  next
    case Irrel
    obtain x where x: "x |\<notin>| L" "x |\<notin>| ctx_dom G" "x |\<notin>| vars_tm a"
      using fresh_fset[of "L |\<union>| ctx_dom G |\<union>| vars_tm a"] by auto
    have good: "sound_context ((x, Tm A) # G) (ctx_dom ((x,Tm A) # G))"
      using An_Abs.prems(2) x(2)
      by (auto simp: sound_context_def dest: ctx_has_var)
    have rhox: "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
      using An_Abs.hyps x(1) Irrel by (auto elim!: RhoCheck.cases)
    have unused: "unused_context ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))"
      unfolding unused_context_def
    proof (intro allI impI)
      fix y S
      assume bind: "binds y (Tm S) ((x,Tm A) # G)"
      show "y |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
      proof (cases "y = x")
        case True
        with rhox show ?thesis by simp
      next
        case False
        with bind have used: "binds y (Tm S) G" by auto
        have no_y: "y |\<notin>| fv_tm_tm_tm (erase_tm a)"
          using An_Abs.prems(1) used by (auto simp: unused_context_def)
        show ?thesis
        proof
          assume "y |\<in>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
          then have "y |\<in>| fv_tm_tm_tm (open_tm_wrt_tm (erase_tm a) (a_Var_f x))"
            by (simp add: erase_open_tm)
          from fv_open_tm_subset(1)[OF this] no_y False show False by simp
        qed
      qed
    qed
    have p: "CoercedValue (open_tm_wrt_tm a (a_Var_f x)) \<or>
      (\<exists>b. head_reduction ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) b)"
      using An_Abs.IH(2)[rule_format, OF x(1)] unused good unfolding append_Cons append_Nil by blast
    from progress_irrel_abs[OF An_Abs.hyps(1) x(2,3) p] Irrel show ?thesis by simp
  qed
next
  case (An_App G b rho A B a)
  have free: "unused_context G b"
    using An_App.prems(1) by (cases rho) (auto simp: unused_context_def)
  from progress_app[OF An_App.hyps An_App.prems(2) An_App.IH(1)[OF free An_App.prems(2)]]
  show ?case by blast
next
  case (An_CApp G a1 a b A1 B g)
  have free: "unused_context G a1"
    using An_CApp.prems(1) by (auto simp: unused_context_def)
  from progress_capp[OF An_CApp.hyps An_CApp.prems(2) An_CApp.IH(1)[OF free An_CApp.prems(2)]]
  show ?case by blast
next
  case (An_Conv G a A g B)
  have free: "unused_context G a" using An_Conv.prems(1) by (simp add: unused_context_def)
  have "CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
    by (rule An_Conv.IH(1)[OF free An_Conv.prems(2)])
  then show ?case
  proof
    assume "CoercedValue a"
    then show ?thesis
      using ann_defeq_lc[OF An_Conv.hyps(2)] by (cases rule: CoercedValue.cases)
        (auto intro: CC head_reduction.An_Combine)
  next
    assume "\<exists>a'. head_reduction G a a'"
    then show ?thesis using ann_defeq_lc[OF An_Conv.hyps(2)] by (meson head_reduction.An_ConvTerm)
  qed
next
  case An_Star
  show ?case by (blast intro: CV Value_Star)
next
  case An_Var
  then show ?case by (auto simp: unused_context_def)
next
  case (An_Pi L A G B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
     AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using An_Pi.IH(1) unfolding append_Cons append_Nil by blast
  have ty: "AnnTyping G (a_Pi rho A B) a_Star"
    by (rule typing_piI[unfolded append_Cons append_Nil, OF body An_Pi.hyps(1)])
  from CV[OF Value_Pi[OF ann_typing_lc[OF An_Pi.hyps(1)] ann_typing_lc[OF ty]]]
  show ?case by blast
next
  case (An_CPi G phi L B)
  have body: "\<forall>c. c |\<notin>| L \<longrightarrow>
     AnnTyping ((c,Co phi) # G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
    using An_CPi.IH(2) unfolding append_Cons append_Nil by blast
  have ty: "AnnTyping G (a_CPi phi B) a_Star"
    by (rule typing_cpiI[unfolded append_Cons append_Nil, OF An_CPi.hyps(1) body])
  from CV[OF Value_CPi[OF ann_prop_lc[OF An_CPi.hyps(1)] ann_typing_lc[OF ty]]]
  show ?case by blast
next
  case (An_CAbs G phi L a B)
  have body: "\<forall>c. c |\<notin>| L \<longrightarrow>
     AnnTyping ((c,Co phi) # G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))"
    using An_CAbs.IH(2) unfolding append_Cons append_Nil by blast
  have ty: "AnnTyping G (a_CAbs phi a) (a_CPi phi B)"
    by (rule typing_cabsI[unfolded append_Cons append_Nil, OF An_CAbs.hyps(1) body])
  from CV[OF Value_CAbs[OF ann_prop_lc[OF An_CAbs.hyps(1)] ann_typing_lc[OF ty]]]
  show ?case by blast
next
  case An_Fam
  from head_reduction.An_Axiom[OF An_Fam.hyps(2)] show ?case by blast
qed (rule TrueI)+

theorem progress:
 "irrelevant G (ctx_dom G) a \<Longrightarrow> AnnTyping G a A \<Longrightarrow>
  CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
proof -
  assume irr: "irrelevant G (ctx_dom G) a" and ty: "AnnTyping G a A"
  have free: "unused_context G a" and good: "AnnGood G (ctx_dom G)"
    using irr unfolding irrelevant_def unused_context_def by auto
  show "CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
    by (rule ann_progress(2)[OF ty free good_sound_context[OF good]])
qed

end
