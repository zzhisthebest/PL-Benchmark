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

ML \<open>
val rho_induct_true = Attrib.setup_config_bool \<^binding>\<open>rho_induct_true\<close> (K false);
\<close>

setup \<open>
  Simplifier.set_trace_ops
    {trace_invoke = fn {cterm, ...} => fn ctxt =>
       if Config.get ctxt rho_induct_true andalso
          exists (fn t => t aconv @{prop True})
            (Logic.strip_assums_hyp (Thm.term_of cterm))
       then Simplifier.add_simp @{thm True_implies_equals} ctxt
       else ctxt,
     trace_rrule = fn _ => fn ctxt => fn continue => continue ctxt,
     trace_simproc = fn _ => fn ctxt => fn continue => continue ctxt}
\<close>

declare [[rho_induct_true = true]]

inductive RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"

declare [[rho_induct_true = false]]

lemma supplied_Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
  by (rule RhoCheck.Rho_Rel)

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

inductive PropWff :: "f_ctx \<Rightarrow> f_constraint \<Rightarrow> bool" and Typing :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and Iso :: "f_ctx \<Rightarrow> available_props \<Rightarrow> f_constraint \<Rightarrow> f_constraint \<Rightarrow> bool" and DefEq :: "f_ctx \<Rightarrow> available_props \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" and Ctx :: "f_ctx \<Rightarrow> bool" where
  E_Wff: "(Typing G a A) \<Longrightarrow> (Typing G b A) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> PropWff G (Eq a b A)"
| E_Star: "(Ctx G) \<Longrightarrow> Typing G a_Star a_Star"
| E_Var: "(Ctx G) \<Longrightarrow> (binds x (Tm A) G) \<Longrightarrow> Typing G (a_Var_f x) A"
| E_Pi: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Typing ([(x, (Tm A))] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> Typing G (a_Pi rho A B) a_Star"
| E_Abs: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (Typing ([(x, (Tm A))] @ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x)))) \<Longrightarrow> Typing G (a_UAbs rho a) (a_Pi rho A B)"
| E_App: "(Typing G b (a_Pi Rel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> Typing G (a_App b Rel a) (open_tm_wrt_tm B a)"
| E_IApp: "(Typing G b (a_Pi Irrel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> Typing G (a_App b Irrel a_Bullet) (open_tm_wrt_tm B a)"
| E_Conv: "(Typing G a A) \<Longrightarrow> (DefEq G (ctx_dom G) A B a_Star) \<Longrightarrow> (Typing G B a_Star) \<Longrightarrow> Typing G a B"
| E_CPi: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Typing ([(c, (Co phi))] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star)) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> Typing G (a_CPi phi B) a_Star"
| E_CAbs: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (Typing ([(c, (Co phi))] @ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> Typing G (a_UCAbs a) (a_CPi phi B)"
| E_CApp: "(Typing G a1 (a_CPi (Eq a b A) B1)) \<Longrightarrow> (DefEq G (ctx_dom G) a b A) \<Longrightarrow> Typing G (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv)"
| E_Fam: "(Ctx G) \<Longrightarrow> (binds F (Ax a A) toplevel) \<Longrightarrow> (Typing [] A a_Star) \<Longrightarrow> Typing G (a_Fam F) A"
| E_PropCong: "(DefEq G D A1 A2 A) \<Longrightarrow> (DefEq G D B1 B2 A) \<Longrightarrow> Iso G D (Eq A1 B1 A) (Eq A2 B2 A)"
| E_IsoConv: "(DefEq G D A B a_Star) \<Longrightarrow> (PropWff G (Eq A1 A2 A)) \<Longrightarrow> (PropWff G (Eq A1 A2 B)) \<Longrightarrow> Iso G D (Eq A1 A2 A) (Eq A1 A2 B)"
| E_CPiFst: "(DefEq G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star) \<Longrightarrow> Iso G D phi1 phi2"
| E_Assn: "(Ctx G) \<Longrightarrow> (binds c (Co (Eq a b A)) G) \<Longrightarrow> (c |\<in>| D) \<Longrightarrow> DefEq G D a b A"
| E_Refl: "(Typing G a A) \<Longrightarrow> DefEq G D a a A"
| E_Sym: "(DefEq G D b a A) \<Longrightarrow> DefEq G D a b A"
| E_Trans: "(DefEq G D a a1 A) \<Longrightarrow> (DefEq G D a1 b A) \<Longrightarrow> DefEq G D a b A"
| E_Beta: "(Typing G a1 B) \<Longrightarrow> (Typing G a2 B) \<Longrightarrow> (Beta a1 a2) \<Longrightarrow> DefEq G D a1 a2 B"
| E_PiCong: "(DefEq G D A1 A2 a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (DefEq ([(x, (Tm A1))] @ G) D (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star)) \<Longrightarrow> (Typing G A1 a_Star) \<Longrightarrow> (Typing G (a_Pi rho A1 B1) a_Star) \<Longrightarrow> (Typing G (a_Pi rho A2 B2) a_Star) \<Longrightarrow> DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
| E_AbsCong: "(\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (DefEq ([(x, (Tm A1))] @ G) D (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)))) \<Longrightarrow> (Typing G A1 a_Star) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm b1 (a_Var_f x)))) \<Longrightarrow> (\<forall>x. (\<not> (x |\<in>| L)) \<longrightarrow> (RhoCheck rho x (open_tm_wrt_tm b2 (a_Var_f x)))) \<Longrightarrow> DefEq G D (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B)"
| E_AppCong: "(DefEq G D a1 b1 (a_Pi Rel A B)) \<Longrightarrow> (DefEq G D a2 b2 A) \<Longrightarrow> DefEq G D (a_App a1 Rel a2) (a_App b1 Rel b2) (open_tm_wrt_tm B a2)"
| E_IAppCong: "(DefEq G D a1 b1 (a_Pi Irrel A B)) \<Longrightarrow> (Typing G a A) \<Longrightarrow> DefEq G D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet) (open_tm_wrt_tm B a)"
| E_PiFst: "(DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star) \<Longrightarrow> DefEq G D A1 A2 a_Star"
| E_PiSnd: "(DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star) \<Longrightarrow> (DefEq G D a1 a2 A1) \<Longrightarrow> DefEq G D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star"
| E_CPiCong: "(Iso G D phi1 phi2) \<Longrightarrow> (\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (DefEq ([(c, (Co phi1))] @ G) D (open_tm_wrt_co A (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) a_Star)) \<Longrightarrow> (PropWff G phi1) \<Longrightarrow> (Typing G (a_CPi phi1 A) a_Star) \<Longrightarrow> (Typing G (a_CPi phi2 B) a_Star) \<Longrightarrow> DefEq G D (a_CPi phi1 A) (a_CPi phi2 B) a_Star"
| E_CAbsCong: "(\<forall>c. (\<not> (c |\<in>| L)) \<longrightarrow> (DefEq ([(c, (Co phi1))] @ G) D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)))) \<Longrightarrow> (PropWff G phi1) \<Longrightarrow> DefEq G D (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B)"
| E_CAppCong: "(DefEq G D a1 b1 (a_CPi (Eq a b A) B)) \<Longrightarrow> (DefEq G (ctx_dom G) a b A) \<Longrightarrow> DefEq G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv)"
| E_CPiSnd: "(DefEq G D (a_CPi (Eq a1 a2 A) B1) (a_CPi (Eq a1' a2' A') B2) a_Star) \<Longrightarrow> (DefEq G (ctx_dom G) a1 a2 A) \<Longrightarrow> (DefEq G (ctx_dom G) a1' a2' A') \<Longrightarrow> DefEq G D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star"
| E_Cast: "(DefEq G D a b A) \<Longrightarrow> (Iso G D (Eq a b A) (Eq a' b' A')) \<Longrightarrow> DefEq G D a' b' A'"
| E_EqConv: "(DefEq G D a b A) \<Longrightarrow> (DefEq G (ctx_dom G) A B a_Star) \<Longrightarrow> DefEq G D a b B"
| E_IsoSnd: "(Iso G D (Eq a b A) (Eq a' b' A')) \<Longrightarrow> DefEq G D A A' a_Star"
| E_Empty: "Ctx []"
| E_ConsTm: "(Ctx G) \<Longrightarrow> (Typing G A a_Star) \<Longrightarrow> (\<not> (x |\<in>| (ctx_dom G))) \<Longrightarrow> Ctx ([(x, (Tm A))] @ G)"
| E_ConsCo: "(Ctx G) \<Longrightarrow> (PropWff G phi) \<Longrightarrow> (\<not> (c |\<in>| (ctx_dom G))) \<Longrightarrow> Ctx ([(c, (Co phi))] @ G)"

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



fun scoped_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" and scoped_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool" and scoped_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool" and scoped_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "scoped_brs m n br_None = (True)"
| "scoped_brs m n (br_One K a brs5) = (scoped_tm m n a \<and> scoped_brs m n brs5)"
| "scoped_tm m n a_Star = (True)"
| "scoped_tm m n (a_Var_b idx) = (idx < m)"
| "scoped_tm m n (a_Var_f x) = (True)"
| "scoped_tm m n (a_Abs rho A b) = (scoped_tm m n A \<and> scoped_tm (Suc m) n b)"
| "scoped_tm m n (a_UAbs rho b) = (scoped_tm (Suc m) n b)"
| "scoped_tm m n (a_App a rho b) = (scoped_tm m n a \<and> scoped_tm m n b)"
| "scoped_tm m n (a_Fam F) = (True)"
| "scoped_tm m n (a_Const T) = (True)"
| "scoped_tm m n (a_Pi rho A B) = (scoped_tm m n A \<and> scoped_tm (Suc m) n B)"
| "scoped_tm m n (a_Conv a g) = (scoped_tm m n a \<and> scoped_co m n g)"
| "scoped_tm m n (a_CPi phi B) = (scoped_constraint m n phi \<and> scoped_tm m (Suc n) B)"
| "scoped_tm m n (a_CAbs phi b) = (scoped_constraint m n phi \<and> scoped_tm m (Suc n) b)"
| "scoped_tm m n (a_UCAbs b) = (scoped_tm m (Suc n) b)"
| "scoped_tm m n (a_CApp a g) = (scoped_tm m n a \<and> scoped_co m n g)"
| "scoped_tm m n a_Bullet = (True)"
| "scoped_tm m n (a_DataCon K) = (True)"
| "scoped_tm m n (a_Case a brs5) = (scoped_tm m n a \<and> scoped_brs m n brs5)"
| "scoped_constraint m n (Eq a b A) = (scoped_tm m n a \<and> scoped_tm m n b \<and> scoped_tm m n A)"
| "scoped_co m n g_Triv = (True)"
| "scoped_co m n (g_Var_b idx) = (idx < n)"
| "scoped_co m n (g_Var_f c) = (True)"
| "scoped_co m n (g_Beta a b) = (scoped_tm m n a \<and> scoped_tm m n b)"
| "scoped_co m n (g_Refl a) = (scoped_tm m n a)"
| "scoped_co m n (g_Refl2 a b g) = (scoped_tm m n a \<and> scoped_tm m n b \<and> scoped_co m n g)"
| "scoped_co m n (g_Sym g) = (scoped_co m n g)"
| "scoped_co m n (g_Trans g1 g2) = (scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_PiCong rho g1 g2) = (scoped_co m n g1 \<and> scoped_co (Suc m) n g2)"
| "scoped_co m n (g_AbsCong rho g1 g2) = (scoped_co m n g1 \<and> scoped_co (Suc m) n g2)"
| "scoped_co m n (g_AppCong g1 rho g2) = (scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_PiFst g) = (scoped_co m n g)"
| "scoped_co m n (g_CPiFst g) = (scoped_co m n g)"
| "scoped_co m n (g_IsoSnd g) = (scoped_co m n g)"
| "scoped_co m n (g_PiSnd g1 g2) = (scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_CPiCong g1 g3) = (scoped_co m n g1 \<and> scoped_co m (Suc n) g3)"
| "scoped_co m n (g_CAbsCong g1 g3 g4) = (scoped_co m n g1 \<and> scoped_co m (Suc n) g3 \<and> scoped_co m n g4)"
| "scoped_co m n (g_CAppCong g g1 g2) = (scoped_co m n g \<and> scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_CPiSnd g g1 g2) = (scoped_co m n g \<and> scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_Cast g1 g2) = (scoped_co m n g1 \<and> scoped_co m n g2)"
| "scoped_co m n (g_EqCong g1 A g2) = (scoped_co m n g1 \<and> scoped_tm m n A \<and> scoped_co m n g2)"
| "scoped_co m n (g_IsoConv phi1 phi2 g) = (scoped_constraint m n phi1 \<and> scoped_constraint m n phi2 \<and> scoped_co m n g)"
| "scoped_co m n (g_Eta a) = (scoped_tm m n a)"
| "scoped_co m n (g_Left g g') = (scoped_co m n g \<and> scoped_co m n g')"
| "scoped_co m n (g_Right g g') = (scoped_co m n g \<and> scoped_co m n g')"

fun replace_tm :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> tm \<Rightarrow> tm" and replace_brs :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> brs \<Rightarrow> brs" and replace_co :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> co \<Rightarrow> co" and replace_constraint :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "replace_brs term_subst co_subst br_None = br_None"
| "replace_brs term_subst co_subst (br_One K a brs5) = (br_One K (replace_tm term_subst co_subst a) (replace_brs term_subst co_subst brs5))"
| "replace_tm term_subst co_subst a_Star = a_Star"
| "replace_tm term_subst co_subst (a_Var_b idx) = (a_Var_b idx)"
| "replace_tm term_subst co_subst (a_Var_f x) = term_subst x"
| "replace_tm term_subst co_subst (a_Abs rho A b) = (a_Abs rho (replace_tm term_subst co_subst A) (replace_tm term_subst co_subst b))"
| "replace_tm term_subst co_subst (a_UAbs rho b) = (a_UAbs rho (replace_tm term_subst co_subst b))"
| "replace_tm term_subst co_subst (a_App a rho b) = (a_App (replace_tm term_subst co_subst a) rho (replace_tm term_subst co_subst b))"
| "replace_tm term_subst co_subst (a_Fam F) = (a_Fam F)"
| "replace_tm term_subst co_subst (a_Const T) = (a_Const T)"
| "replace_tm term_subst co_subst (a_Pi rho A B) = (a_Pi rho (replace_tm term_subst co_subst A) (replace_tm term_subst co_subst B))"
| "replace_tm term_subst co_subst (a_Conv a g) = (a_Conv (replace_tm term_subst co_subst a) (replace_co term_subst co_subst g))"
| "replace_tm term_subst co_subst (a_CPi phi B) = (a_CPi (replace_constraint term_subst co_subst phi) (replace_tm term_subst co_subst B))"
| "replace_tm term_subst co_subst (a_CAbs phi b) = (a_CAbs (replace_constraint term_subst co_subst phi) (replace_tm term_subst co_subst b))"
| "replace_tm term_subst co_subst (a_UCAbs b) = (a_UCAbs (replace_tm term_subst co_subst b))"
| "replace_tm term_subst co_subst (a_CApp a g) = (a_CApp (replace_tm term_subst co_subst a) (replace_co term_subst co_subst g))"
| "replace_tm term_subst co_subst a_Bullet = a_Bullet"
| "replace_tm term_subst co_subst (a_DataCon K) = (a_DataCon K)"
| "replace_tm term_subst co_subst (a_Case a brs5) = (a_Case (replace_tm term_subst co_subst a) (replace_brs term_subst co_subst brs5))"
| "replace_constraint term_subst co_subst (Eq a b A) = (Eq (replace_tm term_subst co_subst a) (replace_tm term_subst co_subst b) (replace_tm term_subst co_subst A))"
| "replace_co term_subst co_subst g_Triv = g_Triv"
| "replace_co term_subst co_subst (g_Var_b idx) = (g_Var_b idx)"
| "replace_co term_subst co_subst (g_Var_f c) = co_subst c"
| "replace_co term_subst co_subst (g_Beta a b) = (g_Beta (replace_tm term_subst co_subst a) (replace_tm term_subst co_subst b))"
| "replace_co term_subst co_subst (g_Refl a) = (g_Refl (replace_tm term_subst co_subst a))"
| "replace_co term_subst co_subst (g_Refl2 a b g) = (g_Refl2 (replace_tm term_subst co_subst a) (replace_tm term_subst co_subst b) (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_Sym g) = (g_Sym (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_Trans g1 g2) = (g_Trans (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_PiCong rho g1 g2) = (g_PiCong rho (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_AbsCong rho g1 g2) = (g_AbsCong rho (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_AppCong g1 rho g2) = (g_AppCong (replace_co term_subst co_subst g1) rho (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_PiFst g) = (g_PiFst (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_CPiFst g) = (g_CPiFst (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_IsoSnd g) = (g_IsoSnd (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_PiSnd g1 g2) = (g_PiSnd (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_CPiCong g1 g3) = (g_CPiCong (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g3))"
| "replace_co term_subst co_subst (g_CAbsCong g1 g3 g4) = (g_CAbsCong (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g3) (replace_co term_subst co_subst g4))"
| "replace_co term_subst co_subst (g_CAppCong g g1 g2) = (g_CAppCong (replace_co term_subst co_subst g) (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_CPiSnd g g1 g2) = (g_CPiSnd (replace_co term_subst co_subst g) (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_Cast g1 g2) = (g_Cast (replace_co term_subst co_subst g1) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_EqCong g1 A g2) = (g_EqCong (replace_co term_subst co_subst g1) (replace_tm term_subst co_subst A) (replace_co term_subst co_subst g2))"
| "replace_co term_subst co_subst (g_IsoConv phi1 phi2 g) = (g_IsoConv (replace_constraint term_subst co_subst phi1) (replace_constraint term_subst co_subst phi2) (replace_co term_subst co_subst g))"
| "replace_co term_subst co_subst (g_Eta a) = (g_Eta (replace_tm term_subst co_subst a))"
| "replace_co term_subst co_subst (g_Left g g') = (g_Left (replace_co term_subst co_subst g) (replace_co term_subst co_subst g'))"
| "replace_co term_subst co_subst (g_Right g g') = (g_Right (replace_co term_subst co_subst g) (replace_co term_subst co_subst g'))"

fun names_tm :: "tm \<Rightarrow> nat fset" and names_brs :: "brs \<Rightarrow> nat fset" and names_co :: "co \<Rightarrow> nat fset" and names_constraint :: "f_constraint \<Rightarrow> nat fset" where
  "names_brs br_None = ({||})"
| "names_brs (br_One K a brs5) = (names_tm a |\<union>| names_brs brs5)"
| "names_tm a_Star = ({||})"
| "names_tm (a_Var_b idx) = ({||})"
| "names_tm (a_Var_f x) = ({|x|})"
| "names_tm (a_Abs rho A b) = (names_tm A |\<union>| names_tm b)"
| "names_tm (a_UAbs rho b) = (names_tm b)"
| "names_tm (a_App a rho b) = (names_tm a |\<union>| names_tm b)"
| "names_tm (a_Fam F) = ({||})"
| "names_tm (a_Const T) = ({||})"
| "names_tm (a_Pi rho A B) = (names_tm A |\<union>| names_tm B)"
| "names_tm (a_Conv a g) = (names_tm a |\<union>| names_co g)"
| "names_tm (a_CPi phi B) = (names_constraint phi |\<union>| names_tm B)"
| "names_tm (a_CAbs phi b) = (names_constraint phi |\<union>| names_tm b)"
| "names_tm (a_UCAbs b) = (names_tm b)"
| "names_tm (a_CApp a g) = (names_tm a |\<union>| names_co g)"
| "names_tm a_Bullet = ({||})"
| "names_tm (a_DataCon K) = ({||})"
| "names_tm (a_Case a brs5) = (names_tm a |\<union>| names_brs brs5)"
| "names_constraint (Eq a b A) = (names_tm a |\<union>| names_tm b |\<union>| names_tm A)"
| "names_co g_Triv = ({||})"
| "names_co (g_Var_b idx) = ({||})"
| "names_co (g_Var_f c) = ({|c|})"
| "names_co (g_Beta a b) = (names_tm a |\<union>| names_tm b)"
| "names_co (g_Refl a) = (names_tm a)"
| "names_co (g_Refl2 a b g) = (names_tm a |\<union>| names_tm b |\<union>| names_co g)"
| "names_co (g_Sym g) = (names_co g)"
| "names_co (g_Trans g1 g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_PiCong rho g1 g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_AbsCong rho g1 g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_AppCong g1 rho g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_PiFst g) = (names_co g)"
| "names_co (g_CPiFst g) = (names_co g)"
| "names_co (g_IsoSnd g) = (names_co g)"
| "names_co (g_PiSnd g1 g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_CPiCong g1 g3) = (names_co g1 |\<union>| names_co g3)"
| "names_co (g_CAbsCong g1 g3 g4) = (names_co g1 |\<union>| names_co g3 |\<union>| names_co g4)"
| "names_co (g_CAppCong g g1 g2) = (names_co g |\<union>| names_co g1 |\<union>| names_co g2)"
| "names_co (g_CPiSnd g g1 g2) = (names_co g |\<union>| names_co g1 |\<union>| names_co g2)"
| "names_co (g_Cast g1 g2) = (names_co g1 |\<union>| names_co g2)"
| "names_co (g_EqCong g1 A g2) = (names_co g1 |\<union>| names_tm A |\<union>| names_co g2)"
| "names_co (g_IsoConv phi1 phi2 g) = (names_constraint phi1 |\<union>| names_constraint phi2 |\<union>| names_co g)"
| "names_co (g_Eta a) = (names_tm a)"
| "names_co (g_Left g g') = (names_co g |\<union>| names_co g')"
| "names_co (g_Right g g') = (names_co g |\<union>| names_co g')"

lemma scoped_mono_tm: "scoped_tm m n t0 \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scoped_tm m' n' t0"
  and scoped_mono_brs: "scoped_brs m n t1 \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scoped_brs m' n' t1"
  and scoped_mono_co: "scoped_co m n t2 \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scoped_co m' n' t2"
  and scoped_mono_constraint: "scoped_constraint m n t3 \<Longrightarrow> m \<le> m' \<Longrightarrow> n \<le> n' \<Longrightarrow> scoped_constraint m' n' t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n m' n' and m n m' n' and m n m' n' and m n m' n' rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: less_le_trans)

lemma scoped_tm_all: "scoped_tm 0 0 u \<Longrightarrow> scoped_tm m n u"
  using scoped_mono_tm[of 0 0 u m n] by simp

lemma scoped_co_all: "scoped_co 0 0 u \<Longrightarrow> scoped_co m n u"
  using scoped_mono_co[of 0 0 u m n] by simp

lemma scoped_open_tm_tm: "scoped_tm 0 0 u \<Longrightarrow> scoped_tm m n (open_tm_wrt_tm_rec m u t0) = scoped_tm (Suc m) n t0"
  and scoped_open_tm_brs: "scoped_tm 0 0 u \<Longrightarrow> scoped_brs m n (open_brs_wrt_tm_rec m u t1) = scoped_brs (Suc m) n t1"
  and scoped_open_tm_co: "scoped_tm 0 0 u \<Longrightarrow> scoped_co m n (open_co_wrt_tm_rec m u t2) = scoped_co (Suc m) n t2"
  and scoped_open_tm_constraint: "scoped_tm 0 0 u \<Longrightarrow> scoped_constraint m n (open_constraint_wrt_tm_rec m u t3) = scoped_constraint (Suc m) n t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits simp: scoped_tm_all)

lemma scoped_id_tm_tm: "scoped_tm m n t0 \<Longrightarrow> m \<le> j \<Longrightarrow> open_tm_wrt_tm_rec j u t0 = t0"
  and scoped_id_tm_brs: "scoped_brs m n t1 \<Longrightarrow> m \<le> j \<Longrightarrow> open_brs_wrt_tm_rec j u t1 = t1"
  and scoped_id_tm_co: "scoped_co m n t2 \<Longrightarrow> m \<le> j \<Longrightarrow> open_co_wrt_tm_rec j u t2 = t2"
  and scoped_id_tm_constraint: "scoped_constraint m n t3 \<Longrightarrow> m \<le> j \<Longrightarrow> open_constraint_wrt_tm_rec j u t3 = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n j and m n j and m n j and m n j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: less_le_trans)
lemmas closed_id_tm_tm = scoped_id_tm_tm[where m=0 and n=0, simplified]
lemmas closed_id_tm_co = scoped_id_tm_co[where m=0 and n=0, simplified]

lemma replace_open_tm_tm: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_tm f g (open_tm_wrt_tm_rec j u t0) = open_tm_wrt_tm_rec j (replace_tm f g u) (replace_tm f g t0)"
  and replace_open_tm_brs: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_brs f g (open_brs_wrt_tm_rec j u t1) = open_brs_wrt_tm_rec j (replace_tm f g u) (replace_brs f g t1)"
  and replace_open_tm_co: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_co f g (open_co_wrt_tm_rec j u t2) = open_co_wrt_tm_rec j (replace_tm f g u) (replace_co f g t2)"
  and replace_open_tm_constraint: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_constraint f g (open_constraint_wrt_tm_rec j u t3) = open_constraint_wrt_tm_rec j (replace_tm f g u) (replace_constraint f g t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: closed_id_tm_tm closed_id_tm_co split: if_splits)

fun close_tm_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" and close_tm_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs" and close_tm_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" and close_tm_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_brs j target br_None = br_None"
| "close_tm_brs j target (br_One K a brs5) = (br_One K (close_tm_tm j target a) (close_tm_brs j target brs5))"
| "close_tm_tm j target a_Star = a_Star"
| "close_tm_tm j target (a_Var_b idx) = (if j \<le> idx then a_Var_b (Suc idx) else (a_Var_b idx))"
| "close_tm_tm j target (a_Var_f x) = (if x = target then a_Var_b j else (a_Var_f x))"
| "close_tm_tm j target (a_Abs rho A b) = (a_Abs rho (close_tm_tm j target A) (close_tm_tm (Suc j) target b))"
| "close_tm_tm j target (a_UAbs rho b) = (a_UAbs rho (close_tm_tm (Suc j) target b))"
| "close_tm_tm j target (a_App a rho b) = (a_App (close_tm_tm j target a) rho (close_tm_tm j target b))"
| "close_tm_tm j target (a_Fam F) = (a_Fam F)"
| "close_tm_tm j target (a_Const T) = (a_Const T)"
| "close_tm_tm j target (a_Pi rho A B) = (a_Pi rho (close_tm_tm j target A) (close_tm_tm (Suc j) target B))"
| "close_tm_tm j target (a_Conv a g) = (a_Conv (close_tm_tm j target a) (close_tm_co j target g))"
| "close_tm_tm j target (a_CPi phi B) = (a_CPi (close_tm_constraint j target phi) (close_tm_tm j target B))"
| "close_tm_tm j target (a_CAbs phi b) = (a_CAbs (close_tm_constraint j target phi) (close_tm_tm j target b))"
| "close_tm_tm j target (a_UCAbs b) = (a_UCAbs (close_tm_tm j target b))"
| "close_tm_tm j target (a_CApp a g) = (a_CApp (close_tm_tm j target a) (close_tm_co j target g))"
| "close_tm_tm j target a_Bullet = a_Bullet"
| "close_tm_tm j target (a_DataCon K) = (a_DataCon K)"
| "close_tm_tm j target (a_Case a brs5) = (a_Case (close_tm_tm j target a) (close_tm_brs j target brs5))"
| "close_tm_constraint j target (Eq a b A) = (Eq (close_tm_tm j target a) (close_tm_tm j target b) (close_tm_tm j target A))"
| "close_tm_co j target g_Triv = g_Triv"
| "close_tm_co j target (g_Var_b idx) = (g_Var_b idx)"
| "close_tm_co j target (g_Var_f c) = (g_Var_f c)"
| "close_tm_co j target (g_Beta a b) = (g_Beta (close_tm_tm j target a) (close_tm_tm j target b))"
| "close_tm_co j target (g_Refl a) = (g_Refl (close_tm_tm j target a))"
| "close_tm_co j target (g_Refl2 a b g) = (g_Refl2 (close_tm_tm j target a) (close_tm_tm j target b) (close_tm_co j target g))"
| "close_tm_co j target (g_Sym g) = (g_Sym (close_tm_co j target g))"
| "close_tm_co j target (g_Trans g1 g2) = (g_Trans (close_tm_co j target g1) (close_tm_co j target g2))"
| "close_tm_co j target (g_PiCong rho g1 g2) = (g_PiCong rho (close_tm_co j target g1) (close_tm_co (Suc j) target g2))"
| "close_tm_co j target (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_tm_co j target g1) (close_tm_co (Suc j) target g2))"
| "close_tm_co j target (g_AppCong g1 rho g2) = (g_AppCong (close_tm_co j target g1) rho (close_tm_co j target g2))"
| "close_tm_co j target (g_PiFst g) = (g_PiFst (close_tm_co j target g))"
| "close_tm_co j target (g_CPiFst g) = (g_CPiFst (close_tm_co j target g))"
| "close_tm_co j target (g_IsoSnd g) = (g_IsoSnd (close_tm_co j target g))"
| "close_tm_co j target (g_PiSnd g1 g2) = (g_PiSnd (close_tm_co j target g1) (close_tm_co j target g2))"
| "close_tm_co j target (g_CPiCong g1 g3) = (g_CPiCong (close_tm_co j target g1) (close_tm_co j target g3))"
| "close_tm_co j target (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_tm_co j target g1) (close_tm_co j target g3) (close_tm_co j target g4))"
| "close_tm_co j target (g_CAppCong g g1 g2) = (g_CAppCong (close_tm_co j target g) (close_tm_co j target g1) (close_tm_co j target g2))"
| "close_tm_co j target (g_CPiSnd g g1 g2) = (g_CPiSnd (close_tm_co j target g) (close_tm_co j target g1) (close_tm_co j target g2))"
| "close_tm_co j target (g_Cast g1 g2) = (g_Cast (close_tm_co j target g1) (close_tm_co j target g2))"
| "close_tm_co j target (g_EqCong g1 A g2) = (g_EqCong (close_tm_co j target g1) (close_tm_tm j target A) (close_tm_co j target g2))"
| "close_tm_co j target (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_tm_constraint j target phi1) (close_tm_constraint j target phi2) (close_tm_co j target g))"
| "close_tm_co j target (g_Eta a) = (g_Eta (close_tm_tm j target a))"
| "close_tm_co j target (g_Left g g') = (g_Left (close_tm_co j target g) (close_tm_co j target g'))"
| "close_tm_co j target (g_Right g g') = (g_Right (close_tm_co j target g) (close_tm_co j target g'))"

lemma open_close_tm_tm: "open_tm_wrt_tm_rec j (a_Var_f x) (close_tm_tm j x t0) = t0"
  and open_close_tm_brs: "open_brs_wrt_tm_rec j (a_Var_f x) (close_tm_brs j x t1) = t1"
  and open_close_tm_co: "open_co_wrt_tm_rec j (a_Var_f x) (close_tm_co j x t2) = t2"
  and open_close_tm_constraint: "open_constraint_wrt_tm_rec j (a_Var_f x) (close_tm_constraint j x t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma close_open_tm_tm: "x |\<notin>| names_tm t0 \<Longrightarrow> close_tm_tm j x (open_tm_wrt_tm_rec j (a_Var_f x) t0) = t0"
  and close_open_tm_brs: "x |\<notin>| names_brs t1 \<Longrightarrow> close_tm_brs j x (open_brs_wrt_tm_rec j (a_Var_f x) t1) = t1"
  and close_open_tm_co: "x |\<notin>| names_co t2 \<Longrightarrow> close_tm_co j x (open_co_wrt_tm_rec j (a_Var_f x) t2) = t2"
  and close_open_tm_constraint: "x |\<notin>| names_constraint t3 \<Longrightarrow> close_tm_constraint j x (open_constraint_wrt_tm_rec j (a_Var_f x) t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma size_open_tm_tm: "size (open_tm_wrt_tm_rec j (a_Var_f x) t0) = size t0"
  and size_open_tm_brs: "size (open_brs_wrt_tm_rec j (a_Var_f x) t1) = size t1"
  and size_open_tm_co: "size (open_co_wrt_tm_rec j (a_Var_f x) t2) = size t2"
  and size_open_tm_constraint: "size (open_constraint_wrt_tm_rec j (a_Var_f x) t3) = size t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma scoped_open_co_tm: "scoped_co 0 0 u \<Longrightarrow> scoped_tm m n (open_tm_wrt_co_rec n u t0) = scoped_tm m (Suc n) t0"
  and scoped_open_co_brs: "scoped_co 0 0 u \<Longrightarrow> scoped_brs m n (open_brs_wrt_co_rec n u t1) = scoped_brs m (Suc n) t1"
  and scoped_open_co_co: "scoped_co 0 0 u \<Longrightarrow> scoped_co m n (open_co_wrt_co_rec n u t2) = scoped_co m (Suc n) t2"
  and scoped_open_co_constraint: "scoped_co 0 0 u \<Longrightarrow> scoped_constraint m n (open_constraint_wrt_co_rec n u t3) = scoped_constraint m (Suc n) t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits simp: scoped_co_all)

lemma scoped_id_co_tm: "scoped_tm m n t0 \<Longrightarrow> n \<le> j \<Longrightarrow> open_tm_wrt_co_rec j u t0 = t0"
  and scoped_id_co_brs: "scoped_brs m n t1 \<Longrightarrow> n \<le> j \<Longrightarrow> open_brs_wrt_co_rec j u t1 = t1"
  and scoped_id_co_co: "scoped_co m n t2 \<Longrightarrow> n \<le> j \<Longrightarrow> open_co_wrt_co_rec j u t2 = t2"
  and scoped_id_co_constraint: "scoped_constraint m n t3 \<Longrightarrow> n \<le> j \<Longrightarrow> open_constraint_wrt_co_rec j u t3 = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n j and m n j and m n j and m n j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: less_le_trans)
lemmas closed_id_co_tm = scoped_id_co_tm[where m=0 and n=0, simplified]
lemmas closed_id_co_co = scoped_id_co_co[where m=0 and n=0, simplified]

lemma replace_open_co_tm: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_tm f g (open_tm_wrt_co_rec j u t0) = open_tm_wrt_co_rec j (replace_co f g u) (replace_tm f g t0)"
  and replace_open_co_brs: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_brs f g (open_brs_wrt_co_rec j u t1) = open_brs_wrt_co_rec j (replace_co f g u) (replace_brs f g t1)"
  and replace_open_co_co: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_co f g (open_co_wrt_co_rec j u t2) = open_co_wrt_co_rec j (replace_co f g u) (replace_co f g t2)"
  and replace_open_co_constraint: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> replace_constraint f g (open_constraint_wrt_co_rec j u t3) = open_constraint_wrt_co_rec j (replace_co f g u) (replace_constraint f g t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: closed_id_co_tm closed_id_co_co split: if_splits)

fun close_co_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" and close_co_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs" and close_co_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" and close_co_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_co_brs j target br_None = br_None"
| "close_co_brs j target (br_One K a brs5) = (br_One K (close_co_tm j target a) (close_co_brs j target brs5))"
| "close_co_tm j target a_Star = a_Star"
| "close_co_tm j target (a_Var_b idx) = (a_Var_b idx)"
| "close_co_tm j target (a_Var_f x) = (a_Var_f x)"
| "close_co_tm j target (a_Abs rho A b) = (a_Abs rho (close_co_tm j target A) (close_co_tm j target b))"
| "close_co_tm j target (a_UAbs rho b) = (a_UAbs rho (close_co_tm j target b))"
| "close_co_tm j target (a_App a rho b) = (a_App (close_co_tm j target a) rho (close_co_tm j target b))"
| "close_co_tm j target (a_Fam F) = (a_Fam F)"
| "close_co_tm j target (a_Const T) = (a_Const T)"
| "close_co_tm j target (a_Pi rho A B) = (a_Pi rho (close_co_tm j target A) (close_co_tm j target B))"
| "close_co_tm j target (a_Conv a g) = (a_Conv (close_co_tm j target a) (close_co_co j target g))"
| "close_co_tm j target (a_CPi phi B) = (a_CPi (close_co_constraint j target phi) (close_co_tm (Suc j) target B))"
| "close_co_tm j target (a_CAbs phi b) = (a_CAbs (close_co_constraint j target phi) (close_co_tm (Suc j) target b))"
| "close_co_tm j target (a_UCAbs b) = (a_UCAbs (close_co_tm (Suc j) target b))"
| "close_co_tm j target (a_CApp a g) = (a_CApp (close_co_tm j target a) (close_co_co j target g))"
| "close_co_tm j target a_Bullet = a_Bullet"
| "close_co_tm j target (a_DataCon K) = (a_DataCon K)"
| "close_co_tm j target (a_Case a brs5) = (a_Case (close_co_tm j target a) (close_co_brs j target brs5))"
| "close_co_constraint j target (Eq a b A) = (Eq (close_co_tm j target a) (close_co_tm j target b) (close_co_tm j target A))"
| "close_co_co j target g_Triv = g_Triv"
| "close_co_co j target (g_Var_b idx) = (if j \<le> idx then g_Var_b (Suc idx) else (g_Var_b idx))"
| "close_co_co j target (g_Var_f c) = (if c = target then g_Var_b j else (g_Var_f c))"
| "close_co_co j target (g_Beta a b) = (g_Beta (close_co_tm j target a) (close_co_tm j target b))"
| "close_co_co j target (g_Refl a) = (g_Refl (close_co_tm j target a))"
| "close_co_co j target (g_Refl2 a b g) = (g_Refl2 (close_co_tm j target a) (close_co_tm j target b) (close_co_co j target g))"
| "close_co_co j target (g_Sym g) = (g_Sym (close_co_co j target g))"
| "close_co_co j target (g_Trans g1 g2) = (g_Trans (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_PiCong rho g1 g2) = (g_PiCong rho (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_AppCong g1 rho g2) = (g_AppCong (close_co_co j target g1) rho (close_co_co j target g2))"
| "close_co_co j target (g_PiFst g) = (g_PiFst (close_co_co j target g))"
| "close_co_co j target (g_CPiFst g) = (g_CPiFst (close_co_co j target g))"
| "close_co_co j target (g_IsoSnd g) = (g_IsoSnd (close_co_co j target g))"
| "close_co_co j target (g_PiSnd g1 g2) = (g_PiSnd (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_CPiCong g1 g3) = (g_CPiCong (close_co_co j target g1) (close_co_co (Suc j) target g3))"
| "close_co_co j target (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_co_co j target g1) (close_co_co (Suc j) target g3) (close_co_co j target g4))"
| "close_co_co j target (g_CAppCong g g1 g2) = (g_CAppCong (close_co_co j target g) (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_CPiSnd g g1 g2) = (g_CPiSnd (close_co_co j target g) (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_Cast g1 g2) = (g_Cast (close_co_co j target g1) (close_co_co j target g2))"
| "close_co_co j target (g_EqCong g1 A g2) = (g_EqCong (close_co_co j target g1) (close_co_tm j target A) (close_co_co j target g2))"
| "close_co_co j target (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_co_constraint j target phi1) (close_co_constraint j target phi2) (close_co_co j target g))"
| "close_co_co j target (g_Eta a) = (g_Eta (close_co_tm j target a))"
| "close_co_co j target (g_Left g g') = (g_Left (close_co_co j target g) (close_co_co j target g'))"
| "close_co_co j target (g_Right g g') = (g_Right (close_co_co j target g) (close_co_co j target g'))"

lemma open_close_co_tm: "open_tm_wrt_co_rec j (g_Var_f x) (close_co_tm j x t0) = t0"
  and open_close_co_brs: "open_brs_wrt_co_rec j (g_Var_f x) (close_co_brs j x t1) = t1"
  and open_close_co_co: "open_co_wrt_co_rec j (g_Var_f x) (close_co_co j x t2) = t2"
  and open_close_co_constraint: "open_constraint_wrt_co_rec j (g_Var_f x) (close_co_constraint j x t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma close_open_co_tm: "x |\<notin>| names_tm t0 \<Longrightarrow> close_co_tm j x (open_tm_wrt_co_rec j (g_Var_f x) t0) = t0"
  and close_open_co_brs: "x |\<notin>| names_brs t1 \<Longrightarrow> close_co_brs j x (open_brs_wrt_co_rec j (g_Var_f x) t1) = t1"
  and close_open_co_co: "x |\<notin>| names_co t2 \<Longrightarrow> close_co_co j x (open_co_wrt_co_rec j (g_Var_f x) t2) = t2"
  and close_open_co_constraint: "x |\<notin>| names_constraint t3 \<Longrightarrow> close_co_constraint j x (open_constraint_wrt_co_rec j (g_Var_f x) t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma size_open_co_tm: "size (open_tm_wrt_co_rec j (g_Var_f x) t0) = size t0"
  and size_open_co_brs: "size (open_brs_wrt_co_rec j (g_Var_f x) t1) = size t1"
  and size_open_co_co: "size (open_co_wrt_co_rec j (g_Var_f x) t2) = size t2"
  and size_open_co_constraint: "size (open_constraint_wrt_co_rec j (g_Var_f x) t3) = size t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma scoped_replace_tm: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> scoped_tm m n t0 \<Longrightarrow> scoped_tm m n (replace_tm f g t0)"
  and scoped_replace_brs: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> scoped_brs m n t1 \<Longrightarrow> scoped_brs m n (replace_brs f g t1)"
  and scoped_replace_co: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> scoped_co m n t2 \<Longrightarrow> scoped_co m n (replace_co f g t2)"
  and scoped_replace_constraint: "(\<And>x. scoped_tm 0 0 (f x)) \<Longrightarrow> (\<And>x. scoped_co 0 0 (g x)) \<Longrightarrow> scoped_constraint m n t3 \<Longrightarrow> scoped_constraint m n (replace_constraint f g t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scoped_tm_all scoped_co_all)

lemma replace_fresh_tm: "(\<And>x. x |\<in>| names_tm t0 \<Longrightarrow> f x = a_Var_f x) \<Longrightarrow> (\<And>x. x |\<in>| names_tm t0 \<Longrightarrow> g x = g_Var_f x) \<Longrightarrow> replace_tm f g t0 = t0"
  and replace_fresh_brs: "(\<And>x. x |\<in>| names_brs t1 \<Longrightarrow> f x = a_Var_f x) \<Longrightarrow> (\<And>x. x |\<in>| names_brs t1 \<Longrightarrow> g x = g_Var_f x) \<Longrightarrow> replace_brs f g t1 = t1"
  and replace_fresh_co: "(\<And>x. x |\<in>| names_co t2 \<Longrightarrow> f x = a_Var_f x) \<Longrightarrow> (\<And>x. x |\<in>| names_co t2 \<Longrightarrow> g x = g_Var_f x) \<Longrightarrow> replace_co f g t2 = t2"
  and replace_fresh_constraint: "(\<And>x. x |\<in>| names_constraint t3 \<Longrightarrow> f x = a_Var_f x) \<Longrightarrow> (\<And>x. x |\<in>| names_constraint t3 \<Longrightarrow> g x = g_Var_f x) \<Longrightarrow> replace_constraint f g t3 = t3"
  by (induction t0 and t1 and t2 and t3 rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: funion_iff)

lemma fresh_nat: "\<exists>x::nat. x |\<notin>| L"
proof (rule ccontr)
  assume "\<not> (\<exists>x::nat. x |\<notin>| L)"
  then have "fset L = UNIV" by blast
  with finite_fset[of L] show False by simp
qed

lemma erase_open_tm: "erase_tm (open_tm_wrt_tm_rec j u t0) = open_tm_wrt_tm_rec j (erase_tm u) (erase_tm t0)"
  and erase_open_brs: "erase_brs (open_brs_wrt_tm_rec j u t1) = open_brs_wrt_tm_rec j (erase_tm u) (erase_brs t1)"
  and erase_open_constraint: "erase_constraint (open_constraint_wrt_tm_rec j u t2) = open_constraint_wrt_tm_rec j (erase_tm u) (erase_constraint t2)"
  by (induction t0 and t1 and t2 arbitrary: j and j and j rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: comp_def split: if_splits)

lemma erase_co_open_tm: "erase_tm (open_tm_wrt_co_rec j g t0) = erase_tm t0"
  and erase_co_open_brs: "erase_brs (open_brs_wrt_co_rec j g t1) = erase_brs t1"
  and erase_co_open_constraint: "erase_constraint (open_constraint_wrt_co_rec j g t2) = erase_constraint t2"
  by (induction t0 and t1 and t2 arbitrary: j and j and j rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: comp_def split: if_splits)

lemma co_open_erase_tm: "open_tm_wrt_co_rec j g (erase_tm t0) = erase_tm t0"
  and co_open_erase_brs: "open_brs_wrt_co_rec j g (erase_brs t1) = erase_brs t1"
  and co_open_erase_constraint: "open_constraint_wrt_co_rec j g (erase_constraint t2) = erase_constraint t2"
  by (induction t0 and t1 and t2 arbitrary: j and j and j rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: comp_def split: if_splits)

lemma erase_replace_tm: "erase_tm (replace_tm f h t0) = replace_tm (erase_tm \<circ> f) g_Var_f (erase_tm t0)"
  and erase_replace_brs: "erase_brs (replace_brs f h t1) = replace_brs (erase_tm \<circ> f) g_Var_f (erase_brs t1)"
  and erase_replace_constraint: "erase_constraint (replace_constraint f h t2) = replace_constraint (erase_tm \<circ> f) g_Var_f (erase_constraint t2)"
  by (induction t0 and t1 and t2 rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: comp_def split: if_splits)

lemma erase_deep_scope_tm: "scoped_tm m n t0 \<Longrightarrow> scoped_tm m n (erase_tm t0)"
  and erase_deep_scope_brs: "scoped_brs m n t1 \<Longrightarrow> scoped_brs m n (erase_brs t1)"
  and erase_deep_scope_constraint: "scoped_constraint m n t2 \<Longrightarrow> scoped_constraint m n (erase_constraint t2)"
  by (induction t0 and t1 and t2 arbitrary: m n and m n and m n rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: comp_def split: if_splits)


lemma Ann_has_ctx:
  "(AnnPropWff Gp p \<longrightarrow> AnnCtx Gp) \<and>
   (AnnTyping Gt a A \<longrightarrow> AnnCtx Gt) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow> AnnCtx Gi) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow> AnnCtx Ge) \<and>
   (AnnCtx Gc \<longrightarrow> True) \<and>
   (AnnSig S \<longrightarrow> True)"
  by (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct) auto

lemma ann_pi_domain:
  "AnnTyping G (a_Pi rho A B) K \<Longrightarrow> AnnTyping G A a_Star"
  by (auto elim: AnnTyping.cases)

lemma ann_cpi_constraint:
  "AnnTyping G (a_CPi phi B) K \<Longrightarrow> AnnPropWff G phi"
  by (auto elim: AnnTyping.cases)

lemma ann_cabs_constraint:
  "AnnTyping G (a_CAbs phi a) K \<Longrightarrow> AnnPropWff G phi"
  by (auto elim: AnnTyping.cases)

lemma dom_mono:
  "set G \<subseteq> set H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  by (intro fset_of_list_subset) (simp add: image_mono)

lemma ctx_dom_set: "x |\<in>| ctx_dom G \<longleftrightarrow> x \<in> fst ` set G"
  by (simp only: fset_of_list_elem set_map)

lemma subset_ext:
  "set G \<subseteq> set H \<Longrightarrow> set ([(x,s)]@G) \<subseteq> set ([(x,s)]@H)"
  by auto

lemma enlarge_fresh:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> P x) \<Longrightarrow>
   (\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow> P x)"
  by (simp only: funion_iff de_Morgan_disj; blast)

lemmas step_An_Wff = An_Wff
lemmas step_An_Star = An_Star
lemmas step_An_Var = An_Var
lemmas step_An_Pi = An_Pi
lemmas step_An_Abs = An_Abs
lemmas step_An_App = An_App
lemmas step_An_Conv = An_Conv
lemmas step_An_CPi = An_CPi
lemmas step_An_CAbs = An_CAbs
lemmas step_An_CApp = An_CApp
lemmas step_An_Fam = An_Fam
lemmas step_An_PropCong = An_PropCong
lemmas step_An_CPiFst = An_CPiFst
lemmas step_An_IsoSym = An_IsoSym
lemmas step_An_IsoConv = An_IsoConv
lemmas step_An_Assn = An_Assn
lemmas step_An_Refl = An_Refl
lemmas step_An_EraseEq = An_EraseEq
lemmas step_An_Sym = An_Sym
lemmas step_An_Trans = An_Trans
lemmas step_An_Beta = An_Beta
lemmas step_An_PiCong = An_PiCong
lemmas step_An_AbsCong = An_AbsCong
lemmas step_An_AppCong = An_AppCong
lemmas step_An_PiFst = An_PiFst
lemmas step_An_PiSnd = An_PiSnd
lemmas step_An_CPiCong = An_CPiCong
lemmas step_An_CAbsCong = An_CAbsCong
lemmas step_An_CAppCong = An_CAppCong
lemmas step_An_CPiSnd = An_CPiSnd
lemmas step_An_Cast = An_Cast
lemmas step_An_IsoSnd = An_IsoSnd
lemmas step_An_Empty = An_Empty
lemmas step_An_ConsTm = An_ConsTm
lemmas step_An_ConsCo = An_ConsCo
lemmas step_An_Sig_Empty = An_Sig_Empty
lemmas step_An_Sig_ConsAx = An_Sig_ConsAx

lemma Ann_weaken:
  "(AnnPropWff Gp p \<longrightarrow> (\<forall>H. AnnCtx H \<longrightarrow> set Gp \<subseteq> set H \<longrightarrow> AnnPropWff H p)) \<and>
   (AnnTyping Gt a A \<longrightarrow> (\<forall>H. AnnCtx H \<longrightarrow> set Gt \<subseteq> set H \<longrightarrow> AnnTyping H a A)) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow>
      (\<forall>H E. AnnCtx H \<longrightarrow> set Gi \<subseteq> set H \<longrightarrow> Di |\<subseteq>| E \<longrightarrow> AnnIso H E gi pi qi)) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow>
      (\<forall>H E. AnnCtx H \<longrightarrow> set Ge \<subseteq> set H \<longrightarrow> De |\<subseteq>| E \<longrightarrow> AnnDefEq H E ge ae be)) \<and>
   (AnnCtx Gc \<longrightarrow> True) \<and>
   (AnnSig S \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct, goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case by (meson step_An_Wff)
next
  case An_Star
  then show ?case by (meson step_An_Star)
next
  case An_Var
  then show ?case by (meson step_An_Var subsetD)
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H"
    have w: "AnnTyping H A a_Star" using An_Pi c s by (meson )
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Tm A)]@H)"
      by (rule An_ConsTm[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnTyping ([(x,Tm A)]@H) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Tm A)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Tm A)]@G) \<subseteq> set ([(x,Tm A)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_Pi(1)[rule_format, OF l, THEN conjunct2]
      show "AnnTyping ([(x,Tm A)]@H) (open_tm_wrt_tm B (a_Var_f x)) a_Star" using body_ih cx sx by blast
    qed
    show "AnnTyping H (a_Pi rho A B) a_Star"
      apply (rule step_An_Pi[where L="L |\<union>| ctx_dom H"])
      subgoal using under_binder .
      subgoal using w .
      done
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H"
    have w: "AnnTyping H A a_Star" using An_Abs c s by (meson )
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Tm A)]@H)"
      by (rule An_ConsTm[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnTyping ([(x,Tm A)]@H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Tm A)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Tm A)]@G) \<subseteq> set ([(x,Tm A)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_Abs(3)[rule_format, OF l, THEN conjunct2]
      show "AnnTyping ([(x,Tm A)]@H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))" using body_ih cx sx by blast
    qed
    show "AnnTyping H (a_Abs rho A a) (a_Pi rho A B)"
      apply (rule step_An_Abs[where L="L |\<union>| ctx_dom H"])
      subgoal using w .
      subgoal using under_binder .
      subgoal by (rule enlarge_fresh[OF An_Abs(4)])
      done
  qed
next
  case An_App
  then show ?case by (meson step_An_App)
next
  case An_Conv
  then show ?case by (meson step_An_Conv dom_mono)
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H"
    have w: "AnnPropWff H phi" using An_CPi c s by (meson )
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Co phi)]@H)"
      by (rule An_ConsCo[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnTyping ([(x,Co phi)]@H) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Co phi)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Co phi)]@G) \<subseteq> set ([(x,Co phi)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_CPi(3)[rule_format, OF l, THEN conjunct2]
      show "AnnTyping ([(x,Co phi)]@H) (open_tm_wrt_co B (g_Var_f x)) a_Star" using body_ih cx sx by blast
    qed
    show "AnnTyping H (a_CPi phi B) a_Star"
      apply (rule step_An_CPi[where L="L |\<union>| ctx_dom H"])
      subgoal using w .
      subgoal using under_binder .
      done
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H"
    have w: "AnnPropWff H phi" using An_CAbs c s by (meson )
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Co phi)]@H)"
      by (rule An_ConsCo[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnTyping ([(x,Co phi)]@H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Co phi)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Co phi)]@G) \<subseteq> set ([(x,Co phi)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_CAbs(3)[rule_format, OF l, THEN conjunct2]
      show "AnnTyping ([(x,Co phi)]@H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))" using body_ih cx sx by blast
    qed
    show "AnnTyping H (a_CAbs phi a) (a_CPi phi B)"
      apply (rule step_An_CAbs[where L="L |\<union>| ctx_dom H"])
      subgoal using w .
      subgoal using under_binder .
      done
  qed
next
  case An_CApp
  then show ?case by (meson step_An_CApp dom_mono)
next
  case An_Fam
  then show ?case by (meson step_An_Fam)
next
  case An_PropCong
  then show ?case by (meson step_An_PropCong)
next
  case An_CPiFst
  then show ?case by (meson step_An_CPiFst)
next
  case An_IsoSym
  then show ?case by (meson step_An_IsoSym)
next
  case An_IsoConv
  then show ?case by (meson step_An_IsoConv)
next
  case An_Assn
  then show ?case by (meson step_An_Assn subsetD fsubsetD)
next
  case An_Refl
  then show ?case by (meson step_An_Refl)
next
  case An_EraseEq
  then show ?case by (meson step_An_EraseEq dom_mono)
next
  case An_Sym
  then show ?case by (meson step_An_Sym dom_mono)
next
  case An_Trans
  then show ?case by (meson step_An_Trans dom_mono)
next
  case An_Beta
  then show ?case by (meson step_An_Beta)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H" and d: "D |\<subseteq>| E"
    have w: "AnnTyping H A1 a_Star" using An_PiCong c s by (meson ann_pi_domain)
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Tm A1)]@H)"
      by (rule An_ConsTm[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnDefEq ([(x,Tm A1)]@H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Tm A1)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Tm A1)]@G) \<subseteq> set ([(x,Tm A1)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_PiCong(3)[rule_format, OF l, THEN conjunct2]
      show "AnnDefEq ([(x,Tm A1)]@H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))" using body_ih cx sx d by blast
    qed
    show "AnnDefEq H E (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      apply (rule step_An_PiCong[where L="L |\<union>| ctx_dom H" and ?B2.0=B2])
      subgoal using An_PiCong(2) c s d by blast
      subgoal using under_binder .
      subgoal by (rule enlarge_fresh[OF An_PiCong(4)])
      subgoal using An_PiCong(6) c s by blast
      subgoal using An_PiCong(8) c s by blast
      subgoal using An_PiCong(10) c s by blast
      done
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H" and d: "D |\<subseteq>| E"
    have w: "AnnTyping H A1 a_Star" using An_AbsCong c s by (meson )
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Tm A1)]@H)"
      by (rule An_ConsTm[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnDefEq ([(x,Tm A1)]@H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Tm A1)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Tm A1)]@G) \<subseteq> set ([(x,Tm A1)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_AbsCong(3)[rule_format, OF l, THEN conjunct2]
      show "AnnDefEq ([(x,Tm A1)]@H) E (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))" using body_ih cx sx d by blast
    qed
    show "AnnDefEq H E (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      apply (rule step_An_AbsCong[where L="L |\<union>| ctx_dom H" and ?b2.0=b2 and B=B])
      subgoal using An_AbsCong(2) c s d by blast
      subgoal using under_binder .
      subgoal by (rule enlarge_fresh[OF An_AbsCong(4)])
      subgoal using w .
      subgoal using An_AbsCong(8) c s by blast
      subgoal by (rule enlarge_fresh[OF An_AbsCong(9)])
      subgoal by (rule enlarge_fresh[OF An_AbsCong(10)])
      subgoal using An_AbsCong(12) c s by blast
      done
  qed
next
  case An_AppCong
  then show ?case by (meson step_An_AppCong dom_mono)
next
  case An_PiFst
  then show ?case by (meson step_An_PiFst)
next
  case An_PiSnd
  then show ?case by (meson step_An_PiSnd)
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H" and d: "D |\<subseteq>| E"
    have w: "AnnPropWff H phi1" using An_CPiCong c s by (meson ann_cpi_constraint)
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Co phi1)]@H)"
      by (rule An_ConsCo[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnDefEq ([(x,Co phi1)]@H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Co phi1)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Co phi1)]@G) \<subseteq> set ([(x,Co phi1)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_CPiCong(3)[rule_format, OF l, THEN conjunct2]
      show "AnnDefEq ([(x,Co phi1)]@H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))" using body_ih cx sx d by blast
    qed
    show "AnnDefEq H E (g_CPiCong g1 g3) (a_CPi phi1 B1) (a_CPi phi2 B3)"
      apply (rule step_An_CPiCong[where L="L |\<union>| ctx_dom H" and ?B2.0=B2])
      subgoal using An_CPiCong(2) c s d by blast
      subgoal using under_binder .
      subgoal by (rule enlarge_fresh[OF An_CPiCong(4)])
      subgoal using An_CPiCong(6) c s by blast
      subgoal using An_CPiCong(8) c s by blast
      subgoal using An_CPiCong(10) c s by blast
      done
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume c: "AnnCtx H" and s: "set G \<subseteq> set H" and d: "D |\<subseteq>| E"
    have w: "AnnPropWff H phi1" using An_CAbsCong c s by (meson ann_cabs_constraint)
    have fresh: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ([(x,Co phi1)]@H)"
      by (rule An_ConsCo[OF c w])
    have under_binder: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom H \<longrightarrow> AnnDefEq ([(x,Co phi1)]@H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume z: "x |\<notin>| L |\<union>| ctx_dom H"
      have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H"
        using z by (auto simp: funion_iff)
      have cx: "AnnCtx ([(x,Co phi1)]@H)" by (rule fresh[OF h])
      have sx: "set ([(x,Co phi1)]@G) \<subseteq> set ([(x,Co phi1)]@H)"
        by (rule subset_ext[OF s])
      note body_ih = An_CAbsCong(3)[rule_format, OF l, THEN conjunct2]
      show "AnnDefEq ([(x,Co phi1)]@H) E (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))" using body_ih cx sx d by blast
    qed
    show "AnnDefEq H E (g_CAbsCong g1 g3 g4) (a_CAbs phi1 a1) (a_CAbs phi2 a3)"
      apply (rule step_An_CAbsCong[where L="L |\<union>| ctx_dom H" and ?a2.0=a2 and ?B1.0=B1 and B=B and ?B2.0=B2])
      subgoal using An_CAbsCong(2) c s d by blast
      subgoal using under_binder .
      subgoal by (rule enlarge_fresh[OF An_CAbsCong(4)])
      subgoal using An_CAbsCong(6) c s by blast
      subgoal using An_CAbsCong(8) c s by blast
      subgoal using An_CAbsCong(10) c s by blast
      subgoal using An_CAbsCong(12) c s by (meson dom_mono)
      done
  qed
next
  case An_CAppCong
  then show ?case by (meson step_An_CAppCong dom_mono)
next
  case An_CPiSnd
  then show ?case by (meson step_An_CPiSnd dom_mono)
next
  case An_Cast
  then show ?case by (meson step_An_Cast)
next
  case An_IsoSnd
  then show ?case by (meson step_An_IsoSnd)
next
  case An_Empty
  then show ?case by (meson step_An_Empty)
next
  case An_ConsTm
  then show ?case by (meson step_An_ConsTm)
next
  case An_ConsCo
  then show ?case by (meson step_An_ConsCo)
next
  case An_Sig_Empty
  then show ?case by (meson step_An_Sig_Empty)
next
  case An_Sig_ConsAx
  then show ?case by (meson step_An_Sig_ConsAx)
qed



lemma weaken_wff:
   "AnnPropWff G p \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> AnnPropWff H p"
  by (rule Ann_weaken[THEN conjunct1, rule_format]; assumption)

lemma weaken_typing:
   "AnnTyping G a A \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> AnnTyping H a A"
  by (rule Ann_weaken[THEN conjunct2, THEN conjunct1, rule_format]; assumption)

lemma weaken_eq:
   "AnnDefEq G D g a b \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> AnnDefEq H E g a b"
  by (rule Ann_weaken[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)

lemma weaken_iso:
   "AnnIso G D g p q \<Longrightarrow> AnnCtx H \<Longrightarrow> set G \<subseteq> set H \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow> AnnIso H E g p q"
  by (rule Ann_weaken[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]; assumption)

lemma binding_in_dom:
  "binds x t G \<Longrightarrow> x |\<in>| ctx_dom G"
  unfolding ctx_dom_set by force

lemma ann_context_cons:
  assumes "AnnCtx ((x,s)#G)"
  shows "AnnCtx G \<and> x |\<notin>| ctx_dom G \<and>
    (case s of Tm A \<Rightarrow> AnnTyping G A a_Star | Co p \<Rightarrow> AnnPropWff G p)"
  using assms by (cases rule: AnnCtx.cases) auto

lemma ctx_unique:
  "AnnCtx G \<Longrightarrow> distinct (map fst G)"
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons s G)
  obtain x t where s: "s = (x,t)" by (cases s) blast
  then have "AnnCtx ((x,t)#G)" using Cons.prems by simp
  then have "AnnCtx G" and "x |\<notin>| ctx_dom G"
    using ann_context_cons by blast+
  then show ?case using Cons.IH by (simp add: s ctx_dom_set fset_of_list.rep_eq)
qed

lemma ann_ctx_lookup_tm:
  "AnnCtx G \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> AnnTyping G A a_Star"
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y s where p: "p = (y,s)" by (cases p) blast
  then have h: "AnnCtx ((y,s)#G)" using Cons.prems by simp
  then have ctx: "AnnCtx G" and sort: "case s of Tm B \<Rightarrow> AnnTyping G B a_Star | Co q \<Rightarrow> AnnPropWff G q"
    using ann_context_cons by blast+
  have type: "AnnTyping G A a_Star"
  proof (cases "p = (x,Tm A)")
    case True
    then show ?thesis using p sort by simp
  next
    case False
    then have "binds x (Tm A) G" using Cons.prems(2) by auto
    then show ?thesis by (rule Cons.IH[OF ctx])
  qed
  show ?case by (rule weaken_typing[OF type Cons.prems(1)]) auto
qed

lemma ann_ctx_lookup_co:
  "AnnCtx G \<Longrightarrow> binds x (Co phi) G \<Longrightarrow> AnnPropWff G phi"
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y s where p: "p = (y,s)" by (cases p) blast
  then have h: "AnnCtx ((y,s)#G)" using Cons.prems by simp
  then have ctx: "AnnCtx G" and sort: "case s of Tm B \<Rightarrow> AnnTyping G B a_Star | Co q \<Rightarrow> AnnPropWff G q"
    using ann_context_cons by blast+
  have property: "AnnPropWff G phi"
  proof (cases "p = (x,Co phi)")
    case True
    then show ?thesis using p sort by simp
  next
    case False
    then have "binds x (Co phi) G" using Cons.prems(2) by auto
    then show ?thesis by (rule Cons.IH[OF ctx])
  qed
  show ?case by (rule weaken_wff[OF property Cons.prems(1)]) auto
qed


fun scoped_sort where
    "scoped_sort (Tm a) = scoped_tm 0 0 a"
  | "scoped_sort (Co p) = scoped_constraint 0 0 p"

lemma scoped_ctx_binds:
  assumes all: "\<forall>t\<in>snd ` set G. scoped_sort t" and bind: "binds x t G"
  shows "scoped_sort t"
proof -
  have "t \<in> snd ` set G" using imageI[OF bind, of snd] by simp
  with all show ?thesis by blast
qed

lemma cofinite_constant:
  assumes "\<forall>x::nat. x |\<notin>| L \<longrightarrow> P"
  shows P
  using assms fresh_nat[of L] by blast

lemma ann_scope:
  "(AnnPropWff Gp p \<longrightarrow> scoped_constraint 0 0 p) \<and>
   (AnnTyping Gt a A \<longrightarrow> scoped_tm 0 0 a \<and> scoped_tm 0 0 A) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow> scoped_co 0 0 gi \<and> scoped_constraint 0 0 pi \<and> scoped_constraint 0 0 qi) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow> scoped_co 0 0 ge \<and> scoped_tm 0 0 ae \<and> scoped_tm 0 0 be) \<and>
   (AnnCtx Gc \<longrightarrow> (\<forall>t\<in>snd ` set Gc. scoped_sort t)) \<and>
   (AnnSig S \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct, goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case by (auto)
next
  case An_Star
  then show ?case by (auto)
next
  case An_Var
  then show ?case by (auto dest: scoped_ctx_binds)
next
  case (An_Pi L A G B rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))" using An_Pi(1) x by blast+
  then show ?case using An_Pi by (auto simp: scoped_open_tm_tm)
next
  case (An_Abs G A L a B rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_tm 0 0 (open_tm_wrt_tm a (a_Var_f x))" and "scoped_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))" using An_Abs(3) x by blast+
  then show ?case using An_Abs by (auto simp: scoped_open_tm_tm scoped_open_tm_tm)
next
  case An_App
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case An_Conv
  then show ?case by (auto)
next
  case (An_CPi G phi L B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_tm 0 0 (open_tm_wrt_co B (g_Var_f x))" using An_CPi(3) x by blast+
  then show ?case using An_CPi by (auto simp: scoped_open_co_tm)
next
  case (An_CAbs G phi L a B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_tm 0 0 (open_tm_wrt_co a (g_Var_f x))" and "scoped_tm 0 0 (open_tm_wrt_co B (g_Var_f x))" using An_CAbs(3) x by blast+
  then show ?case using An_CAbs by (auto simp: scoped_open_co_tm scoped_open_co_tm)
next
  case An_CApp
  then show ?case by (auto simp: scoped_open_co_tm)
next
  case An_Fam
  then show ?case by (auto)
next
  case An_PropCong
  then show ?case by (auto)
next
  case An_CPiFst
  then show ?case by (auto)
next
  case An_IsoSym
  then show ?case by (auto)
next
  case An_IsoConv
  then show ?case by (auto)
next
  case An_Assn
  then show ?case by (auto dest: scoped_ctx_binds)
next
  case An_Refl
  then show ?case by (auto)
next
  case An_EraseEq
  then show ?case by (auto)
next
  case An_Sym
  then show ?case by (auto)
next
  case An_Trans
  then show ?case by (auto)
next
  case An_Beta
  then show ?case by (auto)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_co 0 0 (open_co_wrt_tm g2 (a_Var_f x))" using An_PiCong(3) x by blast+
  then show ?case using An_PiCong by (auto simp: scoped_open_tm_co)
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have g1: "scoped_co 0 0 g1" and doms: "scoped_tm 0 0 A1" "scoped_tm 0 0 A2"
    using An_AbsCong(2) by auto
  have scoped_open:
    "scoped_co 0 0 (open_co_wrt_tm g2 (a_Var_f x))"
    "scoped_tm 0 0 (open_tm_wrt_tm b1 (a_Var_f x))"
    "scoped_tm 0 0 (open_tm_wrt_tm b2 (a_Var_f x))"
    using An_AbsCong(3) x by blast+
  then have inner: "scoped_co 1 0 g2" "scoped_tm 1 0 b1" "scoped_tm 1 0 b2"
    by (simp_all add: scoped_open_tm_co scoped_open_tm_tm)
  have cast: "scoped_tm 0 0 (a_Conv (a_Var_f x) (g_Sym g1))" using g1 by simp
  have "scoped_tm 0 0 (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))"
    using inner(3) by (simp add: scoped_open_tm_tm[OF cast])
  moreover have "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
    using An_AbsCong(4) x by blast
  ultimately have "scoped_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x))" by simp
  then have "scoped_tm 1 0 b3" by (simp add: scoped_open_tm_tm)
  then show ?case using g1 doms inner by simp
next
  case An_AppCong
  then show ?case by (auto)
next
  case An_PiFst
  then show ?case by (auto)
next
  case An_PiSnd
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_co 0 0 (open_co_wrt_co g3 (g_Var_f x))" using An_CPiCong(3) x by blast+
  then show ?case using An_CPiCong by (auto simp: scoped_open_co_co)
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have "scoped_co 0 0 (open_co_wrt_co g3 (g_Var_f x))" using An_CAbsCong(3) x by blast+
  then show ?case using An_CAbsCong by (auto simp: scoped_open_co_co)
next
  case An_CAppCong
  then show ?case by (auto)
next
  case An_CPiSnd
  then show ?case by (auto simp: scoped_open_co_tm)
next
  case An_Cast
  then show ?case by (auto)
next
  case An_IsoSnd
  then show ?case by (auto)
next
  case An_Empty
  then show ?case by (auto)
next
  case An_ConsTm
  then show ?case by (auto)
next
  case An_ConsCo
  then show ?case by (auto)
next
  case An_Sig_Empty
  then show ?case by (auto)
next
  case An_Sig_ConsAx
  then show ?case by (auto)
qed


lemma erase_context_empty [simp]: "erase_context [] = []"
  by (simp add: erase_context_def)

lemma erase_context_cons [simp]:
  "erase_context ((x,s)#G) = (x,erase_sort s)#erase_context G"
  by (simp add: erase_context_def)

lemma erase_context_append [simp]:
  "erase_context (G @ H) = erase_context G @ erase_context H"
  by (simp add: erase_context_def)

lemma erase_context_domain [simp]: "ctx_dom (erase_context G) = ctx_dom G"
  by (simp add: erase_context_def list.map_comp map_prod_def comp_def split_def)

lemma erase_context_binds:
  "binds x t G \<Longrightarrow> binds x (erase_sort t) (erase_context G)"
  by (force simp: erase_context_def)

lemma erase_sig_binds:
  "binds x t S \<Longrightarrow> binds x (erase_csort t) (erase_sig S)"
  by (force simp: erase_sig_def)

lemma implicit_iso_sym:
  assumes "Iso G D p q"
  shows "Iso G D q p"
  using assms by (cases) (meson E_PropCong E_IsoConv E_CPiFst E_Sym)+

lemma erased_tm_transport:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) g)"
  shows "erase_tm a = erase_tm b"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| names_tm (erase_tm a) |\<union>| names_tm (erase_tm b)"
    using fresh_nat by blast
  have l: "x |\<notin>| L" and a: "x |\<notin>| names_tm (erase_tm a)" and b: "x |\<notin>| names_tm (erase_tm b)"
    using x by auto
  from assms l have opened: "open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) g)"
    by blast
  have eq: "open_tm_wrt_tm (erase_tm a) (a_Var_f x) = open_tm_wrt_tm (erase_tm b) (a_Var_f x)"
    using arg_cong[OF opened, of erase_tm] by (simp add: erase_open_tm)
  show ?thesis using arg_cong[OF eq, of "close_tm_tm 0 x"] by (simp add: close_open_tm_tm a b)
qed

lemma erased_co_transport:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Cast (g_Var_f x) g)"
  shows "erase_tm a = erase_tm b"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_nat by blast
  from assms x have opened: "open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Cast (g_Var_f x) g)"
    by blast
  show ?thesis using arg_cong[OF opened, of erase_tm] by (simp add: erase_co_open_tm)
qed


lemmas scope_open_free [simp] =
  scoped_open_tm_tm[where u="a_Var_f x" for x, simplified]
  scoped_open_tm_brs[where u="a_Var_f x" for x, simplified]
  scoped_open_tm_co[where u="a_Var_f x" for x, simplified]
  scoped_open_tm_constraint[where u="a_Var_f x" for x, simplified]
  scoped_open_co_tm[where u="g_Var_f x" for x, simplified]
  scoped_open_co_brs[where u="g_Var_f x" for x, simplified]
  scoped_open_co_co[where u="g_Var_f x" for x, simplified]
  scoped_open_co_constraint[where u="g_Var_f x" for x, simplified]

lemma lc_has_scope:
  "(lc_constraint p \<longrightarrow> scoped_constraint 0 0 p) \<and>
   (lc_co g \<longrightarrow> scoped_co 0 0 g) \<and>
   (lc_brs bs \<longrightarrow> scoped_brs 0 0 bs) \<and>
   (lc_tm t \<longrightarrow> scoped_tm 0 0 t)"
  by (rule lc_constraint_lc_co_lc_brs_lc_tm.induct) auto

lemmas lc_intros = lc_constraint_lc_co_lc_brs_lc_tm.intros
lemmas size_open_free [simp] =
  size_open_tm_tm size_open_tm_brs size_open_tm_co size_open_tm_constraint
  size_open_co_tm size_open_co_brs size_open_co_co size_open_co_constraint

lemma size_sum_less:
  fixes a b c :: nat
  assumes "a+b < c"
  shows "a < c" and "b < c"
  using assms by linarith+

lemma scoped_lc_bounded:
  "(\<forall>t. size t < n \<longrightarrow> scoped_tm 0 0 t \<longrightarrow> lc_tm t) \<and>
   (\<forall>t. size t < n \<longrightarrow> scoped_brs 0 0 t \<longrightarrow> lc_brs t) \<and>
   (\<forall>t. size t < n \<longrightarrow> scoped_co 0 0 t \<longrightarrow> lc_co t) \<and>
   (\<forall>t. size t < n \<longrightarrow> scoped_constraint 0 0 t \<longrightarrow> lc_constraint t)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have rec_tm: "\<And>t. size t < n \<Longrightarrow> scoped_tm 0 0 t \<Longrightarrow> lc_tm t"
    using Suc.IH by blast
  have rec_brs: "\<And>t. size t < n \<Longrightarrow> scoped_brs 0 0 t \<Longrightarrow> lc_brs t"
    using Suc.IH by blast
  have rec_co: "\<And>t. size t < n \<Longrightarrow> scoped_co 0 0 t \<Longrightarrow> lc_co t"
    using Suc.IH by blast
  have rec_constraint: "\<And>t. size t < n \<Longrightarrow> scoped_constraint 0 0 t \<Longrightarrow> lc_constraint t"
    using Suc.IH by blast
  have step_tm: "\<And>t. size t < Suc n \<Longrightarrow> scoped_tm 0 0 t \<Longrightarrow> lc_tm t"
  proof -
    fix t
    assume "size t < Suc n" and "scoped_tm 0 0 t"
    then show "lc_tm t"
      by (cases t; auto intro!: lc_intros intro: rec_tm rec_brs rec_co rec_constraint dest: size_sum_less)
  qed
  have step_brs: "\<And>t. size t < Suc n \<Longrightarrow> scoped_brs 0 0 t \<Longrightarrow> lc_brs t"
  proof -
    fix t
    assume "size t < Suc n" and "scoped_brs 0 0 t"
    then show "lc_brs t"
      by (cases t; auto intro!: lc_intros intro: rec_tm rec_brs rec_co rec_constraint dest: size_sum_less)
  qed
  have step_co: "\<And>t. size t < Suc n \<Longrightarrow> scoped_co 0 0 t \<Longrightarrow> lc_co t"
  proof -
    fix t
    assume "size t < Suc n" and "scoped_co 0 0 t"
    then show "lc_co t"
      by (cases t; auto intro!: lc_intros intro: rec_tm rec_brs rec_co rec_constraint dest: size_sum_less)
  qed
  have step_constraint: "\<And>t. size t < Suc n \<Longrightarrow> scoped_constraint 0 0 t \<Longrightarrow> lc_constraint t"
  proof -
    fix t
    assume "size t < Suc n" and "scoped_constraint 0 0 t"
    then show "lc_constraint t"
      by (cases t; auto intro!: lc_intros intro: rec_tm rec_brs rec_co rec_constraint dest: size_sum_less)
  qed
  show ?case using step_tm step_brs step_co step_constraint by blast
qed

lemma scoped_is_lc_tm: "scoped_tm 0 0 t \<Longrightarrow> lc_tm t"
  using scoped_lc_bounded[of "Suc (size t)"] by blast

lemma scoped_is_lc_co: "scoped_co 0 0 t \<Longrightarrow> lc_co t"
  using scoped_lc_bounded[of "Suc (size t)"] by blast

lemma scoped_is_lc_constraint: "scoped_constraint 0 0 t \<Longrightarrow> lc_constraint t"
  using scoped_lc_bounded[of "Suc (size t)"] by blast



definition good_subst :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> nat fset \<Rightarrow> bool"
  where "good_subst f g S \<longleftrightarrow>
    (\<forall>x. scoped_tm 0 0 (f x) \<and> scoped_co 0 0 (g x)) \<and>
    (\<forall>x. x |\<notin>| S \<longrightarrow> f x = a_Var_f x \<and> g x = g_Var_f x) \<and>
    (\<forall>x. x |\<in>| S \<longrightarrow> names_tm (f x) |\<subseteq>| S \<and> names_co (g x) |\<subseteq>| S)"

lemma good_scope_tm: "good_subst f g S \<Longrightarrow> scoped_tm 0 0 (f x)"
  unfolding good_subst_def by blast

lemma good_scope_co: "good_subst f g S \<Longrightarrow> scoped_co 0 0 (g x)"
  unfolding good_subst_def by blast

lemma good_fresh_tm: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow> f x = a_Var_f x"
  unfolding good_subst_def by blast

lemma good_fresh_co: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow> g x = g_Var_f x"
  unfolding good_subst_def by blast

lemma good_domain_tm: "good_subst f g S \<Longrightarrow> x |\<in>| S \<Longrightarrow> names_tm (f x) |\<subseteq>| S"
  unfolding good_subst_def by blast

lemma good_domain_co: "good_subst f g S \<Longrightarrow> x |\<in>| S \<Longrightarrow> names_co (g x) |\<subseteq>| S"
  unfolding good_subst_def by blast

lemma good_open_tm_tm:
  assumes gs: "good_subst f g S"
  shows "replace_tm f g (open_tm_wrt_tm_rec j u t) =
         open_tm_wrt_tm_rec j (replace_tm f g u) (replace_tm f g t)"
  by (rule replace_open_tm_tm[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_tm_brs:
  assumes gs: "good_subst f g S"
  shows "replace_brs f g (open_brs_wrt_tm_rec j u t) =
         open_brs_wrt_tm_rec j (replace_tm f g u) (replace_brs f g t)"
  by (rule replace_open_tm_brs[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_tm_co:
  assumes gs: "good_subst f g S"
  shows "replace_co f g (open_co_wrt_tm_rec j u t) =
         open_co_wrt_tm_rec j (replace_tm f g u) (replace_co f g t)"
  by (rule replace_open_tm_co[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_tm_constraint:
  assumes gs: "good_subst f g S"
  shows "replace_constraint f g (open_constraint_wrt_tm_rec j u t) =
         open_constraint_wrt_tm_rec j (replace_tm f g u) (replace_constraint f g t)"
  by (rule replace_open_tm_constraint[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_co_tm:
  assumes gs: "good_subst f g S"
  shows "replace_tm f g (open_tm_wrt_co_rec j u t) =
         open_tm_wrt_co_rec j (replace_co f g u) (replace_tm f g t)"
  by (rule replace_open_co_tm[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_co_brs:
  assumes gs: "good_subst f g S"
  shows "replace_brs f g (open_brs_wrt_co_rec j u t) =
         open_brs_wrt_co_rec j (replace_co f g u) (replace_brs f g t)"
  by (rule replace_open_co_brs[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_co_co:
  assumes gs: "good_subst f g S"
  shows "replace_co f g (open_co_wrt_co_rec j u t) =
         open_co_wrt_co_rec j (replace_co f g u) (replace_co f g t)"
  by (rule replace_open_co_co[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemma good_open_co_constraint:
  assumes gs: "good_subst f g S"
  shows "replace_constraint f g (open_constraint_wrt_co_rec j u t) =
         open_constraint_wrt_co_rec j (replace_co f g u) (replace_constraint f g t)"
  by (rule replace_open_co_constraint[OF good_scope_tm[OF gs] good_scope_co[OF gs]]) 


lemmas good_open =
  good_open_tm_tm good_open_tm_brs good_open_tm_co good_open_tm_constraint
  good_open_co_tm good_open_co_brs good_open_co_co good_open_co_constraint

lemma subst_lc_tm:
  assumes gs: "good_subst f g S" and lc: "lc_tm t"
  shows "lc_tm (replace_tm f g t)"
proof -
  have sc: "scoped_tm 0 0 t"
    by (rule lc_has_scope[THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format, OF lc])
  show ?thesis
    by (rule scoped_is_lc_tm[OF scoped_replace_tm[OF good_scope_tm[OF gs] good_scope_co[OF gs] sc]])
qed

lemma subst_lc_co:
  assumes gs: "good_subst f g S" and lc: "lc_co t"
  shows "lc_co (replace_co f g t)"
proof -
  have sc: "scoped_co 0 0 t"
    by (rule lc_has_scope[THEN conjunct2, THEN conjunct1, rule_format, OF lc])
  show ?thesis
    by (rule scoped_is_lc_co[OF scoped_replace_co[OF good_scope_tm[OF gs] good_scope_co[OF gs] sc]])
qed

lemma subst_lc_constraint:
  assumes gs: "good_subst f g S" and lc: "lc_constraint t"
  shows "lc_constraint (replace_constraint f g t)"
proof -
  have sc: "scoped_constraint 0 0 t"
    by (rule lc_has_scope[THEN conjunct1, rule_format, OF lc])
  show ?thesis
    by (rule scoped_is_lc_constraint[OF scoped_replace_constraint[OF good_scope_tm[OF gs] good_scope_co[OF gs] sc]])
qed

lemma replace_name_tm_field:
  "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow> (x |\<in>| names_tm (f y)) = (x = y)"
  by (cases "y |\<in>| S") (auto dest: good_domain_tm good_fresh_tm simp: fsubset_iff)

lemma replace_name_co_field:
  "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow> (x |\<in>| names_co (g y)) = (x = y)"
  by (cases "y |\<in>| S") (auto dest: good_domain_co good_fresh_co simp: fsubset_iff)

lemma replace_name_tm: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow>
    (x |\<in>| names_tm (replace_tm f g t)) = (x |\<in>| names_tm t)"
  and replace_name_brs: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow>
    (x |\<in>| names_brs (replace_brs f g b)) = (x |\<in>| names_brs b)"
  and replace_name_co: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow>
    (x |\<in>| names_co (replace_co f g q)) = (x |\<in>| names_co q)"
  and replace_name_constraint: "good_subst f g S \<Longrightarrow> x |\<notin>| S \<Longrightarrow>
    (x |\<in>| names_constraint (replace_constraint f g p)) = (x |\<in>| names_constraint p)"
  by (induction t and b and q and p rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: replace_name_tm_field replace_name_co_field)

lemma names_erase_tm: "names_tm (erase_tm a) |\<subseteq>| names_tm a"
  and names_erase_brs: "names_brs (erase_brs b) |\<subseteq>| names_brs b"
  and names_erase_constraint: "names_constraint (erase_constraint p) |\<subseteq>| names_constraint p"
  by (induction a and b and p rule: erase_tm_erase_brs_erase_constraint.induct)
     (auto simp: fsubset_iff)

lemma erased_fv_names_tm: "fv_tm_tm_tm (erase_tm a) = names_tm (erase_tm a)"
  and erased_fv_names_brs: "fv_tm_tm_brs (erase_brs b) = names_brs (erase_brs b)"
  and erased_fv_names_constraint: "fv_tm_tm_constraint (erase_constraint p) = names_constraint (erase_constraint p)"
  by (induction a and b and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma good_erased_subst:
  assumes gs: "good_subst f g S"
  shows "good_subst (erase_tm \<circ> f) g_Var_f S"
proof -
  have sc: "\<forall>x. scoped_tm 0 0 (erase_tm (f x)) \<and> scoped_co 0 0 (g_Var_f x)"
    using good_scope_tm[OF gs] erase_deep_scope_tm by auto
  have id: "\<forall>x. x |\<notin>| S \<longrightarrow> erase_tm (f x) = a_Var_f x \<and> g_Var_f x = g_Var_f x"
    using good_fresh_tm[OF gs] by fastforce
  have support: "\<forall>x. x |\<in>| S \<longrightarrow>
        names_tm (erase_tm (f x)) |\<subseteq>| S \<and> names_co (g_Var_f x) |\<subseteq>| S"
  proof (intro allI impI conjI)
    fix x
    assume x: "x |\<in>| S"
    show "names_tm (erase_tm (f x)) |\<subseteq>| S"
      by (rule fsubset_trans[OF names_erase_tm good_domain_tm[OF gs x]])
    show "names_co (g_Var_f x) |\<subseteq>| S" using x by (simp add: fsubset_iff)
  qed
  show ?thesis using sc id support unfolding good_subst_def comp_def by blast
qed

lemma subst_rho:
  assumes rho: "RhoCheck r x (erase_tm a)" and gs: "good_subst f g S" and fresh: "x |\<notin>| S"
  shows "RhoCheck r x (erase_tm (replace_tm f g a))"
proof -
  have names: "(x |\<in>| names_tm (erase_tm (replace_tm f g a))) = (x |\<in>| names_tm (erase_tm a))"
    using replace_name_tm[OF good_erased_subst[OF gs] fresh, of "erase_tm a"]
    by (simp only: erase_replace_tm)
  have eq: "(x |\<in>| fv_tm_tm_tm (erase_tm (replace_tm f g a))) =
          (x |\<in>| fv_tm_tm_tm (erase_tm a))"
    using names by (simp only: erased_fv_names_tm)
  from rho show ?thesis
    by (cases) (auto intro: RhoCheck.intros simp: eq)
qed



lemma subst_value_binder:
  assumes gs: "good_subst f g S"
    and ih: "\<forall>x. x |\<notin>| L \<longrightarrow> P (replace_tm f g (open_tm_wrt_tm a (a_Var_f x)))"
  shows "\<forall>x. x |\<notin>| L |\<union>| S \<longrightarrow> P (open_tm_wrt_tm (replace_tm f g a) (a_Var_f x))"
proof (intro allI impI)
  fix x
  assume z: "x |\<notin>| L |\<union>| S"
  have xL: "x |\<notin>| L" and xS: "x |\<notin>| S" using z by auto
  have "P (replace_tm f g (open_tm_wrt_tm a (a_Var_f x)))" using ih xL by blast
  then show "P (open_tm_wrt_tm (replace_tm f g a) (a_Var_f x))"
    by (simp only: good_open_tm_tm[OF gs] replace_tm.simps good_fresh_tm[OF gs xS])
qed

lemmas value_CV = CV
lemmas value_CC = CC
lemmas value_star = Value_Star
lemmas value_pi = Value_Pi
lemmas value_cpi = Value_CPi
lemmas value_abs_rel = Value_AbsRel
lemmas value_uabs_rel = Value_UAbsRel
lemmas value_uabs_irrel = Value_UAbsIrrel
lemmas value_abs_irrel = Value_AbsIrrel
lemmas value_cabs = Value_CAbs
lemmas value_ucabs = Value_UCAbs

lemma subst_value:
  "(CoercedValue a \<longrightarrow> (\<forall>f g S. good_subst f g S \<longrightarrow> CoercedValue (replace_tm f g a))) \<and>
   (Value b \<longrightarrow> (\<forall>f g S. good_subst f g S \<longrightarrow> Value (replace_tm f g b))) \<and>
   (value_type T \<longrightarrow> True)"
proof (rule CoercedValue_Value_value_type.induct,
    goal_cases CV CC Value_Star Value_Pi Value_CPi Value_AbsRel Value_UAbsRel Value_UAbsIrrel Value_AbsIrrel
      Value_CAbs Value_UCAbs VTStar VTPi VTCPi)
  case CV
  then show ?case by (meson value_CV)
next
  case CC
  then show ?case by (simp; meson value_CC subst_lc_co)
next
  case Value_Star
  then show ?case by (simp add: value_star)
next
  case (Value_Pi A rho B)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_Pi rho A B))"
      by (rule subst_lc_tm[OF gs Value_Pi(2)])
    have part: "lc_tm (replace_tm f g A)"
      by (rule subst_lc_tm[OF gs Value_Pi(1)])
    show "Value (replace_tm f g (a_Pi rho A B))"
      using whole part by (auto intro: value_pi)
  qed
next
  case (Value_CPi phi B)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_CPi phi B))"
      by (rule subst_lc_tm[OF gs Value_CPi(2)])
    have part: "lc_constraint (replace_constraint f g phi)"
      by (rule subst_lc_constraint[OF gs Value_CPi(1)])
    show "Value (replace_tm f g (a_CPi phi B))"
      using whole part by (auto intro: value_cpi)
  qed
next
  case (Value_AbsRel A a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_Abs Rel A a))"
      by (rule subst_lc_tm[OF gs Value_AbsRel(2)])
    have part: "lc_tm (replace_tm f g A)"
      by (rule subst_lc_tm[OF gs Value_AbsRel(1)])
    show "Value (replace_tm f g (a_Abs Rel A a))"
      using whole part by (auto intro: value_abs_rel)
  qed
next
  case (Value_UAbsRel a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_UAbs Rel a))"
      by (rule subst_lc_tm[OF gs Value_UAbsRel(1)])
    show "Value (replace_tm f g (a_UAbs Rel a))"
      using whole by (auto intro: value_uabs_rel)
  qed
next
  case (Value_UAbsIrrel L a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have body: "\<forall>x. x |\<notin>| L |\<union>| S \<longrightarrow>
         Value (open_tm_wrt_tm (replace_tm f g a) (a_Var_f x))"
    proof (rule subst_value_binder[OF gs])
      show "\<forall>x. x |\<notin>| L \<longrightarrow> Value (replace_tm f g (open_tm_wrt_tm a (a_Var_f x)))"
        using Value_UAbsIrrel gs by blast
    qed
    show "Value (replace_tm f g (a_UAbs Irrel a))"
      by (simp only: replace_tm.simps; rule value_uabs_irrel[OF body])
  qed
next
  case (Value_AbsIrrel A L a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have part: "lc_tm (replace_tm f g A)"
      by (rule subst_lc_tm[OF gs Value_AbsIrrel(1)])
    have body: "\<forall>x. x |\<notin>| L |\<union>| S \<longrightarrow>
         CoercedValue (open_tm_wrt_tm (replace_tm f g a) (a_Var_f x))"
    proof (rule subst_value_binder[OF gs])
      show "\<forall>x. x |\<notin>| L \<longrightarrow> CoercedValue (replace_tm f g (open_tm_wrt_tm a (a_Var_f x)))"
        using Value_AbsIrrel gs by blast
    qed
    show "Value (replace_tm f g (a_Abs Irrel A a))"
      by (simp only: replace_tm.simps; rule value_abs_irrel[OF part body])
  qed
next
  case (Value_CAbs phi a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_CAbs phi a))"
      by (rule subst_lc_tm[OF gs Value_CAbs(2)])
    have part: "lc_constraint (replace_constraint f g phi)"
      by (rule subst_lc_constraint[OF gs Value_CAbs(1)])
    show "Value (replace_tm f g (a_CAbs phi a))"
      using whole part by (auto intro: value_cabs)
  qed
next
  case (Value_UCAbs a)
  show ?case
  proof (intro allI impI)
    fix f g S
    assume gs: "good_subst f g S"
    have whole: "lc_tm (replace_tm f g (a_UCAbs a))"
      by (rule subst_lc_tm[OF gs Value_UCAbs(1)])
    show "Value (replace_tm f g (a_UCAbs a))"
      using whole by (auto intro: value_ucabs)
  qed
next
  case VTStar
  then show ?case by simp
next
  case VTPi
  then show ?case by simp
next
  case VTCPi
  then show ?case by simp
qed

lemmas subst_valueD = subst_value[THEN conjunct2, THEN conjunct1, rule_format]

lemma replace_erased_fixdef [simp]: "replace_tm f g (erase_tm FixDef) = erase_tm FixDef"
  by (simp add: FixDef_def)

lemma replace_fixty [simp]: "replace_tm f g FixTy = FixTy"
  by (simp add: FixTy_def)

lemmas beta_app = Beta_AppAbs
lemmas beta_capp = Beta_CAppCAbs
lemmas beta_axiom = Beta_Axiom

lemma subst_beta:
  assumes gs: "good_subst f g S" and redex: "Beta a b"
  shows "Beta (replace_tm f g a) (replace_tm f g b)"
  using redex
proof (cases)
  case (Beta_AppAbs b rho v)
  have arg: "lc_tm b" and fun_value: "Value (a_UAbs rho v)" using Beta_AppAbs by blast+
  have lhs: "lc_tm (replace_tm f g b)" by (rule subst_lc_tm[OF gs arg])
  have "Value (replace_tm f g (a_UAbs rho v))" by (rule subst_valueD[OF fun_value gs])
  then have rhs: "Value (a_UAbs rho (replace_tm f g v))" by simp
  show ?thesis using beta_app[OF lhs rhs] Beta_AppAbs
    by (simp add: good_open_tm_tm[OF gs])
next
  case (Beta_CAppCAbs body)
  have original: "lc_tm (a_UCAbs body)" using Beta_CAppCAbs by blast
  have "lc_tm (replace_tm f g (a_UCAbs body))" by (rule subst_lc_tm[OF gs original])
  then have premise: "lc_tm (a_UCAbs (replace_tm f g body))" by simp
  show ?thesis using beta_capp[OF premise] Beta_CAppCAbs
    by (simp add: good_open_co_tm[OF gs])
next
  case Beta_Axiom
  then obtain F A where source: "a = a_Fam F" and ax: "binds F (Ax b A) toplevel" by blast
  from ax have "b = erase_tm FixDef" by (auto simp: toplevel_def erase_sig_def an_toplevel_def)
  then show ?thesis using beta_axiom[OF ax] source by simp
qed

lemma subst_erased_beta:
  "good_subst f g S \<Longrightarrow> Beta (erase_tm a) (erase_tm b) \<Longrightarrow>
    Beta (erase_tm (replace_tm f g a)) (erase_tm (replace_tm f g b))"
  by (simp only: erase_replace_tm; meson good_erased_subst subst_beta)



definition ctx_transfer :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_ctx \<Rightarrow> f_ctx \<Rightarrow> bool"
  where "ctx_transfer f g G H \<longleftrightarrow> AnnCtx H \<and>
      (\<forall>x A. binds x (Tm A) G \<longrightarrow> AnnTyping H (f x) (replace_tm f g A)) \<and>
      (\<forall>c a b A. binds c (Co (Eq a b A)) G \<longrightarrow>
          AnnDefEq H (ctx_dom H) (g c) (replace_tm f g a) (replace_tm f g b))"

definition avail_transfer
  where "avail_transfer f g G H D E \<longleftrightarrow>
      (\<forall>c a b A. binds c (Co (Eq a b A)) G \<longrightarrow> c |\<in>| D \<longrightarrow>
          AnnDefEq H E (g c) (replace_tm f g a) (replace_tm f g b))"

lemma transfer_ctx: "ctx_transfer f g G H \<Longrightarrow> AnnCtx H"
  unfolding ctx_transfer_def by blast

lemma transfer_tm:
  "ctx_transfer f g G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> AnnTyping H (f x) (replace_tm f g A)"
  unfolding ctx_transfer_def by blast

lemma transfer_co:
  "ctx_transfer f g G H \<Longrightarrow> binds c (Co (Eq a b A)) G \<Longrightarrow>
   AnnDefEq H (ctx_dom H) (g c) (replace_tm f g a) (replace_tm f g b)"
  unfolding ctx_transfer_def by blast

lemma transfer_assn:
  "avail_transfer f g G H D E \<Longrightarrow> binds c (Co (Eq a b A)) G \<Longrightarrow> c |\<in>| D
    \<Longrightarrow> AnnDefEq H E (g c) (replace_tm f g a) (replace_tm f g b)"
  unfolding avail_transfer_def by blast

lemma transfer_full: "ctx_transfer f g G H \<Longrightarrow> avail_transfer f g G H (ctx_dom G) (ctx_dom H)"
  unfolding avail_transfer_def using transfer_co by blast

lemma fresh_transfer_tm:
  assumes gs: "good_subst f g S" and map: "ctx_transfer f g G H" and kind: "AnnTyping H (replace_tm f g A) a_Star"
   and fresh: "x |\<notin>| ctx_dom H" and outside: "x |\<notin>| S"
  shows "ctx_transfer f g ([(x,Tm A)]@G) ([(x,Tm (replace_tm f g A))]@H)"
proof -
  let ?H = "[(x,Tm (replace_tm f g A))]@H"
  have ctx: "AnnCtx ?H" by (rule An_ConsTm[OF transfer_ctx[OF map] kind fresh])
  have incl: "set H \<subseteq> set ?H" by auto
  have h: "AnnTyping ?H (f x) (replace_tm f g A)"
    unfolding good_fresh_tm[OF gs outside]
    by (rule An_Var[OF ctx]) simp
  have type_bindings: "\<forall>y B. binds y (Tm B) ([(x,Tm A)]@G) \<longrightarrow> AnnTyping ?H (f y) (replace_tm f g B)"
    using h weaken_typing[OF transfer_tm[OF map] ctx incl] by auto
  have prop_bindings: "\<forall>c a b A'. binds c (Co (Eq a b A')) ([(x,Tm A)]@G) \<longrightarrow>
      AnnDefEq ?H (ctx_dom ?H) (g c) (replace_tm f g a) (replace_tm f g b)"
    using weaken_eq[OF transfer_co[OF map] ctx incl dom_mono[OF incl]] by auto
  show ?thesis unfolding ctx_transfer_def using ctx type_bindings prop_bindings by blast
qed

lemma fresh_transfer_co:
  assumes gs: "good_subst f g S" and map: "ctx_transfer f g G H" and wff: "AnnPropWff H (replace_constraint f g p)"
   and fresh: "x |\<notin>| ctx_dom H" and outside: "x |\<notin>| S"
  shows "ctx_transfer f g ([(x,Co p)]@G) ([(x,Co (replace_constraint f g p))]@H)"
proof -
  obtain a b A where p: "p = Eq a b A" by (cases p) blast
  let ?H = "[(x,Co (replace_constraint f g p))]@H"
  have ctx: "AnnCtx ?H" by (rule An_ConsCo[OF transfer_ctx[OF map] wff fresh])
  have incl: "set H \<subseteq> set ?H" by auto
  have at_x: "binds x (Co (Eq (replace_tm f g a) (replace_tm f g b) (replace_tm f g A))) ?H"
    by (simp add: p)
  have h: "AnnDefEq ?H (ctx_dom ?H) (g x) (replace_tm f g a) (replace_tm f g b)"
    unfolding good_fresh_co[OF gs outside]
    by (rule An_Assn[OF ctx at_x]) simp
  have type_bindings: "\<forall>y B. binds y (Tm B) ([(x,Co p)]@G) \<longrightarrow> AnnTyping ?H (f y) (replace_tm f g B)"
    using weaken_typing[OF transfer_tm[OF map] ctx incl] by auto
  have prop_bindings: "\<forall>c i j Q. binds c (Co (Eq i j Q)) ([(x,Co p)]@G) \<longrightarrow>
      AnnDefEq ?H (ctx_dom ?H) (g c) (replace_tm f g i) (replace_tm f g j)"
    using h weaken_eq[OF transfer_co[OF map] ctx incl dom_mono[OF incl]]
    by (auto simp: p)
  show ?thesis unfolding ctx_transfer_def using ctx type_bindings prop_bindings by blast
qed

lemma fresh_avail:
  assumes r: "avail_transfer f g G H D E" and ctx: "AnnCtx ([(x,v)]@H)" and fresh: "x |\<notin>| D"
  shows "avail_transfer f g ([(x,t)]@G) ([(x,v)]@H) D E"
proof -
  have incl: "set H \<subseteq> set ([(x,v)]@H)" by auto
  show ?thesis unfolding avail_transfer_def
    using fresh weaken_eq[OF transfer_assn[OF r] ctx incl order_refl]
    by auto
qed



lemma replaced_rho_binder:
  assumes gs: "good_subst f h N" and x: "x |\<notin>| N"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "RhoCheck r x (erase_tm (open_tm_wrt_tm (replace_tm f h a) (a_Var_f x)))"
  using subst_rho[OF rho gs x]
  by (simp only: good_open_tm_tm[OF gs] replace_tm.simps good_fresh_tm[OF gs x])

lemma replaced_tm_transport:
  assumes gs: "good_subst f h N" and x: "x |\<notin>| N"
    and e: "open_tm_wrt_tm b (a_Var_f x) =
            open_tm_wrt_tm a (a_Conv (a_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_tm (replace_tm f h b) (a_Var_f x) =
         open_tm_wrt_tm (replace_tm f h a) (a_Conv (a_Var_f x) (g_Sym (replace_co f h g)))"
  using arg_cong[OF e, of "replace_tm f h"]
  by (simp only: good_open_tm_tm[OF gs] replace_tm.simps replace_co.simps good_fresh_tm[OF gs x])

lemma replaced_co_transport:
  assumes gs: "good_subst f h N" and x: "x |\<notin>| N"
    and e: "open_tm_wrt_co b (g_Var_f x) =
            open_tm_wrt_co a (g_Cast (g_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_co (replace_tm f h b) (g_Var_f x) =
         open_tm_wrt_co (replace_tm f h a) (g_Cast (g_Var_f x) (g_Sym (replace_co f h g)))"
  using arg_cong[OF e, of "replace_tm f h"]
  by (simp only: good_open_co_tm[OF gs] replace_co.simps good_fresh_co[OF gs x])

lemma erase_eq_replace:
  "erase_tm a = erase_tm b \<Longrightarrow> erase_tm (replace_tm f h a) = erase_tm (replace_tm f h b)"
  by (simp only: erase_replace_tm)

lemma Ann_replace:
  assumes gs: "good_subst f h N"
  shows
   "(AnnPropWff Gp p \<longrightarrow>
       (\<forall>H. ctx_transfer f h Gp H \<longrightarrow> AnnPropWff H (replace_constraint f h p))) \<and>
    (AnnTyping Gt a A \<longrightarrow>
       (\<forall>H. ctx_transfer f h Gt H \<longrightarrow> AnnTyping H (replace_tm f h a) (replace_tm f h A))) \<and>
    (AnnIso Gi Di gi pi qi \<longrightarrow>
       (\<forall>H E. ctx_transfer f h Gi H \<longrightarrow> avail_transfer f h Gi H Di E \<longrightarrow>
         AnnIso H E (replace_co f h gi) (replace_constraint f h pi) (replace_constraint f h qi))) \<and>
    (AnnDefEq Ge De ge ae be \<longrightarrow>
       (\<forall>H E. ctx_transfer f h Ge H \<longrightarrow> avail_transfer f h Ge H De E \<longrightarrow>
         AnnDefEq H E (replace_co f h ge) (replace_tm f h ae) (replace_tm f h be))) \<and>
    (AnnCtx Gc \<longrightarrow> True) \<and>
    (AnnSig Sg \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct, goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Wff erase_eq_replace)
next
  case An_Star
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Star transfer_ctx)
next
  case An_Var
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Var transfer_tm)
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "ctx_transfer f h G H"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N"
    have w: "AnnTyping H (replace_tm f h A) a_Star" using An_Pi tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnTyping ([(x,Tm (replace_tm f h A))]@H) (open_tm_wrt_tm (replace_tm f h B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Tm A)]@G) ([(x,Tm (replace_tm f h A))]@H)"
        by (rule fresh_transfer_tm[OF gs tr w xH xN])
      note body_ih = An_Pi(1)[rule_format, OF xL, THEN conjunct2]
      have "AnnTyping ([(x,Tm (replace_tm f h A))]@H) (replace_tm f h (open_tm_wrt_tm B (a_Var_f x))) (replace_tm f h a_Star)" using body_ih under by blast
      then show "AnnTyping ([(x,Tm (replace_tm f h A))]@H) (open_tm_wrt_tm (replace_tm f h B) (a_Var_f x)) a_Star"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_tm[OF gs xN])
    qed
    from step_An_Pi[OF under_binder w] show "AnnTyping H (replace_tm f h (a_Pi rho A B)) (replace_tm f h a_Star)"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "ctx_transfer f h G H"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N"
    have w: "AnnTyping H (replace_tm f h A) a_Star" using An_Abs tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnTyping ([(x,Tm (replace_tm f h A))]@H) (open_tm_wrt_tm (replace_tm f h a) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Tm A)]@G) ([(x,Tm (replace_tm f h A))]@H)"
        by (rule fresh_transfer_tm[OF gs tr w xH xN])
      note body_ih = An_Abs(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnTyping ([(x,Tm (replace_tm f h A))]@H) (replace_tm f h (open_tm_wrt_tm a (a_Var_f x))) (replace_tm f h (open_tm_wrt_tm B (a_Var_f x)))" using body_ih under by blast
      then show "AnnTyping ([(x,Tm (replace_tm f h A))]@H) (open_tm_wrt_tm (replace_tm f h a) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B) (a_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_tm[OF gs xN])
    qed
    have rho_a: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        RhoCheck rho x (erase_tm (open_tm_wrt_tm (replace_tm f h a) (a_Var_f x)))"
      using An_Abs(4) by (auto intro: replaced_rho_binder[OF gs])
    from step_An_Abs[OF w under_binder rho_a] show "AnnTyping H (replace_tm f h (a_Abs rho A a)) (replace_tm f h (a_Pi rho A B))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case An_App
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_App )
next
  case An_Conv
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Conv transfer_full)
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "ctx_transfer f h G H"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N"
    have w: "AnnPropWff H (replace_constraint f h phi)" using An_CPi tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (open_tm_wrt_co (replace_tm f h B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Co phi)]@G) ([(x,Co (replace_constraint f h phi))]@H)"
        by (rule fresh_transfer_co[OF gs tr w xH xN])
      note body_ih = An_CPi(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (replace_tm f h (open_tm_wrt_co B (g_Var_f x))) (replace_tm f h a_Star)" using body_ih under by blast
      then show "AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (open_tm_wrt_co (replace_tm f h B) (g_Var_f x)) a_Star"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_co[OF gs xN])
    qed
    from step_An_CPi[OF w under_binder] show "AnnTyping H (replace_tm f h (a_CPi phi B)) (replace_tm f h a_Star)"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "ctx_transfer f h G H"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N"
    have w: "AnnPropWff H (replace_constraint f h phi)" using An_CAbs tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (open_tm_wrt_co (replace_tm f h a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B) (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Co phi)]@G) ([(x,Co (replace_constraint f h phi))]@H)"
        by (rule fresh_transfer_co[OF gs tr w xH xN])
      note body_ih = An_CAbs(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (replace_tm f h (open_tm_wrt_co a (g_Var_f x))) (replace_tm f h (open_tm_wrt_co B (g_Var_f x)))" using body_ih under by blast
      then show "AnnTyping ([(x,Co (replace_constraint f h phi))]@H) (open_tm_wrt_co (replace_tm f h a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B) (g_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_co[OF gs xN])
    qed
    from step_An_CAbs[OF w under_binder] show "AnnTyping H (replace_tm f h (a_CAbs phi a)) (replace_tm f h (a_CPi phi B))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case An_CApp
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_CApp transfer_full)
next
  case (An_Fam G F a A)
  have fixty: "A = FixTy" using An_Fam(3) by (auto simp: an_toplevel_def)
  show ?case using An_Fam fixty by (simp only: replace_tm.simps replace_fixty; meson step_An_Fam transfer_ctx)
next
  case An_PropCong
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_PropCong )
next
  case An_CPiFst
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_CPiFst )
next
  case An_IsoSym
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_IsoSym )
next
  case An_IsoConv
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_IsoConv erase_eq_replace)
next
  case An_Assn
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Assn transfer_assn)
next
  case An_Refl
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Refl )
next
  case An_EraseEq
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_EraseEq transfer_full erase_eq_replace)
next
  case An_Sym
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Sym transfer_full)
next
  case An_Trans
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Trans transfer_full)
next
  case An_Beta
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Beta erase_eq_replace subst_erased_beta)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "ctx_transfer f h G H" and avail: "avail_transfer f h G H D E"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have pi1: "AnnTyping H (a_Pi rho (replace_tm f h A1) (replace_tm f h B1)) a_Star"
      using An_PiCong(6) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have pi2: "AnnTyping H (a_Pi rho (replace_tm f h A1) (replace_tm f h B2)) a_Star"
      using An_PiCong(8) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have pi3: "AnnTyping H (a_Pi rho (replace_tm f h A2) (replace_tm f h B3)) a_Star"
      using An_PiCong(10) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have w: "AnnTyping H (replace_tm f h A1) a_Star" using pi1 by (rule ann_pi_domain)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (open_co_wrt_tm (replace_co f h g2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B2) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N" and xD: "x |\<notin>| D"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f h A1))]@H)"
        by (rule fresh_transfer_tm[OF gs tr w xH xN])
      have under_avail: "avail_transfer f h ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f h A1))]@H) D E"
        by (rule fresh_avail[OF avail transfer_ctx[OF under] xD])
      note body_ih = An_PiCong(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (replace_co f h (open_co_wrt_tm g2 (a_Var_f x))) (replace_tm f h (open_tm_wrt_tm B1 (a_Var_f x))) (replace_tm f h (open_tm_wrt_tm B2 (a_Var_f x)))" using body_ih under under_avail by blast
      then show "AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (open_co_wrt_tm (replace_co f h g2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h B2) (a_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_tm[OF gs xN])
    qed
    have changed: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        (open_tm_wrt_tm (replace_tm f h B3) (a_Var_f x)) = (open_tm_wrt_tm (replace_tm f h B2) (a_Conv (a_Var_f x) (g_Sym (replace_co f h g1))))"
      using An_PiCong(4) by (auto intro: replaced_tm_transport[OF gs])
    have domain_eq: "AnnDefEq H E (replace_co f h g1) (replace_tm f h A1) (replace_tm f h A2)" using An_PiCong(2) tr avail by blast
    from step_An_PiCong[OF domain_eq under_binder changed pi1 pi2 pi3] show "AnnDefEq H E (replace_co f h (g_PiCong rho g1 g2)) (replace_tm f h (a_Pi rho A1 B1)) (replace_tm f h (a_Pi rho A2 B3))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "ctx_transfer f h G H" and avail: "avail_transfer f h G H D E"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have w: "AnnTyping H (replace_tm f h A1) a_Star" using An_AbsCong tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (open_co_wrt_tm (replace_co f h g2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h b1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h b2) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N" and xD: "x |\<notin>| D"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f h A1))]@H)"
        by (rule fresh_transfer_tm[OF gs tr w xH xN])
      have under_avail: "avail_transfer f h ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f h A1))]@H) D E"
        by (rule fresh_avail[OF avail transfer_ctx[OF under] xD])
      note body_ih = An_AbsCong(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (replace_co f h (open_co_wrt_tm g2 (a_Var_f x))) (replace_tm f h (open_tm_wrt_tm b1 (a_Var_f x))) (replace_tm f h (open_tm_wrt_tm b2 (a_Var_f x)))" using body_ih under under_avail by blast
      then show "AnnDefEq ([(x,Tm (replace_tm f h A1))]@H) E (open_co_wrt_tm (replace_co f h g2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h b1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f h b2) (a_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_tm[OF gs xN])
    qed
    have changed: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        (open_tm_wrt_tm (replace_tm f h b3) (a_Var_f x)) = (open_tm_wrt_tm (replace_tm f h b2) (a_Conv (a_Var_f x) (g_Sym (replace_co f h g1))))"
      using An_AbsCong(4) by (auto intro: replaced_tm_transport[OF gs])
    have rho_b1: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        RhoCheck rho x (erase_tm (open_tm_wrt_tm (replace_tm f h b1) (a_Var_f x)))"
      using An_AbsCong(9) by (auto intro: replaced_rho_binder[OF gs])
    have rho_b3: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        RhoCheck rho x (erase_tm (open_tm_wrt_tm (replace_tm f h b3) (a_Var_f x)))"
      using An_AbsCong(10) by (auto intro: replaced_rho_binder[OF gs])
    have domain_eq: "AnnDefEq H E (replace_co f h g1) (replace_tm f h A1) (replace_tm f h A2)" using An_AbsCong(2) tr avail by blast
    have w2: "AnnTyping H (replace_tm f h A2) a_Star" using An_AbsCong(8) tr by (simp only: replace_tm.simps; blast)
    have mid: "AnnTyping H (a_Abs rho (replace_tm f h A1) (replace_tm f h b2)) (replace_tm f h B)"
      using An_AbsCong(12) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    from step_An_AbsCong[OF domain_eq under_binder changed w w2 rho_b1 rho_b3 mid] show "AnnDefEq H E (replace_co f h (g_AbsCong rho g1 g2)) (replace_tm f h (a_Abs rho A1 b1)) (replace_tm f h (a_Abs rho A2 b3))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case An_AppCong
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_AppCong transfer_full)
next
  case An_PiFst
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_PiFst )
next
  case An_PiSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_PiSnd )
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "ctx_transfer f h G H" and avail: "avail_transfer f h G H D E"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have pi1: "AnnTyping H (a_CPi (replace_constraint f h phi1) (replace_tm f h B1)) a_Star"
      using An_CPiCong(6) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have pi2: "AnnTyping H (a_CPi (replace_constraint f h phi2) (replace_tm f h B3)) a_Star"
      using An_CPiCong(8) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have pi3: "AnnTyping H (a_CPi (replace_constraint f h phi1) (replace_tm f h B2)) a_Star"
      using An_CPiCong(10) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have w: "AnnPropWff H (replace_constraint f h phi1)" using pi1 by (rule ann_cpi_constraint)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (open_co_wrt_co (replace_co f h g3) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B1) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B2) (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N" and xD: "x |\<notin>| D"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f h phi1))]@H)"
        by (rule fresh_transfer_co[OF gs tr w xH xN])
      have under_avail: "avail_transfer f h ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f h phi1))]@H) D E"
        by (rule fresh_avail[OF avail transfer_ctx[OF under] xD])
      note body_ih = An_CPiCong(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (replace_co f h (open_co_wrt_co g3 (g_Var_f x))) (replace_tm f h (open_tm_wrt_co B1 (g_Var_f x))) (replace_tm f h (open_tm_wrt_co B2 (g_Var_f x)))" using body_ih under under_avail by blast
      then show "AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (open_co_wrt_co (replace_co f h g3) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B1) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h B2) (g_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_co[OF gs xN])
    qed
    have changed: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        (open_tm_wrt_co (replace_tm f h B3) (g_Var_f x)) = (open_tm_wrt_co (replace_tm f h B2) (g_Cast (g_Var_f x) (g_Sym (replace_co f h g1))))"
      using An_CPiCong(4) by (auto intro: replaced_co_transport[OF gs])
    have domain_eq: "AnnIso H E (replace_co f h g1) (replace_constraint f h phi1) (replace_constraint f h phi2)" using An_CPiCong(2) tr avail by blast
    from step_An_CPiCong[OF domain_eq under_binder changed pi1 pi2 pi3] show "AnnDefEq H E (replace_co f h (g_CPiCong g1 g3)) (replace_tm f h (a_CPi phi1 B1)) (replace_tm f h (a_CPi phi2 B3))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "ctx_transfer f h G H" and avail: "avail_transfer f h G H D E"
    let ?K = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have w: "AnnPropWff H (replace_constraint f h phi1)" using An_CAbsCong(6) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson ann_cabs_constraint)
    have under_binder: "\<forall>x. x |\<notin>| ?K \<longrightarrow> AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (open_co_wrt_co (replace_co f h g3) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h a1) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h a2) (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?K"
      have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N" and xD: "x |\<notin>| D"
        using fresh by auto
      have under: "ctx_transfer f h ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f h phi1))]@H)"
        by (rule fresh_transfer_co[OF gs tr w xH xN])
      have under_avail: "avail_transfer f h ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f h phi1))]@H) D E"
        by (rule fresh_avail[OF avail transfer_ctx[OF under] xD])
      note body_ih = An_CAbsCong(3)[rule_format, OF xL, THEN conjunct2]
      have "AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (replace_co f h (open_co_wrt_co g3 (g_Var_f x))) (replace_tm f h (open_tm_wrt_co a1 (g_Var_f x))) (replace_tm f h (open_tm_wrt_co a2 (g_Var_f x)))" using body_ih under under_avail by blast
      then show "AnnDefEq ([(x,Co (replace_constraint f h phi1))]@H) E (open_co_wrt_co (replace_co f h g3) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h a1) (g_Var_f x)) (open_tm_wrt_co (replace_tm f h a2) (g_Var_f x))"
        by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs] good_fresh_co[OF gs xN])
    qed
    have changed: "\<forall>x. x |\<notin>| ?K \<longrightarrow>
        (open_tm_wrt_co (replace_tm f h a3) (g_Var_f x)) = (open_tm_wrt_co (replace_tm f h a2) (g_Cast (g_Var_f x) (g_Sym (replace_co f h g1))))"
      using An_CAbsCong(4) by (auto intro: replaced_co_transport[OF gs])
    have domain_eq: "AnnIso H E (replace_co f h g1) (replace_constraint f h phi1) (replace_constraint f h phi2)" using An_CAbsCong(2) tr avail by blast
    have lhs: "AnnTyping H (a_CAbs (replace_constraint f h phi1) (replace_tm f h a1)) (a_CPi (replace_constraint f h phi1) (replace_tm f h B1))" using An_CAbsCong(6) tr
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have mid: "AnnTyping H (a_CAbs (replace_constraint f h phi1) (replace_tm f h a2)) (replace_tm f h B)" using An_CAbsCong(8) tr
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have rhs: "AnnTyping H (a_CAbs (replace_constraint f h phi2) (replace_tm f h a3)) (a_CPi (replace_constraint f h phi2) (replace_tm f h B2))" using An_CAbsCong(10) tr
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; blast)
    have ty_eq: "AnnDefEq H (ctx_dom H) (replace_co f h g4) (a_CPi (replace_constraint f h phi1) (replace_tm f h B1)) (a_CPi (replace_constraint f h phi2) (replace_tm f h B2))"
      using An_CAbsCong(12) tr by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson transfer_full)
    from step_An_CAbsCong[OF domain_eq under_binder changed lhs mid rhs ty_eq] show "AnnDefEq H E (replace_co f h (g_CAbsCong g1 g3 g4)) (replace_tm f h (a_CAbs phi1 a1)) (replace_tm f h (a_CAbs phi2 a3))"
      by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps)
  qed
next
  case An_CAppCong
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_CAppCong transfer_full)
next
  case An_CPiSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_CPiSnd transfer_full)
next
  case An_Cast
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_Cast )
next
  case An_IsoSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_co.simps replace_constraint.simps good_open[OF gs]; meson step_An_IsoSnd )
next
  case An_Empty
  then show ?case by simp
next
  case An_ConsTm
  then show ?case by simp
next
  case An_ConsCo
  then show ?case by simp
next
  case An_Sig_Empty
  then show ?case by simp
next
  case An_Sig_ConsAx
  then show ?case by simp
qed



lemmas replace_wff = Ann_replace[THEN conjunct1, rule_format]
lemmas replace_typing = Ann_replace[THEN conjunct2, THEN conjunct1, rule_format]
lemmas replace_iso = Ann_replace[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas replace_eq = Ann_replace[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

lemma good_single_tm:
  "scoped_tm 0 0 u \<Longrightarrow>
    good_subst (a_Var_f(x:=u)) g_Var_f (finsert x (names_tm u))"
  by (auto simp: good_subst_def fsubset_iff)

lemma good_single_co:
  "scoped_co 0 0 g \<Longrightarrow>
    good_subst a_Var_f (g_Var_f(x:=g)) (finsert x (names_co g))"
  by (auto simp: good_subst_def fsubset_iff)

fun names_sort where
    "names_sort (Tm A) = names_tm A"
  | "names_sort (Co p) = names_constraint p"

fun context_names where
    "context_names [] = {||}"
  | "context_names ((x,s)#G) = finsert x (names_sort s |\<union>| context_names G)"

lemma context_names_bind:
  assumes "binds x s G"
  shows "x |\<in>| context_names G" and "names_sort s |\<subseteq>| context_names G"
  using assms by (induction G) (auto simp: fsubset_iff split: prod.splits)+

lemma transfer_identity:
  assumes ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and fv: "\<And>y. y |\<in>| context_names G \<Longrightarrow> f y = a_Var_f y"
    and cv: "\<And>y. y |\<in>| context_names G \<Longrightarrow> h y = g_Var_f y"
  shows "ctx_transfer f h G H"
proof -
  have v: "AnnTyping H (f x) (replace_tm f h A)" if bind: "binds x (Tm A) G" for x A
  proof -
    have head: "f x = a_Var_f x" by (rule fv[OF context_names_bind(1)[OF bind]])
    have inc: "names_tm A |\<subseteq>| context_names G" using context_names_bind(2)[OF bind] by simp
    have rep: "replace_tm f h A = A"
      by (rule replace_fresh_tm) (auto intro: fv cv fsubsetD[OF inc])
    show ?thesis unfolding head rep by (rule An_Var[OF ctx subsetD[OF incl bind]])
  qed
  have g: "AnnDefEq H E (h c) (replace_tm f h a) (replace_tm f h b)"
    if bind: "binds c (Co (Eq a b A)) G" and usable: "c |\<in>| E" for c a b A E
  proof -
    have head: "h c = g_Var_f c" by (rule cv[OF context_names_bind(1)[OF bind]])
    have support: "(names_tm a |\<union>| names_tm b |\<union>| names_tm A) |\<subseteq>| context_names G"
      using context_names_bind(2)[OF bind] by simp
    have sa: "names_tm a |\<subseteq>| context_names G" and sb: "names_tm b |\<subseteq>| context_names G"
      using support by (auto simp: fsubset_iff)
    have ra: "replace_tm f h a = a"
      by (rule replace_fresh_tm) (auto intro: fv cv fsubsetD[OF sa])
    have rb: "replace_tm f h b = b"
      by (rule replace_fresh_tm) (auto intro: fv cv fsubsetD[OF sb])
    show ?thesis unfolding head ra rb by (rule An_Assn[OF ctx subsetD[OF incl bind] usable])
  qed
  show ?thesis unfolding ctx_transfer_def
  proof (intro conjI allI impI)
    show "AnnCtx H" by (rule ctx)
  next
    fix x A
    assume "binds x (Tm A) G"
    then show "AnnTyping H (f x) (replace_tm f h A)" by (rule v)
  next
    fix c a b A
    assume bind: "binds c (Co (Eq a b A)) G"
    show "AnnDefEq H (ctx_dom H) (h c) (replace_tm f h a) (replace_tm f h b)"
      by (rule g[OF bind binding_in_dom[OF subsetD[OF incl bind]]])
  qed
qed

lemma availability_identity:
  assumes ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and fv: "\<And>y. y |\<in>| context_names G \<Longrightarrow> f y = a_Var_f y"
    and cv: "\<And>y. y |\<in>| context_names G \<Longrightarrow> h y = g_Var_f y"
  shows "avail_transfer f h G H D D"
proof (unfold avail_transfer_def, intro allI impI)
  fix c a b A
  assume bind: "binds c (Co (Eq a b A)) G" and use: "c |\<in>| D"
  have head: "h c = g_Var_f c" by (rule cv[OF context_names_bind(1)[OF bind]])
  have support: "(names_tm a |\<union>| names_tm b |\<union>| names_tm A) |\<subseteq>| context_names G"
    using context_names_bind(2)[OF bind] by simp
  have sa: "names_tm a |\<subseteq>| context_names G" and sb: "names_tm b |\<subseteq>| context_names G"
    using support by (auto simp: fsubset_iff)
  have ra: "replace_tm f h a = a"
    by (rule replace_fresh_tm) (auto intro: fv cv fsubsetD[OF sa])
  have rb: "replace_tm f h b = b"
    by (rule replace_fresh_tm) (auto intro: fv cv fsubsetD[OF sb])
  show "AnnDefEq H D (h c) (replace_tm f h a) (replace_tm f h b)"
    unfolding head ra rb by (rule An_Assn[OF ctx subsetD[OF incl bind] use])
qed

lemma ctx_transfer_cons_tm:
  assumes base: "ctx_transfer f h G H" and head: "AnnTyping H (f x) (replace_tm f h A)"
  shows "ctx_transfer f h ([(x,Tm A)]@G) H"
  using base head unfolding ctx_transfer_def by auto

lemma ctx_transfer_cons_co:
  assumes base: "ctx_transfer f h G H"
    and head: "AnnDefEq H (ctx_dom H) (h c) (replace_tm f h a) (replace_tm f h b)"
  shows "ctx_transfer f h ([(c,Co (Eq a b A))]@G) H"
  using base head unfolding ctx_transfer_def by auto

lemma avail_transfer_cons:
  "avail_transfer f h G H D E \<Longrightarrow> x |\<notin>| D \<Longrightarrow>
   avail_transfer f h ([(x,t)]@G) H D E"
  unfolding avail_transfer_def by auto

lemma ctx_transfer_single_tm:
  assumes fresh: "x |\<notin>| context_names G" and name: "x |\<notin>| names_tm A"
    and ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and typing: "AnnTyping H u A"
  shows "ctx_transfer (a_Var_f(x:=u)) g_Var_f ([(x,Tm A)]@G) H"
proof (rule ctx_transfer_cons_tm)
  show "ctx_transfer (a_Var_f(x:=u)) g_Var_f G H"
    by (rule transfer_identity[OF ctx incl]) (use fresh in auto)
  have "replace_tm (a_Var_f(x:=u)) g_Var_f A = A"
    by (rule replace_fresh_tm) (use name in auto)
  then show "AnnTyping H ((a_Var_f(x:=u)) x) (replace_tm (a_Var_f(x:=u)) g_Var_f A)"
    using typing by simp
qed

lemma ctx_transfer_single_co:
  assumes fresh: "x |\<notin>| context_names G" 
    and n1: "x |\<notin>| names_tm a" and n2: "x |\<notin>| names_tm b"
    and ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and eq: "AnnDefEq H (ctx_dom H) g a b"
  shows "ctx_transfer a_Var_f (g_Var_f(x:=g)) ([(x,Co (Eq a b A))]@G) H"
proof (rule ctx_transfer_cons_co)
  show "ctx_transfer a_Var_f (g_Var_f(x:=g)) G H"
    by (rule transfer_identity[OF ctx incl]) (use fresh in auto)
  have a: "replace_tm a_Var_f (g_Var_f(x:=g)) a = a"
    by (rule replace_fresh_tm) (use n1 in auto)
  have b: "replace_tm a_Var_f (g_Var_f(x:=g)) b = b"
    by (rule replace_fresh_tm) (use n2 in auto)
  show "AnnDefEq H (ctx_dom H) ((g_Var_f(x:=g)) x)
      (replace_tm a_Var_f (g_Var_f(x:=g)) a) (replace_tm a_Var_f (g_Var_f(x:=g)) b)"
    using eq by (simp only: a b fun_upd_same)
qed

lemma replace_close_tm_tm:
  "replace_tm (a_Var_f(x:=u)) g_Var_f (close_tm_tm j x t0) = close_tm_tm j x t0"
  and replace_close_tm_brs:
  "replace_brs (a_Var_f(x:=u)) g_Var_f (close_tm_brs j x t1) = close_tm_brs j x t1"
  and replace_close_tm_co:
  "replace_co (a_Var_f(x:=u)) g_Var_f (close_tm_co j x t2) = close_tm_co j x t2"
  and replace_close_tm_constraint:
  "replace_constraint (a_Var_f(x:=u)) g_Var_f (close_tm_constraint j x t3) = close_tm_constraint j x t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j
      rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma replace_open_close_tm_tm:
  "scoped_tm 0 0 u \<Longrightarrow> replace_tm (a_Var_f(x:=u)) g_Var_f t0 =
       open_tm_wrt_tm_rec j u (close_tm_tm j x t0)"
  and replace_open_close_tm_brs:
  "scoped_tm 0 0 u \<Longrightarrow> replace_brs (a_Var_f(x:=u)) g_Var_f t1 =
       open_brs_wrt_tm_rec j u (close_tm_brs j x t1)"
  and replace_open_close_tm_co:
  "scoped_tm 0 0 u \<Longrightarrow> replace_co (a_Var_f(x:=u)) g_Var_f t2 =
       open_co_wrt_tm_rec j u (close_tm_co j x t2)"
  and replace_open_close_tm_constraint:
  "scoped_tm 0 0 u \<Longrightarrow> replace_constraint (a_Var_f(x:=u)) g_Var_f t3 =
       open_constraint_wrt_tm_rec j u (close_tm_constraint j x t3)"
proof -
  show "scoped_tm 0 0 u \<Longrightarrow> replace_tm (a_Var_f(x:=u)) g_Var_f t0 =
       open_tm_wrt_tm_rec j u (close_tm_tm j x t0)"
  proof -
    assume su: "scoped_tm 0 0 u"
    note gs = good_single_tm[OF su, where x=x]
    have "replace_tm (a_Var_f(x:=u)) g_Var_f
         (open_tm_wrt_tm_rec j (a_Var_f x) (close_tm_tm j x t0)) =
         open_tm_wrt_tm_rec j (replace_tm (a_Var_f(x:=u)) g_Var_f (a_Var_f x))
           (replace_tm (a_Var_f(x:=u)) g_Var_f (close_tm_tm j x t0))"
      by (rule good_open_tm_tm[OF gs])
    then show ?thesis by (simp only: open_close_tm_tm replace_tm.simps fun_upd_same replace_close_tm_tm)
  qed
  show "scoped_tm 0 0 u \<Longrightarrow> replace_brs (a_Var_f(x:=u)) g_Var_f t1 =
       open_brs_wrt_tm_rec j u (close_tm_brs j x t1)"
  proof -
    assume su: "scoped_tm 0 0 u"
    note gs = good_single_tm[OF su, where x=x]
    have "replace_brs (a_Var_f(x:=u)) g_Var_f
         (open_brs_wrt_tm_rec j (a_Var_f x) (close_tm_brs j x t1)) =
         open_brs_wrt_tm_rec j (replace_tm (a_Var_f(x:=u)) g_Var_f (a_Var_f x))
           (replace_brs (a_Var_f(x:=u)) g_Var_f (close_tm_brs j x t1))"
      by (rule good_open_tm_brs[OF gs])
    then show ?thesis by (simp only: open_close_tm_brs replace_tm.simps fun_upd_same replace_close_tm_brs)
  qed
  show "scoped_tm 0 0 u \<Longrightarrow> replace_co (a_Var_f(x:=u)) g_Var_f t2 =
       open_co_wrt_tm_rec j u (close_tm_co j x t2)"
  proof -
    assume su: "scoped_tm 0 0 u"
    note gs = good_single_tm[OF su, where x=x]
    have "replace_co (a_Var_f(x:=u)) g_Var_f
         (open_co_wrt_tm_rec j (a_Var_f x) (close_tm_co j x t2)) =
         open_co_wrt_tm_rec j (replace_tm (a_Var_f(x:=u)) g_Var_f (a_Var_f x))
           (replace_co (a_Var_f(x:=u)) g_Var_f (close_tm_co j x t2))"
      by (rule good_open_tm_co[OF gs])
    then show ?thesis by (simp only: open_close_tm_co replace_tm.simps fun_upd_same replace_close_tm_co)
  qed
  show "scoped_tm 0 0 u \<Longrightarrow> replace_constraint (a_Var_f(x:=u)) g_Var_f t3 =
       open_constraint_wrt_tm_rec j u (close_tm_constraint j x t3)"
  proof -
    assume su: "scoped_tm 0 0 u"
    note gs = good_single_tm[OF su, where x=x]
    have "replace_constraint (a_Var_f(x:=u)) g_Var_f
         (open_constraint_wrt_tm_rec j (a_Var_f x) (close_tm_constraint j x t3)) =
         open_constraint_wrt_tm_rec j (replace_tm (a_Var_f(x:=u)) g_Var_f (a_Var_f x))
           (replace_constraint (a_Var_f(x:=u)) g_Var_f (close_tm_constraint j x t3))"
      by (rule good_open_tm_constraint[OF gs])
    then show ?thesis by (simp only: open_close_tm_constraint replace_tm.simps fun_upd_same replace_close_tm_constraint)
  qed
qed

lemma replace_close_co_tm:
  "replace_tm a_Var_f (g_Var_f(x:=u)) (close_co_tm j x t0) = close_co_tm j x t0"
  and replace_close_co_brs:
  "replace_brs a_Var_f (g_Var_f(x:=u)) (close_co_brs j x t1) = close_co_brs j x t1"
  and replace_close_co_co:
  "replace_co a_Var_f (g_Var_f(x:=u)) (close_co_co j x t2) = close_co_co j x t2"
  and replace_close_co_constraint:
  "replace_constraint a_Var_f (g_Var_f(x:=u)) (close_co_constraint j x t3) = close_co_constraint j x t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: j and j and j and j
      rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma replace_open_close_co_tm:
  "scoped_co 0 0 u \<Longrightarrow> replace_tm a_Var_f (g_Var_f(x:=u)) t0 =
       open_tm_wrt_co_rec j u (close_co_tm j x t0)"
  and replace_open_close_co_brs:
  "scoped_co 0 0 u \<Longrightarrow> replace_brs a_Var_f (g_Var_f(x:=u)) t1 =
       open_brs_wrt_co_rec j u (close_co_brs j x t1)"
  and replace_open_close_co_co:
  "scoped_co 0 0 u \<Longrightarrow> replace_co a_Var_f (g_Var_f(x:=u)) t2 =
       open_co_wrt_co_rec j u (close_co_co j x t2)"
  and replace_open_close_co_constraint:
  "scoped_co 0 0 u \<Longrightarrow> replace_constraint a_Var_f (g_Var_f(x:=u)) t3 =
       open_constraint_wrt_co_rec j u (close_co_constraint j x t3)"
proof -
  show "scoped_co 0 0 u \<Longrightarrow> replace_tm a_Var_f (g_Var_f(x:=u)) t0 =
       open_tm_wrt_co_rec j u (close_co_tm j x t0)"
  proof -
    assume su: "scoped_co 0 0 u"
    note gs = good_single_co[OF su, where x=x]
    have "replace_tm a_Var_f (g_Var_f(x:=u))
         (open_tm_wrt_co_rec j (g_Var_f x) (close_co_tm j x t0)) =
         open_tm_wrt_co_rec j (replace_co a_Var_f (g_Var_f(x:=u)) (g_Var_f x))
           (replace_tm a_Var_f (g_Var_f(x:=u)) (close_co_tm j x t0))"
      by (rule good_open_co_tm[OF gs])
    then show ?thesis by (simp only: open_close_co_tm replace_co.simps fun_upd_same replace_close_co_tm)
  qed
  show "scoped_co 0 0 u \<Longrightarrow> replace_brs a_Var_f (g_Var_f(x:=u)) t1 =
       open_brs_wrt_co_rec j u (close_co_brs j x t1)"
  proof -
    assume su: "scoped_co 0 0 u"
    note gs = good_single_co[OF su, where x=x]
    have "replace_brs a_Var_f (g_Var_f(x:=u))
         (open_brs_wrt_co_rec j (g_Var_f x) (close_co_brs j x t1)) =
         open_brs_wrt_co_rec j (replace_co a_Var_f (g_Var_f(x:=u)) (g_Var_f x))
           (replace_brs a_Var_f (g_Var_f(x:=u)) (close_co_brs j x t1))"
      by (rule good_open_co_brs[OF gs])
    then show ?thesis by (simp only: open_close_co_brs replace_co.simps fun_upd_same replace_close_co_brs)
  qed
  show "scoped_co 0 0 u \<Longrightarrow> replace_co a_Var_f (g_Var_f(x:=u)) t2 =
       open_co_wrt_co_rec j u (close_co_co j x t2)"
  proof -
    assume su: "scoped_co 0 0 u"
    note gs = good_single_co[OF su, where x=x]
    have "replace_co a_Var_f (g_Var_f(x:=u))
         (open_co_wrt_co_rec j (g_Var_f x) (close_co_co j x t2)) =
         open_co_wrt_co_rec j (replace_co a_Var_f (g_Var_f(x:=u)) (g_Var_f x))
           (replace_co a_Var_f (g_Var_f(x:=u)) (close_co_co j x t2))"
      by (rule good_open_co_co[OF gs])
    then show ?thesis by (simp only: open_close_co_co replace_co.simps fun_upd_same replace_close_co_co)
  qed
  show "scoped_co 0 0 u \<Longrightarrow> replace_constraint a_Var_f (g_Var_f(x:=u)) t3 =
       open_constraint_wrt_co_rec j u (close_co_constraint j x t3)"
  proof -
    assume su: "scoped_co 0 0 u"
    note gs = good_single_co[OF su, where x=x]
    have "replace_constraint a_Var_f (g_Var_f(x:=u))
         (open_constraint_wrt_co_rec j (g_Var_f x) (close_co_constraint j x t3)) =
         open_constraint_wrt_co_rec j (replace_co a_Var_f (g_Var_f(x:=u)) (g_Var_f x))
           (replace_constraint a_Var_f (g_Var_f(x:=u)) (close_co_constraint j x t3))"
      by (rule good_open_co_constraint[OF gs])
    then show ?thesis by (simp only: open_close_co_constraint replace_co.simps fun_upd_same replace_close_co_constraint)
  qed
qed

lemma ann_open_close_tm:
  assumes fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm A"
    and ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and arg: "AnnTyping H u A"
    and body: "AnnTyping ([(x,Tm A)]@G) t B"
  shows "AnnTyping H (open_tm_wrt_tm (close_tm_tm 0 x t) u)
                       (open_tm_wrt_tm (close_tm_tm 0 x B) u)"
proof -
  have su: "scoped_tm 0 0 u" using ann_scope[THEN conjunct2, THEN conjunct1, rule_format, OF arg] by blast
  have tr: "ctx_transfer (a_Var_f (x:=u)) g_Var_f ([(x,Tm A)]@G) H"
    by (rule ctx_transfer_single_tm[OF fresh ctx incl arg])
  show ?thesis using replace_typing[OF good_single_tm[OF su] body tr]
    by (simp only: replace_open_close_tm_tm[OF su, where x=x and j=0])
qed

lemma ann_open_close_co:
  assumes fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm a |\<union>| names_tm b"
    and ctx: "AnnCtx H" and incl: "set G \<subseteq> set H"
    and arg: "AnnDefEq H (ctx_dom H) u a b"
    and body: "AnnTyping ([(x,Co (Eq a b A))]@G) t B"
  shows "AnnTyping H (open_tm_wrt_co (close_co_tm 0 x t) u)
                       (open_tm_wrt_co (close_co_tm 0 x B) u)"
proof -
  have su: "scoped_co 0 0 u" using ann_scope[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format, OF arg] by blast
  have fresh_ab: "x |\<notin>| names_tm a" "x |\<notin>| names_tm b" using fresh(2) by auto
  have tr: "ctx_transfer a_Var_f (g_Var_f (x:=u)) ([(x,Co (Eq a b A))]@G) H"
    by (rule ctx_transfer_single_co[OF fresh(1) fresh_ab ctx incl arg])
  show ?thesis using replace_typing[OF good_single_co[OF su] body tr]
    by (simp only: replace_open_close_co_tm[OF su, where x=x and j=0])
qed



lemmas ann_typing_ctx = Ann_has_ctx[THEN conjunct2, THEN conjunct1, rule_format]

lemma ann_inst_pi:
  assumes pi: "AnnTyping G (a_Pi rho A B) K" and arg: "AnnTyping G u A"
  shows "AnnTyping G (open_tm_wrt_tm B u) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using pi by (cases rule: AnnTyping.cases) auto
  obtain x where "x |\<notin>| L |\<union>| context_names G |\<union>| names_tm A |\<union>| names_tm B"
    using fresh_nat by blast
  then have l: "x |\<notin>| L" and ctx: "x |\<notin>| context_names G"
    and a: "x |\<notin>| names_tm A" and b: "x |\<notin>| names_tm B" by auto
  have premise: "AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using body l by blast
  show ?thesis
    using ann_open_close_tm[OF ctx a ann_typing_ctx[OF pi] order_refl arg premise]
    by (simp add: close_open_tm_tm b)
qed

lemma ann_inst_cpi:
  assumes pi: "AnnTyping G (a_CPi (Eq a b A) B) K" and arg: "AnnDefEq G (ctx_dom G) g a b"
  shows "AnnTyping G (open_tm_wrt_co B g) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Co (Eq a b A))]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using pi by (cases rule: AnnTyping.cases) auto
  obtain x where "x |\<notin>| L |\<union>| context_names G |\<union>| (names_tm a |\<union>| names_tm b) |\<union>| names_tm B"
    using fresh_nat by blast
  then have l: "x |\<notin>| L" and ctx: "x |\<notin>| context_names G"
    and ab: "x |\<notin>| names_tm a |\<union>| names_tm b" and b: "x |\<notin>| names_tm B" by auto
  have premise: "AnnTyping ([(x,Co (Eq a b A))]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using body l by blast
  show ?thesis
    using ann_open_close_co[OF ctx ab ann_typing_ctx[OF pi] order_refl arg premise]
    by (simp add: close_open_co_tm b)
qed

lemma ann_type_regular:
  "(AnnPropWff Gp p \<longrightarrow> True) \<and>
   (AnnTyping Gt a A \<longrightarrow> AnnTyping Gt A a_Star) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow> True) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow> True) \<and>
   (AnnCtx Gc \<longrightarrow> True) \<and>
   (AnnSig Sg \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct,
    goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case by simp
next
  case An_Star
  then show ?case by (meson step_An_Star)
next
  case An_Var
  then show ?case by (meson ann_ctx_lookup_tm)
next
  case An_Pi
  then show ?case by (meson ann_typing_ctx step_An_Star)
next
  case An_Abs
  then show ?case by (meson step_An_Pi)
next
  case An_App
  then show ?case by (meson ann_inst_pi)
next
  case An_Conv
  from An_Conv(5) show ?case .
next
  case An_CPi
  then show ?case by (meson Ann_has_ctx step_An_Star)
next
  case An_CAbs
  then show ?case by (meson step_An_CPi)
next
  case An_CApp
  then show ?case by (meson ann_inst_cpi)
next
  case (An_Fam G F a A)
  show ?case by (rule weaken_typing[OF An_Fam(4) An_Fam(1)]) simp
next
  case An_PropCong
  then show ?case by simp
next
  case An_CPiFst
  then show ?case by simp
next
  case An_IsoSym
  then show ?case by simp
next
  case An_IsoConv
  then show ?case by simp
next
  case An_Assn
  then show ?case by simp
next
  case An_Refl
  then show ?case by simp
next
  case An_EraseEq
  then show ?case by simp
next
  case An_Sym
  then show ?case by simp
next
  case An_Trans
  then show ?case by simp
next
  case An_Beta
  then show ?case by simp
next
  case An_PiCong
  then show ?case by simp
next
  case An_AbsCong
  then show ?case by simp
next
  case An_AppCong
  then show ?case by simp
next
  case An_PiFst
  then show ?case by simp
next
  case An_PiSnd
  then show ?case by simp
next
  case An_CPiCong
  then show ?case by simp
next
  case An_CAbsCong
  then show ?case by simp
next
  case An_CAppCong
  then show ?case by simp
next
  case An_CPiSnd
  then show ?case by simp
next
  case An_Cast
  then show ?case by simp
next
  case An_IsoSnd
  then show ?case by simp
next
  case An_Empty
  then show ?case by simp
next
  case An_ConsTm
  then show ?case by simp
next
  case An_ConsCo
  then show ?case by simp
next
  case An_Sig_Empty
  then show ?case by simp
next
  case An_Sig_ConsAx
  then show ?case by simp
qed

lemmas ann_type_kind = ann_type_regular[THEN conjunct2, THEN conjunct1, rule_format]



fun product_head where
    "product_head (a_Pi r A B) = True"
  | "product_head (a_CPi p B) = True"
  | "product_head _ = False"

definition kinded_product where
  "kinded_product G a \<longleftrightarrow> (product_head a \<longrightarrow> AnnTyping G a a_Star)"

lemma kinded_product_of_typing:
  "AnnTyping G a A \<Longrightarrow> kinded_product G a"
  unfolding kinded_product_def
  by (cases a; auto elim: AnnTyping.cases)

lemma product_pi_kind:
  "kinded_product G (a_Pi r A B) \<Longrightarrow> AnnTyping G (a_Pi r A B) a_Star"
  by (simp add: kinded_product_def)

lemma product_cpi_kind:
  "kinded_product G (a_CPi p B) \<Longrightarrow> AnnTyping G (a_CPi p B) a_Star"
  by (simp add: kinded_product_def)

lemma wff_product_heads:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> kinded_product G a \<and> kinded_product G b"
  by (auto elim: AnnPropWff.cases intro: kinded_product_of_typing)

lemma wff_type_kind:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> AnnTyping G A a_Star"
  by (auto elim: AnnPropWff.cases intro: ann_type_kind)

lemma ann_coercion_kinds:
  "(AnnPropWff Gp p \<longrightarrow> True) \<and>
   (AnnTyping Gt a A \<longrightarrow> True) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow> AnnPropWff Gi pi \<and> AnnPropWff Gi qi) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow> kinded_product Ge ae \<and> kinded_product Ge be) \<and>
   (AnnCtx Gc \<longrightarrow> True) \<and>
   (AnnSig Sg \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct, goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case by (simp)
next
  case An_Star
  then show ?case by (simp)
next
  case An_Var
  then show ?case by (simp)
next
  case An_Pi
  then show ?case by (simp)
next
  case An_Abs
  then show ?case by (simp)
next
  case An_App
  then show ?case by (simp)
next
  case An_Conv
  then show ?case by (simp)
next
  case An_CPi
  then show ?case by (simp)
next
  case An_CAbs
  then show ?case by (simp)
next
  case An_CApp
  then show ?case by (simp)
next
  case An_Fam
  then show ?case by (simp)
next
  case An_PropCong
  then show ?case by (blast)
next
  case An_CPiFst
  then show ?case by (meson ann_cpi_constraint product_cpi_kind)
next
  case An_IsoSym
  then show ?case by (blast)
next
  case An_IsoConv
  then show ?case by (blast)
next
  case An_Assn
  then show ?case by (meson ann_ctx_lookup_co wff_product_heads)
next
  case An_Refl
  then show ?case by (meson kinded_product_of_typing)
next
  case An_EraseEq
  then show ?case by (meson kinded_product_of_typing)
next
  case An_Sym
  then show ?case by (meson kinded_product_of_typing)
next
  case An_Trans
  then show ?case by (blast)
next
  case An_Beta
  then show ?case by (meson kinded_product_of_typing)
next
  case An_PiCong
  then show ?case by (meson kinded_product_of_typing)
next
  case An_AbsCong
  then show ?case by (simp add: kinded_product_def)
next
  case An_AppCong
  then show ?case by (meson kinded_product_of_typing)
next
  case An_PiFst
  then show ?case by (meson product_pi_kind ann_pi_domain kinded_product_of_typing)
next
  case An_PiSnd
  then show ?case by (meson product_pi_kind ann_inst_pi kinded_product_of_typing)
next
  case An_CPiCong
  then show ?case by (meson kinded_product_of_typing)
next
  case An_CAbsCong
  then show ?case by (meson kinded_product_of_typing)
next
  case An_CAppCong
  then show ?case by (meson kinded_product_of_typing)
next
  case An_CPiSnd
  then show ?case by (meson product_cpi_kind ann_inst_cpi kinded_product_of_typing)
next
  case An_Cast
  then show ?case by (meson wff_product_heads)
next
  case An_IsoSnd
  then show ?case by (meson wff_type_kind kinded_product_of_typing)
next
  case An_Empty
  then show ?case by (simp)
next
  case An_ConsTm
  then show ?case by (simp)
next
  case An_ConsCo
  then show ?case by (simp)
next
  case An_Sig_Empty
  then show ?case by (simp)
next
  case An_Sig_ConsAx
  then show ?case by (simp)
qed

lemmas ann_iso_wff = ann_coercion_kinds[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas ann_eq_kinded = ann_coercion_kinds[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]



definition permits_weakening where
  "permits_weakening G D E \<longleftrightarrow>
    (\<forall>x p. binds x (Co p) G \<longrightarrow> x |\<in>| D \<longrightarrow> x |\<in>| E)"

lemma permits_self [simp]: "permits_weakening G D D"
  unfolding permits_weakening_def by blast

lemma permits_full: "permits_weakening G D (ctx_dom G)"
  unfolding permits_weakening_def by (meson binding_in_dom)

lemma permits_full_extension:
  "set G \<subseteq> set H \<Longrightarrow> permits_weakening G (ctx_dom G) (ctx_dom H)"
  unfolding permits_weakening_def by (meson binding_in_dom subsetD)

lemma permits_lookup:
  "permits_weakening G D E \<Longrightarrow> binds x (Co p) G \<Longrightarrow> x |\<in>| D \<Longrightarrow> x |\<in>| E"
  unfolding permits_weakening_def by blast

lemma permits_cons:
  "permits_weakening G D E \<Longrightarrow> x |\<notin>| D \<Longrightarrow> permits_weakening ([(x,t)]@G) D E"
  unfolding permits_weakening_def by auto

lemmas step_E_Wff = E_Wff
lemmas step_E_Star = E_Star
lemmas step_E_Var = E_Var
lemmas step_E_Pi = E_Pi
lemmas step_E_Abs = E_Abs
lemmas step_E_App = E_App
lemmas step_E_IApp = E_IApp
lemmas step_E_Conv = E_Conv
lemmas step_E_CPi = E_CPi
lemmas step_E_CAbs = E_CAbs
lemmas step_E_CApp = E_CApp
lemmas step_E_Fam = E_Fam
lemmas step_E_PropCong = E_PropCong
lemmas step_E_IsoConv = E_IsoConv
lemmas step_E_CPiFst = E_CPiFst
lemmas step_E_Assn = E_Assn
lemmas step_E_Refl = E_Refl
lemmas step_E_Sym = E_Sym
lemmas step_E_Trans = E_Trans
lemmas step_E_Beta = E_Beta
lemmas step_E_PiCong = E_PiCong
lemmas step_E_AbsCong = E_AbsCong
lemmas step_E_AppCong = E_AppCong
lemmas step_E_IAppCong = E_IAppCong
lemmas step_E_PiFst = E_PiFst
lemmas step_E_PiSnd = E_PiSnd
lemmas step_E_CPiCong = E_CPiCong
lemmas step_E_CAbsCong = E_CAbsCong
lemmas step_E_CAppCong = E_CAppCong
lemmas step_E_CPiSnd = E_CPiSnd
lemmas step_E_Cast = E_Cast
lemmas step_E_EqConv = E_EqConv
lemmas step_E_IsoSnd = E_IsoSnd
lemmas step_E_Empty = E_Empty
lemmas step_E_ConsTm = E_ConsTm
lemmas step_E_ConsCo = E_ConsCo

lemma implicit_has_ctx:
  "(PropWff Gp p \<longrightarrow> Ctx Gp) \<and>
   (Typing Gt a A \<longrightarrow> Ctx Gt) \<and>
   (Iso Gi Di pi qi \<longrightarrow> Ctx Gi) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow> Ctx Ge) \<and>
   (Ctx Gc \<longrightarrow> True)"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.induct) auto

lemma implicit_weaken:
  "(PropWff Gp p \<longrightarrow> (\<forall>H. Ctx H \<longrightarrow> set Gp \<subseteq> set H \<longrightarrow> PropWff H p)) \<and>
   (Typing Gt a A \<longrightarrow> (\<forall>H. Ctx H \<longrightarrow> set Gt \<subseteq> set H \<longrightarrow> Typing H a A)) \<and>
   (Iso Gi Di pi qi \<longrightarrow>
     (\<forall>H E. Ctx H \<longrightarrow> set Gi \<subseteq> set H \<longrightarrow> permits_weakening Gi Di E \<longrightarrow> Iso H E pi qi)) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow>
     (\<forall>H E. Ctx H \<longrightarrow> set Ge \<subseteq> set H \<longrightarrow> permits_weakening Ge De E \<longrightarrow> DefEq H E ae be Ae)) \<and>
   (Ctx Gc \<longrightarrow> True)"
proof (rule PropWff_Typing_Iso_DefEq_Ctx.induct, goal_cases E_Wff E_Star E_Var E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta E_PiCong E_AbsCong E_AppCong E_IAppCong E_PiFst E_PiSnd E_CPiCong E_CAbsCong E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd E_Empty E_ConsTm E_ConsCo)
  case E_Wff
  then show ?case by (meson step_E_Wff )
next
  case E_Star
  then show ?case by (meson step_E_Star )
next
  case E_Var
  then show ?case by (meson step_E_Var subsetD)
next
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume h: "Ctx H" and s: "set G \<subseteq> set H"
    let ?K = "ctx_dom H"
    have k: "Typing H A a_Star" using E_Pi h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> Typing ([(x,Tm A)]@H) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" by auto
      have h': "Ctx ([(x,Tm A)]@H)" by (rule E_ConsTm[OF h k xH])
      have s': "set ([(x,Tm A)]@G) \<subseteq> set ([(x,Tm A)]@H)" by (rule subset_ext[OF s])
      note ih = E_Pi(1)[rule_format, OF xL, THEN conjunct2]
      show "Typing ([(x,Tm A)]@H) (open_tm_wrt_tm B (a_Var_f x)) a_Star" using ih h' s' by blast
    qed
    show "Typing H (a_Pi rho A B) a_Star"
      apply (rule step_E_Pi[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      done
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume h: "Ctx H" and s: "set G \<subseteq> set H"
    let ?K = "ctx_dom H"
    have k: "Typing H A a_Star" using E_Abs h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> Typing ([(x,Tm A)]@H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" by auto
      have h': "Ctx ([(x,Tm A)]@H)" by (rule E_ConsTm[OF h k xH])
      have s': "set ([(x,Tm A)]@G) \<subseteq> set ([(x,Tm A)]@H)" by (rule subset_ext[OF s])
      note ih = E_Abs(1)[rule_format, OF xL, THEN conjunct2]
      show "Typing ([(x,Tm A)]@H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))" using ih h' s' by blast
    qed
    note fr4 = enlarge_fresh[OF E_Abs(4), where K="?K"]
    show "Typing H (a_UAbs rho a) (a_Pi rho A B)"
      apply (rule step_E_Abs[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      subgoal using fr4 .
      done
  qed
next
  case E_App
  then show ?case by (meson step_E_App )
next
  case E_IApp
  then show ?case by (meson step_E_IApp )
next
  case E_Conv
  then show ?case by (meson step_E_Conv permits_full_extension)
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix H
    assume h: "Ctx H" and s: "set G \<subseteq> set H"
    let ?K = "ctx_dom H"
    have k: "PropWff H phi" using E_CPi h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> Typing ([(x,Co phi)]@H) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" by auto
      have h': "Ctx ([(x,Co phi)]@H)" by (rule E_ConsCo[OF h k xH])
      have s': "set ([(x,Co phi)]@G) \<subseteq> set ([(x,Co phi)]@H)" by (rule subset_ext[OF s])
      note ih = E_CPi(1)[rule_format, OF xL, THEN conjunct2]
      show "Typing ([(x,Co phi)]@H) (open_tm_wrt_co B (g_Var_f x)) a_Star" using ih h' s' by blast
    qed
    show "Typing H (a_CPi phi B) a_Star"
      apply (rule step_E_CPi[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      done
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume h: "Ctx H" and s: "set G \<subseteq> set H"
    let ?K = "ctx_dom H"
    have k: "PropWff H phi" using E_CAbs h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> Typing ([(x,Co phi)]@H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" by auto
      have h': "Ctx ([(x,Co phi)]@H)" by (rule E_ConsCo[OF h k xH])
      have s': "set ([(x,Co phi)]@G) \<subseteq> set ([(x,Co phi)]@H)" by (rule subset_ext[OF s])
      note ih = E_CAbs(1)[rule_format, OF xL, THEN conjunct2]
      show "Typing ([(x,Co phi)]@H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))" using ih h' s' by blast
    qed
    show "Typing H (a_UCAbs a) (a_CPi phi B)"
      apply (rule step_E_CAbs[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      done
  qed
next
  case E_CApp
  then show ?case by (meson step_E_CApp permits_full_extension)
next
  case E_Fam
  then show ?case by (meson step_E_Fam )
next
  case E_PropCong
  then show ?case by (meson step_E_PropCong )
next
  case E_IsoConv
  then show ?case by (meson step_E_IsoConv )
next
  case E_CPiFst
  then show ?case by (meson step_E_CPiFst )
next
  case E_Assn
  then show ?case by (meson step_E_Assn permits_lookup subsetD)
next
  case E_Refl
  then show ?case by (meson step_E_Refl )
next
  case E_Sym
  then show ?case by (meson step_E_Sym )
next
  case E_Trans
  then show ?case by (meson step_E_Trans )
next
  case E_Beta
  then show ?case by (meson step_E_Beta )
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume h: "Ctx H" and s: "set G \<subseteq> set H" and permits: "permits_weakening G D E"
    let ?K = "ctx_dom H |\<union>| D"
    have k: "Typing H A1 a_Star" using E_PiCong h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> DefEq ([(x,Tm A1)]@H) E (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xD: "x |\<notin>| D" by auto
      have h': "Ctx ([(x,Tm A1)]@H)" by (rule E_ConsTm[OF h k xH])
      have s': "set ([(x,Tm A1)]@G) \<subseteq> set ([(x,Tm A1)]@H)" by (rule subset_ext[OF s])
      have perms: "permits_weakening ([(x,Tm A1)]@G) D E" by (rule permits_cons[OF permits xD])
      note ih = E_PiCong(3)[rule_format, OF xL, THEN conjunct2]
      show "DefEq ([(x,Tm A1)]@H) E (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star" using ih h' s' perms by blast
    qed
    show "DefEq H E (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
      apply (rule step_E_PiCong[where L="L |\<union>| ?K"])
      subgoal using E_PiCong(2) h s permits by blast
      subgoal using under .
      subgoal using k .
      subgoal using E_PiCong(7) h s by blast
      subgoal using E_PiCong(9) h s by blast
      done
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume h: "Ctx H" and s: "set G \<subseteq> set H" and permits: "permits_weakening G D E"
    let ?K = "ctx_dom H |\<union>| D"
    have k: "Typing H A1 a_Star" using E_AbsCong h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> DefEq ([(x,Tm A1)]@H) E (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xD: "x |\<notin>| D" by auto
      have h': "Ctx ([(x,Tm A1)]@H)" by (rule E_ConsTm[OF h k xH])
      have s': "set ([(x,Tm A1)]@G) \<subseteq> set ([(x,Tm A1)]@H)" by (rule subset_ext[OF s])
      have perms: "permits_weakening ([(x,Tm A1)]@G) D E" by (rule permits_cons[OF permits xD])
      note ih = E_AbsCong(1)[rule_format, OF xL, THEN conjunct2]
      show "DefEq ([(x,Tm A1)]@H) E (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))" using ih h' s' perms by blast
    qed
    note fr4 = enlarge_fresh[OF E_AbsCong(4), where K="?K"]
    note fr5 = enlarge_fresh[OF E_AbsCong(5), where K="?K"]
    show "DefEq H E (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B)"
      apply (rule step_E_AbsCong[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      subgoal using fr4 .
      subgoal using fr5 .
      done
  qed
next
  case E_AppCong
  then show ?case by (meson step_E_AppCong )
next
  case E_IAppCong
  then show ?case by (meson step_E_IAppCong )
next
  case E_PiFst
  then show ?case by (meson step_E_PiFst )
next
  case E_PiSnd
  then show ?case by (meson step_E_PiSnd )
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume h: "Ctx H" and s: "set G \<subseteq> set H" and permits: "permits_weakening G D E"
    let ?K = "ctx_dom H |\<union>| D"
    have k: "PropWff H phi1" using E_CPiCong h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> DefEq ([(x,Co phi1)]@H) E (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xD: "x |\<notin>| D" by auto
      have h': "Ctx ([(x,Co phi1)]@H)" by (rule E_ConsCo[OF h k xH])
      have s': "set ([(x,Co phi1)]@G) \<subseteq> set ([(x,Co phi1)]@H)" by (rule subset_ext[OF s])
      have perms: "permits_weakening ([(x,Co phi1)]@G) D E" by (rule permits_cons[OF permits xD])
      note ih = E_CPiCong(3)[rule_format, OF xL, THEN conjunct2]
      show "DefEq ([(x,Co phi1)]@H) E (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) a_Star" using ih h' s' perms by blast
    qed
    show "DefEq H E (a_CPi phi1 A) (a_CPi phi2 B) a_Star"
      apply (rule step_E_CPiCong[where L="L |\<union>| ?K"])
      subgoal using E_CPiCong(2) h s permits by blast
      subgoal using under .
      subgoal using k .
      subgoal using E_CPiCong(7) h s by blast
      subgoal using E_CPiCong(9) h s by blast
      done
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume h: "Ctx H" and s: "set G \<subseteq> set H" and permits: "permits_weakening G D E"
    let ?K = "ctx_dom H |\<union>| D"
    have k: "PropWff H phi1" using E_CAbsCong h s by blast
    have under: "\<forall>x. x |\<notin>| L |\<union>| ?K \<longrightarrow> DefEq ([(x,Co phi1)]@H) E (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| L |\<union>| ?K"
      then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom H" and xD: "x |\<notin>| D" by auto
      have h': "Ctx ([(x,Co phi1)]@H)" by (rule E_ConsCo[OF h k xH])
      have s': "set ([(x,Co phi1)]@G) \<subseteq> set ([(x,Co phi1)]@H)" by (rule subset_ext[OF s])
      have perms: "permits_weakening ([(x,Co phi1)]@G) D E" by (rule permits_cons[OF permits xD])
      note ih = E_CAbsCong(1)[rule_format, OF xL, THEN conjunct2]
      show "DefEq ([(x,Co phi1)]@H) E (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))" using ih h' s' perms by blast
    qed
    show "DefEq H E (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B)"
      apply (rule step_E_CAbsCong[where L="L |\<union>| ?K"])
      subgoal using under .
      subgoal using k .
      done
  qed
next
  case E_CAppCong
  then show ?case by (meson step_E_CAppCong permits_full_extension)
next
  case E_CPiSnd
  then show ?case by (meson step_E_CPiSnd permits_full_extension)
next
  case E_Cast
  then show ?case by (meson step_E_Cast )
next
  case E_EqConv
  then show ?case by (meson step_E_EqConv permits_full_extension)
next
  case E_IsoSnd
  then show ?case by (meson step_E_IsoSnd )
next
  case E_Empty
  then show ?case by simp
next
  case E_ConsTm
  then show ?case by simp
next
  case E_ConsCo
  then show ?case by simp
qed

lemmas implicit_weaken_wff = implicit_weaken[THEN conjunct1, rule_format]
lemmas implicit_weaken_typing = implicit_weaken[THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_weaken_iso = implicit_weaken[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_weaken_eq = implicit_weaken[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

lemma implicit_eq_full:
  "DefEq G D a b A \<Longrightarrow> DefEq G (ctx_dom G) a b A"
  by (meson implicit_has_ctx[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
            implicit_weaken_eq permits_full order_refl)

lemma implicit_iso_full:
  "Iso G D p q \<Longrightarrow> Iso G (ctx_dom G) p q"
  by (meson implicit_has_ctx[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
            implicit_weaken_iso permits_full order_refl)



lemma fv_names_tm: "fv_tm_tm_tm t |\<subseteq>| names_tm t"
  and fv_names_brs: "fv_tm_tm_brs b |\<subseteq>| names_brs b"
  and fv_names_co: "fv_tm_tm_co g |\<subseteq>| names_co g"
  and fv_names_constraint: "fv_tm_tm_constraint p |\<subseteq>| names_constraint p"
  by (induction t and b and g and p rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: fsubset_iff)

lemma replace_fv_field:
  "good_subst f g_Var_f N \<Longrightarrow> x |\<notin>| N \<Longrightarrow> (x |\<in>| fv_tm_tm_tm (f y)) = (x = y)"
  by (cases "y |\<in>| N")
    (auto dest: good_fresh_tm fsubsetD[OF fv_names_tm] fsubsetD[OF good_domain_tm])

lemma replace_fv_tm:
  "good_subst f g_Var_f N \<Longrightarrow> x |\<notin>| N \<Longrightarrow>
    (x |\<in>| fv_tm_tm_tm (replace_tm f g_Var_f t)) = (x |\<in>| fv_tm_tm_tm t)"
  and replace_fv_brs:
  "good_subst f g_Var_f N \<Longrightarrow> x |\<notin>| N \<Longrightarrow>
    (x |\<in>| fv_tm_tm_brs (replace_brs f g_Var_f b)) = (x |\<in>| fv_tm_tm_brs b)"
  and replace_fv_co:
  "good_subst f g_Var_f N \<Longrightarrow> x |\<notin>| N \<Longrightarrow>
    (x |\<in>| fv_tm_tm_co (replace_co f g_Var_f g)) = (x |\<in>| fv_tm_tm_co g)"
  and replace_fv_constraint:
  "good_subst f g_Var_f N \<Longrightarrow> x |\<notin>| N \<Longrightarrow>
    (x |\<in>| fv_tm_tm_constraint (replace_constraint f g_Var_f p)) = (x |\<in>| fv_tm_tm_constraint p)"
  by (induction t and b and g and p rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: replace_fv_field)

lemma implicit_replace_rho:
  assumes "good_subst f g_Var_f N" and "x |\<notin>| N" and "RhoCheck rho x a"
  shows "RhoCheck rho x (replace_tm f g_Var_f a)"
  using assms(3)
  by (cases) (auto intro: RhoCheck.intros simp: replace_fv_tm[OF assms(1,2)])

definition implicit_transfer where
  "implicit_transfer f G H \<longleftrightarrow> Ctx H \<and>
    (\<forall>x A. binds x (Tm A) G \<longrightarrow> Typing H (f x) (replace_tm f g_Var_f A)) \<and>
    (\<forall>c a b A. binds c (Co (Eq a b A)) G \<longrightarrow> DefEq H (ctx_dom H)
      (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A))"

definition implicit_transfer_avail where
  "implicit_transfer_avail f G H D E \<longleftrightarrow>
    (\<forall>c a b A. binds c (Co (Eq a b A)) G \<longrightarrow> c |\<in>| D \<longrightarrow>
        DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A))"

lemma implicit_transfer_ctx: "implicit_transfer f G H \<Longrightarrow> Ctx H"
  unfolding implicit_transfer_def by blast

lemma implicit_transfer_tm:
  "implicit_transfer f G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> Typing H (f x) (replace_tm f g_Var_f A)"
  unfolding implicit_transfer_def by blast

lemma implicit_transfer_co:
  "implicit_transfer f G H \<Longrightarrow> binds c (Co (Eq a b A)) G \<Longrightarrow>
    DefEq H (ctx_dom H) (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)"
  unfolding implicit_transfer_def by blast

lemma implicit_transfer_eq:
  "implicit_transfer_avail f G H D E \<Longrightarrow> binds c (Co (Eq a b A)) G \<Longrightarrow> c |\<in>| D \<Longrightarrow>
    DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)"
  unfolding implicit_transfer_avail_def by blast

lemma implicit_transfer_full:
  "implicit_transfer f G H \<Longrightarrow> implicit_transfer_avail f G H (ctx_dom G) (ctx_dom H)"
  unfolding implicit_transfer_avail_def using implicit_transfer_co by blast

lemma implicit_transfer_binder_tm:
  assumes gs: "good_subst f g_Var_f N" and tr: "implicit_transfer f G H"
    and k: "Typing H (replace_tm f g_Var_f A) a_Star"
    and xH: "x |\<notin>| ctx_dom H" and xN: "x |\<notin>| N"
  shows "implicit_transfer f ([(x,Tm A)]@G) ([(x,Tm (replace_tm f g_Var_f A))]@H)"
proof -
  let ?H = "[(x,Tm (replace_tm f g_Var_f A))]@H"
  have h: "Ctx ?H" by (rule E_ConsTm[OF implicit_transfer_ctx[OF tr] k xH])
  have incl: "set H \<subseteq> set ?H" by auto
  have lookup: "binds x (Tm (replace_tm f g_Var_f A)) ?H" by simp
  have xx: "Typing ?H (f x) (replace_tm f g_Var_f A)"
    unfolding good_fresh_tm[OF gs xN] by (rule E_Var[OF h lookup])
  have tm: "\<forall>y B. binds y (Tm B) ([(x,Tm A)]@G) \<longrightarrow> Typing ?H (f y) (replace_tm f g_Var_f B)"
    using xx implicit_weaken_typing[OF implicit_transfer_tm[OF tr] h incl] by auto
  have co: "\<forall>c a b B. binds c (Co (Eq a b B)) ([(x,Tm A)]@G) \<longrightarrow>
      DefEq ?H (ctx_dom ?H) (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f B)"
    using implicit_weaken_eq[OF implicit_transfer_co[OF tr] h incl permits_full_extension[OF incl]] by auto
  show ?thesis unfolding implicit_transfer_def using h tm co by blast
qed

lemma implicit_transfer_binder_co:
  assumes tr: "implicit_transfer f G H" and wff: "PropWff H (replace_constraint f g_Var_f p)"
    and xH: "x |\<notin>| ctx_dom H"
  shows "implicit_transfer f ([(x,Co p)]@G) ([(x,Co (replace_constraint f g_Var_f p))]@H)"
proof -
  obtain a b A where p: "p = Eq a b A" by (cases p) blast
  let ?H = "[(x,Co (replace_constraint f g_Var_f p))]@H"
  have h: "Ctx ?H" by (rule E_ConsCo[OF implicit_transfer_ctx[OF tr] wff xH])
  have incl: "set H \<subseteq> set ?H" by auto
  have lookup: "binds x (Co (Eq (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A))) ?H"
    by (simp add: p)
  have xx: "DefEq ?H (ctx_dom ?H) (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)"
    by (rule E_Assn[OF h lookup binding_in_dom[OF lookup]])
  have tm: "\<forall>y B. binds y (Tm B) ([(x,Co p)]@G) \<longrightarrow> Typing ?H (f y) (replace_tm f g_Var_f B)"
    using implicit_weaken_typing[OF implicit_transfer_tm[OF tr] h incl] by auto
  have co: "\<forall>c i j B. binds c (Co (Eq i j B)) ([(x,Co p)]@G) \<longrightarrow>
      DefEq ?H (ctx_dom ?H) (replace_tm f g_Var_f i) (replace_tm f g_Var_f j) (replace_tm f g_Var_f B)"
    using xx implicit_weaken_eq[OF implicit_transfer_co[OF tr] h incl permits_full_extension[OF incl]]
    by (auto simp: p)
  show ?thesis unfolding implicit_transfer_def using h tm co by blast
qed

lemma implicit_transfer_avail_binder:
  assumes tr: "implicit_transfer_avail f G H D E" and h: "Ctx ([(x,v)]@H)" and xD: "x |\<notin>| D"
  shows "implicit_transfer_avail f ([(x,t)]@G) ([(x,v)]@H) D E"
proof -
  have incl: "set H \<subseteq> set ([(x,v)]@H)" by auto
  show ?thesis unfolding implicit_transfer_avail_def
    using xD implicit_weaken_eq[OF implicit_transfer_eq[OF tr] h incl permits_self] by auto
qed

lemma implicit_replaced_rho_binder:
  assumes gs: "good_subst f g_Var_f N" and x: "x |\<notin>| N"
    and rho: "RhoCheck r x (open_tm_wrt_tm a (a_Var_f x))"
  shows "RhoCheck r x (open_tm_wrt_tm (replace_tm f g_Var_f a) (a_Var_f x))"
  using implicit_replace_rho[OF gs x rho]
  by (simp only: good_open_tm_tm[OF gs] replace_tm.simps good_fresh_tm[OF gs x])



lemma implicit_replace:
  assumes gs: "good_subst f g_Var_f N"
  shows
   "(PropWff Gp p \<longrightarrow>
       (\<forall>H. implicit_transfer f Gp H \<longrightarrow> PropWff H (replace_constraint f g_Var_f p))) \<and>
    (Typing Gt a A \<longrightarrow>
       (\<forall>H. implicit_transfer f Gt H \<longrightarrow> Typing H (replace_tm f g_Var_f a) (replace_tm f g_Var_f A))) \<and>
    (Iso Gi Di pi qi \<longrightarrow>
       (\<forall>H E. implicit_transfer f Gi H \<longrightarrow> implicit_transfer_avail f Gi H Di E \<longrightarrow>
         Iso H E (replace_constraint f g_Var_f pi) (replace_constraint f g_Var_f qi))) \<and>
    (DefEq Ge De ae be Ae \<longrightarrow>
       (\<forall>H E. implicit_transfer f Ge H \<longrightarrow> implicit_transfer_avail f Ge H De E \<longrightarrow>
         DefEq H E (replace_tm f g_Var_f ae) (replace_tm f g_Var_f be) (replace_tm f g_Var_f Ae))) \<and>
    (Ctx Gc \<longrightarrow> True)"
proof (rule PropWff_Typing_Iso_DefEq_Ctx.induct, goal_cases E_Wff E_Star E_Var E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta E_PiCong E_AbsCong E_AppCong E_IAppCong E_PiFst E_PiSnd E_CPiCong E_CAbsCong E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd E_Empty E_ConsTm E_ConsCo)
  case E_Wff
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_Wff )
next
  case E_Star
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_Star implicit_transfer_ctx)
next
  case E_Var
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_Var implicit_transfer_tm)
next
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "implicit_transfer f G H"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N"
    have k: "Typing H (replace_tm f g_Var_f A) a_Star" using E_Pi tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" by auto
      have i: "implicit_transfer f ([(x,Tm A)]@G) ([(x,Tm (replace_tm f g_Var_f A))]@H)"
        by (rule implicit_transfer_binder_tm[OF gs tr k h n])
      note ih = E_Pi(1)[rule_format, OF l, THEN conjunct2]
      have "Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (replace_tm f g_Var_f (open_tm_wrt_tm B (a_Var_f x))) (replace_tm f g_Var_f a_Star)" using ih i by blast
      then show "Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x)) a_Star" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    from step_E_Pi[OF under k] show "Typing H (replace_tm f g_Var_f (a_Pi rho A B)) (replace_tm f g_Var_f a_Star)"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "implicit_transfer f G H"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N"
    have k: "Typing H (replace_tm f g_Var_f A) a_Star" using E_Abs tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (open_tm_wrt_tm (replace_tm f g_Var_f a) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" by auto
      have i: "implicit_transfer f ([(x,Tm A)]@G) ([(x,Tm (replace_tm f g_Var_f A))]@H)"
        by (rule implicit_transfer_binder_tm[OF gs tr k h n])
      note ih = E_Abs(1)[rule_format, OF l, THEN conjunct2]
      have "Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (replace_tm f g_Var_f (open_tm_wrt_tm a (a_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_tm B (a_Var_f x)))" using ih i by blast
      then show "Typing ([(x,Tm (replace_tm f g_Var_f A))]@H) (open_tm_wrt_tm (replace_tm f g_Var_f a) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x))" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    have rhoa: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (replace_tm f g_Var_f a) (a_Var_f x))"
      using E_Abs(4) by (auto intro: implicit_replaced_rho_binder[OF gs])
    from step_E_Abs[OF under k rhoa] show "Typing H (replace_tm f g_Var_f (a_UAbs rho a)) (replace_tm f g_Var_f (a_Pi rho A B))"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case E_App
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_App )
next
  case E_IApp
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_IApp )
next
  case E_Conv
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_Conv implicit_transfer_full)
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "implicit_transfer f G H"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N"
    have k: "PropWff H (replace_constraint f g_Var_f phi)" using E_CPi tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" by auto
      have i: "implicit_transfer f ([(x,Co phi)]@G) ([(x,Co (replace_constraint f g_Var_f phi))]@H)"
        by (rule implicit_transfer_binder_co[OF tr k h])
      note ih = E_CPi(1)[rule_format, OF l, THEN conjunct2]
      have "Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (replace_tm f g_Var_f (open_tm_wrt_co B (g_Var_f x))) (replace_tm f g_Var_f a_Star)" using ih i by blast
      then show "Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x)) a_Star" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    from step_E_CPi[OF under k] show "Typing H (replace_tm f g_Var_f (a_CPi phi B)) (replace_tm f g_Var_f a_Star)"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume tr: "implicit_transfer f G H"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N"
    have k: "PropWff H (replace_constraint f g_Var_f phi)" using E_CAbs tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (open_tm_wrt_co (replace_tm f g_Var_f a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" by auto
      have i: "implicit_transfer f ([(x,Co phi)]@G) ([(x,Co (replace_constraint f g_Var_f phi))]@H)"
        by (rule implicit_transfer_binder_co[OF tr k h])
      note ih = E_CAbs(1)[rule_format, OF l, THEN conjunct2]
      have "Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (replace_tm f g_Var_f (open_tm_wrt_co a (g_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_co B (g_Var_f x)))" using ih i by blast
      then show "Typing ([(x,Co (replace_constraint f g_Var_f phi))]@H) (open_tm_wrt_co (replace_tm f g_Var_f a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x))" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    from step_E_CAbs[OF under k] show "Typing H (replace_tm f g_Var_f (a_UCAbs a)) (replace_tm f g_Var_f (a_CPi phi B))"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case E_CApp
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_CApp implicit_transfer_full)
next
  case (E_Fam G F a A)
  have fixed_type: "A = FixTy" using E_Fam(3)
    by (auto simp: toplevel_def erase_sig_def an_toplevel_def FixTy_def)
  show ?case using E_Fam fixed_type
    by (simp only: replace_tm.simps replace_fixty; meson step_E_Fam implicit_transfer_ctx)
next
  case E_PropCong
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_PropCong )
next
  case E_IsoConv
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_IsoConv )
next
  case E_CPiFst
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_CPiFst )
next
  case E_Assn
  then show ?case by (auto intro: implicit_transfer_eq)
next
  case (E_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H"
    have "Typing H (replace_tm f g_Var_f a) (replace_tm f g_Var_f A)"
      using E_Refl(2) tr by blast
    then show "DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f a) (replace_tm f g_Var_f A)"
      by (rule step_E_Refl)
  qed
next
  case (E_Sym G D b a A)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    have e2: "DefEq H E (replace_tm f g_Var_f b) (replace_tm f g_Var_f a) (replace_tm f g_Var_f A)" using E_Sym(2) tr avail by blast
    show "DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)" by (rule step_E_Sym[OF e2])
  qed
next
  case (E_Trans G D a a1 A b)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    have e2: "DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f a1) (replace_tm f g_Var_f A)" using E_Trans(2) tr avail by blast
    have e4: "DefEq H E (replace_tm f g_Var_f a1) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)" using E_Trans(4) tr avail by blast
    show "DefEq H E (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)" by (rule step_E_Trans[OF e2 e4])
  qed
next
  case (E_Beta G a1 B a2 D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H"
    have lhs: "Typing H (replace_tm f g_Var_f a1) (replace_tm f g_Var_f B)"
      using E_Beta(2) tr by blast
    have rhs: "Typing H (replace_tm f g_Var_f a2) (replace_tm f g_Var_f B)"
      using E_Beta(4) tr by blast
    have red: "Beta (replace_tm f g_Var_f a1) (replace_tm f g_Var_f a2)"
      by (rule subst_beta[OF gs E_Beta(5)])
    show "DefEq H E (replace_tm f g_Var_f a1) (replace_tm f g_Var_f a2) (replace_tm f g_Var_f B)"
      by (rule step_E_Beta[OF lhs rhs red])
  qed
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have k: "Typing H (replace_tm f g_Var_f A1) a_Star" using E_PiCong tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (open_tm_wrt_tm (replace_tm f g_Var_f B1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B2) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" and d: "x |\<notin>| D" by auto
      have i: "implicit_transfer f ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f g_Var_f A1))]@H)"
        by (rule implicit_transfer_binder_tm[OF gs tr k h n])
      have da: "implicit_transfer_avail f ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f g_Var_f A1))]@H) D E"
        by (rule implicit_transfer_avail_binder[OF avail implicit_transfer_ctx[OF i] d])
      note ih = E_PiCong(3)[rule_format, OF l, THEN conjunct2]
      have "DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (replace_tm f g_Var_f (open_tm_wrt_tm B1 (a_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_tm B2 (a_Var_f x))) (replace_tm f g_Var_f a_Star)" using ih i da by blast
      then show "DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (open_tm_wrt_tm (replace_tm f g_Var_f B1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B2) (a_Var_f x)) a_Star" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    have domains: "DefEq H E (replace_tm f g_Var_f A1) (replace_tm f g_Var_f A2) a_Star" using E_PiCong(2) tr avail
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have left: "Typing H (a_Pi rho (replace_tm f g_Var_f A1) (replace_tm f g_Var_f B1)) a_Star" using E_PiCong(7) tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have right: "Typing H (a_Pi rho (replace_tm f g_Var_f A2) (replace_tm f g_Var_f B2)) a_Star" using E_PiCong(9) tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    from step_E_PiCong[OF domains under k left right] show "DefEq H E (replace_tm f g_Var_f (a_Pi rho A1 B1)) (replace_tm f g_Var_f (a_Pi rho A2 B2)) (replace_tm f g_Var_f a_Star)"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have k: "Typing H (replace_tm f g_Var_f A1) a_Star" using E_AbsCong tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (open_tm_wrt_tm (replace_tm f g_Var_f b1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f b2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" and d: "x |\<notin>| D" by auto
      have i: "implicit_transfer f ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f g_Var_f A1))]@H)"
        by (rule implicit_transfer_binder_tm[OF gs tr k h n])
      have da: "implicit_transfer_avail f ([(x,Tm A1)]@G) ([(x,Tm (replace_tm f g_Var_f A1))]@H) D E"
        by (rule implicit_transfer_avail_binder[OF avail implicit_transfer_ctx[OF i] d])
      note ih = E_AbsCong(1)[rule_format, OF l, THEN conjunct2]
      have "DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (replace_tm f g_Var_f (open_tm_wrt_tm b1 (a_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_tm b2 (a_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_tm B (a_Var_f x)))" using ih i da by blast
      then show "DefEq ([(x,Tm (replace_tm f g_Var_f A1))]@H) E (open_tm_wrt_tm (replace_tm f g_Var_f b1) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f b2) (a_Var_f x)) (open_tm_wrt_tm (replace_tm f g_Var_f B) (a_Var_f x))" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    have rhob1: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (replace_tm f g_Var_f b1) (a_Var_f x))"
      using E_AbsCong(4) by (auto intro: implicit_replaced_rho_binder[OF gs])
    have rhob2: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (replace_tm f g_Var_f b2) (a_Var_f x))"
      using E_AbsCong(5) by (auto intro: implicit_replaced_rho_binder[OF gs])
    from step_E_AbsCong[OF under k rhob1 rhob2] show "DefEq H E (replace_tm f g_Var_f (a_UAbs rho b1)) (replace_tm f g_Var_f (a_UAbs rho b2)) (replace_tm f g_Var_f (a_Pi rho A1 B))"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case E_AppCong
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_AppCong )
next
  case E_IAppCong
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_IAppCong )
next
  case E_PiFst
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_PiFst )
next
  case E_PiSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_PiSnd )
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have k: "PropWff H (replace_constraint f g_Var_f phi1)" using E_CPiCong tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (open_tm_wrt_co (replace_tm f g_Var_f A) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" and d: "x |\<notin>| D" by auto
      have i: "implicit_transfer f ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f g_Var_f phi1))]@H)"
        by (rule implicit_transfer_binder_co[OF tr k h])
      have da: "implicit_transfer_avail f ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f g_Var_f phi1))]@H) D E"
        by (rule implicit_transfer_avail_binder[OF avail implicit_transfer_ctx[OF i] d])
      note ih = E_CPiCong(3)[rule_format, OF l, THEN conjunct2]
      have "DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (replace_tm f g_Var_f (open_tm_wrt_co A (g_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_co B (g_Var_f x))) (replace_tm f g_Var_f a_Star)" using ih i da by blast
      then show "DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (open_tm_wrt_co (replace_tm f g_Var_f A) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x)) a_Star" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    have domains: "Iso H E (replace_constraint f g_Var_f phi1) (replace_constraint f g_Var_f phi2)" using E_CPiCong(2) tr avail
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have left: "Typing H (a_CPi (replace_constraint f g_Var_f phi1) (replace_tm f g_Var_f A)) a_Star" using E_CPiCong(7) tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have right: "Typing H (a_CPi (replace_constraint f g_Var_f phi2) (replace_tm f g_Var_f B)) a_Star" using E_CPiCong(9) tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    from step_E_CPiCong[OF domains under k left right] show "DefEq H E (replace_tm f g_Var_f (a_CPi phi1 A)) (replace_tm f g_Var_f (a_CPi phi2 B)) (replace_tm f g_Var_f a_Star)"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume tr: "implicit_transfer f G H" and avail: "implicit_transfer_avail f G H D E"
    let ?L = "L |\<union>| ctx_dom H |\<union>| N |\<union>| D"
    have k: "PropWff H (replace_constraint f g_Var_f phi1)" using E_CAbsCong tr
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; blast)
    have under: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (open_tm_wrt_co (replace_tm f g_Var_f a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f b) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume fresh: "x |\<notin>| ?L"
      then have l: "x |\<notin>| L" and h: "x |\<notin>| ctx_dom H" and n: "x |\<notin>| N" and d: "x |\<notin>| D" by auto
      have i: "implicit_transfer f ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f g_Var_f phi1))]@H)"
        by (rule implicit_transfer_binder_co[OF tr k h])
      have da: "implicit_transfer_avail f ([(x,Co phi1)]@G) ([(x,Co (replace_constraint f g_Var_f phi1))]@H) D E"
        by (rule implicit_transfer_avail_binder[OF avail implicit_transfer_ctx[OF i] d])
      note ih = E_CAbsCong(1)[rule_format, OF l, THEN conjunct2]
      have "DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (replace_tm f g_Var_f (open_tm_wrt_co a (g_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_co b (g_Var_f x))) (replace_tm f g_Var_f (open_tm_wrt_co B (g_Var_f x)))" using ih i da by blast
      then show "DefEq ([(x,Co (replace_constraint f g_Var_f phi1))]@H) E (open_tm_wrt_co (replace_tm f g_Var_f a) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f b) (g_Var_f x)) (open_tm_wrt_co (replace_tm f g_Var_f B) (g_Var_f x))" by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs] good_fresh_tm[OF gs n])
    qed
    from step_E_CAbsCong[OF under k] show "DefEq H E (replace_tm f g_Var_f (a_UCAbs a)) (replace_tm f g_Var_f (a_UCAbs b)) (replace_tm f g_Var_f (a_CPi phi1 B))"
      by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs])
  qed
next
  case E_CAppCong
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_CAppCong implicit_transfer_full)
next
  case E_CPiSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_CPiSnd implicit_transfer_full)
next
  case E_Cast
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_Cast )
next
  case E_EqConv
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_EqConv implicit_transfer_full)
next
  case E_IsoSnd
  then show ?case using gs by (simp only: replace_tm.simps replace_constraint.simps replace_co.simps good_open[OF gs]; meson step_E_IsoSnd )
next
  case E_Empty
  show ?case by (rule TrueI)
next
  case E_ConsTm
  show ?case by (rule TrueI)
next
  case E_ConsCo
  show ?case by (rule TrueI)
qed

lemmas implicit_replace_wff = implicit_replace[THEN conjunct1, rule_format]
lemmas implicit_replace_typing = implicit_replace[THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_replace_iso = implicit_replace[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_replace_eq = implicit_replace[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]



lemma binding_unique:
  "distinct (map fst G) \<Longrightarrow> binds x a G \<Longrightarrow> binds x b G \<Longrightarrow> a = b"
  by (induction G) (auto simp: image_iff split: prod.splits)

lemma ann_binding_unique:
  "AnnCtx G \<Longrightarrow> binds x a G \<Longrightarrow> binds x b G \<Longrightarrow> a = b"
  by (meson ctx_unique binding_unique)

lemma opened_ext_tm:
  assumes e: "\<forall>x. x |\<notin>| L \<longrightarrow>
       open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| L |\<union>| names_tm a |\<union>| names_tm b" using fresh_nat by blast
  then have l: "x |\<notin>| L" and a: "x |\<notin>| names_tm a" and b: "x |\<notin>| names_tm b"
    by auto
  have raw: "open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)" using e l by blast
  show ?thesis using arg_cong[OF raw, of "close_tm_tm 0 x"] by (simp add: close_open_tm_tm a b)
qed

lemma opened_ext_co:
  assumes e: "\<forall>x. x |\<notin>| L \<longrightarrow>
       open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x)"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| L |\<union>| names_tm a |\<union>| names_tm b" using fresh_nat by blast
  then have l: "x |\<notin>| L" and a: "x |\<notin>| names_tm a" and b: "x |\<notin>| names_tm b"
    by auto
  have raw: "open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x)" using e l by blast
  show ?thesis using arg_cong[OF raw, of "close_co_tm 0 x"] by (simp add: close_open_co_tm a b)
qed
inductive_cases invert_An_Star: "AnnTyping G (a_Star) T"
inductive_cases invert_An_Var: "AnnTyping G (a_Var_f x) T"
inductive_cases invert_An_Pi: "AnnTyping G (a_Pi r A B) T"
inductive_cases invert_An_Abs: "AnnTyping G (a_Abs r A b) T"
inductive_cases invert_An_App: "AnnTyping G (a_App b r a) T"
inductive_cases invert_An_Conv: "AnnTyping G (a_Conv a g) T"
inductive_cases invert_An_CPi: "AnnTyping G (a_CPi p B) T"
inductive_cases invert_An_CAbs: "AnnTyping G (a_CAbs p b) T"
inductive_cases invert_An_CApp: "AnnTyping G (a_CApp a g) T"
inductive_cases invert_An_Fam: "AnnTyping G (a_Fam F) T"
inductive_cases invert_An_PropCong: "AnnIso G D (g_EqCong g1 A g2) p q"
inductive_cases invert_An_CPiFst: "AnnIso G D (g_CPiFst g) p q"
inductive_cases invert_An_IsoSym: "AnnIso G D (g_Sym g) p q"
inductive_cases invert_An_IsoConv: "AnnIso G D (g_IsoConv p1 p2 g) p q"
inductive_cases invert_An_Assn: "AnnDefEq G D (g_Var_f c) left right"
inductive_cases invert_An_Refl: "AnnDefEq G D (g_Refl a) left right"
inductive_cases invert_An_EraseEq: "AnnDefEq G D (g_Refl2 a b g) left right"
inductive_cases invert_An_Sym: "AnnDefEq G D (g_Sym g) left right"
inductive_cases invert_An_Trans: "AnnDefEq G D (g_Trans g1 g2) left right"
inductive_cases invert_An_Beta: "AnnDefEq G D (g_Beta a b) left right"
inductive_cases invert_An_PiCong: "AnnDefEq G D (g_PiCong r g1 g2) left right"
inductive_cases invert_An_AbsCong: "AnnDefEq G D (g_AbsCong r g1 g2) left right"
inductive_cases invert_An_AppCong: "AnnDefEq G D (g_AppCong g1 r g2) left right"
inductive_cases invert_An_PiFst: "AnnDefEq G D (g_PiFst g) left right"
inductive_cases invert_An_PiSnd: "AnnDefEq G D (g_PiSnd g1 g2) left right"
inductive_cases invert_An_CPiCong: "AnnDefEq G D (g_CPiCong g1 g3) left right"
inductive_cases invert_An_CAbsCong: "AnnDefEq G D (g_CAbsCong g1 g3 g4) left right"
inductive_cases invert_An_CAppCong: "AnnDefEq G D (g_CAppCong g1 g2 g3) left right"
inductive_cases invert_An_CPiSnd: "AnnDefEq G D (g_CPiSnd g1 g2 g3) left right"
inductive_cases invert_An_Cast: "AnnDefEq G D (g_Cast g1 g2) left right"
inductive_cases invert_An_IsoSnd: "AnnDefEq G D (g_IsoSnd g) left right"

lemma annotated_var_binds:
  "AnnTyping G (a_Var_f x) T \<Longrightarrow> binds x (Tm T) G"
  by (erule invert_An_Var) simp

lemma annotated_co_binds:
  "AnnDefEq G D (g_Var_f c) a b \<Longrightarrow> \<exists>A. binds c (Co (Eq a b A)) G"
  by (erule invert_An_Assn) blast

lemma annotated_iso_conv_endpoints:
  "AnnIso G D (g_IsoConv p q g) p' q' \<Longrightarrow> p'=p \<and> q'=q"
  by (erule invert_An_IsoConv) simp

lemma annotated_ax_type:
  "binds F (Ax a A) an_toplevel \<Longrightarrow> A = FixTy"
  by (simp add: an_toplevel_def)

lemma endpoints_An_Refl:
  "AnnDefEq G D (g_Refl a) a' b' \<Longrightarrow> a'=a \<and> b'=a"
  by (erule invert_An_Refl) simp

lemma endpoints_An_EraseEq:
  "AnnDefEq G D (g_Refl2 a b g) a' b' \<Longrightarrow> a'=a \<and> b'=b"
  by (erule invert_An_EraseEq) simp

lemma endpoints_An_Beta:
  "AnnDefEq G D (g_Beta a b) a' b' \<Longrightarrow> a'=a \<and> b'=b"
  by (erule invert_An_Beta) simp

lemma ann_unique:
  "(AnnPropWff Gp p \<longrightarrow> True) \<and>
   (AnnTyping Gt a A \<longrightarrow> (\<forall>A'. AnnTyping Gt a A' \<longrightarrow> A'=A)) \<and>
   (AnnIso Gi Di gi pi qi \<longrightarrow>
      (\<forall>p' q'. AnnIso Gi Di gi p' q' \<longrightarrow> p'=pi \<and> q'=qi)) \<and>
   (AnnDefEq Ge De ge ae be \<longrightarrow>
      (\<forall>a' b'. AnnDefEq Ge De ge a' b' \<longrightarrow> a'=ae \<and> b'=be)) \<and>
   (AnnCtx Gc \<longrightarrow> True) \<and>
   (AnnSig Sg \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct, goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  show ?case by (rule TrueI)
next
  case An_Star
  then show ?case by (metis invert_An_Star)
next
  case An_Var
  then show ?case by (metis annotated_var_binds ann_binding_unique f_sort.inject)
next
  case An_Pi
  then show ?case by (metis invert_An_Pi)
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix T
    assume typed: "AnnTyping G (a_Abs rho A a) T"
    then obtain L' B' where type: "T = a_Pi rho A B'"
      and H': "\<forall>x. x |\<notin>| L' \<longrightarrow>
          AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
      by (cases rule: invert_An_Abs) auto
    have "B' = B"
    proof (rule opened_ext_tm[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      from H' x' have "AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))" by blast
      then show "(open_tm_wrt_tm B' (a_Var_f x)) = (open_tm_wrt_tm B (a_Var_f x))"
        using An_Abs(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    with type show "T = a_Pi rho A B" by simp
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix T
    assume t: "AnnTyping G (a_App b rho a) T"
    then obtain A' B' where F: "AnnTyping G b (a_Pi rho A' B')"
       and type: "T = open_tm_wrt_tm B' a"
      by (cases rule: invert_An_App) auto
    from F An_App(2) have "a_Pi rho A' B' = a_Pi rho A B" by blast
    with type show "T = open_tm_wrt_tm B a" by simp
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix T
    assume t: "AnnTyping G (a_Conv a g) T"
    then obtain A' where e: "AnnDefEq G (ctx_dom G) g A' T"
      by (cases rule: invert_An_Conv) auto
    from e An_Conv(4) show "T = B" by blast
  qed
next
  case An_CPi
  then show ?case by (metis invert_An_CPi)
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix T
    assume typed: "AnnTyping G (a_CAbs phi a) T"
    then obtain L' B' where type: "T = a_CPi phi B'"
      and H': "\<forall>x. x |\<notin>| L' \<longrightarrow>
          AnnTyping ([(x,Co phi)]@G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B' (g_Var_f x))"
      by (cases rule: invert_An_CAbs) auto
    have "B' = B"
    proof (rule opened_ext_co[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      from H' x' have "AnnTyping ([(x,Co phi)]@G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B' (g_Var_f x))" by blast
      then show "(open_tm_wrt_co B' (g_Var_f x)) = (open_tm_wrt_co B (g_Var_f x))"
        using An_CAbs(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    with type show "T = a_CPi phi B" by simp
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix T
    assume t: "AnnTyping G (a_CApp a1 g) T"
    then obtain p B' where F: "AnnTyping G a1 (a_CPi p B')" and type: "T = open_tm_wrt_co B' g"
      by (cases rule: invert_An_CApp) auto
    from F An_CApp(2) have "a_CPi p B' = a_CPi (Eq a b A1) B" by blast
    with type show "T = open_tm_wrt_co B g" by simp
  qed
next
  case An_Fam
  then show ?case by (metis invert_An_Fam annotated_ax_type)
next
  case An_PropCong
  then show ?case by (metis invert_An_PropCong tm.inject f_constraint.inject)
next
  case An_CPiFst
  then show ?case by (metis invert_An_CPiFst tm.inject f_constraint.inject)
next
  case An_IsoSym
  then show ?case by (metis invert_An_IsoSym)
next
  case An_IsoConv
  show ?case by (intro allI impI annotated_iso_conv_endpoints)
next
  case An_Assn
  then show ?case by (metis annotated_co_binds ann_binding_unique f_sort.inject f_constraint.inject)
next
  case An_Refl
  show ?case by (intro allI impI endpoints_An_Refl)
next
  case An_EraseEq
  show ?case by (intro allI impI endpoints_An_EraseEq)
next
  case An_Sym
  then show ?case by (metis invert_An_Sym)
next
  case An_Trans
  then show ?case by (metis invert_An_Trans)
next
  case An_Beta
  show ?case by (intro allI impI endpoints_An_Beta)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix a' b'
    assume other: "AnnDefEq G D (g_PiCong rho g1 g2) a' b'"
    then obtain A1' A2' B1' B2' B3' L' where
       shapes: "a' = a_Pi rho A1' B1'" "b' = a_Pi rho A2' B3'"
       and dom: "AnnDefEq G D g1 A1' A2'"
       and proof': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            AnnDefEq ([(x,Tm A1')]@G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1' (a_Var_f x)) (open_tm_wrt_tm B2' (a_Var_f x))"
       and tr': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            (open_tm_wrt_tm B3' (a_Var_f x)) = (open_tm_wrt_tm B2' (a_Conv (a_Var_f x) (g_Sym g1)))"
       by (cases rule: invert_An_PiCong) auto
    have doms: "A1' = A1" "A2' = A2" using An_PiCong(2) dom by blast+
    have opened: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          (open_tm_wrt_tm B1' (a_Var_f x)) = (open_tm_wrt_tm B1 (a_Var_f x)) \<and> (open_tm_wrt_tm B2' (a_Var_f x)) = (open_tm_wrt_tm B2 (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      have "AnnDefEq ([(x,Tm A1)]@G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1' (a_Var_f x)) (open_tm_wrt_tm B2' (a_Var_f x))"
        using proof'[rule_format, OF x'] doms by simp
      then show "(open_tm_wrt_tm B1' (a_Var_f x)) = (open_tm_wrt_tm B1 (a_Var_f x)) \<and> (open_tm_wrt_tm B2' (a_Var_f x)) = (open_tm_wrt_tm B2 (a_Var_f x))"
        using An_PiCong(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    have b1: "B1' = B1" and b2: "B2' = B2"
      by (rule opened_ext_tm[where L="L |\<union>| L'"]; use opened in blast)+
    have b3: "B3' = B3"
    proof (rule opened_ext_tm[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      show "(open_tm_wrt_tm B3' (a_Var_f x)) = (open_tm_wrt_tm B3 (a_Var_f x))"
        using tr'[rule_format, OF x'] An_PiCong(4)[rule_format, OF x] b2 by simp
    qed
    show "a' = a_Pi rho A1 B1 \<and> b' = a_Pi rho A2 B3"
      using shapes doms b1 b3 by blast
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix a' b'
    assume other: "AnnDefEq G D (g_AbsCong rho g1 g2) a' b'"
    then obtain A1' A2' b1' b2' b3' L' where
       shapes: "a' = a_Abs rho A1' b1'" "b' = a_Abs rho A2' b3'"
       and dom: "AnnDefEq G D g1 A1' A2'"
       and proof': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            AnnDefEq ([(x,Tm A1')]@G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1' (a_Var_f x)) (open_tm_wrt_tm b2' (a_Var_f x))"
       and tr': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            (open_tm_wrt_tm b3' (a_Var_f x)) = (open_tm_wrt_tm b2' (a_Conv (a_Var_f x) (g_Sym g1)))"
       by (cases rule: invert_An_AbsCong) auto
    have doms: "A1' = A1" "A2' = A2" using An_AbsCong(2) dom by blast+
    have opened: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          (open_tm_wrt_tm b1' (a_Var_f x)) = (open_tm_wrt_tm b1 (a_Var_f x)) \<and> (open_tm_wrt_tm b2' (a_Var_f x)) = (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      have "AnnDefEq ([(x,Tm A1)]@G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1' (a_Var_f x)) (open_tm_wrt_tm b2' (a_Var_f x))"
        using proof'[rule_format, OF x'] doms by simp
      then show "(open_tm_wrt_tm b1' (a_Var_f x)) = (open_tm_wrt_tm b1 (a_Var_f x)) \<and> (open_tm_wrt_tm b2' (a_Var_f x)) = (open_tm_wrt_tm b2 (a_Var_f x))"
        using An_AbsCong(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    have b1: "b1' = b1" and b2: "b2' = b2"
      by (rule opened_ext_tm[where L="L |\<union>| L'"]; use opened in blast)+
    have b3: "b3' = b3"
    proof (rule opened_ext_tm[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      show "(open_tm_wrt_tm b3' (a_Var_f x)) = (open_tm_wrt_tm b3 (a_Var_f x))"
        using tr'[rule_format, OF x'] An_AbsCong(4)[rule_format, OF x] b2 by simp
    qed
    show "a' = a_Abs rho A1 b1 \<and> b' = a_Abs rho A2 b3"
      using shapes doms b1 b3 by blast
  qed
next
  case An_AppCong
  then show ?case by (metis invert_An_AppCong)
next
  case An_PiFst
  then show ?case by (metis invert_An_PiFst tm.inject f_constraint.inject)
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix lhs rhs
    assume other: "AnnDefEq G D (g_PiSnd g1 g2) lhs rhs"
    then obtain r U1 C1 U2 C2 u1 u2 where e1: "AnnDefEq G D g1 (a_Pi r U1 C1) (a_Pi r U2 C2)"
      and e2: "AnnDefEq G D g2 u1 u2"
      and shapes: "lhs = open_tm_wrt_tm C1 u1" "rhs = open_tm_wrt_tm C2 u2"
      by (cases rule: invert_An_PiSnd) blast
    from e1 An_PiSnd(2) have "a_Pi r U1 C1 = a_Pi rho A1 B1" "a_Pi r U2 C2 = a_Pi rho A2 B2" by blast+
    then have cod: "C1=B1" "C2=B2" by simp_all
    have args: "u1=a1" "u2=a2" using e2 An_PiSnd(4) by blast+
    show "lhs = open_tm_wrt_tm B1 a1 \<and> rhs = open_tm_wrt_tm B2 a2" using shapes cod args by simp
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix a' b'
    assume other: "AnnDefEq G D (g_CPiCong g1 g3) a' b'"
    then obtain phi1' phi2' B1' B2' B3' L' where
       shapes: "a' = a_CPi phi1' B1'" "b' = a_CPi phi2' B3'"
       and dom: "AnnIso G D g1 phi1' phi2'"
       and proof': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            AnnDefEq ([(x,Co phi1')]@G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1' (g_Var_f x)) (open_tm_wrt_co B2' (g_Var_f x))"
       and tr': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            (open_tm_wrt_co B3' (g_Var_f x)) = (open_tm_wrt_co B2' (g_Cast (g_Var_f x) (g_Sym g1)))"
       by (cases rule: invert_An_CPiCong) auto
    have doms: "phi1' = phi1" "phi2' = phi2" using An_CPiCong(2) dom by blast+
    have opened: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          (open_tm_wrt_co B1' (g_Var_f x)) = (open_tm_wrt_co B1 (g_Var_f x)) \<and> (open_tm_wrt_co B2' (g_Var_f x)) = (open_tm_wrt_co B2 (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      have "AnnDefEq ([(x,Co phi1)]@G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1' (g_Var_f x)) (open_tm_wrt_co B2' (g_Var_f x))"
        using proof'[rule_format, OF x'] doms by simp
      then show "(open_tm_wrt_co B1' (g_Var_f x)) = (open_tm_wrt_co B1 (g_Var_f x)) \<and> (open_tm_wrt_co B2' (g_Var_f x)) = (open_tm_wrt_co B2 (g_Var_f x))"
        using An_CPiCong(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    have b1: "B1' = B1" and b2: "B2' = B2"
      by (rule opened_ext_co[where L="L |\<union>| L'"]; use opened in blast)+
    have b3: "B3' = B3"
    proof (rule opened_ext_co[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      show "(open_tm_wrt_co B3' (g_Var_f x)) = (open_tm_wrt_co B3 (g_Var_f x))"
        using tr'[rule_format, OF x'] An_CPiCong(4)[rule_format, OF x] b2 by simp
    qed
    show "a' = a_CPi phi1 B1 \<and> b' = a_CPi phi2 B3"
      using shapes doms b1 b3 by blast
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix a' b'
    assume other: "AnnDefEq G D (g_CAbsCong g1 g3 g4) a' b'"
    then obtain phi1' phi2' a1' a2' a3' L' where
       shapes: "a' = a_CAbs phi1' a1'" "b' = a_CAbs phi2' a3'"
       and dom: "AnnIso G D g1 phi1' phi2'"
       and proof': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            AnnDefEq ([(x,Co phi1')]@G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))"
       and tr': "\<forall>x. x |\<notin>| L' \<longrightarrow>
            (open_tm_wrt_co a3' (g_Var_f x)) = (open_tm_wrt_co a2' (g_Cast (g_Var_f x) (g_Sym g1)))"
       by (cases rule: invert_An_CAbsCong) auto
    have doms: "phi1' = phi1" "phi2' = phi2" using An_CAbsCong(2) dom by blast+
    have opened: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          (open_tm_wrt_co a1' (g_Var_f x)) = (open_tm_wrt_co a1 (g_Var_f x)) \<and> (open_tm_wrt_co a2' (g_Var_f x)) = (open_tm_wrt_co a2 (g_Var_f x))"
    proof (intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      have "AnnDefEq ([(x,Co phi1)]@G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))"
        using proof'[rule_format, OF x'] doms by simp
      then show "(open_tm_wrt_co a1' (g_Var_f x)) = (open_tm_wrt_co a1 (g_Var_f x)) \<and> (open_tm_wrt_co a2' (g_Var_f x)) = (open_tm_wrt_co a2 (g_Var_f x))"
        using An_CAbsCong(3)[rule_format, OF x, THEN conjunct2] by blast
    qed
    have b1: "a1' = a1" and b2: "a2' = a2"
      by (rule opened_ext_co[where L="L |\<union>| L'"]; use opened in blast)+
    have b3: "a3' = a3"
    proof (rule opened_ext_co[where L="L |\<union>| L'"], intro allI impI)
      fix x
      assume "x |\<notin>| L |\<union>| L'"
      then have x: "x |\<notin>| L" and x': "x |\<notin>| L'" by auto
      show "(open_tm_wrt_co a3' (g_Var_f x)) = (open_tm_wrt_co a3 (g_Var_f x))"
        using tr'[rule_format, OF x'] An_CAbsCong(4)[rule_format, OF x] b2 by simp
    qed
    show "a' = a_CAbs phi1 a1 \<and> b' = a_CAbs phi2 a3"
      using shapes doms b1 b3 by blast
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix lhs rhs
    assume other: "AnnDefEq G D (g_CAppCong g1 g2 g3) lhs rhs"
    then obtain a b where e: "AnnDefEq G D g1 a b"
      and shapes: "lhs = a_CApp a g2" "rhs = a_CApp b g3"
      by (cases rule: invert_An_CAppCong) blast
    have "a=a1" and "b=b1" using e An_CAppCong(2) by blast+
    then show "lhs=a_CApp a1 g2 \<and> rhs=a_CApp b1 g3" using shapes by simp
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix lhs rhs
    assume other: "AnnDefEq G D (g_CPiSnd g1 g2 g3) lhs rhs"
    then obtain p q C1 C2 where e: "AnnDefEq G D g1 (a_CPi p C1) (a_CPi q C2)"
      and shapes: "lhs = open_tm_wrt_co C1 g2" "rhs = open_tm_wrt_co C2 g3"
      by (cases rule: invert_An_CPiSnd) blast
    from e An_CPiSnd(2) have "a_CPi p C1 = a_CPi (Eq a a' A) B1" "a_CPi q C2 = a_CPi (Eq b b' B) B2" by blast+
    then show "lhs = open_tm_wrt_co B1 g2 \<and> rhs = open_tm_wrt_co B2 g3" using shapes by simp
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix lhs rhs
    assume other: "AnnDefEq G D (g_Cast g1 g2) lhs rhs"
    then obtain p C where i: "AnnIso G D g2 p (Eq lhs rhs C)"
      by (cases rule: invert_An_Cast) blast
    have "Eq lhs rhs C = Eq b b' B" using i An_Cast(4) by blast
    then show "lhs = b \<and> rhs = b'" by simp
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix C U
    assume other: "AnnDefEq G D (g_IsoSnd g) C U"
    then obtain c c' u u' where i: "AnnIso G D g (Eq c c' C) (Eq u u' U)"
      by (cases rule: invert_An_IsoSnd) blast
    have "Eq c c' C = Eq a a' A" and "Eq u u' U = Eq b b' B" using i An_IsoSnd(2) by blast+
    then show "C = A \<and> U = B" by simp
  qed
next
  case An_Empty
  show ?case by (rule TrueI)
next
  case An_ConsTm
  show ?case by (rule TrueI)
next
  case An_ConsCo
  show ?case by (rule TrueI)
next
  case An_Sig_Empty
  show ?case by (rule TrueI)
next
  case An_Sig_ConsAx
  show ?case by (rule TrueI)
qed

lemmas ann_typing_unique = ann_unique[THEN conjunct2, THEN conjunct1, rule_format]
lemmas ann_iso_unique = ann_unique[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas ann_defeq_unique = ann_unique[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]


lemma fixed_from_open_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
        erase_tm (open_tm_wrt_tm a (a_Var_f x)) = open_tm_wrt_tm a (a_Var_f x)"
  shows "erase_tm a = a"
  using assms by (intro opened_ext_tm[where L=L]) (simp only: erase_open_tm erase_tm.simps)

lemma fixed_from_open_co:
  assumes e: "\<forall>x. x |\<notin>| L \<longrightarrow>
        erase_tm (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co a (g_Var_f x)"
  shows "erase_tm a = a"
proof (rule opened_ext_co[where L=L], intro allI impI)
  fix x
  assume x: "x |\<notin>| L"
  have eq: "erase_tm (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co a (g_Var_f x)"
    using e x by blast
  have eq': "erase_tm a = open_tm_wrt_co a (g_Var_f x)" using eq by (simp only: erase_co_open_tm)
  have left: "open_tm_wrt_co (erase_tm a) (g_Var_f x) = erase_tm a" by (rule co_open_erase_tm)
  show "open_tm_wrt_co (erase_tm a) (g_Var_f x) = open_tm_wrt_co a (g_Var_f x)"
    by (rule trans[OF left eq'])
qed

lemma erase_fixed_co_open:
  "erase_tm a = a \<Longrightarrow> open_tm_wrt_co_rec j g a = a"
  by (metis co_open_erase_tm)

lemma erase_ctx_fixed_bind:
  "erase_context G = G \<Longrightarrow> binds x t G \<Longrightarrow> erase_sort t = t"
  by (induction G) (auto split: prod.splits)

lemma implicit_fixed:
  "(PropWff Gp p \<longrightarrow> erase_constraint p = p) \<and>
   (Typing Gt a A \<longrightarrow> erase_tm a = a \<and> erase_tm A = A) \<and>
   (Iso Gi Di pi qi \<longrightarrow> erase_constraint pi = pi \<and> erase_constraint qi = qi) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow> erase_tm ae = ae \<and> erase_tm be = be \<and> erase_tm Ae = Ae) \<and>
   (Ctx Gc \<longrightarrow> erase_context Gc = Gc)"
proof (rule PropWff_Typing_Iso_DefEq_Ctx.induct, goal_cases E_Wff E_Star E_Var E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta E_PiCong E_AbsCong E_AppCong E_IAppCong E_PiFst E_PiSnd E_CPiCong E_CAbsCong E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd E_Empty E_ConsTm E_ConsCo)
  case E_Wff
  then show ?case by (auto)
next
  case E_Star
  then show ?case by (auto)
next
  case E_Var
  then show ?case by (auto dest: erase_ctx_fixed_bind)
next
  case (E_Pi L A G B rho)
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm B (a_Var_f x)"
      using E_Pi(1) by blast
  qed
  then show ?case using E_Pi fixed_B by simp
next
  case (E_Abs L A G a B rho)
  have fixed_a: "erase_tm a = a"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm a (a_Var_f x)) = open_tm_wrt_tm a (a_Var_f x)"
      using E_Abs(1) by blast
  qed
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm B (a_Var_f x)"
      using E_Abs(1) by blast
  qed
  then show ?case using E_Abs fixed_a fixed_B by simp
next
  case E_App
  then show ?case by (auto simp: erase_open_tm)
next
  case E_IApp
  then show ?case by (auto simp: erase_open_tm)
next
  case E_Conv
  then show ?case by (auto)
next
  case (E_CPi L phi G B)
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co B (g_Var_f x)) = open_tm_wrt_co B (g_Var_f x)"
      using E_CPi(1) by blast
  qed
  then show ?case using E_CPi fixed_B by simp
next
  case (E_CAbs L phi G a B)
  have fixed_a: "erase_tm a = a"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co a (g_Var_f x)"
      using E_CAbs(1) by blast
  qed
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co B (g_Var_f x)) = open_tm_wrt_co B (g_Var_f x)"
      using E_CAbs(1) by blast
  qed
  then show ?case using E_CAbs fixed_a fixed_B by simp
next
  case E_CApp
  then show ?case by (auto simp: erase_co_open_tm erase_fixed_co_open)
next
  case E_Fam
  then show ?case by (auto simp: toplevel_def erase_sig_def an_toplevel_def FixTy_def)
next
  case E_PropCong
  then show ?case by (auto)
next
  case E_IsoConv
  then show ?case by (auto)
next
  case E_CPiFst
  then show ?case by (auto)
next
  case E_Assn
  then show ?case by (auto dest: erase_ctx_fixed_bind)
next
  case E_Refl
  then show ?case by (auto)
next
  case E_Sym
  then show ?case by (auto)
next
  case E_Trans
  then show ?case by (auto)
next
  case E_Beta
  then show ?case by (auto)
next
  case E_PiCong
  then show ?case by (auto)
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  have fixed_b1: "erase_tm b1 = b1"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm b1 (a_Var_f x)) = open_tm_wrt_tm b1 (a_Var_f x)"
      using E_AbsCong(1) by blast
  qed
  have fixed_b2: "erase_tm b2 = b2"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm b2 (a_Var_f x)) = open_tm_wrt_tm b2 (a_Var_f x)"
      using E_AbsCong(1) by blast
  qed
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_tm[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm B (a_Var_f x)"
      using E_AbsCong(1) by blast
  qed
  then show ?case using E_AbsCong fixed_b1 fixed_b2 fixed_B by simp
next
  case E_AppCong
  then show ?case by (auto simp: erase_open_tm)
next
  case E_IAppCong
  then show ?case by (auto simp: erase_open_tm)
next
  case E_PiFst
  then show ?case by (auto)
next
  case E_PiSnd
  then show ?case by (auto simp: erase_open_tm)
next
  case E_CPiCong
  then show ?case by (auto)
next
  case (E_CAbsCong L phi1 G D a b B)
  have fixed_a: "erase_tm a = a"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co a (g_Var_f x)"
      using E_CAbsCong(1) by blast
  qed
  have fixed_b: "erase_tm b = b"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co b (g_Var_f x)) = open_tm_wrt_co b (g_Var_f x)"
      using E_CAbsCong(1) by blast
  qed
  have fixed_B: "erase_tm B = B"
  proof (rule fixed_from_open_co[where L=L])
    show "\<forall>x. x |\<notin>| L \<longrightarrow>
      erase_tm (open_tm_wrt_co B (g_Var_f x)) = open_tm_wrt_co B (g_Var_f x)"
      using E_CAbsCong(1) by blast
  qed
  then show ?case using E_CAbsCong fixed_a fixed_b fixed_B by simp
next
  case E_CAppCong
  then show ?case by (auto simp: erase_co_open_tm erase_fixed_co_open)
next
  case E_CPiSnd
  then show ?case by (auto simp: erase_co_open_tm erase_fixed_co_open)
next
  case E_Cast
  then show ?case by (auto)
next
  case E_EqConv
  then show ?case by (auto)
next
  case E_IsoSnd
  then show ?case by (auto)
next
  case E_Empty
  then show ?case by (auto)
next
  case E_ConsTm
  then show ?case by (auto)
next
  case E_ConsCo
  then show ?case by (auto)
qed

lemmas implicit_fixed_wff = implicit_fixed[THEN conjunct1, rule_format]
lemmas implicit_fixed_typing = implicit_fixed[THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_fixed_ctx = implicit_fixed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]


lemma implicit_scope:
  "(PropWff Gp p \<longrightarrow> scoped_constraint 0 0 p) \<and>
   (Typing Gt a A \<longrightarrow> scoped_tm 0 0 a \<and> scoped_tm 0 0 A) \<and>
   (Iso Gi Di pi qi \<longrightarrow> scoped_constraint 0 0 pi \<and> scoped_constraint 0 0 qi) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow> scoped_tm 0 0 ae \<and> scoped_tm 0 0 be \<and> scoped_tm 0 0 Ae) \<and>
   (Ctx Gc \<longrightarrow> (\<forall>s\<in>snd ` set Gc. scoped_sort s))"
proof (rule PropWff_Typing_Iso_DefEq_Ctx.induct, goal_cases E_Wff E_Star E_Var E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta E_PiCong E_AbsCong E_AppCong E_IAppCong E_PiFst E_PiSnd E_CPiCong E_CAbsCong E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd E_Empty E_ConsTm E_ConsCo)
  case E_Wff
  then show ?case by (auto)
next
  case E_Star
  then show ?case by (auto)
next
  case E_Var
  then show ?case by (auto dest: scoped_ctx_binds)
next
  case (E_Pi L A G B rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_Pi(1) x by blast
  then show ?case using E_Pi scope_B by (auto simp: scoped_open_tm_tm)
next
  case (E_Abs L A G a B rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_a: "scoped_tm 0 0 (open_tm_wrt_tm a (a_Var_f x))"
    using E_Abs(1) x by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_Abs(1) x by blast
  then show ?case using E_Abs scope_a scope_B by (auto simp: scoped_open_tm_tm)
next
  case E_App
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case E_IApp
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case E_Conv
  then show ?case by (auto)
next
  case (E_CPi L phi G B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CPi(1) x by blast
  then show ?case using E_CPi scope_B by (auto simp: scoped_open_co_tm)
next
  case (E_CAbs L phi G a B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_a: "scoped_tm 0 0 (open_tm_wrt_co a (g_Var_f x))"
    using E_CAbs(1) x by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CAbs(1) x by blast
  then show ?case using E_CAbs scope_a scope_B by (auto simp: scoped_open_co_tm)
next
  case E_CApp
  then show ?case by (auto simp: scoped_open_co_tm)
next
  case E_Fam
  then show ?case by (auto)
next
  case E_PropCong
  then show ?case by (auto)
next
  case E_IsoConv
  then show ?case by (auto)
next
  case E_CPiFst
  then show ?case by (auto)
next
  case E_Assn
  then show ?case by (auto dest: scoped_ctx_binds)
next
  case E_Refl
  then show ?case by (auto)
next
  case E_Sym
  then show ?case by (auto)
next
  case E_Trans
  then show ?case by (auto)
next
  case E_Beta
  then show ?case by (auto)
next
  case E_PiCong
  then show ?case by (auto)
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_b1: "scoped_tm 0 0 (open_tm_wrt_tm b1 (a_Var_f x))"
    using E_AbsCong(1) x by blast
  have scope_b2: "scoped_tm 0 0 (open_tm_wrt_tm b2 (a_Var_f x))"
    using E_AbsCong(1) x by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_AbsCong(1) x by blast
  then show ?case using E_AbsCong scope_b1 scope_b2 scope_B by (auto simp: scoped_open_tm_tm)
next
  case E_AppCong
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case E_IAppCong
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case E_PiFst
  then show ?case by (auto)
next
  case E_PiSnd
  then show ?case by (auto simp: scoped_open_tm_tm)
next
  case E_CPiCong
  then show ?case by (auto)
next
  case (E_CAbsCong L phi1 G D a b B)
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have scope_a: "scoped_tm 0 0 (open_tm_wrt_co a (g_Var_f x))"
    using E_CAbsCong(1) x by blast
  have scope_b: "scoped_tm 0 0 (open_tm_wrt_co b (g_Var_f x))"
    using E_CAbsCong(1) x by blast
  have scope_B: "scoped_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CAbsCong(1) x by blast
  then show ?case using E_CAbsCong scope_a scope_b scope_B by (auto simp: scoped_open_co_tm)
next
  case E_CAppCong
  then show ?case by (auto simp: scoped_open_co_tm)
next
  case E_CPiSnd
  then show ?case by (auto simp: scoped_open_co_tm)
next
  case E_Cast
  then show ?case by (auto)
next
  case E_EqConv
  then show ?case by (auto)
next
  case E_IsoSnd
  then show ?case by (auto)
next
  case E_Empty
  then show ?case by (auto)
next
  case E_ConsTm
  then show ?case by (auto)
next
  case E_ConsCo
  then show ?case by (auto)
qed

lemmas implicit_typing_scope = implicit_scope[THEN conjunct2, THEN conjunct1, rule_format]



lemmas implicit_typing_ctx = implicit_has_ctx[THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_wff_ctx = implicit_has_ctx[THEN conjunct1, rule_format]

lemma implicit_context_cons:
  assumes "Ctx ((x,s)#G)"
  shows "Ctx G \<and> (case s of Tm A \<Rightarrow> Typing G A a_Star | Co p \<Rightarrow> PropWff G p)"
  using assms by (cases rule: Ctx.cases) auto

lemma implicit_lookup_typing:
  "Ctx G \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> Typing G A a_Star"
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y s where p: "p = (y,s)" by (cases p) blast
  then have h: "Ctx ((y,s)#G)" using Cons.prems by simp
  then have ctx: "Ctx G" and sort: "case s of Tm B \<Rightarrow> Typing G B a_Star | Co q \<Rightarrow> PropWff G q"
    using implicit_context_cons by blast+
  have known: "Typing G A a_Star"
  proof (cases "p = (x,Tm A)")
    case True
    then show ?thesis using p sort by simp
  next
    case False
    then have "binds x (Tm A) G" using Cons.prems(2) by auto
    then show ?thesis by (rule Cons.IH[OF ctx])
  qed
  show ?case by (rule implicit_weaken_typing[OF known Cons.prems(1)]) auto
qed

lemma implicit_lookup_wff:
  "Ctx G \<Longrightarrow> binds x (Co phi) G \<Longrightarrow> PropWff G phi"
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y s where p: "p = (y,s)" by (cases p) blast
  then have h: "Ctx ((y,s)#G)" using Cons.prems by simp
  then have ctx: "Ctx G" and sort: "case s of Tm B \<Rightarrow> Typing G B a_Star | Co q \<Rightarrow> PropWff G q"
    using implicit_context_cons by blast+
  have known: "PropWff G phi"
  proof (cases "p = (x,Co phi)")
    case True
    then show ?thesis using p sort by simp
  next
    case False
    then have "binds x (Co phi) G" using Cons.prems(2) by auto
    then show ?thesis by (rule Cons.IH[OF ctx])
  qed
  show ?case by (rule implicit_weaken_wff[OF known Cons.prems(1)]) auto
qed

lemma implicit_products:
  "(PropWff Gp p \<longrightarrow> True) \<and>
   (Typing Gt a A \<longrightarrow>
     ((\<forall>rho U B. a = a_Pi rho U B \<longrightarrow> Typing Gt U a_Star \<and>
       (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm U)]@Gt) (open_tm_wrt_tm B (a_Var_f x)) a_Star)) \<and>
      (\<forall>p B. a = a_CPi p B \<longrightarrow> PropWff Gt p \<and>
       (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co p)]@Gt) (open_tm_wrt_co B (g_Var_f x)) a_Star)))) \<and>
   (Iso Gi Di pi qi \<longrightarrow> True) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow> True) \<and>
   (Ctx Gc \<longrightarrow> True)"
  by (rule PropWff_Typing_Iso_DefEq_Ctx.induct)
     (auto simp: append_Cons append_Nil)

lemmas implicit_product_info = implicit_products[THEN conjunct2, THEN conjunct1, rule_format]

lemma implicit_pi_info:
  "Typing G (a_Pi r A B) K \<Longrightarrow> Typing G A a_Star \<and>
    (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)"
  by (metis implicit_product_info)

lemma implicit_cpi_info:
  "Typing G (a_CPi p B) K \<Longrightarrow> PropWff G p \<and>
    (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co p)]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star)"
  by (metis implicit_product_info)

lemma implicit_assumption_info:
  "PropWff G (Eq a b A) \<Longrightarrow> Typing G a A \<and> Typing G b A \<and> Typing G A a_Star"
  by (auto elim: PropWff.cases)

lemma implicit_transfer_keeps_context:
  assumes ctx: "Ctx G" and fv: "\<And>x. x |\<in>| context_names G \<Longrightarrow> f x = a_Var_f x"
  shows "implicit_transfer f G G"
proof -
  have tm: "Typing G (f x) (replace_tm f g_Var_f A)" if b: "binds x (Tm A) G" for x A
  proof -
    have sb: "names_tm A |\<subseteq>| context_names G" using context_names_bind(2)[OF b] by simp
    have "replace_tm f g_Var_f A = A"
      by (rule replace_fresh_tm) (auto intro: fv fsubsetD[OF sb])
    then show ?thesis using E_Var[OF ctx b] fv[OF context_names_bind(1)[OF b]] by simp
  qed
  have co: "DefEq G (ctx_dom G) (replace_tm f g_Var_f a) (replace_tm f g_Var_f b) (replace_tm f g_Var_f A)"
    if bind: "binds c (Co (Eq a b A)) G" for c a b A
  proof -
    have "(names_tm a |\<union>| names_tm b |\<union>| names_tm A) |\<subseteq>| context_names G"
      using context_names_bind(2)[OF bind] by simp
    then have sa: "names_tm a |\<subseteq>| context_names G" and sb: "names_tm b |\<subseteq>| context_names G"
      and st: "names_tm A |\<subseteq>| context_names G" by (auto simp: fsubset_iff)
    have "replace_tm f g_Var_f a = a" "replace_tm f g_Var_f b = b" "replace_tm f g_Var_f A = A"
      by (rule replace_fresh_tm; (auto intro: fv fsubsetD[OF sa] fsubsetD[OF sb] fsubsetD[OF st]))+
    then show ?thesis using E_Assn[OF ctx bind binding_in_dom[OF bind]] by simp
  qed
  show ?thesis unfolding implicit_transfer_def using ctx tm co by blast
qed

lemma implicit_inst_pi:
  assumes pi: "Typing G (a_Pi rho A B) K" and arg: "Typing G u A"
  shows "Typing G (open_tm_wrt_tm B u) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using implicit_pi_info[OF pi] by blast
  obtain x where "x |\<notin>| L |\<union>| context_names G |\<union>| names_tm A |\<union>| names_tm B"
    using fresh_nat by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| context_names G"
    and xA: "x |\<notin>| names_tm A" and xB: "x |\<notin>| names_tm B" by auto
  let ?f = "a_Var_f(x:=u)"
  have wu: "scoped_tm 0 0 u" using implicit_typing_scope[OF arg] by blast
  note gs = good_single_tm[OF wu, where x=x]
  have base: "implicit_transfer ?f G G"
    by (rule implicit_transfer_keeps_context[OF implicit_typing_ctx[OF pi]]) (use xG in auto)
  have A: "replace_tm ?f g_Var_f A = A" by (rule replace_fresh_tm) (use xA in auto)
  have head: "Typing G (?f x) (replace_tm ?f g_Var_f A)" using arg A by simp
  have tr: "implicit_transfer ?f ([(x,Tm A)]@G) G"
    using base head unfolding implicit_transfer_def by auto
  have premise: "Typing ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using xL body by blast
  have B: "replace_tm ?f g_Var_f B = B" by (rule replace_fresh_tm) (use xB in auto)
  show ?thesis using implicit_replace_typing[OF gs premise tr]
    by (simp only: good_open_tm_tm[OF gs] replace_tm.simps fun_upd_same B)
qed

lemma implicit_inst_cpi:
  assumes pi: "Typing G (a_CPi (Eq a b A) B) K" and eq: "DefEq G (ctx_dom G) a b A"
  shows "Typing G (open_tm_wrt_co B g_Triv) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Co (Eq a b A))]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using implicit_cpi_info[OF pi] by blast
  obtain x where x: "x |\<notin>| L" using fresh_nat[of L] by blast
  have id: "\<And>t. replace_tm a_Var_f g_Var_f t = t"
    by (rule replace_fresh_tm) simp_all
  have gs: "good_subst a_Var_f g_Var_f {||}" by (auto simp: good_subst_def)
  have base: "implicit_transfer a_Var_f G G"
    by (rule implicit_transfer_keeps_context[OF implicit_typing_ctx[OF pi]]) simp
  have tr: "implicit_transfer a_Var_f ([(x,Co (Eq a b A))]@G) G"
    using base eq unfolding implicit_transfer_def by (auto simp: id)
  have premise: "Typing ([(x,Co (Eq a b A))]@G) (open_tm_wrt_co B (g_Var_f x)) a_Star" using x body by blast
  have fixed: "erase_tm B = B" using implicit_fixed_typing[OF pi] by simp
  show ?thesis using implicit_replace_typing[OF gs premise tr]
    by (simp add: id erase_fixed_co_open[OF fixed])
qed

lemma implicit_typing_regular:
  "(PropWff Gp p \<longrightarrow> True) \<and>
   (Typing Gt a A \<longrightarrow> Typing Gt A a_Star) \<and>
   (Iso Gi Di pi qi \<longrightarrow> PropWff Gi pi \<and> PropWff Gi qi) \<and>
   (DefEq Ge De ae be Ae \<longrightarrow> Typing Ge ae Ae \<and> Typing Ge be Ae \<and> Typing Ge Ae a_Star) \<and>
   (Ctx Gc \<longrightarrow> True)"
proof (rule PropWff_Typing_Iso_DefEq_Ctx.induct, goal_cases E_Wff E_Star E_Var E_Pi E_Abs E_App E_IApp E_Conv E_CPi E_CAbs E_CApp E_Fam E_PropCong E_IsoConv E_CPiFst E_Assn E_Refl E_Sym E_Trans E_Beta E_PiCong E_AbsCong E_AppCong E_IAppCong E_PiFst E_PiSnd E_CPiCong E_CAbsCong E_CAppCong E_CPiSnd E_Cast E_EqConv E_IsoSnd E_Empty E_ConsTm E_ConsCo)
  case E_Wff
  then show ?case by (simp)
next
  case E_Star
  then show ?case by (meson step_E_Star)
next
  case E_Var
  then show ?case by (meson implicit_lookup_typing)
next
  case E_Pi
  then show ?case by (meson implicit_typing_ctx step_E_Star)
next
  case E_Abs
  then show ?case by (meson step_E_Pi)
next
  case E_App
  then show ?case by (meson implicit_inst_pi)
next
  case E_IApp
  then show ?case by (meson implicit_inst_pi)
next
  case E_Conv
  then show ?case by (blast)
next
  case E_CPi
  then show ?case by (meson implicit_wff_ctx step_E_Star)
next
  case E_CAbs
  then show ?case by (meson step_E_CPi)
next
  case E_CApp
  then show ?case by (meson implicit_inst_cpi)
next
  case (E_Fam G F a A)
  show ?case by (rule implicit_weaken_typing[OF E_Fam(4) E_Fam(1)]) simp
next
  case E_PropCong
  then show ?case by (meson step_E_Wff)
next
  case E_IsoConv
  then show ?case by (blast)
next
  case E_CPiFst
  then show ?case by (meson implicit_cpi_info)
next
  case E_Assn
  then show ?case by (meson implicit_lookup_wff implicit_assumption_info)
next
  case E_Refl
  then show ?case by (blast)
next
  case E_Sym
  then show ?case by (blast)
next
  case E_Trans
  then show ?case by (blast)
next
  case E_Beta
  then show ?case by (blast)
next
  case E_PiCong
  then show ?case by (meson implicit_typing_ctx step_E_Star)
next
  case E_AbsCong
  then show ?case by (meson step_E_Abs step_E_Pi)
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  have lhs: "Typing G (a_App a1 Rel a2) (open_tm_wrt_tm B a2)"
    using E_AppCong by (meson step_E_App)
  have rhs: "Typing G (a_App b1 Rel b2) (open_tm_wrt_tm B b2)"
    using E_AppCong by (meson step_E_App)
  have pi: "Typing G (a_Pi Rel A B) a_Star" using E_AppCong by blast
  have kind: "Typing G (open_tm_wrt_tm B a2) a_Star"
    using pi E_AppCong by (meson implicit_inst_pi)
  have eq_pi: "DefEq G D (a_Pi Rel A B) (a_Pi Rel A B) a_Star"
    by (rule E_Refl[OF pi])
  have eq_arg: "DefEq G D b2 a2 A"
    using E_AppCong by (meson step_E_Sym)
  have types: "DefEq G (ctx_dom G) (open_tm_wrt_tm B b2) (open_tm_wrt_tm B a2) a_Star"
    by (rule implicit_eq_full[OF E_PiSnd[OF eq_pi eq_arg]])
  have "Typing G (a_App b1 Rel b2) (open_tm_wrt_tm B a2)"
    by (rule E_Conv[OF rhs types kind])
  then show ?case using lhs kind by blast
next
  case E_IAppCong
  then show ?case by (meson step_E_IApp implicit_inst_pi)
next
  case E_PiFst
  then show ?case by (meson implicit_pi_info implicit_typing_ctx step_E_Star)
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  have left: "Typing G (a_Pi rho A1 B1) a_Star" and right: "Typing G (a_Pi rho A2 B2) a_Star"
    using E_PiSnd(2) by blast+
  have dom: "Typing G A2 a_Star" using implicit_pi_info[OF right] by blast
  have a: "Typing G a1 A1" and b: "Typing G a2 A1" using E_PiSnd(4) by blast+
  have eq: "DefEq G (ctx_dom G) A1 A2 a_Star" by (rule implicit_eq_full[OF E_PiFst[OF E_PiSnd(1)]])
  have new: "Typing G a2 A2" by (rule E_Conv[OF b eq dom])
  have k1: "Typing G (open_tm_wrt_tm B1 a1) a_Star" by (rule implicit_inst_pi[OF left a])
  have k2: "Typing G (open_tm_wrt_tm B2 a2) a_Star" by (rule implicit_inst_pi[OF right new])
  show ?case using k1 k2 implicit_typing_ctx[OF left] by (meson step_E_Star)
next
  case E_CPiCong
  then show ?case by (meson implicit_typing_ctx step_E_Star)
next
  case E_CAbsCong
  then show ?case by (meson step_E_CAbs step_E_CPi)
next
  case E_CAppCong
  then show ?case by (meson step_E_CApp implicit_inst_cpi)
next
  case E_CPiSnd
  then show ?case by (meson implicit_inst_cpi implicit_typing_ctx step_E_Star)
next
  case E_Cast
  then show ?case by (meson implicit_assumption_info)
next
  case E_EqConv
  then show ?case by (meson step_E_Conv)
next
  case E_IsoSnd
  then show ?case by (meson implicit_assumption_info implicit_wff_ctx step_E_Star)
next
  case E_Empty
  then show ?case by (simp)
next
  case E_ConsTm
  then show ?case by (simp)
next
  case E_ConsCo
  then show ?case by (simp)
qed

lemmas implicit_type_kind = implicit_typing_regular[THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_iso_kinds = implicit_typing_regular[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas implicit_eq_kinds = implicit_typing_regular[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]



lemma types_with_equal_erasure:
  assumes a: "AnnTyping G A a_Star" and b: "AnnTyping G B a_Star" and eq: "erase_tm A = erase_tm B"
  shows "AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B"
proof -
  have star: "AnnTyping G a_Star a_Star" by (rule An_Star[OF ann_typing_ctx[OF a]])
  show ?thesis by (rule An_EraseEq[OF a b eq An_Refl[OF star]])
qed

lemma annotation_align_type:
  assumes t: "AnnTyping G a A" and ty: "AnnTyping G B a_Star" and eq: "erase_tm A = erase_tm B"
  shows "AnnTyping G (a_Conv a (g_Refl2 A B (g_Refl a_Star))) B"
  by (rule An_Conv[OF t types_with_equal_erasure[OF ann_type_kind[OF t] ty eq] ty])

lemma annotation_coherence:
  assumes a: "AnnTyping G a A" and b: "AnnTyping G b B"
    and t: "erase_tm a = erase_tm b" and s: "erase_tm A = erase_tm B"
  shows "AnnDefEq G D (g_Refl2 a b (g_Refl2 A B (g_Refl a_Star))) a b"
  by (rule An_EraseEq[OF a b t types_with_equal_erasure[OF ann_type_kind[OF a] ann_type_kind[OF b] s]])

lemma annotation_align_eq:
  assumes e: "AnnDefEq G D g a b"
    and a: "AnnTyping G a A" and b: "AnnTyping G b A"
    and a': "AnnTyping G a' B" and b': "AnnTyping G b' B"
    and ea: "erase_tm a' = erase_tm a" and eb: "erase_tm b = erase_tm b'"
    and et: "erase_tm B = erase_tm A"
  shows "\<exists>g'. AnnDefEq G D g' a' b'"
proof -
  have first: "AnnDefEq G D (g_Refl2 a' a (g_Refl2 B A (g_Refl a_Star))) a' a"
    by (rule annotation_coherence[OF a' a ea et])
  have midd: "AnnDefEq G D (g_Trans (g_Refl2 a' a (g_Refl2 B A (g_Refl a_Star))) g) a' b"
    by (rule An_Trans[OF first e a' a types_with_equal_erasure[OF ann_type_kind[OF a'] ann_type_kind[OF a] et]])
  have second: "AnnDefEq G D (g_Refl2 b b' (g_Refl2 A B (g_Refl a_Star))) b b'"
    by (rule annotation_coherence[OF b b' eb et[symmetric]])
  show ?thesis
    by (rule exI, rule An_Trans[OF midd second a' b types_with_equal_erasure[OF ann_type_kind[OF a'] ann_type_kind[OF b] et]])
qed


lemma ann_pi_constant:
  assumes dom: "AnnTyping G A a_Star" and cod: "AnnTyping G B a_Star"
  shows "AnnTyping G (a_Pi r A B) a_Star"
proof -
  have body:
    "\<forall>x. x |\<notin>| ctx_dom G \<longrightarrow>
        AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume x: "x |\<notin>| ctx_dom G"
    have ctx: "AnnCtx ([(x,Tm A)]@G)" by (rule An_ConsTm[OF ann_typing_ctx[OF dom] dom x])
    have incl: "set G \<subseteq> set ([(x,Tm A)]@G)" by auto
    have sc: "scoped_tm 0 0 B" using ann_scope[THEN conjunct2, THEN conjunct1, rule_format, OF cod] by blast
    show "AnnTyping ([(x,Tm A)]@G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
      using weaken_typing[OF cod ctx incl] by (simp add: closed_id_tm_tm[OF sc])
  qed
  show ?thesis by (rule An_Pi[OF body dom])
qed

lemma ann_fixty:
  "AnnTyping [] FixTy a_Star"
proof -
  have star: "AnnTyping [] a_Star a_Star" by (rule An_Star[OF An_Empty])
  have body: "\<forall>x. x |\<notin>| {||} \<longrightarrow>
      AnnTyping [(x,Tm a_Star)]
        (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x :: nat
    have ctx: "AnnCtx ([(x,Tm a_Star)]@[])" by (rule An_ConsTm[OF An_Empty star]) simp
    have v: "AnnTyping [(x,Tm a_Star)] (a_Var_f x) a_Star" by (rule An_Var) (use ctx in simp_all)
    have u: "AnnTyping [(x,Tm a_Star)] (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)) a_Star"
      by (rule ann_pi_constant[OF ann_pi_constant[OF v v] v])
    show "AnnTyping [(x,Tm a_Star)]
        (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x)) a_Star"
      using u by simp
  qed
  show ?thesis unfolding FixTy_def
    by (rule An_Pi[where L="{||}", OF _ star]) (use body in simp)
qed

lemma ann_replacement_id_tm [simp]: "replace_tm a_Var_f g_Var_f a = a"
  by (rule replace_fresh_tm) simp_all

lemma ann_replacement_id_co [simp]: "replace_co a_Var_f g_Var_f g = g"
  by (rule replace_fresh_co) simp_all

lemma ann_replacement_id_constraint [simp]: "replace_constraint a_Var_f g_Var_f p = p"
  by (rule replace_fresh_constraint) simp_all

lemma ctx_transfer_id:
  "AnnCtx G \<Longrightarrow> ctx_transfer a_Var_f g_Var_f G G"
  unfolding ctx_transfer_def
  by (auto simp del: fset_of_list_map intro: An_Var An_Assn binding_in_dom)

lemma avail_transfer_id:
  assumes ctx: "AnnCtx G" and allow: "permits_weakening G D E"
  shows "avail_transfer a_Var_f g_Var_f G G D E"
  unfolding avail_transfer_def
  using ctx allow by (auto intro: An_Assn permits_lookup)

lemma ann_change_available:
  assumes e: "AnnDefEq G D g a b" and permits: "permits_weakening G D E"
  shows "AnnDefEq G E g a b"
proof -
  have ctx: "AnnCtx G" using e by (rule Ann_has_ctx[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format])
  have gs: "good_subst a_Var_f g_Var_f {||}" by (auto simp: good_subst_def)
  show ?thesis using replace_eq[OF gs e ctx_transfer_id[OF ctx] avail_transfer_id[OF ctx permits]] by simp
qed

lemma ann_change_available_iso:
  assumes e: "AnnIso G D g a b" and permits: "permits_weakening G D E"
  shows "AnnIso G E g a b"
proof -
  have ctx: "AnnCtx G" using e by (rule Ann_has_ctx[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format])
  have gs: "good_subst a_Var_f g_Var_f {||}" by (auto simp: good_subst_def)
  show ?thesis using replace_iso[OF gs e ctx_transfer_id[OF ctx] avail_transfer_id[OF ctx permits]] by simp
qed

lemmas ann_eq_full = ann_change_available[OF _ permits_full]
lemmas ann_iso_full = ann_change_available_iso[OF _ permits_full]

lemma annotation_fix_right_type:
  assumes e: "AnnDefEq G D g a b" and a: "AnnTyping G a A" and b: "AnnTyping G b B"
    and aligned: "AnnDefEq G (ctx_dom G) h B A"
  shows "\<exists>g'. AnnDefEq G D g' a (a_Conv b h) \<and> AnnTyping G (a_Conv b h) A"
proof -
  have ta: "AnnTyping G A a_Star" and tb: "AnnTyping G B a_Star" by (rule ann_type_kind[OF a], rule ann_type_kind[OF b])
  have star: "AnnTyping G a_Star a_Star" by (rule An_Star[OF ann_typing_ctx[OF ta]])
  have rev: "AnnDefEq G (ctx_dom G) (g_Sym h) A B" by (rule An_Sym[OF tb ta An_Refl[OF star] aligned])
  have cast: "AnnTyping G (a_Conv b h) A" by (rule An_Conv[OF b aligned ta])
  have bridge: "AnnDefEq G D (g_Refl2 b (a_Conv b h) h) b (a_Conv b h)"
    by (rule An_EraseEq[OF b cast _ aligned]) simp
  have final: "AnnDefEq G D (g_Trans g (g_Refl2 b (a_Conv b h) h)) a (a_Conv b h)"
    by (rule An_Trans[OF e bridge a b rev])
  show ?thesis using final cast by blast
qed



lemma erase_close_tm_tm:
  "erase_tm (close_tm_tm j x a) = close_tm_tm j x (erase_tm a)"
  and erase_close_tm_brs:
  "erase_brs (close_tm_brs j x bs) = close_tm_brs j x (erase_brs bs)"
  and erase_close_tm_constraint:
  "erase_constraint (close_tm_constraint j x p) = close_tm_constraint j x (erase_constraint p)"
  by (induction a and bs and p arbitrary: j and j and j rule: erase_tm_erase_brs_erase_constraint.induct)
     (auto split: if_splits)

lemma erase_close_co_tm: "erase_tm (close_co_tm j x a) = erase_tm a"
  and erase_close_co_brs: "erase_brs (close_co_brs j x bs) = erase_brs bs"
  and erase_close_co_constraint: "erase_constraint (close_co_constraint j x p) = erase_constraint p"
  by (induction a and bs and p arbitrary: j and j and j rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma close_annotation_tm:
  "x |\<notin>| names_tm a \<Longrightarrow> erase_tm a0 = open_tm_wrt_tm a (a_Var_f x)
    \<Longrightarrow> erase_tm (close_tm_tm 0 x a0) = a"
  by (simp add: erase_close_tm_tm close_open_tm_tm)

lemma annotation_reopen_tm:
  assumes k: "AnnTyping G A a_Star"
    and fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm A"
    and body: "AnnTyping ([(x,Tm A)]@G) t B"
  shows "\<forall>y. y |\<notin>| ctx_dom G \<longrightarrow>
     AnnTyping ([(y,Tm A)]@G) (open_tm_wrt_tm (close_tm_tm 0 x t) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x B) (a_Var_f y))"
proof (intro allI impI)
    fix y
    assume y: "y |\<notin>| ctx_dom G"
    let ?H = "[(y,Tm A)]@G"
    have H: "AnnCtx ?H" by (rule An_ConsTm[OF ann_typing_ctx[OF k] k y])
    have incl: "set G \<subseteq> set ?H" by auto
    have b: "binds y (Tm A) ?H" by simp
    have arg: "AnnTyping ?H (a_Var_f y) A" by (rule An_Var[OF H b])
    show "AnnTyping ?H (open_tm_wrt_tm (close_tm_tm 0 x t) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x B) (a_Var_f y))"
      by (rule ann_open_close_tm[OF fresh(1) fresh(2) H incl arg body])
qed

lemma annotation_reopen_eq_tm:
  assumes k: "AnnTyping G A a_Star"
    and fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm A"
    and xD: "x |\<notin>| D"
    and body: "AnnDefEq ([(x,Tm A)]@G) D g m n"
  shows "\<forall>y. y |\<notin>| ctx_dom G \<longrightarrow>
     AnnDefEq ([(y,Tm A)]@G) D (open_co_wrt_tm (close_tm_co 0 x g) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x m) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x n) (a_Var_f y))"
proof (intro allI impI)
    fix y
    assume y: "y |\<notin>| ctx_dom G"
    let ?H = "[(y,Tm A)]@G"
    have H: "AnnCtx ?H" by (rule An_ConsTm[OF ann_typing_ctx[OF k] k y])
    have incl: "set G \<subseteq> set ?H" by auto
    have b: "binds y (Tm A) ?H" by simp
    have arg: "AnnTyping ?H (a_Var_f y) A" by (rule An_Var[OF H b])
    have tr: "ctx_transfer (a_Var_f(x:=a_Var_f y)) g_Var_f ([(x,Tm A)]@G) ?H"
      by (rule ctx_transfer_single_tm[OF fresh(1) fresh(2) H incl arg])
    have orig: "avail_transfer (a_Var_f(x:=a_Var_f y)) g_Var_f G ?H D D"
      by (rule availability_identity[OF H incl]) (use fresh(1) in auto)
    have da: "avail_transfer (a_Var_f(x:=a_Var_f y)) g_Var_f ([(x,Tm A)]@G) ?H D D"
      by (rule avail_transfer_cons[OF orig xD])
    have sc: "scoped_tm 0 0 (a_Var_f y)" by simp
    note gs = good_single_tm[OF sc, where x=x]
    show "AnnDefEq ?H D (open_co_wrt_tm (close_tm_co 0 x g) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x m) (a_Var_f y)) (open_tm_wrt_tm (close_tm_tm 0 x n) (a_Var_f y))"
      using replace_eq[OF gs body tr da]
      by (simp only: replace_open_close_tm_tm[OF sc, where j=0] replace_open_close_tm_co[OF sc, where j=0])
qed

lemma annotation_reopen_co:
  assumes k: "AnnPropWff G (Eq a b A)"
    and fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm a |\<union>| names_tm b"
    and body: "AnnTyping ([(x,Co (Eq a b A))]@G) t B"
  shows "\<forall>y. y |\<notin>| ctx_dom G \<longrightarrow>
     AnnTyping ([(y,Co (Eq a b A))]@G) (open_tm_wrt_co (close_co_tm 0 x t) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x B) (g_Var_f y))"
proof (intro allI impI)
    fix y
    assume y: "y |\<notin>| ctx_dom G"
    let ?H = "[(y,Co (Eq a b A))]@G"
    have H: "AnnCtx ?H" by (rule An_ConsCo[OF Ann_has_ctx[THEN conjunct1, rule_format, OF k] k y])
    have incl: "set G \<subseteq> set ?H" by auto
    have b: "binds y (Co (Eq a b A)) ?H" by simp
    have arg: "AnnDefEq ?H (ctx_dom ?H) (g_Var_f y) a b" by (rule An_Assn[OF H b binding_in_dom[OF b]])
    have names_ab: "x |\<notin>| names_tm a" "x |\<notin>| names_tm b" using fresh(2) by auto
    show "AnnTyping ?H (open_tm_wrt_co (close_co_tm 0 x t) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x B) (g_Var_f y))"
      by (rule ann_open_close_co[OF fresh H incl arg body])
qed

lemma annotation_reopen_eq_co:
  assumes k: "AnnPropWff G (Eq a b A)"
    and fresh: "x |\<notin>| context_names G" "x |\<notin>| names_tm a |\<union>| names_tm b"
    and xD: "x |\<notin>| D"
    and body: "AnnDefEq ([(x,Co (Eq a b A))]@G) D g m n"
  shows "\<forall>y. y |\<notin>| ctx_dom G \<longrightarrow>
     AnnDefEq ([(y,Co (Eq a b A))]@G) D (open_co_wrt_co (close_co_co 0 x g) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x m) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x n) (g_Var_f y))"
proof (intro allI impI)
    fix y
    assume y: "y |\<notin>| ctx_dom G"
    let ?H = "[(y,Co (Eq a b A))]@G"
    have H: "AnnCtx ?H" by (rule An_ConsCo[OF Ann_has_ctx[THEN conjunct1, rule_format, OF k] k y])
    have incl: "set G \<subseteq> set ?H" by auto
    have b: "binds y (Co (Eq a b A)) ?H" by simp
    have arg: "AnnDefEq ?H (ctx_dom ?H) (g_Var_f y) a b" by (rule An_Assn[OF H b binding_in_dom[OF b]])
    have names_ab: "x |\<notin>| names_tm a" "x |\<notin>| names_tm b" using fresh(2) by auto
    have tr: "ctx_transfer a_Var_f (g_Var_f(x:=g_Var_f y)) ([(x,Co (Eq a b A))]@G) ?H"
      by (rule ctx_transfer_single_co[OF fresh(1) names_ab H incl arg])
    have orig: "avail_transfer a_Var_f (g_Var_f(x:=g_Var_f y)) G ?H D D"
      by (rule availability_identity[OF H incl]) (use fresh(1) in auto)
    have da: "avail_transfer a_Var_f (g_Var_f(x:=g_Var_f y)) ([(x,Co (Eq a b A))]@G) ?H D D"
      by (rule avail_transfer_cons[OF orig xD])
    have sc: "scoped_co 0 0 (g_Var_f y)" by simp
    note gs = good_single_co[OF sc, where x=x]
    show "AnnDefEq ?H D (open_co_wrt_co (close_co_co 0 x g) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x m) (g_Var_f y)) (open_tm_wrt_co (close_co_tm 0 x n) (g_Var_f y))"
      using replace_eq[OF gs body tr da]
      by (simp only: replace_open_close_co_tm[OF sc, where j=0] replace_open_close_co_co[OF sc, where j=0])
qed



context
begin

declare fset_of_list_map [simp del]

lemma wff_annotations:
  "AnnPropWff G (Eq a b A) \<Longrightarrow>
    AnnTyping G a A \<and> (\<exists>B. AnnTyping G b B \<and> erase_tm A = erase_tm B)"
  by (erule AnnPropWff.cases) auto

lemma ann_left_pi_kind:
  "AnnDefEq G D g (a_Pi rho A B) b \<Longrightarrow> AnnTyping G (a_Pi rho A B) a_Star"
  by (meson ann_eq_kinded product_pi_kind)

lemma ann_left_cpi_kind:
  "AnnDefEq G D g (a_CPi p B) b \<Longrightarrow> AnnTyping G (a_CPi p B) a_Star"
  by (meson ann_eq_kinded product_cpi_kind)

lemma ann_right_cpi_kind:
  "AnnDefEq G D g a (a_CPi p B) \<Longrightarrow> AnnTyping G (a_CPi p B) a_Star"
  by (meson ann_eq_kinded product_cpi_kind)

lemma erase_eq_fixed_type:
  assumes t: "AnnTyping G a A" and de: "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
  shows "\<forall>T. AnnTyping G a T \<longrightarrow> DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm T)"
proof (intro allI impI)
  fix T
  assume T: "AnnTyping G a T"
  have "T = A" by (rule ann_typing_unique[OF t T])
  then show "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm T)" using de by simp
qed

lemma erase_ann:
 "(AnnPropWff Gp p \<longrightarrow> PropWff (erase_context Gp) (erase_constraint p)) \<and>
  (AnnTyping Gt a A \<longrightarrow> Typing (erase_context Gt) (erase_tm a) (erase_tm A)) \<and>
  (AnnIso Gi Di gi pi qi \<longrightarrow> Iso (erase_context Gi) Di (erase_constraint pi) (erase_constraint qi)) \<and>
  (AnnDefEq Ge De ge ae be \<longrightarrow> (\<forall>A. AnnTyping Ge ae A \<longrightarrow>
     DefEq (erase_context Ge) De (erase_tm ae) (erase_tm be) (erase_tm A))) \<and>
  (AnnCtx Gc \<longrightarrow> Ctx (erase_context Gc)) \<and>
  (AnnSig S \<longrightarrow> True)"
proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.induct,
  goal_cases An_Wff An_Star An_Var An_Pi An_Abs An_App An_Conv An_CPi An_CAbs An_CApp An_Fam An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_PiCong An_AbsCong An_AppCong An_PiFst An_PiSnd An_CPiCong An_CAbsCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd An_Empty An_ConsTm An_ConsCo An_Sig_Empty An_Sig_ConsAx)
  case An_Wff
  then show ?case by (simp; meson step_E_Wff implicit_type_kind)
next
  case An_Star
  then show ?case by (simp add: step_E_Star)
next
  case (An_Var G x A)
  have bind: "binds x (Tm (erase_tm A)) (erase_context G)"
    using erase_context_binds[OF An_Var(3)] by simp
  with An_Var(2) show ?case by (simp add: step_E_Var)
next
  case (An_Pi L A G B rho)
  have under: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm (erase_tm A))]@erase_context G)
        (open_tm_wrt_tm (erase_tm B) (a_Var_f x)) a_Star"
    using An_Pi(1) by (auto simp: erase_open_tm)
  have domain: "Typing (erase_context G) (erase_tm A) a_Star" using An_Pi(3) by simp
  show ?case using step_E_Pi[OF under domain, where rho=rho] by simp
next
  case (An_Abs G A L a B rho)
  have under: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm (erase_tm A))]@erase_context G)
        (open_tm_wrt_tm (erase_tm a) (a_Var_f x))
        (open_tm_wrt_tm (erase_tm B) (a_Var_f x))"
    using An_Abs(3) by (auto simp: erase_open_tm)
  have domain: "Typing (erase_context G) (erase_tm A) a_Star" using An_Abs(2) by simp
  have relevance: "\<forall>x. x |\<notin>| L \<longrightarrow>
    RhoCheck rho x (open_tm_wrt_tm (erase_tm a) (a_Var_f x))"
    using An_Abs(4) by (simp add: erase_open_tm)
  show ?case using step_E_Abs[OF under domain relevance] by simp
next
  case (An_App G b rho A B a)
  then show ?case
    by (cases rho) (auto simp: erase_open_tm intro: step_E_App step_E_IApp)
next
  case (An_Conv G a A g B)
  have eq: "DefEq (erase_context G) (ctx_dom G) (erase_tm A) (erase_tm B) (erase_tm a_Star)"
    using An_Conv(4) ann_type_kind[OF An_Conv(1)] by blast
  have e: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm A) (erase_tm B) a_Star"
    using eq by simp
  have k: "Typing (erase_context G) (erase_tm B) a_Star" using An_Conv(6) by simp
  show ?case using step_E_Conv[OF An_Conv(2) e k] by simp
next
  case (An_CPi G phi L B)
  have under: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co (erase_constraint phi))]@erase_context G)
    (open_tm_wrt_co (erase_tm B) (g_Var_f x)) a_Star"
    using An_CPi(3) by (auto simp: erase_co_open_tm co_open_erase_tm)
  show ?case using step_E_CPi[OF under An_CPi(2)] by simp
next
  case (An_CAbs G phi L a B)
  have under: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co (erase_constraint phi))]@erase_context G)
    (open_tm_wrt_co (erase_tm a) (g_Var_f x)) (open_tm_wrt_co (erase_tm B) (g_Var_f x))"
    using An_CAbs(3) by (auto simp: erase_co_open_tm co_open_erase_tm)
  show ?case using step_E_CAbs[OF under An_CAbs(2)] by simp
next
  case (An_CApp G a1 a b A1 B g)
  have wff: "AnnPropWff G (Eq a b A1)"
    using ann_type_kind[OF An_CApp(1)] by (rule ann_cpi_constraint)
  have annotated_endpoint: "AnnTyping G a A1" using wff_annotations[OF wff] by blast
  have eq: "DefEq (erase_context G) (ctx_dom G) (erase_tm a) (erase_tm b) (erase_tm A1)"
    using An_CApp(4) annotated_endpoint by blast
  have f: "Typing (erase_context G) (erase_tm a1) (a_CPi (Eq (erase_tm a) (erase_tm b) (erase_tm A1)) (erase_tm B))"
    using An_CApp(2) by simp
  have e: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm a) (erase_tm b) (erase_tm A1)"
    using eq by simp
  show ?case using step_E_CApp[OF f e] by (simp add: erase_co_open_tm co_open_erase_tm)
next
  case (An_Fam G F a A)
  have fh: "binds F (Ax (erase_tm a) (erase_tm A)) toplevel"
    using erase_sig_binds[OF An_Fam(3)] by (simp add: toplevel_def)
  show ?case using An_Fam(2,5) fh by (simp; meson step_E_Fam)
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  obtain B where a: "AnnTyping G A1 A" and b: "AnnTyping G B1 B" and e: "erase_tm A = erase_tm B"
    using wff_annotations[OF An_PropCong(5)] by blast
  have ea: "DefEq (erase_context G) D (erase_tm A1) (erase_tm A2) (erase_tm A)"
    using An_PropCong(2) a by blast
  have eb0: "DefEq (erase_context G) D (erase_tm B1) (erase_tm B2) (erase_tm B)"
    using An_PropCong(4) b by blast
  have eb: "DefEq (erase_context G) D (erase_tm B1) (erase_tm B2) (erase_tm A)"
    using eb0 by (simp only: e)
  show ?case using step_E_PropCong[OF ea eb] by simp
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  have ty: "AnnTyping G (a_CPi phi1 A2) a_Star" by (rule ann_left_cpi_kind[OF An_CPiFst(1)])
  have e: "DefEq (erase_context G) D
    (a_CPi (erase_constraint phi1) (erase_tm A2)) (a_CPi (erase_constraint phi2) (erase_tm B2)) a_Star"
    using An_CPiFst(2) ty by force
  show ?case by (rule step_E_CPiFst[OF e])
next
  case An_IsoSym
  then show ?case by (meson implicit_iso_sym)
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  have kind: "AnnTyping G A a_Star" by (rule wff_type_kind[OF An_IsoConv(3)])
  have e: "DefEq (erase_context G) D (erase_tm A) (erase_tm B) a_Star"
    using An_IsoConv(2) kind by force
  show ?case using e An_IsoConv(4,6,7,8)
    by (simp; meson step_E_IsoConv)
next
  case (An_Assn G c a b A D)
  have wf: "AnnPropWff G (Eq a b A)" by (rule ann_ctx_lookup_co[OF An_Assn(1,3)])
  then have t: "AnnTyping G a A" using wff_annotations by blast
  have bind: "binds c (Co (Eq (erase_tm a) (erase_tm b) (erase_tm A))) (erase_context G)"
    using erase_context_binds[OF An_Assn(3)] by simp
  have e: "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
    by (rule step_E_Assn[OF An_Assn(2) bind An_Assn(4)])
  show ?case by (rule erase_eq_fixed_type[OF t e])
next
  case An_Refl
  show ?case by (rule erase_eq_fixed_type[OF An_Refl(1) step_E_Refl[OF An_Refl(2)]])
next
  case (An_EraseEq G a A b B g D)
  have "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
    using step_E_Refl[OF An_EraseEq(2), where D=D] by (simp only: An_EraseEq(5))
  then show ?case by (rule erase_eq_fixed_type[OF An_EraseEq(1)])
next
  case (An_Sym G b B a A g1 D g)
  have eq: "DefEq (erase_context G) D (erase_tm b) (erase_tm a) (erase_tm B)" using An_Sym(8,1) by blast
  have kind: "AnnTyping G B a_Star" by (rule ann_type_kind[OF An_Sym(1)])
  have type_eq: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm B) (erase_tm A) a_Star"
    using An_Sym(6) kind by force
  have "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
    by (rule step_E_EqConv[OF step_E_Sym[OF eq] type_eq])
  then show ?case by (rule erase_eq_fixed_type[OF An_Sym(3)])
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  have l: "DefEq (erase_context G) D (erase_tm a) (erase_tm a1) (erase_tm A)"
    using An_Trans(2,5) by blast
  have r: "DefEq (erase_context G) D (erase_tm a1) (erase_tm b) (erase_tm A1)"
    using An_Trans(4,7) by blast
  have kind: "AnnTyping G A a_Star" by (rule ann_type_kind[OF An_Trans(5)])
  have type_eq: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm A) (erase_tm A1) a_Star"
    using An_Trans(10) kind by force
  have "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
    by (rule step_E_Trans[OF l step_E_EqConv[OF r step_E_Sym[OF type_eq]]])
  then show ?case by (rule erase_eq_fixed_type[OF An_Trans(5)])
next
  case (An_Beta G a1 B0 a2 B1 D)
  have ty: "Typing (erase_context G) (erase_tm a2) (erase_tm B0)" using An_Beta(4) by (simp only: An_Beta(5))
  have eq: "DefEq (erase_context G) D (erase_tm a1) (erase_tm a2) (erase_tm B0)"
    by (rule E_Beta[OF An_Beta(2) ty An_Beta(6)])
  show ?case by (rule erase_eq_fixed_type[OF An_Beta(1) eq])

next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  let ?G = "erase_context G"
  have eq_domain: "DefEq ?G D (erase_tm A1) (erase_tm A2) a_Star"
    using An_PiCong(2) ann_pi_domain[OF An_PiCong(5)] by force
  have left: "Typing ?G (a_Pi rho (erase_tm A1) (erase_tm B1)) a_Star"
    using An_PiCong(6) by simp
  have same: "erase_tm B3 = erase_tm B2" by (rule erased_tm_transport[OF An_PiCong(4)])
  have right: "Typing ?G (a_Pi rho (erase_tm A2) (erase_tm B2)) a_Star"
    using An_PiCong(10) by (simp add: same)
  have kind: "Typing ?G (erase_tm A1) a_Star" using implicit_pi_info[OF left] by blast
  obtain L1 where body: "\<forall>x. x |\<notin>| L1 \<longrightarrow> AnnTyping ([(x,Tm A1)]@G) (open_tm_wrt_tm B1 (a_Var_f x)) a_Star"
    using An_PiCong(5) by (cases rule: invert_An_Pi) auto
  have under: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow>
    DefEq ([(x,Tm (erase_tm A1))]@?G) D
      (open_tm_wrt_tm (erase_tm B1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm B2) (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume x: "x |\<notin>| L |\<union>| L1"
    then have xL: "x |\<notin>| L" and x1: "x |\<notin>| L1" by auto
    have t: "AnnTyping ([(x,Tm A1)]@G) (open_tm_wrt_tm B1 (a_Var_f x)) a_Star" using x1 body by blast
    show "DefEq ([(x,Tm (erase_tm A1))]@?G) D
      (open_tm_wrt_tm (erase_tm B1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm B2) (a_Var_f x)) a_Star"
      using An_PiCong(3)[rule_format, OF xL, THEN conjunct2, rule_format, OF t] by (simp add: erase_open_tm)
  qed
  have e: "DefEq ?G D (erase_tm (a_Pi rho A1 B1)) (erase_tm (a_Pi rho A2 B3)) a_Star"
    using step_E_PiCong[OF eq_domain under kind left right] by (simp add: same)
  show ?case using e An_PiCong(5) by (metis ann_typing_unique erase_tm.simps(1))
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  let ?G = "erase_context G"
  have same: "erase_tm b3 = erase_tm b2" by (rule erased_tm_transport[OF An_AbsCong(4)])
  show ?case
  proof (intro allI impI)
    fix T
    assume ty: "AnnTyping G (a_Abs rho A1 b1) T"
    then obtain L1 C where type: "T = a_Pi rho A1 C" and body:
      "\<forall>x. x |\<notin>| L1 \<longrightarrow>
        AnnTyping ([(x,Tm A1)]@G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))"
      by (cases rule: invert_An_Abs) auto
    have under: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow>
        DefEq ([(x,Tm (erase_tm A1))]@?G) D
          (open_tm_wrt_tm (erase_tm b1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b3) (a_Var_f x))
          (open_tm_wrt_tm (erase_tm C) (a_Var_f x))"
    proof (intro allI impI)
      fix x
      assume x: "x |\<notin>| L |\<union>| L1"
      then have xL: "x |\<notin>| L" and x1: "x |\<notin>| L1" by auto
      have t: "AnnTyping ([(x,Tm A1)]@G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))"
        using x1 body by blast
      show "DefEq ([(x,Tm (erase_tm A1))]@?G) D
          (open_tm_wrt_tm (erase_tm b1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b3) (a_Var_f x))
          (open_tm_wrt_tm (erase_tm C) (a_Var_f x))"
        using An_AbsCong(3)[rule_format, OF xL, THEN conjunct2, rule_format, OF t]
        by (simp add: same erase_open_tm)
    qed
    have dom: "Typing ?G (erase_tm A1) a_Star" using An_AbsCong(6) by simp
    have r1: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (erase_tm b1) (a_Var_f x))"
      using enlarge_fresh[OF An_AbsCong(9), where K=L1] by (simp add: erase_open_tm)
    have r3: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (erase_tm b3) (a_Var_f x))"
      using enlarge_fresh[OF An_AbsCong(10), where K=L1] by (simp add: erase_open_tm)
    show "DefEq ?G D (erase_tm (a_Abs rho A1 b1)) (erase_tm (a_Abs rho A2 b3)) (erase_tm T)"
      using step_E_AbsCong[OF under dom r1 r3] by (simp add: type)
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  let ?G = "erase_context G"
  show ?case
  proof (intro allI impI)
    fix T
    assume ty: "AnnTyping G (a_App a1 rho a2) T"
    then obtain U C where fun_ty: "AnnTyping G a1 (a_Pi rho U C)" and arg_ty: "AnnTyping G a2 U"
      and type: "T = open_tm_wrt_tm C a2" by (cases rule: invert_An_App) auto
    have f: "DefEq ?G D (erase_tm a1) (erase_tm b1) (a_Pi rho (erase_tm U) (erase_tm C))"
      using An_AppCong(2) fun_ty by force
    have a: "DefEq ?G D (erase_tm a2) (erase_tm b2) (erase_tm U)"
      using An_AppCong(4) arg_ty by blast
    have t: "Typing ?G (erase_tm a2) (erase_tm U)" using implicit_eq_kinds[OF a] by blast
    show "DefEq ?G D (erase_tm (a_App a1 rho a2)) (erase_tm (a_App b1 rho b2)) (erase_tm T)"
      using f a t by (cases rho; simp add: type erase_open_tm; meson step_E_AppCong step_E_IAppCong)
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  have eqs: "DefEq (erase_context G) D
      (a_Pi rho (erase_tm A1) (erase_tm B1)) (a_Pi rho (erase_tm A2) (erase_tm B2)) a_Star"
    using An_PiFst(2) ann_left_pi_kind[OF An_PiFst(1)] by force
  have ty: "AnnTyping G A1 a_Star" by (rule ann_pi_domain[OF ann_left_pi_kind[OF An_PiFst(1)]])
  show ?case using step_E_PiFst[OF eqs] ty by (metis ann_typing_unique erase_tm.simps(1))
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have pi: "AnnTyping G (a_Pi rho A1 B1) a_Star" by (rule ann_left_pi_kind[OF An_PiSnd(1)])
  have p: "DefEq (erase_context G) D
      (a_Pi rho (erase_tm A1) (erase_tm B1)) (a_Pi rho (erase_tm A2) (erase_tm B2)) a_Star"
    using An_PiSnd(2) pi by force
  have a: "DefEq (erase_context G) D (erase_tm a1) (erase_tm a2) (erase_tm A1)"
    using An_PiSnd(4,5) by blast
  have ty: "AnnTyping G (open_tm_wrt_tm B1 a1) a_Star"
    by (rule ann_inst_pi[OF pi An_PiSnd(5)])
  have erased_eq: "DefEq (erase_context G) D (erase_tm (open_tm_wrt_tm B1 a1)) (erase_tm (open_tm_wrt_tm B2 a2)) (erase_tm a_Star)"
    using step_E_PiSnd[OF p a] by (simp add: erase_open_tm)
  show ?case by (rule erase_eq_fixed_type[OF ty erased_eq])
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  let ?G = "erase_context G"
  have same: "erase_tm B3 = erase_tm B2" by (rule erased_co_transport[OF An_CPiCong(4)])
  have wp: "AnnPropWff G phi1" using ann_iso_wff[OF An_CPiCong(1)] by blast
  have domain: "PropWff ?G (erase_constraint phi1)" using An_CPiCong(2) implicit_iso_kinds by blast
  obtain L1 where body: "\<forall>x. x |\<notin>| L1 \<longrightarrow>
      AnnTyping ([(x,Co phi1)]@G) (open_tm_wrt_co B1 (g_Var_f x)) a_Star"
    using An_CPiCong(5) by (cases rule: invert_An_CPi) auto
  have under: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow>
    DefEq ([(x,Co (erase_constraint phi1))]@?G) D
      (open_tm_wrt_co (erase_tm B1) (g_Var_f x)) (open_tm_wrt_co (erase_tm B2) (g_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x
    assume x: "x |\<notin>| L |\<union>| L1"
    then have xL: "x |\<notin>| L" and x1: "x |\<notin>| L1" by auto
    have t: "AnnTyping ([(x,Co phi1)]@G) (open_tm_wrt_co B1 (g_Var_f x)) a_Star" using x1 body by blast
    show "DefEq ([(x,Co (erase_constraint phi1))]@?G) D
      (open_tm_wrt_co (erase_tm B1) (g_Var_f x)) (open_tm_wrt_co (erase_tm B2) (g_Var_f x)) a_Star"
      using An_CPiCong(3)[rule_format, OF xL, THEN conjunct2, rule_format, OF t]
      by (simp add: erase_co_open_tm co_open_erase_tm)
  qed
  have left: "Typing ?G (a_CPi (erase_constraint phi1) (erase_tm B1)) a_Star"
    using An_CPiCong(6) by simp
  have right: "Typing ?G (a_CPi (erase_constraint phi2) (erase_tm B2)) a_Star"
    using An_CPiCong(8) by (simp add: same)
  have e: "DefEq ?G D (erase_tm (a_CPi phi1 B1)) (erase_tm (a_CPi phi2 B3)) a_Star"
    using step_E_CPiCong[OF An_CPiCong(2) under domain left right] by (simp add: same)
  show ?case using e An_CPiCong(5) by (metis ann_typing_unique erase_tm.simps(1))
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  let ?G = "erase_context G"
  have same: "erase_tm a3 = erase_tm a2" by (rule erased_co_transport[OF An_CAbsCong(4)])
  obtain L1 where body: "\<forall>x. x |\<notin>| L1 \<longrightarrow>
      AnnTyping ([(x,Co phi1)]@G) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x))"
    using An_CAbsCong(5) by (cases rule: invert_An_CAbs) auto
  have domain: "PropWff ?G (erase_constraint phi1)" using An_CAbsCong(2) implicit_iso_kinds by blast
  have under: "\<forall>x. x |\<notin>| L |\<union>| L1 \<longrightarrow>
    DefEq ([(x,Co (erase_constraint phi1))]@?G) D
      (open_tm_wrt_co (erase_tm a1) (g_Var_f x)) (open_tm_wrt_co (erase_tm a3) (g_Var_f x))
      (open_tm_wrt_co (erase_tm B1) (g_Var_f x))"
  proof (intro allI impI)
    fix x
    assume x: "x |\<notin>| L |\<union>| L1"
    then have xL: "x |\<notin>| L" and x1: "x |\<notin>| L1" by auto
    have t: "AnnTyping ([(x,Co phi1)]@G) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x))"
      using x1 body by blast
    show "DefEq ([(x,Co (erase_constraint phi1))]@?G) D
      (open_tm_wrt_co (erase_tm a1) (g_Var_f x)) (open_tm_wrt_co (erase_tm a3) (g_Var_f x))
      (open_tm_wrt_co (erase_tm B1) (g_Var_f x))"
      using An_CAbsCong(3)[rule_format, OF xL, THEN conjunct2, rule_format, OF t]
      by (simp add: same erase_co_open_tm co_open_erase_tm)
  qed
  have e: "DefEq ?G D (erase_tm (a_CAbs phi1 a1)) (erase_tm (a_CAbs phi2 a3)) (erase_tm (a_CPi phi1 B1))"
    using step_E_CAbsCong[OF under domain] by simp
  show ?case by (rule erase_eq_fixed_type[OF An_CAbsCong(5) e])
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  let ?G = "erase_context G"
  obtain a b U C where af: "AnnTyping G a1 (a_CPi (Eq a b U) C)"
    and ao: "AnnDefEq G (ctx_dom G) g2 a b" and type: "A = open_tm_wrt_co C g2"
    using An_CAppCong(7) by (cases rule: invert_An_CApp) (auto simp: fset_of_list_map)
  have same: "a2 = a" "b2 = b" using ann_defeq_unique[OF ao An_CAppCong(3)] by blast+
  have a_type: "AnnTyping G a2 U"
    using ann_cpi_constraint[OF ann_type_kind[OF af]] wff_annotations same by blast
  have f: "DefEq ?G D (erase_tm a1) (erase_tm b1) (a_CPi (Eq (erase_tm a2) (erase_tm b2) (erase_tm U)) (erase_tm C))"
    using An_CAppCong(2) af same by force
  have a: "DefEq ?G (ctx_dom ?G) (erase_tm a2) (erase_tm b2) (erase_tm U)"
    using An_CAppCong(4) a_type by force
  have e: "DefEq ?G D (erase_tm (a_CApp a1 g2)) (erase_tm (a_CApp b1 g3)) (erase_tm A)"
    using step_E_CAppCong[OF f a] by (simp add: type erase_co_open_tm co_open_erase_tm)
  show ?case by (rule erase_eq_fixed_type[OF An_CAppCong(7) e])
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  let ?G = "erase_context G"
  have p: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star"
    by (rule ann_left_cpi_kind[OF An_CPiSnd(1)])
  have q: "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star"
    by (rule ann_right_cpi_kind[OF An_CPiSnd(1)])
  have a: "AnnTyping G a A" and b: "AnnTyping G b B"
    using ann_cpi_constraint[OF p] ann_cpi_constraint[OF q] wff_annotations by blast+
  have e: "DefEq ?G D
      (a_CPi (Eq (erase_tm a) (erase_tm a') (erase_tm A)) (erase_tm B1))
      (a_CPi (Eq (erase_tm b) (erase_tm b') (erase_tm B)) (erase_tm B2)) a_Star"
    using An_CPiSnd(2) p by force
  have arga: "DefEq ?G (ctx_dom ?G) (erase_tm a) (erase_tm a') (erase_tm A)"
    using An_CPiSnd(4) a by force
  have argb: "DefEq ?G (ctx_dom ?G) (erase_tm b) (erase_tm b') (erase_tm B)"
    using An_CPiSnd(6) b by force
  have t: "AnnTyping G (open_tm_wrt_co B1 g2) a_Star" by (rule ann_inst_cpi[OF p An_CPiSnd(3)])
  have erased_eq: "DefEq ?G D (erase_tm (open_tm_wrt_co B1 g2)) (erase_tm (open_tm_wrt_co B2 g3)) (erase_tm a_Star)"
    using step_E_CPiSnd[OF e arga argb] by (simp add: erase_co_open_tm co_open_erase_tm)
  show ?case by (rule erase_eq_fixed_type[OF t erased_eq])
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  let ?G = "erase_context G"
  have a: "AnnTyping G a A" and b: "AnnTyping G b B"
    using ann_iso_wff[OF An_Cast(3)] wff_annotations by blast+
  have l: "DefEq ?G D (erase_tm a) (erase_tm a') (erase_tm A)"
    using An_Cast(2) a by blast
  have i: "Iso ?G D (Eq (erase_tm a) (erase_tm a') (erase_tm A))
      (Eq (erase_tm b) (erase_tm b') (erase_tm B))" using An_Cast(4) by simp
  show ?case by (rule erase_eq_fixed_type[OF b step_E_Cast[OF l i]])
next
  case (An_IsoSnd G D g a a' A b b' B)
  have t: "AnnTyping G A a_Star"
    using ann_iso_wff[OF An_IsoSnd(1)] wff_type_kind by blast
  have i: "Iso (erase_context G) D (Eq (erase_tm a) (erase_tm a') (erase_tm A))
      (Eq (erase_tm b) (erase_tm b') (erase_tm B))" using An_IsoSnd(2) by simp
  have e: "DefEq (erase_context G) D (erase_tm A) (erase_tm B) (erase_tm a_Star)"
    using step_E_IsoSnd[OF i] by simp
  show ?case by (rule erase_eq_fixed_type[OF t e])
next
  case An_Empty
  show ?case by (simp add: step_E_Empty)
next
  case (An_ConsTm G A x)
  have ty: "Typing (erase_context G) (erase_tm A) a_Star" using An_ConsTm(4) by simp
  have fresh: "x |\<notin>| ctx_dom (erase_context G)" using An_ConsTm(5) by simp
  show ?case using step_E_ConsTm[OF An_ConsTm(2) ty fresh] by simp
next
  case (An_ConsCo G phi c)
  have fresh: "c |\<notin>| ctx_dom (erase_context G)" using An_ConsCo(5) by simp
  show ?case using step_E_ConsCo[OF An_ConsCo(2,4) fresh] by simp
next
  case An_Sig_Empty
  show ?case by (rule TrueI)
next
  case An_Sig_ConsAx
  show ?case by (rule TrueI)
qed

lemmas erased_wff = erase_ann[THEN conjunct1, rule_format]
lemmas erased_typing = erase_ann[THEN conjunct2, THEN conjunct1, rule_format]
lemmas erased_iso = erase_ann[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas erased_eq = erase_ann[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
lemmas erased_ctx = erase_ann[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]

end


theorem erase_mutual:
 "(\<forall>G a A. AnnTyping G a A \<longrightarrow> Typing (erase_context G) (erase_tm a) (erase_tm A)) \<and>
  (\<forall>G phi. AnnPropWff G phi \<longrightarrow> PropWff (erase_context G) (erase_constraint phi)) \<and>
  (\<forall>G D g p1 p2. AnnIso G D g p1 p2 \<longrightarrow> Iso (erase_context G) D (erase_constraint p1) (erase_constraint p2)) \<and>
  (\<forall>G D g a b. AnnDefEq G D g a b \<longrightarrow>
     (\<forall>A. AnnTyping G a A \<longrightarrow> DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A))) \<and>
  (\<forall>G. AnnCtx G \<longrightarrow> Ctx (erase_context G) \<and>
     (\<forall>c t. binds c t G \<longrightarrow> binds c (erase_sort t) (erase_context G)))"
  by (intro conjI allI impI)
    (blast intro: erased_typing erased_wff erased_iso erased_eq erased_ctx erase_context_binds)+
theorem annotation_mutual:
 "(\<forall>G a A. Typing G a A \<longrightarrow>
     (\<forall>G0. erase_context G0 = G \<longrightarrow> AnnCtx G0 \<longrightarrow>
      (\<exists>a0 A0. erase_tm a0 = a \<and> erase_tm A0 = A \<and> AnnTyping G0 a0 A0))) \<and>
  (\<forall>G phi. PropWff G phi \<longrightarrow>
     (\<forall>G0. erase_context G0 = G \<longrightarrow> AnnCtx G0 \<longrightarrow>
      (\<exists>phi0. erase_constraint phi0 = phi \<and> AnnPropWff G0 phi0))) \<and>
  (\<forall>G D p1 p2. Iso G D p1 p2 \<longrightarrow>
     (\<forall>G0. erase_context G0 = G \<longrightarrow> AnnCtx G0 \<longrightarrow>
      (\<exists>g0 p1' p2'. erase_constraint p1' = p1 \<and> erase_constraint p2' = p2 \<and> AnnIso G0 D g0 p1' p2'))) \<and>
  (\<forall>G D a b A. DefEq G D a b A \<longrightarrow>
     (\<forall>G0. erase_context G0 = G \<longrightarrow> AnnCtx G0 \<longrightarrow>
      (\<exists>g a0 b0 A0. erase_tm a0 = a \<and> erase_tm b0 = b \<and> erase_tm A0 = A \<and>
          AnnDefEq G0 D g a0 b0 \<and> AnnTyping G0 a0 A0 \<and> AnnTyping G0 b0 A0))) \<and>
  (\<forall>G. Ctx G \<longrightarrow> True)"
 sorry

end
