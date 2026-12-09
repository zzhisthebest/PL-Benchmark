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

inductive RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"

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


theorem erase_mutual:
 "(\<forall>G a A. AnnTyping G a A \<longrightarrow> Typing (erase_context G) (erase_tm a) (erase_tm A)) \<and>
  (\<forall>G phi. AnnPropWff G phi \<longrightarrow> PropWff (erase_context G) (erase_constraint phi)) \<and>
  (\<forall>G D g p1 p2. AnnIso G D g p1 p2 \<longrightarrow> Iso (erase_context G) D (erase_constraint p1) (erase_constraint p2)) \<and>
  (\<forall>G D g a b. AnnDefEq G D g a b \<longrightarrow>
     (\<forall>A. AnnTyping G a A \<longrightarrow> DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A))) \<and>
  (\<forall>G. AnnCtx G \<longrightarrow> Ctx (erase_context G) \<and>
     (\<forall>c t. binds c t G \<longrightarrow> binds c (erase_sort t) (erase_context G)))"
 sorry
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
