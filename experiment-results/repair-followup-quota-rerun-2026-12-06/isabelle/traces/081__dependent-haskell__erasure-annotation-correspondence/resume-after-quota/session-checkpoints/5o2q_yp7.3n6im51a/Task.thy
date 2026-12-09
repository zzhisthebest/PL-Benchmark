theory Task
  imports Main "HOL-Library.FSet"
  keywords "inductive_manual" :: thy_defn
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

(* Isabelle2025's automatic induction proof fails on the True premise.
   Use the same inductive package and prove the induction rule separately. *)
ML \<open>
local
  fun with_manual_induction
      {quiet_mode, verbose, alt_name, coind, no_elim, skip_mono, ...} =
    Inductive.add_ind_def
      {quiet_mode = quiet_mode, verbose = verbose, alt_name = alt_name,
        coind = coind, no_elim = no_elim, no_ind = true, skip_mono = skip_mono}
in
  val _ = Outer_Syntax.local_theory \<^command_keyword>\<open>inductive_manual\<close>
    "define inductively with a separately proved induction rule"
    (Inductive.gen_ind_decl (with_manual_induction : Inductive.add_ind_def) false)
end
\<close>

inductive_manual RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"

lemma RhoCheck_induct [consumes 1, case_names Rho_Rel Rho_IrrRel, induct pred: RhoCheck]:
  assumes "RhoCheck rho x A"
    and "\<And>x A. True \<Longrightarrow> P Rel x A"
    and "\<And>x A. x |\<notin>| fv_tm_tm_tm A \<Longrightarrow> P Irrel x A"
  shows "P rho x A"
  using assms by (cases rule: RhoCheck.cases) auto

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


lemma erase_open_tm [simp]:
  "erase_tm (open_tm_wrt_tm_rec k a b) = open_tm_wrt_tm_rec k (erase_tm a) (erase_tm b)"
and erase_open_tm_brs [simp]:
  "erase_brs (open_brs_wrt_tm_rec k a bs) = open_brs_wrt_tm_rec k (erase_tm a) (erase_brs bs)"
and erase_open_tm_constraint [simp]:
  "erase_constraint (open_constraint_wrt_tm_rec k a p) =
    open_constraint_wrt_tm_rec k (erase_tm a) (erase_constraint p)"
  by (induction b and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     (auto split: if_splits)

lemma erase_open_co [simp]:
  "erase_tm (open_tm_wrt_co_rec k g a) = erase_tm a"
and erase_open_co_brs [simp]:
  "erase_brs (open_brs_wrt_co_rec k g bs) = erase_brs bs"
and erase_open_co_constraint [simp]:
  "erase_constraint (open_constraint_wrt_co_rec k g p) = erase_constraint p"
  by (induction a and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma erase_fv:
  "fv_tm_tm_tm (erase_tm a) |\<subseteq>| fv_tm_tm_tm a"
and erase_fv_brs:
  "fv_tm_tm_brs (erase_brs bs) |\<subseteq>| fv_tm_tm_brs bs"
and erase_fv_constraint:
  "fv_tm_tm_constraint (erase_constraint p) |\<subseteq>| fv_tm_tm_constraint p"
  by (induction a and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: fsubset_iff)

lemma erase_rho:
  "RhoCheck rho x a \<Longrightarrow> RhoCheck rho x (erase_tm a)"
  by (cases rule: RhoCheck.cases) (auto intro: RhoCheck.intros dest: erase_fv[unfolded fsubset_iff, rule_format])

lemma erase_context_simps [simp]:
  "erase_context [] = []"
  "erase_context ((x, t) # G) = (x, erase_sort t) # erase_context G"
  "ctx_dom (erase_context G) = ctx_dom G"
  by (auto simp: erase_context_def list.map_comp comp_def split_beta)

lemma erase_binds:
  "binds x t G \<Longrightarrow> binds x (erase_sort t) (erase_context G)"
  by (auto simp: erase_context_def intro!: image_eqI)

lemma erase_sig_binds:
  "binds x t S \<Longrightarrow> binds x (erase_csort t) (erase_sig S)"
  by (auto simp: erase_sig_def intro!: image_eqI)

lemma open_co_erased_tm [simp]:
  "open_tm_wrt_co_rec k g (erase_tm a) = erase_tm a"
and open_co_erased_brs [simp]:
  "open_brs_wrt_co_rec k g (erase_brs bs) = erase_brs bs"
and open_co_erased_constraint [simp]:
  "open_constraint_wrt_co_rec k g (erase_constraint p) = erase_constraint p"
  by (induction a and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma erase_tm_idem [simp]:
  "erase_tm (erase_tm a) = erase_tm a"
and erase_brs_idem [simp]:
  "erase_brs (erase_brs bs) = erase_brs bs"
and erase_constraint_idem [simp]:
  "erase_constraint (erase_constraint p) = erase_constraint p"
  by (induction a and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma erase_bindsE:
  assumes "binds x t (erase_context G)"
  obtains u where "binds x u G" "erase_sort u = t"
  using assms by (auto simp: erase_context_def)

lemma implicit_Iso_sym:
  "Iso G D p q \<Longrightarrow> Iso G D q p"
  by (cases rule: Iso.cases) (auto intro: E_PropCong E_Sym E_IsoConv E_CPiFst)

lemma ann_contexts:
  "AnnPropWff G1 p \<Longrightarrow> AnnCtx G1"
  "AnnTyping G2 a A \<Longrightarrow> AnnCtx G2"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> AnnCtx G3"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> AnnCtx G4"
  "AnnCtx G5 \<Longrightarrow> AnnCtx G5"
  "AnnSig S \<Longrightarrow> True"
  by (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
     (auto intro: An_Empty An_ConsTm[simplified] An_ConsCo[simplified])

lemma implicit_contexts:
  "PropWff G1 p \<Longrightarrow> Ctx G1"
  "Typing G2 a A \<Longrightarrow> Ctx G2"
  "Iso G3 D3 p1 p2 \<Longrightarrow> Ctx G3"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> Ctx G4"
  "Ctx G5 \<Longrightarrow> Ctx G5"
  by (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
     (auto intro: E_Empty E_ConsTm[simplified] E_ConsCo[simplified])


fun close_brs_rec :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
  and close_tm_rec :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
  and close_constraint_rec :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint"
  and close_co_rec :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" where
  "close_brs_rec is_co k x (br_None) = (br_None)"
| "close_brs_rec is_co k x (br_One K a brs5) = (br_One K (close_tm_rec is_co k x a) (close_brs_rec is_co k x brs5))"
| "close_tm_rec is_co k x (a_Star) = (a_Star)"
| "close_tm_rec is_co k x (a_Var_b idx) = (a_Var_b (if \<not> is_co \<and> idx \<ge> k then Suc idx else idx))"
| "close_tm_rec is_co k x (a_Var_f y) = (if \<not> is_co \<and> y = x then a_Var_b k else a_Var_f y)"
| "close_tm_rec is_co k x (a_Abs rho A b) = (a_Abs rho (close_tm_rec is_co k x A) (close_tm_rec is_co (if is_co then k else Suc k) x b))"
| "close_tm_rec is_co k x (a_UAbs rho b) = (a_UAbs rho (close_tm_rec is_co (if is_co then k else Suc k) x b))"
| "close_tm_rec is_co k x (a_App a rho b) = (a_App (close_tm_rec is_co k x a) rho (close_tm_rec is_co k x b))"
| "close_tm_rec is_co k x (a_Fam F) = (a_Fam F)"
| "close_tm_rec is_co k x (a_Const T) = (a_Const T)"
| "close_tm_rec is_co k x (a_Pi rho A B) = (a_Pi rho (close_tm_rec is_co k x A) (close_tm_rec is_co (if is_co then k else Suc k) x B))"
| "close_tm_rec is_co k x (a_Conv a g) = (a_Conv (close_tm_rec is_co k x a) (close_co_rec is_co k x g))"
| "close_tm_rec is_co k x (a_CPi phi B) = (a_CPi (close_constraint_rec is_co k x phi) (close_tm_rec is_co (if is_co then Suc k else k) x B))"
| "close_tm_rec is_co k x (a_CAbs phi b) = (a_CAbs (close_constraint_rec is_co k x phi) (close_tm_rec is_co (if is_co then Suc k else k) x b))"
| "close_tm_rec is_co k x (a_UCAbs b) = (a_UCAbs (close_tm_rec is_co (if is_co then Suc k else k) x b))"
| "close_tm_rec is_co k x (a_CApp a g) = (a_CApp (close_tm_rec is_co k x a) (close_co_rec is_co k x g))"
| "close_tm_rec is_co k x (a_Bullet) = (a_Bullet)"
| "close_tm_rec is_co k x (a_DataCon K) = (a_DataCon K)"
| "close_tm_rec is_co k x (a_Case a brs5) = (a_Case (close_tm_rec is_co k x a) (close_brs_rec is_co k x brs5))"
| "close_constraint_rec is_co k x (Eq a b A) = (Eq (close_tm_rec is_co k x a) (close_tm_rec is_co k x b) (close_tm_rec is_co k x A))"
| "close_co_rec is_co k x (g_Triv) = (g_Triv)"
| "close_co_rec is_co k x (g_Var_b idx) = (g_Var_b (if is_co \<and> idx \<ge> k then Suc idx else idx))"
| "close_co_rec is_co k x (g_Var_f y) = (if is_co \<and> y = x then g_Var_b k else g_Var_f y)"
| "close_co_rec is_co k x (g_Beta a b) = (g_Beta (close_tm_rec is_co k x a) (close_tm_rec is_co k x b))"
| "close_co_rec is_co k x (g_Refl a) = (g_Refl (close_tm_rec is_co k x a))"
| "close_co_rec is_co k x (g_Refl2 a b g) = (g_Refl2 (close_tm_rec is_co k x a) (close_tm_rec is_co k x b) (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_Sym g) = (g_Sym (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_Trans g1 g2) = (g_Trans (close_co_rec is_co k x g1) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_PiCong rho g1 g2) = (g_PiCong rho (close_co_rec is_co k x g1) (close_co_rec is_co (if is_co then k else Suc k) x g2))"
| "close_co_rec is_co k x (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_co_rec is_co k x g1) (close_co_rec is_co (if is_co then k else Suc k) x g2))"
| "close_co_rec is_co k x (g_AppCong g1 rho g2) = (g_AppCong (close_co_rec is_co k x g1) rho (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_PiFst g) = (g_PiFst (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_CPiFst g) = (g_CPiFst (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_IsoSnd g) = (g_IsoSnd (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_PiSnd g1 g2) = (g_PiSnd (close_co_rec is_co k x g1) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_CPiCong g1 g3) = (g_CPiCong (close_co_rec is_co k x g1) (close_co_rec is_co (if is_co then Suc k else k) x g3))"
| "close_co_rec is_co k x (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_co_rec is_co k x g1) (close_co_rec is_co (if is_co then Suc k else k) x g3) (close_co_rec is_co k x g4))"
| "close_co_rec is_co k x (g_CAppCong g g1 g2) = (g_CAppCong (close_co_rec is_co k x g) (close_co_rec is_co k x g1) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_CPiSnd g g1 g2) = (g_CPiSnd (close_co_rec is_co k x g) (close_co_rec is_co k x g1) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_Cast g1 g2) = (g_Cast (close_co_rec is_co k x g1) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_EqCong g1 A g2) = (g_EqCong (close_co_rec is_co k x g1) (close_tm_rec is_co k x A) (close_co_rec is_co k x g2))"
| "close_co_rec is_co k x (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_constraint_rec is_co k x phi1) (close_constraint_rec is_co k x phi2) (close_co_rec is_co k x g))"
| "close_co_rec is_co k x (g_Eta a) = (g_Eta (close_tm_rec is_co k x a))"
| "close_co_rec is_co k x (g_Left g g') = (g_Left (close_co_rec is_co k x g) (close_co_rec is_co k x g'))"
| "close_co_rec is_co k x (g_Right g g') = (g_Right (close_co_rec is_co k x g) (close_co_rec is_co k x g'))"

fun free_names_co :: "bool \<Rightarrow> co \<Rightarrow> nat fset" and free_names_brs :: "bool \<Rightarrow> brs \<Rightarrow> nat fset" and free_names_tm :: "bool \<Rightarrow> tm \<Rightarrow> nat fset" and free_names_constraint :: "bool \<Rightarrow> f_constraint \<Rightarrow> nat fset" where
  "free_names_co is_co (g_Triv) = ({||})"
| "free_names_co is_co (g_Var_b idx) = ({||})"
| "free_names_co is_co (g_Var_f c) = (if is_co then {|c|} else {||})"
| "free_names_co is_co (g_Beta a b) = ((free_names_tm is_co a) |\<union>| (free_names_tm is_co b))"
| "free_names_co is_co (g_Refl a) = ((free_names_tm is_co a))"
| "free_names_co is_co (g_Refl2 a b g) = ((free_names_tm is_co a) |\<union>| (free_names_tm is_co b) |\<union>| (free_names_co is_co g))"
| "free_names_co is_co (g_Sym g) = ((free_names_co is_co g))"
| "free_names_co is_co (g_Trans g1 g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_PiCong rho g1 g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_AbsCong rho g1 g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_AppCong g1 rho g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_PiFst g) = ((free_names_co is_co g))"
| "free_names_co is_co (g_CPiFst g) = ((free_names_co is_co g))"
| "free_names_co is_co (g_IsoSnd g) = ((free_names_co is_co g))"
| "free_names_co is_co (g_PiSnd g1 g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_CPiCong g1 g3) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g3))"
| "free_names_co is_co (g_CAbsCong g1 g3 g4) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g3) |\<union>| (free_names_co is_co g4))"
| "free_names_co is_co (g_CAppCong g g1 g2) = ((free_names_co is_co g) |\<union>| (free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_CPiSnd g g1 g2) = ((free_names_co is_co g) |\<union>| (free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_Cast g1 g2) = ((free_names_co is_co g1) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_EqCong g1 A g2) = ((free_names_co is_co g1) |\<union>| (free_names_tm is_co A) |\<union>| (free_names_co is_co g2))"
| "free_names_co is_co (g_IsoConv phi1 phi2 g) = ((free_names_constraint is_co phi1) |\<union>| (free_names_constraint is_co phi2) |\<union>| (free_names_co is_co g))"
| "free_names_co is_co (g_Eta a) = ((free_names_tm is_co a))"
| "free_names_co is_co (g_Left g g') = ((free_names_co is_co g) |\<union>| (free_names_co is_co g'))"
| "free_names_co is_co (g_Right g g') = ((free_names_co is_co g) |\<union>| (free_names_co is_co g'))"
| "free_names_brs is_co (br_None) = ({||})"
| "free_names_brs is_co (br_One K a brs5) = ((free_names_tm is_co a) |\<union>| (free_names_brs is_co brs5))"
| "free_names_tm is_co (a_Star) = ({||})"
| "free_names_tm is_co (a_Var_b idx) = ({||})"
| "free_names_tm is_co (a_Var_f x) = (if is_co then {||} else {|x|})"
| "free_names_tm is_co (a_Abs rho A b) = ((free_names_tm is_co A) |\<union>| (free_names_tm is_co b))"
| "free_names_tm is_co (a_UAbs rho b) = ((free_names_tm is_co b))"
| "free_names_tm is_co (a_App a rho b) = ((free_names_tm is_co a) |\<union>| (free_names_tm is_co b))"
| "free_names_tm is_co (a_Fam F) = ({||})"
| "free_names_tm is_co (a_Const T) = ({||})"
| "free_names_tm is_co (a_Pi rho A B) = ((free_names_tm is_co A) |\<union>| (free_names_tm is_co B))"
| "free_names_tm is_co (a_Conv a g) = ((free_names_tm is_co a) |\<union>| (free_names_co is_co g))"
| "free_names_tm is_co (a_CPi phi B) = ((free_names_constraint is_co phi) |\<union>| (free_names_tm is_co B))"
| "free_names_tm is_co (a_CAbs phi b) = ((free_names_constraint is_co phi) |\<union>| (free_names_tm is_co b))"
| "free_names_tm is_co (a_UCAbs b) = ((free_names_tm is_co b))"
| "free_names_tm is_co (a_CApp a g) = ((free_names_tm is_co a) |\<union>| (free_names_co is_co g))"
| "free_names_tm is_co (a_Bullet) = ({||})"
| "free_names_tm is_co (a_DataCon K) = ({||})"
| "free_names_tm is_co (a_Case a brs5) = ((free_names_tm is_co a) |\<union>| (free_names_brs is_co brs5))"
| "free_names_constraint is_co (Eq a b A) = ((free_names_tm is_co a) |\<union>| (free_names_tm is_co b) |\<union>| (free_names_tm is_co A))"

lemma close_tm_open_brs:
  "x |\<notin>| free_names_brs False t_brs \<Longrightarrow>
   close_brs_rec False k x (open_brs_wrt_tm_rec k (a_Var_f x) t_brs) = t_brs"
and close_tm_open_tm:
  "x |\<notin>| free_names_tm False t_tm \<Longrightarrow>
   close_tm_rec False k x (open_tm_wrt_tm_rec k (a_Var_f x) t_tm) = t_tm"
and close_tm_open_constraint:
  "x |\<notin>| free_names_constraint False t_constraint \<Longrightarrow>
   close_constraint_rec False k x (open_constraint_wrt_tm_rec k (a_Var_f x) t_constraint) = t_constraint"
and close_tm_open_co:
  "x |\<notin>| free_names_co False t_co \<Longrightarrow>
   close_co_rec False k x (open_co_wrt_tm_rec k (a_Var_f x) t_co) = t_co"
  by (induction "False" k x t_brs and "False" k x t_tm
      and "False" k x t_constraint and "False" k x t_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits intro: Suc_pred)

lemma close_co_open_brs:
  "x |\<notin>| free_names_brs True t_brs \<Longrightarrow>
   close_brs_rec True k x (open_brs_wrt_co_rec k (g_Var_f x) t_brs) = t_brs"
and close_co_open_tm:
  "x |\<notin>| free_names_tm True t_tm \<Longrightarrow>
   close_tm_rec True k x (open_tm_wrt_co_rec k (g_Var_f x) t_tm) = t_tm"
and close_co_open_constraint:
  "x |\<notin>| free_names_constraint True t_constraint \<Longrightarrow>
   close_constraint_rec True k x (open_constraint_wrt_co_rec k (g_Var_f x) t_constraint) = t_constraint"
and close_co_open_co:
  "x |\<notin>| free_names_co True t_co \<Longrightarrow>
   close_co_rec True k x (open_co_wrt_co_rec k (g_Var_f x) t_co) = t_co"
  by (induction "True" k x t_brs and "True" k x t_tm
      and "True" k x t_constraint and "True" k x t_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits intro: Suc_pred)

lemma exists_fresh_nat: "\<exists>x :: nat. x |\<notin>| L"
proof (rule ccontr)
  assume "\<not> (\<exists>x :: nat. x |\<notin>| L)"
  then have "fset L = UNIV" by auto
  then show False using finite_fset[of L] by simp
qed

lemma open_tm_close_brs [simp]:
  "open_brs_wrt_tm_rec k (a_Var_f x) (close_brs_rec False k x t_brs) = t_brs"
and open_tm_close_tm [simp]:
  "open_tm_wrt_tm_rec k (a_Var_f x) (close_tm_rec False k x t_tm) = t_tm"
and open_tm_close_constraint [simp]:
  "open_constraint_wrt_tm_rec k (a_Var_f x) (close_constraint_rec False k x t_constraint) = t_constraint"
and open_tm_close_co [simp]:
  "open_co_wrt_tm_rec k (a_Var_f x) (close_co_rec False k x t_co) = t_co"
  by (induction "False" k x t_brs and "False" k x t_tm
      and "False" k x t_constraint and "False" k x t_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits)

lemma open_tm_fresh_inj:
  assumes "x |\<notin>| free_names_tm False a" "x |\<notin>| free_names_tm False b"
    "open_tm_wrt_tm_rec k (a_Var_f x) a = open_tm_wrt_tm_rec k (a_Var_f x) b"
  shows "a = b"
proof -
  have "a = close_tm_rec False k x (open_tm_wrt_tm_rec k (a_Var_f x) a)"
    using close_tm_open_tm[OF assms(1), of k] by simp
  also have "... = b" unfolding assms(3) using close_tm_open_tm[OF assms(2), of k] .
  finally show ?thesis .
qed

lemma open_tm_cofinite_inj:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm_rec k (a_Var_f x) a = open_tm_wrt_tm_rec k (a_Var_f x) b"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| (L |\<union>| free_names_tm False a |\<union>| free_names_tm False b)"
    using exists_fresh_nat[of "L |\<union>| free_names_tm False a |\<union>| free_names_tm False b"] by blast
  with assms show ?thesis by (auto intro: open_tm_fresh_inj[where k=k and x=x])
qed

lemma open_co_close_brs [simp]:
  "open_brs_wrt_co_rec k (g_Var_f x) (close_brs_rec True k x t_brs) = t_brs"
and open_co_close_tm [simp]:
  "open_tm_wrt_co_rec k (g_Var_f x) (close_tm_rec True k x t_tm) = t_tm"
and open_co_close_constraint [simp]:
  "open_constraint_wrt_co_rec k (g_Var_f x) (close_constraint_rec True k x t_constraint) = t_constraint"
and open_co_close_co [simp]:
  "open_co_wrt_co_rec k (g_Var_f x) (close_co_rec True k x t_co) = t_co"
  by (induction "True" k x t_brs and "True" k x t_tm
      and "True" k x t_constraint and "True" k x t_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits)

lemma open_co_fresh_inj:
  assumes "x |\<notin>| free_names_tm True a" "x |\<notin>| free_names_tm True b"
    "open_tm_wrt_co_rec k (g_Var_f x) a = open_tm_wrt_co_rec k (g_Var_f x) b"
  shows "a = b"
proof -
  have "a = close_tm_rec True k x (open_tm_wrt_co_rec k (g_Var_f x) a)"
    using close_co_open_tm[OF assms(1), of k] by simp
  also have "... = b" unfolding assms(3) using close_co_open_tm[OF assms(2), of k] .
  finally show ?thesis .
qed

lemma open_co_cofinite_inj:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_co_rec k (g_Var_f x) a = open_tm_wrt_co_rec k (g_Var_f x) b"
  shows "a = b"
proof -
  obtain x where "x |\<notin>| (L |\<union>| free_names_tm True a |\<union>| free_names_tm True b)"
    using exists_fresh_nat[of "L |\<union>| free_names_tm True a |\<union>| free_names_tm True b"] by blast
  with assms show ?thesis by (auto intro: open_co_fresh_inj[where k=k and x=x])
qed

lemma erase_close_tm [simp]:
  "erase_tm (close_tm_rec False k x a) = close_tm_rec False k x (erase_tm a)"
and erase_close_brs [simp]:
  "erase_brs (close_brs_rec False k x bs) = close_brs_rec False k x (erase_brs bs)"
and erase_close_constraint [simp]:
  "erase_constraint (close_constraint_rec False k x p) =
   close_constraint_rec False k x (erase_constraint p)"
  by (induction a and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma erase_close_co_tm [simp]:
  "erase_tm (close_tm_rec True k x a) = erase_tm a"
and erase_close_co_brs [simp]:
  "erase_brs (close_brs_rec True k x bs) = erase_brs bs"
and erase_close_co_constraint [simp]:
  "erase_constraint (close_constraint_rec True k x p) = erase_constraint p"
  by (induction a and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma ann_ctx_distinct:
  "AnnCtx G \<Longrightarrow> distinct (map fst G)"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons xt G)
  obtain x t where xt: "xt = (x,t)" by (cases xt)
  from Cons.prems have "AnnCtx ((x,t) # G)" unfolding xt .
  then have "AnnCtx G \<and> x |\<notin>| ctx_dom G"
    by (cases rule: AnnCtx.cases) auto
  then show ?case using Cons.IH by (simp add: xt fset_of_list.rep_eq)
qed

lemma ann_binding_unique:
  assumes "AnnCtx G" "binds x t G" "binds x u G"
  shows "t = u"
  using assms ann_ctx_distinct[OF assms(1)]
  by (fastforce simp: distinct_map inj_on_def)

lemma close_erased_co_tm [simp]:
  "close_tm_rec True k x (erase_tm a) = erase_tm a"
and close_erased_co_brs [simp]:
  "close_brs_rec True k x (erase_brs bs) = erase_brs bs"
and close_erased_co_constraint [simp]:
  "close_constraint_rec True k x (erase_constraint p) = erase_constraint p"
  by (induction a and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma erase_close_opened_tm:
  assumes "x |\<notin>| free_names_tm False a"
    "erase_tm a0 = open_tm_wrt_tm_rec k (a_Var_f x) a"
  shows "erase_tm (close_tm_rec False k x a0) = a"
  using assms close_tm_open_tm by simp

lemma erase_close_opened_co:
  assumes "x |\<notin>| free_names_tm True a"
    "erase_tm a0 = open_tm_wrt_co_rec k (g_Var_f x) a"
  shows "erase_tm (close_tm_rec True k x a0) = a"
proof -
  have "erase_tm a0 = close_tm_rec True k x (erase_tm a0)" by simp
  also have "... = a" unfolding assms(2) using close_co_open_tm[OF assms(1), of k] .
  finally show ?thesis by simp
qed

lemma available_body:
  assumes outer: "\<forall>t. t |\<in>| D \<and> t \<in> fst ` fset (fset_of_list G) \<longrightarrow> t |\<in>| D'"
    and inner: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>E. (\<forall>t. t |\<in>| D \<and> (t = x \<or> t \<in> fst ` fset (fset_of_list G))
      \<longrightarrow> t |\<in>| E) \<longrightarrow> P x E)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> P x D'"
proof (intro allI impI)
  fix x
  assume fresh: "x |\<notin>| (L |\<union>| D)"
  then have "x |\<notin>| L" "x |\<notin>| D" by simp_all
  with outer have subset:
    "\<forall>t. t |\<in>| D \<and> (t = x \<or> t \<in> fst ` fset (fset_of_list G)) \<longrightarrow> t |\<in>| D'"
    by blast
  from inner[THEN spec, of x] fresh have
    "\<forall>E. (\<forall>t. t |\<in>| D \<and> (t = x \<or> t \<in> fst ` fset (fset_of_list G))
          \<longrightarrow> t |\<in>| E) \<longrightarrow> P x E"
    by simp
  from this[THEN spec, THEN mp, OF subset] show "P x D'" .
qed

lemma ann_available:
  "AnnPropWff G1 p \<Longrightarrow> True"
  "AnnTyping G2 a A \<Longrightarrow> True"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow>
    \<forall>D'. (D3 |\<inter>| ctx_dom G3) |\<subseteq>| D' \<longrightarrow> AnnIso G3 D' g3 p1 p2"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow>
    \<forall>D'. (D4 |\<inter>| ctx_dom G4) |\<subseteq>| D' \<longrightarrow> AnnDefEq G4 D' g4 a4 b4"
  "AnnCtx G5 \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
  apply (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  apply (auto intro!: An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq An_Sym
      An_Trans An_Beta An_AppCong An_PiFst An_PiSnd An_CAppCong An_CPiSnd An_Cast An_IsoSnd
      simp: fsubset_iff)
  subgoal premises prems for G c a b A D D'
  proof -
    have "fst (c, Co (Eq a b A)) \<in> fst ` set G" using prems(2) by (rule imageI)
    then show ?thesis using prems(3,4) by (auto simp: fset_of_list.rep_eq)
  qed
  subgoal premises prems for G D g1 A1 A2 L g2 B1 B2 B3 rho D'
  proof -
    have dom: "AnnDefEq G D' g1 A1 A2" using prems(1)[THEN spec, THEN mp, OF prems(7)] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      AnnDefEq ([(x, Tm A1)] @ G) D' (open_co_wrt_tm g2 (a_Var_f x))
        (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
      using available_body[OF prems(7,2)] by simp
    have transport: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using prems(3) by auto
    show ?thesis by (rule An_PiCong[OF dom body transport prems(4-6)])
  qed
  subgoal premises prems for G D g1 A1 A2 L g2 b1 b2 b3 rho B D'
  proof -
    have dom: "AnnDefEq G D' g1 A1 A2" using prems(1)[THEN spec, THEN mp, OF prems(9)] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      AnnDefEq ([(x, Tm A1)] @ G) D' (open_co_wrt_tm g2 (a_Var_f x))
        (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
      using available_body[OF prems(9,2)] by simp
    have transport: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using prems(3) by auto
    have check1: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
      using prems(6) by auto
    have check3: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| D)"
      have rhs: "open_tm_wrt_tm b3 (a_Var_f x) =
        open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
        using transport[rule_format, OF fresh] .
      have "RhoCheck rho x (open_tm_wrt_tm (erase_tm b2) (a_Var_f x))"
        using prems(7)[THEN spec, of x] fresh by simp
      then show "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
        unfolding rhs by simp
    qed
    show ?thesis by (rule An_AbsCong[OF dom body transport prems(4,5) check1 check3 prems(8)])
  qed
  subgoal premises prems for G D g1 phi1 phi2 L g3 B1 B2 B3 D'
  proof -
    have dom: "AnnIso G D' g1 phi1 phi2" using prems(1)[THEN spec, THEN mp, OF prems(7)] .
    have body: "\<forall>c. c |\<notin>| (L |\<union>| D) \<longrightarrow>
      AnnDefEq ([(c, Co phi1)] @ G) D' (open_co_wrt_co g3 (g_Var_f c))
        (open_tm_wrt_co B1 (g_Var_f c)) (open_tm_wrt_co B2 (g_Var_f c))"
      using available_body[OF prems(7,2)] by simp
    have transport: "\<forall>c. c |\<notin>| (L |\<union>| D) \<longrightarrow>
      open_tm_wrt_co B3 (g_Var_f c) =
        open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))"
      using prems(3) by auto
    show ?thesis by (rule An_CPiCong[OF dom body transport prems(4-6)])
  qed
  subgoal premises prems for G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4 D'
  proof -
    have dom: "AnnIso G D' g1 phi1 phi2" using prems(1)[THEN spec, THEN mp, OF prems(8)] .
    have body: "\<forall>c. c |\<notin>| (L |\<union>| D) \<longrightarrow>
      AnnDefEq ([(c, Co phi1)] @ G) D' (open_co_wrt_co g3 (g_Var_f c))
        (open_tm_wrt_co a1 (g_Var_f c)) (open_tm_wrt_co a2 (g_Var_f c))"
      using available_body[OF prems(8,2)] by simp
    have transport: "\<forall>c. c |\<notin>| (L |\<union>| D) \<longrightarrow>
      open_tm_wrt_co a3 (g_Var_f c) =
        open_tm_wrt_co a2 (g_Cast (g_Var_f c) (g_Sym g1))"
      using prems(3) by auto
    have types: "AnnDefEq G (ctx_dom G) g4 (a_CPi phi1 B1) (a_CPi phi2 B2)"
      using prems(7)[THEN spec, of "ctx_dom G"] by simp
    show ?thesis by (rule An_CAbsCong[OF dom body transport prems(4-6) types])
  qed
  done

lemmas ann_Iso_available = ann_available(3)[rule_format]
lemmas ann_DefEq_available = ann_available(4)[rule_format]

lemma ann_DefEq_full:
  "AnnDefEq G D g a b \<Longrightarrow> AnnDefEq G (ctx_dom G) g a b"
  by (erule ann_DefEq_available) (simp add: fsubset_iff)

lemma ann_Iso_full:
  "AnnIso G D g p q \<Longrightarrow> AnnIso G (ctx_dom G) g p q"
  by (erule ann_Iso_available) (simp add: fsubset_iff)

lemma ann_weaken_binder:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q x \<and> (\<forall>H'. AnnCtx H' \<longrightarrow> set ([(x, t)] @ G) \<subseteq> set H' \<longrightarrow> P x H')"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,t)] @ H)"
    and covers: "set G \<subseteq> set H"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> P x ([(x,t)] @ H)"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
  then have ctx: "AnnCtx ([(x,t)] @ H)" using extension[THEN spec, of x] by simp
  have inc: "set ((x,t) # G) \<subseteq> set ([(x,t)] @ H)" using covers by auto
  from body[THEN spec, of x] fresh have
    "\<forall>H'. AnnCtx H' \<longrightarrow> set ((x,t) # G) \<subseteq> set H' \<longrightarrow> P x H'"
    by simp
  from this[THEN spec, THEN mp, OF ctx, THEN mp, OF inc] show "P x ([(x,t)] @ H)" .
qed

lemma ann_term_extension:
  "AnnCtx H \<Longrightarrow> AnnTyping H A a_Star \<Longrightarrow>
    \<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,Tm A)] @ H)"
  by (auto intro: An_ConsTm[simplified])

lemma ann_co_extension:
  "AnnCtx H \<Longrightarrow> AnnPropWff H phi \<Longrightarrow>
    \<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,Co phi)] @ H)"
  by (auto intro: An_ConsCo[simplified])

inductive_cases ann_Pi_formE: "AnnTyping H (a_Pi rho A B) a_Star"
inductive_cases ann_CPi_formE: "AnnTyping H (a_CPi phi B) a_Star"
inductive_cases ann_CAbs_formE: "AnnTyping H (a_CAbs phi a) B"

lemma ann_restrict_names:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> P x) \<Longrightarrow>
   \<forall>x. x |\<notin>| (L |\<union>| M) \<longrightarrow> P x"
  by auto

lemma ann_weakening:
  "AnnPropWff G1 p \<Longrightarrow> \<forall>H. AnnCtx H \<longrightarrow> set G1 \<subseteq> set H \<longrightarrow> AnnPropWff H p"
  "AnnTyping G2 a A \<Longrightarrow> \<forall>H. AnnCtx H \<longrightarrow> set G2 \<subseteq> set H \<longrightarrow> AnnTyping H a A"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> \<forall>H. AnnCtx H \<longrightarrow> set G3 \<subseteq> set H \<longrightarrow> AnnIso H D3 g3 p1 p2"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> \<forall>H. AnnCtx H \<longrightarrow> set G4 \<subseteq> set H \<longrightarrow> AnnDefEq H D4 g4 a4 b4"
  "AnnCtx G5 \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnPropWff H (Eq a b A)"
      by (rule Task.An_Wff[OF An_Wff.IH(1)[rule_format, OF ctx inc] An_Wff.IH(2)[rule_format, OF ctx inc] An_Wff.hyps(3)])
  qed
next
  case (An_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnTyping H a_Star a_Star"
      by (rule Task.An_Star[OF ctx])
  qed
next
  case (An_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    have binding: "binds x (Tm A) H" using inc An_Var.hyps(2) by blast
    show "AnnTyping H (a_Var_f x) A"
      by (rule Task.An_Var[OF ctx binding])
  qed
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    note extension = ann_term_extension[OF ctx An_Pi.IH(2)[rule_format, OF ctx inc]]
    note body = ann_weaken_binder[OF An_Pi.IH(1) extension inc]
    show "AnnTyping H (a_Pi rho A B) a_Star"
      by (rule Task.An_Pi[OF body An_Pi.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    note extension = ann_term_extension[OF ctx An_Abs.IH(1)[rule_format, OF ctx inc]]
    note body = ann_weaken_binder[OF An_Abs.IH(2) extension inc]
    show "AnnTyping H (a_Abs rho A a) (a_Pi rho A B)"
      by (rule Task.An_Abs[OF An_Abs.IH(1)[rule_format, OF ctx inc] body ann_restrict_names[OF An_Abs.hyps(2), where M="ctx_dom H"]])
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnTyping H (a_App b rho a) (open_tm_wrt_tm B a)"
      by (rule Task.An_App[OF An_App.IH(1)[rule_format, OF ctx inc] An_App.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnTyping H (a_Conv a g) B"
      by (rule Task.An_Conv[OF An_Conv.IH(1)[rule_format, OF ctx inc] ann_DefEq_full[OF An_Conv.IH(2)[rule_format, OF ctx inc]] An_Conv.IH(3)[rule_format, OF ctx inc]])
  qed
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    note extension = ann_co_extension[OF ctx An_CPi.IH(1)[rule_format, OF ctx inc]]
    note body = ann_weaken_binder[OF An_CPi.IH(2) extension inc]
    show "AnnTyping H (a_CPi phi B) a_Star"
      by (rule Task.An_CPi[OF An_CPi.IH(1)[rule_format, OF ctx inc] body])
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    note extension = ann_co_extension[OF ctx An_CAbs.IH(1)[rule_format, OF ctx inc]]
    note body = ann_weaken_binder[OF An_CAbs.IH(2) extension inc]
    show "AnnTyping H (a_CAbs phi a) (a_CPi phi B)"
      by (rule Task.An_CAbs[OF An_CAbs.IH(1)[rule_format, OF ctx inc] body])
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnTyping H (a_CApp a1 g) (open_tm_wrt_co B g)"
      by (rule Task.An_CApp[OF An_CApp.IH(1)[rule_format, OF ctx inc] ann_DefEq_full[OF An_CApp.IH(2)[rule_format, OF ctx inc]]])
  qed
next
  case (An_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnTyping H (a_Fam F) A"
      by (rule Task.An_Fam[OF ctx An_Fam.hyps(2) An_Fam.hyps(3)])
  qed
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnIso H D (g_EqCong g1 A g2) (Eq A1 B1 A) (Eq A2 B2 A)"
      by (rule Task.An_PropCong[OF An_PropCong.IH(1)[rule_format, OF ctx inc] An_PropCong.IH(2)[rule_format, OF ctx inc] An_PropCong.IH(3)[rule_format, OF ctx inc] An_PropCong.IH(4)[rule_format, OF ctx inc]])
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnIso H D (g_CPiFst g) phi1 phi2"
      by (rule Task.An_CPiFst[OF An_CPiFst.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnIso H D (g_Sym g) phi2 phi1"
      by (rule Task.An_IsoSym[OF An_IsoSym.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnIso H D (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) (Eq a1 a2 A) (Eq a1' a2' B)"
      by (rule Task.An_IsoConv[OF An_IsoConv.IH(1)[rule_format, OF ctx inc] An_IsoConv.IH(2)[rule_format, OF ctx inc] An_IsoConv.IH(3)[rule_format, OF ctx inc] An_IsoConv.hyps(4) An_IsoConv.hyps(5)])
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    have binding: "binds c (Co (Eq a b A)) H" using inc An_Assn.hyps(2) by blast
    show "AnnDefEq H D (g_Var_f c) a b"
      by (rule Task.An_Assn[OF ctx binding An_Assn.hyps(3)])
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Refl a) a a"
      by (rule Task.An_Refl[OF An_Refl.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Refl2 a b g) a b"
      by (rule Task.An_EraseEq[OF An_EraseEq.IH(1)[rule_format, OF ctx inc] An_EraseEq.IH(2)[rule_format, OF ctx inc] An_EraseEq.hyps(3) ann_DefEq_full[OF An_EraseEq.IH(3)[rule_format, OF ctx inc]]])
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Sym g) a b"
      by (rule Task.An_Sym[OF An_Sym.IH(1)[rule_format, OF ctx inc] An_Sym.IH(2)[rule_format, OF ctx inc] ann_DefEq_full[OF An_Sym.IH(3)[rule_format, OF ctx inc]] An_Sym.IH(4)[rule_format, OF ctx inc]])
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Trans g1 g2) a b"
      by (rule Task.An_Trans[OF An_Trans.IH(1)[rule_format, OF ctx inc] An_Trans.IH(2)[rule_format, OF ctx inc] An_Trans.IH(3)[rule_format, OF ctx inc] An_Trans.IH(4)[rule_format, OF ctx inc] ann_DefEq_full[OF An_Trans.IH(5)[rule_format, OF ctx inc]]])
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Beta a1 a2) a1 a2"
      by (rule Task.An_Beta[OF An_Beta.IH(1)[rule_format, OF ctx inc] An_Beta.IH(2)[rule_format, OF ctx inc] An_Beta.hyps(3) An_Beta.hyps(4)])
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    have domain: "AnnTyping H A1 a_Star"
      using An_PiCong.IH(3)[rule_format, OF ctx inc] by (cases rule: ann_Pi_formE) assumption
    note extension = ann_term_extension[OF ctx domain]
    note body = ann_weaken_binder[OF An_PiCong.IH(2) extension inc]
    show "AnnDefEq H D (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      by (rule Task.An_PiCong[OF An_PiCong.IH(1)[rule_format, OF ctx inc] body ann_restrict_names[OF An_PiCong.hyps(2), where M="ctx_dom H"] An_PiCong.IH(3)[rule_format, OF ctx inc] An_PiCong.IH(4)[rule_format, OF ctx inc] An_PiCong.IH(5)[rule_format, OF ctx inc]])
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    note extension = ann_term_extension[OF ctx An_AbsCong.IH(3)[rule_format, OF ctx inc]]
    note body = ann_weaken_binder[OF An_AbsCong.IH(2) extension inc]
    show "AnnDefEq H D (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      by (rule Task.An_AbsCong[OF An_AbsCong.IH(1)[rule_format, OF ctx inc] body ann_restrict_names[OF An_AbsCong.hyps(2), where M="ctx_dom H"] An_AbsCong.IH(3)[rule_format, OF ctx inc] An_AbsCong.IH(4)[rule_format, OF ctx inc] ann_restrict_names[OF An_AbsCong.hyps(5), where M="ctx_dom H"] ann_restrict_names[OF An_AbsCong.hyps(6), where M="ctx_dom H"] An_AbsCong.IH(5)[rule_format, OF ctx inc]])
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)"
      by (rule Task.An_AppCong[OF An_AppCong.IH(1)[rule_format, OF ctx inc] An_AppCong.IH(2)[rule_format, OF ctx inc] An_AppCong.IH(3)[rule_format, OF ctx inc] An_AppCong.IH(4)[rule_format, OF ctx inc] ann_DefEq_full[OF An_AppCong.IH(5)[rule_format, OF ctx inc]]])
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_PiFst g) A1 A2"
      by (rule Task.An_PiFst[OF An_PiFst.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_PiSnd g1 g2) (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
      by (rule Task.An_PiSnd[OF An_PiSnd.IH(1)[rule_format, OF ctx inc] An_PiSnd.IH(2)[rule_format, OF ctx inc] An_PiSnd.IH(3)[rule_format, OF ctx inc] An_PiSnd.IH(4)[rule_format, OF ctx inc]])
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    have domain: "AnnPropWff H phi1"
      using An_CPiCong.IH(3)[rule_format, OF ctx inc] by (cases rule: ann_CPi_formE) assumption
    note extension = ann_co_extension[OF ctx domain]
    note body = ann_weaken_binder[OF An_CPiCong.IH(2) extension inc]
    show "AnnDefEq H D (g_CPiCong g1 g3) (a_CPi phi1 B1) (a_CPi phi2 B3)"
      by (rule Task.An_CPiCong[OF An_CPiCong.IH(1)[rule_format, OF ctx inc] body ann_restrict_names[OF An_CPiCong.hyps(2), where M="ctx_dom H"] An_CPiCong.IH(3)[rule_format, OF ctx inc] An_CPiCong.IH(4)[rule_format, OF ctx inc] An_CPiCong.IH(5)[rule_format, OF ctx inc]])
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    have domain: "AnnPropWff H phi1"
      using An_CAbsCong.IH(3)[rule_format, OF ctx inc] by (cases rule: ann_CAbs_formE) assumption
    note extension = ann_co_extension[OF ctx domain]
    note body = ann_weaken_binder[OF An_CAbsCong.IH(2) extension inc]
    show "AnnDefEq H D (g_CAbsCong g1 g3 g4) (a_CAbs phi1 a1) (a_CAbs phi2 a3)"
      by (rule Task.An_CAbsCong[OF An_CAbsCong.IH(1)[rule_format, OF ctx inc] body ann_restrict_names[OF An_CAbsCong.hyps(2), where M="ctx_dom H"] An_CAbsCong.IH(3)[rule_format, OF ctx inc] An_CAbsCong.IH(4)[rule_format, OF ctx inc] An_CAbsCong.IH(5)[rule_format, OF ctx inc] ann_DefEq_full[OF An_CAbsCong.IH(6)[rule_format, OF ctx inc]]])
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)"
      by (rule Task.An_CAppCong[OF An_CAppCong.IH(1)[rule_format, OF ctx inc] ann_DefEq_full[OF An_CAppCong.IH(2)[rule_format, OF ctx inc]] ann_DefEq_full[OF An_CAppCong.IH(3)[rule_format, OF ctx inc]] An_CAppCong.IH(4)[rule_format, OF ctx inc] An_CAppCong.IH(5)[rule_format, OF ctx inc] ann_DefEq_full[OF An_CAppCong.IH(6)[rule_format, OF ctx inc]]])
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_CPiSnd g1 g2 g3) (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
      by (rule Task.An_CPiSnd[OF An_CPiSnd.IH(1)[rule_format, OF ctx inc] ann_DefEq_full[OF An_CPiSnd.IH(2)[rule_format, OF ctx inc]] ann_DefEq_full[OF An_CPiSnd.IH(3)[rule_format, OF ctx inc]]])
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_Cast g1 g2) b b'"
      by (rule Task.An_Cast[OF An_Cast.IH(1)[rule_format, OF ctx inc] An_Cast.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "AnnCtx H" and inc: "set G \<subseteq> set H"
    show "AnnDefEq H D (g_IsoSnd g) A B"
      by (rule Task.An_IsoSnd[OF An_IsoSnd.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case An_Empty
  show ?case by simp
next
  case (An_ConsTm G A x)
  show ?case by simp
next
  case (An_ConsCo G phi c)
  show ?case by simp
next
  case An_Sig_Empty
  show ?case by simp
next
  case (An_Sig_ConsAx sg A a F)
  show ?case by simp
qed

lemmas ann_PropWff_weaken = ann_weakening(1)[rule_format]
lemmas ann_Typing_weaken = ann_weakening(2)[rule_format]
lemmas ann_Iso_weaken = ann_weakening(3)[rule_format]
lemmas ann_DefEq_weaken = ann_weakening(4)[rule_format]

lemma ann_binding_formation:
  assumes ctx: "AnnCtx G" and bound: "binds x t G"
  shows "case t of Tm A \<Rightarrow> AnnTyping G A a_Star | Co p \<Rightarrow> AnnPropWff G p"
  using ctx bound
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons xt G)
  obtain y u where xt: "xt = (y,u)" by (cases xt)
  from Cons.prems(1) have "AnnCtx ((y,u) # G)" unfolding xt .
  then have head:
    "AnnCtx G \<and> (case u of Tm A \<Rightarrow> AnnTyping G A a_Star | Co p \<Rightarrow> AnnPropWff G p)"
    by (cases rule: AnnCtx.cases) auto
  have "case t of Tm A \<Rightarrow> AnnTyping G A a_Star | Co p \<Rightarrow> AnnPropWff G p"
  proof (cases "binds x t G")
    case True
    from Cons.IH True head show ?thesis by blast
  next
    case False
    with Cons.prems(2) have "t = u" by (simp add: xt)
    with head show ?thesis by simp
  qed
  moreover have "set G \<subseteq> set (xt # G)" by auto
  ultimately show ?case using Cons.prems(1)
    by (cases t) (auto intro: ann_Typing_weaken ann_PropWff_weaken)
qed

inductive_cases ann_unique_An_StarE: "AnnTyping G a_Star T"
inductive_cases ann_unique_An_VarE: "AnnTyping G (a_Var_f x) T"
inductive_cases ann_unique_An_PiE: "AnnTyping G (a_Pi rho A B) T"
inductive_cases ann_unique_An_AbsE: "AnnTyping G (a_Abs rho A a) T"
inductive_cases ann_unique_An_AppE: "AnnTyping G (a_App b rho a) T"
inductive_cases ann_unique_An_ConvE: "AnnTyping G (a_Conv a g) T"
inductive_cases ann_unique_An_CPiE: "AnnTyping G (a_CPi phi B) T"
inductive_cases ann_unique_An_CAbsE: "AnnTyping G (a_CAbs phi a) T"
inductive_cases ann_unique_An_CAppE: "AnnTyping G (a_CApp a1 g) T"
inductive_cases ann_unique_An_FamE: "AnnTyping G (a_Fam F) T"
inductive_cases ann_unique_An_PropCongE: "AnnIso G D' (g_EqCong g1 A g2) u v"
inductive_cases ann_unique_An_CPiFstE: "AnnIso G D' (g_CPiFst g) u v"
inductive_cases ann_unique_An_IsoSymE: "AnnIso G D' (g_Sym g) u v"
inductive_cases ann_unique_An_IsoConvE: "AnnIso G D' (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) u v"
inductive_cases ann_unique_An_AssnE: "AnnDefEq G D' (g_Var_f c) u v"
inductive_cases ann_unique_An_ReflE: "AnnDefEq G D' (g_Refl a) u v"
inductive_cases ann_unique_An_EraseEqE: "AnnDefEq G D' (g_Refl2 a b g) u v"
inductive_cases ann_unique_An_SymE: "AnnDefEq G D' (g_Sym g) u v"
inductive_cases ann_unique_An_TransE: "AnnDefEq G D' (g_Trans g1 g2) u v"
inductive_cases ann_unique_An_BetaE: "AnnDefEq G D' (g_Beta a1 a2) u v"
inductive_cases ann_unique_An_PiCongE: "AnnDefEq G D' (g_PiCong rho g1 g2) u v"
inductive_cases ann_unique_An_AbsCongE: "AnnDefEq G D' (g_AbsCong rho g1 g2) u v"
inductive_cases ann_unique_An_AppCongE: "AnnDefEq G D' (g_AppCong g1 rho g2) u v"
inductive_cases ann_unique_An_PiFstE: "AnnDefEq G D' (g_PiFst g) u v"
inductive_cases ann_unique_An_PiSndE: "AnnDefEq G D' (g_PiSnd g1 g2) u v"
inductive_cases ann_unique_An_CPiCongE: "AnnDefEq G D' (g_CPiCong g1 g3) u v"
inductive_cases ann_unique_An_CAbsCongE: "AnnDefEq G D' (g_CAbsCong g1 g3 g4) u v"
inductive_cases ann_unique_An_CAppCongE: "AnnDefEq G D' (g_CAppCong g1 g2 g3) u v"
inductive_cases ann_unique_An_CPiSndE: "AnnDefEq G D' (g_CPiSnd g1 g2 g3) u v"
inductive_cases ann_unique_An_CastE: "AnnDefEq G D' (g_Cast g1 g2) u v"
inductive_cases ann_unique_An_IsoSndE: "AnnDefEq G D' (g_IsoSnd g) u v"

lemma ann_outputs_unique:
  "AnnPropWff G1 p \<Longrightarrow> True"
  "AnnTyping G2 a A \<Longrightarrow> \<forall>A'. AnnTyping G2 a A' \<longrightarrow> A = A'"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow>
    \<forall>D' p1' p2'. AnnIso G3 D' g3 p1' p2' \<longrightarrow> p1 = p1' \<and> p2 = p2'"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow>
    \<forall>D' a4' b4'. AnnDefEq G4 D' g4 a4' b4' \<longrightarrow> a4 = a4' \<and> b4 = b4'"
  "AnnCtx G5 \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case by simp
next
  case (An_Star G)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G a_Star T"
    from compare have
      resultT: "T = a_Star"
      by (elim ann_unique_An_StarE; simp; blast)
    show "a_Star = T"
      using resultT  by simp
  qed
next
  case (An_Var G x A)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_Var_f x) T"
    from compare obtain A_other where
      resultT: "T = A_other" and
      binding: "binds x (Tm A_other) G"
      by (elim ann_unique_An_VarE; simp; blast)
    have same_binding: "Tm A = Tm A_other"
      by (rule ann_binding_unique[OF An_Var.hyps(1,2) binding])
    show "A = T"
      using resultT same_binding by simp
  qed
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_Pi rho A B) T"
    from compare have
      resultT: "T = a_Star"
      by (elim ann_unique_An_PiE; simp; blast)
    show "a_Star = T"
      using resultT  by simp
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_Abs rho A a) T"
    from compare obtain L_other B_other where
      resultT: "T = a_Pi rho A B_other" and
      other2: "\<forall>x. (\<not> (x |\<in>| L_other)) \<longrightarrow> (AnnTyping ([(x, (Tm A))] @ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B_other (a_Var_f x)))"
      by (elim ann_unique_An_AbsE; simp; blast)
    have bodies: "B = B_other"
    proof (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnTyping ([(x, Tm A)] @ G) (open_tm_wrt_tm a (a_Var_f x))
          (open_tm_wrt_tm B_other (a_Var_f x))"
        using other2[THEN spec, of x] fresh by simp
      have unique: "\<forall>T'. AnnTyping ([(x, Tm A)] @ G) (open_tm_wrt_tm a (a_Var_f x)) T'
          \<longrightarrow> open_tm_wrt_tm B (a_Var_f x) = T'"
        using An_Abs.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm B_other (a_Var_f x)"
        by (rule unique[THEN spec, THEN mp, OF typed])
    qed
    show "a_Pi rho A B = T"
      using resultT bodies by simp
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_App b rho a) T"
    from compare obtain A_other B_other where
      resultT: "T = open_tm_wrt_tm B_other a" and
      other1: "AnnTyping G b (a_Pi rho A_other B_other)"
      by (elim ann_unique_An_AppE; simp; blast)
    have equal1: "a_Pi rho A B = a_Pi rho A_other B_other"
      by (rule An_App.IH(1)[THEN spec, THEN mp, OF other1])
    show "open_tm_wrt_tm B a = T"
      using resultT equal1 by simp
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_Conv a g) T"
    from compare obtain A_other B_other where
      resultT: "T = B_other" and
      other2: "AnnDefEq G (ctx_dom G) g A_other B_other"
      by (elim ann_unique_An_ConvE; simp; blast)
    have equal2: "A = A_other \<and> B = B_other"
      by (rule An_Conv.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "B = T"
      using resultT equal2 by simp
  qed
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_CPi phi B) T"
    from compare have
      resultT: "T = a_Star"
      by (elim ann_unique_An_CPiE; simp; blast)
    show "a_Star = T"
      using resultT  by simp
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_CAbs phi a) T"
    from compare obtain L_other B_other where
      resultT: "T = a_CPi phi B_other" and
      other2: "\<forall>c. (\<not> (c |\<in>| L_other)) \<longrightarrow> (AnnTyping ([(c, (Co phi))] @ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B_other (g_Var_f c)))"
      by (elim ann_unique_An_CAbsE; simp; blast)
    have bodies: "B = B_other"
    proof (rule open_co_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnTyping ([(x, Co phi)] @ G) (open_tm_wrt_co a (g_Var_f x))
          (open_tm_wrt_co B_other (g_Var_f x))"
        using other2[THEN spec, of x] fresh by simp
      have unique: "\<forall>T'. AnnTyping ([(x, Co phi)] @ G) (open_tm_wrt_co a (g_Var_f x)) T'
          \<longrightarrow> open_tm_wrt_co B (g_Var_f x) = T'"
        using An_CAbs.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_co B (g_Var_f x) = open_tm_wrt_co B_other (g_Var_f x)"
        by (rule unique[THEN spec, THEN mp, OF typed])
    qed
    show "a_CPi phi B = T"
      using resultT bodies by simp
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_CApp a1 g) T"
    from compare obtain a_other b_other A1_other B_other where
      resultT: "T = open_tm_wrt_co B_other g" and
      other1: "AnnTyping G a1 (a_CPi (Eq a_other b_other A1_other) B_other)"
      by (elim ann_unique_An_CAppE; simp; blast)
    have equal1: "a_CPi (Eq a b A1) B = a_CPi (Eq a_other b_other A1_other) B_other"
      by (rule An_CApp.IH(1)[THEN spec, THEN mp, OF other1])
    show "open_tm_wrt_co B g = T"
      using resultT equal1 by simp
  qed
next
  case (An_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix T assume compare: "AnnTyping G (a_Fam F) T"
    from compare obtain a_other A_other where
      resultT: "T = A_other" and
      binding: "binds F (Ax a_other A_other) an_toplevel"
      by (elim ann_unique_An_FamE; simp; blast)
    have same_type: "A = A_other"
      using An_Fam.hyps(2) binding by (simp add: an_toplevel_def)
    show "A = T"
      using resultT same_type by simp
  qed
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnIso G D' (g_EqCong g1 A g2) u v"
    from compare obtain A1_other A2_other B1_other B2_other where
      resultu: "u = Eq A1_other B1_other A" and
      resultv: "v = Eq A2_other B2_other A" and
      other1: "AnnDefEq G D' g1 A1_other A2_other" and
      other2: "AnnDefEq G D' g2 B1_other B2_other"
      by (elim ann_unique_An_PropCongE; simp; blast)
    have equal1: "A1 = A1_other \<and> A2 = A2_other"
      by (rule An_PropCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have equal2: "B1 = B1_other \<and> B2 = B2_other"
      by (rule An_PropCong.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "Eq A1 B1 A = u \<and> Eq A2 B2 A = v"
      using resultu resultv equal1 equal2 by simp
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnIso G D' (g_CPiFst g) u v"
    from compare obtain phi1_other A2_other phi2_other B2_other where
      resultu: "u = phi1_other" and
      resultv: "v = phi2_other" and
      other1: "AnnDefEq G D' g (a_CPi phi1_other A2_other) (a_CPi phi2_other B2_other)"
      by (elim ann_unique_An_CPiFstE; simp; blast)
    have equal1: "a_CPi phi1 A2 = a_CPi phi1_other A2_other \<and> a_CPi phi2 B2 = a_CPi phi2_other B2_other"
      by (rule An_CPiFst.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "phi1 = u \<and> phi2 = v"
      using resultu resultv equal1 by simp
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnIso G D' (g_Sym g) u v"
    from compare obtain phi1_other phi2_other where
      resultu: "u = phi2_other" and
      resultv: "v = phi1_other" and
      other1: "AnnIso G D' g phi1_other phi2_other"
      by (elim ann_unique_An_IsoSymE; simp; blast)
    have equal1: "phi1 = phi1_other \<and> phi2 = phi2_other"
      by (rule An_IsoSym.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "phi2 = u \<and> phi1 = v"
      using resultu resultv equal1 by simp
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnIso G D' (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) u v"
    from compare have resultu: "u = Eq a1 a2 A"
      by (elim ann_unique_An_IsoConvE; simp; blast)
    from compare have resultv: "v = Eq a1' a2' B"
      by (elim ann_unique_An_IsoConvE; simp; blast)
    show "Eq a1 a2 A = u \<and> Eq a1' a2' B = v"
      using resultu resultv  by simp
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Var_f c) u v"
    from compare obtain a_other b_other A_other where
      resultu: "u = a_other" and
      resultv: "v = b_other" and
      binding: "binds c (Co (Eq a_other b_other A_other)) G"
      by (elim ann_unique_An_AssnE; simp; blast)
    have same_binding: "Co (Eq a b A) = Co (Eq a_other b_other A_other)"
      by (rule ann_binding_unique[OF An_Assn.hyps(1,2) binding])
    show "a = u \<and> b = v"
      using resultu resultv same_binding by simp
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Refl a) u v"
    from compare have resultu: "u = a"
      by (elim ann_unique_An_ReflE; simp; blast)
    from compare have resultv: "v = a"
      by (elim ann_unique_An_ReflE; simp; blast)
    show "a = u \<and> a = v"
      using resultu resultv  by simp
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Refl2 a b g) u v"
    from compare have resultu: "u = a"
      by (elim ann_unique_An_EraseEqE; simp; blast)
    from compare have resultv: "v = b"
      by (elim ann_unique_An_EraseEqE; simp; blast)
    show "a = u \<and> b = v"
      using resultu resultv  by simp
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Sym g) u v"
    from compare obtain b_other a_other where
      resultu: "u = a_other" and
      resultv: "v = b_other" and
      other4: "AnnDefEq G D' g b_other a_other"
      by (elim ann_unique_An_SymE; simp; blast)
    have equal4: "b = b_other \<and> a = a_other"
      by (rule An_Sym.IH(4)[THEN spec, THEN spec, THEN spec, THEN mp, OF other4])
    show "a = u \<and> b = v"
      using resultu resultv equal4 by simp
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Trans g1 g2) u v"
    from compare obtain a_other a1_other b_other where
      resultu: "u = a_other" and
      resultv: "v = b_other" and
      other1: "AnnDefEq G D' g1 a_other a1_other" and
      other2: "AnnDefEq G D' g2 a1_other b_other"
      by (elim ann_unique_An_TransE; simp; blast)
    have equal1: "a = a_other \<and> a1 = a1_other"
      by (rule An_Trans.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have equal2: "a1 = a1_other \<and> b = b_other"
      by (rule An_Trans.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "a = u \<and> b = v"
      using resultu resultv equal1 equal2 by simp
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Beta a1 a2) u v"
    from compare have resultu: "u = a1"
      by (elim ann_unique_An_BetaE; simp; blast)
    from compare have resultv: "v = a2"
      by (elim ann_unique_An_BetaE; simp; blast)
    show "a1 = u \<and> a2 = v"
      using resultu resultv  by simp
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_PiCong rho g1 g2) u v"
    from compare obtain A1_other A2_other L_other B1_other B2_other B3_other where
      resultu: "u = a_Pi rho A1_other B1_other" and
      resultv: "v = a_Pi rho A2_other B3_other" and
      other1: "AnnDefEq G D' g1 A1_other A2_other" and
      other2: "\<forall>x. (\<not> (x |\<in>| L_other)) \<longrightarrow> (AnnDefEq ([(x, (Tm A1_other))] @ G) D' (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1_other (a_Var_f x)) (open_tm_wrt_tm B2_other (a_Var_f x)))" and
      transport: "\<forall>x. (\<not> (x |\<in>| L_other)) \<longrightarrow> ((open_tm_wrt_tm B3_other (a_Var_f x)) = (open_tm_wrt_tm B2_other (a_Conv (a_Var_f x) (g_Sym g1))))"
      by (elim ann_unique_An_PiCongE; simp; blast)
    have equal1: "A1 = A1_other \<and> A2 = A2_other"
      by (rule An_PiCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have opened_equal: "\<forall>x. x |\<notin>| (L |\<union>| L_other) \<longrightarrow>
        open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B1_other (a_Var_f x) \<and>
        open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm B2_other (a_Var_f x)"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnDefEq ([(x, Tm A1)] @ G) D' (open_co_wrt_tm g2 (a_Var_f x))
          (open_tm_wrt_tm B1_other (a_Var_f x)) (open_tm_wrt_tm B2_other (a_Var_f x))"
        using other2[THEN spec, of x] fresh equal1 by simp
      have unique: "\<forall>E a' b'. AnnDefEq ([(x, Tm A1)] @ G) E (open_co_wrt_tm g2 (a_Var_f x)) a' b'
        \<longrightarrow> open_tm_wrt_tm B1 (a_Var_f x) = a' \<and> open_tm_wrt_tm B2 (a_Var_f x) = b'"
        using An_PiCong.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B1_other (a_Var_f x) \<and>
            open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm B2_other (a_Var_f x)"
        by (rule unique[THEN spec, THEN spec, THEN spec, THEN mp, OF typed])
    qed
    have left: "B1 = B1_other"
      by (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have middle: "B2 = B2_other"
      by (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have right: "B3 = B3_other"
    proof (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      show "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B3_other (a_Var_f x)"
        using An_PiCong.hyps(2)[THEN spec, of x] transport[THEN spec, of x]
          fresh middle by simp
    qed
    show "a_Pi rho A1 B1 = u \<and> a_Pi rho A2 B3 = v"
      using resultu resultv equal1 left right by simp
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_AbsCong rho g1 g2) u v"
    from compare obtain A1_other A2_other L_other b1_other b2_other b3_other where
      resultu: "u = a_Abs rho A1_other b1_other" and
      resultv: "v = a_Abs rho A2_other b3_other" and
      other1: "AnnDefEq G D' g1 A1_other A2_other" and
      other2: "\<forall>x. (\<not> (x |\<in>| L_other)) \<longrightarrow> (AnnDefEq ([(x, (Tm A1_other))] @ G) D' (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1_other (a_Var_f x)) (open_tm_wrt_tm b2_other (a_Var_f x)))" and
      transport: "\<forall>x. (\<not> (x |\<in>| L_other)) \<longrightarrow> ((open_tm_wrt_tm b3_other (a_Var_f x)) = (open_tm_wrt_tm b2_other (a_Conv (a_Var_f x) (g_Sym g1))))"
      by (elim ann_unique_An_AbsCongE; simp; blast)
    have equal1: "A1 = A1_other \<and> A2 = A2_other"
      by (rule An_AbsCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have opened_equal: "\<forall>x. x |\<notin>| (L |\<union>| L_other) \<longrightarrow>
        open_tm_wrt_tm b1 (a_Var_f x) = open_tm_wrt_tm b1_other (a_Var_f x) \<and>
        open_tm_wrt_tm b2 (a_Var_f x) = open_tm_wrt_tm b2_other (a_Var_f x)"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnDefEq ([(x, Tm A1)] @ G) D' (open_co_wrt_tm g2 (a_Var_f x))
          (open_tm_wrt_tm b1_other (a_Var_f x)) (open_tm_wrt_tm b2_other (a_Var_f x))"
        using other2[THEN spec, of x] fresh equal1 by simp
      have unique: "\<forall>E a' b'. AnnDefEq ([(x, Tm A1)] @ G) E (open_co_wrt_tm g2 (a_Var_f x)) a' b'
        \<longrightarrow> open_tm_wrt_tm b1 (a_Var_f x) = a' \<and> open_tm_wrt_tm b2 (a_Var_f x) = b'"
        using An_AbsCong.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_tm b1 (a_Var_f x) = open_tm_wrt_tm b1_other (a_Var_f x) \<and>
            open_tm_wrt_tm b2 (a_Var_f x) = open_tm_wrt_tm b2_other (a_Var_f x)"
        by (rule unique[THEN spec, THEN spec, THEN spec, THEN mp, OF typed])
    qed
    have left: "b1 = b1_other"
      by (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have middle: "b2 = b2_other"
      by (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have right: "b3 = b3_other"
    proof (rule open_tm_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      show "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b3_other (a_Var_f x)"
        using An_AbsCong.hyps(2)[THEN spec, of x] transport[THEN spec, of x]
          fresh middle by simp
    qed
    show "a_Abs rho A1 b1 = u \<and> a_Abs rho A2 b3 = v"
      using resultu resultv equal1 left right by simp
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_AppCong g1 rho g2) u v"
    from compare obtain a1_other b1_other a2_other b2_other where
      resultu: "u = a_App a1_other rho a2_other" and
      resultv: "v = a_App b1_other rho b2_other" and
      other1: "AnnDefEq G D' g1 a1_other b1_other" and
      other2: "AnnDefEq G D' g2 a2_other b2_other"
      by (elim ann_unique_An_AppCongE; simp; blast)
    have equal1: "a1 = a1_other \<and> b1 = b1_other"
      by (rule An_AppCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have equal2: "a2 = a2_other \<and> b2 = b2_other"
      by (rule An_AppCong.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "a_App a1 rho a2 = u \<and> a_App b1 rho b2 = v"
      using resultu resultv equal1 equal2 by simp
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_PiFst g) u v"
    from compare obtain rho_other A1_other B1_other A2_other B2_other where
      resultu: "u = A1_other" and
      resultv: "v = A2_other" and
      other1: "AnnDefEq G D' g (a_Pi rho_other A1_other B1_other) (a_Pi rho_other A2_other B2_other)"
      by (elim ann_unique_An_PiFstE; simp; blast)
    have equal1: "a_Pi rho A1 B1 = a_Pi rho_other A1_other B1_other \<and> a_Pi rho A2 B2 = a_Pi rho_other A2_other B2_other"
      by (rule An_PiFst.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "A1 = u \<and> A2 = v"
      using resultu resultv equal1 by simp
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_PiSnd g1 g2) u v"
    from compare obtain rho_other A1_other B1_other A2_other B2_other a1_other a2_other where
      resultu: "u = open_tm_wrt_tm B1_other a1_other" and
      resultv: "v = open_tm_wrt_tm B2_other a2_other" and
      other1: "AnnDefEq G D' g1 (a_Pi rho_other A1_other B1_other) (a_Pi rho_other A2_other B2_other)" and
      other2: "AnnDefEq G D' g2 a1_other a2_other"
      by (elim ann_unique_An_PiSndE; simp; blast)
    have equal1: "a_Pi rho A1 B1 = a_Pi rho_other A1_other B1_other \<and> a_Pi rho A2 B2 = a_Pi rho_other A2_other B2_other"
      by (rule An_PiSnd.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have equal2: "a1 = a1_other \<and> a2 = a2_other"
      by (rule An_PiSnd.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "open_tm_wrt_tm B1 a1 = u \<and> open_tm_wrt_tm B2 a2 = v"
      using resultu resultv equal1 equal2 by simp
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_CPiCong g1 g3) u v"
    from compare obtain phi1_other phi2_other L_other B1_other B2_other B3_other where
      resultu: "u = a_CPi phi1_other B1_other" and
      resultv: "v = a_CPi phi2_other B3_other" and
      other1: "AnnIso G D' g1 phi1_other phi2_other" and
      other2: "\<forall>c. (\<not> (c |\<in>| L_other)) \<longrightarrow> (AnnDefEq ([(c, (Co phi1_other))] @ G) D' (open_co_wrt_co g3 (g_Var_f c)) (open_tm_wrt_co B1_other (g_Var_f c)) (open_tm_wrt_co B2_other (g_Var_f c)))" and
      transport: "\<forall>c. (\<not> (c |\<in>| L_other)) \<longrightarrow> ((open_tm_wrt_co B3_other (g_Var_f c)) = (open_tm_wrt_co B2_other (g_Cast (g_Var_f c) (g_Sym g1))))"
      by (elim ann_unique_An_CPiCongE; simp; blast)
    have equal1: "phi1 = phi1_other \<and> phi2 = phi2_other"
      by (rule An_CPiCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have opened_equal: "\<forall>x. x |\<notin>| (L |\<union>| L_other) \<longrightarrow>
        open_tm_wrt_co B1 (g_Var_f x) = open_tm_wrt_co B1_other (g_Var_f x) \<and>
        open_tm_wrt_co B2 (g_Var_f x) = open_tm_wrt_co B2_other (g_Var_f x)"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnDefEq ([(x, Co phi1)] @ G) D' (open_co_wrt_co g3 (g_Var_f x))
          (open_tm_wrt_co B1_other (g_Var_f x)) (open_tm_wrt_co B2_other (g_Var_f x))"
        using other2[THEN spec, of x] fresh equal1 by simp
      have unique: "\<forall>E a' b'. AnnDefEq ([(x, Co phi1)] @ G) E (open_co_wrt_co g3 (g_Var_f x)) a' b'
        \<longrightarrow> open_tm_wrt_co B1 (g_Var_f x) = a' \<and> open_tm_wrt_co B2 (g_Var_f x) = b'"
        using An_CPiCong.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_co B1 (g_Var_f x) = open_tm_wrt_co B1_other (g_Var_f x) \<and>
            open_tm_wrt_co B2 (g_Var_f x) = open_tm_wrt_co B2_other (g_Var_f x)"
        by (rule unique[THEN spec, THEN spec, THEN spec, THEN mp, OF typed])
    qed
    have left: "B1 = B1_other"
      by (rule open_co_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have middle: "B2 = B2_other"
      by (rule open_co_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have right: "B3 = B3_other"
    proof (rule open_co_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      show "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B3_other (g_Var_f x)"
        using An_CPiCong.hyps(2)[THEN spec, of x] transport[THEN spec, of x]
          fresh middle by simp
    qed
    show "a_CPi phi1 B1 = u \<and> a_CPi phi2 B3 = v"
      using resultu resultv equal1 left right by simp
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_CAbsCong g1 g3 g4) u v"
    from compare obtain phi1_other phi2_other L_other a1_other a2_other a3_other where
      resultu: "u = a_CAbs phi1_other a1_other" and
      resultv: "v = a_CAbs phi2_other a3_other" and
      other1: "AnnIso G D' g1 phi1_other phi2_other" and
      other2: "\<forall>c. (\<not> (c |\<in>| L_other)) \<longrightarrow> (AnnDefEq ([(c, (Co phi1_other))] @ G) D' (open_co_wrt_co g3 (g_Var_f c)) (open_tm_wrt_co a1_other (g_Var_f c)) (open_tm_wrt_co a2_other (g_Var_f c)))" and
      transport: "\<forall>c. (\<not> (c |\<in>| L_other)) \<longrightarrow> ((open_tm_wrt_co a3_other (g_Var_f c)) = (open_tm_wrt_co a2_other (g_Cast (g_Var_f c) (g_Sym g1))))"
      by (elim ann_unique_An_CAbsCongE; simp; blast)
    have equal1: "phi1 = phi1_other \<and> phi2 = phi2_other"
      by (rule An_CAbsCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    have opened_equal: "\<forall>x. x |\<notin>| (L |\<union>| L_other) \<longrightarrow>
        open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1_other (g_Var_f x) \<and>
        open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2_other (g_Var_f x)"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      have typed: "AnnDefEq ([(x, Co phi1)] @ G) D' (open_co_wrt_co g3 (g_Var_f x))
          (open_tm_wrt_co a1_other (g_Var_f x)) (open_tm_wrt_co a2_other (g_Var_f x))"
        using other2[THEN spec, of x] fresh equal1 by simp
      have unique: "\<forall>E a' b'. AnnDefEq ([(x, Co phi1)] @ G) E (open_co_wrt_co g3 (g_Var_f x)) a' b'
        \<longrightarrow> open_tm_wrt_co a1 (g_Var_f x) = a' \<and> open_tm_wrt_co a2 (g_Var_f x) = b'"
        using An_CAbsCong.IH(2)[THEN spec, of x] fresh by simp
      show "open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1_other (g_Var_f x) \<and>
            open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2_other (g_Var_f x)"
        by (rule unique[THEN spec, THEN spec, THEN spec, THEN mp, OF typed])
    qed
    have left: "a1 = a1_other"
      by (rule open_co_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have middle: "a2 = a2_other"
      by (rule open_co_cofinite_inj[where L="L |\<union>| L_other"])
         (use opened_equal in \<open>blast\<close>)
    have right: "a3 = a3_other"
    proof (rule open_co_cofinite_inj[where L="L |\<union>| L_other"], intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| L_other)"
      show "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a3_other (g_Var_f x)"
        using An_CAbsCong.hyps(2)[THEN spec, of x] transport[THEN spec, of x]
          fresh middle by simp
    qed
    show "a_CAbs phi1 a1 = u \<and> a_CAbs phi2 a3 = v"
      using resultu resultv equal1 left right by simp
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_CAppCong g1 g2 g3) u v"
    from compare obtain a1_other b1_other where
      resultu: "u = a_CApp a1_other g2" and
      resultv: "v = a_CApp b1_other g3" and
      other1: "AnnDefEq G D' g1 a1_other b1_other"
      by (elim ann_unique_An_CAppCongE; simp; blast)
    have equal1: "a1 = a1_other \<and> b1 = b1_other"
      by (rule An_CAppCong.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "a_CApp a1 g2 = u \<and> a_CApp b1 g3 = v"
      using resultu resultv equal1 by simp
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_CPiSnd g1 g2 g3) u v"
    from compare obtain a_other a_prime_other A_other B1_other b_other b_prime_other B_other B2_other where
      resultu: "u = open_tm_wrt_co B1_other g2" and
      resultv: "v = open_tm_wrt_co B2_other g3" and
      other1: "AnnDefEq G D' g1 (a_CPi (Eq a_other a_prime_other A_other) B1_other) (a_CPi (Eq b_other b_prime_other B_other) B2_other)"
      by (elim ann_unique_An_CPiSndE; simp; blast)
    have equal1: "a_CPi (Eq a a' A) B1 = a_CPi (Eq a_other a_prime_other A_other) B1_other \<and> a_CPi (Eq b b' B) B2 = a_CPi (Eq b_other b_prime_other B_other) B2_other"
      by (rule An_CPiSnd.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "open_tm_wrt_co B1 g2 = u \<and> open_tm_wrt_co B2 g3 = v"
      using resultu resultv equal1 by simp
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_Cast g1 g2) u v"
    from compare obtain a_other a_prime_other A_other b_other b_prime_other B_other where
      resultu: "u = b_other" and
      resultv: "v = b_prime_other" and
      other2: "AnnIso G D' g2 (Eq a_other a_prime_other A_other) (Eq b_other b_prime_other B_other)"
      by (elim ann_unique_An_CastE; simp; blast)
    have equal2: "Eq a a' A = Eq a_other a_prime_other A_other \<and> Eq b b' B = Eq b_other b_prime_other B_other"
      by (rule An_Cast.IH(2)[THEN spec, THEN spec, THEN spec, THEN mp, OF other2])
    show "b = u \<and> b' = v"
      using resultu resultv equal2 by simp
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix D' u v assume compare: "AnnDefEq G D' (g_IsoSnd g) u v"
    from compare obtain a_other a_prime_other A_other b_other b_prime_other B_other where
      resultu: "u = A_other" and
      resultv: "v = B_other" and
      other1: "AnnIso G D' g (Eq a_other a_prime_other A_other) (Eq b_other b_prime_other B_other)"
      by (elim ann_unique_An_IsoSndE; simp; blast)
    have equal1: "Eq a a' A = Eq a_other a_prime_other A_other \<and> Eq b b' B = Eq b_other b_prime_other B_other"
      by (rule An_IsoSnd.IH(1)[THEN spec, THEN spec, THEN spec, THEN mp, OF other1])
    show "A = u \<and> B = v"
      using resultu resultv equal1 by simp
  qed
next
  case An_Empty
  show ?case by simp
next
  case (An_ConsTm G A x)
  show ?case by simp
next
  case (An_ConsCo G phi c)
  show ?case by simp
next
  case An_Sig_Empty
  show ?case by simp
next
  case (An_Sig_ConsAx sg A a F)
  show ?case by simp
qed


lemmas ann_Typing_unique = ann_outputs_unique(2)[rule_format]
lemmas ann_Iso_unique = ann_outputs_unique(3)[rule_format]
lemmas ann_DefEq_unique = ann_outputs_unique(4)[rule_format]

lemma available_body_raw:
  assumes covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>E. (D |\<inter>| ctx_dom ([(x,t)] @ G)) |\<subseteq>| E \<longrightarrow> P x E)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> P x D'"
proof -
  have outer: "\<forall>t. t |\<in>| D \<and> t \<in> fst ` fset (fset_of_list G) \<longrightarrow> t |\<in>| D'"
    using covers by (simp add: fsubset_iff)
  have inner: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q x \<and> (\<forall>E. (\<forall>t. t |\<in>| D \<and> (t = x \<or> t \<in> fst ` fset (fset_of_list G))
      \<longrightarrow> t |\<in>| E) \<longrightarrow> P x E)"
    using body by (simp add: fsubset_iff)
  show ?thesis by (rule available_body[OF outer inner])
qed

lemma implicit_available:
  "PropWff G1 p \<Longrightarrow> True"
  "Typing G2 a A \<Longrightarrow> True"
  "Iso G3 D3 p1 p2 \<Longrightarrow>
    \<forall>D'. (D3 |\<inter>| ctx_dom G3) |\<subseteq>| D' \<longrightarrow> Iso G3 D' p1 p2"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow>
    \<forall>D'. (D4 |\<inter>| ctx_dom G4) |\<subseteq>| D' \<longrightarrow> DefEq G4 D' a4 b4 A4"
  "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case by simp
next
  case (E_Star G)
  show ?case by simp
next
  case (E_Var G x A)
  show ?case by simp
next
  case (E_Pi L A G B rho)
  show ?case by simp
next
  case (E_Abs L A G a B rho)
  show ?case by simp
next
  case (E_App G b A B a)
  show ?case by simp
next
  case (E_IApp G b A B a)
  show ?case by simp
next
  case (E_Conv G a A B)
  show ?case by simp
next
  case (E_CPi L phi G B)
  show ?case by simp
next
  case (E_CAbs L phi G a B)
  show ?case by simp
next
  case (E_CApp G a1 a b A B1)
  show ?case by simp
next
  case (E_Fam G F a A)
  show ?case by simp
next
  case (E_PropCong G D A1 A2 A B1 B2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "Iso G D' (Eq A1 B1 A) (Eq A2 B2 A)"
      by (rule Task.E_PropCong[OF E_PropCong.IH(1)[THEN spec, THEN mp, OF covers] E_PropCong.IH(2)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_IsoConv G D A B A1 A2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "Iso G D' (Eq A1 A2 A) (Eq A1 A2 B)"
      by (rule Task.E_IsoConv[OF E_IsoConv.IH(1)[THEN spec, THEN mp, OF covers] E_IsoConv.hyps(2) E_IsoConv.hyps(3)])
  qed
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "Iso G D' phi1 phi2"
      by (rule Task.E_CPiFst[OF E_CPiFst.IH(1)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    have "fst (c, Co (Eq a b A)) \<in> fst ` set G"
      using E_Assn.hyps(2) by (rule imageI)
    with covers E_Assn.hyps(3) have available: "c |\<in>| D'"
      by (auto simp: fsubset_iff fset_of_list.rep_eq)
    show "DefEq G D' a b A"
      by (rule Task.E_Assn[OF E_Assn.hyps(1) E_Assn.hyps(2) available])
  qed
next
  case (E_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a a A"
      by (rule Task.E_Refl[OF E_Refl.hyps(1)])
  qed
next
  case (E_Sym G D b a A)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a b A"
      by (rule Task.E_Sym[OF E_Sym.IH(1)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_Trans G D a a1 A b)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a b A"
      by (rule Task.E_Trans[OF E_Trans.IH(1)[THEN spec, THEN mp, OF covers] E_Trans.IH(2)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_Beta G a1 B a2 D)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a1 a2 B"
      by (rule Task.E_Beta[OF E_Beta.hyps(1) E_Beta.hyps(2) E_Beta.hyps(3)])
  qed
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    note body = available_body_raw[OF covers E_PiCong.IH(2)]
    show "DefEq G D' (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
      by (rule Task.E_PiCong[OF E_PiCong.IH(1)[THEN spec, THEN mp, OF covers] body E_PiCong.hyps(2) E_PiCong.hyps(3) E_PiCong.hyps(4)])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    note body = available_body_raw[OF covers E_AbsCong.IH(1)]
    show "DefEq G D' (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B)"
      by (rule Task.E_AbsCong[OF body E_AbsCong.hyps(1) ann_restrict_names[OF E_AbsCong.hyps(2), where M=D] ann_restrict_names[OF E_AbsCong.hyps(3), where M=D]])
  qed
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' (a_App a1 Rel a2) (a_App b1 Rel b2) (open_tm_wrt_tm B a2)"
      by (rule Task.E_AppCong[OF E_AppCong.IH(1)[THEN spec, THEN mp, OF covers] E_AppCong.IH(2)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_IAppCong G D a1 b1 A B a)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet) (open_tm_wrt_tm B a)"
      by (rule Task.E_IAppCong[OF E_IAppCong.IH(1)[THEN spec, THEN mp, OF covers] E_IAppCong.hyps(2)])
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' A1 A2 a_Star"
      by (rule Task.E_PiFst[OF E_PiFst.IH(1)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star"
      by (rule Task.E_PiSnd[OF E_PiSnd.IH(1)[THEN spec, THEN mp, OF covers] E_PiSnd.IH(2)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    note body = available_body_raw[OF covers E_CPiCong.IH(2)]
    show "DefEq G D' (a_CPi phi1 A) (a_CPi phi2 B) a_Star"
      by (rule Task.E_CPiCong[OF E_CPiCong.IH(1)[THEN spec, THEN mp, OF covers] body E_CPiCong.hyps(2) E_CPiCong.hyps(3) E_CPiCong.hyps(4)])
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    note body = available_body_raw[OF covers E_CAbsCong.IH(1)]
    show "DefEq G D' (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B)"
      by (rule Task.E_CAbsCong[OF body E_CAbsCong.hyps(1)])
  qed
next
  case (E_CAppCong G D a1 b1 a b A B)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv)"
      by (rule Task.E_CAppCong[OF E_CAppCong.IH(1)[THEN spec, THEN mp, OF covers] E_CAppCong.hyps(2)])
  qed
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star"
      by (rule Task.E_CPiSnd[OF E_CPiSnd.IH(1)[THEN spec, THEN mp, OF covers] E_CPiSnd.hyps(2) E_CPiSnd.hyps(3)])
  qed
next
  case (E_Cast G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a' b' A'"
      by (rule Task.E_Cast[OF E_Cast.IH(1)[THEN spec, THEN mp, OF covers] E_Cast.IH(2)[THEN spec, THEN mp, OF covers]])
  qed
next
  case (E_EqConv G D a b A B)
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' a b B"
      by (rule Task.E_EqConv[OF E_EqConv.IH(1)[THEN spec, THEN mp, OF covers] E_EqConv.hyps(2)])
  qed
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix D' assume covers: "(D |\<inter>| ctx_dom G) |\<subseteq>| D'"
    show "DefEq G D' A A' a_Star"
      by (rule Task.E_IsoSnd[OF E_IsoSnd.IH(1)[THEN spec, THEN mp, OF covers]])
  qed
next
  case E_Empty
  show ?case by simp
next
  case (E_ConsTm G A x)
  show ?case by simp
next
  case (E_ConsCo G phi c)
  show ?case by simp
qed

lemmas implicit_Iso_available = implicit_available(3)[rule_format]
lemmas implicit_DefEq_available = implicit_available(4)[rule_format]

lemma implicit_DefEq_full:
  "DefEq G D a b A \<Longrightarrow> DefEq G (ctx_dom G) a b A"
  by (erule implicit_DefEq_available) (simp add: fsubset_iff)

fun rename_brs :: "(nat \<Rightarrow> nat) \<Rightarrow> brs \<Rightarrow> brs"
  and rename_tm :: "(nat \<Rightarrow> nat) \<Rightarrow> tm \<Rightarrow> tm"
  and rename_constraint :: "(nat \<Rightarrow> nat) \<Rightarrow> f_constraint \<Rightarrow> f_constraint"
  and rename_co :: "(nat \<Rightarrow> nat) \<Rightarrow> co \<Rightarrow> co" where
  "rename_brs f (br_None) = (br_None)"
| "rename_brs f (br_One K a brs5) = (br_One K (rename_tm f a) (rename_brs f brs5))"
| "rename_tm f (a_Star) = (a_Star)"
| "rename_tm f (a_Var_b idx) = a_Var_b idx"
| "rename_tm f (a_Var_f x) = a_Var_f (f x)"
| "rename_tm f (a_Abs rho A b) = (a_Abs rho (rename_tm f A) (rename_tm f b))"
| "rename_tm f (a_UAbs rho b) = (a_UAbs rho (rename_tm f b))"
| "rename_tm f (a_App a rho b) = (a_App (rename_tm f a) rho (rename_tm f b))"
| "rename_tm f (a_Fam F) = (a_Fam F)"
| "rename_tm f (a_Const T) = (a_Const T)"
| "rename_tm f (a_Pi rho A B) = (a_Pi rho (rename_tm f A) (rename_tm f B))"
| "rename_tm f (a_Conv a g) = (a_Conv (rename_tm f a) (rename_co f g))"
| "rename_tm f (a_CPi phi B) = (a_CPi (rename_constraint f phi) (rename_tm f B))"
| "rename_tm f (a_CAbs phi b) = (a_CAbs (rename_constraint f phi) (rename_tm f b))"
| "rename_tm f (a_UCAbs b) = (a_UCAbs (rename_tm f b))"
| "rename_tm f (a_CApp a g) = (a_CApp (rename_tm f a) (rename_co f g))"
| "rename_tm f (a_Bullet) = (a_Bullet)"
| "rename_tm f (a_DataCon K) = (a_DataCon K)"
| "rename_tm f (a_Case a brs5) = (a_Case (rename_tm f a) (rename_brs f brs5))"
| "rename_constraint f (Eq a b A) = (Eq (rename_tm f a) (rename_tm f b) (rename_tm f A))"
| "rename_co f (g_Triv) = (g_Triv)"
| "rename_co f (g_Var_b idx) = (g_Var_b idx)"
| "rename_co f (g_Var_f c) = g_Var_f (f c)"
| "rename_co f (g_Beta a b) = (g_Beta (rename_tm f a) (rename_tm f b))"
| "rename_co f (g_Refl a) = (g_Refl (rename_tm f a))"
| "rename_co f (g_Refl2 a b g) = (g_Refl2 (rename_tm f a) (rename_tm f b) (rename_co f g))"
| "rename_co f (g_Sym g) = (g_Sym (rename_co f g))"
| "rename_co f (g_Trans g1 g2) = (g_Trans (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_PiCong rho g1 g2) = (g_PiCong rho (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_AbsCong rho g1 g2) = (g_AbsCong rho (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_AppCong g1 rho g2) = (g_AppCong (rename_co f g1) rho (rename_co f g2))"
| "rename_co f (g_PiFst g) = (g_PiFst (rename_co f g))"
| "rename_co f (g_CPiFst g) = (g_CPiFst (rename_co f g))"
| "rename_co f (g_IsoSnd g) = (g_IsoSnd (rename_co f g))"
| "rename_co f (g_PiSnd g1 g2) = (g_PiSnd (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_CPiCong g1 g3) = (g_CPiCong (rename_co f g1) (rename_co f g3))"
| "rename_co f (g_CAbsCong g1 g3 g4) = (g_CAbsCong (rename_co f g1) (rename_co f g3) (rename_co f g4))"
| "rename_co f (g_CAppCong g g1 g2) = (g_CAppCong (rename_co f g) (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_CPiSnd g g1 g2) = (g_CPiSnd (rename_co f g) (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_Cast g1 g2) = (g_Cast (rename_co f g1) (rename_co f g2))"
| "rename_co f (g_EqCong g1 A g2) = (g_EqCong (rename_co f g1) (rename_tm f A) (rename_co f g2))"
| "rename_co f (g_IsoConv phi1 phi2 g) = (g_IsoConv (rename_constraint f phi1) (rename_constraint f phi2) (rename_co f g))"
| "rename_co f (g_Eta a) = (g_Eta (rename_tm f a))"
| "rename_co f (g_Left g g') = (g_Left (rename_co f g) (rename_co f g'))"
| "rename_co f (g_Right g g') = (g_Right (rename_co f g) (rename_co f g'))"

lemma rename_open_tm_brs [simp]:
  "rename_brs f (open_brs_wrt_tm_rec k a b_brs) =
    open_brs_wrt_tm_rec k (rename_tm f a) (rename_brs f b_brs)"
and rename_open_tm_tm [simp]:
  "rename_tm f (open_tm_wrt_tm_rec k a b_tm) =
    open_tm_wrt_tm_rec k (rename_tm f a) (rename_tm f b_tm)"
and rename_open_tm_constraint [simp]:
  "rename_constraint f (open_constraint_wrt_tm_rec k a b_constraint) =
    open_constraint_wrt_tm_rec k (rename_tm f a) (rename_constraint f b_constraint)"
and rename_open_tm_co [simp]:
  "rename_co f (open_co_wrt_tm_rec k a b_co) =
    open_co_wrt_tm_rec k (rename_tm f a) (rename_co f b_co)"
  by (induction k a b_brs and k a b_tm and k a b_constraint and k a b_co
      rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto split: if_splits)

lemma rename_open_co_brs [simp]:
  "rename_brs f (open_brs_wrt_co_rec k g b_brs) =
    open_brs_wrt_co_rec k (rename_co f g) (rename_brs f b_brs)"
and rename_open_co_tm [simp]:
  "rename_tm f (open_tm_wrt_co_rec k g b_tm) =
    open_tm_wrt_co_rec k (rename_co f g) (rename_tm f b_tm)"
and rename_open_co_constraint [simp]:
  "rename_constraint f (open_constraint_wrt_co_rec k g b_constraint) =
    open_constraint_wrt_co_rec k (rename_co f g) (rename_constraint f b_constraint)"
and rename_open_co_co [simp]:
  "rename_co f (open_co_wrt_co_rec k g b_co) =
    open_co_wrt_co_rec k (rename_co f g) (rename_co f b_co)"
  by (induction k g b_brs and k g b_tm and k g b_constraint and k g b_co
      rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto split: if_splits)

lemma rename_erase_tm [simp]:
  "rename_tm f (erase_tm a) = erase_tm (rename_tm f a)"
and rename_erase_brs [simp]:
  "rename_brs f (erase_brs bs) = erase_brs (rename_brs f bs)"
and rename_erase_constraint [simp]:
  "rename_constraint f (erase_constraint p) = erase_constraint (rename_constraint f p)"
  by (induction a and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma rename_fv_co [simp]:
  "fv_tm_tm_co (rename_co f g) = f |`| fv_tm_tm_co g"
and rename_fv_brs [simp]:
  "fv_tm_tm_brs (rename_brs f bs) = f |`| fv_tm_tm_brs bs"
and rename_fv_tm [simp]:
  "fv_tm_tm_tm (rename_tm f a) = f |`| fv_tm_tm_tm a"
and rename_fv_constraint [simp]:
  "fv_tm_tm_constraint (rename_constraint f p) = f |`| fv_tm_tm_constraint p"
  by (induction g and bs and a and p rule: fv_tm_tm_co_fv_tm_tm_brs_fv_tm_tm_tm_fv_tm_tm_constraint.induct)
     (auto simp: fimage_funion)

lemma fmember_rename [simp]:
  "inj f \<Longrightarrow> (f x |\<in>| f |`| L) = (x |\<in>| L)"
  by (auto simp: inj_def)

lemma rename_all:
  assumes "surj f" "\<forall>x. P (f x)"
  shows "\<forall>y. P y"
proof
  fix y
  from assms(1) obtain x where "y = f x" unfolding surj_def by blast
  then show "P y" using assms(2)[THEN spec, of x] by simp
qed

lemma rename_cofinite:
  assumes "surj f" "\<forall>x. x |\<notin>| L \<longrightarrow> P (f x)"
  shows "\<forall>y. y |\<notin>| f |`| L \<longrightarrow> P y"
proof (intro allI impI)
  fix y
  assume fresh: "y |\<notin>| f |`| L"
  from assms(1) obtain x where y: "y = f x" unfolding surj_def by blast
  with fresh have "x |\<notin>| L" by auto
  then show "P y" using assms(2)[THEN spec, of x] by (simp add: y)
qed

lemma rename_RhoCheck:
  assumes "RhoCheck rho x a" "inj f"
  shows "RhoCheck rho (f x) (rename_tm f a)"
  using assms(1)
proof (cases rule: RhoCheck.cases)
  case Rho_Rel
  then show ?thesis by (simp add: Task.Rho_Rel)
next
  case Rho_IrrRel
  have "f x |\<notin>| f |`| fv_tm_tm_tm a"
    by (subst fmember_rename[OF assms(2)]) (use Rho_IrrRel in \<open>simp\<close>)
  then have "f x |\<notin>| fv_tm_tm_tm (rename_tm f a)" by simp
  with Rho_IrrRel show ?thesis by (auto intro: Task.Rho_IrrRel)
qed

fun rename_sort where
  "rename_sort f (Tm a) = Tm (rename_tm f a)"
| "rename_sort f (Co p) = Co (rename_constraint f p)"

definition rename_context where
  "rename_context f G = map (map_prod f (rename_sort f)) G"

lemma rename_context_simps [simp]:
  "rename_context f [] = []"
  "rename_context f ((x,t) # G) = (f x, rename_sort f t) # rename_context f G"
  "ctx_dom (rename_context f G) = f |`| ctx_dom G"
  by (auto simp: rename_context_def list.map_comp comp_def split_beta)

lemma rename_context_image [simp]:
  "fst |`| fset_of_list (rename_context f G) = (f \<circ> fst) |`| fset_of_list G"
  by (auto simp: rename_context_def list.map_comp comp_def split_beta)

lemma binds_rename:
  "binds x t G \<Longrightarrow> binds (f x) (rename_sort f t) (rename_context f G)"
  by (auto simp: rename_context_def intro!: image_eqI)

lemma rename_erase_sort [simp]:
  "rename_sort f (erase_sort t) = erase_sort (rename_sort f t)"
  by (cases t) simp_all

lemma rename_erase_context:
  "rename_context f (erase_context G) = erase_context (rename_context f G)"
  by (induction G) (auto split: prod.splits f_sort.splits)

lemma rename_Fix [simp]:
  "rename_tm f FixTy = FixTy"
  "rename_tm f FixDef = FixDef"
  by (simp_all add: FixTy_def FixDef_def)

lemma rename_Ann_sig_bind:
  "binds F (Ax a A) an_toplevel \<Longrightarrow> binds F (Ax (rename_tm f a) (rename_tm f A)) an_toplevel"
  by (simp add: an_toplevel_def)

lemma rename_sig_bind:
  "binds F (Ax a A) toplevel \<Longrightarrow> binds F (Ax (rename_tm f a) (rename_tm f A)) toplevel"
  by (simp add: an_toplevel_def toplevel_def erase_sig_def)
lemma rename_lc:
  assumes onto: "surj f"
  shows "lc_constraint p \<Longrightarrow> lc_constraint (rename_constraint f p)"
    and "lc_co g \<Longrightarrow> lc_co (rename_co f g)"
    and "lc_brs bs \<Longrightarrow> lc_brs (rename_brs f bs)"
    and "lc_tm a \<Longrightarrow> lc_tm (rename_tm f a)"
proof (induction p and g and bs and a rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts)
  case lc_Eq
  then show ?case by (auto intro: Task.lc_Eq)
next
  case lc_g_Triv
  then show ?case by (auto intro: Task.lc_g_Triv)
next
  case lc_g_Var_f
  then show ?case by (auto intro: Task.lc_g_Var_f)
next
  case lc_g_Beta
  then show ?case by (auto intro: Task.lc_g_Beta)
next
  case lc_g_Refl
  then show ?case by (auto intro: Task.lc_g_Refl)
next
  case lc_g_Refl2
  then show ?case by (auto intro: Task.lc_g_Refl2)
next
  case lc_g_Sym
  then show ?case by (auto intro: Task.lc_g_Sym)
next
  case lc_g_Trans
  then show ?case by (auto intro: Task.lc_g_Trans)
next
  case lc_g_PiCong
  show ?case
    apply (simp only: rename_co.simps)
    apply (rule Task.lc_g_PiCong)
    using lc_g_PiCong.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_g_PiCong.IH(2) by simp
next
  case lc_g_AbsCong
  show ?case
    apply (simp only: rename_co.simps)
    apply (rule Task.lc_g_AbsCong)
    using lc_g_AbsCong.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_g_AbsCong.IH(2) by simp
next
  case lc_g_AppCong
  then show ?case by (auto intro: Task.lc_g_AppCong)
next
  case lc_g_PiFst
  then show ?case by (auto intro: Task.lc_g_PiFst)
next
  case lc_g_CPiFst
  then show ?case by (auto intro: Task.lc_g_CPiFst)
next
  case lc_g_IsoSnd
  then show ?case by (auto intro: Task.lc_g_IsoSnd)
next
  case lc_g_PiSnd
  then show ?case by (auto intro: Task.lc_g_PiSnd)
next
  case lc_g_CPiCong
  show ?case
    apply (simp only: rename_co.simps)
    apply (rule Task.lc_g_CPiCong)
    using lc_g_CPiCong.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_g_CPiCong.IH(2) by simp
next
  case lc_g_CAbsCong
  show ?case
    apply (simp only: rename_co.simps)
    apply (rule Task.lc_g_CAbsCong)
    using lc_g_CAbsCong.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_g_CAbsCong.IH(2) apply simp
    using lc_g_CAbsCong.IH(3) by assumption
next
  case lc_g_CAppCong
  then show ?case by (auto intro: Task.lc_g_CAppCong)
next
  case lc_g_CPiSnd
  then show ?case by (auto intro: Task.lc_g_CPiSnd)
next
  case lc_g_Cast
  then show ?case by (auto intro: Task.lc_g_Cast)
next
  case lc_g_EqCong
  then show ?case by (auto intro: Task.lc_g_EqCong)
next
  case lc_g_IsoConv
  then show ?case by (auto intro: Task.lc_g_IsoConv)
next
  case lc_g_Eta
  then show ?case by (auto intro: Task.lc_g_Eta)
next
  case lc_g_Left
  then show ?case by (auto intro: Task.lc_g_Left)
next
  case lc_g_Right
  then show ?case by (auto intro: Task.lc_g_Right)
next
  case lc_br_None
  then show ?case by (auto intro: Task.lc_br_None)
next
  case lc_br_One
  then show ?case by (auto intro: Task.lc_br_One)
next
  case lc_a_Star
  then show ?case by (auto intro: Task.lc_a_Star)
next
  case lc_a_Var_f
  then show ?case by (auto intro: Task.lc_a_Var_f)
next
  case lc_a_Abs
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_Abs)
    using lc_a_Abs.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_a_Abs.IH(2) by simp
next
  case lc_a_UAbs
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_UAbs)
    apply (rule rename_all[OF onto])
    using lc_a_UAbs.IH(1) by simp
next
  case lc_a_App
  then show ?case by (auto intro: Task.lc_a_App)
next
  case lc_a_Fam
  then show ?case by (auto intro: Task.lc_a_Fam)
next
  case lc_a_Const
  then show ?case by (auto intro: Task.lc_a_Const)
next
  case lc_a_Pi
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_Pi)
    using lc_a_Pi.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_a_Pi.IH(2) by simp
next
  case lc_a_Conv
  then show ?case by (auto intro: Task.lc_a_Conv)
next
  case lc_a_CPi
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_CPi)
    using lc_a_CPi.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_a_CPi.IH(2) by simp
next
  case lc_a_CAbs
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_CAbs)
    using lc_a_CAbs.IH(1) apply assumption
    apply (rule rename_all[OF onto])
    using lc_a_CAbs.IH(2) by simp
next
  case lc_a_UCAbs
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.lc_a_UCAbs)
    apply (rule rename_all[OF onto])
    using lc_a_UCAbs.IH(1) by simp
next
  case lc_a_CApp
  then show ?case by (auto intro: Task.lc_a_CApp)
next
  case lc_a_Bullet
  then show ?case by (auto intro: Task.lc_a_Bullet)
next
  case lc_a_DataCon
  then show ?case by (auto intro: Task.lc_a_DataCon)
next
  case lc_a_Case
  then show ?case by (auto intro: Task.lc_a_Case)
qed

lemma rename_values:
  assumes onto: "surj f"
  shows "CoercedValue a \<Longrightarrow> CoercedValue (rename_tm f a)"
    and "Value b \<Longrightarrow> Value (rename_tm f b)"
    and "value_type c \<Longrightarrow> value_type (rename_tm f c)"
proof (induction a and b and c rule: CoercedValue_Value_value_type.inducts)
  case CV
  show ?case using CV  by (auto intro: Task.CV)
next
  case CC
  show ?case using CC rename_lc(2)[OF onto CC.hyps(1)] by (auto intro: Task.CC)
next
  case Value_Star
  show ?case using Value_Star  by (auto intro: Task.Value_Star)
next
  case Value_Pi
  show ?case using Value_Pi rename_lc(4)[OF onto Value_Pi.hyps(1)] rename_lc(4)[OF onto Value_Pi.hyps(2)] by (auto intro: Task.Value_Pi)
next
  case Value_CPi
  show ?case using Value_CPi rename_lc(1)[OF onto Value_CPi.hyps(1)] rename_lc(4)[OF onto Value_CPi.hyps(2)] by (auto intro: Task.Value_CPi)
next
  case Value_AbsRel
  show ?case using Value_AbsRel rename_lc(4)[OF onto Value_AbsRel.hyps(1)] rename_lc(4)[OF onto Value_AbsRel.hyps(2)] by (auto intro: Task.Value_AbsRel)
next
  case Value_UAbsRel
  show ?case using Value_UAbsRel rename_lc(4)[OF onto Value_UAbsRel.hyps(1)] by (auto intro: Task.Value_UAbsRel)
next
  case (Value_UAbsIrrel L a)
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.Value_UAbsIrrel)
    apply (rule rename_cofinite[OF onto, where L=L])
    using Value_UAbsIrrel.IH by simp
next
  case (Value_AbsIrrel A L a)
  show ?case
    apply (simp only: rename_tm.simps)
    apply (rule Task.Value_AbsIrrel)
    using Value_AbsIrrel.hyps(1) apply (rule rename_lc(4)[OF onto])
    apply (rule rename_cofinite[OF onto, where L=L])
    using Value_AbsIrrel.IH by simp
next
  case Value_CAbs
  show ?case using Value_CAbs rename_lc(1)[OF onto Value_CAbs.hyps(1)] rename_lc(4)[OF onto Value_CAbs.hyps(2)] by (auto intro: Task.Value_CAbs)
next
  case Value_UCAbs
  show ?case using Value_UCAbs rename_lc(4)[OF onto Value_UCAbs.hyps(1)] by (auto intro: Task.Value_UCAbs)
next
  case value_type_Star
  show ?case using value_type_Star  by (auto intro: Task.value_type_Star)
next
  case value_type_Pi
  show ?case using value_type_Pi rename_lc(4)[OF onto value_type_Pi.hyps(1)] rename_lc(4)[OF onto value_type_Pi.hyps(2)] by (auto intro: Task.value_type_Pi)
next
  case value_type_CPi
  show ?case using value_type_CPi rename_lc(1)[OF onto value_type_CPi.hyps(1)] rename_lc(4)[OF onto value_type_CPi.hyps(2)] by (auto intro: Task.value_type_CPi)
qed

lemma rename_Beta:
  assumes step: "Beta a b" and onto: "surj f"
  shows "Beta (rename_tm f a) (rename_tm f b)"
  using step
proof (cases rule: Beta.cases)
  case Beta_AppAbs
  then show ?thesis
    using rename_lc(4)[OF onto Beta_AppAbs(3)] rename_values(2)[OF onto Beta_AppAbs(4)]
    by (auto intro: Task.Beta_AppAbs)
next
  case Beta_CAppCAbs
  then show ?thesis using rename_lc(4)[OF onto Beta_CAppCAbs(3)]
    by (auto intro: Task.Beta_CAppCAbs)
next
  case Beta_Axiom
  show ?thesis
    using Beta_Axiom rename_sig_bind[OF Beta_Axiom(2), where f=f]
    by (auto intro: Task.Beta_Axiom)
qed
lemma rename_erase_eq:
  "erase_tm a = erase_tm b \<Longrightarrow> erase_tm (rename_tm f a) = erase_tm (rename_tm f b)"
  by (simp only: rename_erase_tm[symmetric])

lemma rename_Rho_body:
  assumes onto: "surj f" and injective: "inj f"
    and check: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "\<forall>y. y |\<notin>| f |`| L \<longrightarrow>
    RhoCheck rho y (erase_tm (open_tm_wrt_tm (rename_tm f a) (a_Var_f y)))"
proof (rule rename_cofinite[OF onto], intro allI impI)
  fix x assume fresh: "x |\<notin>| L"
  have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    using check[rule_format, OF fresh] .
  show "RhoCheck rho (f x) (erase_tm (open_tm_wrt_tm (rename_tm f a) (a_Var_f (f x))))"
    using rename_RhoCheck[OF old injective] by simp
qed

lemma rename_transport_tm:
  assumes onto: "surj f"
    and transport: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g))"
  shows "\<forall>y. y |\<notin>| f |`| L \<longrightarrow>
    open_tm_wrt_tm (rename_tm f B3) (a_Var_f y) =
    open_tm_wrt_tm (rename_tm f B2) (a_Conv (a_Var_f y) (g_Sym (rename_co f g)))"
proof (rule rename_cofinite[OF onto], intro allI impI)
  fix x assume fresh: "x |\<notin>| L"
  show "open_tm_wrt_tm (rename_tm f B3) (a_Var_f (f x)) =
    open_tm_wrt_tm (rename_tm f B2) (a_Conv (a_Var_f (f x)) (g_Sym (rename_co f g)))"
    using arg_cong[OF transport[rule_format, OF fresh], of "rename_tm f"] by simp
qed

lemma rename_transport_co:
  assumes onto: "surj f"
    and transport: "\<forall>c. c |\<notin>| L \<longrightarrow>
      open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g))"
  shows "\<forall>d. d |\<notin>| f |`| L \<longrightarrow>
    open_tm_wrt_co (rename_tm f B3) (g_Var_f d) =
    open_tm_wrt_co (rename_tm f B2) (g_Cast (g_Var_f d) (g_Sym (rename_co f g)))"
proof (rule rename_cofinite[OF onto], intro allI impI)
  fix c assume fresh: "c |\<notin>| L"
  show "open_tm_wrt_co (rename_tm f B3) (g_Var_f (f c)) =
    open_tm_wrt_co (rename_tm f B2) (g_Cast (g_Var_f (f c)) (g_Sym (rename_co f g)))"
    using arg_cong[OF transport[rule_format, OF fresh], of "rename_tm f"] by simp
qed

lemma rename_annotated:
  assumes injective: "inj f" and onto: "surj f"
  shows "AnnPropWff G1 p \<Longrightarrow> AnnPropWff (rename_context f G1) (rename_constraint f p)"
    and "AnnTyping G2 a A \<Longrightarrow> AnnTyping (rename_context f G2) (rename_tm f a) (rename_tm f A)"
    and "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow>
      AnnIso (rename_context f G3) (f |`| D3) (rename_co f g3)
        (rename_constraint f p1) (rename_constraint f p2)"
    and "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow>
      AnnDefEq (rename_context f G4) (f |`| D4) (rename_co f g4) (rename_tm f a4) (rename_tm f b4)"
    and "AnnCtx G5 \<Longrightarrow> AnnCtx (rename_context f G5)"
    and "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Wff[where ?B.0="rename_tm f B"])
    using An_Wff.IH(1) apply simp
    using An_Wff.IH(2) apply simp
    using rename_erase_eq[OF An_Wff.hyps(3), where f=f] by simp
next
  case (An_Star G)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Star)
    using An_Star.IH(1) by simp
next
  case (An_Var G x A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Var)
    using An_Var.IH(1) apply simp
    using binds_rename[OF An_Var.hyps(2), where f=f] by simp
next
  case (An_Pi L A G B rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Pi[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_Pi.IH(1) apply simp
    using An_Pi.IH(2) by simp
next
  case (An_Abs G A L a B rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Abs[where ?L.0="f |`| L"])
    using An_Abs.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_Abs.IH(2) apply simp
    using rename_Rho_body[OF onto injective An_Abs.hyps(2)] by simp
next
  case (An_App G b rho A B a)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_App[where ?A.0="rename_tm f A"])
    using An_App.IH(1) apply simp
    using An_App.IH(2) by simp
next
  case (An_Conv G a A g B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Conv[where ?A.0="rename_tm f A"])
    using An_Conv.IH(1) apply simp
    using An_Conv.IH(2) apply simp
    using An_Conv.IH(3) by simp
next
  case (An_CPi G phi L B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CPi[where ?L.0="f |`| L"])
    using An_CPi.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_CPi.IH(2) by simp
next
  case (An_CAbs G phi L a B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CAbs[where ?L.0="f |`| L"])
    using An_CAbs.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_CAbs.IH(2) by simp
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CApp[where ?a.0="rename_tm f a" and ?b.0="rename_tm f b" and ?A1.0="rename_tm f A1"])
    using An_CApp.IH(1) apply simp
    using An_CApp.IH(2) by simp
next
  case (An_Fam G F a A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Fam[where ?a.0="rename_tm f a"])
    using An_Fam.IH(1) apply simp
    using rename_Ann_sig_bind[OF An_Fam.hyps(2), where f=f] apply simp
    using An_Fam.IH(2) by simp
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_PropCong)
    using An_PropCong.IH(1) apply simp
    using An_PropCong.IH(2) apply simp
    using An_PropCong.IH(3) apply simp
    using An_PropCong.IH(4) by simp
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CPiFst[where ?A2.0="rename_tm f A2" and ?B2.0="rename_tm f B2"])
    using An_CPiFst.IH(1) by simp
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_IsoSym)
    using An_IsoSym.IH(1) by simp
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_IsoConv)
    using An_IsoConv.IH(1) apply simp
    using An_IsoConv.IH(2) apply simp
    using An_IsoConv.IH(3) apply simp
    using rename_erase_eq[OF An_IsoConv.hyps(4), where f=f] apply simp
    using rename_erase_eq[OF An_IsoConv.hyps(5), where f=f] by simp
next
  case (An_Assn G c a b A D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Assn[where ?A.0="rename_tm f A"])
    using An_Assn.IH(1) apply simp
    using binds_rename[OF An_Assn.hyps(2), where f=f] apply simp
    using An_Assn.hyps(3) by (simp only: fmember_rename[OF injective])
next
  case (An_Refl G a A D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Refl[where ?A.0="rename_tm f A"])
    using An_Refl.IH(1) by simp
next
  case (An_EraseEq G a A b B g D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_EraseEq[where ?A.0="rename_tm f A" and ?B.0="rename_tm f B"])
    using An_EraseEq.IH(1) apply simp
    using An_EraseEq.IH(2) apply simp
    using rename_erase_eq[OF An_EraseEq.hyps(3), where f=f] apply simp
    using An_EraseEq.IH(3) by simp
next
  case (An_Sym G b B a A g1 D g)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Sym[where ?B.0="rename_tm f B" and ?A.0="rename_tm f A" and ?g1.0="rename_co f g1"])
    using An_Sym.IH(1) apply simp
    using An_Sym.IH(2) apply simp
    using An_Sym.IH(3) apply simp
    using An_Sym.IH(4) by simp
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Trans[where ?a1.0="rename_tm f a1" and ?A.0="rename_tm f A" and ?A1.0="rename_tm f A1" and ?g3.0="rename_co f g3"])
    using An_Trans.IH(1) apply simp
    using An_Trans.IH(2) apply simp
    using An_Trans.IH(3) apply simp
    using An_Trans.IH(4) apply simp
    using An_Trans.IH(5) by simp
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Beta[where ?B0.0="rename_tm f B0" and ?B1.0="rename_tm f B1"])
    using An_Beta.IH(1) apply simp
    using An_Beta.IH(2) apply simp
    using rename_erase_eq[OF An_Beta.hyps(3), where f=f] apply simp
    using rename_Beta[OF An_Beta.hyps(4) onto] by simp
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_PiCong[where ?L.0="f |`| L" and ?B2.0="rename_tm f B2"])
    using An_PiCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_PiCong.IH(2) apply simp
    using rename_transport_tm[OF onto An_PiCong.hyps(2)] apply simp
    using An_PiCong.IH(3) apply simp
    using An_PiCong.IH(4) apply simp
    using An_PiCong.IH(5) by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_AbsCong[where ?L.0="f |`| L" and ?b2.0="rename_tm f b2" and ?B.0="rename_tm f B"])
    using An_AbsCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_AbsCong.IH(2) apply simp
    using rename_transport_tm[OF onto An_AbsCong.hyps(2)] apply simp
    using An_AbsCong.IH(3) apply simp
    using An_AbsCong.IH(4) apply simp
    using rename_Rho_body[OF onto injective An_AbsCong.hyps(5)] apply simp
    using rename_Rho_body[OF onto injective An_AbsCong.hyps(6)] apply simp
    using An_AbsCong.IH(5) by simp
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_AppCong[where ?A.0="rename_tm f A" and ?B.0="rename_tm f B" and ?g3.0="rename_co f g3"])
    using An_AppCong.IH(1) apply simp
    using An_AppCong.IH(2) apply simp
    using An_AppCong.IH(3) apply simp
    using An_AppCong.IH(4) apply simp
    using An_AppCong.IH(5) by simp
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_PiFst[where ?rho.0="rho" and ?B1.0="rename_tm f B1" and ?B2.0="rename_tm f B2"])
    using An_PiFst.IH(1) by simp
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_PiSnd[where ?rho.0="rho" and ?A1.0="rename_tm f A1" and ?A2.0="rename_tm f A2"])
    using An_PiSnd.IH(1) apply simp
    using An_PiSnd.IH(2) apply simp
    using An_PiSnd.IH(3) apply simp
    using An_PiSnd.IH(4) by simp
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CPiCong[where ?L.0="f |`| L" and ?B2.0="rename_tm f B2"])
    using An_CPiCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_CPiCong.IH(2) apply simp
    using rename_transport_co[OF onto An_CPiCong.hyps(2)] apply simp
    using An_CPiCong.IH(3) apply simp
    using An_CPiCong.IH(4) apply simp
    using An_CPiCong.IH(5) by simp
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CAbsCong[where ?L.0="f |`| L" and ?a2.0="rename_tm f a2" and ?B1.0="rename_tm f B1" and ?B.0="rename_tm f B" and ?B2.0="rename_tm f B2"])
    using An_CAbsCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using An_CAbsCong.IH(2) apply simp
    using rename_transport_co[OF onto An_CAbsCong.hyps(2)] apply simp
    using An_CAbsCong.IH(3) apply simp
    using An_CAbsCong.IH(4) apply simp
    using An_CAbsCong.IH(5) apply simp
    using An_CAbsCong.IH(6) by simp
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CAppCong[where ?a2.0="rename_tm f a2" and ?b2.0="rename_tm f b2" and ?a3.0="rename_tm f a3" and ?b3.0="rename_tm f b3" and ?A.0="rename_tm f A" and ?B.0="rename_tm f B" and ?g4.0="rename_co f g4"])
    using An_CAppCong.IH(1) apply simp
    using An_CAppCong.IH(2) apply simp
    using An_CAppCong.IH(3) apply simp
    using An_CAppCong.IH(4) apply simp
    using An_CAppCong.IH(5) apply simp
    using An_CAppCong.IH(6) by simp
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_CPiSnd[where ?a.0="rename_tm f a" and ?a'.0="rename_tm f a'" and ?A.0="rename_tm f A" and ?b.0="rename_tm f b" and ?b'.0="rename_tm f b'" and ?B.0="rename_tm f B"])
    using An_CPiSnd.IH(1) apply simp
    using An_CPiSnd.IH(2) apply simp
    using An_CPiSnd.IH(3) by simp
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Cast[where ?a.0="rename_tm f a" and ?a'.0="rename_tm f a'" and ?A.0="rename_tm f A" and ?B.0="rename_tm f B"])
    using An_Cast.IH(1) apply simp
    using An_Cast.IH(2) by simp
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_IsoSnd[where ?a.0="rename_tm f a" and ?a'.0="rename_tm f a'" and ?b.0="rename_tm f b" and ?b'.0="rename_tm f b'"])
    using An_IsoSnd.IH(1) by simp
next
  case An_Empty
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_Empty)
    done
next
  case (An_ConsTm G A x)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_ConsTm[simplified append_Cons append_Nil])
    using An_ConsTm.IH(1) apply simp
    using An_ConsTm.IH(2) apply simp
    using An_ConsTm.hyps(3) by (simp only: rename_context_simps fmember_rename[OF injective]; simp)
next
  case (An_ConsCo G phi c)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.An_ConsCo[simplified append_Cons append_Nil])
    using An_ConsCo.IH(1) apply simp
    using An_ConsCo.IH(2) apply simp
    using An_ConsCo.hyps(3) by (simp only: rename_context_simps fmember_rename[OF injective]; simp)
next
  case An_Sig_Empty
  show ?case by simp
next
  case (An_Sig_ConsAx sg A a F)
  show ?case by simp
qed

lemmas rename_AnnPropWff = rename_annotated(1)
lemmas rename_AnnTyping = rename_annotated(2)
lemmas rename_AnnIso = rename_annotated(3)
lemmas rename_AnnDefEq = rename_annotated(4)
lemmas rename_AnnCtx = rename_annotated(5)
lemma rename_Rho_body_plain:
  assumes onto: "surj f" and injective: "inj f"
    and check: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
  shows "\<forall>y. y |\<notin>| f |`| L \<longrightarrow>
    RhoCheck rho y (open_tm_wrt_tm (rename_tm f a) (a_Var_f y))"
proof (rule rename_cofinite[OF onto], intro allI impI)
  fix x assume fresh: "x |\<notin>| L"
  have old: "RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
    using check[rule_format, OF fresh] .
  show "RhoCheck rho (f x) (open_tm_wrt_tm (rename_tm f a) (a_Var_f (f x)))"
    using rename_RhoCheck[OF old injective] by simp
qed

lemma rename_implicit:
  assumes injective: "inj f" and onto: "surj f"
  shows "PropWff G1 p \<Longrightarrow> PropWff (rename_context f G1) (rename_constraint f p)"
    and "Typing G2 a A \<Longrightarrow> Typing (rename_context f G2) (rename_tm f a) (rename_tm f A)"
    and "Iso G3 D3 p1 p2 \<Longrightarrow>
      Iso (rename_context f G3) (f |`| D3) (rename_constraint f p1) (rename_constraint f p2)"
    and "DefEq G4 D4 a4 b4 A4 \<Longrightarrow>
      DefEq (rename_context f G4) (f |`| D4) (rename_tm f a4) (rename_tm f b4) (rename_tm f A4)"
    and "Ctx G5 \<Longrightarrow> Ctx (rename_context f G5)"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Wff)
    using E_Wff.IH(1) apply simp
    using E_Wff.IH(2) apply simp
    using E_Wff.IH(3) by simp
next
  case (E_Star G)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Star)
    using E_Star.IH(1) by simp
next
  case (E_Var G x A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Var)
    using E_Var.IH(1) apply simp
    using binds_rename[OF E_Var.hyps(2), where f=f] by simp
next
  case (E_Pi L A G B rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Pi[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_Pi.IH(1) apply simp
    using E_Pi.IH(2) by simp
next
  case (E_Abs L A G a B rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Abs[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_Abs.IH(1) apply simp
    using E_Abs.IH(2) apply simp
    using rename_Rho_body_plain[OF onto injective E_Abs.hyps(2)] by simp
next
  case (E_App G b A B a)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_App[where ?A.0="rename_tm f A"])
    using E_App.IH(1) apply simp
    using E_App.IH(2) by simp
next
  case (E_IApp G b A B a)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_IApp[where ?A.0="rename_tm f A"])
    using E_IApp.IH(1) apply simp
    using E_IApp.IH(2) by simp
next
  case (E_Conv G a A B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Conv[where ?A.0="rename_tm f A"])
    using E_Conv.IH(1) apply simp
    using E_Conv.IH(2) apply simp
    using E_Conv.IH(3) by simp
next
  case (E_CPi L phi G B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CPi[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_CPi.IH(1) apply simp
    using E_CPi.IH(2) by simp
next
  case (E_CAbs L phi G a B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CAbs[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_CAbs.IH(1) apply simp
    using E_CAbs.IH(2) by simp
next
  case (E_CApp G a1 a b A B1)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CApp[where ?a.0="rename_tm f a" and ?b.0="rename_tm f b" and ?A.0="rename_tm f A"])
    using E_CApp.IH(1) apply simp
    using E_CApp.IH(2) by simp
next
  case (E_Fam G F a A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Fam[where ?a.0="rename_tm f a"])
    using E_Fam.IH(1) apply simp
    using rename_sig_bind[OF E_Fam.hyps(2), where f=f] apply simp
    using E_Fam.IH(2) by simp
next
  case (E_PropCong G D A1 A2 A B1 B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_PropCong)
    using E_PropCong.IH(1) apply simp
    using E_PropCong.IH(2) by simp
next
  case (E_IsoConv G D A B A1 A2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_IsoConv)
    using E_IsoConv.IH(1) apply simp
    using E_IsoConv.IH(2) apply simp
    using E_IsoConv.IH(3) by simp
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CPiFst[where ?B1.0="rename_tm f B1" and ?B2.0="rename_tm f B2"])
    using E_CPiFst.IH(1) by simp
next
  case (E_Assn G c a b A D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Assn[where ?c.0="f c"])
    using E_Assn.IH(1) apply simp
    using binds_rename[OF E_Assn.hyps(2), where f=f] apply simp
    using E_Assn.hyps(3) by (simp only: fmember_rename[OF injective])
next
  case (E_Refl G a A D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Refl)
    using E_Refl.IH(1) by simp
next
  case (E_Sym G D b a A)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Sym)
    using E_Sym.IH(1) by simp
next
  case (E_Trans G D a a1 A b)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Trans[where ?a1.0="rename_tm f a1"])
    using E_Trans.IH(1) apply simp
    using E_Trans.IH(2) by simp
next
  case (E_Beta G a1 B a2 D)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Beta)
    using E_Beta.IH(1) apply simp
    using E_Beta.IH(2) apply simp
    using rename_Beta[OF E_Beta.hyps(3) onto] by simp
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_PiCong[where ?L.0="f |`| L"])
    using E_PiCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_PiCong.IH(2) apply simp
    using E_PiCong.IH(3) apply simp
    using E_PiCong.IH(4) apply simp
    using E_PiCong.IH(5) by simp
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_AbsCong[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_AbsCong.IH(1) apply simp
    using E_AbsCong.IH(2) apply simp
    using rename_Rho_body_plain[OF onto injective E_AbsCong.hyps(2)] apply simp
    using rename_Rho_body_plain[OF onto injective E_AbsCong.hyps(3)] by simp
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_AppCong[where ?A.0="rename_tm f A"])
    using E_AppCong.IH(1) apply simp
    using E_AppCong.IH(2) by simp
next
  case (E_IAppCong G D a1 b1 A B a)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_IAppCong[where ?A.0="rename_tm f A"])
    using E_IAppCong.IH(1) apply simp
    using E_IAppCong.IH(2) by simp
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_PiFst[where ?rho.0="rho" and ?B1.0="rename_tm f B1" and ?B2.0="rename_tm f B2"])
    using E_PiFst.IH(1) by simp
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_PiSnd[where ?rho.0="rho" and ?A1.0="rename_tm f A1" and ?A2.0="rename_tm f A2"])
    using E_PiSnd.IH(1) apply simp
    using E_PiSnd.IH(2) by simp
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CPiCong[where ?L.0="f |`| L"])
    using E_CPiCong.IH(1) apply simp
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_CPiCong.IH(2) apply simp
    using E_CPiCong.IH(3) apply simp
    using E_CPiCong.IH(4) apply simp
    using E_CPiCong.IH(5) by simp
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CAbsCong[where ?L.0="f |`| L"])
    apply (rule rename_cofinite[OF onto, where L=L])
    using E_CAbsCong.IH(1) apply simp
    using E_CAbsCong.IH(2) by simp
next
  case (E_CAppCong G D a1 b1 a b A B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CAppCong[where ?a.0="rename_tm f a" and ?b.0="rename_tm f b" and ?A.0="rename_tm f A"])
    using E_CAppCong.IH(1) apply simp
    using E_CAppCong.IH(2) by simp
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_CPiSnd[where ?a1.0="rename_tm f a1" and ?a2.0="rename_tm f a2" and ?A.0="rename_tm f A" and ?a1'.0="rename_tm f a1'" and ?a2'.0="rename_tm f a2'" and ?A'.0="rename_tm f A'"])
    using E_CPiSnd.IH(1) apply simp
    using E_CPiSnd.IH(2) apply simp
    using E_CPiSnd.IH(3) by simp
next
  case (E_Cast G D a b A a' b' A')
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Cast[where ?a.0="rename_tm f a" and ?b.0="rename_tm f b" and ?A.0="rename_tm f A"])
    using E_Cast.IH(1) apply simp
    using E_Cast.IH(2) by simp
next
  case (E_EqConv G D a b A B)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_EqConv[where ?A.0="rename_tm f A"])
    using E_EqConv.IH(1) apply simp
    using E_EqConv.IH(2) by simp
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_IsoSnd[where ?a.0="rename_tm f a" and ?b.0="rename_tm f b" and ?a'.0="rename_tm f a'" and ?b'.0="rename_tm f b'"])
    using E_IsoSnd.IH(1) by simp
next
  case E_Empty
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_Empty)
    done
next
  case (E_ConsTm G A x)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_ConsTm[simplified append_Cons append_Nil])
    using E_ConsTm.IH(1) apply simp
    using E_ConsTm.IH(2) apply simp
    using E_ConsTm.hyps(3) by (simp only: rename_context_simps fmember_rename[OF injective]; simp)
next
  case (E_ConsCo G phi c)
  show ?case
    apply (simp only: rename_tm.simps rename_co.simps rename_constraint.simps
        append_Cons append_Nil rename_context_simps rename_sort.simps rename_open_tm_tm rename_open_co_tm)?
    apply (rule Task.E_ConsCo[simplified append_Cons append_Nil])
    using E_ConsCo.IH(1) apply simp
    using E_ConsCo.IH(2) apply simp
    using E_ConsCo.hyps(3) by (simp only: rename_context_simps fmember_rename[OF injective]; simp)
qed

lemmas rename_PropWff = rename_implicit(1)
lemmas rename_Typing = rename_implicit(2)
lemmas rename_Iso = rename_implicit(3)
lemmas rename_DefEq = rename_implicit(4)
lemmas rename_Ctx = rename_implicit(5)
lemma rename_free_names_co [simp]:
  "free_names_co is_co (rename_co f g) = f |`| free_names_co is_co g"
and rename_free_names_brs [simp]:
  "free_names_brs is_co (rename_brs f bs) = f |`| free_names_brs is_co bs"
and rename_free_names_tm [simp]:
  "free_names_tm is_co (rename_tm f a) = f |`| free_names_tm is_co a"
and rename_free_names_constraint [simp]:
  "free_names_constraint is_co (rename_constraint f p) = f |`| free_names_constraint is_co p"
  by (induction is_co g and is_co bs and is_co a and is_co p
      rule: free_names_co_free_names_brs_free_names_tm_free_names_constraint.induct)
     (auto simp: fimage_funion split: if_splits)

lemma rename_fixed_brs:
  "(\<forall>x. x |\<in>| (free_names_brs False bs |\<union>| free_names_brs True bs) \<longrightarrow> f x = x)
   \<Longrightarrow> rename_brs f bs = bs"
and rename_fixed_tm:
  "(\<forall>x. x |\<in>| (free_names_tm False a |\<union>| free_names_tm True a) \<longrightarrow> f x = x)
   \<Longrightarrow> rename_tm f a = a"
and rename_fixed_constraint:
  "(\<forall>x. x |\<in>| (free_names_constraint False p |\<union>| free_names_constraint True p) \<longrightarrow> f x = x)
   \<Longrightarrow> rename_constraint f p = p"
and rename_fixed_co:
  "(\<forall>x. x |\<in>| (free_names_co False g |\<union>| free_names_co True g) \<longrightarrow> f x = x)
   \<Longrightarrow> rename_co f g = g"
  by (induction f bs and f a and f p and f g rule: rename_brs_rename_tm_rename_constraint_rename_co.induct)
     auto

lemma rename_close:
  assumes "inj f"
  shows "rename_brs f (close_brs_rec is_co k x bs) =
    close_brs_rec is_co k (f x) (rename_brs f bs)"
    and "rename_tm f (close_tm_rec is_co k x a) =
    close_tm_rec is_co k (f x) (rename_tm f a)"
    and "rename_constraint f (close_constraint_rec is_co k x p) =
    close_constraint_rec is_co k (f x) (rename_constraint f p)"
    and "rename_co f (close_co_rec is_co k x g) =
    close_co_rec is_co k (f x) (rename_co f g)"
  by (induction is_co k x bs and is_co k x a and is_co k x p and is_co k x g
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto simp: inj_eq[OF assms] split: if_splits)

definition swap_names where
  "swap_names x y z = (if z = x then y else if z = y then x else z)"

lemma swap_names_involution [simp]:
  "swap_names x y (swap_names x y z) = z"
  by (simp add: swap_names_def)

lemma swap_names_bij:
  "bij (swap_names x y)"
proof (rule bijI)
  show "inj (swap_names x y)" by (rule injI) (metis swap_names_involution)
  show "surj (swap_names x y)" by (rule surjI) (rule swap_names_involution)
qed

lemma rename_context_fixed:
  assumes "\<forall>x t. binds x t G \<longrightarrow> f x = x \<and> rename_sort f t = t"
  shows "rename_context f G = G"
  using assms by (induction G) (auto split: prod.splits)

lemma rename_opened_AnnTyping_tm:
  assumes inj: "inj f" and onto: "surj f"
    and fixed_ctx: "rename_context f G = G"
    and fixed_domain: "rename_tm f A = A"
    and fixed_term: "rename_tm f a = a"
    and fixed_type: "rename_tm f T = T"
    and typed: "AnnTyping ([(x, Tm A)] @ G)
      (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm T (a_Var_f x))"
  shows "AnnTyping ([(f x, Tm A)] @ G)
    (open_tm_wrt_tm a (a_Var_f (f x))) (open_tm_wrt_tm T (a_Var_f (f x)))"
  using rename_AnnTyping[OF inj onto typed] fixed_ctx fixed_domain fixed_term fixed_type by simp

lemma rename_opened_AnnTyping_co:
  assumes inj: "inj f" and onto: "surj f"
    and fixed_ctx: "rename_context f G = G"
    and fixed_constraint: "rename_constraint f p = p"
    and fixed_term: "rename_tm f a = a"
    and fixed_type: "rename_tm f T = T"
    and typed: "AnnTyping ([(x, Co p)] @ G)
      (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co T (g_Var_f x))"
  shows "AnnTyping ([(f x, Co p)] @ G)
    (open_tm_wrt_co a (g_Var_f (f x))) (open_tm_wrt_co T (g_Var_f (f x)))"
  using rename_AnnTyping[OF inj onto typed] fixed_ctx fixed_constraint fixed_term fixed_type by simp
lemma free_names_open_tm_brs_lower:
  "free_names_brs flag b_brs |\<subseteq>| (free_names_brs flag (open_brs_wrt_tm_rec k a b_brs))"
and free_names_open_tm_tm_lower:
  "free_names_tm flag b_tm |\<subseteq>| (free_names_tm flag (open_tm_wrt_tm_rec k a b_tm))"
and free_names_open_tm_constraint_lower:
  "free_names_constraint flag b_constraint |\<subseteq>| (free_names_constraint flag (open_constraint_wrt_tm_rec k a b_constraint))"
and free_names_open_tm_co_lower:
  "free_names_co flag b_co |\<subseteq>| (free_names_co flag (open_co_wrt_tm_rec k a b_co))"
  by (induction k a b_brs and k a b_tm and k a b_constraint and k a b_co
    rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto simp: fsubset_iff split: if_splits)

lemma free_names_open_tm_brs_upper:
  "free_names_brs flag (open_brs_wrt_tm_rec k a b_brs) |\<subseteq>| (free_names_brs flag b_brs |\<union>| free_names_tm flag a)"
and free_names_open_tm_tm_upper:
  "free_names_tm flag (open_tm_wrt_tm_rec k a b_tm) |\<subseteq>| (free_names_tm flag b_tm |\<union>| free_names_tm flag a)"
and free_names_open_tm_constraint_upper:
  "free_names_constraint flag (open_constraint_wrt_tm_rec k a b_constraint) |\<subseteq>| (free_names_constraint flag b_constraint |\<union>| free_names_tm flag a)"
and free_names_open_tm_co_upper:
  "free_names_co flag (open_co_wrt_tm_rec k a b_co) |\<subseteq>| (free_names_co flag b_co |\<union>| free_names_tm flag a)"
  by (induction k a b_brs and k a b_tm and k a b_constraint and k a b_co
    rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto simp: fsubset_iff split: if_splits)

lemma free_names_open_co_brs_lower:
  "free_names_brs flag b_brs |\<subseteq>| (free_names_brs flag (open_brs_wrt_co_rec k g b_brs))"
and free_names_open_co_tm_lower:
  "free_names_tm flag b_tm |\<subseteq>| (free_names_tm flag (open_tm_wrt_co_rec k g b_tm))"
and free_names_open_co_constraint_lower:
  "free_names_constraint flag b_constraint |\<subseteq>| (free_names_constraint flag (open_constraint_wrt_co_rec k g b_constraint))"
and free_names_open_co_co_lower:
  "free_names_co flag b_co |\<subseteq>| (free_names_co flag (open_co_wrt_co_rec k g b_co))"
  by (induction k g b_brs and k g b_tm and k g b_constraint and k g b_co
    rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto simp: fsubset_iff split: if_splits)

lemma free_names_open_co_brs_upper:
  "free_names_brs flag (open_brs_wrt_co_rec k g b_brs) |\<subseteq>| (free_names_brs flag b_brs |\<union>| free_names_co flag g)"
and free_names_open_co_tm_upper:
  "free_names_tm flag (open_tm_wrt_co_rec k g b_tm) |\<subseteq>| (free_names_tm flag b_tm |\<union>| free_names_co flag g)"
and free_names_open_co_constraint_upper:
  "free_names_constraint flag (open_constraint_wrt_co_rec k g b_constraint) |\<subseteq>| (free_names_constraint flag b_constraint |\<union>| free_names_co flag g)"
and free_names_open_co_co_upper:
  "free_names_co flag (open_co_wrt_co_rec k g b_co) |\<subseteq>| (free_names_co flag b_co |\<union>| free_names_co flag g)"
  by (induction k g b_brs and k g b_tm and k g b_constraint and k g b_co
    rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto simp: fsubset_iff split: if_splits)

lemma free_names_close_brs_same [simp]:
  "free_names_brs is_co (close_brs_rec is_co k x t_brs) = free_names_brs is_co t_brs |-| {|x|}"
and free_names_close_tm_same [simp]:
  "free_names_tm is_co (close_tm_rec is_co k x t_tm) = free_names_tm is_co t_tm |-| {|x|}"
and free_names_close_constraint_same [simp]:
  "free_names_constraint is_co (close_constraint_rec is_co k x t_constraint) = free_names_constraint is_co t_constraint |-| {|x|}"
and free_names_close_co_same [simp]:
  "free_names_co is_co (close_co_rec is_co k x t_co) = free_names_co is_co t_co |-| {|x|}"
  by (induction is_co k x t_brs and is_co k x t_tm and is_co k x t_constraint and is_co k x t_co
    rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto simp: fset_eq_iff split: if_splits)

lemma free_names_close_brs_other [simp]:
  "free_names_brs (\<not> is_co) (close_brs_rec is_co k x t_brs) = free_names_brs (\<not> is_co) t_brs"
and free_names_close_tm_other [simp]:
  "free_names_tm (\<not> is_co) (close_tm_rec is_co k x t_tm) = free_names_tm (\<not> is_co) t_tm"
and free_names_close_constraint_other [simp]:
  "free_names_constraint (\<not> is_co) (close_constraint_rec is_co k x t_constraint) = free_names_constraint (\<not> is_co) t_constraint"
and free_names_close_co_other [simp]:
  "free_names_co (\<not> is_co) (close_co_rec is_co k x t_co) = free_names_co (\<not> is_co) t_co"
  by (induction is_co k x t_brs and is_co k x t_tm and is_co k x t_constraint and is_co k x t_co
    rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto simp: fset_eq_iff split: if_splits)



fun sort_is_co where
  "sort_is_co (Tm A) = False"
| "sort_is_co (Co p) = True"

definition sorted_dom :: "bool \<Rightarrow> f_ctx \<Rightarrow> nat fset" where
  "sorted_dom flag G = fset_of_list (map fst (filter (\<lambda>(x,t). sort_is_co t = flag) G))"

lemma sorted_dom_simps [simp]:
  "sorted_dom flag [] = {||}"
  "sorted_dom flag ((x,t) # G) =
    (if sort_is_co t = flag then finsert x (sorted_dom flag G) else sorted_dom flag G)"
  by (simp_all add: sorted_dom_def)

lemma sorted_dom_binds:
  "binds x t G \<Longrightarrow> x |\<in>| sorted_dom (sort_is_co t) G"
  by (auto simp: sorted_dom_def fset_of_list_elem intro!: image_eqI)

lemma sorted_dom_in_ctx:
  "sorted_dom flag G |\<subseteq>| ctx_dom G"
  by (auto simp: sorted_dom_def fsubset_iff fset_of_list.rep_eq fset_of_list_elem)

lemma sorted_dom_weaken:
  "set G \<subseteq> set H \<Longrightarrow> sorted_dom flag G |\<subseteq>| sorted_dom flag H"
  by (auto simp: sorted_dom_def fsubset_iff fset_of_list.rep_eq fset_of_list_elem image_iff)

abbreviation tm_scoped where
  "tm_scoped G a \<equiv> (\<forall>flag. free_names_tm flag a |\<subseteq>| sorted_dom flag G)"

abbreviation co_scoped where
  "co_scoped G g \<equiv> (\<forall>flag. free_names_co flag g |\<subseteq>| sorted_dom flag G)"

abbreviation prop_scoped where
  "prop_scoped G p \<equiv> (\<forall>flag. free_names_constraint flag p |\<subseteq>| sorted_dom flag G)"

fun sort_scoped where
  "sort_scoped G (Tm a) = tm_scoped G a"
| "sort_scoped G (Co p) = prop_scoped G p"

lemma sort_scope_weaken:
  assumes scope: "sort_scoped G t" and inc: "set G \<subseteq> set H"
  shows "sort_scoped H t"
proof (cases t)
  case (Tm A)
  have bounds: "tm_scoped G A" using scope Tm by simp
  have "tm_scoped H A"
  proof
    fix flag
    show "free_names_tm flag A |\<subseteq>| sorted_dom flag H"
      by (rule order_trans[OF bounds[THEN spec] sorted_dom_weaken[OF inc]])
  qed
  then show ?thesis by (simp add: Tm)
next
  case (Co p)
  have bounds: "prop_scoped G p" using scope Co by simp
  have "prop_scoped H p"
  proof
    fix flag
    show "free_names_constraint flag p |\<subseteq>| sorted_dom flag H"
      by (rule order_trans[OF bounds[THEN spec] sorted_dom_weaken[OF inc]])
  qed
  then show ?thesis by (simp add: Co)
qed

lemma scope_under_binder:
  assumes preserve: "\<forall>x flag. N flag |\<subseteq>| Opened x flag"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      (\<forall>flag. Opened x flag |\<subseteq>| sorted_dom flag ([(x,t)] @ G))"
  shows "\<forall>flag. N flag |\<subseteq>| sorted_dom flag G"
proof (intro allI, unfold fsubset_iff, intro allI impI)
  fix flag y assume used: "y |\<in>| N flag"
  obtain x where fresh: "x |\<notin>| L |\<union>| {|y|}"
    using exists_fresh_nat[of "L |\<union>| {|y|}"] by blast
  then have outside: "x |\<notin>| L" and distinct: "x \<noteq> y" by simp_all
  have sub: "N flag |\<subseteq>| Opened x flag" using preserve[THEN spec, of x, THEN spec, of flag] .
  have "y |\<in>| Opened x flag" using sub used by (auto simp: fsubset_iff)
  moreover have "Opened x flag |\<subseteq>| sorted_dom flag ([(x,t)] @ G)"
    using body[THEN spec, THEN mp, OF outside, THEN spec, of flag] .
  ultimately have "y |\<in>| sorted_dom flag ([(x,t)] @ G)" by (auto simp: fsubset_iff)
  with distinct show "y |\<in>| sorted_dom flag G" by (simp split: if_splits)
qed
lemma scope_tm_binder_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    tm_scoped ([(x,t)] @ G) (open_tm_wrt_tm_rec k (a_Var_f x) b)"
  shows "tm_scoped G b"
proof (rule scope_under_binder[OF _ assms], intro allI)
  fix x flag
  show "free_names_tm flag b |\<subseteq>| free_names_tm flag (open_tm_wrt_tm_rec k (a_Var_f x) b)"
    by (rule free_names_open_tm_tm_lower)
qed

lemma scope_tm_open_tm:
  assumes "tm_scoped G b" "tm_scoped G a"
  shows "tm_scoped G (open_tm_wrt_tm_rec k a b)"
proof (intro allI)
  fix flag
  have "free_names_tm flag (open_tm_wrt_tm_rec k a b) |\<subseteq>|
    (free_names_tm flag b |\<union>| free_names_tm flag a)"
    by (rule free_names_open_tm_tm_upper)
  also have "... |\<subseteq>| sorted_dom flag G" using assms by auto
  finally show "free_names_tm flag (open_tm_wrt_tm_rec k a b) |\<subseteq>| sorted_dom flag G" .
qed

lemma scope_co_binder_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    co_scoped ([(x,t)] @ G) (open_co_wrt_tm_rec k (a_Var_f x) b)"
  shows "co_scoped G b"
proof (rule scope_under_binder[OF _ assms], intro allI)
  fix x flag
  show "free_names_co flag b |\<subseteq>| free_names_co flag (open_co_wrt_tm_rec k (a_Var_f x) b)"
    by (rule free_names_open_tm_co_lower)
qed

lemma scope_co_open_tm:
  assumes "co_scoped G b" "tm_scoped G a"
  shows "co_scoped G (open_co_wrt_tm_rec k a b)"
proof (intro allI)
  fix flag
  have "free_names_co flag (open_co_wrt_tm_rec k a b) |\<subseteq>|
    (free_names_co flag b |\<union>| free_names_tm flag a)"
    by (rule free_names_open_tm_co_upper)
  also have "... |\<subseteq>| sorted_dom flag G" using assms by auto
  finally show "free_names_co flag (open_co_wrt_tm_rec k a b) |\<subseteq>| sorted_dom flag G" .
qed

lemma scope_tm_binder_co:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    tm_scoped ([(x,t)] @ G) (open_tm_wrt_co_rec k (g_Var_f x) b)"
  shows "tm_scoped G b"
proof (rule scope_under_binder[OF _ assms], intro allI)
  fix x flag
  show "free_names_tm flag b |\<subseteq>| free_names_tm flag (open_tm_wrt_co_rec k (g_Var_f x) b)"
    by (rule free_names_open_co_tm_lower)
qed

lemma scope_tm_open_co:
  assumes "tm_scoped G b" "co_scoped G g"
  shows "tm_scoped G (open_tm_wrt_co_rec k g b)"
proof (intro allI)
  fix flag
  have "free_names_tm flag (open_tm_wrt_co_rec k g b) |\<subseteq>|
    (free_names_tm flag b |\<union>| free_names_co flag g)"
    by (rule free_names_open_co_tm_upper)
  also have "... |\<subseteq>| sorted_dom flag G" using assms by auto
  finally show "free_names_tm flag (open_tm_wrt_co_rec k g b) |\<subseteq>| sorted_dom flag G" .
qed

lemma scope_co_binder_co:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    co_scoped ([(x,t)] @ G) (open_co_wrt_co_rec k (g_Var_f x) b)"
  shows "co_scoped G b"
proof (rule scope_under_binder[OF _ assms], intro allI)
  fix x flag
  show "free_names_co flag b |\<subseteq>| free_names_co flag (open_co_wrt_co_rec k (g_Var_f x) b)"
    by (rule free_names_open_co_co_lower)
qed

lemma scope_co_open_co:
  assumes "co_scoped G b" "co_scoped G g"
  shows "co_scoped G (open_co_wrt_co_rec k g b)"
proof (intro allI)
  fix flag
  have "free_names_co flag (open_co_wrt_co_rec k g b) |\<subseteq>|
    (free_names_co flag b |\<union>| free_names_co flag g)"
    by (rule free_names_open_co_co_upper)
  also have "... |\<subseteq>| sorted_dom flag G" using assms by auto
  finally show "free_names_co flag (open_co_wrt_co_rec k g b) |\<subseteq>| sorted_dom flag G" .
qed

lemma tm_scope_weaken:
  assumes bounds: "tm_scoped G a" and inc: "set G \<subseteq> set H"
  shows "tm_scoped H a"
proof
  fix flag
  show "free_names_tm flag a |\<subseteq>| sorted_dom flag H"
    by (rule order_trans[OF bounds[THEN spec] sorted_dom_weaken[OF inc]])
qed

lemma co_scope_weaken:
  assumes bounds: "co_scoped G g" and inc: "set G \<subseteq> set H"
  shows "co_scoped H g"
proof
  fix flag
  show "free_names_co flag g |\<subseteq>| sorted_dom flag H"
    by (rule order_trans[OF bounds[THEN spec] sorted_dom_weaken[OF inc]])
qed

lemma scope_tm_var:
  "binds x (Tm A) G \<Longrightarrow> tm_scoped G (a_Var_f x)"
  using sorted_dom_binds[of x "Tm A" G] by (auto simp: fsubset_iff)

lemma scope_co_var:
  "binds x (Co p) G \<Longrightarrow> co_scoped G (g_Var_f x)"
  using sorted_dom_binds[of x "Co p" G] by (auto simp: fsubset_iff)

lemma scope_transport_tm:
  assumes middle: "tm_scoped G b2" and equality: "co_scoped G g"
    and eq: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g))"
  shows "tm_scoped G b3"
proof (rule scope_tm_binder_tm[where k=0 and t="Tm a_Star" and L=L], rule allI, rule impI)
  fix x assume fresh: "x |\<notin>| L"
  let ?H = "[(x,Tm a_Star)] @ G"
  have inc: "set G \<subseteq> set ?H" by auto
  have var: "tm_scoped ?H (a_Var_f x)" by (rule scope_tm_var[where A=a_Star]) simp
  have cast: "tm_scoped ?H (a_Conv (a_Var_f x) (g_Sym g))"
    using co_scope_weaken[OF equality inc] var by (auto simp: fsubset_iff)
  have "tm_scoped ?H (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g)))"
    by (rule scope_tm_open_tm[OF tm_scope_weaken[OF middle inc] cast])
  then show "tm_scoped ?H (open_tm_wrt_tm b3 (a_Var_f x))" using eq[rule_format, OF fresh] by simp
qed

lemma scope_transport_co:
  assumes middle: "tm_scoped G b2" and equality: "co_scoped G g"
    and eq: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_co b3 (g_Var_f x) =
      open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g))"
  shows "tm_scoped G b3"
proof (rule scope_tm_binder_co[where k=0 and t="Co (Eq a_Star a_Star a_Star)" and L=L], rule allI, rule impI)
  fix x assume fresh: "x |\<notin>| L"
  let ?H = "[(x,Co (Eq a_Star a_Star a_Star))] @ G"
  have inc: "set G \<subseteq> set ?H" by auto
  have var: "co_scoped ?H (g_Var_f x)" by (rule scope_co_var[where p="Eq a_Star a_Star a_Star"]) simp
  have cast: "co_scoped ?H (g_Cast (g_Var_f x) (g_Sym g))"
    using co_scope_weaken[OF equality inc] var by (auto simp: fsubset_iff)
  have "tm_scoped ?H (open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g)))"
    by (rule scope_tm_open_co[OF tm_scope_weaken[OF middle inc] cast])
  then show "tm_scoped ?H (open_tm_wrt_co b3 (g_Var_f x))" using eq[rule_format, OF fresh] by simp
qed

lemma ann_scope:
  "AnnPropWff G1 p \<Longrightarrow> prop_scoped G1 p"
  "AnnTyping G2 a A \<Longrightarrow> tm_scoped G2 a \<and> tm_scoped G2 A"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> co_scoped G3 g3 \<and> prop_scoped G3 p1 \<and> prop_scoped G3 p2"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> co_scoped G4 g4 \<and> tm_scoped G4 a4 \<and> tm_scoped G4 b4"
  "AnnCtx G5 \<Longrightarrow> \<forall>x t. binds x t G5 \<longrightarrow> sort_scoped G5 t"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Star G)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Var G x A)
  have variable: "tm_scoped G (a_Var_f x)" by (rule scope_tm_var[OF An_Var.hyps(2)])
  have type: "sort_scoped G (Tm A)"
    by (rule An_Var.IH(1)[THEN spec, THEN spec, THEN mp, OF An_Var.hyps(2)])
  show ?case using variable type by simp
next
  case (An_Pi L A G B rho)
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Tm A)] @ G) (open_tm_wrt_tm_rec 0 (a_Var_f x) B)"
    using An_Pi.IH(1) by simp
  have scoped_B: "tm_scoped G B"
    by (rule scope_tm_binder_tm[OF opened_B])
  show ?case using An_Pi.IH(2) scoped_B
    by (auto simp: fsubset_iff)
next
  case (An_Abs G A L a B rho)
  have opened_a: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Tm A)] @ G) (open_tm_wrt_tm_rec 0 (a_Var_f x) a)"
    using An_Abs.IH(2) by simp
  have scoped_a: "tm_scoped G a"
    by (rule scope_tm_binder_tm[OF opened_a])
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Tm A)] @ G) (open_tm_wrt_tm_rec 0 (a_Var_f x) B)"
    using An_Abs.IH(2) by simp
  have scoped_B: "tm_scoped G B"
    by (rule scope_tm_binder_tm[OF opened_B])
  show ?case using An_Abs.IH(1) scoped_a scoped_B
    by (auto simp: fsubset_iff)
next
  case (An_App G b rho A B a)
  have B: "tm_scoped G B" using An_App.IH(1) by (auto simp: fsubset_iff)
  have a: "tm_scoped G a" using An_App.IH(2) by simp
  show ?case using An_App.IH scope_tm_open_tm[OF B a, of 0] by (auto simp: fsubset_iff)
next
  case (An_Conv G a A g B)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_CPi G phi L B)
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Co phi)] @ G) (open_tm_wrt_co_rec 0 (g_Var_f x) B)"
    using An_CPi.IH(2) by simp
  have scoped_B: "tm_scoped G B"
    by (rule scope_tm_binder_co[OF opened_B])
  show ?case using An_CPi.IH(1) scoped_B
    by (auto simp: fsubset_iff)
next
  case (An_CAbs G phi L a B)
  have opened_a: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Co phi)] @ G) (open_tm_wrt_co_rec 0 (g_Var_f x) a)"
    using An_CAbs.IH(2) by simp
  have scoped_a: "tm_scoped G a"
    by (rule scope_tm_binder_co[OF opened_a])
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Co phi)] @ G) (open_tm_wrt_co_rec 0 (g_Var_f x) B)"
    using An_CAbs.IH(2) by simp
  have scoped_B: "tm_scoped G B"
    by (rule scope_tm_binder_co[OF opened_B])
  show ?case using An_CAbs.IH(1) scoped_a scoped_B
    by (auto simp: fsubset_iff)
next
  case (An_CApp G a1 a b A1 B g)
  have B: "tm_scoped G B" using An_CApp.IH(1) by (auto simp: fsubset_iff)
  have g: "co_scoped G g" using An_CApp.IH(2) by simp
  show ?case using An_CApp.IH scope_tm_open_co[OF B g, of 0] by (auto simp: fsubset_iff)
next
  case (An_Fam G F a A)
  have empty: "tm_scoped [] A" using An_Fam.IH(2) by simp
  have "tm_scoped G A" by (rule tm_scope_weaken[OF empty]) simp
  then show ?case by (auto simp: fsubset_iff)
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_IsoSym G D g phi1 phi2)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Assn G c a b A D)
  have variable: "co_scoped G (g_Var_f c)" by (rule scope_co_var[OF An_Assn.hyps(2)])
  have proposition_scope: "sort_scoped G (Co (Eq a b A))"
    by (rule An_Assn.IH(1)[THEN spec, THEN spec, THEN mp, OF An_Assn.hyps(2)])
  show ?case using variable proposition_scope by (auto simp: fsubset_iff)
next
  case (An_Refl G a A D)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_EraseEq G a A b B g D)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Sym G b B a A g1 D g)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Beta G a1 B0 a2 B1 D)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      co_scoped ([(x,Tm A1)] @ G) (open_co_wrt_tm_rec 0 (a_Var_f x) g2)"
    using An_PiCong.IH(2) by simp
  have scoped_evidence: "co_scoped G g2"
    by (rule scope_co_binder_tm[OF opened_evidence])
  show ?case using An_PiCong.IH(1,3-5) scoped_evidence
    by (auto simp: fsubset_iff)
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      co_scoped ([(x,Tm A1)] @ G) (open_co_wrt_tm_rec 0 (a_Var_f x) g2)"
    using An_AbsCong.IH(2) by simp
  have scoped_evidence: "co_scoped G g2"
    by (rule scope_co_binder_tm[OF opened_evidence])
  have opened_left: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Tm A1)] @ G) (open_tm_wrt_tm_rec 0 (a_Var_f x) b1)"
    using An_AbsCong.IH(2) by simp
  have scoped_left: "tm_scoped G b1"
    by (rule scope_tm_binder_tm[OF opened_left])
  have opened_middle: "\<forall>x. x |\<notin>| L \<longrightarrow>
      tm_scoped ([(x,Tm A1)] @ G) (open_tm_wrt_tm_rec 0 (a_Var_f x) b2)"
    using An_AbsCong.IH(2) by simp
  have scoped_middle: "tm_scoped G b2"
    by (rule scope_tm_binder_tm[OF opened_middle])
  have scoped_coercion: "co_scoped G g1" using An_AbsCong.IH(1) by simp
  have scoped_right: "tm_scoped G b3"
    by (rule scope_transport_tm[OF scoped_middle scoped_coercion An_AbsCong.hyps(2)])
  show ?case using An_AbsCong.IH(1,3,4) scoped_evidence scoped_left scoped_middle scoped_right
    by (auto simp: fsubset_iff)
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have B1: "tm_scoped G B1" and B2: "tm_scoped G B2"
    using An_PiSnd.IH(1) by (auto simp: fsubset_iff)
  have a1: "tm_scoped G a1" and a2: "tm_scoped G a2"
    using An_PiSnd.IH by auto
  show ?case using An_PiSnd.IH scope_tm_open_tm[OF B1 a1, of 0] scope_tm_open_tm[OF B2 a2, of 0]
    by (auto simp: fsubset_iff)
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      co_scoped ([(x,Co phi1)] @ G) (open_co_wrt_co_rec 0 (g_Var_f x) g3)"
    using An_CPiCong.IH(2) by simp
  have scoped_evidence: "co_scoped G g3"
    by (rule scope_co_binder_co[OF opened_evidence])
  show ?case using An_CPiCong.IH(1,3-5) scoped_evidence
    by (auto simp: fsubset_iff)
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      co_scoped ([(x,Co phi1)] @ G) (open_co_wrt_co_rec 0 (g_Var_f x) g3)"
    using An_CAbsCong.IH(2) by simp
  have scoped_evidence: "co_scoped G g3"
    by (rule scope_co_binder_co[OF opened_evidence])
  show ?case using An_CAbsCong.IH(1,3,5,6) scoped_evidence
    by (auto simp: fsubset_iff)
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  have B1: "tm_scoped G B1" and B2: "tm_scoped G B2"
    using An_CPiSnd.IH(1) by (auto simp: fsubset_iff)
  have a1: "co_scoped G g2" and a2: "co_scoped G g3"
    using An_CPiSnd.IH by auto
  show ?case using An_CPiSnd.IH scope_tm_open_co[OF B1 a1, of 0] scope_tm_open_co[OF B2 a2, of 0]
    by (auto simp: fsubset_iff)
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_IsoSnd G D g a a' A b b' B)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case An_Empty
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_ConsTm G A x)
  have head: "tm_scoped G A" using An_ConsTm.IH(2) by simp
  have inc: "set G \<subseteq> set ([( x, Tm A)] @ G)" by auto
  show ?case
  proof (intro allI impI)
    fix y t assume "binds y t ([( x, Tm A)] @ G)"
    with An_ConsTm.IH(1) head have "sort_scoped G t" by auto
    then show "sort_scoped ([( x, Tm A)] @ G) t" by (rule sort_scope_weaken[OF _ inc])
  qed
next
  case (An_ConsCo G phi c)
  have head: "prop_scoped G phi" using An_ConsCo.IH(2) by simp
  have inc: "set G \<subseteq> set ([( c, Co phi)] @ G)" by auto
  show ?case
  proof (intro allI impI)
    fix y t assume "binds y t ([( c, Co phi)] @ G)"
    with An_ConsCo.IH(1) head have "sort_scoped G t" by auto
    then show "sort_scoped ([( c, Co phi)] @ G) t" by (rule sort_scope_weaken[OF _ inc])
  qed
next
  case An_Sig_Empty
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
next
  case (An_Sig_ConsAx sg A a F)
  then show ?case by (auto simp: fsubset_iff intro: scope_tm_var scope_co_var)
qed

lemma rename_scoped_tm_swap:
  assumes scope: "tm_scoped G a" and fresh: "x |\<notin>| ctx_dom G" "y |\<notin>| ctx_dom G"
  shows "rename_tm (swap_names x y) a = a"
proof (rule rename_fixed_tm, intro allI impI)
  fix z assume free: "z |\<in>| free_names_tm False a |\<union>| free_names_tm True a"
  have "z |\<in>| ctx_dom G"
    using free scope[THEN spec, of False] scope[THEN spec, of True]
       sorted_dom_in_ctx[of False G] sorted_dom_in_ctx[of True G]
    by (auto simp: fsubset_iff)
  with fresh show "swap_names x y z = z" by (auto simp: swap_names_def)
qed

lemma rename_scoped_prop_swap:
  assumes scope: "prop_scoped G p" and fresh: "x |\<notin>| ctx_dom G" "y |\<notin>| ctx_dom G"
  shows "rename_constraint (swap_names x y) p = p"
proof (rule rename_fixed_constraint, intro allI impI)
  fix z assume free: "z |\<in>| free_names_constraint False p |\<union>| free_names_constraint True p"
  have "z |\<in>| ctx_dom G"
    using free scope[THEN spec, of False] scope[THEN spec, of True]
       sorted_dom_in_ctx[of False G] sorted_dom_in_ctx[of True G]
    by (auto simp: fsubset_iff)
  with fresh show "swap_names x y z = z" by (auto simp: swap_names_def)
qed

lemma rename_AnnCtx_swap:
  assumes ctx: "AnnCtx G" and fresh: "x |\<notin>| ctx_dom G" "y |\<notin>| ctx_dom G"
  shows "rename_context (swap_names x y) G = G"
proof (rule rename_context_fixed, intro allI impI conjI)
  fix z t assume bind: "binds z t G"
  have "fst (z,t) \<in> fst ` set G" by (rule imageI[OF bind])
  then have "fst (z,t) |\<in>| ctx_dom G" by (simp add: fset_of_list.rep_eq)
  with fresh show "swap_names x y z = z" by (auto simp: swap_names_def)
  have scope: "sort_scoped G t" by (rule ann_scope(5)[OF ctx, THEN spec, THEN spec, THEN mp, OF bind])
  show "rename_sort (swap_names x y) t = t"
  proof (cases t)
    case (Tm A)
    then have "tm_scoped G A" using scope by simp
    from rename_scoped_tm_swap[OF this fresh] show ?thesis by (simp add: Tm)
  next
    case (Co p)
    then have "prop_scoped G p" using scope by simp
    from rename_scoped_prop_swap[OF this fresh] show ?thesis by (simp add: Co)
  qed
qed


lemma scope_closed_tm_excludes:
  assumes scope: "tm_scoped ([(x,t)] @ G) a" and fresh: "x |\<notin>| ctx_dom G"
  shows "x |\<notin>| free_names_tm flag (close_tm_rec (sort_is_co t) k x a)"
proof (cases "flag = sort_is_co t")
  case True
  then show ?thesis by simp
next
  case False
  then have flag: "flag = (\<not> sort_is_co t)" by auto
  have "x |\<notin>| sorted_dom flag ([(x,t)] @ G)"
    using fresh False sorted_dom_in_ctx[of flag G] by (auto simp: fsubset_iff)
  then have "x |\<notin>| free_names_tm flag a"
    using scope[THEN spec, of flag] by (auto simp: fsubset_iff)
  then show ?thesis by (simp only: flag free_names_close_tm_other; simp)
qed

lemma rename_tm_swap_absent:
  assumes absent: "\<forall>flag. x |\<notin>| free_names_tm flag a"
      "\<forall>flag. y |\<notin>| free_names_tm flag a"
  shows "rename_tm (swap_names x y) a = a"
  by (rule rename_fixed_tm)
     (use absent[THEN spec, of False] absent[THEN spec, of True] in \<open>auto simp: swap_names_def\<close>)

lemma close_annotated_tm_binder:
  assumes ctx: "AnnCtx G" and domain: "AnnTyping G A a_Star"
    and fresh: "x |\<notin>| ctx_dom G"
    and typed: "AnnTyping ([(x,Tm A)] @ G) a T"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow>
    AnnTyping ([(y,Tm A)] @ G)
      (open_tm_wrt_tm (close_tm_rec False 0 x a) (a_Var_f y))
      (open_tm_wrt_tm (close_tm_rec False 0 x T) (a_Var_f y))"
proof -
  let ?body = "close_tm_rec False 0 x a"
  let ?type = "close_tm_rec False 0 x T"
  let ?L = "ctx_dom G |\<union>| free_names_tm False ?body |\<union>| free_names_tm True ?body
      |\<union>| free_names_tm False ?type |\<union>| free_names_tm True ?type"
  have absent_x_body: "\<forall>flag. x |\<notin>| free_names_tm flag ?body"
    using scope_closed_tm_excludes[OF ann_scope(2)[OF typed, THEN conjunct1] fresh, where k=0]
    by simp
  have absent_x_type: "\<forall>flag. x |\<notin>| free_names_tm flag ?type"
    using scope_closed_tm_excludes[OF ann_scope(2)[OF typed, THEN conjunct2] fresh, where k=0]
    by simp
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    then have y_fresh: "y |\<notin>| ctx_dom G" by simp
    have absent_y_body: "\<forall>flag. y |\<notin>| free_names_tm flag ?body"
      using outside by (intro allI, case_tac flag) simp_all
    have absent_y_type: "\<forall>flag. y |\<notin>| free_names_tm flag ?type"
      using outside by (intro allI, case_tac flag) simp_all
    have injective: "inj (swap_names x y)" and onto: "surj (swap_names x y)"
      using swap_names_bij[of x y] by (simp_all add: bij_def)
    have fixed_ctx: "rename_context (swap_names x y) G = G"
      by (rule rename_AnnCtx_swap[OF ctx fresh y_fresh])
    have fixed_domain: "rename_tm (swap_names x y) A = A"
      by (rule rename_scoped_tm_swap[OF ann_scope(2)[OF domain, THEN conjunct1] fresh y_fresh])
    have fixed_body: "rename_tm (swap_names x y) ?body = ?body"
      by (rule rename_tm_swap_absent[OF absent_x_body absent_y_body])
    have fixed_type: "rename_tm (swap_names x y) ?type = ?type"
      by (rule rename_tm_swap_absent[OF absent_x_type absent_y_type])
    have from_x: "AnnTyping ([(x,Tm A)] @ G)
      (open_tm_wrt_tm ?body (a_Var_f x)) (open_tm_wrt_tm ?type (a_Var_f x))"
      using typed by simp
    show "AnnTyping ([(y,Tm A)] @ G) (open_tm_wrt_tm ?body (a_Var_f y)) (open_tm_wrt_tm ?type (a_Var_f y))"
      using rename_opened_AnnTyping_tm[OF injective onto fixed_ctx fixed_domain fixed_body fixed_type from_x]
      by (simp add: swap_names_def)
  qed
qed

lemma close_annotated_co_binder:
  assumes ctx: "AnnCtx G" and domain: "AnnPropWff G p"
    and fresh: "x |\<notin>| ctx_dom G"
    and typed: "AnnTyping ([(x,Co p)] @ G) a T"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow>
    AnnTyping ([(y,Co p)] @ G)
      (open_tm_wrt_co (close_tm_rec True 0 x a) (g_Var_f y))
      (open_tm_wrt_co (close_tm_rec True 0 x T) (g_Var_f y))"
proof -
  let ?body = "close_tm_rec True 0 x a"
  let ?type = "close_tm_rec True 0 x T"
  let ?L = "ctx_dom G |\<union>| free_names_tm False ?body |\<union>| free_names_tm True ?body
      |\<union>| free_names_tm False ?type |\<union>| free_names_tm True ?type"
  have absent_x_body: "\<forall>flag. x |\<notin>| free_names_tm flag ?body"
    using scope_closed_tm_excludes[OF ann_scope(2)[OF typed, THEN conjunct1] fresh, where k=0]
    by simp
  have absent_x_type: "\<forall>flag. x |\<notin>| free_names_tm flag ?type"
    using scope_closed_tm_excludes[OF ann_scope(2)[OF typed, THEN conjunct2] fresh, where k=0]
    by simp
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    then have y_fresh: "y |\<notin>| ctx_dom G" by simp
    have absent_y_body: "\<forall>flag. y |\<notin>| free_names_tm flag ?body"
      using outside by (intro allI, case_tac flag) simp_all
    have absent_y_type: "\<forall>flag. y |\<notin>| free_names_tm flag ?type"
      using outside by (intro allI, case_tac flag) simp_all
    have injective: "inj (swap_names x y)" and onto: "surj (swap_names x y)"
      using swap_names_bij[of x y] by (simp_all add: bij_def)
    have fixed_ctx: "rename_context (swap_names x y) G = G"
      by (rule rename_AnnCtx_swap[OF ctx fresh y_fresh])
    have fixed_domain: "rename_constraint (swap_names x y) p = p"
      by (rule rename_scoped_prop_swap[OF ann_scope(1)[OF domain] fresh y_fresh])
    have fixed_body: "rename_tm (swap_names x y) ?body = ?body"
      by (rule rename_tm_swap_absent[OF absent_x_body absent_y_body])
    have fixed_type: "rename_tm (swap_names x y) ?type = ?type"
      by (rule rename_tm_swap_absent[OF absent_x_type absent_y_type])
    have from_x: "AnnTyping ([(x,Co p)] @ G)
      (open_tm_wrt_co ?body (g_Var_f x)) (open_tm_wrt_co ?type (g_Var_f x))"
      using typed by simp
    show "AnnTyping ([(y,Co p)] @ G) (open_tm_wrt_co ?body (g_Var_f y)) (open_tm_wrt_co ?type (g_Var_f y))"
      using rename_opened_AnnTyping_co[OF injective onto fixed_ctx fixed_domain fixed_body fixed_type from_x]
      by (simp add: swap_names_def)
  qed
qed

fun indices_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool"
  and indices_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool"
  and indices_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool"
  and indices_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool" where
  "indices_brs n m (br_None) = (True)"
| "indices_brs n m (br_One K a brs5) = (indices_tm n m a \<and> indices_brs n m brs5)"
| "indices_tm n m (a_Star) = (True)"
| "indices_tm n m (a_Var_b idx) = ((idx < n))"
| "indices_tm n m (a_Var_f x) = (True)"
| "indices_tm n m (a_Abs rho A b) = (indices_tm n m A \<and> indices_tm (Suc n) m b)"
| "indices_tm n m (a_UAbs rho b) = (indices_tm (Suc n) m b)"
| "indices_tm n m (a_App a rho b) = (indices_tm n m a \<and> indices_tm n m b)"
| "indices_tm n m (a_Fam F) = (True)"
| "indices_tm n m (a_Const T) = (True)"
| "indices_tm n m (a_Pi rho A B) = (indices_tm n m A \<and> indices_tm (Suc n) m B)"
| "indices_tm n m (a_Conv a g) = (indices_tm n m a \<and> indices_co n m g)"
| "indices_tm n m (a_CPi phi B) = (indices_constraint n m phi \<and> indices_tm n (Suc m) B)"
| "indices_tm n m (a_CAbs phi b) = (indices_constraint n m phi \<and> indices_tm n (Suc m) b)"
| "indices_tm n m (a_UCAbs b) = (indices_tm n (Suc m) b)"
| "indices_tm n m (a_CApp a g) = (indices_tm n m a \<and> indices_co n m g)"
| "indices_tm n m (a_Bullet) = (True)"
| "indices_tm n m (a_DataCon K) = (True)"
| "indices_tm n m (a_Case a brs5) = (indices_tm n m a \<and> indices_brs n m brs5)"
| "indices_constraint n m (Eq a b A) = (indices_tm n m a \<and> indices_tm n m b \<and> indices_tm n m A)"
| "indices_co n m (g_Triv) = (True)"
| "indices_co n m (g_Var_b idx) = ((idx < m))"
| "indices_co n m (g_Var_f c) = (True)"
| "indices_co n m (g_Beta a b) = (indices_tm n m a \<and> indices_tm n m b)"
| "indices_co n m (g_Refl a) = (indices_tm n m a)"
| "indices_co n m (g_Refl2 a b g) = (indices_tm n m a \<and> indices_tm n m b \<and> indices_co n m g)"
| "indices_co n m (g_Sym g) = (indices_co n m g)"
| "indices_co n m (g_Trans g1 g2) = (indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_PiCong rho g1 g2) = (indices_co n m g1 \<and> indices_co (Suc n) m g2)"
| "indices_co n m (g_AbsCong rho g1 g2) = (indices_co n m g1 \<and> indices_co (Suc n) m g2)"
| "indices_co n m (g_AppCong g1 rho g2) = (indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_PiFst g) = (indices_co n m g)"
| "indices_co n m (g_CPiFst g) = (indices_co n m g)"
| "indices_co n m (g_IsoSnd g) = (indices_co n m g)"
| "indices_co n m (g_PiSnd g1 g2) = (indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_CPiCong g1 g3) = (indices_co n m g1 \<and> indices_co n (Suc m) g3)"
| "indices_co n m (g_CAbsCong g1 g3 g4) = (indices_co n m g1 \<and> indices_co n (Suc m) g3 \<and> indices_co n m g4)"
| "indices_co n m (g_CAppCong g g1 g2) = (indices_co n m g \<and> indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_CPiSnd g g1 g2) = (indices_co n m g \<and> indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_Cast g1 g2) = (indices_co n m g1 \<and> indices_co n m g2)"
| "indices_co n m (g_EqCong g1 A g2) = (indices_co n m g1 \<and> indices_tm n m A \<and> indices_co n m g2)"
| "indices_co n m (g_IsoConv phi1 phi2 g) = (indices_constraint n m phi1 \<and> indices_constraint n m phi2 \<and> indices_co n m g)"
| "indices_co n m (g_Eta a) = (indices_tm n m a)"
| "indices_co n m (g_Left g g') = (indices_co n m g \<and> indices_co n m g')"
| "indices_co n m (g_Right g g') = (indices_co n m g \<and> indices_co n m g')"

lemma indices_brs_mono:
  "indices_brs n m b_brs \<Longrightarrow> n \<le> n' \<Longrightarrow> m \<le> m' \<Longrightarrow> indices_brs n' m' b_brs"
and indices_tm_mono:
  "indices_tm n m b_tm \<Longrightarrow> n \<le> n' \<Longrightarrow> m \<le> m' \<Longrightarrow> indices_tm n' m' b_tm"
and indices_constraint_mono:
  "indices_constraint n m b_constraint \<Longrightarrow> n \<le> n' \<Longrightarrow> m \<le> m' \<Longrightarrow> indices_constraint n' m' b_constraint"
and indices_co_mono:
  "indices_co n m b_co \<Longrightarrow> n \<le> n' \<Longrightarrow> m \<le> m' \<Longrightarrow> indices_co n' m' b_co"
  by (induction n m b_brs and n m b_tm and n m b_constraint and n m b_co
      arbitrary: n' m' and n' m' and n' m' and n' m' rule: indices_brs_indices_tm_indices_constraint_indices_co.induct)
     (auto intro: less_le_trans)

lemma indices_open_tm_brs_var:
  "k \<le> n \<Longrightarrow>
    indices_brs n m (open_brs_wrt_tm_rec k (a_Var_f x) b_brs) = indices_brs (Suc n) m b_brs"
and indices_open_tm_tm_var:
  "k \<le> n \<Longrightarrow>
    indices_tm n m (open_tm_wrt_tm_rec k (a_Var_f x) b_tm) = indices_tm (Suc n) m b_tm"
and indices_open_tm_constraint_var:
  "k \<le> n \<Longrightarrow>
    indices_constraint n m (open_constraint_wrt_tm_rec k (a_Var_f x) b_constraint) = indices_constraint (Suc n) m b_constraint"
and indices_open_tm_co_var:
  "k \<le> n \<Longrightarrow>
    indices_co n m (open_co_wrt_tm_rec k (a_Var_f x) b_co) = indices_co (Suc n) m b_co"
  by (induction k "a_Var_f x" b_brs and k "a_Var_f x" b_tm and k "a_Var_f x" b_constraint and k "a_Var_f x" b_co
      arbitrary: n m and n m and n m and n m rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto split: if_splits)

lemma open_tm_brs_indices_id:
  "indices_brs n m b_brs \<Longrightarrow> n \<le> k \<Longrightarrow> open_brs_wrt_tm_rec k a b_brs = b_brs"
and open_tm_tm_indices_id:
  "indices_tm n m b_tm \<Longrightarrow> n \<le> k \<Longrightarrow> open_tm_wrt_tm_rec k a b_tm = b_tm"
and open_tm_constraint_indices_id:
  "indices_constraint n m b_constraint \<Longrightarrow> n \<le> k \<Longrightarrow> open_constraint_wrt_tm_rec k a b_constraint = b_constraint"
and open_tm_co_indices_id:
  "indices_co n m b_co \<Longrightarrow> n \<le> k \<Longrightarrow> open_co_wrt_tm_rec k a b_co = b_co"
  by (induction n m b_brs and n m b_tm and n m b_constraint and n m b_co
      arbitrary: k and k and k and k rule: indices_brs_indices_tm_indices_constraint_indices_co.induct)
     (auto simp: less_le_trans)

lemma indices_open_tm_brs:
  "indices_tm 0 0 a \<Longrightarrow> k \<le> n \<Longrightarrow> indices_brs (Suc n) m b_brs
    \<Longrightarrow> indices_brs n m (open_brs_wrt_tm_rec k a b_brs)"
and indices_open_tm_tm:
  "indices_tm 0 0 a \<Longrightarrow> k \<le> n \<Longrightarrow> indices_tm (Suc n) m b_tm
    \<Longrightarrow> indices_tm n m (open_tm_wrt_tm_rec k a b_tm)"
and indices_open_tm_constraint:
  "indices_tm 0 0 a \<Longrightarrow> k \<le> n \<Longrightarrow> indices_constraint (Suc n) m b_constraint
    \<Longrightarrow> indices_constraint n m (open_constraint_wrt_tm_rec k a b_constraint)"
and indices_open_tm_co:
  "indices_tm 0 0 a \<Longrightarrow> k \<le> n \<Longrightarrow> indices_co (Suc n) m b_co
    \<Longrightarrow> indices_co n m (open_co_wrt_tm_rec k a b_co)"
  by (induction k a b_brs and k a b_tm and k a b_constraint and k a b_co
      arbitrary: n m and n m and n m and n m rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto split: if_splits intro: indices_tm_mono)

lemma indices_open_co_brs_var:
  "k \<le> m \<Longrightarrow>
    indices_brs n m (open_brs_wrt_co_rec k (g_Var_f x) b_brs) = indices_brs n (Suc m) b_brs"
and indices_open_co_tm_var:
  "k \<le> m \<Longrightarrow>
    indices_tm n m (open_tm_wrt_co_rec k (g_Var_f x) b_tm) = indices_tm n (Suc m) b_tm"
and indices_open_co_constraint_var:
  "k \<le> m \<Longrightarrow>
    indices_constraint n m (open_constraint_wrt_co_rec k (g_Var_f x) b_constraint) = indices_constraint n (Suc m) b_constraint"
and indices_open_co_co_var:
  "k \<le> m \<Longrightarrow>
    indices_co n m (open_co_wrt_co_rec k (g_Var_f x) b_co) = indices_co n (Suc m) b_co"
  by (induction k "g_Var_f x" b_brs and k "g_Var_f x" b_tm and k "g_Var_f x" b_constraint and k "g_Var_f x" b_co
      arbitrary: n m and n m and n m and n m rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto split: if_splits)

lemma open_co_brs_indices_id:
  "indices_brs n m b_brs \<Longrightarrow> m \<le> k \<Longrightarrow> open_brs_wrt_co_rec k g b_brs = b_brs"
and open_co_tm_indices_id:
  "indices_tm n m b_tm \<Longrightarrow> m \<le> k \<Longrightarrow> open_tm_wrt_co_rec k g b_tm = b_tm"
and open_co_constraint_indices_id:
  "indices_constraint n m b_constraint \<Longrightarrow> m \<le> k \<Longrightarrow> open_constraint_wrt_co_rec k g b_constraint = b_constraint"
and open_co_co_indices_id:
  "indices_co n m b_co \<Longrightarrow> m \<le> k \<Longrightarrow> open_co_wrt_co_rec k g b_co = b_co"
  by (induction n m b_brs and n m b_tm and n m b_constraint and n m b_co
      arbitrary: k and k and k and k rule: indices_brs_indices_tm_indices_constraint_indices_co.induct)
     (auto simp: less_le_trans)

lemma indices_open_co_brs:
  "indices_co 0 0 g \<Longrightarrow> k \<le> m \<Longrightarrow> indices_brs n (Suc m) b_brs
    \<Longrightarrow> indices_brs n m (open_brs_wrt_co_rec k g b_brs)"
and indices_open_co_tm:
  "indices_co 0 0 g \<Longrightarrow> k \<le> m \<Longrightarrow> indices_tm n (Suc m) b_tm
    \<Longrightarrow> indices_tm n m (open_tm_wrt_co_rec k g b_tm)"
and indices_open_co_constraint:
  "indices_co 0 0 g \<Longrightarrow> k \<le> m \<Longrightarrow> indices_constraint n (Suc m) b_constraint
    \<Longrightarrow> indices_constraint n m (open_constraint_wrt_co_rec k g b_constraint)"
and indices_open_co_co:
  "indices_co 0 0 g \<Longrightarrow> k \<le> m \<Longrightarrow> indices_co n (Suc m) b_co
    \<Longrightarrow> indices_co n m (open_co_wrt_co_rec k g b_co)"
  by (induction k g b_brs and k g b_tm and k g b_constraint and k g b_co
      arbitrary: n m and n m and n m and n m rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto split: if_splits intro: indices_co_mono)

lemma indices_tm_binder_tm:
  assumes all_open: "\<forall>x. x |\<notin>| L \<longrightarrow>
    indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) b)"
  shows "indices_tm 1 0 b"
proof -
  obtain x where fresh: "x |\<notin>| L" using exists_fresh_nat[of L] by blast
  show ?thesis using all_open[rule_format, OF fresh]
    by (simp add: indices_open_tm_tm_var)
qed

lemma indices_co_binder_tm:
  assumes all_open: "\<forall>x. x |\<notin>| L \<longrightarrow>
    indices_co 0 0 (open_co_wrt_tm_rec 0 (a_Var_f x) b)"
  shows "indices_co 1 0 b"
proof -
  obtain x where fresh: "x |\<notin>| L" using exists_fresh_nat[of L] by blast
  show ?thesis using all_open[rule_format, OF fresh]
    by (simp add: indices_open_tm_co_var)
qed

lemma indices_tm_binder_co:
  assumes all_open: "\<forall>x. x |\<notin>| L \<longrightarrow>
    indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f x) b)"
  shows "indices_tm 0 1 b"
proof -
  obtain x where fresh: "x |\<notin>| L" using exists_fresh_nat[of L] by blast
  show ?thesis using all_open[rule_format, OF fresh]
    by (simp add: indices_open_co_tm_var)
qed

lemma indices_co_binder_co:
  assumes all_open: "\<forall>x. x |\<notin>| L \<longrightarrow>
    indices_co 0 0 (open_co_wrt_co_rec 0 (g_Var_f x) b)"
  shows "indices_co 0 1 b"
proof -
  obtain x where fresh: "x |\<notin>| L" using exists_fresh_nat[of L] by blast
  show ?thesis using all_open[rule_format, OF fresh]
    by (simp add: indices_open_co_co_var)
qed

fun closed_sort where
  "closed_sort (Tm a) = indices_tm 0 0 a"
| "closed_sort (Co p) = indices_constraint 0 0 p"

lemma ann_indices:
  "AnnPropWff G1 p \<Longrightarrow> indices_constraint 0 0 p"
  "AnnTyping G2 a A \<Longrightarrow> indices_tm 0 0 a \<and> indices_tm 0 0 A"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> indices_co 0 0 g3 \<and> indices_constraint 0 0 p1 \<and> indices_constraint 0 0 p2"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> indices_co 0 0 g4 \<and> indices_tm 0 0 a4 \<and> indices_tm 0 0 b4"
  "AnnCtx G5 \<Longrightarrow> \<forall>x t. binds x t G5 \<longrightarrow> closed_sort t"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  then show ?case by simp
next
  case (An_Star G)
  then show ?case by simp
next
  case (An_Var G x A)
  have type: "closed_sort (Tm A)"
    by (rule An_Var.IH(1)[THEN spec, THEN spec, THEN mp, OF An_Var.hyps(2)])
  then show ?case by simp
next
  case (An_Pi L A G B rho)
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) B)"
    using An_Pi.IH(1) by simp
  have closed_B: "indices_tm 1 0 B"
    by (rule indices_tm_binder_tm[OF opened_B])
  show ?case using An_Pi.IH(2) closed_B by simp
next
  case (An_Abs G A L a B rho)
  have opened_a: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) a)"
    using An_Abs.IH(2) by simp
  have closed_a: "indices_tm 1 0 a"
    by (rule indices_tm_binder_tm[OF opened_a])
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) B)"
    using An_Abs.IH(2) by simp
  have closed_B: "indices_tm 1 0 B"
    by (rule indices_tm_binder_tm[OF opened_B])
  show ?case using An_Abs.IH(1) closed_a closed_B by simp
next
  case (An_App G b rho A B a)
  have body: "indices_tm 1 0 B" using An_App.IH(1) by simp
  have argument: "indices_tm 0 0 a" using An_App.IH(2) by simp
  have "indices_tm 0 0 (open_tm_wrt_tm B a)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in \<open>simp\<close>)
  then show ?case using An_App.IH by simp
next
  case (An_Conv G a A g B)
  then show ?case by simp
next
  case (An_CPi G phi L B)
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f x) B)"
    using An_CPi.IH(2) by simp
  have closed_B: "indices_tm 0 1 B"
    by (rule indices_tm_binder_co[OF opened_B])
  show ?case using An_CPi.IH(1) closed_B by simp
next
  case (An_CAbs G phi L a B)
  have opened_a: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f x) a)"
    using An_CAbs.IH(2) by simp
  have closed_a: "indices_tm 0 1 a"
    by (rule indices_tm_binder_co[OF opened_a])
  have opened_B: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f x) B)"
    using An_CAbs.IH(2) by simp
  have closed_B: "indices_tm 0 1 B"
    by (rule indices_tm_binder_co[OF opened_B])
  show ?case using An_CAbs.IH(1) closed_a closed_B by simp
next
  case (An_CApp G a1 a b A1 B g)
  have body: "indices_tm 0 1 B" using An_CApp.IH(1) by simp
  have argument: "indices_co 0 0 g" using An_CApp.IH(2) by simp
  have "indices_tm 0 0 (open_tm_wrt_co B g)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in \<open>simp\<close>)
  then show ?case using An_CApp.IH by simp
next
  case (An_Fam G F a A)
  then show ?case by simp
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  then show ?case by simp
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  then show ?case by simp
next
  case (An_IsoSym G D g phi1 phi2)
  then show ?case by simp
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  then show ?case by simp
next
  case (An_Assn G c a b A D)
  have proposition_indices: "closed_sort (Co (Eq a b A))"
    by (rule An_Assn.IH(1)[THEN spec, THEN spec, THEN mp, OF An_Assn.hyps(2)])
  then show ?case by simp
next
  case (An_Refl G a A D)
  then show ?case by simp
next
  case (An_EraseEq G a A b B g D)
  then show ?case by simp
next
  case (An_Sym G b B a A g1 D g)
  then show ?case by simp
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  then show ?case by simp
next
  case (An_Beta G a1 B0 a2 B1 D)
  then show ?case by simp
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_co 0 0 (open_co_wrt_tm_rec 0 (a_Var_f x) g2)"
    using An_PiCong.IH(2) by simp
  have closed_evidence: "indices_co 1 0 g2"
    by (rule indices_co_binder_tm[OF opened_evidence])
  show ?case using An_PiCong.IH(1,3-5) closed_evidence by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_co 0 0 (open_co_wrt_tm_rec 0 (a_Var_f x) g2)"
    using An_AbsCong.IH(2) by simp
  have closed_evidence: "indices_co 1 0 g2"
    by (rule indices_co_binder_tm[OF opened_evidence])
  have opened_left: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) b1)"
    using An_AbsCong.IH(2) by simp
  have closed_left: "indices_tm 1 0 b1"
    by (rule indices_tm_binder_tm[OF opened_left])
  have opened_middle: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f x) b2)"
    using An_AbsCong.IH(2) by simp
  have closed_middle: "indices_tm 1 0 b2"
    by (rule indices_tm_binder_tm[OF opened_middle])
  have closed_coercion: "indices_co 0 0 g1" using An_AbsCong.IH(1) by simp
  have opened_right: "\<forall>x. x |\<notin>| L \<longrightarrow> indices_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x))"
  proof (intro allI impI)
    fix x assume fresh: "x |\<notin>| L"
    have cast: "indices_tm 0 0 (a_Conv (a_Var_f x) (g_Sym g1))" using closed_coercion by simp
    have "indices_tm 0 0 (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))"
      by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF cast le_refl])
         (use closed_middle in \<open>simp\<close>)
    then show "indices_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x))"
      using An_AbsCong.hyps(2)[rule_format, OF fresh] by simp
  qed
  have closed_right: "indices_tm 1 0 b3" by (rule indices_tm_binder_tm[OF opened_right])
  show ?case using An_AbsCong.IH(1,3,4) closed_evidence closed_left closed_middle closed_right by simp
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  then show ?case by simp
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  then show ?case by simp
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have B1: "indices_tm 1 0 B1" and B2: "indices_tm 1 0 B2" using An_PiSnd.IH(1) by simp_all
  have a1: "indices_tm 0 0 a1" and a2: "indices_tm 0 0 a2" using An_PiSnd.IH by simp_all
  have opened1: "indices_tm 0 0 (open_tm_wrt_tm B1 a1)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF a1 le_refl]) (use B1 in \<open>simp\<close>)
  have opened2: "indices_tm 0 0 (open_tm_wrt_tm B2 a2)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF a2 le_refl]) (use B2 in \<open>simp\<close>)
  show ?case using An_PiSnd.IH opened1 opened2 by simp
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_co 0 0 (open_co_wrt_co_rec 0 (g_Var_f x) g3)"
    using An_CPiCong.IH(2) by simp
  have closed_evidence: "indices_co 0 1 g3"
    by (rule indices_co_binder_co[OF opened_evidence])
  show ?case using An_CPiCong.IH(1,3-5) closed_evidence by simp
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  have opened_evidence: "\<forall>x. x |\<notin>| L \<longrightarrow>
      indices_co 0 0 (open_co_wrt_co_rec 0 (g_Var_f x) g3)"
    using An_CAbsCong.IH(2) by simp
  have closed_evidence: "indices_co 0 1 g3"
    by (rule indices_co_binder_co[OF opened_evidence])
  show ?case using An_CAbsCong.IH(1,3,5,6) closed_evidence by simp
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  then show ?case by simp
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  have B1: "indices_tm 0 1 B1" and B2: "indices_tm 0 1 B2" using An_CPiSnd.IH(1) by simp_all
  have a1: "indices_co 0 0 g2" and a2: "indices_co 0 0 g3" using An_CPiSnd.IH by simp_all
  have opened1: "indices_tm 0 0 (open_tm_wrt_co B1 g2)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF a1 le_refl]) (use B1 in \<open>simp\<close>)
  have opened2: "indices_tm 0 0 (open_tm_wrt_co B2 g3)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF a2 le_refl]) (use B2 in \<open>simp\<close>)
  show ?case using An_CPiSnd.IH opened1 opened2 by simp
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  then show ?case by simp
next
  case (An_IsoSnd G D g a a' A b b' B)
  then show ?case by simp
next
  case An_Empty
  then show ?case by simp
next
  case (An_ConsTm G A x)
  then show ?case by auto
next
  case (An_ConsCo G phi c)
  then show ?case by auto
next
  case An_Sig_Empty
  then show ?case by simp
next
  case (An_Sig_ConsAx sg A a F)
  then show ?case by simp
qed

lemma size_open_tm_brs_var [simp]:
  "size (open_brs_wrt_tm_rec k (a_Var_f x) b_brs) = size b_brs"
and size_open_tm_tm_var [simp]:
  "size (open_tm_wrt_tm_rec k (a_Var_f x) b_tm) = size b_tm"
and size_open_tm_constraint_var [simp]:
  "size (open_constraint_wrt_tm_rec k (a_Var_f x) b_constraint) = size b_constraint"
and size_open_tm_co_var [simp]:
  "size (open_co_wrt_tm_rec k (a_Var_f x) b_co) = size b_co"
  by (induction k "a_Var_f x" b_brs and k "a_Var_f x" b_tm and k "a_Var_f x" b_constraint and k "a_Var_f x" b_co
      rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto split: if_splits)

lemma size_open_co_brs_var [simp]:
  "size (open_brs_wrt_co_rec k (g_Var_f x) b_brs) = size b_brs"
and size_open_co_tm_var [simp]:
  "size (open_tm_wrt_co_rec k (g_Var_f x) b_tm) = size b_tm"
and size_open_co_constraint_var [simp]:
  "size (open_constraint_wrt_co_rec k (g_Var_f x) b_constraint) = size b_constraint"
and size_open_co_co_var [simp]:
  "size (open_co_wrt_co_rec k (g_Var_f x) b_co) = size b_co"
  by (induction k "g_Var_f x" b_brs and k "g_Var_f x" b_tm and k "g_Var_f x" b_constraint and k "g_Var_f x" b_co
      rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto split: if_splits)

lemma indices_erase_tm:
  "indices_tm n m a \<Longrightarrow> indices_tm n m (erase_tm a)"
and indices_erase_brs:
  "indices_brs n m bs \<Longrightarrow> indices_brs n m (erase_brs bs)"
and indices_erase_constraint:
  "indices_constraint n m p \<Longrightarrow> indices_constraint n m (erase_constraint p)"
  by (induction a and bs and p arbitrary: n m and n m and n m rule: erase_tm_erase_brs_erase_constraint.induct)
     auto

lemma indices_lc_at_size:
  "(\<forall>a. size a = d \<longrightarrow> indices_tm 0 0 a \<longrightarrow> lc_tm a) \<and>
   (\<forall>g. size g = d \<longrightarrow> indices_co 0 0 g \<longrightarrow> lc_co g) \<and>
   (\<forall>bs. size bs = d \<longrightarrow> indices_brs 0 0 bs \<longrightarrow> lc_brs bs) \<and>
   (\<forall>p. size p = d \<longrightarrow> indices_constraint 0 0 p \<longrightarrow> lc_constraint p)"
proof (induction d rule: less_induct)
  case (less d)
  have smaller_tm: "\<And>b. size b < d \<Longrightarrow> indices_tm 0 0 b \<Longrightarrow> lc_tm b"
  proof -
    fix b assume small: "size b < d" and closed: "indices_tm 0 0 b"
    from less.IH[OF small] show "lc_tm b" using closed by blast
  qed
  have smaller_co: "\<And>b. size b < d \<Longrightarrow> indices_co 0 0 b \<Longrightarrow> lc_co b"
  proof -
    fix b assume small: "size b < d" and closed: "indices_co 0 0 b"
    from less.IH[OF small] show "lc_co b" using closed by blast
  qed
  have smaller_brs: "\<And>b. size b < d \<Longrightarrow> indices_brs 0 0 b \<Longrightarrow> lc_brs b"
  proof -
    fix b assume small: "size b < d" and closed: "indices_brs 0 0 b"
    from less.IH[OF small] show "lc_brs b" using closed by blast
  qed
  have smaller_constraint: "\<And>b. size b < d \<Longrightarrow> indices_constraint 0 0 b \<Longrightarrow> lc_constraint b"
  proof -
    fix b assume small: "size b < d" and closed: "indices_constraint 0 0 b"
    from less.IH[OF small] show "lc_constraint b" using closed by blast
  qed
  note smaller = smaller_tm smaller_co smaller_brs smaller_constraint
  note opened = indices_open_tm_tm_var[where k=0 and n=0 and m=0]
    indices_open_tm_co_var[where k=0 and n=0 and m=0]
    indices_open_co_tm_var[where k=0 and n=0 and m=0]
    indices_open_co_co_var[where k=0 and n=0 and m=0]
  show ?case
  proof (intro conjI allI impI)
    fix b assume size: "size (b :: tm) = d"
      and closed: "indices_tm 0 0 b"
    show "lc_tm b"
      using size closed by (cases b)
        (auto simp: opened intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: smaller)
  next
    fix b assume size: "size (b :: co) = d"
      and closed: "indices_co 0 0 b"
    show "lc_co b"
      using size closed by (cases b)
        (auto simp: opened intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: smaller)
  next
    fix b assume size: "size (b :: brs) = d"
      and closed: "indices_brs 0 0 b"
    show "lc_brs b"
      using size closed by (cases b)
        (auto simp: opened intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: smaller)
  next
    fix b assume size: "size (b :: f_constraint) = d"
      and closed: "indices_constraint 0 0 b"
    show "lc_constraint b"
      using size closed by (cases b)
        (auto simp: opened intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: smaller)
  qed
qed

lemma lc_indices:
  "lc_constraint p \<Longrightarrow> indices_constraint 0 0 p"
  "lc_co g \<Longrightarrow> indices_co 0 0 g"
  "lc_brs bs \<Longrightarrow> indices_brs 0 0 bs"
  "lc_tm a \<Longrightarrow> indices_tm 0 0 a"
proof (induction p and g and bs and a rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts)
  case lc_Eq
  then show ?case by simp
next
  case lc_g_Triv
  then show ?case by simp
next
  case lc_g_Var_f
  then show ?case by simp
next
  case lc_g_Beta
  then show ?case by simp
next
  case lc_g_Refl
  then show ?case by simp
next
  case lc_g_Refl2
  then show ?case by simp
next
  case lc_g_Sym
  then show ?case by simp
next
  case lc_g_Trans
  then show ?case by simp
next
  case (lc_g_PiCong g1 g2 rho)
  have "indices_co 0 0 (open_co_wrt_tm_rec 0 (a_Var_f 0) g2)"
    using lc_g_PiCong.IH(2)[THEN spec, of 0] by simp
  then have "indices_co 1 0 g2" by (simp add: indices_open_tm_co_var)
  then show ?case using lc_g_PiCong.IH(1) by simp
next
  case (lc_g_AbsCong g1 g2 rho)
  have "indices_co 0 0 (open_co_wrt_tm_rec 0 (a_Var_f 0) g2)"
    using lc_g_AbsCong.IH(2)[THEN spec, of 0] by simp
  then have "indices_co 1 0 g2" by (simp add: indices_open_tm_co_var)
  then show ?case using lc_g_AbsCong.IH(1) by simp
next
  case lc_g_AppCong
  then show ?case by simp
next
  case lc_g_PiFst
  then show ?case by simp
next
  case lc_g_CPiFst
  then show ?case by simp
next
  case lc_g_IsoSnd
  then show ?case by simp
next
  case lc_g_PiSnd
  then show ?case by simp
next
  case (lc_g_CPiCong g1 g3)
  have "indices_co 0 0 (open_co_wrt_co_rec 0 (g_Var_f 0) g3)"
    using lc_g_CPiCong.IH(2)[THEN spec, of 0] by simp
  then have "indices_co 0 1 g3" by (simp add: indices_open_co_co_var)
  then show ?case using lc_g_CPiCong.IH(1) by simp
next
  case (lc_g_CAbsCong g1 g3 g4)
  have "indices_co 0 0 (open_co_wrt_co_rec 0 (g_Var_f 0) g3)"
    using lc_g_CAbsCong.IH(2)[THEN spec, of 0] by simp
  then have "indices_co 0 1 g3" by (simp add: indices_open_co_co_var)
  then show ?case using lc_g_CAbsCong.IH(1,3) by simp
next
  case lc_g_CAppCong
  then show ?case by simp
next
  case lc_g_CPiSnd
  then show ?case by simp
next
  case lc_g_Cast
  then show ?case by simp
next
  case lc_g_EqCong
  then show ?case by simp
next
  case lc_g_IsoConv
  then show ?case by simp
next
  case lc_g_Eta
  then show ?case by simp
next
  case lc_g_Left
  then show ?case by simp
next
  case lc_g_Right
  then show ?case by simp
next
  case lc_br_None
  then show ?case by simp
next
  case lc_br_One
  then show ?case by simp
next
  case lc_a_Star
  then show ?case by simp
next
  case lc_a_Var_f
  then show ?case by simp
next
  case (lc_a_Abs A b rho)
  have "indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f 0) b)"
    using lc_a_Abs.IH(2)[THEN spec, of 0] by simp
  then have "indices_tm 1 0 b" by (simp add: indices_open_tm_tm_var)
  then show ?case using lc_a_Abs.IH(1) by simp
next
  case (lc_a_UAbs b rho)
  have "indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f 0) b)"
    using lc_a_UAbs.IH(1)[THEN spec, of 0] by simp
  then have "indices_tm 1 0 b" by (simp add: indices_open_tm_tm_var)
  then show ?case by simp
next
  case lc_a_App
  then show ?case by simp
next
  case lc_a_Fam
  then show ?case by simp
next
  case lc_a_Const
  then show ?case by simp
next
  case (lc_a_Pi A B rho)
  have "indices_tm 0 0 (open_tm_wrt_tm_rec 0 (a_Var_f 0) B)"
    using lc_a_Pi.IH(2)[THEN spec, of 0] by simp
  then have "indices_tm 1 0 B" by (simp add: indices_open_tm_tm_var)
  then show ?case using lc_a_Pi.IH(1) by simp
next
  case lc_a_Conv
  then show ?case by simp
next
  case (lc_a_CPi phi B)
  have "indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f 0) B)"
    using lc_a_CPi.IH(2)[THEN spec, of 0] by simp
  then have "indices_tm 0 1 B" by (simp add: indices_open_co_tm_var)
  then show ?case using lc_a_CPi.IH(1) by simp
next
  case (lc_a_CAbs phi b)
  have "indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f 0) b)"
    using lc_a_CAbs.IH(2)[THEN spec, of 0] by simp
  then have "indices_tm 0 1 b" by (simp add: indices_open_co_tm_var)
  then show ?case using lc_a_CAbs.IH(1) by simp
next
  case (lc_a_UCAbs b)
  have "indices_tm 0 0 (open_tm_wrt_co_rec 0 (g_Var_f 0) b)"
    using lc_a_UCAbs.IH(1)[THEN spec, of 0] by simp
  then have "indices_tm 0 1 b" by (simp add: indices_open_co_tm_var)
  then show ?case by simp
next
  case lc_a_CApp
  then show ?case by simp
next
  case lc_a_Bullet
  then show ?case by simp
next
  case lc_a_DataCon
  then show ?case by simp
next
  case lc_a_Case
  then show ?case by simp
qed

lemma indices_lc_tm:
  "indices_tm 0 0 t \<Longrightarrow> lc_tm t"
  by (rule indices_lc_at_size[of "size t", THEN conjunct1, THEN spec, THEN mp, OF refl, THEN mp])

lemma indices_lc_co:
  "indices_co 0 0 t \<Longrightarrow> lc_co t"
  by (rule indices_lc_at_size[of "size t", THEN conjunct2, THEN conjunct1, THEN spec, THEN mp, OF refl, THEN mp])

lemma indices_lc_brs:
  "indices_brs 0 0 t \<Longrightarrow> lc_brs t"
  by (rule indices_lc_at_size[of "size t", THEN conjunct2, THEN conjunct2, THEN conjunct1, THEN spec, THEN mp, OF refl, THEN mp])

lemma indices_lc_constraint:
  "indices_constraint 0 0 t \<Longrightarrow> lc_constraint t"
  by (rule indices_lc_at_size[of "size t", THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN spec, THEN mp, OF refl, THEN mp])

fun subst_brs :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> brs \<Rightarrow> brs"
  and subst_tm :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> tm \<Rightarrow> tm"
  and subst_constraint :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_constraint \<Rightarrow> f_constraint"
  and subst_co :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> co \<Rightarrow> co" where
  "subst_brs terms coercions (br_None) = (br_None)"
| "subst_brs terms coercions (br_One K a brs5) = (br_One K (subst_tm terms coercions a) (subst_brs terms coercions brs5))"
| "subst_tm terms coercions (a_Star) = (a_Star)"
| "subst_tm terms coercions (a_Var_b idx) = a_Var_b idx"
| "subst_tm terms coercions (a_Var_f x) = terms x"
| "subst_tm terms coercions (a_Abs rho A b) = (a_Abs rho (subst_tm terms coercions A) (subst_tm terms coercions b))"
| "subst_tm terms coercions (a_UAbs rho b) = (a_UAbs rho (subst_tm terms coercions b))"
| "subst_tm terms coercions (a_App a rho b) = (a_App (subst_tm terms coercions a) rho (subst_tm terms coercions b))"
| "subst_tm terms coercions (a_Fam F) = (a_Fam F)"
| "subst_tm terms coercions (a_Const T) = (a_Const T)"
| "subst_tm terms coercions (a_Pi rho A B) = (a_Pi rho (subst_tm terms coercions A) (subst_tm terms coercions B))"
| "subst_tm terms coercions (a_Conv a g) = (a_Conv (subst_tm terms coercions a) (subst_co terms coercions g))"
| "subst_tm terms coercions (a_CPi phi B) = (a_CPi (subst_constraint terms coercions phi) (subst_tm terms coercions B))"
| "subst_tm terms coercions (a_CAbs phi b) = (a_CAbs (subst_constraint terms coercions phi) (subst_tm terms coercions b))"
| "subst_tm terms coercions (a_UCAbs b) = (a_UCAbs (subst_tm terms coercions b))"
| "subst_tm terms coercions (a_CApp a g) = (a_CApp (subst_tm terms coercions a) (subst_co terms coercions g))"
| "subst_tm terms coercions (a_Bullet) = (a_Bullet)"
| "subst_tm terms coercions (a_DataCon K) = (a_DataCon K)"
| "subst_tm terms coercions (a_Case a brs5) = (a_Case (subst_tm terms coercions a) (subst_brs terms coercions brs5))"
| "subst_constraint terms coercions (Eq a b A) = (Eq (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A))"
| "subst_co terms coercions (g_Triv) = (g_Triv)"
| "subst_co terms coercions (g_Var_b idx) = (g_Var_b idx)"
| "subst_co terms coercions (g_Var_f c) = coercions c"
| "subst_co terms coercions (g_Beta a b) = (g_Beta (subst_tm terms coercions a) (subst_tm terms coercions b))"
| "subst_co terms coercions (g_Refl a) = (g_Refl (subst_tm terms coercions a))"
| "subst_co terms coercions (g_Refl2 a b g) = (g_Refl2 (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_co terms coercions g))"
| "subst_co terms coercions (g_Sym g) = (g_Sym (subst_co terms coercions g))"
| "subst_co terms coercions (g_Trans g1 g2) = (g_Trans (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_PiCong rho g1 g2) = (g_PiCong rho (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_AbsCong rho g1 g2) = (g_AbsCong rho (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_AppCong g1 rho g2) = (g_AppCong (subst_co terms coercions g1) rho (subst_co terms coercions g2))"
| "subst_co terms coercions (g_PiFst g) = (g_PiFst (subst_co terms coercions g))"
| "subst_co terms coercions (g_CPiFst g) = (g_CPiFst (subst_co terms coercions g))"
| "subst_co terms coercions (g_IsoSnd g) = (g_IsoSnd (subst_co terms coercions g))"
| "subst_co terms coercions (g_PiSnd g1 g2) = (g_PiSnd (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_CPiCong g1 g3) = (g_CPiCong (subst_co terms coercions g1) (subst_co terms coercions g3))"
| "subst_co terms coercions (g_CAbsCong g1 g3 g4) = (g_CAbsCong (subst_co terms coercions g1) (subst_co terms coercions g3) (subst_co terms coercions g4))"
| "subst_co terms coercions (g_CAppCong g g1 g2) = (g_CAppCong (subst_co terms coercions g) (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_CPiSnd g g1 g2) = (g_CPiSnd (subst_co terms coercions g) (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_Cast g1 g2) = (g_Cast (subst_co terms coercions g1) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_EqCong g1 A g2) = (g_EqCong (subst_co terms coercions g1) (subst_tm terms coercions A) (subst_co terms coercions g2))"
| "subst_co terms coercions (g_IsoConv phi1 phi2 g) = (g_IsoConv (subst_constraint terms coercions phi1) (subst_constraint terms coercions phi2) (subst_co terms coercions g))"
| "subst_co terms coercions (g_Eta a) = (g_Eta (subst_tm terms coercions a))"
| "subst_co terms coercions (g_Left g g') = (g_Left (subst_co terms coercions g) (subst_co terms coercions g'))"
| "subst_co terms coercions (g_Right g g') = (g_Right (subst_co terms coercions g) (subst_co terms coercions g'))"

definition closed_substitution where
  "closed_substitution terms coercions \<longleftrightarrow>
    (\<forall>x. indices_tm 0 0 (terms x)) \<and> (\<forall>c. indices_co 0 0 (coercions c))"

lemma subst_images_indices:
  assumes closed: "closed_substitution terms coercions"
  shows "indices_tm n m (terms x)" and "indices_co n m (coercions c)"
proof -
  have "indices_tm 0 0 (terms x)" using closed by (simp add: closed_substitution_def)
  then show "indices_tm n m (terms x)" by (rule indices_tm_mono) simp_all
  have "indices_co 0 0 (coercions c)" using closed by (simp add: closed_substitution_def)
  then show "indices_co n m (coercions c)" by (rule indices_co_mono) simp_all
qed

lemma indices_subst:
  assumes closed: "closed_substitution terms coercions"
  shows "indices_brs n m b_brs \<Longrightarrow> indices_brs n m (subst_brs terms coercions b_brs)"
    and "indices_tm n m b_tm \<Longrightarrow> indices_tm n m (subst_tm terms coercions b_tm)"
    and "indices_constraint n m b_constraint \<Longrightarrow> indices_constraint n m (subst_constraint terms coercions b_constraint)"
    and "indices_co n m b_co \<Longrightarrow> indices_co n m (subst_co terms coercions b_co)"
  by (induction n m b_brs and n m b_tm and n m b_constraint and n m b_co
      rule: indices_brs_indices_tm_indices_constraint_indices_co.induct)
     (simp_all add: subst_images_indices[OF closed])

lemma open_tm_subst_image_tm:
  "closed_substitution terms coercions \<Longrightarrow> open_tm_wrt_tm_rec k u (terms x) = terms x"
  by (rule open_tm_tm_indices_id[where n=0 and m=0])
     (simp_all add: subst_images_indices)

lemma open_tm_subst_image_co:
  "closed_substitution terms coercions \<Longrightarrow> open_co_wrt_tm_rec k u (coercions c) = coercions c"
  by (rule open_tm_co_indices_id[where n=0 and m=0])
     (simp_all add: subst_images_indices)

lemma subst_open_tm:
  assumes closed: "closed_substitution terms coercions"
  shows "subst_brs terms coercions (open_brs_wrt_tm_rec k u b_brs) =
      open_brs_wrt_tm_rec k (subst_tm terms coercions u) (subst_brs terms coercions b_brs)"
  and "subst_tm terms coercions (open_tm_wrt_tm_rec k u b_tm) =
      open_tm_wrt_tm_rec k (subst_tm terms coercions u) (subst_tm terms coercions b_tm)"
  and "subst_constraint terms coercions (open_constraint_wrt_tm_rec k u b_constraint) =
      open_constraint_wrt_tm_rec k (subst_tm terms coercions u) (subst_constraint terms coercions b_constraint)"
  and "subst_co terms coercions (open_co_wrt_tm_rec k u b_co) =
      open_co_wrt_tm_rec k (subst_tm terms coercions u) (subst_co terms coercions b_co)"
  by (induction k u b_brs and k u b_tm and k u b_constraint and k u b_co
      rule: open_brs_wrt_tm_rec_open_tm_wrt_tm_rec_open_constraint_wrt_tm_rec_open_co_wrt_tm_rec.induct)
     (auto simp: open_tm_subst_image_tm[OF closed] open_tm_subst_image_co[OF closed] split: if_splits)

lemma open_co_subst_image_tm:
  "closed_substitution terms coercions \<Longrightarrow> open_tm_wrt_co_rec k u (terms x) = terms x"
  by (rule open_co_tm_indices_id[where n=0 and m=0])
     (simp_all add: subst_images_indices)

lemma open_co_subst_image_co:
  "closed_substitution terms coercions \<Longrightarrow> open_co_wrt_co_rec k u (coercions c) = coercions c"
  by (rule open_co_co_indices_id[where n=0 and m=0])
     (simp_all add: subst_images_indices)

lemma subst_open_co:
  assumes closed: "closed_substitution terms coercions"
  shows "subst_brs terms coercions (open_brs_wrt_co_rec k u b_brs) =
      open_brs_wrt_co_rec k (subst_co terms coercions u) (subst_brs terms coercions b_brs)"
  and "subst_tm terms coercions (open_tm_wrt_co_rec k u b_tm) =
      open_tm_wrt_co_rec k (subst_co terms coercions u) (subst_tm terms coercions b_tm)"
  and "subst_constraint terms coercions (open_constraint_wrt_co_rec k u b_constraint) =
      open_constraint_wrt_co_rec k (subst_co terms coercions u) (subst_constraint terms coercions b_constraint)"
  and "subst_co terms coercions (open_co_wrt_co_rec k u b_co) =
      open_co_wrt_co_rec k (subst_co terms coercions u) (subst_co terms coercions b_co)"
  by (induction k u b_brs and k u b_tm and k u b_constraint and k u b_co
      rule: open_brs_wrt_co_rec_open_tm_wrt_co_rec_open_constraint_wrt_co_rec_open_co_wrt_co_rec.induct)
     (auto simp: open_co_subst_image_tm[OF closed] open_co_subst_image_co[OF closed] split: if_splits)

lemma erase_subst_tm:
  "erase_tm (subst_tm terms coercions b) = subst_tm (\<lambda>x. erase_tm (terms x)) g_Var_f (erase_tm b)"
and erase_subst_brs:
  "erase_brs (subst_brs terms coercions bs) = subst_brs (\<lambda>x. erase_tm (terms x)) g_Var_f (erase_brs bs)"
and erase_subst_constraint:
  "erase_constraint (subst_constraint terms coercions p) =
   subst_constraint (\<lambda>x. erase_tm (terms x)) g_Var_f (erase_constraint p)"
  by (induction b and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma subst_fixed_brs:
  "(\<forall>x. x |\<in>| free_names_brs False b_brs \<longrightarrow> terms x = a_Var_f x) \<Longrightarrow>
    (\<forall>x. x |\<in>| free_names_brs True b_brs \<longrightarrow> coercions x = g_Var_f x) \<Longrightarrow>
    subst_brs terms coercions b_brs = b_brs"
and subst_fixed_tm:
  "(\<forall>x. x |\<in>| free_names_tm False b_tm \<longrightarrow> terms x = a_Var_f x) \<Longrightarrow>
    (\<forall>x. x |\<in>| free_names_tm True b_tm \<longrightarrow> coercions x = g_Var_f x) \<Longrightarrow>
    subst_tm terms coercions b_tm = b_tm"
and subst_fixed_constraint:
  "(\<forall>x. x |\<in>| free_names_constraint False b_constraint \<longrightarrow> terms x = a_Var_f x) \<Longrightarrow>
    (\<forall>x. x |\<in>| free_names_constraint True b_constraint \<longrightarrow> coercions x = g_Var_f x) \<Longrightarrow>
    subst_constraint terms coercions b_constraint = b_constraint"
and subst_fixed_co:
  "(\<forall>x. x |\<in>| free_names_co False b_co \<longrightarrow> terms x = a_Var_f x) \<Longrightarrow>
    (\<forall>x. x |\<in>| free_names_co True b_co \<longrightarrow> coercions x = g_Var_f x) \<Longrightarrow>
    subst_co terms coercions b_co = b_co"
  by (induction terms coercions b_brs and terms coercions b_tm and terms coercions b_constraint and terms coercions b_co
      rule: subst_brs_subst_tm_subst_constraint_subst_co.induct)
     auto

lemma subst_tm_open_close_brs:
  "subst_brs (a_Var_f(x := u)) g_Var_f b_brs = open_brs_wrt_tm_rec k u (close_brs_rec False k x b_brs)"
and subst_tm_open_close_tm:
  "subst_tm (a_Var_f(x := u)) g_Var_f b_tm = open_tm_wrt_tm_rec k u (close_tm_rec False k x b_tm)"
and subst_tm_open_close_constraint:
  "subst_constraint (a_Var_f(x := u)) g_Var_f b_constraint = open_constraint_wrt_tm_rec k u (close_constraint_rec False k x b_constraint)"
and subst_tm_open_close_co:
  "subst_co (a_Var_f(x := u)) g_Var_f b_co = open_co_wrt_tm_rec k u (close_co_rec False k x b_co)"
  by (induction "False" k x b_brs and "False" k x b_tm and "False" k x b_constraint and "False" k x b_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits)

lemma subst_co_open_close_brs:
  "subst_brs a_Var_f (g_Var_f(x := u)) b_brs = open_brs_wrt_co_rec k u (close_brs_rec True k x b_brs)"
and subst_co_open_close_tm:
  "subst_tm a_Var_f (g_Var_f(x := u)) b_tm = open_tm_wrt_co_rec k u (close_tm_rec True k x b_tm)"
and subst_co_open_close_constraint:
  "subst_constraint a_Var_f (g_Var_f(x := u)) b_constraint = open_constraint_wrt_co_rec k u (close_constraint_rec True k x b_constraint)"
and subst_co_open_close_co:
  "subst_co a_Var_f (g_Var_f(x := u)) b_co = open_co_wrt_co_rec k u (close_co_rec True k x b_co)"
  by (induction "True" k x b_brs and "True" k x b_tm and "True" k x b_constraint and "True" k x b_co
      rule: close_brs_rec_close_tm_rec_close_constraint_rec_close_co_rec.induct)
     (auto split: if_splits)

lemma free_names_subst_brs:
  "free_names_brs flag (subst_brs terms coercions b_brs) =
    ffUnion ((\<lambda>x. free_names_tm flag (terms x)) |`| free_names_brs False b_brs) |\<union>|
    ffUnion ((\<lambda>x. free_names_co flag (coercions x)) |`| free_names_brs True b_brs)"
and free_names_subst_tm:
  "free_names_tm flag (subst_tm terms coercions b_tm) =
    ffUnion ((\<lambda>x. free_names_tm flag (terms x)) |`| free_names_tm False b_tm) |\<union>|
    ffUnion ((\<lambda>x. free_names_co flag (coercions x)) |`| free_names_tm True b_tm)"
and free_names_subst_constraint:
  "free_names_constraint flag (subst_constraint terms coercions b_constraint) =
    ffUnion ((\<lambda>x. free_names_tm flag (terms x)) |`| free_names_constraint False b_constraint) |\<union>|
    ffUnion ((\<lambda>x. free_names_co flag (coercions x)) |`| free_names_constraint True b_constraint)"
and free_names_subst_co:
  "free_names_co flag (subst_co terms coercions b_co) =
    ffUnion ((\<lambda>x. free_names_tm flag (terms x)) |`| free_names_co False b_co) |\<union>|
    ffUnion ((\<lambda>x. free_names_co flag (coercions x)) |`| free_names_co True b_co)"
  by (induction terms coercions b_brs and terms coercions b_tm and terms coercions b_constraint and terms coercions b_co
      rule: subst_brs_subst_tm_subst_constraint_subst_co.induct)
     (auto simp: fimage_funion)

lemma free_names_tm_sort_co:
  "free_names_co False g = fv_tm_tm_co g"
and free_names_tm_sort_brs:
  "free_names_brs False bs = fv_tm_tm_brs bs"
and free_names_tm_sort_tm:
  "free_names_tm False a = fv_tm_tm_tm a"
and free_names_tm_sort_constraint:
  "free_names_constraint False p = fv_tm_tm_constraint p"
  by (induction g and bs and a and p rule: fv_tm_tm_co_fv_tm_tm_brs_fv_tm_tm_tm_fv_tm_tm_constraint.induct)
     auto

definition supported_substitution where
  "supported_substitution S terms coercions \<longleftrightarrow>
    (\<forall>x. x |\<notin>| S \<longrightarrow> terms x = a_Var_f x \<and> coercions x = g_Var_f x)"

definition introduced_names where
  "introduced_names S terms coercions =
    ffUnion ((\<lambda>x. free_names_tm False (terms x) |\<union>| free_names_co False (coercions x)) |`| S)"

lemma subst_vars_outside:
  "supported_substitution S terms coercions \<Longrightarrow> x |\<notin>| S \<Longrightarrow>
   terms x = a_Var_f x \<and> coercions x = g_Var_f x"
  by (auto simp: supported_substitution_def)

lemma subst_preserves_absence:
  assumes support: "supported_substitution S terms coercions"
    and before: "x |\<notin>| free_names_tm False a"
    and new: "x |\<notin>| introduced_names S terms coercions"
  shows "x |\<notin>| free_names_tm False (subst_tm terms coercions a)"
proof -
  have terms: "\<forall>y. y |\<in>| free_names_tm False a \<longrightarrow> x |\<notin>| free_names_tm False (terms y)"
  proof (intro allI impI)
    fix y assume free: "y |\<in>| free_names_tm False a"
    show "x |\<notin>| free_names_tm False (terms y)"
    proof (cases "y |\<in>| S")
      case True
      then show ?thesis using new by (auto simp: introduced_names_def ffUnion.rep_eq fimage.rep_eq)
    next
      case False
      from subst_vars_outside[OF support False, THEN conjunct1] free before
      show ?thesis by auto
    qed
  qed
  have coercions: "\<forall>y. x |\<notin>| free_names_co False (coercions y)"
  proof
    fix y show "x |\<notin>| free_names_co False (coercions y)"
    proof (cases "y |\<in>| S")
      case True
      then show ?thesis using new by (auto simp: introduced_names_def ffUnion.rep_eq fimage.rep_eq)
    next
      case False
      then show ?thesis using subst_vars_outside[OF support False, THEN conjunct2] by simp
    qed
  qed
  show ?thesis using terms coercions by (auto simp: free_names_subst_tm ffUnion.rep_eq fimage.rep_eq)
qed

lemma subst_RhoCheck:
  assumes check: "RhoCheck rho x a" and support: "supported_substitution S terms coercions"
    and fresh: "x |\<notin>| introduced_names S terms coercions"
  shows "RhoCheck rho x (subst_tm terms coercions a)"
  using check
proof (cases rule: RhoCheck.cases)
  case Rho_Rel
  then show ?thesis by (simp add: Task.Rho_Rel)
next
  case Rho_IrrRel
  then have "x |\<notin>| free_names_tm False a" by (simp add: free_names_tm_sort_tm)
  from subst_preserves_absence[OF support this fresh] Rho_IrrRel
  show ?thesis by (auto simp: free_names_tm_sort_tm intro: Task.Rho_IrrRel)
qed

lemma lc_subst:
  assumes closed: "closed_substitution terms coercions"
   shows "lc_tm a \<Longrightarrow> lc_tm (subst_tm terms coercions a)"
   and "lc_co g \<Longrightarrow> lc_co (subst_co terms coercions g)"
   and "lc_constraint p \<Longrightarrow> lc_constraint (subst_constraint terms coercions p)"
proof -
  show "lc_tm a \<Longrightarrow> lc_tm (subst_tm terms coercions a)"
    using indices_lc_tm[OF indices_subst(2)[OF closed lc_indices(4)]] .
  show "lc_co g \<Longrightarrow> lc_co (subst_co terms coercions g)"
    using indices_lc_co[OF indices_subst(4)[OF closed lc_indices(2)]] .
  show "lc_constraint p \<Longrightarrow> lc_constraint (subst_constraint terms coercions p)"
    using indices_lc_constraint[OF indices_subst(3)[OF closed lc_indices(1)]] .
qed

lemma values_subst_body:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
              P (subst_tm terms coercions (open_tm_wrt_tm a (a_Var_f x)))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S) \<longrightarrow>
    P (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x))"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S)"
  then have term_image: "terms x = a_Var_f x" using subst_vars_outside[OF support, THEN conjunct1] by simp
  from body[THEN spec, of x] fresh show "P (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x))"
    by (simp add: subst_open_tm[OF closed] term_image)
qed

lemma subst_values:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
  shows "CoercedValue a \<Longrightarrow> CoercedValue (subst_tm terms coercions a)"
    and "Value b \<Longrightarrow> Value (subst_tm terms coercions b)"
    and "value_type c \<Longrightarrow> value_type (subst_tm terms coercions c)"
proof (induction a and b and c rule: CoercedValue_Value_value_type.inducts)
  case CV
  show ?case using CV  by (auto intro: Task.CV)
next
  case CC
  show ?case using CC lc_subst(2)[OF closed CC.hyps(1)] by (auto intro: Task.CC)
next
  case Value_Star
  show ?case using Value_Star  by (auto intro: Task.Value_Star)
next
  case Value_Pi
  show ?case using Value_Pi lc_subst(1)[OF closed Value_Pi.hyps(1)] lc_subst(1)[OF closed Value_Pi.hyps(2)] by (auto intro: Task.Value_Pi)
next
  case Value_CPi
  show ?case using Value_CPi lc_subst(3)[OF closed Value_CPi.hyps(1)] lc_subst(1)[OF closed Value_CPi.hyps(2)] by (auto intro: Task.Value_CPi)
next
  case Value_AbsRel
  show ?case using Value_AbsRel lc_subst(1)[OF closed Value_AbsRel.hyps(1)] lc_subst(1)[OF closed Value_AbsRel.hyps(2)] by (auto intro: Task.Value_AbsRel)
next
  case Value_UAbsRel
  show ?case using Value_UAbsRel lc_subst(1)[OF closed Value_UAbsRel.hyps(1)] by (auto intro: Task.Value_UAbsRel)
next
  case (Value_UAbsIrrel L a)
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule Task.Value_UAbsIrrel)
    apply (rule values_subst_body[OF closed support, where L=L])
    using Value_UAbsIrrel.IH by simp
next
  case (Value_AbsIrrel A L a)
  show ?case
    apply (simp only: subst_tm.simps)
    apply (rule Task.Value_AbsIrrel)
    using lc_subst(1)[OF closed Value_AbsIrrel.hyps(1)] apply simp
    apply (rule values_subst_body[OF closed support, where L=L])
    using Value_AbsIrrel.IH by simp
next
  case Value_CAbs
  show ?case using Value_CAbs lc_subst(3)[OF closed Value_CAbs.hyps(1)] lc_subst(1)[OF closed Value_CAbs.hyps(2)] by (auto intro: Task.Value_CAbs)
next
  case Value_UCAbs
  show ?case using Value_UCAbs lc_subst(1)[OF closed Value_UCAbs.hyps(1)] by (auto intro: Task.Value_UCAbs)
next
  case value_type_Star
  show ?case using value_type_Star  by (auto intro: Task.value_type_Star)
next
  case value_type_Pi
  show ?case using value_type_Pi lc_subst(1)[OF closed value_type_Pi.hyps(1)] lc_subst(1)[OF closed value_type_Pi.hyps(2)] by (auto intro: Task.value_type_Pi)
next
  case value_type_CPi
  show ?case using value_type_CPi lc_subst(3)[OF closed value_type_CPi.hyps(1)] lc_subst(1)[OF closed value_type_CPi.hyps(2)] by (auto intro: Task.value_type_CPi)
qed

lemma subst_sig_bind:
  "binds F (Ax a A) toplevel \<Longrightarrow>
   binds F (Ax (subst_tm terms coercions a) (subst_tm terms coercions A)) toplevel"
  by (simp add: toplevel_def an_toplevel_def erase_sig_def FixDef_def FixTy_def)

lemma subst_Beta:
  assumes step: "Beta a b" and closed: "closed_substitution terms coercions"
    and support: "supported_substitution S terms coercions"
  shows "Beta (subst_tm terms coercions a) (subst_tm terms coercions b)"
  using step
proof (cases rule: Beta.cases)
  case Beta_AppAbs
  then show ?thesis
    using lc_subst(1)[OF closed Beta_AppAbs(3)] subst_values(2)[OF closed support Beta_AppAbs(4)]
    by (auto simp: subst_open_tm[OF closed] intro: Task.Beta_AppAbs)
next
  case Beta_CAppCAbs
  then show ?thesis using lc_subst(1)[OF closed Beta_CAppCAbs(3)]
    by (auto simp: subst_open_co[OF closed] intro: Task.Beta_CAppCAbs)
next
  case Beta_Axiom
  show ?thesis
    using Beta_Axiom subst_sig_bind[OF Beta_Axiom(2), where terms=terms and coercions=coercions]
    by (auto intro: Task.Beta_Axiom)
qed

fun subst_sort where
  "subst_sort terms coercions (Tm A) = Tm (subst_tm terms coercions A)"
| "subst_sort terms coercions (Co p) = Co (subst_constraint terms coercions p)"

definition subst_available where
  "subst_available terms coercions G H D E \<longleftrightarrow>
    (\<forall>c a b A. c |\<in>| D \<longrightarrow> binds c (Co (Eq a b A)) G \<longrightarrow>
      AnnDefEq H E (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b))"

definition subst_env where
  "subst_env terms coercions G H \<longleftrightarrow>
    AnnCtx H \<and> (\<forall>x A. binds x (Tm A) G \<longrightarrow> AnnTyping H (terms x) (subst_tm terms coercions A))
       \<and> subst_available terms coercions G H (ctx_dom G) (ctx_dom H)"

lemma binds_in_ctx_dom:
  assumes bound: "binds x t G"
  shows "x |\<in>| ctx_dom G"
proof -
  have "fst (x,t) \<in> fst ` set G" by (rule imageI[OF bound])
  then show ?thesis by (simp add: fset_of_list.rep_eq)
qed

lemma subst_env_ctx:
  "subst_env terms coercions G H \<Longrightarrow> AnnCtx H"
  by (simp add: subst_env_def)

lemma subst_env_term:
  "subst_env terms coercions G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow>
   AnnTyping H (terms x) (subst_tm terms coercions A)"
  by (auto simp: subst_env_def)

lemma subst_env_full:
  "subst_env terms coercions G H \<Longrightarrow>
    subst_available terms coercions G H (ctx_dom G) (ctx_dom H)"
  by (simp add: subst_env_def)

lemma subst_available_eq:
  "subst_available terms coercions G H D E \<Longrightarrow> c |\<in>| D \<Longrightarrow>
   binds c (Co (Eq a b A)) G \<Longrightarrow>
   AnnDefEq H E (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
  by (auto simp: subst_available_def)

lemma subst_available_extend:
  assumes available: "subst_available terms coercions G H D E" and fresh: "x |\<notin>| D"
    and ctx: "AnnCtx ([(x,u)] @ H)"
  shows "subst_available terms coercions ([(x,t)] @ G) ([(x,u)] @ H) D E"
  unfolding subst_available_def
proof (intro allI impI)
  fix c a b A
  assume active: "c |\<in>| D" and binding: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
  with fresh have tail: "binds c (Co (Eq a b A)) G" by auto
  have inc: "set H \<subseteq> set ([(x,u)] @ H)" by auto
  show "AnnDefEq ([(x,u)] @ H) E (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
    by (rule ann_DefEq_weaken[OF subst_available_eq[OF available active tail] ctx inc])
qed

lemma subst_env_extend:
  assumes env: "subst_env terms coercions G H"
    and ctx: "AnnCtx ([(x, subst_sort terms coercions t)] @ H)"
    and term_image: "terms x = a_Var_f x"
    and coercion_image: "coercions x = g_Var_f x"
  shows "subst_env terms coercions ([(x,t)] @ G) ([(x, subst_sort terms coercions t)] @ H)"
proof -
  let ?H = "[(x, subst_sort terms coercions t)] @ H"
  have inc: "set H \<subseteq> set ?H" by auto
  have typed: "\<forall>y A. binds y (Tm A) ([(x,t)] @ G) \<longrightarrow>
      AnnTyping ?H (terms y) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix y A assume binding: "binds y (Tm A) ([(x,t)] @ G)"
    show "AnnTyping ?H (terms y) (subst_tm terms coercions A)"
    proof (cases "(y,Tm A) = (x,t)")
      case True
      then have "x=y" "t = Tm A" by simp_all
      then have target_binding: "binds y (Tm (subst_tm terms coercions A)) ?H" by simp
      show ?thesis using An_Var[OF ctx target_binding] True term_image by auto
    next
      case False
      with binding have "binds y (Tm A) G" by auto
      then show ?thesis by (rule ann_Typing_weaken[OF subst_env_term[OF env _] ctx inc])
    qed
  qed
  have coercion: "subst_available terms coercions ([(x,t)] @ G) ?H (ctx_dom ([(x,t)] @ G)) (ctx_dom ?H)"
    unfolding subst_available_def
  proof (intro allI impI)
    fix c a b A assume "c |\<in>| ctx_dom ([(x,t)] @ G)"
      and binding: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
    show "AnnDefEq ?H (ctx_dom ?H) (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
    proof (cases "(c, Co (Eq a b A)) = (x,t)")
      case True
      then have target_binding:
        "binds c (Co (Eq (subst_tm terms coercions a) (subst_tm terms coercions b)
          (subst_tm terms coercions A))) ?H" by auto
      from An_Assn[OF ctx target_binding binds_in_ctx_dom[OF target_binding]] True coercion_image
      show ?thesis by auto
    next
      case False
      with binding have tail: "binds c (Co (Eq a b A)) G" by auto
      from binds_in_ctx_dom[OF tail] have source_eq:
        "AnnDefEq H (ctx_dom H) (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
        by (rule subst_available_eq[OF subst_env_full[OF env] _ tail])
      show ?thesis by (rule ann_DefEq_full[OF ann_DefEq_weaken[OF source_eq ctx inc]])
    qed
  qed
  show ?thesis unfolding subst_env_def using ctx typed coercion by blast
qed

lemma subst_env_binder:
  assumes support: "supported_substitution S terms coercions"
    and env: "subst_env terms coercions G H"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions t)] @ H)"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>H'. subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow> P x H')"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| ctx_dom H) \<longrightarrow>
    P x ([(x,subst_sort terms coercions t)] @ H)"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| ctx_dom H)"
  let ?H = "[(x,subst_sort terms coercions t)] @ H"
  have outside: "x |\<notin>| L" "x |\<notin>| S" "x |\<notin>| ctx_dom H" using fresh by simp_all
  have wf: "AnnCtx ?H" by (rule extension[rule_format, OF outside(3)])
  have env': "subst_env terms coercions ([(x,t)] @ G) ?H"
    by (rule subst_env_extend[OF env wf subst_vars_outside[OF support outside(2), THEN conjunct1]
                            subst_vars_outside[OF support outside(2), THEN conjunct2]])
  have lifted: "\<forall>H'. subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow> P x H'"
    using body[THEN spec, THEN mp, OF outside(1)] by simp
  show "P x ?H" by (rule lifted[THEN spec, THEN mp, OF env'])
qed

lemma subst_available_binder:
  assumes support: "supported_substitution S terms coercions"
    and env: "subst_env terms coercions G H"
    and available: "subst_available terms coercions G H D E"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions t)] @ H)"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>H' E'. subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow>
        subst_available terms coercions ([(x,t)] @ G) H' D E' \<longrightarrow> P x H' E')"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| D |\<union>| ctx_dom H) \<longrightarrow>
    P x ([(x,subst_sort terms coercions t)] @ H) E"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| D |\<union>| ctx_dom H)"
  let ?H = "[(x,subst_sort terms coercions t)] @ H"
  have outside: "x |\<notin>| L" "x |\<notin>| S" "x |\<notin>| D" "x |\<notin>| ctx_dom H"
    using fresh by simp_all
  have wf: "AnnCtx ?H" by (rule extension[rule_format, OF outside(4)])
  have env': "subst_env terms coercions ([(x,t)] @ G) ?H"
    by (rule subst_env_extend[OF env wf subst_vars_outside[OF support outside(2), THEN conjunct1]
                            subst_vars_outside[OF support outside(2), THEN conjunct2]])
  have available': "subst_available terms coercions ([(x,t)] @ G) ?H D E"
    by (rule subst_available_extend[OF available outside(3) wf])
  have lifted: "\<forall>H' E'. subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow>
    subst_available terms coercions ([(x,t)] @ G) H' D E' \<longrightarrow> P x H' E'"
    using body[THEN spec, THEN mp, OF outside(1)] by simp
  show "P x ?H E" by (rule lifted[THEN spec, THEN spec, THEN mp, OF env', THEN mp, OF available'])
qed

lemma closed_erased_substitution:
  "closed_substitution terms coercions \<Longrightarrow> closed_substitution (\<lambda>x. erase_tm (terms x)) g_Var_f"
  by (auto simp: closed_substitution_def intro: indices_erase_tm)

lemma supported_erased_substitution:
  "supported_substitution S terms coercions \<Longrightarrow> supported_substitution S (\<lambda>x. erase_tm (terms x)) g_Var_f"
  by (auto simp: supported_substitution_def)

lemma subst_RhoCheck_body_erased:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f |\<union>| K) \<longrightarrow>
    RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)))"
proof (intro allI impI)
  fix x assume outside: "x |\<notin>| (L |\<union>| S |\<union>| introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f |\<union>| K)"
  then have xL: "x |\<notin>| L" and xS: "x |\<notin>| S"
    and fresh: "x |\<notin>| introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f" by simp_all
  have check: "RhoCheck rho x (subst_tm (\<lambda>v. erase_tm (terms v)) g_Var_f
       (erase_tm (open_tm_wrt_tm a (a_Var_f x))))"
    by (rule subst_RhoCheck[OF body[rule_format, OF xL] supported_erased_substitution[OF support] fresh])
  have opened: "subst_tm terms coercions (open_tm_wrt_tm a (a_Var_f x)) =
        open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)"
    by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
  have erased: "erase_tm (subst_tm terms coercions (open_tm_wrt_tm a (a_Var_f x))) =
    subst_tm (\<lambda>v. erase_tm (terms v)) g_Var_f (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    by (rule erase_subst_tm)
  have "subst_tm (\<lambda>v. erase_tm (terms v)) g_Var_f (erase_tm (open_tm_wrt_tm a (a_Var_f x))) =
        erase_tm (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x))"
    by (rule trans[OF erased[symmetric] arg_cong[OF opened, where f=erase_tm]])
  with check show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)))" by simp
qed

lemma subst_opening_tm:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
    and equality: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R) \<longrightarrow>
    open_tm_wrt_tm (subst_tm terms coercions B3) (a_Var_f x) =
    open_tm_wrt_tm (subst_tm terms coercions B2) (a_Conv (a_Var_f x) (g_Sym (subst_co terms coercions g)))"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R)"
  then have xL: "x |\<notin>| L" and xS: "x |\<notin>| S" by simp_all
  from arg_cong[OF equality[rule_format, OF xL], of "subst_tm terms coercions"]
  show "open_tm_wrt_tm (subst_tm terms coercions B3) (a_Var_f x) =
    open_tm_wrt_tm (subst_tm terms coercions B2) (a_Conv (a_Var_f x) (g_Sym (subst_co terms coercions g)))"
    by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
qed

lemma subst_opening_co:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
    and equality: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R) \<longrightarrow>
    open_tm_wrt_co (subst_tm terms coercions B3) (g_Var_f x) =
    open_tm_wrt_co (subst_tm terms coercions B2) (g_Cast (g_Var_f x) (g_Sym (subst_co terms coercions g)))"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R)"
  then have xL: "x |\<notin>| L" and xS: "x |\<notin>| S" by simp_all
  from arg_cong[OF equality[rule_format, OF xL], of "subst_tm terms coercions"]
  show "open_tm_wrt_co (subst_tm terms coercions B3) (g_Var_f x) =
    open_tm_wrt_co (subst_tm terms coercions B2) (g_Cast (g_Var_f x) (g_Sym (subst_co terms coercions g)))"
    by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
qed

lemma subst_fix_type:
  "binds F (Ax a A) an_toplevel \<Longrightarrow> subst_tm terms coercions A = A"
  by (simp add: an_toplevel_def FixTy_def)

lemma ann_substitution:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
  shows "AnnPropWff G1 p \<Longrightarrow> \<forall>H. subst_env terms coercions G1 H \<longrightarrow>
    AnnPropWff H (subst_constraint terms coercions p)"
  and "AnnTyping G2 a A \<Longrightarrow> \<forall>H. subst_env terms coercions G2 H \<longrightarrow>
    AnnTyping H (subst_tm terms coercions a) (subst_tm terms coercions A)"
  and "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> \<forall>H E. subst_env terms coercions G3 H \<longrightarrow>
    subst_available terms coercions G3 H D3 E \<longrightarrow>
    AnnIso H E (subst_co terms coercions g3) (subst_constraint terms coercions p1) (subst_constraint terms coercions p2)"
  and "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> \<forall>H E. subst_env terms coercions G4 H \<longrightarrow>
    subst_available terms coercions G4 H D4 E \<longrightarrow>
    AnnDefEq H E (subst_co terms coercions g4) (subst_tm terms coercions a4) (subst_tm terms coercions b4)"
  and "AnnCtx G5 \<Longrightarrow> True"
  and "AnnSig S' \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S'
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnPropWff H (subst_constraint terms coercions (Eq a b A))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Wff[where ?B.0="(subst_tm terms coercions B)"])
      using An_Wff.IH(1)[rule_format, OF env] apply simp
      using An_Wff.IH(2)[rule_format, OF env] apply simp
      using An_Wff.hyps(3) by (simp add: erase_subst_tm)
  qed
next
  case (An_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnTyping H (subst_tm terms coercions a_Star) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Star)
      using subst_env_ctx[OF env] by simp
  qed
next
  case (An_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnTyping H (subst_tm terms coercions (a_Var_f x)) (subst_tm terms coercions A)"
      using subst_env_term[OF env An_Var.hyps(2)] by simp
  qed
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = ann_term_extension[OF subst_env_ctx[OF env] An_Pi.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Tm A))] @ H)"
      using extension by simp
    note lifted = subst_env_binder[OF support env extension' An_Pi.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnTyping ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnTyping H (subst_tm terms coercions (a_Pi rho A B)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Pi[where ?L.0="?L"])
      using bodies apply simp
      using An_Pi.IH(2)[rule_format, OF env] by simp
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = ann_term_extension[OF subst_env_ctx[OF env] An_Abs.IH(1)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Tm A))] @ H)"
      using extension by simp
    note lifted = subst_env_binder[OF support env extension' An_Abs.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnTyping ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnTyping H (subst_tm terms coercions (a_Abs rho A a)) (subst_tm terms coercions (a_Pi rho A B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Abs[where ?L.0="?L"])
      using An_Abs.IH(1)[rule_format, OF env] apply simp
      using bodies apply simp
      using subst_RhoCheck_body_erased[OF closed support An_Abs.hyps(2), where K="ctx_dom H"] by (simp add: funion_assoc)
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnTyping H (subst_tm terms coercions (a_App b rho a)) (subst_tm terms coercions (open_tm_wrt_tm B a))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_App[where ?A.0="(subst_tm terms coercions A)"])
      using An_App.IH(1)[rule_format, OF env] apply simp
      using An_App.IH(2)[rule_format, OF env] by simp
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnTyping H (subst_tm terms coercions (a_Conv a g)) (subst_tm terms coercions B)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Conv[where ?A.0="(subst_tm terms coercions A)"])
      using An_Conv.IH(1)[rule_format, OF env] apply simp
      using An_Conv.IH(2)[rule_format, OF env subst_env_full[OF env]] apply simp
      using An_Conv.IH(3)[rule_format, OF env] by simp
  qed
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = ann_co_extension[OF subst_env_ctx[OF env] An_CPi.IH(1)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Co phi))] @ H)"
      using extension by simp
    note lifted = subst_env_binder[OF support env extension' An_CPi.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnTyping ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnTyping H (subst_tm terms coercions (a_CPi phi B)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CPi[where ?L.0="?L"])
      using An_CPi.IH(1)[rule_format, OF env] apply simp
      using bodies by simp
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = ann_co_extension[OF subst_env_ctx[OF env] An_CAbs.IH(1)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Co phi))] @ H)"
      using extension by simp
    note lifted = subst_env_binder[OF support env extension' An_CAbs.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnTyping ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnTyping H (subst_tm terms coercions (a_CAbs phi a)) (subst_tm terms coercions (a_CPi phi B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CAbs[where ?L.0="?L"])
      using An_CAbs.IH(1)[rule_format, OF env] apply simp
      using bodies by simp
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    show "AnnTyping H (subst_tm terms coercions (a_CApp a1 g)) (subst_tm terms coercions (open_tm_wrt_co B g))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CApp[where ?a.0="(subst_tm terms coercions a)" and ?b.0="(subst_tm terms coercions b)" and ?A1.0="(subst_tm terms coercions A1)"])
      using An_CApp.IH(1)[rule_format, OF env] apply simp
      using An_CApp.IH(2)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H assume env: "subst_env terms coercions G H"
    have "AnnTyping H (a_Fam F) A"
      by (rule Task.An_Fam[OF subst_env_ctx[OF env] An_Fam.hyps(2,3)])
    then show "AnnTyping H (subst_tm terms coercions (a_Fam F)) (subst_tm terms coercions A)" using subst_fix_type[OF An_Fam.hyps(2)] by simp
  qed
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnIso H E (subst_co terms coercions (g_EqCong g1 A g2)) (subst_constraint terms coercions (Eq A1 B1 A)) (subst_constraint terms coercions (Eq A2 B2 A))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_PropCong)
      using An_PropCong.IH(1)[rule_format, OF env available] apply simp
      using An_PropCong.IH(2)[rule_format, OF env available] apply simp
      using An_PropCong.IH(3)[rule_format, OF env] apply simp
      using An_PropCong.IH(4)[rule_format, OF env] by simp
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnIso H E (subst_co terms coercions (g_CPiFst g)) (subst_constraint terms coercions phi1) (subst_constraint terms coercions phi2)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CPiFst[where ?A2.0="(subst_tm terms coercions A2)" and ?B2.0="(subst_tm terms coercions B2)"])
      using An_CPiFst.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnIso H E (subst_co terms coercions (g_Sym g)) (subst_constraint terms coercions phi2) (subst_constraint terms coercions phi1)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_IsoSym)
      using An_IsoSym.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnIso H E (subst_co terms coercions (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g)) (subst_constraint terms coercions (Eq a1 a2 A)) (subst_constraint terms coercions (Eq a1' a2' B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_IsoConv)
      using An_IsoConv.IH(1)[rule_format, OF env available] apply simp
      using An_IsoConv.IH(2)[rule_format, OF env] apply simp
      using An_IsoConv.IH(3)[rule_format, OF env] apply simp
      using An_IsoConv.hyps(4) apply (simp add: erase_subst_tm)
      using An_IsoConv.hyps(5) by (simp add: erase_subst_tm)
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Var_f c)) (subst_tm terms coercions a) (subst_tm terms coercions b)"
      using subst_available_eq[OF available An_Assn.hyps(3,2)] by simp
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Refl a)) (subst_tm terms coercions a) (subst_tm terms coercions a)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Refl[where ?A.0="(subst_tm terms coercions A)"])
      using An_Refl.IH(1)[rule_format, OF env] by simp
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Refl2 a b g)) (subst_tm terms coercions a) (subst_tm terms coercions b)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_EraseEq[where ?A.0="(subst_tm terms coercions A)" and ?B.0="(subst_tm terms coercions B)"])
      using An_EraseEq.IH(1)[rule_format, OF env] apply simp
      using An_EraseEq.IH(2)[rule_format, OF env] apply simp
      using An_EraseEq.hyps(3) apply (simp add: erase_subst_tm)
      using An_EraseEq.IH(3)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Sym g)) (subst_tm terms coercions a) (subst_tm terms coercions b)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Sym[where ?B.0="(subst_tm terms coercions B)" and ?A.0="(subst_tm terms coercions A)" and ?g1.0="(subst_co terms coercions g1)"])
      using An_Sym.IH(1)[rule_format, OF env] apply simp
      using An_Sym.IH(2)[rule_format, OF env] apply simp
      using An_Sym.IH(3)[rule_format, OF env subst_env_full[OF env]] apply simp
      using An_Sym.IH(4)[rule_format, OF env available] by simp
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Trans g1 g2)) (subst_tm terms coercions a) (subst_tm terms coercions b)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Trans[where ?a1.0="(subst_tm terms coercions a1)" and ?A.0="(subst_tm terms coercions A)" and ?A1.0="(subst_tm terms coercions A1)" and ?g3.0="(subst_co terms coercions g3)"])
      using An_Trans.IH(1)[rule_format, OF env available] apply simp
      using An_Trans.IH(2)[rule_format, OF env available] apply simp
      using An_Trans.IH(3)[rule_format, OF env] apply simp
      using An_Trans.IH(4)[rule_format, OF env] apply simp
      using An_Trans.IH(5)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Beta a1 a2)) (subst_tm terms coercions a1) (subst_tm terms coercions a2)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Beta[where ?B0.0="(subst_tm terms coercions B0)" and ?B1.0="(subst_tm terms coercions B1)"])
      using An_Beta.IH(1)[rule_format, OF env] apply simp
      using An_Beta.IH(2)[rule_format, OF env] apply simp
      using An_Beta.hyps(3) apply (simp add: erase_subst_tm)
      using subst_Beta[OF An_Beta.hyps(4) closed_erased_substitution[OF closed] supported_erased_substitution[OF support]] by (simp add: erase_subst_tm)
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    have domain: "AnnTyping H (subst_tm terms coercions A1) a_Star"
      using An_PiCong.IH(3)[rule_format, OF env] by (simp only: subst_tm.simps) (cases rule: ann_Pi_formE; assumption)
    note extension = ann_term_extension[OF subst_env_ctx[OF env] domain]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Tm A1))] @ H)"
      using extension by simp
    note lifted = subst_available_binder[OF support env available extension' An_PiCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_co_wrt_tm (subst_co terms coercions g2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnDefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_co_wrt_tm (subst_co terms coercions g2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B2) (a_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnDefEq H E (subst_co terms coercions (g_PiCong rho g1 g2)) (subst_tm terms coercions (a_Pi rho A1 B1)) (subst_tm terms coercions (a_Pi rho A2 B3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_PiCong[where ?L.0="?L" and ?B2.0="(subst_tm terms coercions B2)"])
      using An_PiCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using subst_opening_tm[OF closed support An_PiCong.hyps(2), where R="?R |\<union>| D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using An_PiCong.IH(3)[rule_format, OF env] apply simp
      using An_PiCong.IH(4)[rule_format, OF env] apply simp
      using An_PiCong.IH(5)[rule_format, OF env] by simp
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    note extension = ann_term_extension[OF subst_env_ctx[OF env] An_AbsCong.IH(3)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Tm A1))] @ H)"
      using extension by simp
    note lifted = subst_available_binder[OF support env available extension' An_AbsCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_co_wrt_tm (subst_co terms coercions g2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnDefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_co_wrt_tm (subst_co terms coercions g2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b2) (a_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnDefEq H E (subst_co terms coercions (g_AbsCong rho g1 g2)) (subst_tm terms coercions (a_Abs rho A1 b1)) (subst_tm terms coercions (a_Abs rho A2 b3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_AbsCong[where ?L.0="?L" and ?b2.0="(subst_tm terms coercions b2)" and ?B.0="(subst_tm terms coercions B)"])
      using An_AbsCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using subst_opening_tm[OF closed support An_AbsCong.hyps(2), where R="?R |\<union>| D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using An_AbsCong.IH(3)[rule_format, OF env] apply simp
      using An_AbsCong.IH(4)[rule_format, OF env] apply simp
      using subst_RhoCheck_body_erased[OF closed support An_AbsCong.hyps(5), where K="D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using subst_RhoCheck_body_erased[OF closed support An_AbsCong.hyps(6), where K="D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using An_AbsCong.IH(5)[rule_format, OF env] by simp
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_AppCong g1 rho g2)) (subst_tm terms coercions (a_App a1 rho a2)) (subst_tm terms coercions (a_App b1 rho b2))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_AppCong[where ?A.0="(subst_tm terms coercions A)" and ?B.0="(subst_tm terms coercions B)" and ?g3.0="(subst_co terms coercions g3)"])
      using An_AppCong.IH(1)[rule_format, OF env available] apply simp
      using An_AppCong.IH(2)[rule_format, OF env available] apply simp
      using An_AppCong.IH(3)[rule_format, OF env] apply simp
      using An_AppCong.IH(4)[rule_format, OF env] apply simp
      using An_AppCong.IH(5)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_PiFst g)) (subst_tm terms coercions A1) (subst_tm terms coercions A2)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_PiFst[where ?rho.0="rho" and ?B1.0="(subst_tm terms coercions B1)" and ?B2.0="(subst_tm terms coercions B2)"])
      using An_PiFst.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_PiSnd g1 g2)) (subst_tm terms coercions (open_tm_wrt_tm B1 a1)) (subst_tm terms coercions (open_tm_wrt_tm B2 a2))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_PiSnd[where ?rho.0="rho" and ?A1.0="(subst_tm terms coercions A1)" and ?A2.0="(subst_tm terms coercions A2)"])
      using An_PiSnd.IH(1)[rule_format, OF env available] apply simp
      using An_PiSnd.IH(2)[rule_format, OF env available] apply simp
      using An_PiSnd.IH(3)[rule_format, OF env] apply simp
      using An_PiSnd.IH(4)[rule_format, OF env] by simp
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    have domain: "AnnPropWff H (subst_constraint terms coercions phi1)"
      using An_CPiCong.IH(3)[rule_format, OF env] by (simp only: subst_tm.simps) (cases rule: ann_CPi_formE; assumption)
    note extension = ann_co_extension[OF subst_env_ctx[OF env] domain]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Co phi1))] @ H)"
      using extension by simp
    note lifted = subst_available_binder[OF support env available extension' An_CPiCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_co_wrt_co (subst_co terms coercions g3) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B1) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnDefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_co_wrt_co (subst_co terms coercions g3) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B1) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B2) (g_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnDefEq H E (subst_co terms coercions (g_CPiCong g1 g3)) (subst_tm terms coercions (a_CPi phi1 B1)) (subst_tm terms coercions (a_CPi phi2 B3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CPiCong[where ?L.0="?L" and ?B2.0="(subst_tm terms coercions B2)"])
      using An_CPiCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using subst_opening_co[OF closed support An_CPiCong.hyps(2), where R="?R |\<union>| D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using An_CPiCong.IH(3)[rule_format, OF env] apply simp
      using An_CPiCong.IH(4)[rule_format, OF env] apply simp
      using An_CPiCong.IH(5)[rule_format, OF env] by simp
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    let ?R = "introduced_names S (\<lambda>v. erase_tm (terms v)) g_Var_f"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    have domain: "AnnPropWff H (subst_constraint terms coercions phi1)"
      using An_CAbsCong.IH(3)[rule_format, OF env] by (simp only: subst_tm.simps) (cases rule: ann_CAbs_formE; assumption)
    note extension = ann_co_extension[OF subst_env_ctx[OF env] domain]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> AnnCtx ([(x,subst_sort terms coercions (Co phi1))] @ H)"
      using extension by simp
    note lifted = subst_available_binder[OF support env available extension' An_CAbsCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_co_wrt_co (subst_co terms coercions g3) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions a1) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions a2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "AnnDefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_co_wrt_co (subst_co terms coercions g3) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions a1) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions a2) (g_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "AnnDefEq H E (subst_co terms coercions (g_CAbsCong g1 g3 g4)) (subst_tm terms coercions (a_CAbs phi1 a1)) (subst_tm terms coercions (a_CAbs phi2 a3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CAbsCong[where ?L.0="?L" and ?a2.0="(subst_tm terms coercions a2)" and ?B1.0="(subst_tm terms coercions B1)" and ?B.0="(subst_tm terms coercions B)" and ?B2.0="(subst_tm terms coercions B2)"])
      using An_CAbsCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using subst_opening_co[OF closed support An_CAbsCong.hyps(2), where R="?R |\<union>| D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using An_CAbsCong.IH(3)[rule_format, OF env] apply simp
      using An_CAbsCong.IH(4)[rule_format, OF env] apply simp
      using An_CAbsCong.IH(5)[rule_format, OF env] apply simp
      using An_CAbsCong.IH(6)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_CAppCong g1 g2 g3)) (subst_tm terms coercions (a_CApp a1 g2)) (subst_tm terms coercions (a_CApp b1 g3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CAppCong[where ?a2.0="(subst_tm terms coercions a2)" and ?b2.0="(subst_tm terms coercions b2)" and ?a3.0="(subst_tm terms coercions a3)" and ?b3.0="(subst_tm terms coercions b3)" and ?A.0="(subst_tm terms coercions A)" and ?B.0="(subst_tm terms coercions B)" and ?g4.0="(subst_co terms coercions g4)"])
      using An_CAppCong.IH(1)[rule_format, OF env available] apply simp
      using An_CAppCong.IH(2)[rule_format, OF env subst_env_full[OF env]] apply simp
      using An_CAppCong.IH(3)[rule_format, OF env subst_env_full[OF env]] apply simp
      using An_CAppCong.IH(4)[rule_format, OF env] apply simp
      using An_CAppCong.IH(5)[rule_format, OF env] apply simp
      using An_CAppCong.IH(6)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_CPiSnd g1 g2 g3)) (subst_tm terms coercions (open_tm_wrt_co B1 g2)) (subst_tm terms coercions (open_tm_wrt_co B2 g3))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_CPiSnd[where ?a.0="(subst_tm terms coercions a)" and ?a'.0="(subst_tm terms coercions a')" and ?A.0="(subst_tm terms coercions A)" and ?b.0="(subst_tm terms coercions b)" and ?b'.0="(subst_tm terms coercions b')" and ?B.0="(subst_tm terms coercions B)"])
      using An_CPiSnd.IH(1)[rule_format, OF env available] apply simp
      using An_CPiSnd.IH(2)[rule_format, OF env subst_env_full[OF env]] apply simp
      using An_CPiSnd.IH(3)[rule_format, OF env subst_env_full[OF env]] by simp
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_Cast g1 g2)) (subst_tm terms coercions b) (subst_tm terms coercions b')"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_Cast[where ?a.0="(subst_tm terms coercions a)" and ?a'.0="(subst_tm terms coercions a')" and ?A.0="(subst_tm terms coercions A)" and ?B.0="(subst_tm terms coercions B)"])
      using An_Cast.IH(1)[rule_format, OF env available] apply simp
      using An_Cast.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "subst_env terms coercions G H"
    assume available: "subst_available terms coercions G H D E"
    show "AnnDefEq H E (subst_co terms coercions (g_IsoSnd g)) (subst_tm terms coercions A) (subst_tm terms coercions B)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.An_IsoSnd[where ?a.0="(subst_tm terms coercions a)" and ?a'.0="(subst_tm terms coercions a')" and ?b.0="(subst_tm terms coercions b)" and ?b'.0="(subst_tm terms coercions b')"])
      using An_IsoSnd.IH(1)[rule_format, OF env available] by simp
  qed
next
  case An_Empty
  show ?case by simp
next
  case (An_ConsTm G A x)
  show ?case by simp
next
  case (An_ConsCo G phi c)
  show ?case by simp
next
  case An_Sig_Empty
  show ?case by simp
next
  case (An_Sig_ConsAx sg A a F)
  show ?case by simp
qed

lemma subst_scoped_tm:
  assumes scope: "tm_scoped G a"
    and identity: "\<forall>x. x |\<in>| ctx_dom G \<longrightarrow> terms x = a_Var_f x \<and> coercions x = g_Var_f x"
  shows "subst_tm terms coercions a = a"
  by (rule subst_fixed_tm)
     (use scope[THEN spec, of False] scope[THEN spec, of True] sorted_dom_in_ctx[of False G]
         sorted_dom_in_ctx[of True G] identity in \<open>auto simp: fsubset_iff\<close>)

lemma subst_scoped_constraint:
  assumes scope: "prop_scoped G p"
    and identity: "\<forall>x. x |\<in>| ctx_dom G \<longrightarrow> terms x = a_Var_f x \<and> coercions x = g_Var_f x"
  shows "subst_constraint terms coercions p = p"
  by (rule subst_fixed_constraint)
     (use scope[THEN spec, of False] scope[THEN spec, of True] sorted_dom_in_ctx[of False G]
         sorted_dom_in_ctx[of True G] identity in \<open>auto simp: fsubset_iff\<close>)

lemma subst_env_identity:
  assumes ctx: "AnnCtx G"
    and identity: "\<forall>x. x |\<in>| ctx_dom G \<longrightarrow> terms x = a_Var_f x \<and> coercions x = g_Var_f x"
  shows "subst_env terms coercions G G"
proof -
  have typed: "\<forall>x A. binds x (Tm A) G \<longrightarrow> AnnTyping G (terms x) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix x A assume bind: "binds x (Tm A) G"
    have type_scope: "sort_scoped G (Tm A)"
      by (rule ann_scope(5)[OF ctx, THEN spec, THEN spec, THEN mp, OF bind])
    then have scoped: "tm_scoped G A" by simp
    have A: "subst_tm terms coercions A = A" by (rule subst_scoped_tm[OF scoped identity])
    have image: "terms x = a_Var_f x"
      using identity[THEN spec, THEN mp, OF binds_in_ctx_dom[OF bind]] by simp
    show "AnnTyping G (terms x) (subst_tm terms coercions A)"
      unfolding image A by (rule An_Var[OF ctx bind])
  qed
  have evidence: "subst_available terms coercions G G (ctx_dom G) (ctx_dom G)"
    unfolding subst_available_def
  proof (intro allI impI)
    fix c a b A assume active: "c |\<in>| ctx_dom G" and bind: "binds c (Co (Eq a b A)) G"
    have prop_scope: "sort_scoped G (Co (Eq a b A))"
      by (rule ann_scope(5)[OF ctx, THEN spec, THEN spec, THEN mp, OF bind])
    then have "prop_scoped G (Eq a b A)" by simp
    from subst_scoped_constraint[OF this identity] have
      a: "subst_tm terms coercions a = a" and b: "subst_tm terms coercions b = b" by simp_all
    have image: "coercions c = g_Var_f c" using identity[THEN spec, THEN mp, OF active] by simp
    show "AnnDefEq G (ctx_dom G) (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
      unfolding image a b by (rule An_Assn[OF ctx bind active])
  qed
  show ?thesis using ctx typed evidence by (simp add: subst_env_def)
qed

lemma subst_env_head:
  assumes env: "subst_env terms coercions G H"
    and head_typing: "\<forall>A. t = Tm A \<longrightarrow> AnnTyping H (terms x) (subst_tm terms coercions A)"
    and evidence: "\<forall>a b A. t = Co (Eq a b A) \<longrightarrow>
      AnnDefEq H (ctx_dom H) (coercions x) (subst_tm terms coercions a) (subst_tm terms coercions b)"
  shows "subst_env terms coercions ([(x,t)] @ G) H"
proof -
  have typed: "\<forall>y A. binds y (Tm A) ([(x,t)] @ G) \<longrightarrow>
      AnnTyping H (terms y) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix y A assume binding: "binds y (Tm A) ([(x,t)] @ G)"
    show "AnnTyping H (terms y) (subst_tm terms coercions A)"
      using binding head_typing[THEN spec, of A] subst_env_term[OF env, of y A] by auto
  qed
  have available: "subst_available terms coercions ([(x,t)] @ G) H (ctx_dom ([(x,t)] @ G)) (ctx_dom H)"
    unfolding subst_available_def
  proof (intro allI impI)
    fix c a b A assume "c |\<in>| ctx_dom ([(x,t)] @ G)"
      and bind: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
    show "AnnDefEq H (ctx_dom H) (coercions c) (subst_tm terms coercions a) (subst_tm terms coercions b)"
    proof (cases "(c,Co (Eq a b A)) = (x,t)")
      case True
      then show ?thesis using evidence[rule_format, of a b A] by simp
    next
      case False
      with bind have tail: "binds c (Co (Eq a b A)) G" by auto
      show ?thesis
        by (rule subst_available_eq[OF subst_env_full[OF env] binds_in_ctx_dom[OF tail] tail])
    qed
  qed
  show ?thesis using subst_env_ctx[OF env] typed available unfolding subst_env_def by blast
qed

lemma ann_open_term:
  assumes argument: "AnnTyping G u A" and fresh: "x |\<notin>| ctx_dom G"
    and term_fresh: "x |\<notin>| free_names_tm False b" and type_fresh: "x |\<notin>| free_names_tm False B"
    and body: "AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "AnnTyping G (open_tm_wrt_tm b u) (open_tm_wrt_tm B u)"
proof -
  let ?terms = "a_Var_f(x := u)"
  have identity: "\<forall>y. y |\<in>| ctx_dom G \<longrightarrow> ?terms y = a_Var_f y \<and> g_Var_f y = g_Var_f y"
    using fresh by auto
  have env: "subst_env ?terms g_Var_f G G"
    by (rule subst_env_identity[OF ann_contexts(2)[OF argument] identity])
  have A: "subst_tm ?terms g_Var_f A = A"
    by (rule subst_scoped_tm[OF ann_scope(2)[OF argument, THEN conjunct2] identity])
  have env': "subst_env ?terms g_Var_f ([(x,Tm A)] @ G) G"
    by (rule subst_env_head[OF env]) (use argument A in auto)+
  have closed: "closed_substitution ?terms g_Var_f"
    using ann_indices(2)[OF argument, THEN conjunct1] by (auto simp: closed_substitution_def)
  have support: "supported_substitution {|x|} ?terms g_Var_f"
    by (auto simp: supported_substitution_def)
  have result: "AnnTyping G (subst_tm ?terms g_Var_f (open_tm_wrt_tm b (a_Var_f x)))
        (subst_tm ?terms g_Var_f (open_tm_wrt_tm B (a_Var_f x)))"
    by (rule ann_substitution(2)[OF closed support body, rule_format, OF env'])
  have b: "subst_tm ?terms g_Var_f (open_tm_wrt_tm b (a_Var_f x)) = open_tm_wrt_tm b u"
    by (simp only: subst_tm_open_close_tm[where k=0] close_tm_open_tm[OF term_fresh])
  have B: "subst_tm ?terms g_Var_f (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm B u"
    by (simp only: subst_tm_open_close_tm[where k=0] close_tm_open_tm[OF type_fresh])
  show ?thesis using result by (simp only: b B)
qed

lemma ann_open_co:
  assumes argument: "AnnDefEq G (ctx_dom G) g a a'" and fresh: "x |\<notin>| ctx_dom G"
    and term_fresh: "x |\<notin>| free_names_tm True b" and type_fresh: "x |\<notin>| free_names_tm True B"
    and body: "AnnTyping ([(x,Co (Eq a a' A))] @ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "AnnTyping G (open_tm_wrt_co b g) (open_tm_wrt_co B g)"
proof -
  let ?coercions = "g_Var_f(x := g)"
  have identity: "\<forall>y. y |\<in>| ctx_dom G \<longrightarrow> a_Var_f y = a_Var_f y \<and> ?coercions y = g_Var_f y"
    using fresh by auto
  have env: "subst_env a_Var_f ?coercions G G"
    by (rule subst_env_identity[OF ann_contexts(4)[OF argument] identity])
  have a: "subst_tm a_Var_f ?coercions a = a"
    by (rule subst_scoped_tm[OF ann_scope(4)[OF argument, THEN conjunct2, THEN conjunct1] identity])
  have a': "subst_tm a_Var_f ?coercions a' = a'"
    by (rule subst_scoped_tm[OF ann_scope(4)[OF argument, THEN conjunct2, THEN conjunct2] identity])
  have env': "subst_env a_Var_f ?coercions ([(x,Co (Eq a a' A))] @ G) G"
    by (rule subst_env_head[OF env]) (use argument a a' in auto)+
  have closed: "closed_substitution a_Var_f ?coercions"
    using ann_indices(4)[OF argument, THEN conjunct1] by (auto simp: closed_substitution_def)
  have support: "supported_substitution {|x|} a_Var_f ?coercions"
    by (auto simp: supported_substitution_def)
  have result: "AnnTyping G (subst_tm a_Var_f ?coercions (open_tm_wrt_co b (g_Var_f x)))
        (subst_tm a_Var_f ?coercions (open_tm_wrt_co B (g_Var_f x)))"
    by (rule ann_substitution(2)[OF closed support body, rule_format, OF env'])
  have b: "subst_tm a_Var_f ?coercions (open_tm_wrt_co b (g_Var_f x)) = open_tm_wrt_co b g"
    by (simp only: subst_co_open_close_tm[where k=0] close_co_open_tm[OF term_fresh])
  have B: "subst_tm a_Var_f ?coercions (open_tm_wrt_co B (g_Var_f x)) = open_tm_wrt_co B g"
    by (simp only: subst_co_open_close_tm[where k=0] close_co_open_tm[OF type_fresh])
  show ?thesis using result by (simp only: b B)
qed

lemma ann_product_result_kind:
  assumes product: "AnnTyping G (a_Pi rho A B) a_Star" and argument: "AnnTyping G a A"
  shows "AnnTyping G (open_tm_wrt_tm B a) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using product by (elim ann_Pi_formE; simp; blast)
  obtain x where fresh: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| free_names_tm False B)"
    using exists_fresh_nat[of "L |\<union>| ctx_dom G |\<union>| free_names_tm False B"] by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| ctx_dom G"
    and xB: "x |\<notin>| free_names_tm False B" by simp_all
  have body': "AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using body[rule_format, OF xL] by simp
  have xStar: "x |\<notin>| free_names_tm False a_Star" by simp
  show ?thesis using ann_open_term[OF argument xG xB xStar body'] by simp
qed

lemma ann_co_product_result_kind:
  assumes product: "AnnTyping G (a_CPi (Eq a b A) B) a_Star" and argument: "AnnDefEq G (ctx_dom G) g a b"
  shows "AnnTyping G (open_tm_wrt_co B g) a_Star"
proof -
  obtain L where body: "\<forall>c. c |\<notin>| L \<longrightarrow>
    AnnTyping ([(c,Co (Eq a b A))] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
    using product by (elim ann_CPi_formE; simp; blast)
  obtain c where fresh: "c |\<notin>| (L |\<union>| ctx_dom G |\<union>| free_names_tm True B)"
    using exists_fresh_nat[of "L |\<union>| ctx_dom G |\<union>| free_names_tm True B"] by blast
  then have cL: "c |\<notin>| L" and cG: "c |\<notin>| ctx_dom G"
    and cB: "c |\<notin>| free_names_tm True B" by simp_all
  have body': "AnnTyping ([(c,Co (Eq a b A))] @ G) (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co a_Star (g_Var_f c))"
    using body[rule_format, OF cL] by simp
  have cStar: "c |\<notin>| free_names_tm True a_Star" by simp
  show ?thesis using ann_open_co[OF argument cG cB cStar body'] by simp
qed

lemma ann_type_formation:
  "AnnPropWff G1 p \<Longrightarrow> True"
  "AnnTyping G2 a A \<Longrightarrow> AnnTyping G2 A a_Star"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> True"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> True"
  "AnnCtx G5 \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Wff
  show ?case by simp
next
  case An_Star
  show ?case by (rule Task.An_Star[OF An_Star.hyps])
next
  case (An_Var G x A)
  show ?case using ann_binding_formation[OF An_Var.hyps] by simp
next
  case An_Pi
  show ?case by (rule Task.An_Star[OF ann_contexts(2)[OF An_Pi.hyps(1)]])
next
  case (An_Abs G A L a B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Tm A)] @ G)
       (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using An_Abs.IH(2) by simp
  show ?case by (rule An_Pi[OF body An_Abs.hyps(1)])
next
  case An_App
  show ?case by (rule ann_product_result_kind[OF An_App.IH(1) An_App.hyps(2)])
next
  case An_Conv
  show ?case by (rule An_Conv.hyps(3))
next
  case An_CPi
  show ?case by (rule Task.An_Star[OF ann_contexts(1)[OF An_CPi.hyps(1)]])
next
  case (An_CAbs G phi L a B)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Co phi)] @ G)
       (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using An_CAbs.IH(2) by simp
  show ?case by (rule An_CPi[OF An_CAbs.hyps(1) body])
next
  case An_CApp
  show ?case by (rule ann_co_product_result_kind[OF An_CApp.IH(1) An_CApp.hyps(2)])
next
  case An_Fam
  show ?case by (rule ann_Typing_weaken[OF An_Fam.hyps(3,1)]) simp
next
  case An_PropCong
  show ?case by simp
next
  case An_CPiFst
  show ?case by simp
next
  case An_IsoSym
  show ?case by simp
next
  case An_IsoConv
  show ?case by simp
next
  case An_Assn
  show ?case by simp
next
  case An_Refl
  show ?case by simp
next
  case An_EraseEq
  show ?case by simp
next
  case An_Sym
  show ?case by simp
next
  case An_Trans
  show ?case by simp
next
  case An_Beta
  show ?case by simp
next
  case An_PiCong
  show ?case by simp
next
  case An_AbsCong
  show ?case by simp
next
  case An_AppCong
  show ?case by simp
next
  case An_PiFst
  show ?case by simp
next
  case An_PiSnd
  show ?case by simp
next
  case An_CPiCong
  show ?case by simp
next
  case An_CAbsCong
  show ?case by simp
next
  case An_CAppCong
  show ?case by simp
next
  case An_CPiSnd
  show ?case by simp
next
  case An_Cast
  show ?case by simp
next
  case An_IsoSnd
  show ?case by simp
next
  case An_Empty
  show ?case by simp
next
  case An_ConsTm
  show ?case by simp
next
  case An_ConsCo
  show ?case by simp
next
  case An_Sig_Empty
  show ?case by simp
next
  case An_Sig_ConsAx
  show ?case by simp
qed

lemmas ann_Typing_formation = ann_type_formation(2)

inductive_cases ann_Pi_typeE: "AnnTyping G (a_Pi rho A B) T"
inductive_cases ann_CPi_typeE: "AnnTyping G (a_CPi p B) T"
inductive_cases ann_Eq_wffE: "AnnPropWff G (Eq a b A)"

definition ann_kind_if_product where
  "ann_kind_if_product G a \<longleftrightarrow>
    (case a of a_Pi rho A B \<Rightarrow> AnnTyping G a a_Star
     | a_CPi p B \<Rightarrow> AnnTyping G a a_Star | _ \<Rightarrow> True)"

lemma ann_typing_kind_if_product:
  "AnnTyping G a A \<Longrightarrow> ann_kind_if_product G a"
  by (cases a) (auto simp: ann_kind_if_product_def elim: ann_Pi_typeE ann_CPi_typeE)

lemma ann_wff_endpoints_kind_if_product:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> ann_kind_if_product G a \<and> ann_kind_if_product G b"
  by (elim ann_Eq_wffE) (auto intro: ann_typing_kind_if_product)

lemma ann_wff_type_formation:
  assumes "AnnPropWff G (Eq a b A)"
  shows "AnnTyping G A a_Star"
  using assms by (elim ann_Eq_wffE) (auto intro: ann_Typing_formation)

lemma ann_isomorphism_and_products:
  "AnnPropWff G1 p \<Longrightarrow> True"
  "AnnTyping G2 a A \<Longrightarrow> True"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> AnnPropWff G3 p1 \<and> AnnPropWff G3 p2"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow> ann_kind_if_product G4 a4 \<and> ann_kind_if_product G4 b4"
  "AnnCtx G5 \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Wff
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Star
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Var
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Pi
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Abs
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_App
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Conv
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_CPi
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_CAbs
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_CApp
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Fam
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_PropCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  have left: "AnnTyping G (a_CPi phi1 A2) a_Star" and right: "AnnTyping G (a_CPi phi2 B2) a_Star"
    using An_CPiFst.IH by (simp_all add: ann_kind_if_product_def)
  from left right show ?case by (auto elim!: ann_CPi_formE)
next
  case An_IsoSym
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_IsoConv
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case (An_Assn G c a b A D)
  have "AnnPropWff G (Eq a b A)"
    using ann_binding_formation[OF An_Assn.hyps(1,2)] by simp
  then show ?case by (rule ann_wff_endpoints_kind_if_product)
next
  case An_Refl
  then show ?case by (auto intro: ann_typing_kind_if_product)
next
  case An_EraseEq
  then show ?case by (auto intro: ann_typing_kind_if_product)
next
  case An_Sym
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Trans
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Beta
  then show ?case by (auto intro: ann_typing_kind_if_product)
next
  case An_PiCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_AbsCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_AppCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  have left: "AnnTyping G (a_Pi rho A1 B1) a_Star" and right: "AnnTyping G (a_Pi rho A2 B2) a_Star"
    using An_PiFst.IH by (simp_all add: ann_kind_if_product_def)
  have typed1: "AnnTyping G A1 a_Star" using left by (cases rule: ann_Pi_formE) assumption
  have typed2: "AnnTyping G A2 a_Star" using right by (cases rule: ann_Pi_formE) assumption
  show ?case using ann_typing_kind_if_product[OF typed1] ann_typing_kind_if_product[OF typed2] by simp
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have left: "AnnTyping G (a_Pi rho A1 B1) a_Star" and right: "AnnTyping G (a_Pi rho A2 B2) a_Star"
    using An_PiSnd.IH(1) by (simp_all add: ann_kind_if_product_def)
  have typed1: "AnnTyping G (open_tm_wrt_tm B1 a1) a_Star" by (rule ann_product_result_kind[OF left An_PiSnd.hyps(3)])
  have typed2: "AnnTyping G (open_tm_wrt_tm B2 a2) a_Star" by (rule ann_product_result_kind[OF right An_PiSnd.hyps(4)])
  show ?case using ann_typing_kind_if_product[OF typed1] ann_typing_kind_if_product[OF typed2] by simp
next
  case An_CPiCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_CAbsCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_CAppCong
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  have left: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star"
    and right: "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star"
    using An_CPiSnd.IH(1) by (simp_all add: ann_kind_if_product_def)
  have typed1: "AnnTyping G (open_tm_wrt_co B1 g2) a_Star" by (rule ann_co_product_result_kind[OF left An_CPiSnd.hyps(2)])
  have typed2: "AnnTyping G (open_tm_wrt_co B2 g3) a_Star" by (rule ann_co_product_result_kind[OF right An_CPiSnd.hyps(3)])
  show ?case using ann_typing_kind_if_product[OF typed1] ann_typing_kind_if_product[OF typed2] by simp
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case by (rule ann_wff_endpoints_kind_if_product[OF An_Cast.IH(2)[THEN conjunct2]])
next
  case (An_IsoSnd G D g a a' A b b' B)
  have a: "AnnTyping G A a_Star" by (rule ann_wff_type_formation[OF An_IsoSnd.IH[THEN conjunct1]])
  have b: "AnnTyping G B a_Star" by (rule ann_wff_type_formation[OF An_IsoSnd.IH[THEN conjunct2]])
  show ?case using ann_typing_kind_if_product[OF a] ann_typing_kind_if_product[OF b] by simp
next
  case An_Empty
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_ConsTm
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_ConsCo
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Sig_Empty
  then show ?case by (simp add: ann_kind_if_product_def)
next
  case An_Sig_ConsAx
  then show ?case by (simp add: ann_kind_if_product_def)
qed

lemmas ann_Iso_wff = ann_isomorphism_and_products(3)
lemmas ann_DefEq_products = ann_isomorphism_and_products(4)

lemma implicit_weaken_binder:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Q x \<and> (\<forall>H'. Ctx H' \<longrightarrow> set ([(x, t)] @ G) \<subseteq> set H' \<longrightarrow> P x H')"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,t)] @ H)"
    and covers: "set G \<subseteq> set H"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> P x ([(x,t)] @ H)"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
  then have ctx: "Ctx ([(x,t)] @ H)" using extension[THEN spec, of x] by simp
  have inc: "set ((x,t) # G) \<subseteq> set ([(x,t)] @ H)" using covers by auto
  from body[THEN spec, of x] fresh have
    "\<forall>H'. Ctx H' \<longrightarrow> set ((x,t) # G) \<subseteq> set H' \<longrightarrow> P x H'"
    by simp
  from this[THEN spec, THEN mp, OF ctx, THEN mp, OF inc] show "P x ([(x,t)] @ H)" .
qed

lemma implicit_term_extension:
  "Ctx H \<Longrightarrow> Typing H A a_Star \<Longrightarrow>
    \<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,Tm A)] @ H)"
  by (auto intro: E_ConsTm[simplified])

lemma implicit_co_extension:
  "Ctx H \<Longrightarrow> PropWff H phi \<Longrightarrow>
    \<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,Co phi)] @ H)"
  by (auto intro: E_ConsCo[simplified])

lemma implicit_weakening:
  "PropWff G1 p \<Longrightarrow> \<forall>H. Ctx H \<longrightarrow> set G1 \<subseteq> set H \<longrightarrow> PropWff H p"
  "Typing G2 a A \<Longrightarrow> \<forall>H. Ctx H \<longrightarrow> set G2 \<subseteq> set H \<longrightarrow> Typing H a A"
  "Iso G3 D3 p1 p2 \<Longrightarrow> \<forall>H. Ctx H \<longrightarrow> set G3 \<subseteq> set H \<longrightarrow> Iso H D3 p1 p2"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> \<forall>H. Ctx H \<longrightarrow> set G4 \<subseteq> set H \<longrightarrow> DefEq H D4 a4 b4 A4"
  "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "PropWff H (Eq a b A)" by (rule Task.E_Wff[OF E_Wff.IH(1)[rule_format, OF ctx inc] E_Wff.IH(2)[rule_format, OF ctx inc] E_Wff.IH(3)[rule_format, OF ctx inc]])
  qed
next
  case (E_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H a_Star a_Star" by (rule Task.E_Star[OF ctx])
  qed
next
  case (E_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    have binding: "binds x (Tm A) H" using inc E_Var.hyps(2) by blast
    show "Typing H (a_Var_f x) A" by (rule Task.E_Var[OF ctx binding])
  qed
next
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_term_extension[OF ctx E_Pi.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_Pi.IH(1) extension inc]
    show "Typing H (a_Pi rho A B) a_Star" by (rule Task.E_Pi[OF body E_Pi.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_term_extension[OF ctx E_Abs.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_Abs.IH(1) extension inc]
    show "Typing H (a_UAbs rho a) (a_Pi rho A B)" by (rule Task.E_Abs[OF body E_Abs.IH(2)[rule_format, OF ctx inc] ann_restrict_names[OF E_Abs.hyps(2), where M="ctx_dom H"]])
  qed
next
  case (E_App G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H (a_App b Rel a) (open_tm_wrt_tm B a)" by (rule Task.E_App[OF E_App.IH(1)[rule_format, OF ctx inc] E_App.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_IApp G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H (a_App b Irrel a_Bullet) (open_tm_wrt_tm B a)" by (rule Task.E_IApp[OF E_IApp.IH(1)[rule_format, OF ctx inc] E_IApp.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H a B" by (rule Task.E_Conv[OF E_Conv.IH(1)[rule_format, OF ctx inc] implicit_DefEq_full[OF E_Conv.IH(2)[rule_format, OF ctx inc]] E_Conv.IH(3)[rule_format, OF ctx inc]])
  qed
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_co_extension[OF ctx E_CPi.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_CPi.IH(1) extension inc]
    show "Typing H (a_CPi phi B) a_Star" by (rule Task.E_CPi[OF body E_CPi.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_co_extension[OF ctx E_CAbs.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_CAbs.IH(1) extension inc]
    show "Typing H (a_UCAbs a) (a_CPi phi B)" by (rule Task.E_CAbs[OF body E_CAbs.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_CApp G a1 a b A B1)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv)" by (rule Task.E_CApp[OF E_CApp.IH(1)[rule_format, OF ctx inc] implicit_DefEq_full[OF E_CApp.IH(2)[rule_format, OF ctx inc]]])
  qed
next
  case (E_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Typing H (a_Fam F) A" by (rule Task.E_Fam[OF ctx E_Fam.hyps(2) E_Fam.hyps(3)])
  qed
next
  case (E_PropCong G D A1 A2 A B1 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Iso H D (Eq A1 B1 A) (Eq A2 B2 A)" by (rule Task.E_PropCong[OF E_PropCong.IH(1)[rule_format, OF ctx inc] E_PropCong.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_IsoConv G D A B A1 A2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Iso H D (Eq A1 A2 A) (Eq A1 A2 B)" by (rule Task.E_IsoConv[OF E_IsoConv.IH(1)[rule_format, OF ctx inc] E_IsoConv.IH(2)[rule_format, OF ctx inc] E_IsoConv.IH(3)[rule_format, OF ctx inc]])
  qed
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "Iso H D phi1 phi2" by (rule Task.E_CPiFst[OF E_CPiFst.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (E_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    have binding: "binds c (Co (Eq a b A)) H" using inc E_Assn.hyps(2) by blast
    show "DefEq H D a b A" by (rule Task.E_Assn[OF ctx binding E_Assn.hyps(3)])
  qed
next
  case (E_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a a A" by (rule Task.E_Refl[OF E_Refl.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (E_Sym G D b a A)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a b A" by (rule Task.E_Sym[OF E_Sym.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (E_Trans G D a a1 A b)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a b A" by (rule Task.E_Trans[OF E_Trans.IH(1)[rule_format, OF ctx inc] E_Trans.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_Beta G a1 B a2 D)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a1 a2 B" by (rule Task.E_Beta[OF E_Beta.IH(1)[rule_format, OF ctx inc] E_Beta.IH(2)[rule_format, OF ctx inc] E_Beta.hyps(3)])
  qed
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_term_extension[OF ctx E_PiCong.IH(3)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_PiCong.IH(2) extension inc]
    show "DefEq H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star" by (rule Task.E_PiCong[OF E_PiCong.IH(1)[rule_format, OF ctx inc] body E_PiCong.IH(3)[rule_format, OF ctx inc] E_PiCong.IH(4)[rule_format, OF ctx inc] E_PiCong.IH(5)[rule_format, OF ctx inc]])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_term_extension[OF ctx E_AbsCong.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_AbsCong.IH(1) extension inc]
    show "DefEq H D (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B)" by (rule Task.E_AbsCong[OF body E_AbsCong.IH(2)[rule_format, OF ctx inc] ann_restrict_names[OF E_AbsCong.hyps(2), where M="ctx_dom H"] ann_restrict_names[OF E_AbsCong.hyps(3), where M="ctx_dom H"]])
  qed
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D (a_App a1 Rel a2) (a_App b1 Rel b2) (open_tm_wrt_tm B a2)" by (rule Task.E_AppCong[OF E_AppCong.IH(1)[rule_format, OF ctx inc] E_AppCong.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_IAppCong G D a1 b1 A B a)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet) (open_tm_wrt_tm B a)" by (rule Task.E_IAppCong[OF E_IAppCong.IH(1)[rule_format, OF ctx inc] E_IAppCong.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D A1 A2 a_Star" by (rule Task.E_PiFst[OF E_PiFst.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star" by (rule Task.E_PiSnd[OF E_PiSnd.IH(1)[rule_format, OF ctx inc] E_PiSnd.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_co_extension[OF ctx E_CPiCong.IH(3)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_CPiCong.IH(2) extension inc]
    show "DefEq H D (a_CPi phi1 A) (a_CPi phi2 B) a_Star" by (rule Task.E_CPiCong[OF E_CPiCong.IH(1)[rule_format, OF ctx inc] body E_CPiCong.IH(3)[rule_format, OF ctx inc] E_CPiCong.IH(4)[rule_format, OF ctx inc] E_CPiCong.IH(5)[rule_format, OF ctx inc]])
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    note extension = implicit_co_extension[OF ctx E_CAbsCong.IH(2)[rule_format, OF ctx inc]]
    note body = implicit_weaken_binder[OF E_CAbsCong.IH(1) extension inc]
    show "DefEq H D (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B)" by (rule Task.E_CAbsCong[OF body E_CAbsCong.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_CAppCong G D a1 b1 a b A B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv)" by (rule Task.E_CAppCong[OF E_CAppCong.IH(1)[rule_format, OF ctx inc] implicit_DefEq_full[OF E_CAppCong.IH(2)[rule_format, OF ctx inc]]])
  qed
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star" by (rule Task.E_CPiSnd[OF E_CPiSnd.IH(1)[rule_format, OF ctx inc] implicit_DefEq_full[OF E_CPiSnd.IH(2)[rule_format, OF ctx inc]] implicit_DefEq_full[OF E_CPiSnd.IH(3)[rule_format, OF ctx inc]]])
  qed
next
  case (E_Cast G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a' b' A'" by (rule Task.E_Cast[OF E_Cast.IH(1)[rule_format, OF ctx inc] E_Cast.IH(2)[rule_format, OF ctx inc]])
  qed
next
  case (E_EqConv G D a b A B)
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D a b B" by (rule Task.E_EqConv[OF E_EqConv.IH(1)[rule_format, OF ctx inc] implicit_DefEq_full[OF E_EqConv.IH(2)[rule_format, OF ctx inc]]])
  qed
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H assume ctx: "Ctx H" and inc: "set G \<subseteq> set H"
    show "DefEq H D A A' a_Star" by (rule Task.E_IsoSnd[OF E_IsoSnd.IH(1)[rule_format, OF ctx inc]])
  qed
next
  case E_Empty
  show ?case by simp
next
  case (E_ConsTm G A x)
  show ?case by simp
next
  case (E_ConsCo G phi c)
  show ?case by simp
qed

lemmas implicit_PropWff_weaken = implicit_weakening(1)[rule_format]
lemmas implicit_Typing_weaken = implicit_weakening(2)[rule_format]
lemmas implicit_Iso_weaken = implicit_weakening(3)[rule_format]
lemmas implicit_DefEq_weaken = implicit_weakening(4)[rule_format]

definition implicit_subst_available where
  "implicit_subst_available terms coercions G H D E \<longleftrightarrow>
    (\<forall>c a b A. c |\<in>| D \<longrightarrow> binds c (Co (Eq a b A)) G \<longrightarrow>
      DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A))"

definition implicit_subst_env where
  "implicit_subst_env terms coercions G H \<longleftrightarrow>
    Ctx H \<and> (\<forall>x A. binds x (Tm A) G \<longrightarrow> Typing H (terms x) (subst_tm terms coercions A))
       \<and> implicit_subst_available terms coercions G H (ctx_dom G) (ctx_dom H)"

lemma implicit_subst_env_ctx:
  "implicit_subst_env terms coercions G H \<Longrightarrow> Ctx H"
  by (simp add: implicit_subst_env_def)

lemma implicit_subst_env_term:
  "implicit_subst_env terms coercions G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow>
   Typing H (terms x) (subst_tm terms coercions A)"
  by (auto simp: implicit_subst_env_def)

lemma implicit_subst_env_full:
  "implicit_subst_env terms coercions G H \<Longrightarrow>
    implicit_subst_available terms coercions G H (ctx_dom G) (ctx_dom H)"
  by (simp add: implicit_subst_env_def)

lemma implicit_subst_available_eq:
  "implicit_subst_available terms coercions G H D E \<Longrightarrow> c |\<in>| D \<Longrightarrow>
   binds c (Co (Eq a b A)) G \<Longrightarrow>
   DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
  by (auto simp: implicit_subst_available_def)

lemma implicit_subst_available_extend:
  assumes available: "implicit_subst_available terms coercions G H D E" and fresh: "x |\<notin>| D"
    and ctx: "Ctx ([(x,u)] @ H)"
  shows "implicit_subst_available terms coercions ([(x,t)] @ G) ([(x,u)] @ H) D E"
  unfolding implicit_subst_available_def
proof (intro allI impI)
  fix c a b A
  assume active: "c |\<in>| D" and binding: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
  with fresh have tail: "binds c (Co (Eq a b A)) G" by auto
  have inc: "set H \<subseteq> set ([(x,u)] @ H)" by auto
  show "DefEq ([(x,u)] @ H) E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
    by (rule implicit_DefEq_weaken[OF implicit_subst_available_eq[OF available active tail] ctx inc])
qed

lemma implicit_subst_env_extend:
  assumes env: "implicit_subst_env terms coercions G H"
    and ctx: "Ctx ([(x, subst_sort terms coercions t)] @ H)"
    and term_image: "terms x = a_Var_f x"
  shows "implicit_subst_env terms coercions ([(x,t)] @ G) ([(x, subst_sort terms coercions t)] @ H)"
proof -
  let ?H = "[(x, subst_sort terms coercions t)] @ H"
  have inc: "set H \<subseteq> set ?H" by auto
  have typed: "\<forall>y A. binds y (Tm A) ([(x,t)] @ G) \<longrightarrow>
      Typing ?H (terms y) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix y A assume binding: "binds y (Tm A) ([(x,t)] @ G)"
    show "Typing ?H (terms y) (subst_tm terms coercions A)"
    proof (cases "(y,Tm A) = (x,t)")
      case True
      then have "x=y" "t = Tm A" by simp_all
      then have target_binding: "binds y (Tm (subst_tm terms coercions A)) ?H" by simp
      show ?thesis using E_Var[OF ctx target_binding] True term_image by auto
    next
      case False
      with binding have "binds y (Tm A) G" by auto
      then show ?thesis by (rule implicit_Typing_weaken[OF implicit_subst_env_term[OF env _] ctx inc])
    qed
  qed
  have coercion: "implicit_subst_available terms coercions ([(x,t)] @ G) ?H (ctx_dom ([(x,t)] @ G)) (ctx_dom ?H)"
    unfolding implicit_subst_available_def
  proof (intro allI impI)
    fix c a b A assume "c |\<in>| ctx_dom ([(x,t)] @ G)"
      and binding: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
    show "DefEq ?H (ctx_dom ?H) (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
    proof (cases "(c, Co (Eq a b A)) = (x,t)")
      case True
      then have target_binding:
        "binds c (Co (Eq (subst_tm terms coercions a) (subst_tm terms coercions b)
          (subst_tm terms coercions A))) ?H" by auto
      from E_Assn[OF ctx target_binding binds_in_ctx_dom[OF target_binding]] True
      show ?thesis by auto
    next
      case False
      with binding have tail: "binds c (Co (Eq a b A)) G" by auto
      from binds_in_ctx_dom[OF tail] have source_eq:
        "DefEq H (ctx_dom H) (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
        by (rule implicit_subst_available_eq[OF implicit_subst_env_full[OF env] _ tail])
      show ?thesis by (rule implicit_DefEq_full[OF implicit_DefEq_weaken[OF source_eq ctx inc]])
    qed
  qed
  show ?thesis unfolding implicit_subst_env_def using ctx typed coercion by blast
qed

lemma implicit_subst_env_binder:
  assumes support: "supported_substitution S terms coercions"
    and env: "implicit_subst_env terms coercions G H"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions t)] @ H)"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>H'. implicit_subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow> P x H')"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| ctx_dom H) \<longrightarrow>
    P x ([(x,subst_sort terms coercions t)] @ H)"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| ctx_dom H)"
  let ?H = "[(x,subst_sort terms coercions t)] @ H"
  have outside: "x |\<notin>| L" "x |\<notin>| S" "x |\<notin>| ctx_dom H" using fresh by simp_all
  have wf: "Ctx ?H" by (rule extension[rule_format, OF outside(3)])
  have env': "implicit_subst_env terms coercions ([(x,t)] @ G) ?H"
    by (rule implicit_subst_env_extend[OF env wf subst_vars_outside[OF support outside(2), THEN conjunct1]])
  have lifted: "\<forall>H'. implicit_subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow> P x H'"
    using body[THEN spec, THEN mp, OF outside(1)] by simp
  show "P x ?H" by (rule lifted[THEN spec, THEN mp, OF env'])
qed

lemma implicit_subst_available_binder:
  assumes support: "supported_substitution S terms coercions"
    and env: "implicit_subst_env terms coercions G H"
    and available: "implicit_subst_available terms coercions G H D E"
    and extension: "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions t)] @ H)"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Q x \<and> (\<forall>H' E'. implicit_subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow>
        implicit_subst_available terms coercions ([(x,t)] @ G) H' D E' \<longrightarrow> P x H' E')"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| D |\<union>| ctx_dom H) \<longrightarrow>
    P x ([(x,subst_sort terms coercions t)] @ H) E"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| S |\<union>| R |\<union>| D |\<union>| ctx_dom H)"
  let ?H = "[(x,subst_sort terms coercions t)] @ H"
  have outside: "x |\<notin>| L" "x |\<notin>| S" "x |\<notin>| D" "x |\<notin>| ctx_dom H"
    using fresh by simp_all
  have wf: "Ctx ?H" by (rule extension[rule_format, OF outside(4)])
  have env': "implicit_subst_env terms coercions ([(x,t)] @ G) ?H"
    by (rule implicit_subst_env_extend[OF env wf subst_vars_outside[OF support outside(2), THEN conjunct1]])
  have available': "implicit_subst_available terms coercions ([(x,t)] @ G) ?H D E"
    by (rule implicit_subst_available_extend[OF available outside(3) wf])
  have lifted: "\<forall>H' E'. implicit_subst_env terms coercions ([(x,t)] @ G) H' \<longrightarrow>
    implicit_subst_available terms coercions ([(x,t)] @ G) H' D E' \<longrightarrow> P x H' E'"
    using body[THEN spec, THEN mp, OF outside(1)] by simp
  show "P x ?H E" by (rule lifted[THEN spec, THEN spec, THEN mp, OF env', THEN mp, OF available'])
qed

lemma subst_RhoCheck_body_plain:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| S |\<union>| introduced_names S terms coercions |\<union>| K) \<longrightarrow>
    RhoCheck rho x (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x))"
proof (intro allI impI)
  fix x assume outside: "x |\<notin>| L |\<union>| S |\<union>| introduced_names S terms coercions |\<union>| K"
  then have xL: "x |\<notin>| L" and xS: "x |\<notin>| S"
    and fresh: "x |\<notin>| introduced_names S terms coercions" by simp_all
  have check: "RhoCheck rho x (subst_tm terms coercions (open_tm_wrt_tm a (a_Var_f x)))"
    by (rule subst_RhoCheck[OF body[rule_format, OF xL] support fresh])
  show "RhoCheck rho x (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x))"
    using check by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
qed

lemma implicit_subst_fix_type:
  "binds F (Ax a A) toplevel \<Longrightarrow> subst_tm terms coercions A = A"
  by (simp add: toplevel_def an_toplevel_def erase_sig_def FixTy_def)

lemma implicit_substitution:
  assumes closed: "closed_substitution terms coercions" and support: "supported_substitution S terms coercions"
  shows "PropWff G1 p \<Longrightarrow> \<forall>H. implicit_subst_env terms coercions G1 H \<longrightarrow>
    PropWff H (subst_constraint terms coercions p)"
  and "Typing G2 a A \<Longrightarrow> \<forall>H. implicit_subst_env terms coercions G2 H \<longrightarrow>
    Typing H (subst_tm terms coercions a) (subst_tm terms coercions A)"
  and "Iso G3 D3 p1 p2 \<Longrightarrow> \<forall>H E. implicit_subst_env terms coercions G3 H \<longrightarrow>
    implicit_subst_available terms coercions G3 H D3 E \<longrightarrow>
    Iso H E (subst_constraint terms coercions p1) (subst_constraint terms coercions p2)"
  and "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> \<forall>H E. implicit_subst_env terms coercions G4 H \<longrightarrow>
    implicit_subst_available terms coercions G4 H D4 E \<longrightarrow>
    DefEq H E (subst_tm terms coercions a4) (subst_tm terms coercions b4) (subst_tm terms coercions A4)"
  and "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "PropWff H (subst_constraint terms coercions (Eq a b A))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Wff)
      using E_Wff.IH(1)[rule_format, OF env] apply simp
      using E_Wff.IH(2)[rule_format, OF env] apply simp
      using E_Wff.IH(3)[rule_format, OF env] by simp
  qed
next
  case (E_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions a_Star) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Star)
      using implicit_subst_env_ctx[OF env] by simp
  qed
next
  case (E_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions (a_Var_f x)) (subst_tm terms coercions A)"
      using implicit_subst_env_term[OF env E_Var.hyps(2)] by simp
  qed
next
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = implicit_term_extension[OF implicit_subst_env_ctx[OF env] E_Pi.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Tm A))] @ H)"
      using extension by simp
    note lifted = implicit_subst_env_binder[OF support env extension' E_Pi.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "Typing ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "Typing H (subst_tm terms coercions (a_Pi rho A B)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Pi[where ?L.0="?L"])
      using bodies apply simp
      using E_Pi.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = implicit_term_extension[OF implicit_subst_env_ctx[OF env] E_Abs.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Tm A))] @ H)"
      using extension by simp
    note lifted = implicit_subst_env_binder[OF support env extension' E_Abs.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "Typing ([(x,Tm (subst_tm terms coercions A))] @ H) (open_tm_wrt_tm (subst_tm terms coercions a) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "Typing H (subst_tm terms coercions (a_UAbs rho a)) (subst_tm terms coercions (a_Pi rho A B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Abs[where ?L.0="?L"])
      using bodies apply simp
      using E_Abs.IH(2)[rule_format, OF env] apply simp
      using subst_RhoCheck_body_plain[OF closed support E_Abs.hyps(2), where K="ctx_dom H"] by (simp add: funion_assoc)
  qed
next
  case (E_App G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions (a_App b Rel a)) (subst_tm terms coercions (open_tm_wrt_tm B a))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_App[where ?A.0="(subst_tm terms coercions A)"])
      using E_App.IH(1)[rule_format, OF env] apply simp
      using E_App.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_IApp G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions (a_App b Irrel a_Bullet)) (subst_tm terms coercions (open_tm_wrt_tm B a))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_IApp[where ?A.0="(subst_tm terms coercions A)"])
      using E_IApp.IH(1)[rule_format, OF env] apply simp
      using E_IApp.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions a) (subst_tm terms coercions B)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Conv[where ?A.0="(subst_tm terms coercions A)"])
      using E_Conv.IH(1)[rule_format, OF env] apply simp
      using E_Conv.IH(2)[rule_format, OF env implicit_subst_env_full[OF env]] apply simp
      using E_Conv.IH(3)[rule_format, OF env] by simp
  qed
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = implicit_co_extension[OF implicit_subst_env_ctx[OF env] E_CPi.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Co phi))] @ H)"
      using extension by simp
    note lifted = implicit_subst_env_binder[OF support env extension' E_CPi.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "Typing ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "Typing H (subst_tm terms coercions (a_CPi phi B)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CPi[where ?L.0="?L"])
      using bodies apply simp
      using E_CPi.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| ctx_dom H"
    note extension = implicit_co_extension[OF implicit_subst_env_ctx[OF env] E_CAbs.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Co phi))] @ H)"
      using extension by simp
    note lifted = implicit_subst_env_binder[OF support env extension' E_CAbs.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> Typing ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "Typing ([(x,Co (subst_constraint terms coercions phi))] @ H) (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "Typing H (subst_tm terms coercions (a_UCAbs a)) (subst_tm terms coercions (a_CPi phi B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CAbs[where ?L.0="?L"])
      using bodies apply simp
      using E_CAbs.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_CApp G a1 a b A B1)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    show "Typing H (subst_tm terms coercions (a_CApp a1 g_Triv)) (subst_tm terms coercions (open_tm_wrt_co B1 g_Triv))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CApp[where ?a.0="(subst_tm terms coercions a)" and ?b.0="(subst_tm terms coercions b)" and ?A.0="(subst_tm terms coercions A)"])
      using E_CApp.IH(1)[rule_format, OF env] apply simp
      using E_CApp.IH(2)[rule_format, OF env implicit_subst_env_full[OF env]] by simp
  qed
next
  case (E_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H assume env: "implicit_subst_env terms coercions G H"
    have "Typing H (a_Fam F) A"
      by (rule Task.E_Fam[OF implicit_subst_env_ctx[OF env] E_Fam.hyps(2,3)])
    then show "Typing H (subst_tm terms coercions (a_Fam F)) (subst_tm terms coercions A)" using implicit_subst_fix_type[OF E_Fam.hyps(2)] by simp
  qed
next
  case (E_PropCong G D A1 A2 A B1 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "Iso H E (subst_constraint terms coercions (Eq A1 B1 A)) (subst_constraint terms coercions (Eq A2 B2 A))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_PropCong)
      using E_PropCong.IH(1)[rule_format, OF env available] apply simp
      using E_PropCong.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (E_IsoConv G D A B A1 A2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "Iso H E (subst_constraint terms coercions (Eq A1 A2 A)) (subst_constraint terms coercions (Eq A1 A2 B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_IsoConv)
      using E_IsoConv.IH(1)[rule_format, OF env available] apply simp
      using E_IsoConv.IH(2)[rule_format, OF env] apply simp
      using E_IsoConv.IH(3)[rule_format, OF env] by simp
  qed
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "Iso H E (subst_constraint terms coercions phi1) (subst_constraint terms coercions phi2)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CPiFst[where ?B1.0="(subst_tm terms coercions B1)" and ?B2.0="(subst_tm terms coercions B2)"])
      using E_CPiFst.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (E_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
      using implicit_subst_available_eq[OF available E_Assn.hyps(3,2)] .
  qed
next
  case (E_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions a) (subst_tm terms coercions A)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Refl)
      using E_Refl.IH(1)[rule_format, OF env] by simp
  qed
next
  case (E_Sym G D b a A)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Sym)
      using E_Sym.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (E_Trans G D a a1 A b)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Trans[where ?a1.0="(subst_tm terms coercions a1)"])
      using E_Trans.IH(1)[rule_format, OF env available] apply simp
      using E_Trans.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (E_Beta G a1 B a2 D)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a1) (subst_tm terms coercions a2) (subst_tm terms coercions B)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Beta)
      using E_Beta.IH(1)[rule_format, OF env] apply simp
      using E_Beta.IH(2)[rule_format, OF env] apply simp
      using subst_Beta[OF E_Beta.hyps(3) closed support] by simp
  qed
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    note extension = implicit_term_extension[OF implicit_subst_env_ctx[OF env] E_PiCong.IH(3)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Tm A1))] @ H)"
      using extension by simp
    note lifted = implicit_subst_available_binder[OF support env available extension' E_PiCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_tm_wrt_tm (subst_tm terms coercions B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B2) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "DefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_tm_wrt_tm (subst_tm terms coercions B1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B2) (a_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "DefEq H E (subst_tm terms coercions (a_Pi rho A1 B1)) (subst_tm terms coercions (a_Pi rho A2 B2)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_PiCong[where ?L.0="?L"])
      using E_PiCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using E_PiCong.IH(3)[rule_format, OF env] apply simp
      using E_PiCong.IH(4)[rule_format, OF env] apply simp
      using E_PiCong.IH(5)[rule_format, OF env] by simp
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    note extension = implicit_term_extension[OF implicit_subst_env_ctx[OF env] E_AbsCong.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Tm A1))] @ H)"
      using extension by simp
    note lifted = implicit_subst_available_binder[OF support env available extension' E_AbsCong.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_tm_wrt_tm (subst_tm terms coercions b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "DefEq ([(x,Tm (subst_tm terms coercions A1))] @ H) E (open_tm_wrt_tm (subst_tm terms coercions b1) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions b2) (a_Var_f x)) (open_tm_wrt_tm (subst_tm terms coercions B) (a_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_tm[OF closed] subst_vars_outside[OF support xS])
    qed
    show "DefEq H E (subst_tm terms coercions (a_UAbs rho b1)) (subst_tm terms coercions (a_UAbs rho b2)) (subst_tm terms coercions (a_Pi rho A1 B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_AbsCong[where ?L.0="?L"])
      using bodies apply simp
      using E_AbsCong.IH(2)[rule_format, OF env] apply simp
      using subst_RhoCheck_body_plain[OF closed support E_AbsCong.hyps(2), where K="D |\<union>| ctx_dom H"] apply (simp add: funion_assoc)
      using subst_RhoCheck_body_plain[OF closed support E_AbsCong.hyps(3), where K="D |\<union>| ctx_dom H"] by (simp add: funion_assoc)
  qed
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions (a_App a1 Rel a2)) (subst_tm terms coercions (a_App b1 Rel b2)) (subst_tm terms coercions (open_tm_wrt_tm B a2))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_AppCong[where ?A.0="(subst_tm terms coercions A)"])
      using E_AppCong.IH(1)[rule_format, OF env available] apply simp
      using E_AppCong.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (E_IAppCong G D a1 b1 A B a)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions (a_App a1 Irrel a_Bullet)) (subst_tm terms coercions (a_App b1 Irrel a_Bullet)) (subst_tm terms coercions (open_tm_wrt_tm B a))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_IAppCong[where ?A.0="(subst_tm terms coercions A)"])
      using E_IAppCong.IH(1)[rule_format, OF env available] apply simp
      using E_IAppCong.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions A1) (subst_tm terms coercions A2) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_PiFst[where ?rho.0="rho" and ?B1.0="(subst_tm terms coercions B1)" and ?B2.0="(subst_tm terms coercions B2)"])
      using E_PiFst.IH(1)[rule_format, OF env available] by simp
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions (open_tm_wrt_tm B1 a1)) (subst_tm terms coercions (open_tm_wrt_tm B2 a2)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_PiSnd[where ?rho.0="rho" and ?A1.0="(subst_tm terms coercions A1)" and ?A2.0="(subst_tm terms coercions A2)"])
      using E_PiSnd.IH(1)[rule_format, OF env available] apply simp
      using E_PiSnd.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    note extension = implicit_co_extension[OF implicit_subst_env_ctx[OF env] E_CPiCong.IH(3)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Co phi1))] @ H)"
      using extension by simp
    note lifted = implicit_subst_available_binder[OF support env available extension' E_CPiCong.IH(2), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_tm_wrt_co (subst_tm terms coercions A) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "DefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_tm_wrt_co (subst_tm terms coercions A) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x)) a_Star"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "DefEq H E (subst_tm terms coercions (a_CPi phi1 A)) (subst_tm terms coercions (a_CPi phi2 B)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CPiCong[where ?L.0="?L"])
      using E_CPiCong.IH(1)[rule_format, OF env available] apply simp
      using bodies apply simp
      using E_CPiCong.IH(3)[rule_format, OF env] apply simp
      using E_CPiCong.IH(4)[rule_format, OF env] apply simp
      using E_CPiCong.IH(5)[rule_format, OF env] by simp
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    let ?R = "introduced_names S terms coercions"
    let ?L = "L |\<union>| S |\<union>| ?R |\<union>| D |\<union>| ctx_dom H"
    note extension = implicit_co_extension[OF implicit_subst_env_ctx[OF env] E_CAbsCong.IH(2)[rule_format, OF env, simplified]]
    have extension': "\<forall>x. x |\<notin>| ctx_dom H \<longrightarrow> Ctx ([(x,subst_sort terms coercions (Co phi1))] @ H)"
      using extension by simp
    note lifted = implicit_subst_available_binder[OF support env available extension' E_CAbsCong.IH(1), where R="?R"]
    have bodies: "\<forall>x. x |\<notin>| ?L \<longrightarrow> DefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions b) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| ?L"
      then have xS: "x |\<notin>| S" by simp
      show "DefEq ([(x,Co (subst_constraint terms coercions phi1))] @ H) E (open_tm_wrt_co (subst_tm terms coercions a) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions b) (g_Var_f x)) (open_tm_wrt_co (subst_tm terms coercions B) (g_Var_f x))"
        using lifted[rule_format, OF fresh] by (simp add: subst_open_co[OF closed] subst_vars_outside[OF support xS])
    qed
    show "DefEq H E (subst_tm terms coercions (a_UCAbs a)) (subst_tm terms coercions (a_UCAbs b)) (subst_tm terms coercions (a_CPi phi1 B))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CAbsCong[where ?L.0="?L"])
      using bodies apply simp
      using E_CAbsCong.IH(2)[rule_format, OF env] by simp
  qed
next
  case (E_CAppCong G D a1 b1 a b A B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions (a_CApp a1 g_Triv)) (subst_tm terms coercions (a_CApp b1 g_Triv)) (subst_tm terms coercions (open_tm_wrt_co B g_Triv))"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CAppCong[where ?a.0="(subst_tm terms coercions a)" and ?b.0="(subst_tm terms coercions b)" and ?A.0="(subst_tm terms coercions A)"])
      using E_CAppCong.IH(1)[rule_format, OF env available] apply simp
      using E_CAppCong.IH(2)[rule_format, OF env implicit_subst_env_full[OF env]] by simp
  qed
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions (open_tm_wrt_co B1 g_Triv)) (subst_tm terms coercions (open_tm_wrt_co B2 g_Triv)) (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_CPiSnd[where ?a1.0="(subst_tm terms coercions a1)" and ?a2.0="(subst_tm terms coercions a2)" and ?A.0="(subst_tm terms coercions A)" and ?a1'.0="(subst_tm terms coercions a1')" and ?a2'.0="(subst_tm terms coercions a2')" and ?A'.0="(subst_tm terms coercions A')"])
      using E_CPiSnd.IH(1)[rule_format, OF env available] apply simp
      using E_CPiSnd.IH(2)[rule_format, OF env implicit_subst_env_full[OF env]] apply simp
      using E_CPiSnd.IH(3)[rule_format, OF env implicit_subst_env_full[OF env]] by simp
  qed
next
  case (E_Cast G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a') (subst_tm terms coercions b') (subst_tm terms coercions A')"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_Cast[where ?a.0="(subst_tm terms coercions a)" and ?b.0="(subst_tm terms coercions b)" and ?A.0="(subst_tm terms coercions A)"])
      using E_Cast.IH(1)[rule_format, OF env available] apply simp
      using E_Cast.IH(2)[rule_format, OF env available] by simp
  qed
next
  case (E_EqConv G D a b A B)
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions B)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_EqConv[where ?A.0="(subst_tm terms coercions A)"])
      using E_EqConv.IH(1)[rule_format, OF env available] apply simp
      using E_EqConv.IH(2)[rule_format, OF env implicit_subst_env_full[OF env]] by simp
  qed
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H E assume env: "implicit_subst_env terms coercions G H"
    assume available: "implicit_subst_available terms coercions G H D E"
    show "DefEq H E (subst_tm terms coercions A) (subst_tm terms coercions A') (subst_tm terms coercions a_Star)"
      apply (simp only: subst_tm.simps subst_co.simps subst_constraint.simps subst_open_tm[OF closed] subst_open_co[OF closed])?
      apply (rule Task.E_IsoSnd[where ?a.0="(subst_tm terms coercions a)" and ?b.0="(subst_tm terms coercions b)" and ?a'.0="(subst_tm terms coercions a')" and ?b'.0="(subst_tm terms coercions b')"])
      using E_IsoSnd.IH(1)[rule_format, OF env available] by simp
  qed
next
  case E_Empty
  show ?case by simp
next
  case (E_ConsTm G A x)
  show ?case by simp
next
  case (E_ConsCo G phi c)
  show ?case by simp
qed

lemma implicit_indices:
  "PropWff G1 p \<Longrightarrow> indices_constraint 0 0 p"
  "Typing G2 a A \<Longrightarrow> indices_tm 0 0 a \<and> indices_tm 0 0 A"
  "Iso G3 D3 p1 p2 \<Longrightarrow> indices_constraint 0 0 p1 \<and> indices_constraint 0 0 p2"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> indices_tm 0 0 a4 \<and> indices_tm 0 0 b4 \<and> indices_tm 0 0 A4"
  "Ctx G5 \<Longrightarrow> \<forall>x t. binds x t G5 \<longrightarrow> closed_sort t"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5 rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  then show ?case by simp
next
  case (E_Star G)
  then show ?case by simp
next
  case (E_Var G x A)
  have binding: "closed_sort (Tm A)"
    by (rule E_Var.IH(1)[THEN spec, THEN spec, THEN mp, OF E_Var.hyps(2)])
  then show ?case by simp
next
  case (E_Pi L A G B rho)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_Pi.IH(1) by simp
  have body1: "indices_tm 1 0 B" by (rule indices_tm_binder_tm[OF opened1])
  show ?case using E_Pi.IH(2) body1 by simp
next
  case (E_Abs L A G a B rho)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm a (a_Var_f x))"
    using E_Abs.IH(1) by simp
  have body1: "indices_tm 1 0 a" by (rule indices_tm_binder_tm[OF opened1])
  have opened2: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_Abs.IH(1) by simp
  have body2: "indices_tm 1 0 B" by (rule indices_tm_binder_tm[OF opened2])
  show ?case using E_Abs.IH(2) body1 body2 by simp
next
  case (E_App G b A B a)
  have body: "indices_tm 1 0 B" using E_App.IH(1) by simp
  have argument: "indices_tm 0 0 a" using E_App.IH(2) by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_tm B a)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_App.IH opened by simp
next
  case (E_IApp G b A B a)
  have body: "indices_tm 1 0 B" using E_IApp.IH(1) by simp
  have argument: "indices_tm 0 0 a" using E_IApp.IH(2) by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_tm B a)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_IApp.IH opened by simp
next
  case (E_Conv G a A B)
  then show ?case by simp
next
  case (E_CPi L phi G B)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CPi.IH(1) by simp
  have body1: "indices_tm 0 1 B" by (rule indices_tm_binder_co[OF opened1])
  show ?case using E_CPi.IH(2) body1 by simp
next
  case (E_CAbs L phi G a B)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co a (g_Var_f x))"
    using E_CAbs.IH(1) by simp
  have body1: "indices_tm 0 1 a" by (rule indices_tm_binder_co[OF opened1])
  have opened2: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CAbs.IH(1) by simp
  have body2: "indices_tm 0 1 B" by (rule indices_tm_binder_co[OF opened2])
  show ?case using E_CAbs.IH(2) body1 body2 by simp
next
  case (E_CApp G a1 a b A B1)
  have body: "indices_tm 0 1 B1" using E_CApp.IH(1) by simp
  have argument: "indices_co 0 0 g_Triv" by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_co B1 g_Triv)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_CApp.IH opened by simp
next
  case (E_Fam G F a A)
  then show ?case by simp
next
  case (E_PropCong G D A1 A2 A B1 B2)
  then show ?case by simp
next
  case (E_IsoConv G D A B A1 A2)
  then show ?case by simp
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  then show ?case by simp
next
  case (E_Assn G c a b A D)
  have binding: "closed_sort (Co (Eq a b A))"
    by (rule E_Assn.IH(1)[THEN spec, THEN spec, THEN mp, OF E_Assn.hyps(2)])
  then show ?case by simp
next
  case (E_Refl G a A D)
  then show ?case by simp
next
  case (E_Sym G D b a A)
  then show ?case by simp
next
  case (E_Trans G D a a1 A b)
  then show ?case by simp
next
  case (E_Beta G a1 B a2 D)
  then show ?case by simp
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  then show ?case by simp
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm b1 (a_Var_f x))"
    using E_AbsCong.IH(1) by simp
  have body1: "indices_tm 1 0 b1" by (rule indices_tm_binder_tm[OF opened1])
  have opened2: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm b2 (a_Var_f x))"
    using E_AbsCong.IH(1) by simp
  have body2: "indices_tm 1 0 b2" by (rule indices_tm_binder_tm[OF opened2])
  have opened3: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_tm B (a_Var_f x))"
    using E_AbsCong.IH(1) by simp
  have body3: "indices_tm 1 0 B" by (rule indices_tm_binder_tm[OF opened3])
  show ?case using E_AbsCong.IH(2) body1 body2 body3 by simp
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  have body: "indices_tm 1 0 B" using E_AppCong.IH(1) by simp
  have argument: "indices_tm 0 0 a2" using E_AppCong.IH(2) by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_tm B a2)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_AppCong.IH opened by simp
next
  case (E_IAppCong G D a1 b1 A B a)
  have body: "indices_tm 1 0 B" using E_IAppCong.IH(1) by simp
  have argument: "indices_tm 0 0 a" using E_IAppCong.IH(2) by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_tm B a)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_IAppCong.IH opened by simp
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  then show ?case by simp
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  have B1: "indices_tm 1 0 B1" and B2: "indices_tm 1 0 B2" using E_PiSnd.IH(1) by simp_all
  have a1: "indices_tm 0 0 a1" and a2: "indices_tm 0 0 a2" using E_PiSnd.IH(2) by simp_all
  have opened1: "indices_tm 0 0 (open_tm_wrt_tm B1 a1)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF a1 le_refl]) (use B1 in simp)
  have opened2: "indices_tm 0 0 (open_tm_wrt_tm B2 a2)"
    by (rule indices_open_tm_tm[where n=0 and m=0 and k=0, OF a2 le_refl]) (use B2 in simp)
  show ?case using opened1 opened2 by simp
next
  case (E_CPiCong G D phi1 phi2 L A B)
  then show ?case by simp
next
  case (E_CAbsCong L phi1 G D a b B)
  have opened1: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co a (g_Var_f x))"
    using E_CAbsCong.IH(1) by simp
  have body1: "indices_tm 0 1 a" by (rule indices_tm_binder_co[OF opened1])
  have opened2: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co b (g_Var_f x))"
    using E_CAbsCong.IH(1) by simp
  have body2: "indices_tm 0 1 b" by (rule indices_tm_binder_co[OF opened2])
  have opened3: "\<forall>x. x |\<notin>| L \<longrightarrow>
        indices_tm 0 0 (open_tm_wrt_co B (g_Var_f x))"
    using E_CAbsCong.IH(1) by simp
  have body3: "indices_tm 0 1 B" by (rule indices_tm_binder_co[OF opened3])
  show ?case using E_CAbsCong.IH(2) body1 body2 body3 by simp
next
  case (E_CAppCong G D a1 b1 a b A B)
  have body: "indices_tm 0 1 B" using E_CAppCong.IH(1) by simp
  have argument: "indices_co 0 0 g_Triv" by simp
  have opened: "indices_tm 0 0 (open_tm_wrt_co B g_Triv)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF argument le_refl]) (use body in simp)
  show ?case using E_CAppCong.IH opened by simp
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  have B1: "indices_tm 0 1 B1" and B2: "indices_tm 0 1 B2" using E_CPiSnd.IH(1) by simp_all
  have a1: "indices_co 0 0 g_Triv" and a2: "indices_co 0 0 g_Triv" by simp_all
  have opened1: "indices_tm 0 0 (open_tm_wrt_co B1 g_Triv)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF a1 le_refl]) (use B1 in simp)
  have opened2: "indices_tm 0 0 (open_tm_wrt_co B2 g_Triv)"
    by (rule indices_open_co_tm[where n=0 and m=0 and k=0, OF a2 le_refl]) (use B2 in simp)
  show ?case using opened1 opened2 by simp
next
  case (E_Cast G D a b A a' b' A')
  then show ?case by simp
next
  case (E_EqConv G D a b A B)
  then show ?case by simp
next
  case (E_IsoSnd G D a b A a' b' A')
  then show ?case by simp
next
  case E_Empty
  then show ?case by simp
next
  case (E_ConsTm G A x)
  then show ?case by auto
next
  case (E_ConsCo G phi c)
  then show ?case by auto
qed

fun stored_names where
  "stored_names (Tm A) = free_names_tm False A |\<union>| free_names_tm True A"
| "stored_names (Co p) = free_names_constraint False p |\<union>| free_names_constraint True p"

fun context_names where
  "context_names [] = {||}"
| "context_names ((x,t) # G) = finsert x (stored_names t |\<union>| context_names G)"

lemma context_names_lookup:
  "binds x t G \<Longrightarrow> z |\<notin>| context_names G \<Longrightarrow> z \<noteq> x \<and> z |\<notin>| stored_names t"
  by (induction G) (auto split: prod.splits)

lemma subst_one_identity_on:
  assumes support: "supported_substitution {|x|} terms coercions" and fresh: "x |\<notin>| F"
  shows "\<forall>y. y |\<in>| F \<longrightarrow> terms y = a_Var_f y \<and> coercions y = g_Var_f y"
proof (intro allI impI)
  fix y assume "y |\<in>| F"
  with fresh have "y |\<notin>| {|x|}" by auto
  then show "terms y = a_Var_f y \<and> coercions y = g_Var_f y"
    by (rule subst_vars_outside[OF support])
qed

lemma subst_sort_one_fixed:
  assumes support: "supported_substitution {|x|} terms coercions"
    and fresh: "x |\<notin>| stored_names t"
  shows "subst_sort terms coercions t = t"
proof (cases t)
  case (Tm A)
  with fresh have absent: "x |\<notin>| free_names_tm False A" "x |\<notin>| free_names_tm True A" by simp_all
  have "subst_tm terms coercions A = A"
    by (rule subst_fixed_tm; use subst_one_identity_on[OF support absent(1)]
            subst_one_identity_on[OF support absent(2)] in \<open>simp\<close>)
  then show ?thesis by (simp add: Tm)
next
  case (Co p)
  with fresh have absent: "x |\<notin>| free_names_constraint False p" "x |\<notin>| free_names_constraint True p" by simp_all
  have "subst_constraint terms coercions p = p"
    by (rule subst_fixed_constraint; use subst_one_identity_on[OF support absent(1)]
            subst_one_identity_on[OF support absent(2)] in \<open>simp\<close>)
  then show ?thesis by (simp add: Co)
qed

lemma implicit_subst_env_identity:
  assumes ctx: "Ctx G" and support: "supported_substitution {|x|} terms coercions"
    and fresh: "x |\<notin>| context_names G"
  shows "implicit_subst_env terms coercions G G"
proof -
  have fixed_sort: "\<And>z t. binds z t G \<Longrightarrow> subst_sort terms coercions t = t"
    by (rule subst_sort_one_fixed[OF support context_names_lookup[OF _ fresh, THEN conjunct2]])
  have fixed_term: "\<And>z t. binds z t G \<Longrightarrow> terms z = a_Var_f z"
  proof -
    fix z t assume bound: "binds z t G"
    from context_names_lookup[OF bound fresh] have "z |\<notin>| {|x|}" by auto
    then show "terms z = a_Var_f z" by (rule subst_vars_outside[OF support, THEN conjunct1])
  qed
  have typed: "\<forall>z A. binds z (Tm A) G \<longrightarrow> Typing G (terms z) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix z A assume bound: "binds z (Tm A) G"
    show "Typing G (terms z) (subst_tm terms coercions A)"
      using E_Var[OF ctx bound] fixed_sort[OF bound] fixed_term[OF bound] by simp
  qed
  have eq: "implicit_subst_available terms coercions G G (ctx_dom G) (ctx_dom G)"
    unfolding implicit_subst_available_def
  proof (intro allI impI)
    fix c a b A assume active: "c |\<in>| ctx_dom G" and bound: "binds c (Co (Eq a b A)) G"
    show "DefEq G (ctx_dom G) (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
      using E_Assn[OF ctx bound active] fixed_sort[OF bound] by simp
  qed
  show ?thesis using ctx typed eq by (simp add: implicit_subst_env_def)
qed

lemma implicit_subst_env_head:
  assumes env: "implicit_subst_env terms coercions G H"
    and head_typing: "\<forall>A. t = Tm A \<longrightarrow> Typing H (terms x) (subst_tm terms coercions A)"
    and evidence: "\<forall>a b A. t = Co (Eq a b A) \<longrightarrow>
      DefEq H (ctx_dom H) (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
  shows "implicit_subst_env terms coercions ([(x,t)] @ G) H"
proof -
  have typed: "\<forall>y A. binds y (Tm A) ([(x,t)] @ G) \<longrightarrow>
      Typing H (terms y) (subst_tm terms coercions A)"
  proof (intro allI impI)
    fix y A assume bound: "binds y (Tm A) ([(x,t)] @ G)"
    show "Typing H (terms y) (subst_tm terms coercions A)"
      using bound head_typing[THEN spec, of A] implicit_subst_env_term[OF env, of y A] by auto
  qed
  have available: "implicit_subst_available terms coercions ([(x,t)] @ G) H (ctx_dom ([(x,t)] @ G)) (ctx_dom H)"
    unfolding implicit_subst_available_def
  proof (intro allI impI)
    fix c a b A assume "c |\<in>| ctx_dom ([(x,t)] @ G)"
      and bind: "binds c (Co (Eq a b A)) ([(x,t)] @ G)"
    show "DefEq H (ctx_dom H) (subst_tm terms coercions a) (subst_tm terms coercions b) (subst_tm terms coercions A)"
    proof (cases "(c,Co (Eq a b A)) = (x,t)")
      case True
      then show ?thesis using evidence[rule_format, of a b A] by simp
    next
      case False
      with bind have tail: "binds c (Co (Eq a b A)) G" by auto
      show ?thesis
        by (rule implicit_subst_available_eq[OF implicit_subst_env_full[OF env] binds_in_ctx_dom[OF tail] tail])
    qed
  qed
  show ?thesis using implicit_subst_env_ctx[OF env] typed available unfolding implicit_subst_env_def by blast
qed

lemma implicit_open_term_kind:
  assumes argument: "Typing G u A"
    and ctx_fresh: "x |\<notin>| context_names G" and domain_fresh: "x |\<notin>| stored_names (Tm A)"
    and body_fresh: "x |\<notin>| free_names_tm False b"
    and body: "Typing ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) a_Star"
  shows "Typing G (open_tm_wrt_tm b u) a_Star"
proof -
  let ?terms = "a_Var_f(x := u)"
  have support: "supported_substitution {|x|} ?terms g_Var_f" by (auto simp: supported_substitution_def)
  have closed: "closed_substitution ?terms g_Var_f"
    using implicit_indices(2)[OF argument, THEN conjunct1] by (auto simp: closed_substitution_def)
  have ctx: "Ctx G" by (rule implicit_contexts(2)[OF argument])
  have env: "implicit_subst_env ?terms g_Var_f G G"
    by (rule implicit_subst_env_identity[OF ctx support ctx_fresh])
  have A: "subst_tm ?terms g_Var_f A = A" using subst_sort_one_fixed[OF support domain_fresh] by simp
  have env': "implicit_subst_env ?terms g_Var_f ([(x,Tm A)] @ G) G"
    by (rule implicit_subst_env_head[OF env]; use argument A in \<open>auto\<close>)
  have result: "Typing G (subst_tm ?terms g_Var_f (open_tm_wrt_tm b (a_Var_f x))) (subst_tm ?terms g_Var_f a_Star)"
    by (rule implicit_substitution(2)[OF closed support body, rule_format, OF env'])
  have b: "subst_tm ?terms g_Var_f (open_tm_wrt_tm b (a_Var_f x)) = open_tm_wrt_tm b u"
    by (simp only: subst_tm_open_close_tm[where k=0] close_tm_open_tm[OF body_fresh])
  show ?thesis using result by (simp only: b subst_tm.simps)
qed

lemma implicit_open_co_kind:
  assumes evidence: "DefEq G (ctx_dom G) a a' A"
    and ctx_fresh: "x |\<notin>| context_names G" and domain_fresh: "x |\<notin>| stored_names (Co (Eq a a' A))"
    and body_fresh: "x |\<notin>| free_names_tm True b"
    and body: "Typing ([(x,Co (Eq a a' A))] @ G) (open_tm_wrt_co b (g_Var_f x)) a_Star"
  shows "Typing G (open_tm_wrt_co b g_Triv) a_Star"
proof -
  let ?coercions = "g_Var_f(x := g_Triv)"
  have support: "supported_substitution {|x|} a_Var_f ?coercions" by (auto simp: supported_substitution_def)
  have closed: "closed_substitution a_Var_f ?coercions" by (auto simp: closed_substitution_def)
  have env: "implicit_subst_env a_Var_f ?coercions G G"
    by (rule implicit_subst_env_identity[OF implicit_contexts(4)[OF evidence] support ctx_fresh])
  have a: "subst_tm a_Var_f ?coercions a = a" and a': "subst_tm a_Var_f ?coercions a' = a'"
    and A: "subst_tm a_Var_f ?coercions A = A"
    using subst_sort_one_fixed[OF support domain_fresh] by simp_all
  have env': "implicit_subst_env a_Var_f ?coercions ([(x,Co (Eq a a' A))] @ G) G"
    by (rule implicit_subst_env_head[OF env]; use evidence a a' A in \<open>auto\<close>)
  have result: "Typing G (subst_tm a_Var_f ?coercions (open_tm_wrt_co b (g_Var_f x)))
       (subst_tm a_Var_f ?coercions a_Star)"
    by (rule implicit_substitution(2)[OF closed support body, rule_format, OF env'])
  have b: "subst_tm a_Var_f ?coercions (open_tm_wrt_co b (g_Var_f x)) = open_tm_wrt_co b g_Triv"
    by (simp only: subst_co_open_close_tm[where k=0] close_co_open_tm[OF body_fresh])
  show ?thesis using result by (simp only: b subst_tm.simps)
qed
lemma implicit_product_forms:
  "PropWff G1 p \<Longrightarrow> True"
  "Typing G2 a A \<Longrightarrow>
     (\<forall>rho U V. a = a_Pi rho U V \<longrightarrow> Typing G2 U a_Star \<and>
        (\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm U)] @ G2) (open_tm_wrt_tm V (a_Var_f x)) a_Star)) \<and>
     (\<forall>q V. a = a_CPi q V \<longrightarrow> PropWff G2 q \<and>
        (\<exists>L. \<forall>c. c |\<notin>| L \<longrightarrow> Typing ([(c,Co q)] @ G2) (open_tm_wrt_co V (g_Var_f c)) a_Star))"
  "Iso G3 D3 p1 p2 \<Longrightarrow> True"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> True"
  "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case E_Wff
  then show ?case by simp
next
  case E_Star
  then show ?case by simp
next
  case E_Var
  then show ?case by simp
next
  case (E_Pi L A G B rho)
  then show ?case by (auto intro!: exI[of _ L])
next
  case E_Abs
  then show ?case by simp
next
  case E_App
  then show ?case by simp
next
  case E_IApp
  then show ?case by simp
next
  case E_Conv
  then show ?case by simp
next
  case (E_CPi L phi G B)
  then show ?case by (auto intro!: exI[of _ L])
next
  case E_CAbs
  then show ?case by simp
next
  case E_CApp
  then show ?case by simp
next
  case E_Fam
  then show ?case by simp
next
  case E_PropCong
  then show ?case by simp
next
  case E_IsoConv
  then show ?case by simp
next
  case E_CPiFst
  then show ?case by simp
next
  case E_Assn
  then show ?case by simp
next
  case E_Refl
  then show ?case by simp
next
  case E_Sym
  then show ?case by simp
next
  case E_Trans
  then show ?case by simp
next
  case E_Beta
  then show ?case by simp
next
  case E_PiCong
  then show ?case by simp
next
  case E_AbsCong
  then show ?case by simp
next
  case E_AppCong
  then show ?case by simp
next
  case E_IAppCong
  then show ?case by simp
next
  case E_PiFst
  then show ?case by simp
next
  case E_PiSnd
  then show ?case by simp
next
  case E_CPiCong
  then show ?case by simp
next
  case E_CAbsCong
  then show ?case by simp
next
  case E_CAppCong
  then show ?case by simp
next
  case E_CPiSnd
  then show ?case by simp
next
  case E_Cast
  then show ?case by simp
next
  case E_EqConv
  then show ?case by simp
next
  case E_IsoSnd
  then show ?case by simp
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

lemma implicit_Pi_formE:
  assumes "Typing G (a_Pi rho A B) T"
  obtains L where "Typing G A a_Star" and
    "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  using implicit_product_forms(2)[OF assms] by simp blast

lemma implicit_CPi_formE:
  assumes "Typing G (a_CPi p B) T"
  obtains L where "PropWff G p" and
    "\<forall>c. c |\<notin>| L \<longrightarrow> Typing ([(c,Co p)] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
  using implicit_product_forms(2)[OF assms] by simp blast

lemma implicit_product_result_kind:
  assumes product: "Typing G (a_Pi rho A B) a_Star" and argument: "Typing G a A"
  shows "Typing G (open_tm_wrt_tm B a) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    Typing ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using product by (elim implicit_Pi_formE) assumption
  let ?fresh = "L |\<union>| context_names G |\<union>| stored_names (Tm A) |\<union>| free_names_tm False B"
  obtain x where "x |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have fresh: "x |\<notin>| L" "x |\<notin>| context_names G"
       "x |\<notin>| stored_names (Tm A)" "x |\<notin>| free_names_tm False B"
    by (simp_all)
  show ?thesis by (rule implicit_open_term_kind[OF argument fresh(2-4) body[rule_format, OF fresh(1)]])
qed

lemma implicit_co_product_result_kind:
  assumes product: "Typing G (a_CPi (Eq a b A) B) a_Star" and argument: "DefEq G (ctx_dom G) a b A"
  shows "Typing G (open_tm_wrt_co B g_Triv) a_Star"
proof -
  obtain L where body: "\<forall>c. c |\<notin>| L \<longrightarrow>
    Typing ([(c,Co (Eq a b A))] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
    using product by (elim implicit_CPi_formE) assumption
  let ?fresh = "L |\<union>| context_names G |\<union>| stored_names (Co (Eq a b A)) |\<union>| free_names_tm True B"
  obtain c where "c |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have fresh: "c |\<notin>| L" "c |\<notin>| context_names G"
       "c |\<notin>| stored_names (Co (Eq a b A))" "c |\<notin>| free_names_tm True B"
    by (simp_all)
  show ?thesis by (rule implicit_open_co_kind[OF argument fresh(2-4) body[rule_format, OF fresh(1)]])
qed

lemma implicit_binding_formation:
  assumes ctx: "Ctx G" and bound: "binds x t G"
  shows "case t of Tm A \<Rightarrow> Typing G A a_Star | Co p \<Rightarrow> PropWff G p"
  using ctx bound
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons xt G)
  obtain y u where xt: "xt = (y,u)" by (cases xt)
  from Cons.prems(1) have "Ctx ((y,u) # G)" unfolding xt .
  then have head:
    "Ctx G \<and> (case u of Tm A \<Rightarrow> Typing G A a_Star | Co p \<Rightarrow> PropWff G p)"
    by (cases rule: Ctx.cases) auto
  have "case t of Tm A \<Rightarrow> Typing G A a_Star | Co p \<Rightarrow> PropWff G p"
  proof (cases "binds x t G")
    case True
    from Cons.IH True head show ?thesis by blast
  next
    case False
    with Cons.prems(2) have "t = u" by (simp add: xt)
    with head show ?thesis by simp
  qed
  moreover have "set G \<subseteq> set (xt # G)" by auto
  ultimately show ?case using Cons.prems(1)
    by (cases t) (auto intro: implicit_Typing_weaken implicit_PropWff_weaken)
qed

lemma implicit_wff_fields:
  "PropWff G (Eq a b A) \<Longrightarrow> Typing G a A \<and> Typing G b A \<and> Typing G A a_Star"
  by (cases rule: PropWff.cases) auto

lemma implicit_regular:
  "PropWff G1 p \<Longrightarrow> True"
  "Typing G2 a A \<Longrightarrow> Typing G2 A a_Star"
  "Iso G3 D3 p1 p2 \<Longrightarrow> PropWff G3 p1 \<and> PropWff G3 p2"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow> Typing G4 a4 A4 \<and> Typing G4 b4 A4 \<and> Typing G4 A4 a_Star"
  "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
      rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case by simp
next
  case (E_Star G)
  show ?case by (rule Task.E_Star[OF E_Star.hyps])
next
  case (E_Var G x A)
  show ?case using implicit_binding_formation[OF E_Var.hyps] by simp
next
  case (E_Pi L A G B rho)
  show ?case by (rule E_Star[OF implicit_contexts(2)[OF E_Pi.hyps(1)]])
next
  case (E_Abs L A G a B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using E_Abs.IH(1) by simp
  show ?case by (rule E_Pi[OF body E_Abs.hyps(1)])
next
  case (E_App G b A B a)
  show ?case by (rule implicit_product_result_kind[OF E_App.IH(1) E_App.hyps(2)])
next
  case (E_IApp G b A B a)
  show ?case by (rule implicit_product_result_kind[OF E_IApp.IH(1) E_IApp.hyps(2)])
next
  case (E_Conv G a A B)
  show ?case by (rule E_Conv.hyps(3))
next
  case (E_CPi L phi G B)
  show ?case by (rule E_Star[OF implicit_contexts(1)[OF E_CPi.hyps(1)]])
next
  case (E_CAbs L phi G a B)
  have body: "\<forall>c. c |\<notin>| L \<longrightarrow>
      Typing ([(c,Co phi)] @ G) (open_tm_wrt_co B (g_Var_f c)) a_Star"
    using E_CAbs.IH(1) by simp
  show ?case by (rule E_CPi[OF body E_CAbs.hyps(1)])
next
  case (E_CApp G a1 a b A B1)
  show ?case by (rule implicit_co_product_result_kind[OF E_CApp.IH(1) E_CApp.hyps(2)])
next
  case (E_Fam G F a A)
  show ?case by (rule implicit_Typing_weaken[OF E_Fam.hyps(3,1)]) simp
next
  case (E_PropCong G D A1 A2 A B1 B2)
  then show ?case by (auto intro: E_Wff)
next
  case (E_IsoConv G D A B A1 A2)
  then show ?case by simp
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  have left: "Typing G (a_CPi phi1 B1) a_Star" and right: "Typing G (a_CPi phi2 B2) a_Star"
    using E_CPiFst.IH by simp_all
  have "PropWff G phi1" using left by (elim implicit_CPi_formE) assumption
  moreover have "PropWff G phi2" using right by (elim implicit_CPi_formE) assumption
  ultimately show ?case by simp
next
  case (E_Assn G c a b A D)
  have wf: "PropWff G (Eq a b A)" using implicit_binding_formation[OF E_Assn.hyps(1,2)] by simp
  show ?case by (rule implicit_wff_fields[OF wf])
next
  case (E_Refl G a A D)
  then show ?case by simp
next
  case (E_Sym G D b a A)
  then show ?case by simp
next
  case (E_Trans G D a a1 A b)
  then show ?case by simp
next
  case (E_Beta G a1 B a2 D)
  then show ?case by simp
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case using E_PiCong.hyps E_Star[OF implicit_contexts(2)[OF E_PiCong.hyps(3)]] by simp
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  have left: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A1)] @ G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and right: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A1)] @ G) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and kind: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Tm A1)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using E_AbsCong.IH(1) by simp_all
  show ?case using E_Abs[OF left E_AbsCong.hyps(1) E_AbsCong.hyps(2)]
      E_Abs[OF right E_AbsCong.hyps(1) E_AbsCong.hyps(3)]
      E_Pi[OF kind E_AbsCong.hyps(1)] by simp
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  have f1: "Typing G a1 (a_Pi Rel A B)" and f2: "Typing G b1 (a_Pi Rel A B)"
    and product: "Typing G (a_Pi Rel A B) a_Star" using E_AppCong.IH(1) by simp_all
  have a1: "Typing G a2 A" and a2: "Typing G b2 A" using E_AppCong.IH(2) by simp_all
  have kind: "Typing G (open_tm_wrt_tm B a2) a_Star" by (rule implicit_product_result_kind[OF product a1])
  have refl: "DefEq G (ctx_dom G) (a_Pi Rel A B) (a_Pi Rel A B) a_Star" by (rule E_Refl[OF product])
  have arg_eq: "DefEq G (ctx_dom G) b2 a2 A" by (rule E_Sym[OF implicit_DefEq_full[OF E_AppCong.hyps(2)]])
  have eq: "DefEq G (ctx_dom G) (open_tm_wrt_tm B b2) (open_tm_wrt_tm B a2) a_Star"
    by (rule E_PiSnd[OF refl arg_eq])
  show ?case using E_App[OF f1 a1] E_Conv[OF E_App[OF f2 a2] eq kind] kind by simp
next
  case (E_IAppCong G D a1 b1 A B a)
  have f1: "Typing G a1 (a_Pi Irrel A B)" and f2: "Typing G b1 (a_Pi Irrel A B)"
    and product: "Typing G (a_Pi Irrel A B) a_Star" using E_IAppCong.IH(1) by simp_all
  have kind: "Typing G (open_tm_wrt_tm B a) a_Star" by (rule implicit_product_result_kind[OF product E_IAppCong.hyps(2)])
  show ?case using E_IApp[OF f1 E_IAppCong.hyps(2)] E_IApp[OF f2 E_IAppCong.hyps(2)] kind by simp
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  have p1: "Typing G (a_Pi rho A1 B1) a_Star" and p2: "Typing G (a_Pi rho A2 B2) a_Star"
    using E_PiFst.IH by simp_all
  have A1: "Typing G A1 a_Star" using p1 by (elim implicit_Pi_formE) assumption
  have A2: "Typing G A2 a_Star" using p2 by (elim implicit_Pi_formE) assumption
  show ?case using A1 A2 E_Star[OF implicit_contexts(2)[OF p1]] by simp
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  have p1: "Typing G (a_Pi rho A1 B1) a_Star" and p2: "Typing G (a_Pi rho A2 B2) a_Star"
    using E_PiSnd.IH(1) by simp_all
  have A2: "Typing G A2 a_Star" using p2 by (elim implicit_Pi_formE) assumption
  have a1: "Typing G a1 A1" and a2: "Typing G a2 A1" using E_PiSnd.IH(2) by simp_all
  have a2': "Typing G a2 A2" by (rule E_Conv[OF a2 implicit_DefEq_full[OF E_PiFst[OF E_PiSnd.hyps(1)]] A2])
  show ?case using implicit_product_result_kind[OF p1 a1] implicit_product_result_kind[OF p2 a2']
      E_Star[OF implicit_contexts(2)[OF p1]] by simp
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case using E_CPiCong.hyps E_Star[OF implicit_contexts(1)[OF E_CPiCong.hyps(2)]] by simp
next
  case (E_CAbsCong L phi1 G D a b B)
  have left: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co phi1)] @ G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    and right: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co phi1)] @ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    and kind: "\<forall>x. x |\<notin>| L \<longrightarrow> Typing ([(x,Co phi1)] @ G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using E_CAbsCong.IH(1) by simp_all
  show ?case using E_CAbs[OF left E_CAbsCong.hyps(1)]
      E_CAbs[OF right E_CAbsCong.hyps(1)]
      E_CPi[OF kind E_CAbsCong.hyps(1)] by simp
next
  case (E_CAppCong G D a1 b1 a b A B)
  have f1: "Typing G a1 (a_CPi (Eq a b A) B)" and f2: "Typing G b1 (a_CPi (Eq a b A) B)"
    and product: "Typing G (a_CPi (Eq a b A) B) a_Star" using E_CAppCong.IH(1) by simp_all
  show ?case using E_CApp[OF f1 E_CAppCong.hyps(2)] E_CApp[OF f2 E_CAppCong.hyps(2)]
    implicit_co_product_result_kind[OF product E_CAppCong.hyps(2)] by simp
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  have p1: "Typing G (a_CPi (Eq a1 a2 A) B1) a_Star" and p2: "Typing G (a_CPi (Eq a1' a2' A') B2) a_Star"
    using E_CPiSnd.IH(1) by simp_all
  show ?case using implicit_co_product_result_kind[OF p1 E_CPiSnd.hyps(2)]
    implicit_co_product_result_kind[OF p2 E_CPiSnd.hyps(3)] E_Star[OF implicit_contexts(2)[OF p1]] by simp
next
  case (E_Cast G D a b A a' b' A')
  show ?case by (rule implicit_wff_fields[OF E_Cast.IH(2)[THEN conjunct2]])
next
  case (E_EqConv G D a b A B)
  have a: "Typing G a A" and b: "Typing G b A" using E_EqConv.IH(1) by simp_all
  have kind: "Typing G B a_Star" using E_EqConv.IH(2) by simp
  show ?case using E_Conv[OF a E_EqConv.hyps(2) kind] E_Conv[OF b E_EqConv.hyps(2) kind] kind by simp
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case using implicit_wff_fields[OF E_IsoSnd.IH[THEN conjunct1]]
      implicit_wff_fields[OF E_IsoSnd.IH[THEN conjunct2]] E_Star[OF implicit_contexts(3)[OF E_IsoSnd.hyps]] by simp
next
  case E_Empty
  show ?case by simp
next
  case (E_ConsTm G A x)
  show ?case by simp
next
  case (E_ConsCo G phi c)
  show ?case by simp
qed

lemmas implicit_Typing_formation = implicit_regular(2)
lemmas implicit_Iso_wff = implicit_regular(3)
lemmas implicit_DefEq_typing = implicit_regular(4)


lemma ann_wff_left:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> AnnTyping G a A"
  by (elim ann_Eq_wffE) assumption

lemma ann_wff_right:
  assumes "AnnPropWff G (Eq a b A)"
  obtains B where "AnnTyping G b B" "erase_tm A = erase_tm B"
  using assms by (elim ann_Eq_wffE) blast

lemma erase_transport_tm:
  assumes transport: "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g))"
  shows "erase_tm b3 = erase_tm b2"
proof (rule open_tm_cofinite_inj[where L=L and k=0], intro allI impI)
  fix x assume outside: "x |\<notin>| L"
  from arg_cong[OF transport[rule_format, OF outside], of erase_tm]
  show "open_tm_wrt_tm (erase_tm b3) (a_Var_f x) = open_tm_wrt_tm (erase_tm b2) (a_Var_f x)" by simp
qed

lemma erase_transport_co:
  assumes transport: "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_co b3 (g_Var_f x) = open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g))"
  shows "erase_tm b3 = erase_tm b2"
proof -
  obtain x where "x |\<notin>| L" using exists_fresh_nat[of L] by (blast 5)
  from arg_cong[OF transport[rule_format, OF this], of erase_tm]
  show ?thesis by simp
qed

lemma erase_eq_opened_tm:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow> Q x \<and>
      (\<forall>T. AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm b1 (a_Var_f x)) T \<longrightarrow>
       DefEq (erase_context ([(x,Tm A)] @ G)) D
         (erase_tm (open_tm_wrt_tm b1 (a_Var_f x))) (erase_tm (open_tm_wrt_tm b2 (a_Var_f x))) (erase_tm T))"
    and typed: "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnTyping ([(x,Tm A)] @ G)
         (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
    DefEq ([(x,Tm (erase_tm A))] @ erase_context G) D
      (open_tm_wrt_tm (erase_tm b1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b2) (a_Var_f x))
      (open_tm_wrt_tm (erase_tm B) (a_Var_f x))"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| L')"
  then have x1: "x |\<notin>| L" and x2: "x |\<notin>| L'" by simp_all
  note IH = body[rule_format, OF x1, THEN conjunct2, rule_format]
  from IH[OF typed[rule_format, OF x2]] show
    "DefEq ([(x,Tm (erase_tm A))] @ erase_context G) D
      (open_tm_wrt_tm (erase_tm b1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b2) (a_Var_f x))
      (open_tm_wrt_tm (erase_tm B) (a_Var_f x))" by simp
qed

lemma erase_eq_opened_co:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow> Q x \<and>
      (\<forall>T. AnnTyping ([(x,Co phi)] @ G) (open_tm_wrt_co b1 (g_Var_f x)) T \<longrightarrow>
       DefEq (erase_context ([(x,Co phi)] @ G)) D
         (erase_tm (open_tm_wrt_co b1 (g_Var_f x))) (erase_tm (open_tm_wrt_co b2 (g_Var_f x))) (erase_tm T))"
    and typed: "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnTyping ([(x,Co phi)] @ G)
         (open_tm_wrt_co b1 (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
    DefEq ([(x,Co (erase_constraint phi))] @ erase_context G) D
      (open_tm_wrt_co (erase_tm b1) (g_Var_f x)) (open_tm_wrt_co (erase_tm b2) (g_Var_f x))
      (open_tm_wrt_co (erase_tm B) (g_Var_f x))"
proof (intro allI impI)
  fix x assume fresh: "x |\<notin>| (L |\<union>| L')"
  then have x1: "x |\<notin>| L" and x2: "x |\<notin>| L'" by simp_all
  note IH = body[rule_format, OF x1, THEN conjunct2, rule_format]
  from IH[OF typed[rule_format, OF x2]] show
    "DefEq ([(x,Co (erase_constraint phi))] @ erase_context G) D
      (open_tm_wrt_co (erase_tm b1) (g_Var_f x)) (open_tm_wrt_co (erase_tm b2) (g_Var_f x))
      (open_tm_wrt_co (erase_tm B) (g_Var_f x))" by simp
qed

lemma erase_defeq_at_type:
  assumes typed: "AnnTyping G a A"
    and erased: "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
  shows "\<forall>T. AnnTyping G a T \<longrightarrow> DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm T)"
proof (intro allI impI)
  fix T assume "AnnTyping G a T"
  from ann_Typing_unique[OF typed this] erased
  show "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm T)" by simp
qed

definition erase_application_arguments where
  "erase_application_arguments G t T \<longleftrightarrow>
    (case t of
       a_App f rho a \<Rightarrow> (\<exists>A B. AnnTyping G f (a_Pi rho A B) \<and>
          AnnTyping G a A \<and> T = open_tm_wrt_tm B a \<and>
          Typing (erase_context G) (erase_tm a) (erase_tm A))
     | a_CApp f g \<Rightarrow> (\<exists>a b A B. AnnTyping G f (a_CPi (Eq a b A) B) \<and>
          T = open_tm_wrt_co B g \<and>
          DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm a) (erase_tm b) (erase_tm A))
     | _ \<Rightarrow> True)"

lemma erase_induction:
  "AnnPropWff G1 p \<Longrightarrow> PropWff (erase_context G1) (erase_constraint p)"
  "AnnTyping G2 a A \<Longrightarrow>
      Typing (erase_context G2) (erase_tm a) (erase_tm A) \<and> erase_application_arguments G2 a A"
  "AnnIso G3 D3 g3 p1 p2 \<Longrightarrow> Iso (erase_context G3) D3 (erase_constraint p1) (erase_constraint p2)"
  "AnnDefEq G4 D4 g4 a4 b4 \<Longrightarrow>
      \<forall>T. AnnTyping G4 a4 T \<longrightarrow> DefEq (erase_context G4) D4 (erase_tm a4) (erase_tm b4) (erase_tm T)"
  "AnnCtx G5 \<Longrightarrow> Ctx (erase_context G5)"
  "AnnSig S \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 g3 p1 p2 and G4 D4 g4 a4 b4 and G5 and S
      rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  have left: "Typing (erase_context G) (erase_tm a) (erase_tm A)" using An_Wff.IH(1) by simp
  have right: "Typing (erase_context G) (erase_tm b) (erase_tm A)" using An_Wff.IH(2) An_Wff.hyps(3) by simp
  show ?case using E_Wff[OF left right implicit_Typing_formation[OF left]] by simp
next
  case An_Star
  then show ?case by (simp add: E_Star erase_application_arguments_def)
next
  case (An_Var G x A)
  have binding: "binds x (Tm (erase_tm A)) (erase_context G)" using erase_binds[OF An_Var.hyps(2)] by simp
  show ?case using E_Var[OF An_Var.IH binding] by (simp add: erase_application_arguments_def)
next
  case (An_Pi L A G B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm (erase_tm A))] @ erase_context G) (open_tm_wrt_tm (erase_tm B) (a_Var_f x)) a_Star"
    using An_Pi.IH(1) by simp
  have domain: "Typing (erase_context G) (erase_tm A) a_Star" using An_Pi.IH(2) by simp
  show ?case using E_Pi[OF body domain]
    by (simp add: erase_application_arguments_def)
next
  case (An_Abs G A L a B rho)
  have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      Typing ([(x,Tm (erase_tm A))] @ erase_context G)
        (open_tm_wrt_tm (erase_tm a) (a_Var_f x)) (open_tm_wrt_tm (erase_tm B) (a_Var_f x))"
    using An_Abs.IH(2) by simp
  have rho: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (erase_tm a) (a_Var_f x))"
    using An_Abs.hyps(2) by simp
  have domain: "Typing (erase_context G) (erase_tm A) a_Star" using An_Abs.IH(1) by simp
  show ?case using E_Abs[OF body domain rho]
    by (simp add: erase_application_arguments_def)
next
  case (An_App G b rho A B a)
  have function_typed: "Typing (erase_context G) (erase_tm b) (a_Pi rho (erase_tm A) (erase_tm B))"
    using An_App.IH(1) by simp
  have argument: "Typing (erase_context G) (erase_tm a) (erase_tm A)" using An_App.IH(2) by simp
  have typed: "Typing (erase_context G) (erase_tm (a_App b rho a)) (erase_tm (open_tm_wrt_tm B a))"
    using function_typed argument by (cases rho) (auto intro: E_App E_IApp)
  have witnesses: "\<exists>U V. AnnTyping G b (a_Pi rho U V) \<and>
       AnnTyping G a U \<and> open_tm_wrt_tm B a = open_tm_wrt_tm V a \<and>
       Typing (erase_context G) (erase_tm a) (erase_tm U)"
    by (intro exI[of _ A] exI[of _ B]) (use An_App.hyps argument in simp)
  have args: "erase_application_arguments G (a_App b rho a) (open_tm_wrt_tm B a)"
    using witnesses by (simp add: erase_application_arguments_def)
  show ?case using typed args by simp
next
  case (An_Conv G a A g B)
  have eq: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm A) (erase_tm B) a_Star"
    using An_Conv.IH(2)[rule_format, OF ann_Typing_formation[OF An_Conv.hyps(1)]]
    by (simp only: erase_context_simps(3) erase_tm.simps(1))
  have kind: "Typing (erase_context G) (erase_tm B) a_Star" using An_Conv.IH(3) by simp
  show ?case using E_Conv[OF An_Conv.IH(1)[THEN conjunct1] eq kind]
    by (simp add: erase_application_arguments_def)
next
  case (An_CPi G phi L B)
  have body: "\<forall>c. c |\<notin>| L \<longrightarrow>
      Typing ([(c,Co (erase_constraint phi))] @ erase_context G) (open_tm_wrt_co (erase_tm B) (g_Var_f c)) a_Star"
    using An_CPi.IH(2) by simp
  show ?case using E_CPi[OF body An_CPi.IH(1)] by (simp add: erase_application_arguments_def)
next
  case (An_CAbs G phi L a B)
  have body: "\<forall>c. c |\<notin>| L \<longrightarrow>
      Typing ([(c,Co (erase_constraint phi))] @ erase_context G)
        (open_tm_wrt_co (erase_tm a) (g_Var_f c)) (open_tm_wrt_co (erase_tm B) (g_Var_f c))"
    using An_CAbs.IH(2) by simp
  show ?case using E_CAbs[OF body An_CAbs.IH(1)] by (simp add: erase_application_arguments_def)
next
  case (An_CApp G a1 a b A1 B g)
  have kind: "AnnTyping G (a_CPi (Eq a b A1) B) a_Star"
    by (rule ann_Typing_formation[OF An_CApp.hyps(1)])
  have wff: "AnnPropWff G (Eq a b A1)" using kind by (elim ann_CPi_formE) assumption
  have argument: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm a) (erase_tm b) (erase_tm A1)"
    using An_CApp.IH(2)[rule_format, OF ann_wff_left[OF wff]] by (simp only: erase_context_simps(3) not_False_eq_True)
  have function_typed: "Typing (erase_context G) (erase_tm a1) (a_CPi (Eq (erase_tm a) (erase_tm b) (erase_tm A1)) (erase_tm B))"
    using An_CApp.IH(1) by simp
  have typed: "Typing (erase_context G) (erase_tm (a_CApp a1 g)) (erase_tm (open_tm_wrt_co B g))"
    using E_CApp[OF function_typed argument] by simp
  have witnesses: "\<exists>u v U V. AnnTyping G a1 (a_CPi (Eq u v U) V) \<and>
       open_tm_wrt_co B g = open_tm_wrt_co V g \<and>
       DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm u) (erase_tm v) (erase_tm U)"
    by (intro exI[of _ a] exI[of _ b] exI[of _ A1] exI[of _ B])
      (use An_CApp.hyps(1) argument in simp)
  have args: "erase_application_arguments G (a_CApp a1 g) (open_tm_wrt_co B g)"
    using witnesses by (simp add: erase_application_arguments_def)
  show ?case using typed args by simp
next
  case (An_Fam G F a A)
  have binding: "binds F (Ax (erase_tm a) (erase_tm A)) toplevel"
    using erase_sig_binds[OF An_Fam.hyps(2)] by (simp add: toplevel_def)
  have kind: "Typing [] (erase_tm A) a_Star" using An_Fam.IH(2) by simp
  show ?case using E_Fam[OF An_Fam.IH(1) binding kind] by (simp add: erase_application_arguments_def)
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  note source = An_PropCong.hyps(3)
  have left: "DefEq (erase_context G) D (erase_tm A1) (erase_tm A2) (erase_tm A)"
    by (rule An_PropCong.IH(1)[rule_format, OF ann_wff_left[OF source]])
  obtain T where typed: "AnnTyping G B1 T" and eq: "erase_tm A = erase_tm T"
    using source by (rule ann_wff_right)
  have right: "DefEq (erase_context G) D (erase_tm B1) (erase_tm B2) (erase_tm A)"
    using An_PropCong.IH(2)[rule_format, OF typed] eq by simp
  show ?case using E_PropCong[OF left right] by simp
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  have typed: "AnnTyping G (a_CPi phi1 A2) a_Star"
    using ann_DefEq_products[OF An_CPiFst.hyps] by (simp add: ann_kind_if_product_def)
  have eq: "DefEq (erase_context G) D (a_CPi (erase_constraint phi1) (erase_tm A2))
       (a_CPi (erase_constraint phi2) (erase_tm B2)) a_Star"
    using An_CPiFst.IH[rule_format, OF typed] by simp
  show ?case by (rule E_CPiFst[OF eq])
next
  case An_IsoSym
  show ?case by (rule implicit_Iso_sym[OF An_IsoSym.IH])
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  have eq: "DefEq (erase_context G) D (erase_tm A) (erase_tm B) a_Star"
    using An_IsoConv.IH(1)[rule_format, OF ann_wff_type_formation[OF An_IsoConv.hyps(2)]] by simp
  have wff1: "PropWff (erase_context G) (Eq (erase_tm a1) (erase_tm a2) (erase_tm A))" using An_IsoConv.IH(2) by simp
  have wff2: "PropWff (erase_context G) (Eq (erase_tm a1) (erase_tm a2) (erase_tm B))"
    using An_IsoConv.IH(3) An_IsoConv.hyps(4,5) by simp
  show ?case using E_IsoConv[OF eq wff1 wff2] An_IsoConv.hyps(4,5) by simp
next
  case (An_Assn G c a b A D)
  have p: "AnnPropWff G (Eq a b A)" using ann_binding_formation[OF An_Assn.hyps(1,2)] by simp
  have binding: "binds c (Co (Eq (erase_tm a) (erase_tm b) (erase_tm A))) (erase_context G)"
    using erase_binds[OF An_Assn.hyps(2)] by simp
  have result: "DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)"
    by (rule E_Assn[OF An_Assn.IH binding An_Assn.hyps(3)])
  show ?case using result ann_Typing_unique[OF ann_wff_left[OF p]] by auto
next
  case (An_Refl G a A D)
  show ?case using E_Refl[OF An_Refl.IH[THEN conjunct1]] ann_Typing_unique[OF An_Refl.hyps] by auto
next
  case (An_EraseEq G a A b B g D)
  show ?case using E_Refl[OF An_EraseEq.IH(1)[THEN conjunct1]] ann_Typing_unique[OF An_EraseEq.hyps(1)]
    An_EraseEq.hyps(3) by auto
next
  case (An_Sym G b B a A g1 D g)
  have eq: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm B) (erase_tm A) a_Star"
    using An_Sym.IH(3)[rule_format, OF ann_Typing_formation[OF An_Sym.hyps(1)]] by (simp only: erase_context_simps(3) erase_tm.simps(1))
  have inner: "DefEq (erase_context G) D (erase_tm b) (erase_tm a) (erase_tm B)"
    by (rule An_Sym.IH(4)[rule_format, OF An_Sym.hyps(1)])
  show ?case using E_EqConv[OF E_Sym[OF inner] eq] ann_Typing_unique[OF An_Sym.hyps(2)] by auto
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  have eq: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm A) (erase_tm A1) a_Star"
    using An_Trans.IH(5)[rule_format, OF ann_Typing_formation[OF An_Trans.hyps(3)]] by (simp only: erase_context_simps(3) erase_tm.simps(1))
  have first: "DefEq (erase_context G) D (erase_tm a) (erase_tm a1) (erase_tm A)"
    by (rule An_Trans.IH(1)[rule_format, OF An_Trans.hyps(3)])
  have second: "DefEq (erase_context G) D (erase_tm a1) (erase_tm b) (erase_tm A1)"
    by (rule An_Trans.IH(2)[rule_format, OF An_Trans.hyps(4)])
  show ?case using E_Trans[OF first E_EqConv[OF second E_Sym[OF eq]]] ann_Typing_unique[OF An_Trans.hyps(3)] by auto
next
  case (An_Beta G a1 B0 a2 B1 D)
  have right: "Typing (erase_context G) (erase_tm a2) (erase_tm B0)" using An_Beta.IH(2) An_Beta.hyps(3) by simp
  show ?case using E_Beta[OF An_Beta.IH(1)[THEN conjunct1] right An_Beta.hyps(4)]
    ann_Typing_unique[OF An_Beta.hyps(1)] by auto
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  obtain L' where A1: "AnnTyping G A1 a_Star" and body:
    "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnTyping ([(x,Tm A1)] @ G) (open_tm_wrt_tm B1 (a_Var_f x)) a_Star"
    using An_PiCong.hyps(3) by (elim ann_Pi_formE; simp; blast 5)
  have argument: "DefEq (erase_context G) D (erase_tm A1) (erase_tm A2) a_Star"
    using An_PiCong.IH(1)[rule_format, OF A1] by simp
  have renamed: "erase_tm B3 = erase_tm B2" by (rule erase_transport_tm[OF An_PiCong.hyps(2)])
  have body': "\<forall>x. x |\<notin>| L' \<longrightarrow>
        AnnTyping ([(x,Tm A1)] @ G) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using body by simp
  have opened: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
    DefEq ([(x,Tm (erase_tm A1))] @ erase_context G) D
       (open_tm_wrt_tm (erase_tm B1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm B3) (a_Var_f x)) a_Star"
    using erase_eq_opened_tm[OF An_PiCong.IH(2) body'] renamed by simp
  have left: "Typing (erase_context G) (a_Pi rho (erase_tm A1) (erase_tm B1)) a_Star"
    using An_PiCong.IH(3) by simp
  have right: "Typing (erase_context G) (a_Pi rho (erase_tm A2) (erase_tm B3)) a_Star"
    using An_PiCong.IH(5) by simp
  have domain: "Typing (erase_context G) (erase_tm A1) a_Star" using left by (elim implicit_Pi_formE) assumption
  show ?case
    by (rule erase_defeq_at_type[OF An_PiCong.hyps(3)])
      (use E_PiCong[OF argument opened domain left right] in simp)
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix T assume typed: "AnnTyping G (a_Abs rho A1 b1) T"
    obtain L' V where T: "T = a_Pi rho A1 V" and body:
       "\<forall>x. x |\<notin>| L' \<longrightarrow>
        AnnTyping ([(x,Tm A1)] @ G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))"
      using typed by (elim ann_unique_An_AbsE; simp; blast 5)
    have renamed: "erase_tm b3 = erase_tm b2" by (rule erase_transport_tm[OF An_AbsCong.hyps(2)])
    have opened: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
      DefEq ([(x,Tm (erase_tm A1))] @ erase_context G) D
         (open_tm_wrt_tm (erase_tm b1) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b3) (a_Var_f x))
         (open_tm_wrt_tm (erase_tm V) (a_Var_f x))"
      using erase_eq_opened_tm[OF An_AbsCong.IH(2) body] renamed by simp
    have rho1: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (erase_tm b1) (a_Var_f x))"
      using ann_restrict_names[OF An_AbsCong.hyps(5), where M=L'] by simp
    have rho3: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm (erase_tm b3) (a_Var_f x))"
      using ann_restrict_names[OF An_AbsCong.hyps(6), where M=L'] by simp
    have dom: "Typing (erase_context G) (erase_tm A1) a_Star" using An_AbsCong.IH(3) by simp
    show "DefEq (erase_context G) D (erase_tm (a_Abs rho A1 b1)) (erase_tm (a_Abs rho A2 b3)) (erase_tm T)"
      using E_AbsCong[OF opened dom rho1 rho3] by (simp add: T)
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  obtain U V where f: "AnnTyping G a1 (a_Pi rho U V)" and a2: "AnnTyping G a2 U"
    and A: "A = open_tm_wrt_tm V a2" and typed: "Typing (erase_context G) (erase_tm a2) (erase_tm U)"
    using An_AppCong.IH(3) by (simp add: erase_application_arguments_def; blast 5)
  have left: "DefEq (erase_context G) D (erase_tm a1) (erase_tm b1) (a_Pi rho (erase_tm U) (erase_tm V))"
    using An_AppCong.IH(1)[rule_format, OF f] by simp
  have right: "DefEq (erase_context G) D (erase_tm a2) (erase_tm b2) (erase_tm U)"
    by (rule An_AppCong.IH(2)[rule_format, OF a2])
  have "DefEq (erase_context G) D (erase_tm (a_App a1 rho a2)) (erase_tm (a_App b1 rho b2)) (erase_tm A)"
    using left right typed by (cases rho) (auto simp: A intro: E_AppCong E_IAppCong)
  then show ?case using ann_Typing_unique[OF An_AppCong.hyps(3)] by auto
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  have typed: "AnnTyping G (a_Pi rho A1 B1) a_Star"
    using ann_DefEq_products[OF An_PiFst.hyps] by (simp add: ann_kind_if_product_def)
  have domain: "AnnTyping G A1 a_Star" using typed by (elim ann_Pi_formE) assumption
  have eq: "DefEq (erase_context G) D (a_Pi rho (erase_tm A1) (erase_tm B1)) (a_Pi rho (erase_tm A2) (erase_tm B2)) a_Star"
    using An_PiFst.IH[rule_format, OF typed] by simp
  show ?case by (rule erase_defeq_at_type[OF domain]) (use E_PiFst[OF eq] in simp)
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have typed: "AnnTyping G (a_Pi rho A1 B1) a_Star"
    using ann_DefEq_products[OF An_PiSnd.hyps(1)] by (simp add: ann_kind_if_product_def)
  have eq: "DefEq (erase_context G) D (a_Pi rho (erase_tm A1) (erase_tm B1)) (a_Pi rho (erase_tm A2) (erase_tm B2)) a_Star"
    using An_PiSnd.IH(1)[rule_format, OF typed] by simp
  have argument: "DefEq (erase_context G) D (erase_tm a1) (erase_tm a2) (erase_tm A1)"
    by (rule An_PiSnd.IH(2)[rule_format, OF An_PiSnd.hyps(3)])
  have kind: "AnnTyping G (open_tm_wrt_tm B1 a1) a_Star" by (rule ann_product_result_kind[OF typed An_PiSnd.hyps(3)])
  show ?case by (rule erase_defeq_at_type[OF kind]) (use E_PiSnd[OF eq argument] in simp)
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  obtain L' where body: "\<forall>x. x |\<notin>| L' \<longrightarrow>
    AnnTyping ([(x,Co phi1)] @ G) (open_tm_wrt_co B1 (g_Var_f x)) a_Star"
    using An_CPiCong.hyps(3) by (elim ann_CPi_formE; simp; blast 5)
  have body': "\<forall>x. x |\<notin>| L' \<longrightarrow>
        AnnTyping ([(x,Co phi1)] @ G) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    using body by simp
  have renamed: "erase_tm B3 = erase_tm B2" by (rule erase_transport_co[OF An_CPiCong.hyps(2)])
  have opened: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
    DefEq ([(x,Co (erase_constraint phi1))] @ erase_context G) D
       (open_tm_wrt_co (erase_tm B1) (g_Var_f x)) (open_tm_wrt_co (erase_tm B3) (g_Var_f x)) a_Star"
    using erase_eq_opened_co[OF An_CPiCong.IH(2) body'] renamed by simp
  have left: "Typing (erase_context G) (a_CPi (erase_constraint phi1) (erase_tm B1)) a_Star"
    using An_CPiCong.IH(3) by simp
  have right: "Typing (erase_context G) (a_CPi (erase_constraint phi2) (erase_tm B3)) a_Star"
    using An_CPiCong.IH(4) by simp
  have wff: "PropWff (erase_context G) (erase_constraint phi1)" using left by (elim implicit_CPi_formE) assumption
  show ?case
    by (rule erase_defeq_at_type[OF An_CPiCong.hyps(3)])
      (use E_CPiCong[OF An_CPiCong.IH(1) opened wff left right] in simp)
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  obtain L' where body: "\<forall>x. x |\<notin>| L' \<longrightarrow>
    AnnTyping ([(x,Co phi1)] @ G) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x))"
    using An_CAbsCong.hyps(3) by (elim ann_CAbs_formE; simp; blast 5)
  have renamed: "erase_tm a3 = erase_tm a2" by (rule erase_transport_co[OF An_CAbsCong.hyps(2)])
  have opened: "\<forall>x. x |\<notin>| (L |\<union>| L') \<longrightarrow>
    DefEq ([(x,Co (erase_constraint phi1))] @ erase_context G) D
       (open_tm_wrt_co (erase_tm a1) (g_Var_f x)) (open_tm_wrt_co (erase_tm a3) (g_Var_f x))
       (open_tm_wrt_co (erase_tm B1) (g_Var_f x))"
    using erase_eq_opened_co[OF An_CAbsCong.IH(2) body] renamed by simp
  have left: "Typing (erase_context G) (a_CPi (erase_constraint phi1) (erase_tm B1)) a_Star"
    using implicit_Typing_formation[OF An_CAbsCong.IH(3)[THEN conjunct1]] by simp
  have wff: "PropWff (erase_context G) (erase_constraint phi1)" using left by (elim implicit_CPi_formE) assumption
  show ?case by (rule erase_defeq_at_type[OF An_CAbsCong.hyps(3)]) (use E_CAbsCong[OF opened wff] in simp)
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  obtain u v U V where f: "AnnTyping G a1 (a_CPi (Eq u v U) V)"
    and A: "A = open_tm_wrt_co V g2"
    and arg: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm u) (erase_tm v) (erase_tm U)"
    using An_CAppCong.IH(4) by (simp add: erase_application_arguments_def; blast 5)
  have eq: "DefEq (erase_context G) D (erase_tm a1) (erase_tm b1)
      (a_CPi (Eq (erase_tm u) (erase_tm v) (erase_tm U)) (erase_tm V))"
    using An_CAppCong.IH(1)[rule_format, OF f] by simp
  show ?case by (rule erase_defeq_at_type[OF An_CAppCong.hyps(4)]) (use E_CAppCong[OF eq arg] A in simp)
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  have p1: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star" and p2: "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star"
    using ann_DefEq_products[OF An_CPiSnd.hyps(1)] by (simp_all add: ann_kind_if_product_def)
  have w1: "AnnPropWff G (Eq a a' A)" using p1 by (elim ann_CPi_formE) assumption
  have w2: "AnnPropWff G (Eq b b' B)" using p2 by (elim ann_CPi_formE) assumption
  have eq: "DefEq (erase_context G) D (a_CPi (Eq (erase_tm a) (erase_tm a') (erase_tm A)) (erase_tm B1))
      (a_CPi (Eq (erase_tm b) (erase_tm b') (erase_tm B)) (erase_tm B2)) a_Star"
    using An_CPiSnd.IH(1)[rule_format, OF p1] by simp
  have arg1: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm a) (erase_tm a') (erase_tm A)"
    using An_CPiSnd.IH(2)[rule_format, OF ann_wff_left[OF w1]] by (simp only: erase_context_simps(3) erase_tm.simps(1))
  have arg2: "DefEq (erase_context G) (ctx_dom (erase_context G)) (erase_tm b) (erase_tm b') (erase_tm B)"
    using An_CPiSnd.IH(3)[rule_format, OF ann_wff_left[OF w2]] by (simp only: erase_context_simps(3) erase_tm.simps(1))
  have kind: "AnnTyping G (open_tm_wrt_co B1 g2) a_Star" by (rule ann_co_product_result_kind[OF p1 An_CPiSnd.hyps(2)])
  show ?case by (rule erase_defeq_at_type[OF kind]) (use E_CPiSnd[OF eq arg1 arg2] in simp)
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  have wff: "AnnPropWff G (Eq a a' A) \<and> AnnPropWff G (Eq b b' B)"
    by (rule ann_Iso_wff[OF An_Cast.hyps(2)])
  have eq: "DefEq (erase_context G) D (erase_tm a) (erase_tm a') (erase_tm A)"
    by (rule An_Cast.IH(1)[rule_format, OF ann_wff_left[OF wff[THEN conjunct1]]])
  have iso: "Iso (erase_context G) D (Eq (erase_tm a) (erase_tm a') (erase_tm A)) (Eq (erase_tm b) (erase_tm b') (erase_tm B))"
    using An_Cast.IH(2) by simp
  show ?case using E_Cast[OF eq iso] ann_Typing_unique[OF ann_wff_left[OF wff[THEN conjunct2]]] by auto
next
  case (An_IsoSnd G D g a a' A b b' B)
  have iso: "Iso (erase_context G) D (Eq (erase_tm a) (erase_tm a') (erase_tm A)) (Eq (erase_tm b) (erase_tm b') (erase_tm B))"
    using An_IsoSnd.IH by simp
  have kind: "AnnTyping G A a_Star"
    by (rule ann_wff_type_formation[OF ann_Iso_wff[OF An_IsoSnd.hyps, THEN conjunct1]])
  show ?case by (rule erase_defeq_at_type[OF kind]) (use E_IsoSnd[OF iso] in simp)
next
  case An_Empty
  show ?case using E_Empty by simp
next
  case (An_ConsTm G A x)
  have fresh: "x |\<notin>| ctx_dom (erase_context G)" using An_ConsTm.hyps(3)
    by (simp only: erase_context_simps(3) not_False_eq_True)
  have kind: "Typing (erase_context G) (erase_tm A) a_Star" using An_ConsTm.IH(2) by simp
  show ?case using E_ConsTm[OF An_ConsTm.IH(1) kind fresh] by simp
next
  case (An_ConsCo G phi c)
  have fresh: "c |\<notin>| ctx_dom (erase_context G)" using An_ConsCo.hyps(3)
    by (simp only: erase_context_simps(3) not_False_eq_True)
  show ?case using E_ConsCo[OF An_ConsCo.IH fresh] by simp
next
  case An_Sig_Empty
  show ?case by simp
next
  case An_Sig_ConsAx
  show ?case by simp
qed

theorem erase_mutual:
 "(\<forall>G a A. AnnTyping G a A \<longrightarrow> Typing (erase_context G) (erase_tm a) (erase_tm A)) \<and>
  (\<forall>G phi. AnnPropWff G phi \<longrightarrow> PropWff (erase_context G) (erase_constraint phi)) \<and>
  (\<forall>G D g p1 p2. AnnIso G D g p1 p2 \<longrightarrow> Iso (erase_context G) D (erase_constraint p1) (erase_constraint p2)) \<and>
  (\<forall>G D g a b. AnnDefEq G D g a b \<longrightarrow>
     (\<forall>A. AnnTyping G a A \<longrightarrow> DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A))) \<and>
  (\<forall>G. AnnCtx G \<longrightarrow> Ctx (erase_context G) \<and>
     (\<forall>c t. binds c t G \<longrightarrow> binds c (erase_sort t) (erase_context G)))"
  by (fast intro: erase_induction(2)[THEN conjunct1] erase_induction(1,3,5)
      erase_induction(4)[rule_format] erase_binds)

lemma ann_constant_Pi_var:
  assumes ctx: "AnnCtx G" and dom: "AnnTyping G A a_Star"
    and var: "binds x (Tm a_Star) G"
  shows "AnnTyping G (a_Pi rho A (a_Var_f x)) a_Star"
proof (rule An_Pi[where L="ctx_dom G", OF _ dom], intro allI impI)
  fix y assume "y |\<notin>| ctx_dom G"
  then have "AnnCtx ((y, Tm A) # G)" using ctx dom by (auto intro: An_ConsTm[simplified])
  with var show "AnnTyping ([(y, Tm A)] @ G) (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) a_Star"
    by (auto intro: An_Var)
qed

lemma ann_FixTy:
  "AnnTyping [] FixTy a_Star"
proof (unfold FixTy_def, rule An_Pi[where L="{||}", OF _ An_Star[OF An_Empty]],
       intro allI impI)
  fix x :: nat
  let ?G = "[(x, Tm a_Star)]"
  let ?A = "a_Pi Rel (a_Var_f x) (a_Var_f x)"
  have G: "AnnCtx ?G"
  proof -
    have fresh: "x |\<notin>| ctx_dom ([] :: f_ctx)" by simp
    show ?thesis using An_ConsTm[OF An_Empty An_Star[OF An_Empty] fresh] by simp
  qed
  have var: "binds x (Tm a_Star) ?G" by simp
  have "AnnTyping ?G ?A a_Star"
    by (rule ann_constant_Pi_var[OF G An_Var[OF G var] var])
  then have "AnnTyping ?G (a_Pi Rel ?A (a_Var_f x)) a_Star"
    by (rule ann_constant_Pi_var[OF G _ var])
  then show "AnnTyping (?G @ [])
    (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))
      (a_Var_f x)) a_Star"
    by simp
qed

lemma annotation_var:
  assumes "AnnCtx G0" "binds x (Tm A) (erase_context G0)"
  obtains A0 where "erase_tm A0 = A" "AnnTyping G0 (a_Var_f x) A0"
proof -
  obtain u where binding: "binds x u G0" and erased: "erase_sort u = Tm A"
    using assms(2) by (rule erase_bindsE)
  obtain A0 where "u = Tm A0" and "erase_tm A0 = A"
    using erased by (cases u) auto
  then show thesis using binding assms(1)
    by (intro that[of A0]) (auto intro: An_Var)
qed

lemma annotation_fam:
  assumes "AnnCtx G0" "binds F (Ax a A) toplevel"
  shows "\<exists>a0 A0. erase_tm a0 = a_Fam F \<and> erase_tm A0 = A \<and> AnnTyping G0 a0 A0"
proof -
  from assms(2) have fam: "F = Fix" and ty: "A = erase_tm FixTy"
    by (simp_all add: toplevel_def erase_sig_def an_toplevel_def)
  have "AnnTyping G0 (a_Fam F) FixTy"
    using assms(1) ann_FixTy fam by (auto simp: an_toplevel_def intro!: An_Fam)
  with ty show ?thesis by (intro exI[of _ "a_Fam F"] exI[of _ FixTy]) simp
qed

lemma ann_equal_erased_types:
  assumes "AnnCtx G" "AnnTyping G A a_Star" "AnnTyping G B a_Star" "erase_tm A = erase_tm B"
  shows "AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B"
proof (rule An_EraseEq[OF assms(2-4)])
  from assms(1) have "AnnTyping G a_Star a_Star" by (rule An_Star)
  then show "AnnDefEq G (ctx_dom G) (g_Refl a_Star) a_Star a_Star" by (rule An_Refl)
qed

lemma ann_cast_erased_type:
  assumes "AnnCtx G" "AnnTyping G a A" "AnnTyping G A a_Star"
    "AnnTyping G B a_Star" "erase_tm A = erase_tm B"
  shows "AnnTyping G (a_Conv a (g_Refl2 A B (g_Refl a_Star))) B"
  by (rule An_Conv[OF assms(2) ann_equal_erased_types[OF assms(1,3-5)] assms(4)])

lemma ann_cast_equality_right:
  assumes equality: "AnnDefEq G D g a b"
    and left: "AnnTyping G a A"
    and right: "AnnTyping G b B"
    and left_kind: "AnnTyping G A a_Star"
    and right_kind: "AnnTyping G B a_Star"
    and cast: "AnnDefEq G (ctx_dom G) h B A"
  shows "AnnTyping G (a_Conv b h) A"
    and "AnnDefEq G D (g_Trans g (g_Refl2 b (a_Conv b h) h)) a (a_Conv b h)"
proof -
  show typed_cast: "AnnTyping G (a_Conv b h) A"
    by (rule An_Conv[OF right cast left_kind])
  have "AnnTyping G a_Star a_Star"
    by (rule An_Star[OF ann_contexts(2)[OF left]])
  then have kind_refl: "AnnDefEq G (ctx_dom G) (g_Refl a_Star) a_Star a_Star"
    by (rule An_Refl)
  have reverse: "AnnDefEq G (ctx_dom G) (g_Sym h) A B"
    by (rule An_Sym[OF right_kind left_kind kind_refl cast])
  have bridge: "AnnDefEq G D (g_Refl2 b (a_Conv b h) h) b (a_Conv b h)"
    by (rule An_EraseEq[OF right typed_cast _ cast]) simp
  show "AnnDefEq G D (g_Trans g (g_Refl2 b (a_Conv b h) h)) a (a_Conv b h)"
    by (rule An_Trans[OF equality bridge left right reverse])
qed

lemma annotation_tm_product:
  assumes ctx: "AnnCtx G" and domain: "AnnTyping G A0 a_Star" and erased_domain: "erase_tm A0 = A"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<exists>W.
      erase_tm W = open_tm_wrt_tm B (a_Var_f x) \<and> AnnTyping ([(x,Tm A0)] @ G) W a_Star)"
  shows "\<exists>a0. erase_tm a0 = a_Pi rho A B \<and> AnnTyping G a0 a_Star"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| free_names_tm False B)"
    using exists_fresh_nat[of "L |\<union>| ctx_dom G |\<union>| free_names_tm False B"] by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| ctx_dom G"
    and xB: "x |\<notin>| free_names_tm False B" by simp_all
  obtain W where erasure: "erase_tm W = open_tm_wrt_tm B (a_Var_f x)"
    and typed: "AnnTyping ([(x,Tm A0)] @ G) W a_Star"
    using body[rule_format, OF xL] by blast
  let ?B = "close_tm_rec False 0 x W"
  obtain L' where opened: "\<forall>y. y |\<notin>| L' \<longrightarrow>
    AnnTyping ([(y,Tm A0)] @ G) (open_tm_wrt_tm ?B (a_Var_f y)) a_Star"
    using close_annotated_tm_binder[OF ctx domain xG typed] by auto
  have result: "AnnTyping G (a_Pi rho A0 ?B) a_Star"
    by (rule An_Pi[OF opened domain])
  have erased_body: "erase_tm ?B = B" by (rule erase_close_opened_tm[OF xB erasure])
  show ?thesis
    using result erased_domain erased_body by (intro exI[of _ "a_Pi rho A0 ?B"]) simp
qed

lemma annotation_co_product:
  assumes ctx: "AnnCtx G" and domain: "AnnPropWff G p0" and erased_domain: "erase_constraint p0 = p"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<exists>W.
      erase_tm W = open_tm_wrt_co B (g_Var_f x) \<and> AnnTyping ([(x,Co p0)] @ G) W a_Star)"
  shows "\<exists>a0. erase_tm a0 = a_CPi p B \<and> AnnTyping G a0 a_Star"
proof -
  obtain x where fresh: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| free_names_tm True B)"
    using exists_fresh_nat[of "L |\<union>| ctx_dom G |\<union>| free_names_tm True B"] by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| ctx_dom G"
    and xB: "x |\<notin>| free_names_tm True B" by simp_all
  obtain W where erasure: "erase_tm W = open_tm_wrt_co B (g_Var_f x)"
    and typed: "AnnTyping ([(x,Co p0)] @ G) W a_Star"
    using body[rule_format, OF xL] by blast
  let ?B = "close_tm_rec True 0 x W"
  obtain L' where opened: "\<forall>y. y |\<notin>| L' \<longrightarrow>
    AnnTyping ([(y,Co p0)] @ G) (open_tm_wrt_co ?B (g_Var_f y)) a_Star"
    using close_annotated_co_binder[OF ctx domain xG typed] by auto
  have result: "AnnTyping G (a_CPi p0 ?B) a_Star"
    by (rule An_CPi[OF domain opened])
  have erased_body: "erase_tm ?B = B" by (rule erase_close_opened_co[OF xB erasure])
  show ?thesis
    using result erased_domain erased_body by (intro exI[of _ "a_CPi p0 ?B"]) simp
qed

lemma annotation_tm_abstraction:
  assumes ctx: "AnnCtx G" and domain: "AnnTyping G A0 a_Star" and erased_domain: "erase_tm A0 = A"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<exists>u T.
      erase_tm u = open_tm_wrt_tm a (a_Var_f x) \<and>
      erase_tm T = open_tm_wrt_tm B (a_Var_f x) \<and>
      AnnTyping ([(x,Tm A0)] @ G) u T)"
    and relevance: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
  shows "\<exists>a0 T0. erase_tm a0 = a_UAbs rho a \<and> erase_tm T0 = a_Pi rho A B \<and> AnnTyping G a0 T0"
proof -
  let ?fresh = "L |\<union>| ctx_dom G |\<union>| free_names_tm False a |\<union>| free_names_tm False B"
  obtain x where "x |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| ctx_dom G"
    and xa: "x |\<notin>| free_names_tm False a" and xB: "x |\<notin>| free_names_tm False B" by simp_all
  obtain u T where erased_u: "erase_tm u = open_tm_wrt_tm a (a_Var_f x)"
    and erased_T: "erase_tm T = open_tm_wrt_tm B (a_Var_f x)"
    and typed: "AnnTyping ([(x,Tm A0)] @ G) u T"
    using body[rule_format, OF xL] by blast
  let ?a = "close_tm_rec False 0 x u"
  let ?B = "close_tm_rec False 0 x T"
  have erase_a: "erase_tm ?a = a" by (rule erase_close_opened_tm[OF xa erased_u])
  have erase_B: "erase_tm ?B = B" by (rule erase_close_opened_tm[OF xB erased_T])
  obtain L' where opened: "\<forall>y. y |\<notin>| L' \<longrightarrow>
    AnnTyping ([(y,Tm A0)] @ G) (open_tm_wrt_tm ?a (a_Var_f y)) (open_tm_wrt_tm ?B (a_Var_f y))"
    using close_annotated_tm_binder[OF ctx domain xG typed] by blast
  have checked: "\<forall>y. y |\<notin>| (L' |\<union>| L) \<longrightarrow>
    RhoCheck rho y (erase_tm (open_tm_wrt_tm ?a (a_Var_f y)))"
    using relevance erase_a by auto
  have "AnnTyping G (a_Abs rho A0 ?a) (a_Pi rho A0 ?B)"
    by (rule An_Abs[OF domain ann_restrict_names[OF opened, where M=L] checked])
  with erased_domain erase_a erase_B show ?thesis
    by (intro exI[of _ "a_Abs rho A0 ?a"] exI[of _ "a_Pi rho A0 ?B"]) simp
qed

lemma annotation_co_abstraction:
  assumes ctx: "AnnCtx G" and domain: "AnnPropWff G p0" and erased_domain: "erase_constraint p0 = p"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> (\<exists>u T.
      erase_tm u = open_tm_wrt_co a (g_Var_f x) \<and>
      erase_tm T = open_tm_wrt_co B (g_Var_f x) \<and>
      AnnTyping ([(x,Co p0)] @ G) u T)"
  shows "\<exists>a0 T0. erase_tm a0 = a_UCAbs a \<and> erase_tm T0 = a_CPi p B \<and> AnnTyping G a0 T0"
proof -
  let ?fresh = "L |\<union>| ctx_dom G |\<union>| free_names_tm True a |\<union>| free_names_tm True B"
  obtain x where "x |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have xL: "x |\<notin>| L" and xG: "x |\<notin>| ctx_dom G"
    and xa: "x |\<notin>| free_names_tm True a" and xB: "x |\<notin>| free_names_tm True B" by simp_all
  obtain u T where erased_u: "erase_tm u = open_tm_wrt_co a (g_Var_f x)"
    and erased_T: "erase_tm T = open_tm_wrt_co B (g_Var_f x)"
    and typed: "AnnTyping ([(x,Co p0)] @ G) u T"
    using body[rule_format, OF xL] by blast
  let ?a = "close_tm_rec True 0 x u"
  let ?B = "close_tm_rec True 0 x T"
  have erase_a: "erase_tm ?a = a" by (rule erase_close_opened_co[OF xa erased_u])
  have erase_B: "erase_tm ?B = B" by (rule erase_close_opened_co[OF xB erased_T])
  obtain L' where opened: "\<forall>y. y |\<notin>| L' \<longrightarrow>
    AnnTyping ([(y,Co p0)] @ G) (open_tm_wrt_co ?a (g_Var_f y)) (open_tm_wrt_co ?B (g_Var_f y))"
    using close_annotated_co_binder[OF ctx domain xG typed] by blast
  have "AnnTyping G (a_CAbs p0 ?a) (a_CPi p0 ?B)" by (rule An_CAbs[OF domain opened])
  with erased_domain erase_a erase_B show ?thesis
    by (intro exI[of _ "a_CAbs p0 ?a"] exI[of _ "a_CPi p0 ?B"]) simp
qed


lemma erase_App_product_distinct [simp]:
  "erase_tm (a_App f rho a) \<noteq> a_Pi r A B"
  "erase_tm (a_App f rho a) \<noteq> a_CPi p B"
  by (cases rho; simp)+

lemma ann_strip_conversions:
  assumes "AnnTyping G t T"
  obtains u U where "AnnTyping G u U" "erase_tm u = erase_tm t" "\<forall>b g. u \<noteq> a_Conv b g"
proof -
  have "\<exists>u U. AnnTyping G u U \<and> erase_tm u = erase_tm t \<and> (\<forall>b g. u \<noteq> a_Conv b g)"
    using assms
  proof (induction t arbitrary: T rule: measure_induct_rule[of size])
    case (less t)
    show ?case
    proof (cases "\<exists>b g. t = a_Conv b g")
      case True
      then obtain b g where t: "t = a_Conv b g" by blast
      obtain B where b: "AnnTyping G b B" using less.prems unfolding t
        by (elim ann_unique_An_ConvE; blast)
      have "size b < size t" by (simp add: t)
      from less.IH[OF this b] show ?thesis by (simp add: t)
    next
      case False
      with less.prems show ?thesis by blast
    qed
  qed
  then show thesis using that by blast
qed

lemma ann_erased_piE:
  assumes "AnnTyping G t T" "erase_tm t = a_Pi rho A B"
  obtains A0 B0 where "AnnTyping G (a_Pi rho A0 B0) a_Star" "erase_tm A0 = A" "erase_tm B0 = B"
proof -
  obtain u U where kind: "AnnTyping G u U" and erased: "erase_tm u = a_Pi rho A B" and plain: "\<forall>b g. u \<noteq> a_Conv b g"
    using ann_strip_conversions[OF assms(1)] assms(2) by metis
  from kind show thesis
  proof cases
    case (An_Pi L A0 B0 r)
    have typed: "AnnTyping G (a_Pi r A0 B0) a_Star"
      using An_Pi by (intro Task.An_Pi[where L=L]) auto
    have e: "erase_tm A0 = A" "erase_tm B0 = B" using erased An_Pi by simp_all
    have "r = rho" using erased An_Pi by simp
    then have "AnnTyping G (a_Pi rho A0 B0) a_Star" using typed by simp
    then show thesis by (rule that[OF _ e])
  qed (use erased plain in auto)
qed

lemma ann_erased_cpiE:
  assumes "AnnTyping G t T" "erase_tm t = a_CPi p B"
  obtains p0 B0 where "AnnTyping G (a_CPi p0 B0) a_Star" "erase_constraint p0 = p" "erase_tm B0 = B"
proof -
  obtain u U where kind: "AnnTyping G u U" and erased: "erase_tm u = a_CPi p B" and plain: "\<forall>b g. u \<noteq> a_Conv b g"
    using ann_strip_conversions[OF assms(1)] assms(2) by metis
  from kind show thesis
  proof cases
    case (An_CPi phi L B0)
    have typed: "AnnTyping G (a_CPi phi B0) a_Star"
      using An_CPi by (intro Task.An_CPi[where L=L]) auto
    have e: "erase_constraint phi = p" "erase_tm B0 = B" using erased An_CPi by simp_all
    show thesis by (rule that[OF typed e])
  qed (use erased plain in auto)
qed

lemma annotation_kind:
  assumes "AnnTyping G t T" "erase_tm T = a_Star"
  obtains u where "erase_tm u = erase_tm t" "AnnTyping G u a_Star"
proof -
  have ctx: "AnnCtx G" by (rule ann_contexts(2)[OF assms(1)])
  have "AnnTyping G (a_Conv t (g_Refl2 T a_Star (g_Refl a_Star))) a_Star"
    by (rule ann_cast_erased_type[OF ctx assms(1) ann_Typing_formation[OF assms(1)] An_Star[OF ctx]]) (simp add: assms(2))
  then show thesis by (rule that[rotated]) simp
qed

lemma ann_change_equality:
  assumes eq: "AnnDefEq G D g a b" and a: "AnnTyping G a A" and b: "AnnTyping G b B"
    and a': "AnnTyping G a' A'" and b': "AnnTyping G b' B'"
    and er_a: "erase_tm a' = erase_tm a" and er_b: "erase_tm b = erase_tm b'"
    and ty_a: "erase_tm A' = erase_tm A" and ty_b: "erase_tm B = erase_tm B'"
    and mid: "AnnDefEq G (ctx_dom G) h A B"
  obtains g' where "AnnDefEq G D g' a' b'"
proof -
  have ctx: "AnnCtx G" by (rule ann_contexts(2)[OF a])
  note kinds = ann_Typing_formation[OF a] ann_Typing_formation[OF b]
    ann_Typing_formation[OF a'] ann_Typing_formation[OF b']
  note left = ann_equal_erased_types[OF ctx kinds(3,1) ty_a]
  note right = ann_equal_erased_types[OF ctx kinds(2,4) ty_b]
  note e1 = An_EraseEq[OF a' a er_a left]
  note e2 = An_EraseEq[OF b b' er_b right]
  note e12 = An_Trans[OF e1 eq a' a left]
  note across = An_Trans[OF left mid kinds(3,1) An_Refl[OF An_Star[OF ctx]]]
  show thesis by (rule that[OF An_Trans[OF e12 e2 a' b across]])
qed

lemma ann_change_same_type_equality:
  assumes "AnnDefEq G D g a b" "AnnTyping G a A" "AnnTyping G b A"
    "AnnTyping G a' A'" "AnnTyping G b' B'"
    "erase_tm a' = erase_tm a" "erase_tm b = erase_tm b'"
    "erase_tm A' = erase_tm A" "erase_tm A = erase_tm B'"
  obtains g' where "AnnDefEq G D g' a' b'"
  by (rule ann_change_equality[OF assms An_Refl[OF ann_Typing_formation[OF assms(2)]]]) (rule that)

lemma ann_align_equality:
  assumes "AnnDefEq G D g a b" "AnnTyping G a A" "AnnTyping G b B" "erase_tm A = erase_tm B"
  obtains b' g' where "erase_tm b' = erase_tm b" "AnnDefEq G D g' a b'" "AnnTyping G b' A"
proof -
  have ctx: "AnnCtx G" by (rule ann_contexts(2)[OF assms(2)])
  note kinds = ann_Typing_formation[OF assms(2)] ann_Typing_formation[OF assms(3)]
  note cast = ann_equal_erased_types[OF ctx kinds(2,1) assms(4)[symmetric]]
  note result = ann_cast_equality_right[OF assms(1-3) kinds cast]
  show thesis by (rule that[OF _ result(2,1)]) simp
qed

lemma ann_eq_at_star:
  assumes "AnnDefEq G D g a b" "AnnTyping G a T" "AnnTyping G b T" "erase_tm T = a_Star"
  obtains a' b' g' where "erase_tm a' = erase_tm a" "erase_tm b' = erase_tm b"
    "AnnTyping G a' a_Star" "AnnTyping G b' a_Star" "AnnDefEq G D g' a' b'"
proof -
  obtain a' b' where a: "AnnTyping G a' a_Star" "erase_tm a' = erase_tm a"
    and b: "AnnTyping G b' a_Star" "erase_tm b' = erase_tm b"
    using annotation_kind[OF assms(2,4)] annotation_kind[OF assms(3,4)] by metis
  have same: "erase_tm a_Star = erase_tm T" using assms(4) by simp
  show thesis
    by (rule ann_change_same_type_equality[OF assms(1-3) a(1) b(1) a(2) b(2)[symmetric] same same[symmetric]])
      (rule that[OF a(2) b(2) a(1) b(1)])
qed

lemma ann_cast_to_type:
  assumes "AnnTyping G a A" "AnnTyping G B a_Star" "erase_tm A = erase_tm B"
  obtains a' where "erase_tm a' = erase_tm a" "AnnTyping G a' B"
proof -
  note ctx = ann_contexts(2)[OF assms(1)]
  note typed = ann_cast_erased_type[OF ctx assms(1) ann_Typing_formation[OF assms(1)] assms(2,3)]
  show thesis by (rule that[rotated, OF typed]) simp
qed

lemma ann_sym_same_type:
  assumes "AnnDefEq G D g a b" "AnnTyping G a A" "AnnTyping G b A"
  shows "AnnDefEq G D (g_Sym g) b a"
  by (rule An_Sym[OF assms(2,3) An_Refl[OF ann_Typing_formation[OF assms(2)]] assms(1)])

lemma ann_trans_same_type:
  assumes "AnnDefEq G D g a b" "AnnDefEq G D h b c" "AnnTyping G a A" "AnnTyping G b A"
  shows "AnnDefEq G D (g_Trans g h) a c"
  by (rule An_Trans[OF assms An_Refl[OF ann_Typing_formation[OF assms(3)]]])

lemma ann_reverse_type_equality:
  assumes "AnnDefEq G D g A B" "AnnTyping G A a_Star" "AnnTyping G B a_Star"
  shows "AnnDefEq G D (g_Sym g) B A"
  by (rule ann_sym_same_type[OF assms])

lemma ann_convert_equality:
  assumes eq: "AnnDefEq G D g a b" and typed: "AnnTyping G a A" "AnnTyping G b A"
    and witness: "AnnDefEq G (ctx_dom G) h A B" and B: "AnnTyping G B a_Star"
  obtains a' b' g' where "erase_tm a' = erase_tm a" "erase_tm b' = erase_tm b"
    "AnnTyping G a' B" "AnnTyping G b' B" "AnnDefEq G D g' a' b'"
proof -
  let ?a = "a_Conv a h"
  let ?b = "a_Conv b h"
  note A = ann_Typing_formation[OF typed(1)]
  note left_typing = An_Conv[OF typed(1) witness B]
  note right_typing = An_Conv[OF typed(2) witness B]
  note reverse = ann_reverse_type_equality[OF witness A B]
  have left: "AnnDefEq G D (g_Refl2 ?a a (g_Sym h)) ?a a"
    by (rule An_EraseEq[OF left_typing typed(1) _ reverse]) simp
  have right: "AnnDefEq G D (g_Refl2 b ?b h) b ?b"
    by (rule An_EraseEq[OF typed(2) right_typing _ witness]) simp
  note result = An_Trans[OF An_Trans[OF left eq left_typing typed(1) reverse] right left_typing typed(2) reverse]
  show thesis by (rule that[OF _ _ left_typing right_typing result]) simp_all
qed

lemma ann_change_equality_type:
  assumes eq: "AnnDefEq G D g a b" and typed: "AnnTyping G a A" "AnnTyping G b A"
    and B: "AnnTyping G B a_Star" and erasure: "erase_tm A = erase_tm B"
  obtains a' b' g' where "erase_tm a' = erase_tm a" "erase_tm b' = erase_tm b"
    "AnnTyping G a' B" "AnnTyping G b' B" "AnnDefEq G D g' a' b'"
  by (rule ann_convert_equality[OF eq typed
        ann_equal_erased_types[OF ann_contexts(2)[OF typed(1)] ann_Typing_formation[OF typed(1)] B erasure]
        B]) (rule that)

lemma ann_eq_piE:
  assumes eq: "AnnDefEq G D g a b" and typed: "AnnTyping G a T" "AnnTyping G b T"
    and erasures: "erase_tm a = a_Pi rho A1 B1" "erase_tm b = a_Pi rho A2 B2" "erase_tm T = a_Star"
  obtains g' U1 V1 U2 V2 where
    "AnnDefEq G D g' (a_Pi rho U1 V1) (a_Pi rho U2 V2)"
    "AnnTyping G (a_Pi rho U1 V1) a_Star" "AnnTyping G (a_Pi rho U2 V2) a_Star"
    "erase_tm U1 = A1" "erase_tm V1 = B1" "erase_tm U2 = A2" "erase_tm V2 = B2"
proof -
  obtain U1 V1 where left: "AnnTyping G (a_Pi rho U1 V1) a_Star"
    and e1: "erase_tm U1 = A1" "erase_tm V1 = B1"
    using ann_erased_piE[OF typed(1) erasures(1)] by blast
  obtain U2 V2 where right: "AnnTyping G (a_Pi rho U2 V2) a_Star"
    and e2: "erase_tm U2 = A2" "erase_tm V2 = B2"
    using ann_erased_piE[OF typed(2) erasures(2)] by blast
  have align: "erase_tm (a_Pi rho U1 V1) = erase_tm a" "erase_tm b = erase_tm (a_Pi rho U2 V2)"
    "erase_tm a_Star = erase_tm T"
    using erasures e1 e2 by simp_all
  show thesis
    by (rule ann_change_same_type_equality[OF eq typed left right align align(3)[symmetric]])
       (rule that[OF _ left right e1 e2])
qed

lemma ann_eq_cpiE:
  assumes eq: "AnnDefEq G D g a b" and typed: "AnnTyping G a T" "AnnTyping G b T"
    and erasures: "erase_tm a = a_CPi p1 B1" "erase_tm b = a_CPi p2 B2" "erase_tm T = a_Star"
  obtains g' q1 V1 q2 V2 where
    "AnnDefEq G D g' (a_CPi q1 V1) (a_CPi q2 V2)"
    "AnnTyping G (a_CPi q1 V1) a_Star" "AnnTyping G (a_CPi q2 V2) a_Star"
    "erase_constraint q1 = p1" "erase_tm V1 = B1" "erase_constraint q2 = p2" "erase_tm V2 = B2"
proof -
  obtain q1 V1 where left: "AnnTyping G (a_CPi q1 V1) a_Star"
    and e1: "erase_constraint q1 = p1" "erase_tm V1 = B1"
    using ann_erased_cpiE[OF typed(1) erasures(1)] by blast
  obtain q2 V2 where right: "AnnTyping G (a_CPi q2 V2) a_Star"
    and e2: "erase_constraint q2 = p2" "erase_tm V2 = B2"
    using ann_erased_cpiE[OF typed(2) erasures(2)] by blast
  have align: "erase_tm (a_CPi q1 V1) = erase_tm a" "erase_tm b = erase_tm (a_CPi q2 V2)"
    "erase_tm a_Star = erase_tm T"
    using erasures e1 e2 by simp_all
  show thesis
    by (rule ann_change_same_type_equality[OF eq typed left right align align(3)[symmetric]])
       (rule that[OF _ left right e1 e2])
qed

lemma ann_eq_of_constraint:
  assumes eq: "AnnDefEq G D g a b" and typed: "AnnTyping G a T" "AnnTyping G b T"
    and constraint: "AnnPropWff G (Eq u v U)"
    and erasures: "erase_tm u = erase_tm a" "erase_tm b = erase_tm v" "erase_tm U = erase_tm T"
  obtains h where "AnnDefEq G D h u v"
proof -
  obtain V where v: "AnnTyping G v V" and same: "erase_tm U = erase_tm V"
    using constraint by (rule ann_wff_right)
  show thesis
    by (rule ann_change_same_type_equality[OF eq typed ann_wff_left[OF constraint] v erasures])
       (use erasures(3) same in \<open>auto intro: that\<close>)
qed

lemma annotation_application:
  assumes f: "AnnTyping G f T" and a: "AnnTyping G a U"
    and erasures: "erase_tm T = a_Pi rho A B" "erase_tm U = A"
  obtains f' a' T' where "erase_tm f' = erase_tm f" "erase_tm a' = erase_tm a"
    "erase_tm T' = open_tm_wrt_tm B (erase_tm a)"
    "AnnTyping G (a_App f' rho a') T'"
proof -
  obtain A0 B0 where p: "AnnTyping G (a_Pi rho A0 B0) a_Star"
    and e: "erase_tm A0 = A" "erase_tm B0 = B"
    using ann_erased_piE[OF ann_Typing_formation[OF f] erasures(1)] by blast
  have A0: "AnnTyping G A0 a_Star" using p by (elim ann_Pi_formE) assumption
  have match: "erase_tm T = erase_tm (a_Pi rho A0 B0)" "erase_tm U = erase_tm A0"
    using erasures e by simp_all
  obtain f' a' where terms: "AnnTyping G f' (a_Pi rho A0 B0)" "AnnTyping G a' A0"
    "erase_tm f' = erase_tm f" "erase_tm a' = erase_tm a"
    using ann_cast_to_type[OF f p match(1)] ann_cast_to_type[OF a A0 match(2)] by metis
  show thesis by (rule that[OF terms(3,4) _ An_App[OF terms(1,2)]]) (simp add: terms(4) e)
qed

lemma annotation_co_application:
  assumes f: "AnnTyping G f T" and ty: "erase_tm T = a_CPi (Eq a b A) B"
    and eq: "AnnDefEq G (ctx_dom G) g u v" and typed: "AnnTyping G u U" "AnnTyping G v U"
    and e: "erase_tm u = a" "erase_tm v = b" "erase_tm U = A"
  obtains f' h V where "erase_tm f' = erase_tm f" "erase_tm V = open_tm_wrt_co B g_Triv"
    "AnnTyping G (a_CApp f' h) V"
proof -
  obtain q B0 where p: "AnnTyping G (a_CPi q B0) a_Star"
    and erased: "erase_constraint q = Eq a b A" "erase_tm B0 = B"
    using ann_erased_cpiE[OF ann_Typing_formation[OF f] ty] by blast
  obtain u' v' U' where q: "q = Eq u' v' U'" by (cases q) blast
  have wff: "AnnPropWff G (Eq u' v' U')" using p unfolding q by (elim ann_CPi_formE) assumption
  have match: "erase_tm u' = erase_tm u" "erase_tm v = erase_tm v'" "erase_tm U' = erase_tm U"
    "erase_tm T = erase_tm (a_CPi q B0)"
    using e erased q ty by simp_all
  obtain h where h: "AnnDefEq G (ctx_dom G) h u' v'"
    using ann_eq_of_constraint[OF eq typed wff match(1-3)] by blast
  obtain f' where f': "AnnTyping G f' (a_CPi q B0)" "erase_tm f' = erase_tm f"
    using ann_cast_to_type[OF f p match(4)] by blast
  have v: "AnnTyping G (a_CApp f' h) (open_tm_wrt_co B0 h)"
    by (rule An_CApp[OF f'(1)[unfolded q] h])
  show thesis using erased(2)[symmetric] by (intro that[OF f'(2) _ v]) simp
qed

lemma scope_closed_co_excludes:
  assumes scope: "co_scoped ([(x,t)] @ G) g" and fresh: "x |\<notin>| ctx_dom G"
  shows "x |\<notin>| free_names_co flag (close_co_rec (sort_is_co t) k x g)"
proof (cases "flag = sort_is_co t")
  case True
  then show ?thesis by simp
next
  case False
  then have flag: "flag = (\<not> sort_is_co t)" by auto
  have "x |\<notin>| sorted_dom flag ([(x,t)] @ G)"
    using fresh False sorted_dom_in_ctx[of flag G] by (auto simp: fsubset_iff)
  then have "x |\<notin>| free_names_co flag g"
    using scope[THEN spec, of flag] by (auto simp: fsubset_iff)
  then show ?thesis by (simp only: flag free_names_close_co_other; simp)
qed

lemma rename_co_swap_absent:
  assumes "\<forall>flag. x |\<notin>| free_names_co flag g" "\<forall>flag. y |\<notin>| free_names_co flag g"
  shows "rename_co (swap_names x y) g = g"
  by (rule rename_fixed_co) (use assms in \<open>auto simp: swap_names_def\<close>)

lemma swap_names_fset:
  assumes "x |\<notin>| D" "y |\<notin>| D"
  shows "swap_names x y |`| D = D"
  using assms by (auto simp: fset_eq_iff swap_names_def)

lemma close_annotated_tm_equality:
  assumes ctx: "AnnCtx G" and domain: "AnnTyping G A a_Star"
    and fresh: "x |\<notin>| ctx_dom G" "x |\<notin>| D"
    and eq: "AnnDefEq ([(x,Tm A)] @ G) D g a b"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow>
    AnnDefEq ([(y,Tm A)] @ G) D (open_co_wrt_tm (close_co_rec False 0 x g) (a_Var_f y))
      (open_tm_wrt_tm (close_tm_rec False 0 x a) (a_Var_f y))
      (open_tm_wrt_tm (close_tm_rec False 0 x b) (a_Var_f y))"
proof -
  let ?g = "close_co_rec False 0 x g"
  let ?a = "close_tm_rec False 0 x a"
  let ?b = "close_tm_rec False 0 x b"
  let ?L = "ctx_dom G |\<union>| D |\<union>| free_names_tm False ?a |\<union>| free_names_tm True ?a
      |\<union>| free_names_tm False ?b |\<union>| free_names_tm True ?b
      |\<union>| free_names_co False ?g |\<union>| free_names_co True ?g"
  note scope = ann_scope(4)[OF eq]
  have xg: "\<forall>flag. x |\<notin>| free_names_co flag ?g"
    using scope_closed_co_excludes[OF scope[THEN conjunct1] fresh(1), where k=0] by simp
  have xa: "\<forall>flag. x |\<notin>| free_names_tm flag ?a"
    using scope_closed_tm_excludes[OF scope[THEN conjunct2, THEN conjunct1] fresh(1), where k=0] by simp
  have xb: "\<forall>flag. x |\<notin>| free_names_tm flag ?b"
    using scope_closed_tm_excludes[OF scope[THEN conjunct2, THEN conjunct2] fresh(1), where k=0] by simp
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    then have yfresh: "y |\<notin>| ctx_dom G" "y |\<notin>| D" by simp_all
    have yg: "\<forall>flag. y |\<notin>| free_names_co flag ?g"
      using outside by (intro allI, case_tac flag) simp_all
    have ya: "\<forall>flag. y |\<notin>| free_names_tm flag ?a"
      using outside by (intro allI, case_tac flag) simp_all
    have yb: "\<forall>flag. y |\<notin>| free_names_tm flag ?b"
      using outside by (intro allI, case_tac flag) simp_all
    let ?swap = "swap_names x y"
    have inj: "inj ?swap" and surj: "surj ?swap" using swap_names_bij[of x y] by (simp_all add: bij_def)
    note fix_ctx = rename_AnnCtx_swap[OF ctx fresh(1) yfresh(1)]
    note fix_domain = rename_scoped_tm_swap[OF ann_scope(2)[OF domain, THEN conjunct1] fresh(1) yfresh(1)]
    note fix_D = swap_names_fset[OF fresh(2) yfresh(2)]
    note fix_terms = rename_co_swap_absent[OF xg yg] rename_tm_swap_absent[OF xa ya] rename_tm_swap_absent[OF xb yb]
    have opened: "AnnDefEq ([(x,Tm A)] @ G) D (open_co_wrt_tm ?g (a_Var_f x))
        (open_tm_wrt_tm ?a (a_Var_f x)) (open_tm_wrt_tm ?b (a_Var_f x))" using eq by simp
    from rename_AnnDefEq[OF inj surj opened] show
      "AnnDefEq ([(y,Tm A)] @ G) D (open_co_wrt_tm ?g (a_Var_f y))
        (open_tm_wrt_tm ?a (a_Var_f y)) (open_tm_wrt_tm ?b (a_Var_f y))"
      by (simp add: fix_ctx fix_domain fix_D fix_terms swap_names_def del: open_tm_close_tm open_tm_close_co)
  qed
qed

lemma close_annotated_co_equality:
  assumes ctx: "AnnCtx G" and domain: "AnnPropWff G p"
    and fresh: "x |\<notin>| ctx_dom G" "x |\<notin>| D"
    and eq: "AnnDefEq ([(x,Co p)] @ G) D g a b"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow>
    AnnDefEq ([(y,Co p)] @ G) D (open_co_wrt_co (close_co_rec True 0 x g) (g_Var_f y))
      (open_tm_wrt_co (close_tm_rec True 0 x a) (g_Var_f y))
      (open_tm_wrt_co (close_tm_rec True 0 x b) (g_Var_f y))"
proof -
  let ?g = "close_co_rec True 0 x g"
  let ?a = "close_tm_rec True 0 x a"
  let ?b = "close_tm_rec True 0 x b"
  let ?L = "ctx_dom G |\<union>| D |\<union>| free_names_tm False ?a |\<union>| free_names_tm True ?a
      |\<union>| free_names_tm False ?b |\<union>| free_names_tm True ?b
      |\<union>| free_names_co False ?g |\<union>| free_names_co True ?g"
  note scope = ann_scope(4)[OF eq]
  have xg: "\<forall>flag. x |\<notin>| free_names_co flag ?g"
    using scope_closed_co_excludes[OF scope[THEN conjunct1] fresh(1), where k=0] by simp
  have xa: "\<forall>flag. x |\<notin>| free_names_tm flag ?a"
    using scope_closed_tm_excludes[OF scope[THEN conjunct2, THEN conjunct1] fresh(1), where k=0] by simp
  have xb: "\<forall>flag. x |\<notin>| free_names_tm flag ?b"
    using scope_closed_tm_excludes[OF scope[THEN conjunct2, THEN conjunct2] fresh(1), where k=0] by simp
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    then have yfresh: "y |\<notin>| ctx_dom G" "y |\<notin>| D" by simp_all
    have yg: "\<forall>flag. y |\<notin>| free_names_co flag ?g"
      using outside by (intro allI, case_tac flag) simp_all
    have ya: "\<forall>flag. y |\<notin>| free_names_tm flag ?a"
      using outside by (intro allI, case_tac flag) simp_all
    have yb: "\<forall>flag. y |\<notin>| free_names_tm flag ?b"
      using outside by (intro allI, case_tac flag) simp_all
    let ?swap = "swap_names x y"
    have inj: "inj ?swap" and surj: "surj ?swap" using swap_names_bij[of x y] by (simp_all add: bij_def)
    note fix_ctx = rename_AnnCtx_swap[OF ctx fresh(1) yfresh(1)]
    note fix_domain = rename_scoped_prop_swap[OF ann_scope(1)[OF domain] fresh(1) yfresh(1)]
    note fix_D = swap_names_fset[OF fresh(2) yfresh(2)]
    note fix_terms = rename_co_swap_absent[OF xg yg] rename_tm_swap_absent[OF xa ya] rename_tm_swap_absent[OF xb yb]
    have opened: "AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co ?g (g_Var_f x))
        (open_tm_wrt_co ?a (g_Var_f x)) (open_tm_wrt_co ?b (g_Var_f x))" using eq by simp
    from rename_AnnDefEq[OF inj surj opened] show
      "AnnDefEq ([(y,Co p)] @ G) D (open_co_wrt_co ?g (g_Var_f y))
        (open_tm_wrt_co ?a (g_Var_f y)) (open_tm_wrt_co ?b (g_Var_f y))"
      by (simp add: fix_ctx fix_domain fix_D fix_terms swap_names_def del: open_co_close_tm open_co_close_co)
  qed
qed

abbreviation typing_annotation where
  "typing_annotation H a A \<equiv>
    (\<exists>a0 A0. erase_tm a0 = a \<and> erase_tm A0 = A \<and> AnnTyping H a0 A0)"

abbreviation equality_annotation where
  "equality_annotation H D a b A \<equiv>
    (\<exists>g a0 b0 A0. erase_tm a0 = a \<and> erase_tm b0 = b \<and> erase_tm A0 = A \<and>
      AnnDefEq H D g a0 b0 \<and> AnnTyping H a0 A0 \<and> AnnTyping H b0 A0)"

abbreviation proposition_annotation where
  "proposition_annotation H phi \<equiv> (\<exists>phi0. erase_constraint phi0 = phi \<and> AnnPropWff H phi0)"

abbreviation isomorphism_annotation where
  "isomorphism_annotation H D p q \<equiv>
    (\<exists>g p0 q0. erase_constraint p0 = p \<and> erase_constraint q0 = q \<and> AnnIso H D g p0 q0)"

lemma typing_annotationI:
  "erase_tm a0 = a \<Longrightarrow> erase_tm A0 = A \<Longrightarrow> AnnTyping H a0 A0 \<Longrightarrow> typing_annotation H a A"
  by blast

lemma equality_annotationI:
  "erase_tm a0 = a \<Longrightarrow> erase_tm b0 = b \<Longrightarrow> erase_tm A0 = A \<Longrightarrow>
    AnnDefEq H D g a0 b0 \<Longrightarrow> AnnTyping H a0 A0 \<Longrightarrow> AnnTyping H b0 A0 \<Longrightarrow>
    equality_annotation H D a b A"
  by blast

lemma isomorphism_annotationI:
  "erase_constraint p0 = p \<Longrightarrow> erase_constraint q0 = q \<Longrightarrow>
    AnnIso H D g p0 q0 \<Longrightarrow> isomorphism_annotation H D p q"
  by blast

lemma annotation_of_kindE:
  assumes "typing_annotation H a a_Star"
  obtains a0 where "erase_tm a0 = a" "AnnTyping H a0 a_Star"
  using assms annotation_kind by metis

lemma annotation_of_equality_at_starE:
  assumes "equality_annotation H D a b a_Star"
  obtains a0 b0 g where "erase_tm a0 = a" "erase_tm b0 = b"
    "AnnTyping H a0 a_Star" "AnnTyping H b0 a_Star" "AnnDefEq H D g a0 b0"
  using assms ann_eq_at_star by metis

lemma annotation_of_pi_equalityE:
  assumes "equality_annotation H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
  obtains g U1 V1 U2 V2 where "AnnDefEq H D g (a_Pi rho U1 V1) (a_Pi rho U2 V2)"
    "AnnTyping H (a_Pi rho U1 V1) a_Star" "AnnTyping H (a_Pi rho U2 V2) a_Star"
    "erase_tm U1 = A1" "erase_tm V1 = B1" "erase_tm U2 = A2" "erase_tm V2 = B2"
  using assms ann_eq_piE by metis

lemma annotation_of_cpi_equalityE:
  assumes "equality_annotation H D (a_CPi p1 B1) (a_CPi p2 B2) a_Star"
  obtains g q1 q2 V1 V2 where "AnnDefEq H D g (a_CPi q1 V1) (a_CPi q2 V2)"
    "AnnTyping H (a_CPi q1 V1) a_Star" "AnnTyping H (a_CPi q2 V2) a_Star"
    "erase_constraint q1 = p1" "erase_constraint q2 = p2" "erase_tm V1 = B1" "erase_tm V2 = B2"
  using assms ann_eq_cpiE by metis

lemma annotation_wff:
  assumes "typing_annotation H a A" "typing_annotation H b A"
  shows "proposition_annotation H (Eq a b A)"
proof -
  obtain a0 A0 b0 B0 where e: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A0 = A" "erase_tm B0 = A"
    and typed: "AnnTyping H a0 A0" "AnnTyping H b0 B0" using assms by blast
  have "AnnPropWff H (Eq a0 b0 A0)" by (rule An_Wff[OF typed]) (simp add: e)
  then show ?thesis using e by (intro exI[of _ "Eq a0 b0 A0"]) simp
qed

lemma annotation_star:
  "AnnCtx H \<Longrightarrow> typing_annotation H a_Star a_Star"
  by (rule typing_annotationI[OF _ _ An_Star]) simp_all

lemma annotation_variable:
  assumes "AnnCtx H" "binds x (Tm A) (erase_context H)"
  shows "typing_annotation H (a_Var_f x) A"
  by (rule annotation_var[OF assms]) (rule typing_annotationI; simp)

lemma annotation_applications:
  assumes "typing_annotation H f (a_Pi rho A B)" "typing_annotation H a A"
  shows "typing_annotation H (a_App f rho (if rho = Rel then a else a_Bullet)) (open_tm_wrt_tm B a)"
proof -
  obtain f0 T a0 U where er: "erase_tm f0 = f" "erase_tm T = a_Pi rho A B" "erase_tm a0 = a" "erase_tm U = A"
    and typed: "AnnTyping H f0 T" "AnnTyping H a0 U" using assms by blast
  obtain f' a' V where e: "erase_tm f' = erase_tm f0" "erase_tm a' = erase_tm a0"
    "erase_tm V = open_tm_wrt_tm B (erase_tm a0)"
    and typed': "AnnTyping H (a_App f' rho a') V"
    using annotation_application[OF typed er(2,4)] by blast
  show ?thesis by (rule typing_annotationI[OF _ _ typed']) (cases rho; simp add: e er)+
qed

lemma annotation_conversion:
  assumes typed: "typing_annotation H a A"
    and eq: "equality_annotation H (ctx_dom H) A B a_Star"
  shows "typing_annotation H a B"
proof -
  obtain a0 T where a0: "AnnTyping H a0 T" and er: "erase_tm a0 = a" "erase_tm T = A"
    using typed by blast
  obtain A0 B0 g where e: "erase_tm A0 = A" "erase_tm B0 = B"
    and kinds: "AnnTyping H A0 a_Star" "AnnTyping H B0 a_Star"
    and defeq: "AnnDefEq H (ctx_dom H) g A0 B0" using eq by (rule annotation_of_equality_at_starE)
  have same: "erase_tm T = erase_tm A0" using er e by simp
  obtain a' where "erase_tm a' = erase_tm a0" and "AnnTyping H a' A0"
    using ann_cast_to_type[OF a0 kinds(1) same] by blast
  show ?thesis by (rule typing_annotationI[OF _ e(2) An_Conv[OF \<open>AnnTyping H a' A0\<close> defeq kinds(2)]])
    (simp add: er(1) \<open>erase_tm a' = erase_tm a0\<close>)
qed

lemma annotation_co_app:
  assumes "typing_annotation H f (a_CPi (Eq a b A) B)"
    "equality_annotation H (ctx_dom H) a b A"
  shows "typing_annotation H (a_CApp f g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  obtain f0 T u v U g where e: "erase_tm f0 = f" "erase_tm T = a_CPi (Eq a b A) B"
    "erase_tm u = a" "erase_tm v = b" "erase_tm U = A"
    and typed: "AnnTyping H f0 T" "AnnTyping H u U" "AnnTyping H v U"
    and eq: "AnnDefEq H (ctx_dom H) g u v" using assms by blast
  obtain f' h V where e': "erase_tm f' = erase_tm f0" "erase_tm V = open_tm_wrt_co B g_Triv"
    and typed': "AnnTyping H (a_CApp f' h) V"
    using annotation_co_application[OF typed(1) e(2) eq typed(2,3) e(3-5)] by blast
  show ?thesis by (rule typing_annotationI[OF _ e'(2) typed']) (simp add: e e')
qed

lemma annotation_prop_cong:
  assumes "equality_annotation H D a b A" "equality_annotation H D u v A"
  shows "isomorphism_annotation H D (Eq a u A) (Eq b v A)"
proof -
  obtain a0 b0 A0 g where e: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A0 = A"
    and typed: "AnnTyping H a0 A0" "AnnTyping H b0 A0" and g: "AnnDefEq H D g a0 b0"
    using assms(1) by blast
  obtain u0 v0 B0 h where f: "erase_tm u0 = u" "erase_tm v0 = v" "erase_tm B0 = A"
    and uv: "AnnTyping H u0 B0" "AnnTyping H v0 B0" and h: "AnnDefEq H D h u0 v0"
    using assms(2) by blast
  have match: "erase_tm B0 = erase_tm A0" using e f by simp
  obtain u' v' h' where eu: "erase_tm u' = erase_tm u0" "erase_tm v' = erase_tm v0"
    and uv': "AnnTyping H u' A0" "AnnTyping H v' A0" and h': "AnnDefEq H D h' u' v'"
    using ann_change_equality_type[OF h uv ann_Typing_formation[OF typed(1)] match] by blast
  have left: "AnnPropWff H (Eq a0 u' A0)" by (rule An_Wff[OF typed(1) uv'(1)]) simp
  have right: "AnnPropWff H (Eq b0 v' A0)" by (rule An_Wff[OF typed(2) uv'(2)]) simp
  show ?thesis
    by (rule isomorphism_annotationI[OF _ _ An_PropCong[OF g h' left right]]) (simp_all add: e f eu)
qed

lemma annotation_iso_conv:
  assumes eq: "equality_annotation H D A B a_Star"
    and propositions: "proposition_annotation H (Eq a b A)" "proposition_annotation H (Eq a b B)"
  shows "isomorphism_annotation H D (Eq a b A) (Eq a b B)"
proof -
  obtain A0 B0 g where e: "erase_tm A0 = A" "erase_tm B0 = B"
    and kinds: "AnnTyping H A0 a_Star" "AnnTyping H B0 a_Star" and eq0: "AnnDefEq H D g A0 B0"
    using eq by (rule annotation_of_equality_at_starE)
  obtain a1 b1 A1 a2 b2 B1 where p: "AnnPropWff H (Eq a1 b1 A1)" "AnnPropWff H (Eq a2 b2 B1)"
    and ep: "erase_constraint (Eq a1 b1 A1) = Eq a b A" "erase_constraint (Eq a2 b2 B1) = Eq a b B"
    using propositions by (metis f_constraint.exhaust)
  have align: "erase_tm A1 = erase_tm A0" "erase_tm B0 = erase_tm B1"
    using e ep by simp_all
  obtain h where h: "AnnDefEq H D h A1 B1"
    using ann_change_same_type_equality[OF eq0 kinds ann_wff_type_formation[OF p(1)]
      ann_wff_type_formation[OF p(2)] align refl refl] by blast
  have er: "erase_tm a1 = erase_tm a2" "erase_tm b1 = erase_tm b2" using ep by simp_all
  show ?thesis by (rule isomorphism_annotationI[OF ep An_IsoConv[OF h p er]])
qed

lemma annotation_cpi_fst:
  assumes "equality_annotation H D (a_CPi p B1) (a_CPi q B2) a_Star"
  shows "isomorphism_annotation H D p q"
  using assms
  by (elim annotation_of_cpi_equalityE) (rule isomorphism_annotationI[OF _ _ An_CPiFst]; assumption)

lemma annotation_assumption:
  assumes ctx: "AnnCtx H" and binding: "binds c (Co (Eq a b A)) (erase_context H)" and allowed: "c |\<in>| D"
  shows "equality_annotation H D a b A"
proof -
  obtain t where t: "binds c t H" "erase_sort t = Co (Eq a b A)" using binding by (rule erase_bindsE)
  obtain a0 b0 A0 where t0: "t = Co (Eq a0 b0 A0)" using t(2)
    by (cases t) (auto elim: f_constraint.exhaust)
  have er: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A0 = A" using t t0 by simp_all
  have bound: "binds c (Co (Eq a0 b0 A0)) H" using t t0 by simp
  have p: "AnnPropWff H (Eq a0 b0 A0)" using ann_binding_formation[OF ctx bound] by simp
  obtain B0 where b0: "AnnTyping H b0 B0" and e: "erase_tm A0 = erase_tm B0"
    using p by (rule ann_wff_right)
  obtain b' g where e': "erase_tm b' = erase_tm b0" and eq: "AnnDefEq H D g a0 b'"
    and b': "AnnTyping H b' A0"
    using ann_align_equality[OF An_Assn[OF ctx bound allowed] ann_wff_left[OF p] b0 e] by blast
  show ?thesis by (rule equality_annotationI[OF er(1) _ er(3) eq ann_wff_left[OF p] b']) (simp add: e' er)
qed

lemma annotation_refl:
  assumes "typing_annotation H a A"
  shows "equality_annotation H D a a A"
  using assms by (blast intro: equality_annotationI An_Refl)

lemma annotation_sym:
  assumes "equality_annotation H D b a A"
  shows "equality_annotation H D a b A"
  using assms by (blast intro: equality_annotationI ann_sym_same_type)

lemma annotation_trans:
  assumes "equality_annotation H D a b A" "equality_annotation H D b c A"
  shows "equality_annotation H D a c A"
proof -
  obtain a1 b1 A1 g where e1: "erase_tm a1 = a" "erase_tm b1 = b" "erase_tm A1 = A"
    and ab: "AnnTyping H a1 A1" "AnnTyping H b1 A1" and g: "AnnDefEq H D g a1 b1"
    using assms(1) by blast
  obtain b2 c2 A2 h where e2: "erase_tm b2 = b" "erase_tm c2 = c" "erase_tm A2 = A"
    and bc: "AnnTyping H b2 A2" "AnnTyping H c2 A2" and h: "AnnDefEq H D h b2 c2"
    using assms(2) by blast
  have match: "erase_tm A2 = erase_tm A1" using e1 e2 by simp
  obtain c' where c': "erase_tm c' = erase_tm c2" "AnnTyping H c' A1"
    using ann_cast_to_type[OF bc(2) ann_Typing_formation[OF ab(1)] match] by blast
  have align: "erase_tm b1 = erase_tm b2" "erase_tm c2 = erase_tm c'" using e1 e2 c' by simp_all
  obtain h' where h': "AnnDefEq H D h' b1 c'"
    using ann_change_same_type_equality[OF h bc ab(2) c'(2) align match[symmetric] match] by blast
  show ?thesis by (rule equality_annotationI[OF e1(1) _ e1(3) ann_trans_same_type[OF g h' ab] ab(1) c'(2)])
    (simp add: c' e2)
qed

lemma annotation_beta:
  assumes "typing_annotation H a T" "typing_annotation H b T" "Beta a b"
  shows "equality_annotation H D a b T"
proof -
  obtain a0 A b0 B where e: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A = T" "erase_tm B = T"
    and typed: "AnnTyping H a0 A" "AnnTyping H b0 B" using assms(1,2) by blast
  obtain b' where b': "erase_tm b' = erase_tm b0" "AnnTyping H b' A"
    using ann_cast_to_type[OF typed(2) ann_Typing_formation[OF typed(1)]] e by metis
  have beta: "Beta (erase_tm a0) (erase_tm b')" using assms(3) e b' by simp
  note eq = An_Beta[OF typed(1) b'(2) refl beta]
  show ?thesis by (rule equality_annotationI[OF e(1) _ e(3) eq typed(1) b'(2)]) (simp add: e b')
qed

lemma annotation_cast:
  assumes "equality_annotation H D a b A" "isomorphism_annotation H D (Eq a b A) (Eq a' b' A')"
  shows "equality_annotation H D a' b' A'"
proof -
  obtain a0 b0 T g where er: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm T = A"
    and typed: "AnnTyping H a0 T" "AnnTyping H b0 T" and g: "AnnDefEq H D g a0 b0"
    using assms(1) by blast
  obtain u v U u' v' V h where h: "AnnIso H D h (Eq u v U) (Eq u' v' V)"
    and e: "erase_constraint (Eq u v U) = Eq a b A" "erase_constraint (Eq u' v' V) = Eq a' b' A'"
    using assms(2) by (metis f_constraint.exhaust)
  note wff = ann_Iso_wff[OF h]
  have align: "erase_tm u = erase_tm a0" "erase_tm b0 = erase_tm v" "erase_tm U = erase_tm T"
    using er e by simp_all
  obtain g' where g': "AnnDefEq H D g' u v"
    using ann_eq_of_constraint[OF g typed wff[THEN conjunct1] align] by blast
  note right = wff[THEN conjunct2]
  obtain B where v': "AnnTyping H v' B" and match: "erase_tm V = erase_tm B" using right by (rule ann_wff_right)
  obtain v'' i where ev: "erase_tm v'' = erase_tm v'" and i: "AnnDefEq H D i u' v''"
    and tv: "AnnTyping H v'' V"
    using ann_align_equality[OF An_Cast[OF g' h] ann_wff_left[OF right] v' match] by blast
  show ?thesis by (rule equality_annotationI[OF _ _ _ i ann_wff_left[OF right] tv]) (simp_all add: e[simplified] ev)
qed

lemma annotation_eq_conv:
  assumes "equality_annotation H D a b A" "equality_annotation H (ctx_dom H) A B a_Star"
  shows "equality_annotation H D a b B"
proof -
  obtain a0 b0 T g where e: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm T = A"
    and typed: "AnnTyping H a0 T" "AnnTyping H b0 T" and g: "AnnDefEq H D g a0 b0"
    using assms(1) by blast
  obtain A0 B0 h where er: "erase_tm A0 = A" "erase_tm B0 = B"
    and kinds: "AnnTyping H A0 a_Star" "AnnTyping H B0 a_Star" and h: "AnnDefEq H (ctx_dom H) h A0 B0"
    using assms(2) by (rule annotation_of_equality_at_starE)
  have match: "erase_tm T = erase_tm A0" using e er by simp
  note bridge = ann_equal_erased_types[OF ann_contexts(2)[OF typed(1)]
    ann_Typing_formation[OF typed(1)] kinds(1) match, of "ctx_dom H"]
  note types = ann_trans_same_type[OF bridge h ann_Typing_formation[OF typed(1)] kinds(1)]
  obtain a' b' g' where e': "erase_tm a' = erase_tm a0" "erase_tm b' = erase_tm b0"
    and typed': "AnnTyping H a' B0" "AnnTyping H b' B0" and g': "AnnDefEq H D g' a' b'"
    using ann_convert_equality[OF g typed types kinds(2)] by blast
  show ?thesis by (rule equality_annotationI[OF _ _ er(2) g' typed']) (simp_all add: e e')
qed

lemma annotation_iso_snd:
  assumes "isomorphism_annotation H D (Eq a b A) (Eq a' b' B)"
  shows "equality_annotation H D A B a_Star"
proof -
  obtain u v U u' v' V g where iso: "AnnIso H D g (Eq u v U) (Eq u' v' V)"
    and e: "erase_constraint (Eq u v U) = Eq a b A" "erase_constraint (Eq u' v' V) = Eq a' b' B"
    using assms by (metis f_constraint.exhaust)
  note kinds = ann_wff_type_formation[OF ann_Iso_wff[OF iso, THEN conjunct1]]
    ann_wff_type_formation[OF ann_Iso_wff[OF iso, THEN conjunct2]]
  show ?thesis by (rule equality_annotationI[OF _ _ _ An_IsoSnd[OF iso] kinds]) (simp_all add: e[simplified])
qed


lemma close_transport_tm:
  assumes scope: "tm_scoped ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g)))"
    and fresh: "x |\<notin>| ctx_dom G"
    and xb: "\<forall>flag. x |\<notin>| free_names_tm flag b"
    and xg: "\<forall>flag. x |\<notin>| free_names_co flag g"
  defines "b' \<equiv> close_tm_rec False 0 x (open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g)))"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow> open_tm_wrt_tm b' (a_Var_f y) =
    open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
proof -
  let ?L = "free_names_tm False b' |\<union>| free_names_tm True b' |\<union>|
    free_names_tm False b |\<union>| free_names_tm True b |\<union>|
    free_names_co False g |\<union>| free_names_co True g"
  have x': "\<forall>flag. x |\<notin>| free_names_tm flag b'"
    using scope_closed_tm_excludes[OF scope fresh, where k=0] by (simp add: b'_def)
  have at_x: "open_tm_wrt_tm b' (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g))"
    by (simp add: b'_def)
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    have y': "\<forall>flag. y |\<notin>| free_names_tm flag b'"
      using outside by (intro allI, case_tac flag) simp_all
    have yb: "\<forall>flag. y |\<notin>| free_names_tm flag b"
      using outside by (intro allI, case_tac flag) simp_all
    have yg: "\<forall>flag. y |\<notin>| free_names_co flag g"
      using outside by (intro allI, case_tac flag) simp_all
    note fixed = rename_tm_swap_absent[OF x' y'] rename_tm_swap_absent[OF xb yb] rename_co_swap_absent[OF xg yg]
    from arg_cong[OF at_x, of "rename_tm (swap_names x y)"] show
      "open_tm_wrt_tm b' (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
      by (simp add: fixed swap_names_def)
  qed
qed

lemma close_transport_co:
  assumes scope: "tm_scoped ([(x,Co p)] @ G) (open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym g)))"
    and fresh: "x |\<notin>| ctx_dom G"
    and xb: "\<forall>flag. x |\<notin>| free_names_tm flag b"
    and xg: "\<forall>flag. x |\<notin>| free_names_co flag g"
  defines "b' \<equiv> close_tm_rec True 0 x (open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym g)))"
  shows "\<exists>L. \<forall>y. y |\<notin>| L \<longrightarrow> open_tm_wrt_co b' (g_Var_f y) =
    open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
proof -
  let ?L = "free_names_tm False b' |\<union>| free_names_tm True b' |\<union>|
    free_names_tm False b |\<union>| free_names_tm True b |\<union>|
    free_names_co False g |\<union>| free_names_co True g"
  have x': "\<forall>flag. x |\<notin>| free_names_tm flag b'"
    using scope_closed_tm_excludes[OF scope fresh, where k=0] by (simp add: b'_def)
  have at_x: "open_tm_wrt_co b' (g_Var_f x) = open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym g))"
    by (simp add: b'_def)
  show ?thesis
  proof (intro exI[of _ ?L] allI impI)
    fix y assume outside: "y |\<notin>| ?L"
    have y': "\<forall>flag. y |\<notin>| free_names_tm flag b'"
      using outside by (intro allI, case_tac flag) simp_all
    have yb: "\<forall>flag. y |\<notin>| free_names_tm flag b"
      using outside by (intro allI, case_tac flag) simp_all
    have yg: "\<forall>flag. y |\<notin>| free_names_co flag g"
      using outside by (intro allI, case_tac flag) simp_all
    note fixed = rename_tm_swap_absent[OF x' y'] rename_tm_swap_absent[OF xb yb] rename_co_swap_absent[OF xg yg]
    from arg_cong[OF at_x, of "rename_tm (swap_names x y)"] show
      "open_tm_wrt_co b' (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
      by (simp add: fixed swap_names_def)
  qed
qed

lemma ann_transport_term_body:
  assumes ctx: "AnnCtx G" and A1: "AnnTyping G A1 a_Star" and A2: "AnnTyping G A2 a_Star"
    and eq: "AnnDefEq G D g A1 A2"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       AnnTyping ([(x,Tm A1)] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  obtains b' B' L' where "erase_tm b' = erase_tm b" "erase_tm B' = erase_tm B" "B = a_Star \<Longrightarrow> B' = a_Star"
    "\<forall>y. y |\<notin>| L' \<longrightarrow> open_tm_wrt_tm b' (a_Var_f y) =
      open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
    "\<forall>y. y |\<notin>| L' \<longrightarrow>
       AnnTyping ([(y,Tm A2)] @ G) (open_tm_wrt_tm b' (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y))"
proof -
  let ?fresh = "ctx_dom G |\<union>| free_names_tm False b |\<union>| free_names_tm True b |\<union>|
    free_names_tm False B |\<union>| free_names_tm True B |\<union>| free_names_co False g |\<union>| free_names_co True g"
  obtain y where outside: "y |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have yG: "y |\<notin>| ctx_dom G" by simp
  have yb: "\<forall>flag. y |\<notin>| free_names_tm flag b" and yB: "\<forall>flag. y |\<notin>| free_names_tm flag B"
    and yg: "\<forall>flag. y |\<notin>| free_names_co flag g" using outside by (intro allI; case_tac flag; simp_all)+
  let ?H = "[(y,Tm A2)] @ G"
  have H: "AnnCtx ?H" by (rule An_ConsTm[OF ctx A2 yG])
  have incl: "set G \<subseteq> set ?H" by auto
  note A1' = ann_Typing_weaken[OF A1 H incl]
  note A2' = ann_Typing_weaken[OF A2 H incl]
  have y: "AnnTyping ?H (a_Var_f y) A2" by (rule An_Var[OF H]) simp
  note lifted = ann_DefEq_full[OF ann_DefEq_weaken[OF eq H incl]]
  note arg = An_Conv[OF y ann_reverse_type_equality[OF lifted A1' A2'] A1']
  let ?X = "L |\<union>| ctx_dom ?H |\<union>| free_names_tm False b |\<union>| free_names_tm False B"
  obtain x where "x |\<notin>| ?X" using exists_fresh_nat[of ?X] by blast
  then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom ?H"
    and xb: "x |\<notin>| free_names_tm False b" and xB: "x |\<notin>| free_names_tm False B" by simp_all
  have inc: "set ([(x,Tm A1)] @ G) \<subseteq> set ([(x,Tm A1)] @ ?H)" by auto
  note typed = ann_Typing_weaken[OF body[rule_format, OF xL] An_ConsTm[OF H A1' xH] inc]
  let ?v = "a_Conv (a_Var_f y) (g_Sym g)"
  note opened = ann_open_term[OF arg xH xb xB typed]
  let ?b = "close_tm_rec False 0 y (open_tm_wrt_tm b ?v)"
  let ?B = "close_tm_rec False 0 y (open_tm_wrt_tm B ?v)"
  obtain L1 where tr: "\<forall>z. z |\<notin>| L1 \<longrightarrow> open_tm_wrt_tm ?b (a_Var_f z) = open_tm_wrt_tm b (a_Conv (a_Var_f z) (g_Sym g))"
    using close_transport_tm[OF ann_scope(2)[OF opened, THEN conjunct1] yG yb yg] by blast
  obtain L2 where cofinite: "\<forall>z. z |\<notin>| L2 \<longrightarrow>
    AnnTyping ([(z,Tm A2)] @ G) (open_tm_wrt_tm ?b (a_Var_f z)) (open_tm_wrt_tm ?B (a_Var_f z))"
    using close_annotated_tm_binder[OF ctx A2 yG opened] by blast
  have y_erase: "y |\<notin>| free_names_tm False (erase_tm b)" "y |\<notin>| free_names_tm False (erase_tm B)"
    using erase_fv[of b] erase_fv[of B] yb[THEN spec, of False] yB[THEN spec, of False]
    by (auto simp: free_names_tm_sort_tm fsubset_iff)
  have eb: "erase_tm ?b = erase_tm b" and eB: "erase_tm ?B = erase_tm B"
    by (rule erase_close_opened_tm[OF y_erase(1)], simp, rule erase_close_opened_tm[OF y_erase(2)], simp)
  show thesis
    by (rule that[OF eb eB _ ann_restrict_names[OF tr, where M=L2]])
       (use cofinite in auto)
qed

lemma ann_transport_co_body:
  assumes ctx: "AnnCtx G" and p1: "AnnPropWff G p" and p2: "AnnPropWff G q"
    and iso: "AnnIso G D g p q"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
       AnnTyping ([(x,Co p)] @ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  obtains b' B' L' where "erase_tm b' = erase_tm b" "erase_tm B' = erase_tm B" "B = a_Star \<Longrightarrow> B' = a_Star"
    "\<forall>y. y |\<notin>| L' \<longrightarrow> open_tm_wrt_co b' (g_Var_f y) =
      open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
    "\<forall>y. y |\<notin>| L' \<longrightarrow>
       AnnTyping ([(y,Co q)] @ G) (open_tm_wrt_co b' (g_Var_f y)) (open_tm_wrt_co B' (g_Var_f y))"
proof -
  obtain a a' A d d' U where p: "p = Eq a a' A" and q: "q = Eq d d' U"
    by (cases p; cases q) blast
  let ?fresh = "ctx_dom G |\<union>| free_names_tm False b |\<union>| free_names_tm True b |\<union>|
    free_names_tm False B |\<union>| free_names_tm True B |\<union>| free_names_co False g |\<union>| free_names_co True g"
  obtain y where outside: "y |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have yG: "y |\<notin>| ctx_dom G" by simp
  have yb: "\<forall>flag. y |\<notin>| free_names_tm flag b" and yB: "\<forall>flag. y |\<notin>| free_names_tm flag B"
    and yg: "\<forall>flag. y |\<notin>| free_names_co flag g" using outside by (intro allI; case_tac flag; simp_all)+
  let ?H = "[(y,Co q)] @ G"
  have H: "AnnCtx ?H" by (rule An_ConsCo[OF ctx p2 yG])
  have incl: "set G \<subseteq> set ?H" by auto
  note p1' = ann_PropWff_weaken[OF p1 H incl]
  have binding: "binds y (Co (Eq d d' U)) ?H" by (simp add: q)
  have available: "y |\<in>| ctx_dom ?H" by simp
  note y = An_Assn[OF H binding available]
  note lift = ann_Iso_full[OF ann_Iso_weaken[OF iso H incl]]
  have sym: "AnnIso ?H (ctx_dom ?H) (g_Sym g) (Eq d d' U) (Eq a a' A)"
    using An_IsoSym[OF lift] by (simp only: p q)
  note arg = An_Cast[OF y sym]
  let ?X = "L |\<union>| ctx_dom ?H |\<union>| free_names_tm True b |\<union>| free_names_tm True B"
  obtain x where "x |\<notin>| ?X" using exists_fresh_nat[of ?X] by blast
  then have xL: "x |\<notin>| L" and xH: "x |\<notin>| ctx_dom ?H"
    and xb: "x |\<notin>| free_names_tm True b" and xB: "x |\<notin>| free_names_tm True B" by simp_all
  have inc: "set ([(x,Co p)] @ G) \<subseteq> set ([(x,Co p)] @ ?H)" by auto
  note typed = ann_Typing_weaken[OF body[rule_format, OF xL] An_ConsCo[OF H p1' xH] inc]
  let ?v = "g_Cast (g_Var_f y) (g_Sym g)"
  note opened = ann_open_co[OF arg xH xb xB typed[unfolded p]]
  let ?b = "close_tm_rec True 0 y (open_tm_wrt_co b ?v)"
  let ?B = "close_tm_rec True 0 y (open_tm_wrt_co B ?v)"
  obtain L1 where tr: "\<forall>z. z |\<notin>| L1 \<longrightarrow> open_tm_wrt_co ?b (g_Var_f z) = open_tm_wrt_co b (g_Cast (g_Var_f z) (g_Sym g))"
    using close_transport_co[OF ann_scope(2)[OF opened, THEN conjunct1] yG yb yg] by blast
  obtain L2 where cofinite: "\<forall>z. z |\<notin>| L2 \<longrightarrow>
    AnnTyping ([(z,Co q)] @ G) (open_tm_wrt_co ?b (g_Var_f z)) (open_tm_wrt_co ?B (g_Var_f z))"
    using close_annotated_co_binder[OF ctx p2 yG opened] by blast
  have eb: "erase_tm ?b = erase_tm b" and eB: "erase_tm ?B = erase_tm B"
    by simp_all
  show thesis
    by (rule that[OF eb eB _ ann_restrict_names[OF tr, where M=L2]])
       (use cofinite in auto)
qed


lemma annotation_opened_tm_equality:
  assumes ctx: "AnnCtx H" and domain: "AnnTyping H A a_Star"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      equality_annotation ([(x,Tm A)] @ H) D (open_tm_wrt_tm a (a_Var_f x))
        (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  obtains g0 a0 b0 B0 M where "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm B0 = B"
    "B = a_Star \<Longrightarrow> B0 = a_Star"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnDefEq ([(y,Tm A)] @ H) D
      (open_co_wrt_tm g0 (a_Var_f y)) (open_tm_wrt_tm a0 (a_Var_f y)) (open_tm_wrt_tm b0 (a_Var_f y))"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnTyping ([(y,Tm A)] @ H)
      (open_tm_wrt_tm a0 (a_Var_f y)) (open_tm_wrt_tm B0 (a_Var_f y))"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnTyping ([(y,Tm A)] @ H)
      (open_tm_wrt_tm b0 (a_Var_f y)) (open_tm_wrt_tm B0 (a_Var_f y))"
proof -
  let ?fresh = "L |\<union>| D |\<union>| ctx_dom H |\<union>| free_names_tm False a
    |\<union>| free_names_tm False b |\<union>| free_names_tm False B"
  obtain x where outside: "x |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have xL: "x |\<notin>| L" and xD: "x |\<notin>| D" and xH: "x |\<notin>| ctx_dom H"
    and fresh: "x |\<notin>| free_names_tm False a" "x |\<notin>| free_names_tm False b"
      "x |\<notin>| free_names_tm False B" by simp_all
  let ?H = "[(x,Tm A)] @ H"
  let ?a = "open_tm_wrt_tm a (a_Var_f x)"
  let ?b = "open_tm_wrt_tm b (a_Var_f x)"
  let ?B = "open_tm_wrt_tm B (a_Var_f x)"
  note lift = body[rule_format, OF xL]
  obtain g u v T where e: "erase_tm u = ?a" "erase_tm v = ?b" "erase_tm T = ?B"
    and star: "B = a_Star \<longrightarrow> T = a_Star"
    and eq: "AnnDefEq ?H D g u v" and typed: "AnnTyping ?H u T" "AnnTyping ?H v T"
  proof (cases "B = a_Star")
    case True
    then have kind: "equality_annotation ?H D ?a ?b a_Star" using lift by simp
    obtain a0 b0 g where erased: "erase_tm a0 = ?a" "erase_tm b0 = ?b"
      and typed: "AnnTyping ?H a0 a_Star" "AnnTyping ?H b0 a_Star"
      and eq: "AnnDefEq ?H D g a0 b0"
      using kind by (rule annotation_of_equality_at_starE)
    show thesis by (rule that[OF erased _ _ eq typed]) (simp_all add: True)
  next
    case False
    then obtain u v T g where erased: "erase_tm u = ?a" "erase_tm v = ?b" "erase_tm T = ?B"
      and typed: "AnnTyping ?H u T" "AnnTyping ?H v T" and eq: "AnnDefEq ?H D g u v"
      using lift by blast
    show thesis by (rule that[OF erased _ eq typed]) (simp add: False)
  qed
  let ?close = "close_tm_rec False 0 x"
  let ?g = "close_co_rec False 0 x g"
  obtain M0 where p0: "\<forall>y. y |\<notin>| M0 \<longrightarrow> AnnDefEq ([(y,Tm A)] @ H) D
      (open_co_wrt_tm ?g (a_Var_f y)) (open_tm_wrt_tm (?close u) (a_Var_f y))
      (open_tm_wrt_tm (?close v) (a_Var_f y))"
    using close_annotated_tm_equality[OF ctx domain xH xD eq] by blast
  obtain M1 where p1: "\<forall>y. y |\<notin>| M1 \<longrightarrow> AnnTyping ([(y,Tm A)] @ H)
      (open_tm_wrt_tm (?close u) (a_Var_f y)) (open_tm_wrt_tm (?close T) (a_Var_f y))"
    using close_annotated_tm_binder[OF ctx domain xH typed(1)] by blast
  obtain M2 where p2: "\<forall>y. y |\<notin>| M2 \<longrightarrow> AnnTyping ([(y,Tm A)] @ H)
      (open_tm_wrt_tm (?close v) (a_Var_f y)) (open_tm_wrt_tm (?close T) (a_Var_f y))"
    using close_annotated_tm_binder[OF ctx domain xH typed(2)] by blast
  have erased: "erase_tm (?close u) = a" "erase_tm (?close v) = b" "erase_tm (?close T) = B"
    by (rule erase_close_opened_tm[OF fresh(1) e(1)], rule erase_close_opened_tm[OF fresh(2) e(2)],
        rule erase_close_opened_tm[OF fresh(3) e(3)])
  show thesis
    by (rule that[where M="M0 |\<union>| M1 |\<union>| M2", OF erased])
       (use p0 p1 p2 star in auto)
qed

lemma annotation_opened_co_equality:
  assumes ctx: "AnnCtx H" and domain: "AnnPropWff H p"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      equality_annotation ([(x,Co p)] @ H) D (open_tm_wrt_co a (g_Var_f x))
        (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  obtains g0 a0 b0 B0 M where "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm B0 = B"
    "B = a_Star \<Longrightarrow> B0 = a_Star"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnDefEq ([(y,Co p)] @ H) D
      (open_co_wrt_co g0 (g_Var_f y)) (open_tm_wrt_co a0 (g_Var_f y)) (open_tm_wrt_co b0 (g_Var_f y))"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnTyping ([(y,Co p)] @ H)
      (open_tm_wrt_co a0 (g_Var_f y)) (open_tm_wrt_co B0 (g_Var_f y))"
    "\<forall>y. y |\<notin>| M \<longrightarrow> AnnTyping ([(y,Co p)] @ H)
      (open_tm_wrt_co b0 (g_Var_f y)) (open_tm_wrt_co B0 (g_Var_f y))"
proof -
  let ?fresh = "L |\<union>| D |\<union>| ctx_dom H |\<union>| free_names_tm True a
    |\<union>| free_names_tm True b |\<union>| free_names_tm True B"
  obtain x where outside: "x |\<notin>| ?fresh" using exists_fresh_nat[of ?fresh] by blast
  then have xL: "x |\<notin>| L" and xD: "x |\<notin>| D" and xH: "x |\<notin>| ctx_dom H"
    and fresh: "x |\<notin>| free_names_tm True a" "x |\<notin>| free_names_tm True b"
      "x |\<notin>| free_names_tm True B" by simp_all
  let ?H = "[(x,Co p)] @ H"
  let ?a = "open_tm_wrt_co a (g_Var_f x)"
  let ?b = "open_tm_wrt_co b (g_Var_f x)"
  let ?B = "open_tm_wrt_co B (g_Var_f x)"
  note lift = body[rule_format, OF xL]
  obtain g u v T where e: "erase_tm u = ?a" "erase_tm v = ?b" "erase_tm T = ?B"
    and star: "B = a_Star \<longrightarrow> T = a_Star"
    and eq: "AnnDefEq ?H D g u v" and typed: "AnnTyping ?H u T" "AnnTyping ?H v T"
  proof (cases "B = a_Star")
    case True
    then have kind: "equality_annotation ?H D ?a ?b a_Star" using lift by simp
    obtain a0 b0 g where erased: "erase_tm a0 = ?a" "erase_tm b0 = ?b"
      and typed: "AnnTyping ?H a0 a_Star" "AnnTyping ?H b0 a_Star"
      and eq: "AnnDefEq ?H D g a0 b0"
      using kind by (rule annotation_of_equality_at_starE)
    show thesis by (rule that[OF erased _ _ eq typed]) (simp_all add: True)
  next
    case False
    then obtain u v T g where erased: "erase_tm u = ?a" "erase_tm v = ?b" "erase_tm T = ?B"
      and typed: "AnnTyping ?H u T" "AnnTyping ?H v T" and eq: "AnnDefEq ?H D g u v"
      using lift by blast
    show thesis by (rule that[OF erased _ eq typed]) (simp add: False)
  qed
  let ?close = "close_tm_rec True 0 x"
  let ?g = "close_co_rec True 0 x g"
  obtain M0 where p0: "\<forall>y. y |\<notin>| M0 \<longrightarrow> AnnDefEq ([(y,Co p)] @ H) D
      (open_co_wrt_co ?g (g_Var_f y)) (open_tm_wrt_co (?close u) (g_Var_f y))
      (open_tm_wrt_co (?close v) (g_Var_f y))"
    using close_annotated_co_equality[OF ctx domain xH xD eq] by blast
  obtain M1 where p1: "\<forall>y. y |\<notin>| M1 \<longrightarrow> AnnTyping ([(y,Co p)] @ H)
      (open_tm_wrt_co (?close u) (g_Var_f y)) (open_tm_wrt_co (?close T) (g_Var_f y))"
    using close_annotated_co_binder[OF ctx domain xH typed(1)] by blast
  obtain M2 where p2: "\<forall>y. y |\<notin>| M2 \<longrightarrow> AnnTyping ([(y,Co p)] @ H)
      (open_tm_wrt_co (?close v) (g_Var_f y)) (open_tm_wrt_co (?close T) (g_Var_f y))"
    using close_annotated_co_binder[OF ctx domain xH typed(2)] by blast
  have erased: "erase_tm (?close u) = a" "erase_tm (?close v) = b" "erase_tm (?close T) = B"
    by (rule erase_close_opened_co[OF fresh(1) e(1)], rule erase_close_opened_co[OF fresh(2) e(2)],
        rule erase_close_opened_co[OF fresh(3) e(3)])
  show thesis
    by (rule that[where M="M0 |\<union>| M1 |\<union>| M2", OF erased])
       (use p0 p1 p2 star in auto)
qed

lemma annotation_pi_cong:
  assumes ctx: "AnnCtx H" and eq: "equality_annotation H D A1 A2 a_Star"
    and body: "\<And>A. AnnTyping H A a_Star \<Longrightarrow> erase_tm A = A1 \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Tm A)] @ H) D (open_tm_wrt_tm B1 (a_Var_f x))
        (open_tm_wrt_tm B2 (a_Var_f x)) a_Star"
  shows "equality_annotation H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
proof -
  obtain U V g where e: "erase_tm U = A1" "erase_tm V = A2"
    and kinds: "AnnTyping H U a_Star" "AnnTyping H V a_Star" and g: "AnnDefEq H D g U V"
    using eq by (rule annotation_of_equality_at_starE)
  have body': "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      equality_annotation ([(x,Tm U)] @ H) D (open_tm_wrt_tm B1 (a_Var_f x))
        (open_tm_wrt_tm B2 (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using body[OF kinds(1) e(1)] by simp
  obtain h b1 b2 M where er: "erase_tm b1 = B1" "erase_tm b2 = B2"
    and defeq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Tm U)] @ H) D
      (open_co_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    and typed: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H) (open_tm_wrt_tm b1 (a_Var_f x)) a_Star"
      "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H) (open_tm_wrt_tm b2 (a_Var_f x)) a_Star"
    by (rule annotation_opened_tm_equality[OF ctx kinds(1) body']) auto
  have opened: "\<forall>x. x |\<notin>| M \<longrightarrow>
    AnnTyping ([(x,Tm U)] @ H) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using typed(2) by simp
  obtain b3 T N where eb: "erase_tm b3 = erase_tm b2" and kind: "T = a_Star"
    and transport: "\<forall>x. x |\<notin>| N \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g))"
    and right: "\<forall>x. x |\<notin>| N \<longrightarrow>
      AnnTyping ([(x,Tm V)] @ H) (open_tm_wrt_tm b3 (a_Var_f x)) (open_tm_wrt_tm T (a_Var_f x))"
    by (rule ann_transport_term_body[OF ctx kinds g opened]) auto
  have right': "\<forall>x. x |\<notin>| N \<longrightarrow>
    AnnTyping ([(x,Tm V)] @ H) (open_tm_wrt_tm b3 (a_Var_f x)) a_Star"
    using right kind by simp
  note L1 = An_Pi[OF typed(1) kinds(1), of rho]
  note L2 = An_Pi[OF typed(2) kinds(1), of rho]
  note R = An_Pi[OF right' kinds(2), of rho]
  have cast_body: "\<forall>x. x |\<notin>| (M |\<union>| N) \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g))"
    using transport by auto
  note eq' = An_PiCong[OF g ann_restrict_names[OF defeq, where M=N] cast_body L1 L2 R]
  show ?thesis by (rule equality_annotationI[OF _ _ _ eq' L1 R]) (simp_all add: e er eb)
qed

lemma annotation_cpi_cong:
  assumes ctx: "AnnCtx H" and iso: "isomorphism_annotation H D p q"
    and body: "\<And>p0. AnnPropWff H p0 \<Longrightarrow> erase_constraint p0 = p \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Co p0)] @ H) D (open_tm_wrt_co B1 (g_Var_f x))
        (open_tm_wrt_co B2 (g_Var_f x)) a_Star"
  shows "equality_annotation H D (a_CPi p B1) (a_CPi q B2) a_Star"
proof -
  obtain p0 q0 g where e: "erase_constraint p0 = p" "erase_constraint q0 = q"
    and g: "AnnIso H D g p0 q0" using iso by blast
  note kinds = ann_Iso_wff[OF g, THEN conjunct1] ann_Iso_wff[OF g, THEN conjunct2]
  have body': "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      equality_annotation ([(x,Co p0)] @ H) D (open_tm_wrt_co B1 (g_Var_f x))
        (open_tm_wrt_co B2 (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    using body[OF kinds(1) e(1)] by simp
  obtain h b1 b2 M where er: "erase_tm b1 = B1" "erase_tm b2 = B2"
    and defeq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Co p0)] @ H) D
      (open_co_wrt_co h (g_Var_f x)) (open_tm_wrt_co b1 (g_Var_f x)) (open_tm_wrt_co b2 (g_Var_f x))"
    and typed: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co p0)] @ H) (open_tm_wrt_co b1 (g_Var_f x)) a_Star"
      "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co p0)] @ H) (open_tm_wrt_co b2 (g_Var_f x)) a_Star"
    by (rule annotation_opened_co_equality[OF ctx kinds(1) body']) auto
  have opened: "\<forall>x. x |\<notin>| M \<longrightarrow>
    AnnTyping ([(x,Co p0)] @ H) (open_tm_wrt_co b2 (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    using typed(2) by simp
  obtain b3 T N where eb: "erase_tm b3 = erase_tm b2" and kind: "T = a_Star"
    and transport: "\<forall>x. x |\<notin>| N \<longrightarrow>
      open_tm_wrt_co b3 (g_Var_f x) = open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g))"
    and right: "\<forall>x. x |\<notin>| N \<longrightarrow>
      AnnTyping ([(x,Co q0)] @ H) (open_tm_wrt_co b3 (g_Var_f x)) (open_tm_wrt_co T (g_Var_f x))"
    by (rule ann_transport_co_body[OF ctx kinds g opened]) auto
  have right': "\<forall>x. x |\<notin>| N \<longrightarrow>
    AnnTyping ([(x,Co q0)] @ H) (open_tm_wrt_co b3 (g_Var_f x)) a_Star"
    using right kind by simp
  note L1 = An_CPi[OF kinds(1) typed(1)]
  note L2 = An_CPi[OF kinds(1) typed(2)]
  note R = An_CPi[OF kinds(2) right']
  have cast_body: "\<forall>x. x |\<notin>| (M |\<union>| N) \<longrightarrow>
     open_tm_wrt_co b3 (g_Var_f x) = open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g))"
    using transport by auto
  note eq' = An_CPiCong[OF g ann_restrict_names[OF defeq, where M=N] cast_body L1 R L2]
  show ?thesis by (rule equality_annotationI[OF _ _ _ eq' L1 R]) (simp_all add: e er eb)
qed

lemma annotation_abs_cong:
  assumes ctx: "AnnCtx H" and domain: "typing_annotation H A a_Star"
    and relevance: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x))"
      "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck rho x (open_tm_wrt_tm b (a_Var_f x))"
    and body: "\<And>U. AnnTyping H U a_Star \<Longrightarrow> erase_tm U = A \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Tm U)] @ H) D (open_tm_wrt_tm a (a_Var_f x))
        (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "equality_annotation H D (a_UAbs rho a) (a_UAbs rho b) (a_Pi rho A B)"
proof -
  obtain U where U: "AnnTyping H U a_Star" and e: "erase_tm U = A" using domain by (elim annotation_of_kindE) blast
  have body': "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      equality_annotation ([(x,Tm U)] @ H) D (open_tm_wrt_tm a (a_Var_f x))
        (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    using body[OF U e] by simp
  obtain h u v V M where er: "erase_tm u = a" "erase_tm v = b" "erase_tm V = B"
    and eq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Tm U)] @ H) D
      (open_co_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm u (a_Var_f x)) (open_tm_wrt_tm v (a_Var_f x))"
    and typed: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
        (open_tm_wrt_tm u (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))"
      "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
        (open_tm_wrt_tm v (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))"
  proof (rule annotation_opened_tm_equality[OF ctx U body'])
    fix g a0 b0 B0 M
    assume er: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm B0 = B"
      and eq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Tm U)] @ H) D
        (open_co_wrt_tm g (a_Var_f x)) (open_tm_wrt_tm a0 (a_Var_f x)) (open_tm_wrt_tm b0 (a_Var_f x))"
      and ty: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
          (open_tm_wrt_tm a0 (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))"
        "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
          (open_tm_wrt_tm b0 (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))"
    show thesis by (rule that[OF er eq ty])
  qed
  have dom_eq: "AnnDefEq H D (g_Refl U) U U" by (rule An_Refl[OF U])
  obtain v' V' N where et: "erase_tm v' = erase_tm v" "erase_tm V' = erase_tm V"
    and transport: "\<forall>x. x |\<notin>| N \<longrightarrow> open_tm_wrt_tm v' (a_Var_f x) =
      open_tm_wrt_tm v (a_Conv (a_Var_f x) (g_Sym (g_Refl U)))"
    and typed': "\<forall>x. x |\<notin>| N \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
      (open_tm_wrt_tm v' (a_Var_f x)) (open_tm_wrt_tm V' (a_Var_f x))"
    by (rule ann_transport_term_body[OF ctx U U dom_eq typed(2)]) (blast 4)
  let ?L = "M |\<union>| N |\<union>| L"
  have block: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Tm U)] @ H) D
      (open_co_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm u (a_Var_f x)) (open_tm_wrt_tm v (a_Var_f x))"
    using eq by simp
  have cast_body: "\<forall>x. x |\<notin>| ?L \<longrightarrow> open_tm_wrt_tm v' (a_Var_f x) =
    open_tm_wrt_tm v (a_Conv (a_Var_f x) (g_Sym (g_Refl U)))" using transport by auto
  have tests: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm u (a_Var_f x)))"
    "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm v (a_Var_f x)))"
    "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck rho x (erase_tm (open_tm_wrt_tm v' (a_Var_f x)))"
    using relevance er et by auto
  have typing: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
          (open_tm_wrt_tm u (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))"
      "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
          (open_tm_wrt_tm v (a_Var_f x)) (open_tm_wrt_tm V (a_Var_f x))"
      "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm U)] @ H)
          (open_tm_wrt_tm v' (a_Var_f x)) (open_tm_wrt_tm V' (a_Var_f x))"
    using typed typed' by auto
  note abstractions = An_Abs[OF U typing(1) tests(1)] An_Abs[OF U typing(2) tests(2)]
    An_Abs[OF U typing(3) tests(3)]
  note ab = An_AbsCong[OF dom_eq block cast_body U U tests(1,3) abstractions(2)]
  have match: "erase_tm (a_Pi rho U V) = erase_tm (a_Pi rho U V')" using et by simp
  obtain w j where e': "erase_tm w = erase_tm (a_Abs rho U v')" and j: "AnnDefEq H D j (a_Abs rho U u) w"
    and w: "AnnTyping H w (a_Pi rho U V)"
    using ann_align_equality[OF ab abstractions(1,3) match] by blast
  show ?thesis by (rule equality_annotationI[OF _ _ _ j abstractions(1) w]) (simp_all add: e er et e')
qed

lemma annotation_cabs_cong:
  assumes ctx: "AnnCtx H" and domain: "proposition_annotation H p"
    and body: "\<And>q. AnnPropWff H q \<Longrightarrow> erase_constraint q = p \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Co q)] @ H) D (open_tm_wrt_co a (g_Var_f x))
        (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "equality_annotation H D (a_UCAbs a) (a_UCAbs b) (a_CPi p B)"
proof -
  obtain u v U where q: "AnnPropWff H (Eq u v U)" and e: "erase_constraint (Eq u v U) = p"
    using domain by (metis f_constraint.exhaust)
  let ?q = "Eq u v U"
  have body': "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      equality_annotation ([(x,Co ?q)] @ H) D (open_tm_wrt_co a (g_Var_f x))
        (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    using body[OF q e] by simp
  obtain h a0 b0 B0 M where er: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm B0 = B"
    and eq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Co ?q)] @ H) D
      (open_co_wrt_co h (g_Var_f x)) (open_tm_wrt_co a0 (g_Var_f x)) (open_tm_wrt_co b0 (g_Var_f x))"
    and typed: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co ?q)] @ H)
        (open_tm_wrt_co a0 (g_Var_f x)) (open_tm_wrt_co B0 (g_Var_f x))"
      "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co ?q)] @ H)
        (open_tm_wrt_co b0 (g_Var_f x)) (open_tm_wrt_co B0 (g_Var_f x))"
  proof (rule annotation_opened_co_equality[OF ctx q body'])
    fix g a0 b0 B0 M
    assume er: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm B0 = B"
      and eq: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnDefEq ([(x,Co ?q)] @ H) D
        (open_co_wrt_co g (g_Var_f x)) (open_tm_wrt_co a0 (g_Var_f x)) (open_tm_wrt_co b0 (g_Var_f x))"
      and ty: "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co ?q)] @ H)
          (open_tm_wrt_co a0 (g_Var_f x)) (open_tm_wrt_co B0 (g_Var_f x))"
        "\<forall>x. x |\<notin>| M \<longrightarrow> AnnTyping ([(x,Co ?q)] @ H)
          (open_tm_wrt_co b0 (g_Var_f x)) (open_tm_wrt_co B0 (g_Var_f x))"
    show thesis by (rule that[OF er eq ty])
  qed
  obtain V where v: "AnnTyping H v V" using q by (elim ann_wff_right) blast
  note iso = An_PropCong[OF An_Refl[OF ann_wff_left[OF q]] An_Refl[OF v] q q, where D=D]
  obtain b1 B1 N where et: "erase_tm b1 = erase_tm b0" "erase_tm B1 = erase_tm B0"
    and transport: "\<forall>x. x |\<notin>| N \<longrightarrow> open_tm_wrt_co b1 (g_Var_f x) =
       open_tm_wrt_co b0 (g_Cast (g_Var_f x) (g_Sym (g_EqCong (g_Refl u) U (g_Refl v))))"
    and typed': "\<forall>x. x |\<notin>| N \<longrightarrow> AnnTyping ([(x,Co ?q)] @ H)
      (open_tm_wrt_co b1 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x))"
    by (rule ann_transport_co_body[OF ctx q q iso typed(2)]) (blast 4)
  note abstractions = An_CAbs[OF q typed(1)] An_CAbs[OF q typed(2)] An_CAbs[OF q typed']
  have match: "erase_tm (a_CPi ?q B0) = erase_tm (a_CPi ?q B1)" using et by simp
  note types = ann_equal_erased_types[OF ctx ann_Typing_formation[OF abstractions(1)]
    ann_Typing_formation[OF abstractions(3)] match]
  have cast_body: "\<forall>x. x |\<notin>| (M |\<union>| N) \<longrightarrow> open_tm_wrt_co b1 (g_Var_f x) =
       open_tm_wrt_co b0 (g_Cast (g_Var_f x) (g_Sym (g_EqCong (g_Refl u) U (g_Refl v))))"
    using transport by auto
  note ab = An_CAbsCong[OF iso ann_restrict_names[OF eq, where M=N] cast_body abstractions types]
  obtain w j where ew: "erase_tm w = erase_tm (a_CAbs ?q b1)" and j: "AnnDefEq H D j (a_CAbs ?q a0) w"
    and w: "AnnTyping H w (a_CPi ?q B0)"
    using ann_align_equality[OF ab abstractions(1,3) match] by blast
  show ?thesis by (rule equality_annotationI[OF _ _ _ j abstractions(1) w]) (simp_all add: e[simplified] er et ew)
qed

lemma annotation_app_cong:
  assumes f: "equality_annotation H D f g (a_Pi rho A B)"
    and a: "equality_annotation H D a b A"
  shows "equality_annotation H D (a_App f rho (if rho = Rel then a else a_Bullet))
     (a_App g rho (if rho = Rel then b else a_Bullet)) (open_tm_wrt_tm B a)"
proof -
  obtain f0 g0 T h where ef: "erase_tm f0 = f" "erase_tm g0 = g" "erase_tm T = a_Pi rho A B"
    and ft: "AnnTyping H f0 T" "AnnTyping H g0 T" and h: "AnnDefEq H D h f0 g0"
    using f by blast
  obtain a0 b0 U j where ea: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm U = A"
    and args_typed: "AnnTyping H a0 U" "AnnTyping H b0 U" and j: "AnnDefEq H D j a0 b0"
    using a by blast
  obtain A0 B0 where p: "AnnTyping H (a_Pi rho A0 B0) a_Star"
    and er: "erase_tm A0 = A" "erase_tm B0 = B"
    using ann_erased_piE[OF ann_Typing_formation[OF ft(1)] ef(3)] by blast
  have dom: "AnnTyping H A0 a_Star" using p by (elim ann_Pi_formE) assumption
  have types: "erase_tm T = erase_tm (a_Pi rho A0 B0)" "erase_tm U = erase_tm A0"
    using ef ea er by simp_all
  obtain f' g' h' where fg: "erase_tm f' = erase_tm f0" "erase_tm g' = erase_tm g0"
    and ts: "AnnTyping H f' (a_Pi rho A0 B0)" "AnnTyping H g' (a_Pi rho A0 B0)"
    and h': "AnnDefEq H D h' f' g'"
    using ann_change_equality_type[OF h ft p types(1)] by blast
  obtain a' b' j' where ab: "erase_tm a' = erase_tm a0" "erase_tm b' = erase_tm b0"
    and args: "AnnTyping H a' A0" "AnnTyping H b' A0" and j': "AnnDefEq H D j' a' b'"
    using ann_change_equality_type[OF j args_typed dom types(2)] by blast
  note apps = An_App[OF ts(1) args(1)] An_App[OF ts(2) args(2)]
  note types = An_PiSnd[OF An_Refl[OF p] ann_DefEq_full[OF j'] args]
  note eq = An_AppCong[OF h' j' apps types]
  note rev = ann_reverse_type_equality[OF types ann_Typing_formation[OF apps(1)] ann_Typing_formation[OF apps(2)]]
  note result = ann_cast_equality_right[OF eq apps ann_Typing_formation[OF apps(1)]
    ann_Typing_formation[OF apps(2)] rev]
  show ?thesis by (rule equality_annotationI[OF _ _ _ result(2) apps(1) result(1)])
    (cases rho; simp add: ef ea er fg ab)+
qed

lemma annotation_pi_fst:
  assumes "equality_annotation H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
  shows "equality_annotation H D A1 A2 a_Star"
proof -
  obtain g U1 V1 U2 V2 where g: "AnnDefEq H D g (a_Pi rho U1 V1) (a_Pi rho U2 V2)"
    and ps: "AnnTyping H (a_Pi rho U1 V1) a_Star" "AnnTyping H (a_Pi rho U2 V2) a_Star"
    and es: "erase_tm U1 = A1" "erase_tm U2 = A2"
    using assms by (elim annotation_of_pi_equalityE) blast
  have left: "AnnTyping H U1 a_Star" using ps(1) by (elim ann_Pi_formE) assumption
  have right: "AnnTyping H U2 a_Star" using ps(2) by (elim ann_Pi_formE) assumption
  note domain = left right
  show ?thesis by (rule equality_annotationI[OF es _ An_PiFst[OF g] domain]) simp
qed

lemma annotation_pi_snd:
  assumes prod: "equality_annotation H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
    and arg: "equality_annotation H D a b A1"
  shows "equality_annotation H D (open_tm_wrt_tm B1 a) (open_tm_wrt_tm B2 b) a_Star"
proof -
  obtain g U1 V1 U2 V2 where g: "AnnDefEq H D g (a_Pi rho U1 V1) (a_Pi rho U2 V2)"
    and ps: "AnnTyping H (a_Pi rho U1 V1) a_Star" "AnnTyping H (a_Pi rho U2 V2) a_Star"
    and es: "erase_tm U1 = A1" "erase_tm V1 = B1" "erase_tm V2 = B2"
    using prod by (elim annotation_of_pi_equalityE) blast
  have left: "AnnTyping H U1 a_Star" using ps(1) by (elim ann_Pi_formE) assumption
  have right: "AnnTyping H U2 a_Star" using ps(2) by (elim ann_Pi_formE) assumption
  note domain = left right
  obtain a0 b0 A0 h where e: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A0 = A1"
    and typed: "AnnTyping H a0 A0" "AnnTyping H b0 A0" and h: "AnnDefEq H D h a0 b0"
    using arg by blast
  have same: "erase_tm A0 = erase_tm U1" using e es by simp
  obtain a' b' h' where ab: "erase_tm a' = erase_tm a0" "erase_tm b' = erase_tm b0"
    and args_typed: "AnnTyping H a' U1" "AnnTyping H b' U1" and h': "AnnDefEq H D h' a' b'"
    using ann_change_equality_type[OF h typed domain(1) same] by blast
  note dom_eq = ann_DefEq_full[OF An_PiFst[OF g]]
  note b'' = An_Conv[OF args_typed(2) dom_eq domain(2)]
  have arg_eq: "AnnDefEq H D (g_Refl2 b' (a_Conv b' (g_PiFst g)) (g_PiFst g))
      b' (a_Conv b' (g_PiFst g))"
    by (rule An_EraseEq[OF args_typed(2) b'' _ dom_eq]) simp
  note a_b = ann_trans_same_type[OF h' arg_eq args_typed]
  note result = An_PiSnd[OF g a_b args_typed(1) b'']
  note kinds = ann_product_result_kind[OF ps(1) args_typed(1)] ann_product_result_kind[OF ps(2) b'']
  show ?thesis by (rule equality_annotationI[OF _ _ _ result kinds]) (simp_all add: e es ab)
qed

lemma annotation_co_app_cong:
  assumes f: "equality_annotation H D f g (a_CPi (Eq a b A) B)"
    and arg: "equality_annotation H (ctx_dom H) a b A"
  shows "equality_annotation H D (a_CApp f g_Triv) (a_CApp g g_Triv) (open_tm_wrt_co B g_Triv)"
proof -
  obtain f0 g0 T h where ef: "erase_tm f0 = f" "erase_tm g0 = g" "erase_tm T = a_CPi (Eq a b A) B"
    and ft: "AnnTyping H f0 T" "AnnTyping H g0 T" and h: "AnnDefEq H D h f0 g0"
    using f by blast
  obtain p B0 where p: "AnnTyping H (a_CPi p B0) a_Star"
    and e: "erase_constraint p = Eq a b A" "erase_tm B0 = B"
    using ann_erased_cpiE[OF ann_Typing_formation[OF ft(1)] ef(3)] by blast
  obtain u v U where u: "p = Eq u v U" by (cases p) blast
  have ty: "erase_tm T = erase_tm (a_CPi p B0)" using ef e by simp
  obtain f' g' h' where fg: "erase_tm f' = erase_tm f0" "erase_tm g' = erase_tm g0"
    and ts: "AnnTyping H f' (a_CPi p B0)" "AnnTyping H g' (a_CPi p B0)"
    and h': "AnnDefEq H D h' f' g'"
    using ann_change_equality_type[OF h ft p ty] by blast
  have wff: "AnnPropWff H (Eq u v U)" using p[unfolded u] by (elim ann_CPi_formE) assumption
  obtain a0 b0 A0 j where ea: "erase_tm a0 = a" "erase_tm b0 = b" "erase_tm A0 = A"
    and args_typed: "AnnTyping H a0 A0" "AnnTyping H b0 A0" and j: "AnnDefEq H (ctx_dom H) j a0 b0"
    using arg by blast
  have align: "erase_tm u = erase_tm a0" "erase_tm b0 = erase_tm v" "erase_tm U = erase_tm A0"
    using ea e u by simp_all
  obtain j' where j': "AnnDefEq H (ctx_dom H) j' u v"
    using ann_eq_of_constraint[OF j args_typed wff align] by blast
  note apps = An_CApp[OF ts(1)[unfolded u] j'] An_CApp[OF ts(2)[unfolded u] j']
  note eq = An_CAppCong[OF h' j' j' apps An_Refl[OF ann_Typing_formation[OF apps(1)]]]
  have no_co: "open_tm_wrt_co B g_Triv = B" using e(2)[symmetric] by (metis open_co_erased_tm)
  show ?thesis by (rule equality_annotationI[OF _ _ _ eq apps]) (simp_all add: e ef fg no_co)
qed

lemma annotation_cpi_snd:
  assumes prod: "equality_annotation H D (a_CPi (Eq a b A) B1) (a_CPi (Eq c d B) B2) a_Star"
    and arg: "equality_annotation H (ctx_dom H) a b A" "equality_annotation H (ctx_dom H) c d B"
  shows "equality_annotation H D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star"
proof -
  obtain g p q V1 V2 where g: "AnnDefEq H D g (a_CPi p V1) (a_CPi q V2)"
    and ps: "AnnTyping H (a_CPi p V1) a_Star" "AnnTyping H (a_CPi q V2) a_Star"
    and es: "erase_constraint p = Eq a b A" "erase_constraint q = Eq c d B"
     "erase_tm V1 = B1" "erase_tm V2 = B2"
    using prod by (rule annotation_of_cpi_equalityE)
  obtain u v U x y Y where pq: "p = Eq u v U" "q = Eq x y Y" by (cases p; cases q) blast
  have left: "AnnPropWff H (Eq u v U)" using ps(1)[unfolded pq] by (elim ann_CPi_formE) assumption
  have right: "AnnPropWff H (Eq x y Y)" using ps(2)[unfolded pq] by (elim ann_CPi_formE) assumption
  note wff = left right
  have annotation:
    "\<And>r s T. AnnPropWff H (Eq r s T) \<Longrightarrow>
      equality_annotation H (ctx_dom H) (erase_tm r) (erase_tm s) (erase_tm T) \<Longrightarrow>
      \<exists>j. AnnDefEq H (ctx_dom H) j r s"
  proof -
    fix r s T assume w: "AnnPropWff H (Eq r s T)"
      and e: "equality_annotation H (ctx_dom H) (erase_tm r) (erase_tm s) (erase_tm T)"
    obtain a0 b0 A0 h where er: "erase_tm a0 = erase_tm r" "erase_tm b0 = erase_tm s" "erase_tm A0 = erase_tm T"
      and args_typed: "AnnTyping H a0 A0" "AnnTyping H b0 A0" and h: "AnnDefEq H (ctx_dom H) h a0 b0"
      using e by blast
    from ann_eq_of_constraint[OF h args_typed w er(1)[symmetric] er(2) er(3)[symmetric]]
    show "\<exists>j. AnnDefEq H (ctx_dom H) j r s" by blast
  qed
  have args: "equality_annotation H (ctx_dom H) (erase_tm u) (erase_tm v) (erase_tm U)"
    "equality_annotation H (ctx_dom H) (erase_tm x) (erase_tm y) (erase_tm Y)"
    using arg es pq by simp_all
  obtain h1 h2 where h: "AnnDefEq H (ctx_dom H) h1 u v" "AnnDefEq H (ctx_dom H) h2 x y"
    using annotation[OF wff(1) args(1)] annotation[OF wff(2) args(2)] by blast
  note kinds = ann_co_product_result_kind[OF ps(1)[unfolded pq] h(1)]
    ann_co_product_result_kind[OF ps(2)[unfolded pq] h(2)]
  note eq = An_CPiSnd[OF g[unfolded pq] h]
  have no_co: "open_tm_wrt_co B1 g_Triv = B1" "open_tm_wrt_co B2 g_Triv = B2"
    using es(3,4)[symmetric] by (metis open_co_erased_tm)+
  show ?thesis by (rule equality_annotationI[OF _ _ _ eq kinds]) (simp_all add: es no_co)
qed

lemma annotation_tm_extension:
  assumes IH: "\<forall>x. x |\<notin>| L \<longrightarrow> Q x \<and> (\<forall>H. erase_context H = [(x,Tm A)] @ G \<longrightarrow>
      AnnCtx H \<longrightarrow> P x H)"
    and erased: "erase_context H = G" and ctx: "AnnCtx H" and U: "AnnTyping H U a_Star" and e: "erase_tm U = A"
  shows "\<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow> P x ([(x,Tm U)] @ H)"
proof (intro allI impI)
  fix x assume L: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
  have "erase_context ([(x,Tm U)] @ H) = [(x,Tm A)] @ G" by (simp add: e erased)
  then show "P x ([(x,Tm U)] @ H)" by (rule IH[rule_format, OF L, THEN conjunct2, rule_format, OF _ An_ConsTm[OF ctx U fresh]])
qed

lemma annotation_co_extension:
  assumes IH: "\<forall>x. x |\<notin>| L \<longrightarrow> Q x \<and> (\<forall>H. erase_context H = [(x,Co p)] @ G \<longrightarrow>
      AnnCtx H \<longrightarrow> P x H)"
    and erased: "erase_context H = G" and ctx: "AnnCtx H" and q: "AnnPropWff H q" and e: "erase_constraint q = p"
  shows "\<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow> P x ([(x,Co q)] @ H)"
proof (intro allI impI)
  fix x assume L: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
  have "erase_context ([(x,Co q)] @ H) = [(x,Co p)] @ G" by (simp add: e erased)
  then show "P x ([(x,Co q)] @ H)" by (rule IH[rule_format, OF L, THEN conjunct2, rule_format, OF _ An_ConsCo[OF ctx q fresh]])
qed

lemma annotation_induction:
  "PropWff G1 p \<Longrightarrow> \<forall>H. erase_context H = G1 \<longrightarrow> AnnCtx H \<longrightarrow> proposition_annotation H p"
  "Typing G2 a A \<Longrightarrow> \<forall>H. erase_context H = G2 \<longrightarrow> AnnCtx H \<longrightarrow> typing_annotation H a A"
  "Iso G3 D3 p1 p2 \<Longrightarrow> \<forall>H. erase_context H = G3 \<longrightarrow> AnnCtx H \<longrightarrow> isomorphism_annotation H D3 p1 p2"
  "DefEq G4 D4 a4 b4 A4 \<Longrightarrow>
    \<forall>H. erase_context H = G4 \<longrightarrow> AnnCtx H \<longrightarrow> equality_annotation H D4 a4 b4 A4"
  "Ctx G5 \<Longrightarrow> True"
proof (induction G1 p and G2 a A and G3 D3 p1 p2 and G4 D4 a4 b4 A4 and G5
       rule: PropWff_Typing_Iso_DefEq_Ctx.inducts)
  case (E_Wff G a A b)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "proposition_annotation H (Eq a b A)"
      by (rule annotation_wff[OF E_Wff.IH(1)[rule_format, OF e ctx] E_Wff.IH(2)[rule_format, OF e ctx]])
  qed
next
  case (E_Star G)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "typing_annotation H a_Star a_Star"
      by (rule annotation_star[OF ctx])
  qed
next
  case (E_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have bind: "binds x (Tm A) (erase_context H)" using e E_Var.hyps(2) by simp
    show "typing_annotation H (a_Var_f x) A"
      by (rule annotation_variable[OF ctx bind])
  qed
next
  case (E_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    obtain U where domain: "AnnTyping H U a_Star" and er: "erase_tm U = A"
      using E_Pi.IH(2)[rule_format, OF e ctx] by (elim annotation_of_kindE) blast
    note opened = annotation_tm_extension[OF E_Pi.IH(1) e ctx domain er]
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> (\<exists>W.
      erase_tm W = open_tm_wrt_tm B (a_Var_f x) \<and> AnnTyping ([(x,Tm U)] @ H) W a_Star)"
          proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
      have L: "x |\<notin>| L" and H: "x |\<notin>| ctx_dom H" using fresh by simp_all
      from opened[rule_format, OF L H] show "\<exists>W. erase_tm W = open_tm_wrt_tm B (a_Var_f x) \<and> AnnTyping ([(x,Tm U)] @ H) W a_Star"
        by (elim annotation_of_kindE) blast
    qed
    obtain a0 where erasure: "erase_tm a0 = a_Pi rho A B" and typed: "AnnTyping H a0 a_Star"
      using annotation_tm_product[OF ctx domain er body] by blast
    show "typing_annotation H (a_Pi rho A B) a_Star"
      by (rule typing_annotationI[OF erasure _ typed]) simp
  qed
next
  case (E_Abs L A G a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    obtain U where domain: "AnnTyping H U a_Star" and er: "erase_tm U = A"
      using E_Abs.IH(2)[rule_format, OF e ctx] by (elim annotation_of_kindE) blast
    note opened = annotation_tm_extension[OF E_Abs.IH(1) e ctx domain er]
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      typing_annotation ([(x,Tm U)] @ H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      using opened by simp
    show "typing_annotation H (a_UAbs rho a) (a_Pi rho A B)"
      by (rule annotation_tm_abstraction[OF ctx domain er body ann_restrict_names[OF E_Abs.hyps(2), where M="ctx_dom H"]])
  qed
next
  case (E_App G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "typing_annotation H (a_App b Rel a) (open_tm_wrt_tm B a)"
      using annotation_applications[where rho=Rel, OF E_App.IH(1)[rule_format, OF e ctx] E_App.IH(2)[rule_format, OF e ctx]] by simp
  qed
next
  case (E_IApp G b A B a)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "typing_annotation H (a_App b Irrel a_Bullet) (open_tm_wrt_tm B a)"
      using annotation_applications[where rho=Irrel, OF E_IApp.IH(1)[rule_format, OF e ctx] E_IApp.IH(2)[rule_format, OF e ctx]] by simp
  qed
next
  case (E_Conv G a A B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have dom: "ctx_dom G = ctx_dom H" using erase_context_simps(3)[of H] e by metis
    show "typing_annotation H a B"
      by (rule annotation_conversion[OF E_Conv.IH(1)[rule_format, OF e ctx] E_Conv.IH(2)[rule_format, OF e ctx, unfolded dom]])
  qed
next
  case (E_CPi L phi G B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    obtain q where domain: "AnnPropWff H q" and er: "erase_constraint q = phi"
      using E_CPi.IH(2)[rule_format, OF e ctx] by (elim exE) blast
    note opened = annotation_co_extension[OF E_CPi.IH(1) e ctx domain er]
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> (\<exists>W.
      erase_tm W = open_tm_wrt_co B (g_Var_f x) \<and> AnnTyping ([(x,Co q)] @ H) W a_Star)"
          proof (intro allI impI)
      fix x assume fresh: "x |\<notin>| (L |\<union>| ctx_dom H)"
      have L: "x |\<notin>| L" and H: "x |\<notin>| ctx_dom H" using fresh by simp_all
      from opened[rule_format, OF L H] show "\<exists>W. erase_tm W = open_tm_wrt_co B (g_Var_f x) \<and> AnnTyping ([(x,Co q)] @ H) W a_Star"
        by (elim annotation_of_kindE) blast
    qed
    obtain a0 where erasure: "erase_tm a0 = a_CPi phi B" and typed: "AnnTyping H a0 a_Star"
      using annotation_co_product[OF ctx domain er body] by blast
    show "typing_annotation H (a_CPi phi B) a_Star"
      by (rule typing_annotationI[OF erasure _ typed]) simp
  qed
next
  case (E_CAbs L phi G a B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    obtain q where domain: "AnnPropWff H q" and er: "erase_constraint q = phi"
      using E_CAbs.IH(2)[rule_format, OF e ctx] by (elim exE) blast
    note opened = annotation_co_extension[OF E_CAbs.IH(1) e ctx domain er]
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow>
      typing_annotation ([(x,Co q)] @ H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
      using opened by simp
    show "typing_annotation H (a_UCAbs a) (a_CPi phi B)"
      by (rule annotation_co_abstraction[OF ctx domain er body])
  qed
next
  case (E_CApp G a1 a b A B1)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have dom: "ctx_dom G = ctx_dom H" using erase_context_simps(3)[of H] e by metis
    show "typing_annotation H (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv)"
      by (rule annotation_co_app[OF E_CApp.IH(1)[rule_format, OF e ctx] E_CApp.IH(2)[rule_format, OF e ctx, unfolded dom]])
  qed
next
  case (E_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "typing_annotation H (a_Fam F) A"
      by (rule annotation_fam[OF ctx E_Fam.hyps(2)])
  qed
next
  case (E_PropCong G D A1 A2 A B1 B2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "isomorphism_annotation H D (Eq A1 B1 A) (Eq A2 B2 A)"
      by (rule annotation_prop_cong[OF E_PropCong.IH(1)[rule_format, OF e ctx] E_PropCong.IH(2)[rule_format, OF e ctx]])
  qed
next
  case (E_IsoConv G D A B A1 A2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "isomorphism_annotation H D (Eq A1 A2 A) (Eq A1 A2 B)"
      by (rule annotation_iso_conv[OF E_IsoConv.IH(1)[rule_format, OF e ctx] E_IsoConv.IH(2)[rule_format, OF e ctx] E_IsoConv.IH(3)[rule_format, OF e ctx]])
  qed
next
  case (E_CPiFst G D phi1 B1 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "isomorphism_annotation H D phi1 phi2"
      by (rule annotation_cpi_fst[OF E_CPiFst.IH(1)[rule_format, OF e ctx]])
  qed
next
  case (E_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have bind: "binds c (Co (Eq a b A)) (erase_context H)" using e E_Assn.hyps(2) by simp
    show "equality_annotation H D a b A"
      by (rule annotation_assumption[OF ctx bind E_Assn.hyps(3)])
  qed
next
  case (E_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D a a A"
      by (rule annotation_refl[OF E_Refl.IH(1)[rule_format, OF e ctx]])
  qed
next
  case (E_Sym G D b a A)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D a b A"
      by (rule annotation_sym[OF E_Sym.IH(1)[rule_format, OF e ctx]])
  qed
next
  case (E_Trans G D a a1 A b)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D a b A"
      by (rule annotation_trans[OF E_Trans.IH(1)[rule_format, OF e ctx] E_Trans.IH(2)[rule_format, OF e ctx]])
  qed
next
  case (E_Beta G a1 B a2 D)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D a1 a2 B"
      by (rule annotation_beta[OF E_Beta.IH(1)[rule_format, OF e ctx] E_Beta.IH(2)[rule_format, OF e ctx] E_Beta.hyps(3)])
  qed
next
  case (E_PiCong G D A1 A2 L B1 B2 rho)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have body: "\<And>U. AnnTyping H U a_Star \<Longrightarrow> erase_tm U = A1 \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Tm U)] @ H) D (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star"
      by (rule annotation_tm_extension[OF E_PiCong.IH(2) e ctx])
    show "equality_annotation H D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star"
      by (rule annotation_pi_cong[OF ctx E_PiCong.IH(1)[rule_format, OF e ctx] body])
  qed
next
  case (E_AbsCong L A1 G D b1 b2 B rho)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have body: "\<And>U. AnnTyping H U a_Star \<Longrightarrow> erase_tm U = A1 \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Tm U)] @ H) D (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      by (rule annotation_tm_extension[OF E_AbsCong.IH(1) e ctx])
    show "equality_annotation H D (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B)"
      by (rule annotation_abs_cong[OF ctx E_AbsCong.IH(2)[rule_format, OF e ctx] E_AbsCong.hyps(2,3) body])
  qed
next
  case (E_AppCong G D a1 b1 A B a2 b2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D (a_App a1 Rel a2) (a_App b1 Rel b2) (open_tm_wrt_tm B a2)"
      using annotation_app_cong[where rho=Rel, OF E_AppCong.IH(1)[rule_format, OF e ctx] E_AppCong.IH(2)[rule_format, OF e ctx]] by simp
  qed
next
  case (E_IAppCong G D a1 b1 A B a)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    note arg = annotation_refl[OF E_IAppCong.IH(2)[rule_format, OF e ctx], where D=D]
    show "equality_annotation H D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet) (open_tm_wrt_tm B a)"
      using annotation_app_cong[where rho=Irrel, OF E_IAppCong.IH(1)[rule_format, OF e ctx] arg] by simp
  qed
next
  case (E_PiFst G D rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D A1 A2 a_Star"
      by (rule annotation_pi_fst[OF E_PiFst.IH(1)[rule_format, OF e ctx]])
  qed
next
  case (E_PiSnd G D rho A1 B1 A2 B2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star"
      by (rule annotation_pi_snd[OF E_PiSnd.IH(1)[rule_format, OF e ctx] E_PiSnd.IH(2)[rule_format, OF e ctx]])
  qed
next
  case (E_CPiCong G D phi1 phi2 L A B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have body: "\<And>q. AnnPropWff H q \<Longrightarrow> erase_constraint q = phi1 \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Co q)] @ H) D (open_tm_wrt_co A (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) a_Star"
      by (rule annotation_co_extension[OF E_CPiCong.IH(2) e ctx])
    show "equality_annotation H D (a_CPi phi1 A) (a_CPi phi2 B) a_Star"
      by (rule annotation_cpi_cong[OF ctx E_CPiCong.IH(1)[rule_format, OF e ctx] body])
  qed
next
  case (E_CAbsCong L phi1 G D a b B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have body: "\<And>q. AnnPropWff H q \<Longrightarrow> erase_constraint q = phi1 \<Longrightarrow>
      \<forall>x. x |\<notin>| L \<longrightarrow> x |\<notin>| ctx_dom H \<longrightarrow>
      equality_annotation ([(x,Co q)] @ H) D (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
      by (rule annotation_co_extension[OF E_CAbsCong.IH(1) e ctx])
    show "equality_annotation H D (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B)"
      by (rule annotation_cabs_cong[OF ctx E_CAbsCong.IH(2)[rule_format, OF e ctx] body])
  qed
next
  case (E_CAppCong G D a1 b1 a b A B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have dom: "ctx_dom G = ctx_dom H" using erase_context_simps(3)[of H] e by metis
    show "equality_annotation H D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv)"
      by (rule annotation_co_app_cong[OF E_CAppCong.IH(1)[rule_format, OF e ctx] E_CAppCong.IH(2)[rule_format, OF e ctx, unfolded dom]])
  qed
next
  case (E_CPiSnd G D a1 a2 A B1 a1' a2' A' B2)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have dom: "ctx_dom G = ctx_dom H" using erase_context_simps(3)[of H] e by metis
    show "equality_annotation H D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star"
      by (rule annotation_cpi_snd[OF E_CPiSnd.IH(1)[rule_format, OF e ctx] E_CPiSnd.IH(2)[rule_format, OF e ctx, unfolded dom] E_CPiSnd.IH(3)[rule_format, OF e ctx, unfolded dom]])
  qed
next
  case (E_Cast G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D a' b' A'"
      by (rule annotation_cast[OF E_Cast.IH(1)[rule_format, OF e ctx] E_Cast.IH(2)[rule_format, OF e ctx]])
  qed
next
  case (E_EqConv G D a b A B)
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    have dom: "ctx_dom G = ctx_dom H" using erase_context_simps(3)[of H] e by metis
    show "equality_annotation H D a b B"
      by (rule annotation_eq_conv[OF E_EqConv.IH(1)[rule_format, OF e ctx] E_EqConv.IH(2)[rule_format, OF e ctx, unfolded dom]])
  qed
next
  case (E_IsoSnd G D a b A a' b' A')
  show ?case
  proof (intro allI impI)
    fix H assume e: "erase_context H = G" and ctx: "AnnCtx H"
    show "equality_annotation H D A A' a_Star"
      by (rule annotation_iso_snd[OF E_IsoSnd.IH(1)[rule_format, OF e ctx]])
  qed
next
  case E_Empty
  show ?case by simp
next
  case (E_ConsTm G A x)
  show ?case by simp
next
  case (E_ConsCo G phi c)
  show ?case by simp
qed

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
  by (fast intro: annotation_induction(1-4)[rule_format])

end
