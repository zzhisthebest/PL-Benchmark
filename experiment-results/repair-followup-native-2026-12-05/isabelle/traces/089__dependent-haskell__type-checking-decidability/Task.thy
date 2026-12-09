theory Task
  imports Main "HOL-Library.FSet"
  keywords "inductive_rules" :: thy_defn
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


fun erase_csort where "erase_csort (Cs a) = Cs (erase_tm a)" | "erase_csort (Ax a A) = Ax (erase_tm a) (erase_tm A)"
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
local
  fun add_rules {quiet_mode, verbose, alt_name, coind, no_elim, no_ind = _, skip_mono} =
    Inductive.add_ind_def
      {quiet_mode = quiet_mode, verbose = verbose, alt_name = alt_name, coind = coind,
       no_elim = no_elim, no_ind = true, skip_mono = skip_mono}
in
  val _ =
    Outer_Syntax.local_theory \<^command_keyword>\<open>inductive_rules\<close>
      "define an inductive predicate and derive its introduction and elimination rules"
      (Inductive.gen_ind_decl add_rules false)
end
\<close>

inductive_rules RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"

lemma RhoCheck_induct [consumes 1, case_names Rho_Rel Rho_IrrRel]:
  assumes "RhoCheck r x a"
    and "\<And>x a. True \<Longrightarrow> P Rel x a"
    and "\<And>x a. x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> P Irrel x a"
  shows "P r x a"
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


section \<open>Availability and context weakening\<close>

lemma availability_mono:
  "AnnPropWff G p \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> True"
  "AnnIso G D g p q \<Longrightarrow> \<forall>E. D |\<subseteq>| E \<longrightarrow> AnnIso G E g p q"
  "AnnDefEq G D g a b \<Longrightarrow> \<forall>E. D |\<subseteq>| E \<longrightarrow> AnnDefEq G E g a b"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Wff
  then show ?case by simp
next
  case An_Star
  then show ?case by simp
next
  case An_Var
  then show ?case by simp
next
  case An_Pi
  then show ?case by simp
next
  case An_Abs
  then show ?case by simp
next
  case An_App
  then show ?case by simp
next
  case An_Conv
  then show ?case by simp
next
  case An_CPi
  then show ?case by simp
next
  case An_CAbs
  then show ?case by simp
next
  case An_CApp
  then show ?case by simp
next
  case An_Fam
  then show ?case by simp
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnIso G E (g_EqCong g1 A g2) (Eq A1 B1 A) (Eq A2 B2 A)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PropCong[of G E g1 A1 A2 g2 B1 B2 A, simplified])
      using An_PropCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnIso G E (g_CPiFst g) phi1 phi2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiFst[of G E g phi1 A2 phi2 B2, simplified])
      using An_CPiFst sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnIso G E (g_Sym g) phi2 phi1"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSym[of G E g phi1 phi2, simplified])
      using An_IsoSym sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnIso G E (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) (Eq a1 a2 A) (Eq a1' a2' B)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoConv[of G E g A B a1 a2 a1' a2', simplified])
      using An_IsoConv sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Var_f c) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Assn[of G c a b A E, simplified])
      using An_Assn sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Refl a) a a"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Refl[of G a A E, simplified])
      using An_Refl sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Refl2 a b g) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_EraseEq[of G a A b B g E, simplified])
      using An_EraseEq sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Sym g) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Sym[of G b B a A g1 E g, simplified])
      using An_Sym sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Trans g1 g2) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Trans[of G E g1 a a1 g2 b A A1 g3, simplified])
      using An_Trans sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Beta a1 a2) a1 a2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Beta[of G a1 B0 a2 B1 E, simplified])
      using An_Beta sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiCong[of G E g1 A1 A2 L g2 B1 B2 B3 rho, simplified])
      using An_PiCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AbsCong[of G E g1 A1 A2 L g2 b1 b2 b3 rho B, simplified])
      using An_AbsCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AppCong[of G E g1 a1 b1 g2 a2 b2 rho A B g3, simplified])
      using An_AppCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_PiFst g) A1 A2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiFst[of G E g rho A1 B1 A2 B2, simplified])
      using An_PiFst sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_PiSnd g1 g2) (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiSnd[of G E g1 rho A1 B1 A2 B2 g2 a1 a2, simplified])
      using An_PiSnd sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_CPiCong g1 g3) (a_CPi phi1 B1) (a_CPi phi2 B3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiCong[of G E g1 phi1 phi2 L g3 B1 B2 B3, simplified])
      using An_CPiCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_CAbsCong g1 g3 g4) (a_CAbs phi1 a1) (a_CAbs phi2 a3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbsCong[of G E g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4, simplified])
      using An_CAbsCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAppCong[of G E g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4, simplified])
      using An_CAppCong sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_CPiSnd g1 g2 g3) (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiSnd[of G E g1 a a' A B1 b b' B B2 g2 g3, simplified])
      using An_CPiSnd sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_Cast g1 g2) b b'"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Cast[of G E g1 a a' g2 A b b' B, simplified])
      using An_Cast sub by (fastforce dest: fsubsetD)+
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix E
    assume sub: "D |\<subseteq>| E"
    show "AnnDefEq G E (g_IsoSnd g) A B"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSnd[of G E g a a' A b b' B, simplified])
      using An_IsoSnd sub by (fastforce dest: fsubsetD)+
  qed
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

declare fset_of_list_map [simp del]

definition ctx_extends :: "f_ctx \<Rightarrow> f_ctx \<Rightarrow> bool" where
  "ctx_extends G H \<longleftrightarrow> set G \<subseteq> set H \<and> AnnCtx H"

lemma ctx_extends_ctx: "ctx_extends G H \<Longrightarrow> AnnCtx H"
  by (simp add: ctx_extends_def)

lemma ctx_extends_binds:
  "ctx_extends G H \<Longrightarrow> binds x s G \<Longrightarrow> binds x s H"
  by (auto simp: ctx_extends_def)

lemma ctx_extends_dom:
  "ctx_extends G H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  by (auto simp: ctx_extends_def fsubset_iff fset_of_list_elem intro: image_mono)

lemma ctx_extends_tm:
  "ctx_extends G H \<Longrightarrow> AnnTyping H A a_Star \<Longrightarrow> x |\<notin>| ctx_dom H
   \<Longrightarrow> ctx_extends ((x,Tm A)#G) ((x,Tm A)#H)"
  by (auto simp: ctx_extends_def intro!: An_ConsTm[simplified])

lemma ctx_extends_co:
  "ctx_extends G H \<Longrightarrow> AnnPropWff H p \<Longrightarrow> x |\<notin>| ctx_dom H
   \<Longrightarrow> ctx_extends ((x,Co p)#G) ((x,Co p)#H)"
  by (auto simp: ctx_extends_def intro!: An_ConsCo[simplified])

inductive_cases AnnTyping_PiE: "AnnTyping G (a_Pi r A B) T"
inductive_cases AnnTyping_CPiE: "AnnTyping G (a_CPi p B) T"
inductive_cases AnnTyping_CAbsE: "AnnTyping G (a_CAbs p a) T"

lemma Ann_weak:
  "AnnPropWff G p \<Longrightarrow> \<forall>H. ctx_extends G H \<longrightarrow> AnnPropWff H p"
  "AnnTyping G a A \<Longrightarrow> \<forall>H. ctx_extends G H \<longrightarrow> AnnTyping H a A"
  "AnnIso G D g p q \<Longrightarrow>
    \<forall>H E. ctx_extends G H \<longrightarrow> D |\<subseteq>| E \<longrightarrow> AnnIso H E g p q"
  "AnnDefEq G D g a b \<Longrightarrow>
    \<forall>H E. ctx_extends G H \<longrightarrow> D |\<subseteq>| E \<longrightarrow> AnnDefEq H E g a b"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    show "AnnPropWff H (Eq a b A)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Wff[of H a A b B, simplified])
      using An_Wff ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Star G)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    show "AnnTyping H a_Star a_Star"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Star[of H, simplified])
      using An_Star ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    show "AnnTyping H (a_Var_f x) A"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Var[of H x A, simplified])
      using An_Var ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have W: "AnnTyping H A a_Star" using An_Pi ext by (blast)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Tm A)#G) ((x,Tm A)#H)"
      by (rule ctx_extends_tm[OF ext W])
    show "AnnTyping H (a_Pi rho A B) a_Star"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Pi[of "L |\<union>| ctx_dom H" A H B rho, simplified])
      using An_Pi ext body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have W: "AnnTyping H A a_Star" using An_Abs ext by (blast)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Tm A)#G) ((x,Tm A)#H)"
      by (rule ctx_extends_tm[OF ext W])
    show "AnnTyping H (a_Abs rho A a) (a_Pi rho A B)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Abs[of H A "L |\<union>| ctx_dom H" a B rho, simplified])
      using An_Abs ext body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    show "AnnTyping H (a_App b rho a) (open_tm_wrt_tm B a)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_App[of H b rho A B a, simplified])
      using An_App ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnTyping H (a_Conv a g) B"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Conv[of H a A g B, simplified])
      using An_Conv ext dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have W: "AnnPropWff H phi" using An_CPi ext by (blast)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Co phi)#G) ((x,Co phi)#H)"
      by (rule ctx_extends_co[OF ext W])
    show "AnnTyping H (a_CPi phi B) a_Star"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPi[of H phi "L |\<union>| ctx_dom H" B, simplified])
      using An_CPi ext body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have W: "AnnPropWff H phi" using An_CAbs ext by (blast)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Co phi)#G) ((x,Co phi)#H)"
      by (rule ctx_extends_co[OF ext W])
    show "AnnTyping H (a_CAbs phi a) (a_CPi phi B)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbs[of H phi "L |\<union>| ctx_dom H" a B, simplified])
      using An_CAbs ext body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnTyping H (a_CApp a1 g) (open_tm_wrt_co B g)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CApp[of H a1 a b A1 B g, simplified])
      using An_CApp ext dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H
    assume ext: "ctx_extends G H"
    show "AnnTyping H (a_Fam F) A"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Fam[of H F a A, simplified])
      using An_Fam ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnIso H E (g_EqCong g1 A g2) (Eq A1 B1 A) (Eq A2 B2 A)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PropCong[of H E g1 A1 A2 g2 B1 B2 A, simplified])
      using An_PropCong ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnIso H E (g_CPiFst g) phi1 phi2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiFst[of H E g phi1 A2 phi2 B2, simplified])
      using An_CPiFst ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnIso H E (g_Sym g) phi2 phi1"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSym[of H E g phi1 phi2, simplified])
      using An_IsoSym ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnIso H E (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) (Eq a1 a2 A) (Eq a1' a2' B)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoConv[of H E g A B a1 a2 a1' a2', simplified])
      using An_IsoConv ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_Var_f c) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Assn[of H c a b A E, simplified])
      using An_Assn ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_Refl a) a a"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Refl[of H a A E, simplified])
      using An_Refl ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_Refl2 a b g) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_EraseEq[of H a A b B g E, simplified])
      using An_EraseEq ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_Sym g) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Sym[of H b B a A g1 E g, simplified])
      using An_Sym ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_Trans g1 g2) a b"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Trans[of H E g1 a a1 g2 b A A1 g3, simplified])
      using An_Trans ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_Beta a1 a2) a1 a2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Beta[of H a1 B0 a2 B1 E, simplified])
      using An_Beta ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have W: "AnnTyping H A1 a_Star" using An_PiCong ext by (blast elim: AnnTyping_PiE)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Tm A1)#G) ((x,Tm A1)#H)"
      by (rule ctx_extends_tm[OF ext W])
    show "AnnDefEq H E (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiCong[of H E g1 A1 A2 "L |\<union>| ctx_dom H" g2 B1 B2 B3 rho, simplified])
      using An_PiCong ext sub body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have W: "AnnTyping H A1 a_Star" using An_AbsCong ext by (blast)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Tm A1)#G) ((x,Tm A1)#H)"
      by (rule ctx_extends_tm[OF ext W])
    show "AnnDefEq H E (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AbsCong[of H E g1 A1 A2 "L |\<union>| ctx_dom H" g2 b1 b2 b3 rho B, simplified])
      using An_AbsCong ext sub body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AppCong[of H E g1 a1 b1 g2 a2 b2 rho A B g3, simplified])
      using An_AppCong ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_PiFst g) A1 A2"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiFst[of H E g rho A1 B1 A2 B2, simplified])
      using An_PiFst ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_PiSnd g1 g2) (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiSnd[of H E g1 rho A1 B1 A2 B2 g2 a1 a2, simplified])
      using An_PiSnd ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have W: "AnnPropWff H phi1" using An_CPiCong ext by (blast elim: AnnTyping_CPiE)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Co phi1)#G) ((x,Co phi1)#H)"
      by (rule ctx_extends_co[OF ext W])
    show "AnnDefEq H E (g_CPiCong g1 g3) (a_CPi phi1 B1) (a_CPi phi2 B3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiCong[of H E g1 phi1 phi2 "L |\<union>| ctx_dom H" g3 B1 B2 B3, simplified])
      using An_CPiCong ext sub body_ext by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    have W: "AnnPropWff H phi1" using An_CAbsCong ext by (blast elim: AnnTyping_CAbsE)
    have body_ext: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> ctx_extends ((x,Co phi1)#G) ((x,Co phi1)#H)"
      by (rule ctx_extends_co[OF ext W])
    show "AnnDefEq H E (g_CAbsCong g1 g3 g4) (a_CAbs phi1 a1) (a_CAbs phi2 a3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbsCong[of H E g1 phi1 phi2 "L |\<union>| ctx_dom H" g3 a1 a2 a3 B1 B B2 g4, simplified])
      using An_CAbsCong ext sub body_ext dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAppCong[of H E g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4, simplified])
      using An_CAppCong ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    have dom: "ctx_dom G |\<subseteq>| ctx_dom H" by (rule ctx_extends_dom[OF ext])
    show "AnnDefEq H E (g_CPiSnd g1 g2 g3) (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiSnd[of H E g1 a a' A B1 b b' B B2 g2 g3, simplified])
      using An_CPiSnd ext sub dom by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_Cast g1 g2) b b'"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Cast[of H E g1 a a' g2 A b b' B, simplified])
      using An_Cast ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume ext: "ctx_extends G H" and sub: "D |\<subseteq>| E"
    show "AnnDefEq H E (g_IsoSnd g) A B"
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSnd[of H E g a a' A b b' B, simplified])
      using An_IsoSnd ext sub by (fastforce intro: ctx_extends_ctx ctx_extends_binds)+
  qed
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

section \<open>Opening and substitution of syntax\<close>

fun scoped_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool"
and scoped_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool"
and scoped_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool"
and scoped_prop :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "scoped_tm m n a_Star = True"
| "scoped_tm m n (a_Var_b a) = (a < m)"
| "scoped_tm m n (a_Var_f a) = True"
| "scoped_tm m n (a_Abs a b c) = (scoped_tm m n b \<and> scoped_tm (Suc m) n c)"
| "scoped_tm m n (a_UAbs a b) = (scoped_tm (Suc m) n b)"
| "scoped_tm m n (a_App a b c) = (scoped_tm m n a \<and> scoped_tm m n c)"
| "scoped_tm m n (a_Fam a) = True"
| "scoped_tm m n (a_Const a) = True"
| "scoped_tm m n (a_Pi a b c) = (scoped_tm m n b \<and> scoped_tm (Suc m) n c)"
| "scoped_tm m n (a_Conv a b) = (scoped_tm m n a \<and> scoped_co m n b)"
| "scoped_tm m n (a_CPi a b) = (scoped_prop m n a \<and> scoped_tm m (Suc n) b)"
| "scoped_tm m n (a_CAbs a b) = (scoped_prop m n a \<and> scoped_tm m (Suc n) b)"
| "scoped_tm m n (a_UCAbs a) = (scoped_tm m (Suc n) a)"
| "scoped_tm m n (a_CApp a b) = (scoped_tm m n a \<and> scoped_co m n b)"
| "scoped_tm m n a_Bullet = True"
| "scoped_tm m n (a_DataCon a) = True"
| "scoped_tm m n (a_Case a b) = (scoped_tm m n a \<and> scoped_brs m n b)"
| "scoped_brs m n br_None = True"
| "scoped_brs m n (br_One a b c) = (scoped_tm m n b \<and> scoped_brs m n c)"
| "scoped_co m n g_Triv = True"
| "scoped_co m n (g_Var_b a) = (a < n)"
| "scoped_co m n (g_Var_f a) = True"
| "scoped_co m n (g_Beta a b) = (scoped_tm m n a \<and> scoped_tm m n b)"
| "scoped_co m n (g_Refl a) = (scoped_tm m n a)"
| "scoped_co m n (g_Refl2 a b c) = (scoped_tm m n a \<and> scoped_tm m n b \<and> scoped_co m n c)"
| "scoped_co m n (g_Sym a) = (scoped_co m n a)"
| "scoped_co m n (g_Trans a b) = (scoped_co m n a \<and> scoped_co m n b)"
| "scoped_co m n (g_PiCong a b c) = (scoped_co m n b \<and> scoped_co (Suc m) n c)"
| "scoped_co m n (g_AbsCong a b c) = (scoped_co m n b \<and> scoped_co (Suc m) n c)"
| "scoped_co m n (g_AppCong a b c) = (scoped_co m n a \<and> scoped_co m n c)"
| "scoped_co m n (g_PiFst a) = (scoped_co m n a)"
| "scoped_co m n (g_CPiFst a) = (scoped_co m n a)"
| "scoped_co m n (g_IsoSnd a) = (scoped_co m n a)"
| "scoped_co m n (g_PiSnd a b) = (scoped_co m n a \<and> scoped_co m n b)"
| "scoped_co m n (g_CPiCong a b) = (scoped_co m n a \<and> scoped_co m (Suc n) b)"
| "scoped_co m n (g_CAbsCong a b c) = (scoped_co m n a \<and> scoped_co m (Suc n) b \<and> scoped_co m n c)"
| "scoped_co m n (g_CAppCong a b c) = (scoped_co m n a \<and> scoped_co m n b \<and> scoped_co m n c)"
| "scoped_co m n (g_CPiSnd a b c) = (scoped_co m n a \<and> scoped_co m n b \<and> scoped_co m n c)"
| "scoped_co m n (g_Cast a b) = (scoped_co m n a \<and> scoped_co m n b)"
| "scoped_co m n (g_EqCong a b c) = (scoped_co m n a \<and> scoped_tm m n b \<and> scoped_co m n c)"
| "scoped_co m n (g_IsoConv a b c) = (scoped_prop m n a \<and> scoped_prop m n b \<and> scoped_co m n c)"
| "scoped_co m n (g_Eta a) = (scoped_tm m n a)"
| "scoped_co m n (g_Left a b) = (scoped_co m n a \<and> scoped_co m n b)"
| "scoped_co m n (g_Right a b) = (scoped_co m n a \<and> scoped_co m n b)"
| "scoped_prop m n (Eq a b c) = (scoped_tm m n a \<and> scoped_tm m n b \<and> scoped_tm m n c)"

fun subst_tm :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> tm \<Rightarrow> tm"
and subst_brs :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> brs \<Rightarrow> brs"
and subst_co :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> co \<Rightarrow> co"
and subst_prop :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "subst_tm f h a_Star = a_Star"
| "subst_tm f h (a_Var_b a) = a_Var_b a"
| "subst_tm f h (a_Var_f a) = f a"
| "subst_tm f h (a_Abs a b c) = a_Abs a (subst_tm f h b) (subst_tm f h c)"
| "subst_tm f h (a_UAbs a b) = a_UAbs a (subst_tm f h b)"
| "subst_tm f h (a_App a b c) = a_App (subst_tm f h a) b (subst_tm f h c)"
| "subst_tm f h (a_Fam a) = a_Fam a"
| "subst_tm f h (a_Const a) = a_Const a"
| "subst_tm f h (a_Pi a b c) = a_Pi a (subst_tm f h b) (subst_tm f h c)"
| "subst_tm f h (a_Conv a b) = a_Conv (subst_tm f h a) (subst_co f h b)"
| "subst_tm f h (a_CPi a b) = a_CPi (subst_prop f h a) (subst_tm f h b)"
| "subst_tm f h (a_CAbs a b) = a_CAbs (subst_prop f h a) (subst_tm f h b)"
| "subst_tm f h (a_UCAbs a) = a_UCAbs (subst_tm f h a)"
| "subst_tm f h (a_CApp a b) = a_CApp (subst_tm f h a) (subst_co f h b)"
| "subst_tm f h a_Bullet = a_Bullet"
| "subst_tm f h (a_DataCon a) = a_DataCon a"
| "subst_tm f h (a_Case a b) = a_Case (subst_tm f h a) (subst_brs f h b)"
| "subst_brs f h br_None = br_None"
| "subst_brs f h (br_One a b c) = br_One a (subst_tm f h b) (subst_brs f h c)"
| "subst_co f h g_Triv = g_Triv"
| "subst_co f h (g_Var_b a) = g_Var_b a"
| "subst_co f h (g_Var_f a) = h a"
| "subst_co f h (g_Beta a b) = g_Beta (subst_tm f h a) (subst_tm f h b)"
| "subst_co f h (g_Refl a) = g_Refl (subst_tm f h a)"
| "subst_co f h (g_Refl2 a b c) = g_Refl2 (subst_tm f h a) (subst_tm f h b) (subst_co f h c)"
| "subst_co f h (g_Sym a) = g_Sym (subst_co f h a)"
| "subst_co f h (g_Trans a b) = g_Trans (subst_co f h a) (subst_co f h b)"
| "subst_co f h (g_PiCong a b c) = g_PiCong a (subst_co f h b) (subst_co f h c)"
| "subst_co f h (g_AbsCong a b c) = g_AbsCong a (subst_co f h b) (subst_co f h c)"
| "subst_co f h (g_AppCong a b c) = g_AppCong (subst_co f h a) b (subst_co f h c)"
| "subst_co f h (g_PiFst a) = g_PiFst (subst_co f h a)"
| "subst_co f h (g_CPiFst a) = g_CPiFst (subst_co f h a)"
| "subst_co f h (g_IsoSnd a) = g_IsoSnd (subst_co f h a)"
| "subst_co f h (g_PiSnd a b) = g_PiSnd (subst_co f h a) (subst_co f h b)"
| "subst_co f h (g_CPiCong a b) = g_CPiCong (subst_co f h a) (subst_co f h b)"
| "subst_co f h (g_CAbsCong a b c) = g_CAbsCong (subst_co f h a) (subst_co f h b) (subst_co f h c)"
| "subst_co f h (g_CAppCong a b c) = g_CAppCong (subst_co f h a) (subst_co f h b) (subst_co f h c)"
| "subst_co f h (g_CPiSnd a b c) = g_CPiSnd (subst_co f h a) (subst_co f h b) (subst_co f h c)"
| "subst_co f h (g_Cast a b) = g_Cast (subst_co f h a) (subst_co f h b)"
| "subst_co f h (g_EqCong a b c) = g_EqCong (subst_co f h a) (subst_tm f h b) (subst_co f h c)"
| "subst_co f h (g_IsoConv a b c) = g_IsoConv (subst_prop f h a) (subst_prop f h b) (subst_co f h c)"
| "subst_co f h (g_Eta a) = g_Eta (subst_tm f h a)"
| "subst_co f h (g_Left a b) = g_Left (subst_co f h a) (subst_co f h b)"
| "subst_co f h (g_Right a b) = g_Right (subst_co f h a) (subst_co f h b)"
| "subst_prop f h (Eq a b c) = Eq (subst_tm f h a) (subst_tm f h b) (subst_tm f h c)"

lemma scoped_open_tm_var [simp]:
  "scoped_tm m n (open_tm_wrt_tm_rec m (a_Var_f y) a) = scoped_tm (Suc m) n a"
  "scoped_brs m n (open_brs_wrt_tm_rec m (a_Var_f y) b) = scoped_brs (Suc m) n b"
  "scoped_co m n (open_co_wrt_tm_rec m (a_Var_f y) g) = scoped_co (Suc m) n g"
  "scoped_prop m n (open_constraint_wrt_tm_rec m (a_Var_f y) p) = scoped_prop (Suc m) n p"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma size_open_tm_var [simp]:
  "size (open_tm_wrt_tm_rec d (a_Var_f y) a) = size a"
  "size (open_brs_wrt_tm_rec d (a_Var_f y) b) = size b"
  "size (open_co_wrt_tm_rec d (a_Var_f y) g) = size g"
  "size (open_constraint_wrt_tm_rec d (a_Var_f y) p) = size p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_open_tm_unchanged:
  "scoped_tm m n a \<Longrightarrow> open_tm_wrt_tm_rec m y a = a"
  "scoped_brs m n b \<Longrightarrow> open_brs_wrt_tm_rec m y b = b"
  "scoped_co m n g \<Longrightarrow> open_co_wrt_tm_rec m y g = g"
  "scoped_prop m n p \<Longrightarrow> open_constraint_wrt_tm_rec m y p = p"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_open_co_var [simp]:
  "scoped_tm m n (open_tm_wrt_co_rec n (g_Var_f y) a) = scoped_tm m (Suc n) a"
  "scoped_brs m n (open_brs_wrt_co_rec n (g_Var_f y) b) = scoped_brs m (Suc n) b"
  "scoped_co m n (open_co_wrt_co_rec n (g_Var_f y) g) = scoped_co m (Suc n) g"
  "scoped_prop m n (open_constraint_wrt_co_rec n (g_Var_f y) p) = scoped_prop m (Suc n) p"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma size_open_co_var [simp]:
  "size (open_tm_wrt_co_rec d (g_Var_f y) a) = size a"
  "size (open_brs_wrt_co_rec d (g_Var_f y) b) = size b"
  "size (open_co_wrt_co_rec d (g_Var_f y) g) = size g"
  "size (open_constraint_wrt_co_rec d (g_Var_f y) p) = size p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_open_co_unchanged:
  "scoped_tm m n a \<Longrightarrow> open_tm_wrt_co_rec n y a = a"
  "scoped_brs m n b \<Longrightarrow> open_brs_wrt_co_rec n y b = b"
  "scoped_co m n g \<Longrightarrow> open_co_wrt_co_rec n y g = g"
  "scoped_prop m n p \<Longrightarrow> open_constraint_wrt_co_rec n y p = p"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_mono:
  "scoped_tm m n a \<Longrightarrow> m \<le> j \<Longrightarrow> n \<le> k \<Longrightarrow> scoped_tm j k a"
  "scoped_brs m n b \<Longrightarrow> m \<le> j \<Longrightarrow> n \<le> k \<Longrightarrow> scoped_brs j k b"
  "scoped_co m n g \<Longrightarrow> m \<le> j \<Longrightarrow> n \<le> k \<Longrightarrow> scoped_co j k g"
  "scoped_prop m n p \<Longrightarrow> m \<le> j \<Longrightarrow> n \<le> k \<Longrightarrow> scoped_prop j k p"
  by (induct a and b and g and p arbitrary: m n j k and m n j k and m n j k and m n j k rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_open_tm_closed_unchanged:
  "scoped_tm 0 0 a \<Longrightarrow> open_tm_wrt_tm_rec d y a = a"
  "scoped_brs 0 0 b \<Longrightarrow> open_brs_wrt_tm_rec d y b = b"
  "scoped_co 0 0 g \<Longrightarrow> open_co_wrt_tm_rec d y g = g"
  "scoped_prop 0 0 p \<Longrightarrow> open_constraint_wrt_tm_rec d y p = p"
  by (meson scoped_open_tm_unchanged scoped_mono zero_le)+

lemma scoped_open_co_closed_unchanged:
  "scoped_tm 0 0 a \<Longrightarrow> open_tm_wrt_co_rec d y a = a"
  "scoped_brs 0 0 b \<Longrightarrow> open_brs_wrt_co_rec d y b = b"
  "scoped_co 0 0 g \<Longrightarrow> open_co_wrt_co_rec d y g = g"
  "scoped_prop 0 0 p \<Longrightarrow> open_constraint_wrt_co_rec d y p = p"
  by (meson scoped_open_co_unchanged scoped_mono zero_le)+

definition closed_subst :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> bool" where
  "closed_subst f h \<longleftrightarrow> (\<forall>x. scoped_tm 0 0 (f x) \<and> scoped_co 0 0 (h x))"

lemma closed_subst_images:
  "closed_subst f h \<Longrightarrow> scoped_tm m n (f x)"
  "closed_subst f h \<Longrightarrow> scoped_co m n (h x)"
  unfolding closed_subst_def using scoped_mono by fastforce+

lemma scoped_subst:
  "closed_subst f h \<Longrightarrow> scoped_tm m n a \<Longrightarrow> scoped_tm m n (subst_tm f h a)"
  "closed_subst f h \<Longrightarrow> scoped_brs m n b \<Longrightarrow> scoped_brs m n (subst_brs f h b)"
  "closed_subst f h \<Longrightarrow> scoped_co m n g \<Longrightarrow> scoped_co m n (subst_co f h g)"
  "closed_subst f h \<Longrightarrow> scoped_prop m n p \<Longrightarrow> scoped_prop m n (subst_prop f h p)"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: closed_subst_images)

lemma subst_open_tm:
  "closed_subst f h \<Longrightarrow> subst_tm f h (open_tm_wrt_tm_rec d u a) = open_tm_wrt_tm_rec d (subst_tm f h u) (subst_tm f h a)"
  "closed_subst f h \<Longrightarrow> subst_brs f h (open_brs_wrt_tm_rec d u b) = open_brs_wrt_tm_rec d (subst_tm f h u) (subst_brs f h b)"
  "closed_subst f h \<Longrightarrow> subst_co f h (open_co_wrt_tm_rec d u g) = open_co_wrt_tm_rec d (subst_tm f h u) (subst_co f h g)"
  "closed_subst f h \<Longrightarrow> subst_prop f h (open_constraint_wrt_tm_rec d u p) = open_constraint_wrt_tm_rec d (subst_tm f h u) (subst_prop f h p)"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scoped_open_tm_closed_unchanged[symmetric] closed_subst_images)

lemma subst_open_co:
  "closed_subst f h \<Longrightarrow> subst_tm f h (open_tm_wrt_co_rec d u a) = open_tm_wrt_co_rec d (subst_co f h u) (subst_tm f h a)"
  "closed_subst f h \<Longrightarrow> subst_brs f h (open_brs_wrt_co_rec d u b) = open_brs_wrt_co_rec d (subst_co f h u) (subst_brs f h b)"
  "closed_subst f h \<Longrightarrow> subst_co f h (open_co_wrt_co_rec d u g) = open_co_wrt_co_rec d (subst_co f h u) (subst_co f h g)"
  "closed_subst f h \<Longrightarrow> subst_prop f h (open_constraint_wrt_co_rec d u p) = open_constraint_wrt_co_rec d (subst_co f h u) (subst_prop f h p)"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scoped_open_co_closed_unchanged[symmetric] closed_subst_images)

lemma fv_subst_avoids:
  "(\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (f y)) \<Longrightarrow> (\<And>y. x |\<notin>| fv_tm_tm_co (h y)) \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (subst_tm f h a)"
  "(\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (f y)) \<Longrightarrow> (\<And>y. x |\<notin>| fv_tm_tm_co (h y)) \<Longrightarrow> x |\<notin>| fv_tm_tm_brs b \<Longrightarrow> x |\<notin>| fv_tm_tm_brs (subst_brs f h b)"
  "(\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (f y)) \<Longrightarrow> (\<And>y. x |\<notin>| fv_tm_tm_co (h y)) \<Longrightarrow> x |\<notin>| fv_tm_tm_co g \<Longrightarrow> x |\<notin>| fv_tm_tm_co (subst_co f h g)"
  "(\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (f y)) \<Longrightarrow> (\<And>y. x |\<notin>| fv_tm_tm_co (h y)) \<Longrightarrow> x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> x |\<notin>| fv_tm_tm_constraint (subst_prop f h p)"
  by (induct a and b and g and p rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma lc_imp_scoped:
  "lc_tm a \<Longrightarrow> scoped_tm 0 0 a"
  "lc_brs b \<Longrightarrow> scoped_brs 0 0 b"
  "lc_co g \<Longrightarrow> scoped_co 0 0 g"
  "lc_constraint p \<Longrightarrow> scoped_prop 0 0 p"
  by (induct rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts(4,3,2,1)) (auto dest: spec[of _ "0::nat"])

lemma scoped_imp_lc:
  "(\<forall>a. size a = k \<longrightarrow> scoped_tm 0 0 a \<longrightarrow> lc_tm a) \<and>
   (\<forall>b. size b = k \<longrightarrow> scoped_brs 0 0 b \<longrightarrow> lc_brs b) \<and>
   (\<forall>g. size g = k \<longrightarrow> scoped_co 0 0 g \<longrightarrow> lc_co g) \<and>
   (\<forall>p. size p = k \<longrightarrow> scoped_prop 0 0 p \<longrightarrow> lc_constraint p)"
proof (induction k rule: less_induct)
  case (less k)
  have small:
    "\<And>a. size a < k \<Longrightarrow> scoped_tm 0 0 a \<Longrightarrow> lc_tm a"
    "\<And>b. size b < k \<Longrightarrow> scoped_brs 0 0 b \<Longrightarrow> lc_brs b"
    "\<And>g. size g < k \<Longrightarrow> scoped_co 0 0 g \<Longrightarrow> lc_co g"
    "\<And>p. size p < k \<Longrightarrow> scoped_prop 0 0 p \<Longrightarrow> lc_constraint p"
    using less.IH by blast+
  show ?case
    apply (intro conjI allI impI)
    subgoal for a by (cases a) (auto intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: small)
    subgoal for b by (cases b) (auto intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: small)
    subgoal for g by (cases g) (auto intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: small)
    subgoal for p by (cases p) (auto intro!: lc_constraint_lc_co_lc_brs_lc_tm.intros intro: small)
    done
qed

lemma lc_scoped:
  "lc_tm a = scoped_tm 0 0 a"
  "lc_brs b = scoped_brs 0 0 b"
  "lc_co g = scoped_co 0 0 g"
  "lc_constraint p = scoped_prop 0 0 p"
  using scoped_imp_lc by (auto intro: lc_imp_scoped)

lemma scoped_erase:
  "scoped_tm m n a \<Longrightarrow> scoped_tm m n (erase_tm a)"
  "scoped_brs m n b \<Longrightarrow> scoped_brs m n (erase_brs b)"
  "scoped_prop m n p \<Longrightarrow> scoped_prop m n (erase_constraint p)"
  by (induct a and b and p arbitrary: m n and m n and m n rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma fv_erase:
  "fv_tm_tm_tm (erase_tm a) |\<subseteq>| fv_tm_tm_tm a"
  "fv_tm_tm_brs (erase_brs b) |\<subseteq>| fv_tm_tm_brs b"
  "fv_tm_tm_constraint (erase_constraint p) |\<subseteq>| fv_tm_tm_constraint p"
  by (induct a and b and p rule: erase_tm_erase_brs_erase_constraint.induct) (auto simp: fsubset_iff)

lemma subst_erase:
  "erase_tm (subst_tm f h a) = subst_tm (erase_tm \<circ> f) g_Var_f (erase_tm a)"
  "erase_brs (subst_brs f h b) = subst_brs (erase_tm \<circ> f) g_Var_f (erase_brs b)"
  "erase_constraint (subst_prop f h p) = subst_prop (erase_tm \<circ> f) g_Var_f (erase_constraint p)"
  by (induct a and b and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma subst_erase_same:
  "erase_tm a = erase_tm b \<Longrightarrow> erase_tm (subst_tm f h a) = erase_tm (subst_tm f h b)"
  by (simp add: subst_erase)

definition ready_subst :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> nat fset \<Rightarrow> bool" where
  "ready_subst f h K \<longleftrightarrow> closed_subst f h \<and>
    (\<forall>x. x |\<notin>| K \<longrightarrow> f x = a_Var_f x \<and> h x = g_Var_f x \<and>
       (\<forall>y. (y \<noteq> x \<longrightarrow> x |\<notin>| fv_tm_tm_tm (f y)) \<and>
         x |\<notin>| fv_tm_tm_co (h y)))"

lemma ready_subst_closed: "ready_subst f h K \<Longrightarrow> closed_subst f h"
  by (simp add: ready_subst_def)

lemma ready_subst_id:
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow> f x = a_Var_f x"
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow> h x = g_Var_f x"
  by (auto simp: ready_subst_def)

lemma ready_subst_fv:
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow> x |\<notin>| fv_tm_tm_tm a
   \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (subst_tm f h a)"
  unfolding ready_subst_def by (metis fv_subst_avoids(1))

lemma ready_subst_erase:
  "ready_subst f h K \<Longrightarrow> ready_subst (erase_tm \<circ> f) g_Var_f K"
  unfolding ready_subst_def closed_subst_def
  by (auto intro: scoped_erase(1) dest: fsubsetD[OF fv_erase(1)])

lemma subst_open_tm_fresh:
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow>
    subst_tm f h (open_tm_wrt_tm a (a_Var_f x)) = open_tm_wrt_tm (subst_tm f h a) (a_Var_f x)"
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow>
    subst_co f h (open_co_wrt_tm c (a_Var_f x)) = open_co_wrt_tm (subst_co f h c) (a_Var_f x)"
  by (simp_all add: subst_open_tm ready_subst_closed ready_subst_id)

lemma subst_open_co_fresh:
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow>
    subst_tm f h (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co (subst_tm f h a) (g_Var_f x)"
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow>
    subst_co f h (open_co_wrt_co c (g_Var_f x)) = open_co_wrt_co (subst_co f h c) (g_Var_f x)"
  by (simp_all add: subst_open_co ready_subst_closed ready_subst_id)

lemma subst_RhoCheck:
  assumes "RhoCheck r x a" and ready: "ready_subst f h K" and name: "x |\<notin>| K"
  shows "RhoCheck r x (subst_tm f h a)"
  using assms(1)
proof cases
  case Rho_Rel
  then show ?thesis by (auto intro: RhoCheck.Rho_Rel)
next
  case Rho_IrrRel
  then have "x |\<notin>| fv_tm_tm_tm (subst_tm f h a)"
    using ready_subst_fv[OF ready name] by blast
  with Rho_IrrRel show ?thesis by (metis RhoCheck.Rho_IrrRel)
qed

lemma subst_Value:
  "CoercedValue a \<Longrightarrow> CoercedValue (subst_tm f h a)"
  "Value b \<Longrightarrow> Value (subst_tm f h b)"
  "value_type c \<Longrightarrow> value_type (subst_tm f h c)"
  if ready: "ready_subst f h K"
proof (induct rule: CoercedValue_Value_value_type.inducts)
  case (Value_UAbsIrrel L a)
  have "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow> Value (open_tm_wrt_tm (subst_tm f h a) (a_Var_f x))"
    using Value_UAbsIrrel ready by (auto simp: subst_open_tm_fresh)
  then show ?case
    unfolding subst_tm.simps by (rule CoercedValue_Value_value_type.Value_UAbsIrrel)
next
  case (Value_AbsIrrel A L a)
  have body: "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
      CoercedValue (open_tm_wrt_tm (subst_tm f h a) (a_Var_f x))"
    using Value_AbsIrrel ready by (auto simp: subst_open_tm_fresh)
  have dom: "lc_tm (subst_tm f h A)"
    using Value_AbsIrrel ready by (auto simp: lc_scoped intro: scoped_subst ready_subst_closed)
  show ?case
    unfolding subst_tm.simps by (rule CoercedValue_Value_value_type.Value_AbsIrrel[OF dom body])
qed (use ready in \<open>auto simp: lc_scoped intro: CoercedValue_Value_value_type.intros[simplified lc_scoped scoped_tm.simps]
         scoped_subst ready_subst_closed\<close>)

lemma subst_Beta:
  assumes beta: "Beta a b" and ready: "ready_subst f h K"
  shows "Beta (subst_tm f h a) (subst_tm f h b)"
  using beta
proof cases
  case (Beta_AppAbs b rho v)
  then have V: "Value (a_UAbs rho (subst_tm f h v))"
    using subst_Value(2)[OF ready, of "a_UAbs rho v"] by simp
  have arg: "lc_tm (subst_tm f h b)" using Beta_AppAbs ready
    by (auto simp: lc_scoped intro: scoped_subst ready_subst_closed)
  have "Beta (a_App (a_UAbs rho (subst_tm f h v)) rho (subst_tm f h b))
      (open_tm_wrt_tm (subst_tm f h v) (subst_tm f h b))"
    by (rule Beta_reduction_in_one_reduction.Beta_AppAbs[OF arg V])
  then show ?thesis using Beta_AppAbs ready
    by (simp add: subst_open_tm ready_subst_closed)
next
  case (Beta_CAppCAbs a')
  then have "lc_tm (a_UCAbs (subst_tm f h a'))" using ready
    by (auto simp: lc_scoped intro: scoped_subst ready_subst_closed)
  then have "Beta (a_CApp (a_UCAbs (subst_tm f h a')) g_Triv)
      (open_tm_wrt_co (subst_tm f h a') g_Triv)"
    by (rule Beta_reduction_in_one_reduction.Beta_CAppCAbs)
  then show ?thesis using Beta_CAppCAbs ready
    by (simp add: subst_open_co ready_subst_closed)
next
  case (Beta_Axiom F A)
  then show ?thesis
    by (auto simp: toplevel_def erase_sig_def an_toplevel_def FixDef_def
        intro: Beta_reduction_in_one_reduction.Beta_Axiom[simplified toplevel_def erase_sig_def an_toplevel_def FixDef_def])
qed

fun names_tm :: "tm \<Rightarrow> nat fset"
and names_brs :: "brs \<Rightarrow> nat fset"
and names_co :: "co \<Rightarrow> nat fset"
and names_prop :: "f_constraint \<Rightarrow> nat fset" where
  "names_tm a_Star = {||}"
| "names_tm (a_Var_b a) = {||}"
| "names_tm (a_Var_f a) = {|a|}"
| "names_tm (a_Abs a b c) = (names_tm b |\<union>| names_tm c)"
| "names_tm (a_UAbs a b) = (names_tm b)"
| "names_tm (a_App a b c) = (names_tm a |\<union>| names_tm c)"
| "names_tm (a_Fam a) = {||}"
| "names_tm (a_Const a) = {||}"
| "names_tm (a_Pi a b c) = (names_tm b |\<union>| names_tm c)"
| "names_tm (a_Conv a b) = (names_tm a |\<union>| names_co b)"
| "names_tm (a_CPi a b) = (names_prop a |\<union>| names_tm b)"
| "names_tm (a_CAbs a b) = (names_prop a |\<union>| names_tm b)"
| "names_tm (a_UCAbs a) = (names_tm a)"
| "names_tm (a_CApp a b) = (names_tm a |\<union>| names_co b)"
| "names_tm a_Bullet = {||}"
| "names_tm (a_DataCon a) = {||}"
| "names_tm (a_Case a b) = (names_tm a |\<union>| names_brs b)"
| "names_brs br_None = {||}"
| "names_brs (br_One a b c) = (names_tm b |\<union>| names_brs c)"
| "names_co g_Triv = {||}"
| "names_co (g_Var_b a) = {||}"
| "names_co (g_Var_f a) = {|a|}"
| "names_co (g_Beta a b) = (names_tm a |\<union>| names_tm b)"
| "names_co (g_Refl a) = (names_tm a)"
| "names_co (g_Refl2 a b c) = (names_tm a |\<union>| names_tm b |\<union>| names_co c)"
| "names_co (g_Sym a) = (names_co a)"
| "names_co (g_Trans a b) = (names_co a |\<union>| names_co b)"
| "names_co (g_PiCong a b c) = (names_co b |\<union>| names_co c)"
| "names_co (g_AbsCong a b c) = (names_co b |\<union>| names_co c)"
| "names_co (g_AppCong a b c) = (names_co a |\<union>| names_co c)"
| "names_co (g_PiFst a) = (names_co a)"
| "names_co (g_CPiFst a) = (names_co a)"
| "names_co (g_IsoSnd a) = (names_co a)"
| "names_co (g_PiSnd a b) = (names_co a |\<union>| names_co b)"
| "names_co (g_CPiCong a b) = (names_co a |\<union>| names_co b)"
| "names_co (g_CAbsCong a b c) = (names_co a |\<union>| names_co b |\<union>| names_co c)"
| "names_co (g_CAppCong a b c) = (names_co a |\<union>| names_co b |\<union>| names_co c)"
| "names_co (g_CPiSnd a b c) = (names_co a |\<union>| names_co b |\<union>| names_co c)"
| "names_co (g_Cast a b) = (names_co a |\<union>| names_co b)"
| "names_co (g_EqCong a b c) = (names_co a |\<union>| names_tm b |\<union>| names_co c)"
| "names_co (g_IsoConv a b c) = (names_prop a |\<union>| names_prop b |\<union>| names_co c)"
| "names_co (g_Eta a) = (names_tm a)"
| "names_co (g_Left a b) = (names_co a |\<union>| names_co b)"
| "names_co (g_Right a b) = (names_co a |\<union>| names_co b)"
| "names_prop (Eq a b c) = (names_tm a |\<union>| names_tm b |\<union>| names_tm c)"

lemma scoped_open_tm:
  "scoped_tm (Suc m) n a \<Longrightarrow> scoped_tm 0 0 y \<Longrightarrow> scoped_tm m n (open_tm_wrt_tm_rec m y a)"
  "scoped_brs (Suc m) n b \<Longrightarrow> scoped_tm 0 0 y \<Longrightarrow> scoped_brs m n (open_brs_wrt_tm_rec m y b)"
  "scoped_co (Suc m) n g \<Longrightarrow> scoped_tm 0 0 y \<Longrightarrow> scoped_co m n (open_co_wrt_tm_rec m y g)"
  "scoped_prop (Suc m) n p \<Longrightarrow> scoped_tm 0 0 y \<Longrightarrow> scoped_prop m n (open_constraint_wrt_tm_rec m y p)"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scoped_mono)

lemma open_tm_names:
  "names_tm a |\<subseteq>| names_tm (open_tm_wrt_tm_rec d y a)"
  "names_brs b |\<subseteq>| names_brs (open_brs_wrt_tm_rec d y b)"
  "names_co g |\<subseteq>| names_co (open_co_wrt_tm_rec d y g)"
  "names_prop p |\<subseteq>| names_prop (open_constraint_wrt_tm_rec d y p)"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: fsubset_iff)

fun close_tm_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_tm_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_tm_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_tm_prop :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_tm d x a_Star = a_Star"
| "close_tm_tm d x (a_Var_b a) = (if a < d then a_Var_b a else a_Var_b (Suc a))"
| "close_tm_tm d x (a_Var_f a) = (if a = x then a_Var_b d else a_Var_f a)"
| "close_tm_tm d x (a_Abs a b c) = a_Abs a (close_tm_tm d x b) (close_tm_tm (Suc d) x c)"
| "close_tm_tm d x (a_UAbs a b) = a_UAbs a (close_tm_tm (Suc d) x b)"
| "close_tm_tm d x (a_App a b c) = a_App (close_tm_tm d x a) b (close_tm_tm d x c)"
| "close_tm_tm d x (a_Fam a) = a_Fam a"
| "close_tm_tm d x (a_Const a) = a_Const a"
| "close_tm_tm d x (a_Pi a b c) = a_Pi a (close_tm_tm d x b) (close_tm_tm (Suc d) x c)"
| "close_tm_tm d x (a_Conv a b) = a_Conv (close_tm_tm d x a) (close_tm_co d x b)"
| "close_tm_tm d x (a_CPi a b) = a_CPi (close_tm_prop d x a) (close_tm_tm d x b)"
| "close_tm_tm d x (a_CAbs a b) = a_CAbs (close_tm_prop d x a) (close_tm_tm d x b)"
| "close_tm_tm d x (a_UCAbs a) = a_UCAbs (close_tm_tm d x a)"
| "close_tm_tm d x (a_CApp a b) = a_CApp (close_tm_tm d x a) (close_tm_co d x b)"
| "close_tm_tm d x a_Bullet = a_Bullet"
| "close_tm_tm d x (a_DataCon a) = a_DataCon a"
| "close_tm_tm d x (a_Case a b) = a_Case (close_tm_tm d x a) (close_tm_brs d x b)"
| "close_tm_brs d x br_None = br_None"
| "close_tm_brs d x (br_One a b c) = br_One a (close_tm_tm d x b) (close_tm_brs d x c)"
| "close_tm_co d x g_Triv = g_Triv"
| "close_tm_co d x (g_Var_b a) = g_Var_b a"
| "close_tm_co d x (g_Var_f a) = g_Var_f a"
| "close_tm_co d x (g_Beta a b) = g_Beta (close_tm_tm d x a) (close_tm_tm d x b)"
| "close_tm_co d x (g_Refl a) = g_Refl (close_tm_tm d x a)"
| "close_tm_co d x (g_Refl2 a b c) = g_Refl2 (close_tm_tm d x a) (close_tm_tm d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_Sym a) = g_Sym (close_tm_co d x a)"
| "close_tm_co d x (g_Trans a b) = g_Trans (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_co d x (g_PiCong a b c) = g_PiCong a (close_tm_co d x b) (close_tm_co (Suc d) x c)"
| "close_tm_co d x (g_AbsCong a b c) = g_AbsCong a (close_tm_co d x b) (close_tm_co (Suc d) x c)"
| "close_tm_co d x (g_AppCong a b c) = g_AppCong (close_tm_co d x a) b (close_tm_co d x c)"
| "close_tm_co d x (g_PiFst a) = g_PiFst (close_tm_co d x a)"
| "close_tm_co d x (g_CPiFst a) = g_CPiFst (close_tm_co d x a)"
| "close_tm_co d x (g_IsoSnd a) = g_IsoSnd (close_tm_co d x a)"
| "close_tm_co d x (g_PiSnd a b) = g_PiSnd (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_co d x (g_CPiCong a b) = g_CPiCong (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_co d x (g_CAbsCong a b c) = g_CAbsCong (close_tm_co d x a) (close_tm_co d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_CAppCong a b c) = g_CAppCong (close_tm_co d x a) (close_tm_co d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_CPiSnd a b c) = g_CPiSnd (close_tm_co d x a) (close_tm_co d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_Cast a b) = g_Cast (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_co d x (g_EqCong a b c) = g_EqCong (close_tm_co d x a) (close_tm_tm d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_IsoConv a b c) = g_IsoConv (close_tm_prop d x a) (close_tm_prop d x b) (close_tm_co d x c)"
| "close_tm_co d x (g_Eta a) = g_Eta (close_tm_tm d x a)"
| "close_tm_co d x (g_Left a b) = g_Left (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_co d x (g_Right a b) = g_Right (close_tm_co d x a) (close_tm_co d x b)"
| "close_tm_prop d x (Eq a b c) = Eq (close_tm_tm d x a) (close_tm_tm d x b) (close_tm_tm d x c)"

lemma open_close_tm [simp]:
  "open_tm_wrt_tm_rec d (a_Var_f x) (close_tm_tm d x a) = a"
  "open_brs_wrt_tm_rec d (a_Var_f x) (close_tm_brs d x b) = b"
  "open_co_wrt_tm_rec d (a_Var_f x) (close_tm_co d x g) = g"
  "open_constraint_wrt_tm_rec d (a_Var_f x) (close_tm_prop d x p) = p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: less_Suc_eq_le)

lemma close_open_tm:
  "x |\<notin>| names_tm a \<Longrightarrow> close_tm_tm d x (open_tm_wrt_tm_rec d (a_Var_f x) a) = a"
  "x |\<notin>| names_brs b \<Longrightarrow> close_tm_brs d x (open_brs_wrt_tm_rec d (a_Var_f x) b) = b"
  "x |\<notin>| names_co g \<Longrightarrow> close_tm_co d x (open_co_wrt_tm_rec d (a_Var_f x) g) = g"
  "x |\<notin>| names_prop p \<Longrightarrow> close_tm_prop d x (open_constraint_wrt_tm_rec d (a_Var_f x) p) = p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma scoped_open_co:
  "scoped_tm m (Suc n) a \<Longrightarrow> scoped_co 0 0 y \<Longrightarrow> scoped_tm m n (open_tm_wrt_co_rec n y a)"
  "scoped_brs m (Suc n) b \<Longrightarrow> scoped_co 0 0 y \<Longrightarrow> scoped_brs m n (open_brs_wrt_co_rec n y b)"
  "scoped_co m (Suc n) g \<Longrightarrow> scoped_co 0 0 y \<Longrightarrow> scoped_co m n (open_co_wrt_co_rec n y g)"
  "scoped_prop m (Suc n) p \<Longrightarrow> scoped_co 0 0 y \<Longrightarrow> scoped_prop m n (open_constraint_wrt_co_rec n y p)"
  by (induct a and b and g and p arbitrary: m n and m n and m n and m n rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scoped_mono)

lemma open_co_names:
  "names_tm a |\<subseteq>| names_tm (open_tm_wrt_co_rec d y a)"
  "names_brs b |\<subseteq>| names_brs (open_brs_wrt_co_rec d y b)"
  "names_co g |\<subseteq>| names_co (open_co_wrt_co_rec d y g)"
  "names_prop p |\<subseteq>| names_prop (open_constraint_wrt_co_rec d y p)"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: fsubset_iff)

fun close_co_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_co_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_co_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_co_prop :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_co_tm d x a_Star = a_Star"
| "close_co_tm d x (a_Var_b a) = a_Var_b a"
| "close_co_tm d x (a_Var_f a) = a_Var_f a"
| "close_co_tm d x (a_Abs a b c) = a_Abs a (close_co_tm d x b) (close_co_tm d x c)"
| "close_co_tm d x (a_UAbs a b) = a_UAbs a (close_co_tm d x b)"
| "close_co_tm d x (a_App a b c) = a_App (close_co_tm d x a) b (close_co_tm d x c)"
| "close_co_tm d x (a_Fam a) = a_Fam a"
| "close_co_tm d x (a_Const a) = a_Const a"
| "close_co_tm d x (a_Pi a b c) = a_Pi a (close_co_tm d x b) (close_co_tm d x c)"
| "close_co_tm d x (a_Conv a b) = a_Conv (close_co_tm d x a) (close_co_co d x b)"
| "close_co_tm d x (a_CPi a b) = a_CPi (close_co_prop d x a) (close_co_tm (Suc d) x b)"
| "close_co_tm d x (a_CAbs a b) = a_CAbs (close_co_prop d x a) (close_co_tm (Suc d) x b)"
| "close_co_tm d x (a_UCAbs a) = a_UCAbs (close_co_tm (Suc d) x a)"
| "close_co_tm d x (a_CApp a b) = a_CApp (close_co_tm d x a) (close_co_co d x b)"
| "close_co_tm d x a_Bullet = a_Bullet"
| "close_co_tm d x (a_DataCon a) = a_DataCon a"
| "close_co_tm d x (a_Case a b) = a_Case (close_co_tm d x a) (close_co_brs d x b)"
| "close_co_brs d x br_None = br_None"
| "close_co_brs d x (br_One a b c) = br_One a (close_co_tm d x b) (close_co_brs d x c)"
| "close_co_co d x g_Triv = g_Triv"
| "close_co_co d x (g_Var_b a) = (if a < d then g_Var_b a else g_Var_b (Suc a))"
| "close_co_co d x (g_Var_f a) = (if a = x then g_Var_b d else g_Var_f a)"
| "close_co_co d x (g_Beta a b) = g_Beta (close_co_tm d x a) (close_co_tm d x b)"
| "close_co_co d x (g_Refl a) = g_Refl (close_co_tm d x a)"
| "close_co_co d x (g_Refl2 a b c) = g_Refl2 (close_co_tm d x a) (close_co_tm d x b) (close_co_co d x c)"
| "close_co_co d x (g_Sym a) = g_Sym (close_co_co d x a)"
| "close_co_co d x (g_Trans a b) = g_Trans (close_co_co d x a) (close_co_co d x b)"
| "close_co_co d x (g_PiCong a b c) = g_PiCong a (close_co_co d x b) (close_co_co d x c)"
| "close_co_co d x (g_AbsCong a b c) = g_AbsCong a (close_co_co d x b) (close_co_co d x c)"
| "close_co_co d x (g_AppCong a b c) = g_AppCong (close_co_co d x a) b (close_co_co d x c)"
| "close_co_co d x (g_PiFst a) = g_PiFst (close_co_co d x a)"
| "close_co_co d x (g_CPiFst a) = g_CPiFst (close_co_co d x a)"
| "close_co_co d x (g_IsoSnd a) = g_IsoSnd (close_co_co d x a)"
| "close_co_co d x (g_PiSnd a b) = g_PiSnd (close_co_co d x a) (close_co_co d x b)"
| "close_co_co d x (g_CPiCong a b) = g_CPiCong (close_co_co d x a) (close_co_co (Suc d) x b)"
| "close_co_co d x (g_CAbsCong a b c) = g_CAbsCong (close_co_co d x a) (close_co_co (Suc d) x b) (close_co_co d x c)"
| "close_co_co d x (g_CAppCong a b c) = g_CAppCong (close_co_co d x a) (close_co_co d x b) (close_co_co d x c)"
| "close_co_co d x (g_CPiSnd a b c) = g_CPiSnd (close_co_co d x a) (close_co_co d x b) (close_co_co d x c)"
| "close_co_co d x (g_Cast a b) = g_Cast (close_co_co d x a) (close_co_co d x b)"
| "close_co_co d x (g_EqCong a b c) = g_EqCong (close_co_co d x a) (close_co_tm d x b) (close_co_co d x c)"
| "close_co_co d x (g_IsoConv a b c) = g_IsoConv (close_co_prop d x a) (close_co_prop d x b) (close_co_co d x c)"
| "close_co_co d x (g_Eta a) = g_Eta (close_co_tm d x a)"
| "close_co_co d x (g_Left a b) = g_Left (close_co_co d x a) (close_co_co d x b)"
| "close_co_co d x (g_Right a b) = g_Right (close_co_co d x a) (close_co_co d x b)"
| "close_co_prop d x (Eq a b c) = Eq (close_co_tm d x a) (close_co_tm d x b) (close_co_tm d x c)"

lemma open_close_co [simp]:
  "open_tm_wrt_co_rec d (g_Var_f x) (close_co_tm d x a) = a"
  "open_brs_wrt_co_rec d (g_Var_f x) (close_co_brs d x b) = b"
  "open_co_wrt_co_rec d (g_Var_f x) (close_co_co d x g) = g"
  "open_constraint_wrt_co_rec d (g_Var_f x) (close_co_prop d x p) = p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: less_Suc_eq_le)

lemma close_open_co:
  "x |\<notin>| names_tm a \<Longrightarrow> close_co_tm d x (open_tm_wrt_co_rec d (g_Var_f x) a) = a"
  "x |\<notin>| names_brs b \<Longrightarrow> close_co_brs d x (open_brs_wrt_co_rec d (g_Var_f x) b) = b"
  "x |\<notin>| names_co g \<Longrightarrow> close_co_co d x (open_co_wrt_co_rec d (g_Var_f x) g) = g"
  "x |\<notin>| names_prop p \<Longrightarrow> close_co_prop d x (open_constraint_wrt_co_rec d (g_Var_f x) p) = p"
  by (induct a and b and g and p arbitrary: d and d and d and d rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma subst_fixed:
  "(\<And>y. y |\<in>| names_tm a \<Longrightarrow> f y = a_Var_f y) \<Longrightarrow> (\<And>y. y |\<in>| names_tm a \<Longrightarrow> h y = g_Var_f y) \<Longrightarrow> subst_tm f h a = a"
  "(\<And>y. y |\<in>| names_brs b \<Longrightarrow> f y = a_Var_f y) \<Longrightarrow> (\<And>y. y |\<in>| names_brs b \<Longrightarrow> h y = g_Var_f y) \<Longrightarrow> subst_brs f h b = b"
  "(\<And>y. y |\<in>| names_co g \<Longrightarrow> f y = a_Var_f y) \<Longrightarrow> (\<And>y. y |\<in>| names_co g \<Longrightarrow> h y = g_Var_f y) \<Longrightarrow> subst_co f h g = g"
  "(\<And>y. y |\<in>| names_prop p \<Longrightarrow> f y = a_Var_f y) \<Longrightarrow> (\<And>y. y |\<in>| names_prop p \<Longrightarrow> h y = g_Var_f y) \<Longrightarrow> subst_prop f h p = p"
  by (induct a and b and g and p rule: tm.induct brs.induct co.induct f_constraint.induct) auto

definition fresh_for :: "nat fset \<Rightarrow> nat" where
  "fresh_for S = Suc (fMax S)"

lemma fresh_for_fresh [simp]: "fresh_for S |\<notin>| S"
  unfolding fresh_for_def by (intro notI) (drule fMax_ge, simp)

lemma cofinite_at:
  "(\<forall>x. x |\<notin>| L \<longrightarrow> P x) \<Longrightarrow> P (fresh_for L)"
  by simp

fun scoped_sort :: "f_sort \<Rightarrow> bool" where
  "scoped_sort (Tm A) = scoped_tm 0 0 A"
| "scoped_sort (Co p) = scoped_prop 0 0 p"

lemma scoped_tm_cast_body:
  assumes "scoped_tm (Suc 0) 0 B" "scoped_co 0 0 g"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm B' (a_Var_f x) = open_tm_wrt_tm B (a_Conv (a_Var_f x) (g_Sym g))"
  shows "scoped_tm (Suc 0) 0 B'"
proof -
  have "scoped_tm 0 0 (open_tm_wrt_tm B (a_Conv (a_Var_f (fresh_for L)) (g_Sym g)))"
    by (rule scoped_open_tm(1)) (use assms in simp_all)
  then show ?thesis using assms(3)[THEN cofinite_at] by (metis scoped_open_tm_var(1))
qed

lemma scoped_co_cast_body:
  assumes "scoped_tm 0 (Suc 0) B" "scoped_co 0 0 g"
    and "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_co B' (g_Var_f x) = open_tm_wrt_co B (g_Cast (g_Var_f x) (g_Sym g))"
  shows "scoped_tm 0 (Suc 0) B'"
proof -
  have "scoped_tm 0 0 (open_tm_wrt_co B (g_Cast (g_Var_f (fresh_for L)) (g_Sym g)))"
    by (rule scoped_open_co(1)) (use assms in simp_all)
  then show ?thesis using assms(3)[THEN cofinite_at] by (metis scoped_open_co_var(1))
qed

lemma scoped_sort_bind_tm:
  "(\<forall>x s. binds x s G \<longrightarrow> scoped_sort s) \<Longrightarrow>
   binds x (Tm A) G \<Longrightarrow> scoped_tm 0 0 A"
  by (metis scoped_sort.simps(1))

lemma scoped_sort_bind_co:
  "(\<forall>x s. binds x s G \<longrightarrow> scoped_sort s) \<Longrightarrow>
   binds x (Co p) G \<Longrightarrow> scoped_prop 0 0 p"
  by (metis scoped_sort.simps(2))

lemma Ann_scoped:
  "AnnPropWff G p \<Longrightarrow> AnnCtx G \<and> scoped_prop 0 0 p"
  "AnnTyping G a A \<Longrightarrow> AnnCtx G \<and> scoped_tm 0 0 a \<and> scoped_tm 0 0 A"
  "AnnIso G D g p q \<Longrightarrow> AnnCtx G \<and> scoped_co 0 0 g \<and> scoped_prop 0 0 p \<and> scoped_prop 0 0 q"
  "AnnDefEq G D g a b \<Longrightarrow> AnnCtx G \<and> scoped_co 0 0 g \<and> scoped_tm 0 0 a \<and> scoped_tm 0 0 b"
  "AnnCtx G \<Longrightarrow> \<forall>x s. binds x s G \<longrightarrow> scoped_sort s"
  "AnnSig S \<Longrightarrow> True"
  by (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
     (auto intro: scoped_tm_cast_body scoped_co_cast_body scoped_open_tm scoped_open_co
        dest: cofinite_at scoped_sort_bind_tm scoped_sort_bind_co)

section \<open>Transport of annotated judgments\<close>

declare fset_of_list_map [simp del]

definition subst_context :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_ctx \<Rightarrow> f_ctx \<Rightarrow> bool" where
  "subst_context f h G H \<longleftrightarrow>
    AnnCtx H \<and>
    (\<forall>x A. binds x (Tm A) G \<longrightarrow> AnnTyping H (f x) (subst_tm f h A)) \<and>
    (\<forall>x a b A. binds x (Co (Eq a b A)) G \<longrightarrow>
      AnnDefEq H (ctx_dom H) (h x) (subst_tm f h a) (subst_tm f h b))"

definition subst_available :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co)
    \<Rightarrow> f_ctx \<Rightarrow> available_props \<Rightarrow> f_ctx \<Rightarrow> available_props \<Rightarrow> bool" where
  "subst_available f h G D H E \<longleftrightarrow>
    (\<forall>x a b A. binds x (Co (Eq a b A)) G \<longrightarrow> x |\<in>| D \<longrightarrow>
      AnnDefEq H E (h x) (subst_tm f h a) (subst_tm f h b))"

lemma subst_context_ctx:
  "subst_context f h G H \<Longrightarrow> AnnCtx H"
  by (simp add: subst_context_def)

lemma subst_context_tm:
  "subst_context f h G H \<Longrightarrow> binds x (Tm A) G \<Longrightarrow> AnnTyping H (f x) (subst_tm f h A)"
  unfolding subst_context_def by blast

lemma subst_context_full:
  "subst_context f h G H \<Longrightarrow> subst_available f h G (ctx_dom G) H (ctx_dom H)"
  unfolding subst_context_def subst_available_def by blast

lemma subst_available_co:
  "subst_available f h G D H E \<Longrightarrow> binds x (Co (Eq a b A)) G \<Longrightarrow> x |\<in>| D \<Longrightarrow>
   AnnDefEq H E (h x) (subst_tm f h a) (subst_tm f h b)"
  unfolding subst_available_def by blast

lemma shift_context:
  assumes rel: "subst_context f h G H" and ext: "ctx_extends H H'"
  shows "subst_context f h G H'"
proof -
  have "AnnCtx H'" using ext by (rule ctx_extends_ctx)
  moreover have "AnnTyping H' (f x) (subst_tm f h A)" if "binds x (Tm A) G" for x A
    using subst_context_tm[OF rel that] ext Ann_weak(2) by blast
  moreover have "AnnDefEq H' (ctx_dom H') (h x) (subst_tm f h a) (subst_tm f h b)"
    if "binds x (Co (Eq a b A)) G" for x a b A
    using rel that ext ctx_extends_dom[OF ext] Ann_weak(4)
    unfolding subst_context_def by blast
  ultimately show ?thesis unfolding subst_context_def by blast
qed

lemma shift_available:
  "subst_available f h G D H E \<Longrightarrow> ctx_extends H H' \<Longrightarrow> subst_available f h G D H' E"
  unfolding subst_available_def using Ann_weak(4) fsubset_refl by blast

lemma extend_subst_context_tm:
  assumes rel: "subst_context f h G H" and id: "f x = a_Var_f x" and fresh: "x |\<notin>| ctx_dom H"
    and wf: "AnnTyping H (subst_tm f h A) a_Star"
  shows "subst_context f h ((x,Tm A)#G) ((x,Tm (subst_tm f h A))#H)"
proof -
  let ?H = "(x,Tm (subst_tm f h A))#H"
  have ctx: "AnnCtx ?H"
    using An_ConsTm[OF subst_context_ctx[OF rel] wf fresh] by simp
  have ext: "ctx_extends H ?H" using ctx by (auto simp: ctx_extends_def)
  have lookup: "AnnTyping ?H (f x) (subst_tm f h A)"
    using ctx id by (auto intro: An_Var)
  show ?thesis
    using shift_context[OF rel ext] lookup
    by (auto simp: subst_context_def)
qed

lemma extend_subst_context_co:
  assumes rel: "subst_context f h G H" and id: "h x = g_Var_f x" and fresh: "x |\<notin>| ctx_dom H"
    and wf: "AnnPropWff H (subst_prop f h (Eq a b A))"
  shows "subst_context f h ((x,Co (Eq a b A))#G) ((x,Co (subst_prop f h (Eq a b A)))#H)"
proof -
  let ?H = "(x,Co (subst_prop f h (Eq a b A)))#H"
  have ctx: "AnnCtx ?H"
    using An_ConsCo[OF subst_context_ctx[OF rel] wf fresh] by simp
  have ext: "ctx_extends H ?H" using ctx by (auto simp: ctx_extends_def)
  have lookup: "AnnDefEq ?H (ctx_dom ?H) (h x) (subst_tm f h a) (subst_tm f h b)"
    using ctx id by (auto simp: fset_of_list_elem intro: An_Assn)
  show ?thesis
    using shift_context[OF rel ext] lookup
    by (auto simp: subst_context_def)
qed

lemma extend_subst_context_co_any:
  assumes rel: "subst_context f h G H" and id: "h x = g_Var_f x"
    and fresh: "x |\<notin>| ctx_dom H" and wf: "AnnPropWff H (subst_prop f h p)"
  shows "subst_context f h ((x,Co p)#G) ((x,Co (subst_prop f h p))#H)"
proof (cases p)
  case (Eq a b A)
  have wf_eq: "AnnPropWff H (subst_prop f h (Eq a b A))" using wf Eq by simp
  show ?thesis using extend_subst_context_co[OF rel id fresh wf_eq] Eq by simp
qed

lemma extend_subst_available_tm:
  assumes avail: "subst_available f h G D H E"
    and ext: "ctx_extends H ((x,Tm A')#H)"
  shows "subst_available f h ((x,Tm A)#G) D ((x,Tm A')#H) E"
  using shift_available[OF avail ext] by (auto simp: subst_available_def)

lemma extend_subst_available_co:
  assumes avail: "subst_available f h G D H E" and fresh: "x |\<notin>| D"
    and ext: "ctx_extends H ((x,Co p')#H)"
  shows "subst_available f h ((x,Co p)#G) D ((x,Co p')#H) E"
  using shift_available[OF avail ext] fresh by (auto simp: subst_available_def)

lemma target_extend_tm:
  "subst_context f h G H \<Longrightarrow> AnnTyping H A a_Star \<Longrightarrow> x |\<notin>| ctx_dom H
   \<Longrightarrow> ctx_extends H ((x,Tm A)#H)"
  by (auto simp: ctx_extends_def intro: An_ConsTm[simplified] dest: subst_context_ctx)

lemma target_extend_co:
  "subst_context f h G H \<Longrightarrow> AnnPropWff H p \<Longrightarrow> x |\<notin>| ctx_dom H
   \<Longrightarrow> ctx_extends H ((x,Co p)#H)"
  by (auto simp: ctx_extends_def intro: An_ConsCo[simplified] dest: subst_context_ctx)

lemma subst_ann_beta:
  "ready_subst f h K \<Longrightarrow> Beta (erase_tm a) (erase_tm b)
    \<Longrightarrow> Beta (erase_tm (subst_tm f h a)) (erase_tm (subst_tm f h b))"
  using ready_subst_erase subst_Beta subst_erase(1) by metis

lemma subst_ann_rho:
  "ready_subst f h K \<Longrightarrow> x |\<notin>| K \<Longrightarrow>
   RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<Longrightarrow>
   RhoCheck r x (erase_tm (open_tm_wrt_tm (subst_tm f h a) (a_Var_f x)))"
  using ready_subst_erase subst_RhoCheck subst_erase(1) subst_open_tm_fresh(1) by metis

lemma subst_cast_tm:
  assumes ready: "ready_subst f h K" and x: "x |\<notin>| K"
    and eq: "open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm A (a_Conv (a_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_tm (subst_tm f h B) (a_Var_f x) =
    open_tm_wrt_tm (subst_tm f h A) (a_Conv (a_Var_f x) (g_Sym (subst_co f h g)))"
  using arg_cong[OF eq, of "subst_tm f h"] ready x
  by (simp add: subst_open_tm ready_subst_closed ready_subst_id)

lemma subst_cast_co:
  assumes ready: "ready_subst f h K" and x: "x |\<notin>| K"
    and eq: "open_tm_wrt_co B (g_Var_f x) = open_tm_wrt_co A (g_Cast (g_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_co (subst_tm f h B) (g_Var_f x) =
    open_tm_wrt_co (subst_tm f h A) (g_Cast (g_Var_f x) (g_Sym (subst_co f h g)))"
  using arg_cong[OF eq, of "subst_tm f h"] ready x
  by (simp add: subst_open_co ready_subst_closed ready_subst_id)

lemma Ann_subst:
  "AnnPropWff G p \<Longrightarrow> \<forall>H. subst_context f h G H \<longrightarrow> AnnPropWff H (subst_prop f h p)"
  "AnnTyping G a A \<Longrightarrow> \<forall>H. subst_context f h G H \<longrightarrow> AnnTyping H (subst_tm f h a) (subst_tm f h A)"
  "AnnIso G D g p q \<Longrightarrow> \<forall>H E. subst_context f h G H \<longrightarrow> subst_available f h G D H E \<longrightarrow>
      AnnIso H E (subst_co f h g) (subst_prop f h p) (subst_prop f h q)"
  "AnnDefEq G D g a b \<Longrightarrow> \<forall>H E. subst_context f h G H \<longrightarrow> subst_available f h G D H E \<longrightarrow>
      AnnDefEq H E (subst_co f h g) (subst_tm f h a) (subst_tm f h b)"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
  if ready: "ready_subst f h K"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    show "AnnPropWff H (subst_prop f h (Eq a b A))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Wff[of H "(subst_tm f h a)" "(subst_tm f h A)" "(subst_tm f h b)" "(subst_tm f h B)", simplified])
      using An_Wff rel ready by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_erase_same)+
  qed
next
  case (An_Star G)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    show "AnnTyping H (subst_tm f h a_Star) (subst_tm f h a_Star)"
      using An_Star rel by (auto intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Star subst_context_ctx)
  qed
next
  case (An_Var G x A)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    show "AnnTyping H (subst_tm f h (a_Var_f x)) (subst_tm f h A)"
      using An_Var rel by (auto intro: subst_context_tm)
  qed
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have W: "AnnTyping H (subst_tm f h A) a_Star" using An_Pi rel by (auto)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H) \<Longrightarrow>
        subst_context f h ((x,Tm A)#G) ((x,Tm (subst_tm f h A))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Tm A)#G) ((x,Tm (subst_tm f h A))#H)"
        by (rule extend_subst_context_tm[OF rel ready_subst_id(1)[OF ready K] H W])
    qed
    show "AnnTyping H (subst_tm f h (a_Pi rho A B)) (subst_tm f h a_Star)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Pi[of "L |\<union>| K |\<union>| ctx_dom H" "(subst_tm f h A)" H "(subst_tm f h B)" rho, simplified])
      using An_Pi rel ready body_context by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have W: "AnnTyping H (subst_tm f h A) a_Star" using An_Abs rel by (auto)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H) \<Longrightarrow>
        subst_context f h ((x,Tm A)#G) ((x,Tm (subst_tm f h A))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Tm A)#G) ((x,Tm (subst_tm f h A))#H)"
        by (rule extend_subst_context_tm[OF rel ready_subst_id(1)[OF ready K] H W])
    qed
    have rho_a: "\<forall>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h a) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
        using An_Abs x by blast
      have k: "x |\<notin>| K" using x by auto
      show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h a) (a_Var_f x)))"
        by (rule subst_ann_rho[OF ready k old])
    qed
    show "AnnTyping H (subst_tm f h (a_Abs rho A a)) (subst_tm f h (a_Pi rho A B))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Abs[of H "(subst_tm f h A)" "L |\<union>| K |\<union>| ctx_dom H" "(subst_tm f h a)" "(subst_tm f h B)" rho, simplified])
      using An_Abs rel ready body_context rho_a by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_erase_same)+
  qed
next
  case (An_App G b rho A B a)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    show "AnnTyping H (subst_tm f h (a_App b rho a)) (subst_tm f h (open_tm_wrt_tm B a))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_App[of H "(subst_tm f h b)" rho "(subst_tm f h A)" "(subst_tm f h B)" "(subst_tm f h a)", simplified])
      using An_App rel ready by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnTyping H (subst_tm f h (a_Conv a g)) (subst_tm f h B)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Conv[of H "(subst_tm f h a)" "(subst_tm f h A)" "(subst_co f h g)" "(subst_tm f h B)", simplified])
      using An_Conv rel ready full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have W: "AnnPropWff H (subst_prop f h phi)" using An_CPi rel by (auto)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H) \<Longrightarrow>
        subst_context f h ((x,Co phi)#G) ((x,Co (subst_prop f h phi))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Co phi)#G) ((x,Co (subst_prop f h phi))#H)"
        by (rule extend_subst_context_co_any[OF rel ready_subst_id(2)[OF ready K] H W])
    qed
    show "AnnTyping H (subst_tm f h (a_CPi phi B)) (subst_tm f h a_Star)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPi[of H "(subst_prop f h phi)" "L |\<union>| K |\<union>| ctx_dom H" "(subst_tm f h B)", simplified])
      using An_CPi rel ready body_context by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have W: "AnnPropWff H (subst_prop f h phi)" using An_CAbs rel by (auto)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H) \<Longrightarrow>
        subst_context f h ((x,Co phi)#G) ((x,Co (subst_prop f h phi))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Co phi)#G) ((x,Co (subst_prop f h phi))#H)"
        by (rule extend_subst_context_co_any[OF rel ready_subst_id(2)[OF ready K] H W])
    qed
    show "AnnTyping H (subst_tm f h (a_CAbs phi a)) (subst_tm f h (a_CPi phi B))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbs[of H "(subst_prop f h phi)" "L |\<union>| K |\<union>| ctx_dom H" "(subst_tm f h a)" "(subst_tm f h B)", simplified])
      using An_CAbs rel ready body_context by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnTyping H (subst_tm f h (a_CApp a1 g)) (subst_tm f h (open_tm_wrt_co B g))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CApp[of H "(subst_tm f h a1)" "(subst_tm f h a)" "(subst_tm f h b)" "(subst_tm f h A1)" "(subst_tm f h B)" "(subst_co f h g)", simplified])
      using An_CApp rel ready full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Fam G F a A)
  show ?case
  proof (intro allI impI)
    fix H
    assume rel: "subst_context f h G H"
    show "AnnTyping H (subst_tm f h (a_Fam F)) (subst_tm f h A)"
      using An_Fam rel proof -
      have "AnnTyping H (a_Fam F) A" using An_Fam rel
        by (blast intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Fam subst_context_ctx)
      then show ?thesis using An_Fam by (auto simp: an_toplevel_def FixTy_def)
    qed
  qed
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnIso H E (subst_co f h (g_EqCong g1 A g2)) (subst_prop f h (Eq A1 B1 A)) (subst_prop f h (Eq A2 B2 A))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PropCong[of H E "(subst_co f h g1)" "(subst_tm f h A1)" "(subst_tm f h A2)" "(subst_co f h g2)" "(subst_tm f h B1)" "(subst_tm f h B2)" "(subst_tm f h A)", simplified])
      using An_PropCong rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnIso H E (subst_co f h (g_CPiFst g)) (subst_prop f h phi1) (subst_prop f h phi2)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiFst[of H E "(subst_co f h g)" "(subst_prop f h phi1)" "(subst_tm f h A2)" "(subst_prop f h phi2)" "(subst_tm f h B2)", simplified])
      using An_CPiFst rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_IsoSym G D g phi1 phi2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnIso H E (subst_co f h (g_Sym g)) (subst_prop f h phi2) (subst_prop f h phi1)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSym[of H E "(subst_co f h g)" "(subst_prop f h phi1)" "(subst_prop f h phi2)", simplified])
      using An_IsoSym rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnIso H E (subst_co f h (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g)) (subst_prop f h (Eq a1 a2 A)) (subst_prop f h (Eq a1' a2' B))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoConv[of H E "(subst_co f h g)" "(subst_tm f h A)" "(subst_tm f h B)" "(subst_tm f h a1)" "(subst_tm f h a2)" "(subst_tm f h a1')" "(subst_tm f h a2')", simplified])
      using An_IsoConv rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_erase_same)+
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_Var_f c)) (subst_tm f h a) (subst_tm f h b)"
      using An_Assn rel avail by (auto intro: subst_available_co)
  qed
next
  case (An_Refl G a A D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_Refl a)) (subst_tm f h a) (subst_tm f h a)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Refl[of H "(subst_tm f h a)" "(subst_tm f h A)" E, simplified])
      using An_Refl rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_Refl2 a b g)) (subst_tm f h a) (subst_tm f h b)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_EraseEq[of H "(subst_tm f h a)" "(subst_tm f h A)" "(subst_tm f h b)" "(subst_tm f h B)" "(subst_co f h g)" E, simplified])
      using An_EraseEq rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_erase_same)+
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_Sym g)) (subst_tm f h a) (subst_tm f h b)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Sym[of H "(subst_tm f h b)" "(subst_tm f h B)" "(subst_tm f h a)" "(subst_tm f h A)" "(subst_co f h g1)" E "(subst_co f h g)", simplified])
      using An_Sym rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_Trans g1 g2)) (subst_tm f h a) (subst_tm f h b)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Trans[of H E "(subst_co f h g1)" "(subst_tm f h a)" "(subst_tm f h a1)" "(subst_co f h g2)" "(subst_tm f h b)" "(subst_tm f h A)" "(subst_tm f h A1)" "(subst_co f h g3)", simplified])
      using An_Trans rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_Beta a1 a2)) (subst_tm f h a1) (subst_tm f h a2)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Beta[of H "(subst_tm f h a1)" "(subst_tm f h B0)" "(subst_tm f h a2)" "(subst_tm f h B1)" E, simplified])
      using An_Beta rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_erase_same subst_ann_beta)+
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have W: "AnnTyping H (subst_tm f h A1) a_Star" using An_PiCong rel by (fastforce simp: subst_tm.simps elim: AnnTyping_PiE)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_context f h ((x,Tm A1)#G) ((x,Tm (subst_tm f h A1))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Tm A1)#G) ((x,Tm (subst_tm f h A1))#H)"
        by (rule extend_subst_context_tm[OF rel ready_subst_id(1)[OF ready K] H W])
    qed
    have body_available: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_available f h ((x,Tm A1)#G) D ((x,Tm (subst_tm f h A1))#H) E"
      using avail rel W by (auto intro!: extend_subst_available_tm target_extend_tm)
    show "AnnDefEq H E (subst_co f h (g_PiCong rho g1 g2)) (subst_tm f h (a_Pi rho A1 B1)) (subst_tm f h (a_Pi rho A2 B3))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiCong[of H E "(subst_co f h g1)" "(subst_tm f h A1)" "(subst_tm f h A2)" "L |\<union>| K |\<union>| ctx_dom H |\<union>| D" "(subst_co f h g2)" "(subst_tm f h B1)" "(subst_tm f h B2)" "(subst_tm f h B3)" rho, simplified])
      using An_PiCong rel ready avail body_context body_available by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_cast_tm)+
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have W: "AnnTyping H (subst_tm f h A1) a_Star" using An_AbsCong rel by (auto)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_context f h ((x,Tm A1)#G) ((x,Tm (subst_tm f h A1))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Tm A1)#G) ((x,Tm (subst_tm f h A1))#H)"
        by (rule extend_subst_context_tm[OF rel ready_subst_id(1)[OF ready K] H W])
    qed
    have body_available: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_available f h ((x,Tm A1)#G) D ((x,Tm (subst_tm f h A1))#H) E"
      using avail rel W by (auto intro!: extend_subst_available_tm target_extend_tm)
    have rho_b1: "\<forall>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h b1) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
        using An_AbsCong x by blast
      have k: "x |\<notin>| K" using x by auto
      show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h b1) (a_Var_f x)))"
        by (rule subst_ann_rho[OF ready k old])
    qed
    have rho_b3: "\<forall>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h b3) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
        using An_AbsCong x by blast
      have k: "x |\<notin>| K" using x by auto
      show "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_tm f h b3) (a_Var_f x)))"
        by (rule subst_ann_rho[OF ready k old])
    qed
    have eq_dom: "AnnDefEq H E (subst_co f h g1) (subst_tm f h A1) (subst_tm f h A2)"
      using An_AbsCong(2) rel avail by blast
    have eq_body: "\<forall>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      AnnDefEq ((x,Tm (subst_tm f h A1))#H) E (open_co_wrt_tm (subst_co f h g2) (a_Var_f x))
        (open_tm_wrt_tm (subst_tm f h b1) (a_Var_f x))
        (open_tm_wrt_tm (subst_tm f h b2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have "AnnDefEq ((x,Tm (subst_tm f h A1))#H) E
        (subst_co f h (open_co_wrt_tm g2 (a_Var_f x)))
        (subst_tm f h (open_tm_wrt_tm b1 (a_Var_f x)))
        (subst_tm f h (open_tm_wrt_tm b2 (a_Var_f x)))"
        using An_AbsCong(3) body_context[OF x] body_available[OF x] x by auto
      then show "AnnDefEq ((x,Tm (subst_tm f h A1))#H) E (open_co_wrt_tm (subst_co f h g2) (a_Var_f x))
        (open_tm_wrt_tm (subst_tm f h b1) (a_Var_f x))
        (open_tm_wrt_tm (subst_tm f h b2) (a_Var_f x))"
        using ready x by (simp add: subst_open_tm_fresh)
    qed
    have cast: "\<forall>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      open_tm_wrt_tm (subst_tm f h b3) (a_Var_f x) =
       open_tm_wrt_tm (subst_tm f h b2) (a_Conv (a_Var_f x) (g_Sym (subst_co f h g1)))"
      using An_AbsCong(4) ready by (auto intro: subst_cast_tm)
    have W2: "AnnTyping H (subst_tm f h A2) a_Star" using An_AbsCong(8) rel by auto
    have middle: "AnnTyping H (a_Abs rho (subst_tm f h A1) (subst_tm f h b2)) (subst_tm f h B)"
      using An_AbsCong(12) rel by auto
    show "AnnDefEq H E (subst_co f h (g_AbsCong rho g1 g2)) (subst_tm f h (a_Abs rho A1 b1)) (subst_tm f h (a_Abs rho A2 b3))"
      by (simp only: subst_tm.simps subst_co.simps,
        rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AbsCong[simplified, OF eq_dom eq_body cast W W2 rho_b1 rho_b3 middle])
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_AppCong g1 rho g2)) (subst_tm f h (a_App a1 rho a2)) (subst_tm f h (a_App b1 rho b2))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AppCong[of H E "(subst_co f h g1)" "(subst_tm f h a1)" "(subst_tm f h b1)" "(subst_co f h g2)" "(subst_tm f h a2)" "(subst_tm f h b2)" rho "(subst_tm f h A)" "(subst_tm f h B)" "(subst_co f h g3)", simplified])
      using An_AppCong rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_PiFst g)) (subst_tm f h A1) (subst_tm f h A2)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiFst[of H E "(subst_co f h g)" rho "(subst_tm f h A1)" "(subst_tm f h B1)" "(subst_tm f h A2)" "(subst_tm f h B2)", simplified])
      using An_PiFst rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_PiSnd g1 g2)) (subst_tm f h (open_tm_wrt_tm B1 a1)) (subst_tm f h (open_tm_wrt_tm B2 a2))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiSnd[of H E "(subst_co f h g1)" rho "(subst_tm f h A1)" "(subst_tm f h B1)" "(subst_tm f h A2)" "(subst_tm f h B2)" "(subst_co f h g2)" "(subst_tm f h a1)" "(subst_tm f h a2)", simplified])
      using An_PiSnd rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have W: "AnnPropWff H (subst_prop f h phi1)" using An_CPiCong rel by (fastforce simp: subst_tm.simps elim: AnnTyping_CPiE)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_context f h ((x,Co phi1)#G) ((x,Co (subst_prop f h phi1))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Co phi1)#G) ((x,Co (subst_prop f h phi1))#H)"
        by (rule extend_subst_context_co_any[OF rel ready_subst_id(2)[OF ready K] H W])
    qed
    have body_available: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_available f h ((x,Co phi1)#G) D ((x,Co (subst_prop f h phi1))#H) E"
      using avail rel W by (auto intro!: extend_subst_available_co target_extend_co)
    show "AnnDefEq H E (subst_co f h (g_CPiCong g1 g3)) (subst_tm f h (a_CPi phi1 B1)) (subst_tm f h (a_CPi phi2 B3))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiCong[of H E "(subst_co f h g1)" "(subst_prop f h phi1)" "(subst_prop f h phi2)" "L |\<union>| K |\<union>| ctx_dom H |\<union>| D" "(subst_co f h g3)" "(subst_tm f h B1)" "(subst_tm f h B2)" "(subst_tm f h B3)", simplified])
      using An_CPiCong rel ready avail body_context body_available by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_cast_co)+
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have W: "AnnPropWff H (subst_prop f h phi1)" using An_CAbsCong rel by (fastforce simp: subst_tm.simps elim: AnnTyping_CAbsE)
    have body_context: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_context f h ((x,Co phi1)#G) ((x,Co (subst_prop f h phi1))#H)"
      proof -
      fix x
      assume x: "x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D)"
      have K: "x |\<notin>| K" and H: "x |\<notin>| ctx_dom H" using x by auto
      show "subst_context f h ((x,Co phi1)#G) ((x,Co (subst_prop f h phi1))#H)"
        by (rule extend_subst_context_co_any[OF rel ready_subst_id(2)[OF ready K] H W])
    qed
    have body_available: "\<And>x. x |\<notin>| (L |\<union>| K |\<union>| ctx_dom H |\<union>| D) \<Longrightarrow>
        subst_available f h ((x,Co phi1)#G) D ((x,Co (subst_prop f h phi1))#H) E"
      using avail rel W by (auto intro!: extend_subst_available_co target_extend_co)
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_CAbsCong g1 g3 g4)) (subst_tm f h (a_CAbs phi1 a1)) (subst_tm f h (a_CAbs phi2 a3))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbsCong[of H E "(subst_co f h g1)" "(subst_prop f h phi1)" "(subst_prop f h phi2)" "L |\<union>| K |\<union>| ctx_dom H |\<union>| D" "(subst_co f h g3)" "(subst_tm f h a1)" "(subst_tm f h a2)" "(subst_tm f h a3)" "(subst_tm f h B1)" "(subst_tm f h B)" "(subst_tm f h B2)" "(subst_co f h g4)", simplified])
      using An_CAbsCong rel ready avail body_context body_available full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
           intro: subst_cast_co)+
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_CAppCong g1 g2 g3)) (subst_tm f h (a_CApp a1 g2)) (subst_tm f h (a_CApp b1 g3))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAppCong[of H E "(subst_co f h g1)" "(subst_tm f h a1)" "(subst_tm f h b1)" "(subst_co f h g2)" "(subst_tm f h a2)" "(subst_tm f h b2)" "(subst_co f h g3)" "(subst_tm f h a3)" "(subst_tm f h b3)" "(subst_tm f h A)" "(subst_tm f h B)" "(subst_co f h g4)", simplified])
      using An_CAppCong rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    have full: "subst_available f h G (ctx_dom G) H (ctx_dom H)" by (rule subst_context_full[OF rel])
    show "AnnDefEq H E (subst_co f h (g_CPiSnd g1 g2 g3)) (subst_tm f h (open_tm_wrt_co B1 g2)) (subst_tm f h (open_tm_wrt_co B2 g3))"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiSnd[of H E "(subst_co f h g1)" "(subst_tm f h a)" "(subst_tm f h a')" "(subst_tm f h A)" "(subst_tm f h B1)" "(subst_tm f h b)" "(subst_tm f h b')" "(subst_tm f h B)" "(subst_tm f h B2)" "(subst_co f h g2)" "(subst_co f h g3)", simplified])
      using An_CPiSnd rel ready avail full by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_Cast g1 g2)) (subst_tm f h b) (subst_tm f h b')"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Cast[of H E "(subst_co f h g1)" "(subst_tm f h a)" "(subst_tm f h a')" "(subst_co f h g2)" "(subst_tm f h A)" "(subst_tm f h b)" "(subst_tm f h b')" "(subst_tm f h B)", simplified])
      using An_Cast rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E
    assume rel: "subst_context f h G H" and avail: "subst_available f h G D H E"
    show "AnnDefEq H E (subst_co f h (g_IsoSnd g)) (subst_tm f h A) (subst_tm f h B)"
      unfolding subst_tm.simps subst_prop.simps subst_co.simps
        subst_open_tm[OF ready_subst_closed[OF ready]] subst_open_co[OF ready_subst_closed[OF ready]]
      apply (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSnd[of H E "(subst_co f h g)" "(subst_tm f h a)" "(subst_tm f h a')" "(subst_tm f h A)" "(subst_tm f h b)" "(subst_tm f h b')" "(subst_tm f h B)", simplified])
      using An_IsoSnd rel ready avail by
        (fastforce simp: subst_open_tm_fresh subst_open_co_fresh
          )+
  qed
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

fun names_sort :: "f_sort \<Rightarrow> nat fset" where
  "names_sort (Tm A) = names_tm A"
| "names_sort (Co p) = names_prop p"

fun names_ctx :: "f_ctx \<Rightarrow> nat fset" where
  "names_ctx [] = {||}"
| "names_ctx ((x,s)#G) = finsert x (names_sort s |\<union>| names_ctx G)"

lemma names_ctx_bind:
  "binds x s G \<Longrightarrow> finsert x (names_sort s) |\<subseteq>| names_ctx G"
  by (induct G) (auto simp: fsubset_iff)

lemma ctx_dom_bind:
  assumes "binds x s G"
  shows "x |\<in>| ctx_dom G"
proof -
  have "x \<in> set (map fst G)" using assms by (force simp: image_def)
  then show ?thesis by (simp only: fset_of_list_elem)
qed

definition replace_tm :: "nat \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> tm" where
  "replace_tm x u y = (if x = y then u else a_Var_f y)"

definition replace_co :: "nat \<Rightarrow> co \<Rightarrow> nat \<Rightarrow> co" where
  "replace_co x g y = (if x = y then g else g_Var_f y)"

lemma ready_replace_tm:
  "scoped_tm 0 0 u \<Longrightarrow>
   ready_subst (replace_tm x u) g_Var_f (finsert x (fv_tm_tm_tm u))"
  by (auto simp: ready_subst_def closed_subst_def replace_tm_def)

lemma ready_replace_co:
  "scoped_co 0 0 g \<Longrightarrow>
   ready_subst a_Var_f (replace_co x g) (finsert x (fv_tm_tm_co g))"
  by (auto simp: ready_subst_def closed_subst_def replace_co_def)

lemma replace_tm_fixed:
  "x |\<notin>| names_tm B \<Longrightarrow> subst_tm (replace_tm x u) g_Var_f B = B"
  by (intro subst_fixed(1)) (auto simp: replace_tm_def)

lemma replace_co_fixed:
  "x |\<notin>| names_tm B \<Longrightarrow> subst_tm a_Var_f (replace_co x g) B = B"
  by (intro subst_fixed(1)) (auto simp: replace_co_def)

lemma context_replace_tm:
  assumes ext: "ctx_extends G H"
    and fresh: "x |\<notin>| names_ctx G" "x |\<notin>| names_tm A"
    and typed: "AnnTyping H u A"
  shows "subst_context (replace_tm x u) g_Var_f ((x,Tm A)#G) H"
proof -
  let ?f = "replace_tm x u"
  have ctx: "AnnCtx H" using ext by (rule ctx_extends_ctx)
  have old_ty: "AnnTyping H (?f y) (subst_tm ?f g_Var_f B)" if "binds y (Tm B) G" for y B
  proof -
    have y: "x \<noteq> y" and B: "x |\<notin>| names_tm B"
      using names_ctx_bind[OF that] fresh(1) by (auto simp: fsubset_iff)
    have "AnnTyping H (a_Var_f y) B" by (rule An_Var[OF ctx ctx_extends_binds[OF ext that]])
    then show ?thesis using y B by (simp add: replace_tm_fixed replace_tm_def)
  qed
  have old_co: "AnnDefEq H (ctx_dom H) (g_Var_f y) (subst_tm ?f g_Var_f a) (subst_tm ?f g_Var_f b)"
    if "binds y (Co (Eq a b B)) G" for y a b B
  proof -
    have a: "x |\<notin>| names_tm a" and b: "x |\<notin>| names_tm b"
      using names_ctx_bind[OF that] fresh(1) by (auto simp: fsubset_iff)
    have bind: "binds y (Co (Eq a b B)) H" by (rule ctx_extends_binds[OF ext that])
    have "AnnDefEq H (ctx_dom H) (g_Var_f y) a b"
      by (rule An_Assn[OF ctx bind ctx_dom_bind[OF bind]])
    then show ?thesis using a b by (simp add: replace_tm_fixed)
  qed
  have new_ty: "AnnTyping H (?f x) (subst_tm ?f g_Var_f A)"
    using typed fresh(2) by (simp add: replace_tm_fixed replace_tm_def)
  show ?thesis using ctx old_ty old_co new_ty by (auto simp: subst_context_def)
qed

lemma context_replace_co:
  assumes ext: "ctx_extends G H"
    and fresh: "x |\<notin>| names_ctx G" "x |\<notin>| names_prop (Eq a b A)"
    and eq: "AnnDefEq H (ctx_dom H) g a b"
  shows "subst_context a_Var_f (replace_co x g) ((x,Co (Eq a b A))#G) H"
proof -
  let ?h = "replace_co x g"
  have ctx: "AnnCtx H" using ext by (rule ctx_extends_ctx)
  have old_ty: "AnnTyping H (a_Var_f y) (subst_tm a_Var_f ?h B)" if "binds y (Tm B) G" for y B
  proof -
    have B: "x |\<notin>| names_tm B"
      using names_ctx_bind[OF that] fresh(1) by (auto simp: fsubset_iff)
    have "AnnTyping H (a_Var_f y) B" by (rule An_Var[OF ctx ctx_extends_binds[OF ext that]])
    then show ?thesis using B by (simp add: replace_co_fixed)
  qed
  have old_co: "AnnDefEq H (ctx_dom H) (?h y) (subst_tm a_Var_f ?h c) (subst_tm a_Var_f ?h d)"
    if "binds y (Co (Eq c d B)) G" for y c d B
  proof -
    have y: "x \<noteq> y" and c: "x |\<notin>| names_tm c" and d: "x |\<notin>| names_tm d"
      using names_ctx_bind[OF that] fresh(1) by (auto simp: fsubset_iff)
    have bind: "binds y (Co (Eq c d B)) H" by (rule ctx_extends_binds[OF ext that])
    have "AnnDefEq H (ctx_dom H) (g_Var_f y) c d"
      by (rule An_Assn[OF ctx bind ctx_dom_bind[OF bind]])
    then show ?thesis using y c d by (simp add: replace_co_fixed replace_co_def)
  qed
  have new_co: "AnnDefEq H (ctx_dom H) (?h x) (subst_tm a_Var_f ?h a) (subst_tm a_Var_f ?h b)"
    using eq fresh(2) by (simp add: replace_co_fixed replace_co_def)
  show ?thesis using ctx old_ty old_co new_co by (auto simp: subst_context_def)
qed

lemma typing_open_tm:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and arg: "AnnTyping G u A"
  shows "AnnTyping G (open_tm_wrt_tm b u) (open_tm_wrt_tm B u)"
proof -
  let ?S = "L |\<union>| names_ctx G |\<union>| names_tm A |\<union>| names_tm b |\<union>| names_tm B"
  let ?x = "fresh_for ?S"
  let ?f = "replace_tm ?x u"
  have x: "?x |\<notin>| L" "?x |\<notin>| names_ctx G" "?x |\<notin>| names_tm A"
    "?x |\<notin>| names_tm b" "?x |\<notin>| names_tm B"
    using fresh_for_fresh[of ?S] by auto
  have src: "AnnTyping ((?x,Tm A)#G) (open_tm_wrt_tm b (a_Var_f ?x)) (open_tm_wrt_tm B (a_Var_f ?x))"
    using body x(1) by blast
  have ext: "ctx_extends G G" using Ann_scoped(2)[OF arg] by (simp add: ctx_extends_def)
  have rel: "subst_context ?f g_Var_f ((?x,Tm A)#G) G" by (rule context_replace_tm[OF ext x(2,3) arg])
  have ready: "ready_subst ?f g_Var_f (finsert ?x (fv_tm_tm_tm u))"
    using Ann_scoped(2)[OF arg] by (intro ready_replace_tm) blast
  have "AnnTyping G (subst_tm ?f g_Var_f (open_tm_wrt_tm b (a_Var_f ?x)))
      (subst_tm ?f g_Var_f (open_tm_wrt_tm B (a_Var_f ?x)))"
    using Ann_subst(2)[OF ready src] rel by blast
  then show ?thesis using x(4,5)
    by (simp add: subst_open_tm[OF ready_subst_closed[OF ready]] replace_tm_fixed replace_tm_def)
qed

lemma typing_open_co:
  assumes body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x,Co (Eq a b A))#G) (open_tm_wrt_co c (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    and arg: "AnnDefEq G (ctx_dom G) g a b"
  shows "AnnTyping G (open_tm_wrt_co c g) (open_tm_wrt_co B g)"
proof -
  let ?S = "L |\<union>| names_ctx G |\<union>| names_prop (Eq a b A) |\<union>| names_tm c |\<union>| names_tm B"
  let ?x = "fresh_for ?S"
  let ?h = "replace_co ?x g"
  have x: "?x |\<notin>| L" "?x |\<notin>| names_ctx G" "?x |\<notin>| names_prop (Eq a b A)"
    "?x |\<notin>| names_tm c" "?x |\<notin>| names_tm B"
    using fresh_for_fresh[of ?S] by auto
  have src: "AnnTyping ((?x,Co (Eq a b A))#G) (open_tm_wrt_co c (g_Var_f ?x)) (open_tm_wrt_co B (g_Var_f ?x))"
    using body x(1) by blast
  have ext: "ctx_extends G G" using Ann_scoped(4)[OF arg] by (simp add: ctx_extends_def)
  have rel: "subst_context a_Var_f ?h ((?x,Co (Eq a b A))#G) G" by (rule context_replace_co[OF ext x(2,3) arg])
  have ready: "ready_subst a_Var_f ?h (finsert ?x (fv_tm_tm_co g))"
    using Ann_scoped(4)[OF arg] by (intro ready_replace_co) blast
  have "AnnTyping G (subst_tm a_Var_f ?h (open_tm_wrt_co c (g_Var_f ?x)))
      (subst_tm a_Var_f ?h (open_tm_wrt_co B (g_Var_f ?x)))"
    using Ann_subst(2)[OF ready src] rel by blast
  then show ?thesis
    unfolding subst_open_co[OF ready_subst_closed[OF ready]] replace_co_fixed[OF x(4)] replace_co_fixed[OF x(5)]
    by (simp add: replace_co_def)
qed

section \<open>Type validity and renaming\<close>

fun sort_valid :: "f_ctx \<Rightarrow> f_sort \<Rightarrow> bool" where
  "sort_valid G (Tm A) = AnnTyping G A a_Star"
| "sort_valid G (Co p) = AnnPropWff G p"

lemma sort_valid_weak:
  "sort_valid G s \<Longrightarrow> ctx_extends G H \<Longrightarrow> sort_valid H s"
  by (cases s) (auto dest: Ann_weak(1,2))

inductive_cases AnnCtx_cons_cases: "AnnCtx ((x,s)#G)"

lemma AnnCtx_lookup_valid:
  assumes "AnnCtx G" "binds x s G"
  shows "sort_valid G s"
  using assms
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons p G)
  obtain y t where p: "p = (y,t)" by (cases p)
  have ctx: "AnnCtx G" and head: "sort_valid G t"
    using Cons.prems(1) p by (auto elim!: AnnCtx_cons_cases)
  have ext: "ctx_extends G (p#G)"
    using Cons.prems(1) by (auto simp: ctx_extends_def)
  have "sort_valid G s" using Cons.IH[OF ctx] head Cons.prems(2) p by auto
  then show ?case by (rule sort_valid_weak[OF _ ext])
qed

lemma AnnTyping_Pi_result:
  assumes "AnnTyping G (a_Pi r A B) a_Star" "AnnTyping G a A"
  shows "AnnTyping G (open_tm_wrt_tm B a) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using assms(1) by (cases rule: AnnTyping_PiE) auto
  show ?thesis using typing_open_tm[OF body assms(2)] by simp
qed

lemma AnnTyping_CPi_result:
  assumes "AnnTyping G (a_CPi (Eq a b A) B) a_Star" "AnnDefEq G (ctx_dom G) g a b"
  shows "AnnTyping G (open_tm_wrt_co B g) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x,Co (Eq a b A))#G) (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    using assms(1) by (cases rule: AnnTyping_CPiE) auto
  show ?thesis using typing_open_co[OF body assms(2)] by simp
qed

lemma AnnTyping_valid:
  "AnnPropWff G p \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> AnnTyping G A a_Star"
  "AnnIso G D g p q \<Longrightarrow> True"
  "AnnDefEq G D g a b \<Longrightarrow> True"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Star
  then show ?case by (blast intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Star)
next
  case An_Var
  then show ?case using AnnCtx_lookup_valid by fastforce
next
  case An_Pi
  then show ?case using Ann_scoped(2) An_Star by blast
next
  case An_Abs
  then show ?case using An_Pi by blast
next
  case An_App
  then show ?case using AnnTyping_Pi_result by blast
next
  case An_CPi
  then show ?case using Ann_scoped(1) An_Star by blast
next
  case An_CAbs
  then show ?case using An_CPi by blast
next
  case An_CApp
  then show ?case using AnnTyping_CPi_result by blast
next
  case (An_Fam G F a A)
  have ext: "ctx_extends [] G" using An_Fam by (simp add: ctx_extends_def)
  show ?case using Ann_weak(2) ext An_Fam by blast
qed simp_all

abbreviation rename_tm where
  "rename_tm r a \<equiv> subst_tm (a_Var_f \<circ> r) (g_Var_f \<circ> r) a"

abbreviation rename_co where
  "rename_co r g \<equiv> subst_co (a_Var_f \<circ> r) (g_Var_f \<circ> r) g"

abbreviation rename_prop where
  "rename_prop r p \<equiv> subst_prop (a_Var_f \<circ> r) (g_Var_f \<circ> r) p"

fun rename_sort :: "(nat \<Rightarrow> nat) \<Rightarrow> f_sort \<Rightarrow> f_sort" where
  "rename_sort r (Tm A) = Tm (rename_tm r A)"
| "rename_sort r (Co p) = Co (rename_prop r p)"

definition rename_context :: "(nat \<Rightarrow> nat) \<Rightarrow> f_ctx \<Rightarrow> f_ctx" where
  "rename_context r G = map (map_prod r (rename_sort r)) G"

lemma rename_context_binds:
  "binds x s G \<Longrightarrow> binds (r x) (rename_sort r s) (rename_context r G)"
  by (auto simp: rename_context_def)

lemma rename_context_dom [simp]:
  "ctx_dom (rename_context r G) = fimage r (ctx_dom G)"
  by (induct G) (auto simp: rename_context_def)

lemma rename_context_substitution:
  assumes ctx: "AnnCtx (rename_context r G)"
  shows "subst_context (a_Var_f \<circ> r) (g_Var_f \<circ> r) G (rename_context r G)"
proof -
  have tm: "AnnTyping (rename_context r G) ((a_Var_f \<circ> r) x) (rename_tm r A)"
    if "binds x (Tm A) G" for x A
    using An_Var[OF ctx] rename_context_binds[OF that, of r] by simp
  have co: "AnnDefEq (rename_context r G) (ctx_dom (rename_context r G))
      ((g_Var_f \<circ> r) x) (rename_tm r a) (rename_tm r b)"
    if "binds x (Co (Eq a b A)) G" for x a b A
  proof -
    have bind: "binds (r x) (Co (Eq (rename_tm r a) (rename_tm r b) (rename_tm r A))) (rename_context r G)"
      using rename_context_binds[OF that, of r] by simp
    show ?thesis using An_Assn[OF ctx bind ctx_dom_bind[OF bind]] by simp
  qed
  show ?thesis using ctx tm co unfolding subst_context_def by blast
qed

lemma rename_context_available:
  assumes ctx: "AnnCtx (rename_context r G)"
  shows "subst_available (a_Var_f \<circ> r) (g_Var_f \<circ> r) G D (rename_context r G) (fimage r D)"
proof -
  have co: "AnnDefEq (rename_context r G) (fimage r D)
      ((g_Var_f \<circ> r) x) (rename_tm r a) (rename_tm r b)"
    if "binds x (Co (Eq a b A)) G" "x |\<in>| D" for x a b A
  proof -
    have bind: "binds (r x) (Co (Eq (rename_tm r a) (rename_tm r b) (rename_tm r A))) (rename_context r G)"
      using rename_context_binds[OF that(1), of r] by simp
    have mem: "r x |\<in>| fimage r D" using that(2) by simp
    show ?thesis using An_Assn[OF ctx bind mem] by simp
  qed
  show ?thesis using co unfolding subst_available_def by blast
qed

inductive_cases AnnCtx_TmE: "AnnCtx ((x,Tm A)#G)"
inductive_cases AnnCtx_CoE: "AnnCtx ((x,Co p)#G)"

lemma rename_AnnCtx:
  assumes ready: "ready_subst (a_Var_f \<circ> r) (g_Var_f \<circ> r) S" and inj: "inj r"
  shows "AnnCtx G \<Longrightarrow> AnnCtx (rename_context r G)"
proof (induction G)
  case Nil
  then show ?case by (simp add: rename_context_def An_Empty)
next
  case (Cons e G)
  obtain x s where e: "e = (x,s)" by (cases e)
  then show ?case
  proof (cases s)
    case (Tm A)
    have src: "AnnCtx ((x,Tm A)#G)" using Cons.prems e Tm by simp
    from AnnCtx_TmE[OF src] have cg: "AnnCtx G" and A: "AnnTyping G A a_Star" and x: "x |\<notin>| ctx_dom G" by blast+
    have ctx: "AnnCtx (rename_context r G)" using Cons.IH cg .
    have rel: "subst_context (a_Var_f \<circ> r) (g_Var_f \<circ> r) G (rename_context r G)"
      by (rule rename_context_substitution[OF ctx])
    have typed: "AnnTyping (rename_context r G) (rename_tm r A) a_Star"
      using Ann_subst(2)[OF ready A] rel by auto
    have fresh: "r x |\<notin>| ctx_dom (rename_context r G)"
      using x inj by (auto simp: inj_def fimage_iff)
    show ?thesis using An_ConsTm[OF ctx typed fresh] e Tm by (simp add: rename_context_def)
  next
    case (Co p)
    have src: "AnnCtx ((x,Co p)#G)" using Cons.prems e Co by simp
    from AnnCtx_CoE[OF src] have cg: "AnnCtx G" and p: "AnnPropWff G p" and x: "x |\<notin>| ctx_dom G" by blast+
    have ctx: "AnnCtx (rename_context r G)" using Cons.IH cg .
    have rel: "subst_context (a_Var_f \<circ> r) (g_Var_f \<circ> r) G (rename_context r G)"
      by (rule rename_context_substitution[OF ctx])
    have wff: "AnnPropWff (rename_context r G) (rename_prop r p)"
      using Ann_subst(1)[OF ready p] rel by blast
    have fresh: "r x |\<notin>| ctx_dom (rename_context r G)"
      using x inj by (auto simp: inj_def fimage_iff)
    show ?thesis using An_ConsCo[OF ctx wff fresh] e Co by (simp add: rename_context_def)
  qed
qed

lemma rename_judgments:
  assumes ready: "ready_subst (a_Var_f \<circ> r) (g_Var_f \<circ> r) S" and inj: "inj r"
  shows "AnnPropWff G p \<Longrightarrow> AnnPropWff (rename_context r G) (rename_prop r p)"
    and "AnnTyping G a A \<Longrightarrow> AnnTyping (rename_context r G) (rename_tm r a) (rename_tm r A)"
    and "AnnIso G D g p q \<Longrightarrow>
      AnnIso (rename_context r G) (fimage r D) (rename_co r g) (rename_prop r p) (rename_prop r q)"
    and "AnnDefEq G D g a b \<Longrightarrow>
      AnnDefEq (rename_context r G) (fimage r D) (rename_co r g) (rename_tm r a) (rename_tm r b)"
  using Ann_subst[OF ready] Ann_scoped(1-4)
  by (meson rename_AnnCtx[OF ready inj] rename_context_substitution rename_context_available)+

definition swap_name :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "swap_name x y z = (if z = x then y else if z = y then x else z)"

lemma swap_name_self [simp]: "swap_name x y (swap_name x y z) = z"
  by (simp add: swap_name_def)

lemma swap_name_inj: "inj (swap_name x y)"
  by (metis injI swap_name_self)

lemma swap_ready: "ready_subst (a_Var_f \<circ> swap_name x y) (g_Var_f \<circ> swap_name x y) {|x,y|}"
  by (auto simp: ready_subst_def closed_subst_def swap_name_def)

lemmas swap_judgments = rename_judgments[OF swap_ready swap_name_inj]

lemma rename_context_fixed:
  assumes "\<And>x. x |\<in>| names_ctx G \<Longrightarrow> r x = x"
  shows "rename_context r G = G"
  using assms
proof (induction G)
  case Nil
  then show ?case by (simp add: rename_context_def)
next
  case (Cons p G)
  obtain x s where p: "p = (x,s)" by (cases p)
  have x: "r x = x" using Cons.prems p by auto
  have s: "rename_sort r s = s"
    using Cons.prems p by (cases s) (auto intro!: subst_fixed)
  have G: "rename_context r G = G" using Cons.IH Cons.prems p by auto
  then show ?case using x s p by (simp add: rename_context_def)
qed

lemma rename_open_tm:
  "rename_tm r (open_tm_wrt_tm a (a_Var_f x)) = open_tm_wrt_tm (rename_tm r a) (a_Var_f (r x))"
  "rename_co r (open_co_wrt_tm g (a_Var_f x)) = open_co_wrt_tm (rename_co r g) (a_Var_f (r x))"
  by (auto simp: subst_open_tm closed_subst_def)

lemma rename_open_co:
  "rename_tm r (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co (rename_tm r a) (g_Var_f (r x))"
  "rename_co r (open_co_wrt_co g (g_Var_f x)) = open_co_wrt_co (rename_co r g) (g_Var_f (r x))"
  by (auto simp: subst_open_co closed_subst_def)

lemma cofinite_test:
  assumes exch: "\<And>x y. x |\<notin>| S \<Longrightarrow> y |\<notin>| S \<Longrightarrow> P x \<Longrightarrow> P y"
  shows "(\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> P x) = P (fresh_for S)"
proof
  assume "\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> P x"
  then obtain L where L: "\<forall>x. x |\<notin>| L \<longrightarrow> P x" by blast
  let ?x = "fresh_for (L |\<union>| S)"
  have "?x |\<notin>| L" "?x |\<notin>| S" using fresh_for_fresh[of "L |\<union>| S"] by auto
  with L show "P (fresh_for S)" using exch[of ?x "fresh_for S"] by auto
next
  assume p: "P (fresh_for S)"
  have "\<forall>x. x |\<notin>| S \<longrightarrow> P x" using exch[OF fresh_for_fresh _ p] by blast
  then show "\<exists>L. \<forall>x. x |\<notin>| L \<longrightarrow> P x" by blast
qed

section \<open>Compatibility of coercion endpoints\<close>

inductive_cases AnnCtx_ConsE: "AnnCtx ((x,s)#G)"

lemma AnnCtx_distinct: "AnnCtx G \<Longrightarrow> distinct (map fst G)"
  by (induct G) (fastforce simp: fset_of_list_elem elim!: AnnCtx_ConsE)+

lemma AnnCtx_binds_unique:
  assumes "AnnCtx G" "binds x s G" "binds x t G"
  shows "s = t"
proof -
  have "map_of G x = Some s" by (rule map_of_is_SomeI[OF AnnCtx_distinct[OF assms(1)] assms(2)])
  moreover have "map_of G x = Some t" by (rule map_of_is_SomeI[OF AnnCtx_distinct[OF assms(1)] assms(3)])
  ultimately show ?thesis by simp
qed

lemma cofinite_open_tm_inj:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| M \<Longrightarrow>
    open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)"
  shows "a = b"
proof -
  let ?S = "L |\<union>| M |\<union>| names_tm a |\<union>| names_tm b"
  let ?x = "fresh_for ?S"
  have "?x |\<notin>| L" "?x |\<notin>| M" "?x |\<notin>| names_tm a" "?x |\<notin>| names_tm b"
    using fresh_for_fresh[of ?S] by auto
  with assms close_open_tm(1)[of ?x a 0] close_open_tm(1)[of ?x b 0] show ?thesis by metis
qed

lemma cofinite_open_co_inj:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> x |\<notin>| M \<Longrightarrow>
    open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x)"
  shows "a = b"
proof -
  let ?S = "L |\<union>| M |\<union>| names_tm a |\<union>| names_tm b"
  let ?x = "fresh_for ?S"
  have "?x |\<notin>| L" "?x |\<notin>| M" "?x |\<notin>| names_tm a" "?x |\<notin>| names_tm b"
    using fresh_for_fresh[of ?S] by auto
  with assms close_open_co(1)[of ?x a 0] close_open_co(1)[of ?x b 0] show ?thesis by metis
qed
inductive_cases An_Star_E: "AnnTyping G a_Star T"
inductive_cases An_Var_E: "AnnTyping G (a_Var_f x) T"
inductive_cases An_Pi_E: "AnnTyping G (a_Pi rho A B) T"
inductive_cases An_Abs_E: "AnnTyping G (a_Abs rho A a) T"
inductive_cases An_App_E: "AnnTyping G (a_App b rho a) T"
inductive_cases An_Conv_E: "AnnTyping G (a_Conv a g) T"
inductive_cases An_CPi_E: "AnnTyping G (a_CPi phi B) T"
inductive_cases An_CAbs_E: "AnnTyping G (a_CAbs phi a) T"
inductive_cases An_CApp_E: "AnnTyping G (a_CApp a1 g) T"
inductive_cases An_Fam_E: "AnnTyping G (a_Fam F) T"
inductive_cases An_PropCong_E: "AnnIso G D (g_EqCong g1 A g2) left right"
inductive_cases An_CPiFst_E: "AnnIso G D (g_CPiFst g) left right"
inductive_cases An_IsoSym_E: "AnnIso G D (g_Sym g) left right"
inductive_cases An_IsoConv_E: "AnnIso G D (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) left right"
inductive_cases An_Assn_E: "AnnDefEq G D (g_Var_f c) left right"
inductive_cases An_Refl_E: "AnnDefEq G D (g_Refl a) left right"
inductive_cases An_EraseEq_E: "AnnDefEq G D (g_Refl2 a b g) left right"
inductive_simps An_EraseEq_simps: "AnnDefEq G D (g_Refl2 a b g) p q"
inductive_cases An_Sym_E: "AnnDefEq G D (g_Sym g) left right"
inductive_cases An_Trans_E: "AnnDefEq G D (g_Trans g1 g2) left right"
inductive_cases An_Beta_E: "AnnDefEq G D (g_Beta a1 a2) left right"
inductive_simps An_Beta_simps: "AnnDefEq G D (g_Beta a1 a2) p q"
inductive_cases An_PiCong_E: "AnnDefEq G D (g_PiCong rho g1 g2) left right"
inductive_simps An_PiCong_simps: "AnnDefEq G D (g_PiCong rho g1 g2) left right"
inductive_cases An_AbsCong_E: "AnnDefEq G D (g_AbsCong rho g1 g2) left right"
inductive_simps An_AbsCong_simps: "AnnDefEq G D (g_AbsCong rho g1 g2) left right"
inductive_cases An_AppCong_E: "AnnDefEq G D (g_AppCong g1 rho g2) left right"
inductive_cases An_PiFst_E: "AnnDefEq G D (g_PiFst g) left right"
inductive_cases An_PiSnd_E: "AnnDefEq G D (g_PiSnd g1 g2) left right"
inductive_cases An_CPiCong_E: "AnnDefEq G D (g_CPiCong g1 g3) left right"
inductive_simps An_CPiCong_simps: "AnnDefEq G D (g_CPiCong g1 g3) left right"
inductive_cases An_CAbsCong_E: "AnnDefEq G D (g_CAbsCong g1 g3 g4) left right"
inductive_simps An_CAbsCong_simps: "AnnDefEq G D (g_CAbsCong g1 g3 g4) left right"
inductive_cases An_CAppCong_E: "AnnDefEq G D (g_CAppCong g1 g2 g3) left right"
inductive_cases An_CPiSnd_E: "AnnDefEq G D (g_CPiSnd g1 g2 g3) left right"
inductive_cases An_Cast_E: "AnnDefEq G D (g_Cast g1 g2) left right"
inductive_cases An_IsoSnd_E: "AnnDefEq G D (g_IsoSnd g) left right"
lemma Ann_unique:
  "AnnPropWff G p \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> \<forall>A'. AnnTyping G a A' \<longrightarrow> A = A'"
  "AnnIso G D g p q \<Longrightarrow> \<forall>p' q'. AnnIso G D g p' q' \<longrightarrow> p = p' \<and> q = q'"
  "AnnDefEq G D g a b \<Longrightarrow> \<forall>a' b'. AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b'"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Wff

  show ?case by (rule TrueI)
next
  case An_Star

  then show ?case by (fastforce elim: An_Star_E)
next
  case An_Var

  then show ?case by (fastforce dest: AnnCtx_binds_unique elim: An_Var_E)
next
  case An_Pi

  then show ?case by (fastforce elim: An_Pi_E)
next
  case (An_Abs G A L a B rho)

  show ?case
  proof (intro allI impI)
    fix T assume other: "AnnTyping G (a_Abs rho A a) T"
    obtain M C where T: "T = a_Pi rho A C"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
        AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))"
      using other by (cases rule: An_Abs_E) auto
    have "B = C"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have IH: "\<forall>U. AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) U \<longrightarrow>
        open_tm_wrt_tm B (a_Var_f x) = U"
        using An_Abs(3)[THEN spec, of x] x(1) by simp
      have peer: "AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm C (a_Var_f x))"
        using body x(2) by blast
      show "open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm C (a_Var_f x)" using IH peer by blast
    qed
    then show "a_Pi rho A B = T" using T by simp
  qed
next
  case (An_App G b rho A B a)

  show ?case
  proof (intro allI impI)
    fix target
    assume other: "AnnTyping G (a_App b rho a) target"
    obtain alt_A alt_B where p1: "AnnTyping G b (a_Pi rho alt_A alt_B)"
      and p2: "AnnTyping G a alt_A"
      and p3: "target = (open_tm_wrt_tm alt_B a)"
      using other by (cases rule: An_App_E) auto
    have eq1: "(a_Pi rho A B) = (a_Pi rho alt_A alt_B)" using An_App(2) p1 by blast
    have eq2: "A = alt_A" using An_App(4) p2 by blast
    show "(open_tm_wrt_tm B a) = target" using eq1 eq2 p3 by simp
  qed
next
  case (An_Conv G a A g B)

  show ?case
  proof (intro allI impI)
    fix target
    assume other: "AnnTyping G (a_Conv a g) target"
    obtain alt_A alt_B where p1: "AnnTyping G a alt_A"
      and p2: "AnnDefEq G (ctx_dom G) g alt_A alt_B"
      and p3: "target = alt_B"
      using other by (cases rule: An_Conv_E) auto
    have eq1: "A = alt_A" using An_Conv(2) p1 by blast
    have eq2: "A = alt_A \<and> B = alt_B" using An_Conv(4) p2 by blast
    show "B = target" using eq1 eq2 p3 by simp
  qed
next
  case An_CPi

  then show ?case by (fastforce elim: An_CPi_E)
next
  case (An_CAbs G phi L a B)

  show ?case
  proof (intro allI impI)
    fix T assume other: "AnnTyping G (a_CAbs phi a) T"
    obtain M C where T: "T = a_CPi phi C"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
        AnnTyping ((x,Co phi)#G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co C (g_Var_f x))"
      using other by (cases rule: An_CAbs_E) auto
    have "B = C"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have IH: "\<forall>U. AnnTyping ((x,Co phi)#G) (open_tm_wrt_co a (g_Var_f x)) U \<longrightarrow>
        open_tm_wrt_co B (g_Var_f x) = U"
        using An_CAbs(3)[THEN spec, of x] x(1) by simp
      have peer: "AnnTyping ((x,Co phi)#G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co C (g_Var_f x))"
        using body x(2) by blast
      show "open_tm_wrt_co B (g_Var_f x) = open_tm_wrt_co C (g_Var_f x)" using IH peer by blast
    qed
    then show "a_CPi phi B = T" using T by simp
  qed
next
  case (An_CApp G a1 a b A1 B g)

  show ?case
  proof (intro allI impI)
    fix target
    assume other: "AnnTyping G (a_CApp a1 g) target"
    obtain alt_a alt_b alt_A1 alt_B where p1: "AnnTyping G a1 (a_CPi (Eq alt_a alt_b alt_A1) alt_B)"
      and p2: "AnnDefEq G (ctx_dom G) g alt_a alt_b"
      and p3: "target = (open_tm_wrt_co alt_B g)"
      using other by (cases rule: An_CApp_E) auto
    have eq1: "(a_CPi (Eq a b A1) B) = (a_CPi (Eq alt_a alt_b alt_A1) alt_B)" using An_CApp(2) p1 by blast
    have eq2: "a = alt_a \<and> b = alt_b" using An_CApp(4) p2 by blast
    show "(open_tm_wrt_co B g) = target" using eq1 eq2 p3 by simp
  qed
next
  case An_Fam

  then show ?case by (fastforce simp: an_toplevel_def elim: An_Fam_E)
next
  case (An_PropCong G D g1 A1 A2 g2 B1 B2 A)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnIso G D (g_EqCong g1 A g2) left_target right_target"
    obtain alt_A1 alt_A2 alt_B1 alt_B2 where p1: "AnnDefEq G D g1 alt_A1 alt_A2"
      and p2: "AnnDefEq G D g2 alt_B1 alt_B2"
      and p3: "left_target = (Eq alt_A1 alt_B1 A)"
      and p4: "right_target = (Eq alt_A2 alt_B2 A)"
      using other by (cases rule: An_PropCong_E) auto
    have eq1: "A1 = alt_A1 \<and> A2 = alt_A2" using An_PropCong(2) p1 by blast
    have eq2: "B1 = alt_B1 \<and> B2 = alt_B2" using An_PropCong(4) p2 by blast
    show "(Eq A1 B1 A) = left_target \<and> (Eq A2 B2 A) = right_target" using eq1 eq2 p3 p4 by simp
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnIso G D (g_CPiFst g) left_target right_target"
    obtain alt_phi1 alt_A2 alt_phi2 alt_B2 where p1: "AnnDefEq G D g (a_CPi alt_phi1 alt_A2) (a_CPi alt_phi2 alt_B2)"
      and p2: "left_target = alt_phi1"
      and p3: "right_target = alt_phi2"
      using other by (cases rule: An_CPiFst_E) auto
    have eq1: "(a_CPi phi1 A2) = (a_CPi alt_phi1 alt_A2) \<and> (a_CPi phi2 B2) = (a_CPi alt_phi2 alt_B2)" using An_CPiFst(2) p1 by blast
    show "phi1 = left_target \<and> phi2 = right_target" using eq1 p2 p3 by simp
  qed
next
  case (An_IsoSym G D g phi1 phi2)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnIso G D (g_Sym g) left_target right_target"
    obtain alt_phi1 alt_phi2 where p1: "AnnIso G D g alt_phi1 alt_phi2"
      and p2: "left_target = alt_phi2"
      and p3: "right_target = alt_phi1"
      using other by (cases rule: An_IsoSym_E) auto
    have eq1: "phi1 = alt_phi1 \<and> phi2 = alt_phi2" using An_IsoSym(2) p1 by blast
    show "phi2 = left_target \<and> phi1 = right_target" using eq1 p2 p3 by simp
  qed
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')

  show ?case
  proof (intro allI impI)
    fix p q
    assume "AnnIso G D (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) p q"
    then show "(Eq a1 a2 A) = p \<and> (Eq a1' a2' B) = q" by (cases rule: An_IsoConv_E) auto
  qed
next
  case An_Assn

  then show ?case by (fastforce dest: AnnCtx_binds_unique elim: An_Assn_E)
next
  case (An_Refl G a A D)

  show ?case
  proof (intro allI impI)
    fix p q
    assume "AnnDefEq G D (g_Refl a) p q"
    then show "a = p \<and> a = q" by (cases rule: An_Refl_E) auto
  qed
next
  case (An_EraseEq G a A b B g D)

  show ?case
  proof (intro allI impI)
    fix p q
    assume "AnnDefEq G D (g_Refl2 a b g) p q"
    then show "a = p \<and> b = q" by (auto simp: An_EraseEq_simps)
  qed
next
  case (An_Sym G b B a A g1 D g)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_Sym g) left_target right_target"
    obtain alt_b alt_a where p1: "AnnDefEq G D g alt_b alt_a"
      and p2: "left_target = alt_a"
      and p3: "right_target = alt_b"
      using other by (cases rule: An_Sym_E) auto
    have eq1: "b = alt_b \<and> a = alt_a" using An_Sym(8) p1 by blast
    show "a = left_target \<and> b = right_target" using eq1 p2 p3 by simp
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_Trans g1 g2) left_target right_target"
    obtain alt_a alt_a1 alt_b where p1: "AnnDefEq G D g1 alt_a alt_a1"
      and p2: "AnnDefEq G D g2 alt_a1 alt_b"
      and p3: "left_target = alt_a"
      and p4: "right_target = alt_b"
      using other by (cases rule: An_Trans_E) auto
    have eq1: "a = alt_a \<and> a1 = alt_a1" using An_Trans(2) p1 by blast
    have eq2: "a1 = alt_a1 \<and> b = alt_b" using An_Trans(4) p2 by blast
    show "a = left_target \<and> b = right_target" using eq1 eq2 p3 p4 by simp
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)

  show ?case
  proof (intro allI impI)
    fix p q
    assume "AnnDefEq G D (g_Beta a1 a2) p q"
    then show "a1 = p \<and> a2 = q" by (auto simp: An_Beta_simps)
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)

  show ?case
  proof (intro allI impI)
    fix a' b' assume other: "AnnDefEq G D (g_PiCong rho g1 g2) a' b'"

    obtain X Y M C1 C2 C3 where dom: "AnnDefEq G D g1 X Y"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
          AnnDefEq ((x,Tm X)#G) D (open_co_wrt_tm g2 (a_Var_f x))
            (open_tm_wrt_tm C1 (a_Var_f x)) (open_tm_wrt_tm C2 (a_Var_f x))"
      and cast': "\<forall>x. x |\<notin>| M \<longrightarrow> open_tm_wrt_tm C3 (a_Var_f x) = open_tm_wrt_tm C2 (a_Conv (a_Var_f x) (g_Sym g1))"
      and a': "a' = a_Pi rho X C1" and b': "b' = a_Pi rho Y C3"
      using other by (simp only: An_PiCong_simps, blast)

    have dom1: "A1 = X" and dom2: "A2 = Y" using An_PiCong(2) dom by blast+

    have bodies: "open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm C1 (a_Var_f x) \<and>
        open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm C2 (a_Var_f x)"
      if "x |\<notin>| L" "x |\<notin>| M" for x
    proof -
      have IH: "\<forall>t u. AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm g2 (a_Var_f x)) t u \<longrightarrow> open_tm_wrt_tm B1 (a_Var_f x) = t \<and> open_tm_wrt_tm B2 (a_Var_f x) = u"
        using An_PiCong(3)[THEN spec, of x] that(1) by simp
      have peer: "AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm C1 (a_Var_f x)) (open_tm_wrt_tm C2 (a_Var_f x))"
        using body that(2) dom1 by blast
      show ?thesis using IH peer by blast
    qed

    have b1: "B1 = C1"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm C1 (a_Var_f x)" using bodies[OF x] by blast
    qed
    have mid: "B2 = C2"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_tm B2 (a_Var_f x) = open_tm_wrt_tm C2 (a_Var_f x)" using bodies[OF x] by blast
    qed

    have b3: "B3 = C3"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have l: "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))" using An_PiCong(4)[THEN spec, of x] x(1) by simp
      have r: "open_tm_wrt_tm C3 (a_Var_f x) = open_tm_wrt_tm C2 (a_Conv (a_Var_f x) (g_Sym g1))" using cast'[THEN spec, of x] x(2) by simp
      show "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm C3 (a_Var_f x)" using l r mid by simp
    qed
    show "a_Pi rho A1 B1 = a' \<and> a_Pi rho A2 B3 = b'"
      using dom1 dom2 b1 b3 a' b' by simp
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)

  show ?case
  proof (intro allI impI)
    fix a' b' assume other: "AnnDefEq G D (g_AbsCong rho g1 g2) a' b'"

    obtain X Y M C1 C2 C3 where dom: "AnnDefEq G D g1 X Y"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
          AnnDefEq ((x,Tm X)#G) D (open_co_wrt_tm g2 (a_Var_f x))
            (open_tm_wrt_tm C1 (a_Var_f x)) (open_tm_wrt_tm C2 (a_Var_f x))"
      and cast': "\<forall>x. x |\<notin>| M \<longrightarrow> open_tm_wrt_tm C3 (a_Var_f x) = open_tm_wrt_tm C2 (a_Conv (a_Var_f x) (g_Sym g1))"
      and a': "a' = a_Abs rho X C1" and b': "b' = a_Abs rho Y C3"
      using other by (simp only: An_AbsCong_simps, blast)

    have dom1: "A1 = X" and dom2: "A2 = Y" using An_AbsCong(2) dom by blast+

    have bodies: "open_tm_wrt_tm b1 (a_Var_f x) = open_tm_wrt_tm C1 (a_Var_f x) \<and>
        open_tm_wrt_tm b2 (a_Var_f x) = open_tm_wrt_tm C2 (a_Var_f x)"
      if "x |\<notin>| L" "x |\<notin>| M" for x
    proof -
      have IH: "\<forall>t u. AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm g2 (a_Var_f x)) t u \<longrightarrow> open_tm_wrt_tm b1 (a_Var_f x) = t \<and> open_tm_wrt_tm b2 (a_Var_f x) = u"
        using An_AbsCong(3)[THEN spec, of x] that(1) by simp
      have peer: "AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm C1 (a_Var_f x)) (open_tm_wrt_tm C2 (a_Var_f x))"
        using body that(2) dom1 by blast
      show ?thesis using IH peer by blast
    qed

    have b1: "b1 = C1"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_tm b1 (a_Var_f x) = open_tm_wrt_tm C1 (a_Var_f x)" using bodies[OF x] by blast
    qed
    have mid: "b2 = C2"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_tm b2 (a_Var_f x) = open_tm_wrt_tm C2 (a_Var_f x)" using bodies[OF x] by blast
    qed

    have b3: "b3 = C3"
    proof (rule cofinite_open_tm_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have l: "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))" using An_AbsCong(4)[THEN spec, of x] x(1) by simp
      have r: "open_tm_wrt_tm C3 (a_Var_f x) = open_tm_wrt_tm C2 (a_Conv (a_Var_f x) (g_Sym g1))" using cast'[THEN spec, of x] x(2) by simp
      show "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm C3 (a_Var_f x)" using l r mid by simp
    qed
    show "a_Abs rho A1 b1 = a' \<and> a_Abs rho A2 b3 = b'"
      using dom1 dom2 b1 b3 a' b' by simp
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_AppCong g1 rho g2) left_target right_target"
    obtain alt_a1 alt_b1 alt_a2 alt_b2 where p1: "AnnDefEq G D g1 alt_a1 alt_b1"
      and p2: "AnnDefEq G D g2 alt_a2 alt_b2"
      and p3: "left_target = (a_App alt_a1 rho alt_a2)"
      and p4: "right_target = (a_App alt_b1 rho alt_b2)"
      using other by (cases rule: An_AppCong_E) auto
    have eq1: "a1 = alt_a1 \<and> b1 = alt_b1" using An_AppCong(2) p1 by blast
    have eq2: "a2 = alt_a2 \<and> b2 = alt_b2" using An_AppCong(4) p2 by blast
    show "(a_App a1 rho a2) = left_target \<and> (a_App b1 rho b2) = right_target" using eq1 eq2 p3 p4 by simp
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_PiFst g) left_target right_target"
    obtain alt_rho alt_A1 alt_B1 alt_A2 alt_B2 where p1: "AnnDefEq G D g (a_Pi alt_rho alt_A1 alt_B1) (a_Pi alt_rho alt_A2 alt_B2)"
      and p2: "left_target = alt_A1"
      and p3: "right_target = alt_A2"
      using other by (cases rule: An_PiFst_E) auto
    have eq1: "(a_Pi rho A1 B1) = (a_Pi alt_rho alt_A1 alt_B1) \<and> (a_Pi rho A2 B2) = (a_Pi alt_rho alt_A2 alt_B2)" using An_PiFst(2) p1 by blast
    show "A1 = left_target \<and> A2 = right_target" using eq1 p2 p3 by simp
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_PiSnd g1 g2) left_target right_target"
    obtain alt_rho alt_A1 alt_B1 alt_A2 alt_B2 alt_a1 alt_a2 where p1: "AnnDefEq G D g1 (a_Pi alt_rho alt_A1 alt_B1) (a_Pi alt_rho alt_A2 alt_B2)"
      and p2: "AnnDefEq G D g2 alt_a1 alt_a2"
      and p3: "left_target = (open_tm_wrt_tm alt_B1 alt_a1)"
      and p4: "right_target = (open_tm_wrt_tm alt_B2 alt_a2)"
      using other by (cases rule: An_PiSnd_E) auto
    have eq1: "(a_Pi rho A1 B1) = (a_Pi alt_rho alt_A1 alt_B1) \<and> (a_Pi rho A2 B2) = (a_Pi alt_rho alt_A2 alt_B2)" using An_PiSnd(2) p1 by blast
    have eq2: "a1 = alt_a1 \<and> a2 = alt_a2" using An_PiSnd(4) p2 by blast
    show "(open_tm_wrt_tm B1 a1) = left_target \<and> (open_tm_wrt_tm B2 a2) = right_target" using eq1 eq2 p3 p4 by simp
  qed
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)

  show ?case
  proof (intro allI impI)
    fix a' b' assume other: "AnnDefEq G D (g_CPiCong g1 g3) a' b'"

    obtain X Y M C1 C2 C3 where dom: "AnnIso G D g1 X Y"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
          AnnDefEq ((x,Co X)#G) D (open_co_wrt_co g3 (g_Var_f x))
            (open_tm_wrt_co C1 (g_Var_f x)) (open_tm_wrt_co C2 (g_Var_f x))"
      and cast': "\<forall>x. x |\<notin>| M \<longrightarrow> open_tm_wrt_co C3 (g_Var_f x) = open_tm_wrt_co C2 (g_Cast (g_Var_f x) (g_Sym g1))"
      and a': "a' = a_CPi X C1" and b': "b' = a_CPi Y C3"
      using other by (simp only: An_CPiCong_simps, blast)

    have dom1: "phi1 = X" and dom2: "phi2 = Y" using An_CPiCong(2) dom by blast+

    have bodies: "open_tm_wrt_co B1 (g_Var_f x) = open_tm_wrt_co C1 (g_Var_f x) \<and>
        open_tm_wrt_co B2 (g_Var_f x) = open_tm_wrt_co C2 (g_Var_f x)"
      if "x |\<notin>| L" "x |\<notin>| M" for x
    proof -
      have IH: "\<forall>t u. AnnDefEq ((x,Co phi1)#G) D (open_co_wrt_co g3 (g_Var_f x)) t u \<longrightarrow> open_tm_wrt_co B1 (g_Var_f x) = t \<and> open_tm_wrt_co B2 (g_Var_f x) = u"
        using An_CPiCong(3)[THEN spec, of x] that(1) by simp
      have peer: "AnnDefEq ((x,Co phi1)#G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co C1 (g_Var_f x)) (open_tm_wrt_co C2 (g_Var_f x))"
        using body that(2) dom1 by blast
      show ?thesis using IH peer by blast
    qed

    have b1: "B1 = C1"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_co B1 (g_Var_f x) = open_tm_wrt_co C1 (g_Var_f x)" using bodies[OF x] by blast
    qed
    have mid: "B2 = C2"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_co B2 (g_Var_f x) = open_tm_wrt_co C2 (g_Var_f x)" using bodies[OF x] by blast
    qed

    have b3: "B3 = C3"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have l: "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1))" using An_CPiCong(4)[THEN spec, of x] x(1) by simp
      have r: "open_tm_wrt_co C3 (g_Var_f x) = open_tm_wrt_co C2 (g_Cast (g_Var_f x) (g_Sym g1))" using cast'[THEN spec, of x] x(2) by simp
      show "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co C3 (g_Var_f x)" using l r mid by simp
    qed
    show "a_CPi phi1 B1 = a' \<and> a_CPi phi2 B3 = b'"
      using dom1 dom2 b1 b3 a' b' by simp
  qed
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)

  show ?case
  proof (intro allI impI)
    fix a' b' assume other: "AnnDefEq G D (g_CAbsCong g1 g3 g4) a' b'"

    obtain X Y M C1 C2 C3 where dom: "AnnIso G D g1 X Y"
      and body: "\<forall>x. x |\<notin>| M \<longrightarrow>
          AnnDefEq ((x,Co X)#G) D (open_co_wrt_co g3 (g_Var_f x))
            (open_tm_wrt_co C1 (g_Var_f x)) (open_tm_wrt_co C2 (g_Var_f x))"
      and cast': "\<forall>x. x |\<notin>| M \<longrightarrow> open_tm_wrt_co C3 (g_Var_f x) = open_tm_wrt_co C2 (g_Cast (g_Var_f x) (g_Sym g1))"
      and a': "a' = a_CAbs X C1" and b': "b' = a_CAbs Y C3"
      using other by (simp only: An_CAbsCong_simps, blast)

    have dom1: "phi1 = X" and dom2: "phi2 = Y" using An_CAbsCong(2) dom by blast+

    have bodies: "open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co C1 (g_Var_f x) \<and>
        open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co C2 (g_Var_f x)"
      if "x |\<notin>| L" "x |\<notin>| M" for x
    proof -
      have IH: "\<forall>t u. AnnDefEq ((x,Co phi1)#G) D (open_co_wrt_co g3 (g_Var_f x)) t u \<longrightarrow> open_tm_wrt_co a1 (g_Var_f x) = t \<and> open_tm_wrt_co a2 (g_Var_f x) = u"
        using An_CAbsCong(3)[THEN spec, of x] that(1) by simp
      have peer: "AnnDefEq ((x,Co phi1)#G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co C1 (g_Var_f x)) (open_tm_wrt_co C2 (g_Var_f x))"
        using body that(2) dom1 by blast
      show ?thesis using IH peer by blast
    qed

    have b1: "a1 = C1"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co C1 (g_Var_f x)" using bodies[OF x] by blast
    qed
    have mid: "a2 = C2"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      show "open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co C2 (g_Var_f x)" using bodies[OF x] by blast
    qed

    have b3: "a3 = C3"
    proof (rule cofinite_open_co_inj[where L=L and M=M])
      fix x assume x: "x |\<notin>| L" "x |\<notin>| M"
      have l: "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))" using An_CAbsCong(4)[THEN spec, of x] x(1) by simp
      have r: "open_tm_wrt_co C3 (g_Var_f x) = open_tm_wrt_co C2 (g_Cast (g_Var_f x) (g_Sym g1))" using cast'[THEN spec, of x] x(2) by simp
      show "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co C3 (g_Var_f x)" using l r mid by simp
    qed
    show "a_CAbs phi1 a1 = a' \<and> a_CAbs phi2 a3 = b'"
      using dom1 dom2 b1 b3 a' b' by simp
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_CAppCong g1 g2 g3) left_target right_target"
    obtain alt_a1 alt_b1 alt_a2 alt_b2 alt_a3 alt_b3 where p1: "AnnDefEq G D g1 alt_a1 alt_b1"
      and p2: "AnnDefEq G (ctx_dom G) g2 alt_a2 alt_b2"
      and p3: "AnnDefEq G (ctx_dom G) g3 alt_a3 alt_b3"
      and p4: "left_target = (a_CApp alt_a1 g2)"
      and p5: "right_target = (a_CApp alt_b1 g3)"
      using other by (cases rule: An_CAppCong_E) auto
    have eq1: "a1 = alt_a1 \<and> b1 = alt_b1" using An_CAppCong(2) p1 by blast
    have eq2: "a2 = alt_a2 \<and> b2 = alt_b2" using An_CAppCong(4) p2 by blast
    have eq3: "a3 = alt_a3 \<and> b3 = alt_b3" using An_CAppCong(6) p3 by blast
    show "(a_CApp a1 g2) = left_target \<and> (a_CApp b1 g3) = right_target" using eq1 eq2 eq3 p4 p5 by simp
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_CPiSnd g1 g2 g3) left_target right_target"
    obtain alt_a alt_a_p alt_A alt_B1 alt_b alt_b_p alt_B alt_B2 where p1: "AnnDefEq G D g1 (a_CPi (Eq alt_a alt_a_p alt_A) alt_B1) (a_CPi (Eq alt_b alt_b_p alt_B) alt_B2)"
      and p2: "AnnDefEq G (ctx_dom G) g2 alt_a alt_a_p"
      and p3: "AnnDefEq G (ctx_dom G) g3 alt_b alt_b_p"
      and p4: "left_target = (open_tm_wrt_co alt_B1 g2)"
      and p5: "right_target = (open_tm_wrt_co alt_B2 g3)"
      using other by (cases rule: An_CPiSnd_E) auto
    have eq1: "(a_CPi (Eq a a' A) B1) = (a_CPi (Eq alt_a alt_a_p alt_A) alt_B1) \<and> (a_CPi (Eq b b' B) B2) = (a_CPi (Eq alt_b alt_b_p alt_B) alt_B2)" using An_CPiSnd(2) p1 by blast
    have eq2: "a = alt_a \<and> a' = alt_a_p" using An_CPiSnd(4) p2 by blast
    have eq3: "b = alt_b \<and> b' = alt_b_p" using An_CPiSnd(6) p3 by blast
    show "(open_tm_wrt_co B1 g2) = left_target \<and> (open_tm_wrt_co B2 g3) = right_target" using eq1 eq2 eq3 p4 p5 by simp
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_Cast g1 g2) left_target right_target"
    obtain alt_a alt_a_p alt_A alt_b alt_b_p alt_B where p1: "AnnDefEq G D g1 alt_a alt_a_p"
      and p2: "AnnIso G D g2 (Eq alt_a alt_a_p alt_A) (Eq alt_b alt_b_p alt_B)"
      and p3: "left_target = alt_b"
      and p4: "right_target = alt_b_p"
      using other by (cases rule: An_Cast_E) auto
    have eq1: "a = alt_a \<and> a' = alt_a_p" using An_Cast(2) p1 by blast
    have eq2: "(Eq a a' A) = (Eq alt_a alt_a_p alt_A) \<and> (Eq b b' B) = (Eq alt_b alt_b_p alt_B)" using An_Cast(4) p2 by blast
    show "b = left_target \<and> b' = right_target" using eq1 eq2 p3 p4 by simp
  qed
next
  case (An_IsoSnd G D g a a' A b b' B)

  show ?case
  proof (intro allI impI)
    fix left_target right_target
    assume other: "AnnDefEq G D (g_IsoSnd g) left_target right_target"
    obtain alt_a alt_a_p alt_A alt_b alt_b_p alt_B where p1: "AnnIso G D g (Eq alt_a alt_a_p alt_A) (Eq alt_b alt_b_p alt_B)"
      and p2: "left_target = alt_A"
      and p3: "right_target = alt_B"
      using other by (cases rule: An_IsoSnd_E) auto
    have eq1: "(Eq a a' A) = (Eq alt_a alt_a_p alt_A) \<and> (Eq b b' B) = (Eq alt_b alt_b_p alt_B)" using An_IsoSnd(2) p1 by blast
    show "A = left_target \<and> B = right_target" using eq1 p2 p3 by simp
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

definition compatible_types :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "compatible_types G a b \<longleftrightarrow>
    (\<exists>A B h. AnnTyping G a A \<and> AnnTyping G b B \<and> AnnDefEq G (ctx_dom G) h A B)"

lemma AnnTyping_ctx: "AnnTyping G a A \<Longrightarrow> AnnCtx G"
  using Ann_scoped(2) by blast

lemma AnnTyping_Star: "AnnTyping G a A \<Longrightarrow> AnnTyping G a_Star a_Star"
  using An_Star AnnTyping_ctx by blast

lemma common_type_compatible:
  "AnnTyping G a A \<Longrightarrow> AnnTyping G b A \<Longrightarrow> compatible_types G a b"
  using AnnTyping_valid(2) An_Refl unfolding compatible_types_def by blast

lemma erased_types_compatible:
  assumes a: "AnnTyping G a A" and b: "AnnTyping G b B" and eq: "erase_tm A = erase_tm B"
  shows "compatible_types G a b"
proof -
  have type_eq: "AnnDefEq G (ctx_dom G) (g_Refl2 A B (g_Refl a_Star)) A B"
    by (rule An_EraseEq[OF AnnTyping_valid(2)[OF a] AnnTyping_valid(2)[OF b] eq An_Refl[OF AnnTyping_Star[OF a]]])
  show ?thesis using type_eq a b by (auto simp: compatible_types_def)
qed

lemma AnnTypeEq_sym:
  assumes g: "AnnDefEq G D g A B" and A: "AnnTyping G A a_Star" and B: "AnnTyping G B a_Star"
  shows "AnnDefEq G D (g_Sym g) B A"
  by (rule An_Sym[OF A B An_Refl[OF AnnTyping_Star[OF A]] g])

lemma AnnTypeEq_trans:
  assumes g: "AnnDefEq G D g A B" and h: "AnnDefEq G D h B C"
    and A: "AnnTyping G A a_Star" and B: "AnnTyping G B a_Star"
  shows "AnnDefEq G D (g_Trans g h) A C"
  by (rule An_Trans[OF g h A B An_Refl[OF AnnTyping_Star[OF A]]])

inductive_cases AnnWff_EqE: "AnnPropWff G (Eq a b A)"

lemma AnnWff_left_type:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> AnnTyping G A a_Star"
  by (meson AnnWff_EqE AnnTyping_valid(2))

lemma AnnWff_compatible:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> compatible_types G a b"
  by (meson AnnWff_EqE erased_types_compatible)

lemma AnnTyping_Pi_parts:
  "AnnTyping G (a_Pi r A B) T \<Longrightarrow> T = a_Star \<and> AnnTyping G A a_Star"
  by (erule AnnTyping_PiE) auto

lemma AnnTyping_CPi_parts:
  "AnnTyping G (a_CPi p B) T \<Longrightarrow> T = a_Star \<and> AnnPropWff G p"
  by (erule AnnTyping_CPiE) auto

lemma close_tm_avoids_fv:
  "x |\<notin>| fv_tm_tm_tm (close_tm_tm d x a)"
  "x |\<notin>| fv_tm_tm_brs (close_tm_brs d x b)"
  "x |\<notin>| fv_tm_tm_co (close_tm_co d x g)"
  "x |\<notin>| fv_tm_tm_constraint (close_tm_prop d x p)"
  by (induct a and b and g and p arbitrary: d and d and d and d
      rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma replace_tm_fixed_fv:
  "x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> subst_tm (replace_tm x u) g_Var_f a = a"
  "x |\<notin>| fv_tm_tm_brs b \<Longrightarrow> subst_brs (replace_tm x u) g_Var_f b = b"
  "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> subst_co (replace_tm x u) g_Var_f g = g"
  "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> subst_prop (replace_tm x u) g_Var_f p = p"
  by (induct a and b and g and p rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: replace_tm_def)

lemma subst_open_tm_term:
  "closed_subst (replace_tm x u) g_Var_f \<Longrightarrow> x |\<notin>| fv_tm_tm_tm b \<Longrightarrow>
   subst_tm (replace_tm x u) g_Var_f (open_tm_wrt_tm b (a_Var_f x)) = open_tm_wrt_tm b u"
  by (simp add: subst_open_tm replace_tm_fixed_fv(1) replace_tm_def)

lemma subst_open_tm_coercion:
  "closed_subst (replace_tm x u) g_Var_f \<Longrightarrow> x |\<notin>| fv_tm_tm_co g \<Longrightarrow>
   subst_co (replace_tm x u) g_Var_f (open_co_wrt_tm g (a_Var_f x)) = open_co_wrt_tm g u"
  by (simp add: subst_open_tm replace_tm_fixed_fv(3) replace_tm_def)

lemma typing_subst_tm_at:
  assumes body: "AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and ext: "ctx_extends G H"
    and fresh: "x |\<notin>| names_ctx G" "x |\<notin>| names_tm A" "x |\<notin>| fv_tm_tm_tm b" "x |\<notin>| fv_tm_tm_tm B"
    and arg: "AnnTyping H u A"
  shows "AnnTyping H (open_tm_wrt_tm b u) (open_tm_wrt_tm B u)"
proof -
  let ?f = "replace_tm x u"
  have rel: "subst_context ?f g_Var_f ((x,Tm A)#G) H"
    by (rule context_replace_tm[OF ext fresh(1,2) arg])
  have ready: "ready_subst ?f g_Var_f (finsert x (fv_tm_tm_tm u))"
    using Ann_scoped(2)[OF arg] by (intro ready_replace_tm) blast
  have "AnnTyping H (subst_tm ?f g_Var_f (open_tm_wrt_tm b (a_Var_f x)))
      (subst_tm ?f g_Var_f (open_tm_wrt_tm B (a_Var_f x)))"
    using Ann_subst(2)[OF ready body] rel by blast
  then show ?thesis
    unfolding subst_open_tm_term[OF ready_subst_closed[OF ready] fresh(3)]
      subst_open_tm_term[OF ready_subst_closed[OF ready] fresh(4)] .
qed

lemma available_replace_tm:
  assumes ext: "ctx_extends G H" and x: "x |\<notin>| names_ctx G"
  shows "subst_available (replace_tm x u) g_Var_f ((x,Tm A)#G) D H (ctx_dom G)"
  unfolding subst_available_def
proof (intro allI impI)
  fix y a b B
  assume src: "binds y (Co (Eq a b B)) ((x,Tm A)#G)" and "y |\<in>| D"
  have bind: "binds y (Co (Eq a b B)) G" using src by simp
  have a: "x |\<notin>| names_tm a" and b: "x |\<notin>| names_tm b"
    using names_ctx_bind[OF bind] x by (auto simp: fsubset_iff)
  show "AnnDefEq H (ctx_dom G) (g_Var_f y) (subst_tm (replace_tm x u) g_Var_f a) (subst_tm (replace_tm x u) g_Var_f b)"
    unfolding replace_tm_fixed[OF a] replace_tm_fixed[OF b]
    by (rule An_Assn[OF ctx_extends_ctx[OF ext] ctx_extends_binds[OF ext bind] ctx_dom_bind[OF bind]])
qed

lemma defeq_subst_tm_at:
  assumes body: "AnnDefEq ((x,Tm A)#G) D (open_co_wrt_tm g (a_Var_f x))
      (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    and ext: "ctx_extends G H"
    and fresh: "x |\<notin>| names_ctx G" "x |\<notin>| names_tm A" "x |\<notin>| fv_tm_tm_tm b"
      "x |\<notin>| fv_tm_tm_tm B" "x |\<notin>| fv_tm_tm_co g"
    and arg: "AnnTyping H u A"
  shows "AnnDefEq H (ctx_dom G) (open_co_wrt_tm g u) (open_tm_wrt_tm b u) (open_tm_wrt_tm B u)"
proof -
  let ?f = "replace_tm x u"
  have rel: "subst_context ?f g_Var_f ((x,Tm A)#G) H"
    by (rule context_replace_tm[OF ext fresh(1,2) arg])
  have avail: "subst_available ?f g_Var_f ((x,Tm A)#G) D H (ctx_dom G)"
    by (rule available_replace_tm[OF ext fresh(1)])
  have ready: "ready_subst ?f g_Var_f (finsert x (fv_tm_tm_tm u))"
    using Ann_scoped(2)[OF arg] by (intro ready_replace_tm) blast
  have "AnnDefEq H (ctx_dom G) (subst_co ?f g_Var_f (open_co_wrt_tm g (a_Var_f x)))
      (subst_tm ?f g_Var_f (open_tm_wrt_tm b (a_Var_f x)))
      (subst_tm ?f g_Var_f (open_tm_wrt_tm B (a_Var_f x)))"
    using Ann_subst(4)[OF ready body] rel avail by blast
  then show ?thesis
    unfolding subst_open_tm_term[OF ready_subst_closed[OF ready] fresh(3)]
      subst_open_tm_term[OF ready_subst_closed[OF ready] fresh(4)]
      subst_open_tm_coercion[OF ready_subst_closed[OF ready] fresh(5)] .
qed

lemma open_closed_cast_tm:
  assumes B: "x |\<notin>| fv_tm_tm_tm B" and g: "x |\<notin>| fv_tm_tm_co g" "scoped_co 0 0 g"
  shows "open_tm_wrt_tm (close_tm_tm 0 x (open_tm_wrt_tm B (a_Conv (a_Var_f x) (g_Sym g)))) (a_Var_f y) =
    open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g))"
proof -
  let ?C = "close_tm_tm 0 x (open_tm_wrt_tm B (a_Conv (a_Var_f x) (g_Sym g)))"
  let ?f = "replace_tm x (a_Var_f y)"
  have closed: "closed_subst ?f g_Var_f"
    by (rule ready_subst_closed[OF ready_replace_tm]) simp
  have "open_tm_wrt_tm ?C (a_Var_f y) = subst_tm ?f g_Var_f (open_tm_wrt_tm ?C (a_Var_f x))"
    by (rule sym, rule subst_open_tm_term[OF closed close_tm_avoids_fv(1)])
  also have "... = subst_tm ?f g_Var_f (open_tm_wrt_tm B (a_Conv (a_Var_f x) (g_Sym g)))" by simp
  also have "... = open_tm_wrt_tm (subst_tm ?f g_Var_f B) (subst_tm ?f g_Var_f (a_Conv (a_Var_f x) (g_Sym g)))"
    by (rule subst_open_tm[OF closed])
  also have "... = open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g))"
    unfolding replace_tm_fixed_fv(1)[OF B] by (simp add: replace_tm_fixed_fv(3)[OF g(1)] replace_tm_def)
  finally show ?thesis .
qed

lemma compatible_abs_cong:
  assumes g: "AnnDefEq G D g1 A1 A2" and D: "D |\<subseteq>| ctx_dom G"
    and A1: "AnnTyping G A1 a_Star" and A2: "AnnTyping G A2 a_Star"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      compatible_types ((x,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    and cast: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
    and relevance1: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
    and relevance3: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
  shows "compatible_types G (a_Abs r A1 b1) (a_Abs r A2 b3)"
proof -
  let ?S = "L |\<union>| names_ctx G |\<union>| names_tm A1 |\<union>| fv_tm_tm_tm b1 |\<union>| fv_tm_tm_tm b2 |\<union>| fv_tm_tm_co g1"
  let ?x = "fresh_for ?S"
  let ?Gx = "(?x,Tm A1)#G"
  let ?M = "L |\<union>| ctx_dom G"
  have x: "?x |\<notin>| L" "?x |\<notin>| names_ctx G" "?x |\<notin>| names_tm A1"
    "?x |\<notin>| fv_tm_tm_tm b1" "?x |\<notin>| fv_tm_tm_tm b2" "?x |\<notin>| fv_tm_tm_co g1"
    using fresh_for_fresh[of ?S] by auto
  obtain T1 T2 h where ty1: "AnnTyping ?Gx (open_tm_wrt_tm b1 (a_Var_f ?x)) T1"
    and ty2: "AnnTyping ?Gx (open_tm_wrt_tm b2 (a_Var_f ?x)) T2"
    and eq: "AnnDefEq ?Gx (ctx_dom ?Gx) h T1 T2"
    using body x(1) unfolding compatible_types_def by blast
  let ?B1 = "close_tm_tm 0 ?x T1"
  let ?B2 = "close_tm_tm 0 ?x T2"
  let ?B3 = "close_tm_tm 0 ?x (open_tm_wrt_tm ?B2 (a_Conv (a_Var_f ?x) (g_Sym g1)))"
  let ?k = "close_tm_co 0 ?x h"
  have x_B1: "?x |\<notin>| fv_tm_tm_tm ?B1" and x_B2: "?x |\<notin>| fv_tm_tm_tm ?B2" and x_k: "?x |\<notin>| fv_tm_tm_co ?k"
    by (rule close_tm_avoids_fv)+
  have body1: "AnnTyping H (open_tm_wrt_tm b1 u) (open_tm_wrt_tm ?B1 u)"
    if "ctx_extends G H" "AnnTyping H u A1" for H u
  proof -
    have src: "AnnTyping ?Gx (open_tm_wrt_tm b1 (a_Var_f ?x)) (open_tm_wrt_tm ?B1 (a_Var_f ?x))"
      using ty1 by simp
    show ?thesis using typing_subst_tm_at[OF src that(1) x(2,3,4) x_B1 that(2)] .
  qed
  have body2: "AnnTyping H (open_tm_wrt_tm b2 u) (open_tm_wrt_tm ?B2 u)"
    if "ctx_extends G H" "AnnTyping H u A1" for H u
  proof -
    have src: "AnnTyping ?Gx (open_tm_wrt_tm b2 (a_Var_f ?x)) (open_tm_wrt_tm ?B2 (a_Var_f ?x))"
      using ty2 by simp
    show ?thesis using typing_subst_tm_at[OF src that(1) x(2,3,5) x_B2 that(2)] .
  qed
  have codom1: "AnnTyping H (open_tm_wrt_tm ?B1 u) a_Star"
    if "ctx_extends G H" "AnnTyping H u A1" for H u
  proof -
    have src: "AnnTyping ?Gx (open_tm_wrt_tm ?B1 (a_Var_f ?x)) (open_tm_wrt_tm a_Star (a_Var_f ?x))"
      using AnnTyping_valid(2)[OF ty1] by simp
    show ?thesis using typing_subst_tm_at[OF src that(1) x(2,3) x_B1 _ that(2)] by simp
  qed
  have codom2: "AnnTyping H (open_tm_wrt_tm ?B2 u) a_Star"
    if "ctx_extends G H" "AnnTyping H u A1" for H u
  proof -
    have src: "AnnTyping ?Gx (open_tm_wrt_tm ?B2 (a_Var_f ?x)) (open_tm_wrt_tm a_Star (a_Var_f ?x))"
      using AnnTyping_valid(2)[OF ty2] by simp
    show ?thesis using typing_subst_tm_at[OF src that(1) x(2,3) x_B2 _ that(2)] by simp
  qed
  have codom_eq: "AnnDefEq H (ctx_dom G) (open_co_wrt_tm ?k u)
      (open_tm_wrt_tm ?B1 u) (open_tm_wrt_tm ?B2 u)"
    if "ctx_extends G H" "AnnTyping H u A1" for H u
  proof -
    have src: "AnnDefEq ?Gx (ctx_dom ?Gx) (open_co_wrt_tm ?k (a_Var_f ?x))
        (open_tm_wrt_tm ?B1 (a_Var_f ?x)) (open_tm_wrt_tm ?B2 (a_Var_f ?x))"
      using eq by simp
    show ?thesis using defeq_subst_tm_at[OF src that(1) x(2,3) x_B1 x_B2 x_k that(2)] .
  qed
  have cast_type: "open_tm_wrt_tm ?B3 (a_Var_f y) =
    open_tm_wrt_tm ?B2 (a_Conv (a_Var_f y) (g_Sym g1))" for y
    using open_closed_cast_tm[OF x_B2 x(6)] Ann_scoped(4)[OF g] by blast
  have ctx: "AnnCtx G" by (rule AnnTyping_ctx[OF A1])
  have refl_ext: "ctx_extends G G" using ctx by (auto simp: ctx_extends_def)
  have left_ext: "ctx_extends G ((y,Tm A1)#G)" if "y |\<notin>| ?M" for y
  proof -
    have fresh: "y |\<notin>| ctx_dom G" using that by auto
    have "AnnCtx ((y,Tm A1)#G)" using An_ConsTm[OF ctx A1 fresh] by simp
    then show ?thesis by (auto simp: ctx_extends_def)
  qed
  have right_ext: "ctx_extends G ((y,Tm A2)#G)" if "y |\<notin>| ?M" for y
  proof -
    have fresh: "y |\<notin>| ctx_dom G" using that by auto
    have "AnnCtx ((y,Tm A2)#G)" using An_ConsTm[OF ctx A2 fresh] by simp
    then show ?thesis by (auto simp: ctx_extends_def)
  qed
  have var1: "AnnTyping ((y,Tm A1)#G) (a_Var_f y) A1" if "y |\<notin>| ?M" for y
    using ctx_extends_ctx[OF left_ext[OF that]] by (auto intro: An_Var)
  have var2: "AnnTyping ((y,Tm A2)#G) (a_Var_f y) A2" if "y |\<notin>| ?M" for y
    using ctx_extends_ctx[OF right_ext[OF that]] by (auto intro: An_Var)
  have full: "AnnDefEq G (ctx_dom G) g1 A1 A2" using availability_mono(4)[OF g] D by blast
  have sym: "AnnDefEq G (ctx_dom G) (g_Sym g1) A2 A1"
    by (rule AnnTypeEq_sym[OF full A1 A2])
  have cast_arg: "AnnTyping ((y,Tm A2)#G) (a_Conv (a_Var_f y) (g_Sym g1)) A1"
    if "y |\<notin>| ?M" for y
  proof -
    let ?H = "(y,Tm A2)#G"
    have ext: "ctx_extends G ?H" by (rule right_ext[OF that])
    have sym': "AnnDefEq ?H (ctx_dom ?H) (g_Sym g1) A2 A1"
      using Ann_weak(4)[OF sym] ctx_extends_dom[OF ext] ext by blast
    have A1': "AnnTyping ?H A1 a_Star" using Ann_weak(2)[OF A1] ext by blast
    show ?thesis by (rule An_Conv[OF var2[OF that] sym' A1'])
  qed
  have c1: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnTyping ((y,Tm A1)#G) (open_tm_wrt_tm ?B1 (a_Var_f y)) a_Star"
    using codom1 left_ext var1 by blast
  have c2: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnTyping ((y,Tm A1)#G) (open_tm_wrt_tm ?B2 (a_Var_f y)) a_Star"
    using codom2 left_ext var1 by blast
  have c3: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnTyping ((y,Tm A2)#G) (open_tm_wrt_tm ?B3 (a_Var_f y)) a_Star"
    using codom2 right_ext cast_arg cast_type by metis
  have ty_b1: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnTyping ((y,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm ?B1 (a_Var_f y))"
    using body1 left_ext var1 by blast
  have ty_b3: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnTyping ((y,Tm A2)#G) (open_tm_wrt_tm b3 (a_Var_f y)) (open_tm_wrt_tm ?B3 (a_Var_f y))"
  proof (intro allI impI)
    fix y assume y: "y |\<notin>| ?M"
    then have src: "open_tm_wrt_tm b3 (a_Var_f y) = open_tm_wrt_tm b2 (a_Conv (a_Var_f y) (g_Sym g1))"
      using cast by auto
    show "AnnTyping ((y,Tm A2)#G) (open_tm_wrt_tm b3 (a_Var_f y)) (open_tm_wrt_tm ?B3 (a_Var_f y))"
      unfolding src cast_type by (rule body2[OF right_ext[OF y] cast_arg[OF y]])
  qed
  have rho1: "\<forall>y. y |\<notin>| ?M \<longrightarrow> RhoCheck r y (erase_tm (open_tm_wrt_tm b1 (a_Var_f y)))"
    using relevance1 by auto
  have rho3: "\<forall>y. y |\<notin>| ?M \<longrightarrow> RhoCheck r y (erase_tm (open_tm_wrt_tm b3 (a_Var_f y)))"
    using relevance3 by auto
  have t1: "AnnTyping G (a_Abs r A1 b1) (a_Pi r A1 ?B1)"
    by (rule An_Abs[simplified, OF A1 ty_b1 rho1])
  have t3: "AnnTyping G (a_Abs r A2 b3) (a_Pi r A2 ?B3)"
    by (rule An_Abs[simplified, OF A2 ty_b3 rho3])
  have p1: "AnnTyping G (a_Pi r A1 ?B1) a_Star" using AnnTyping_valid(2)[OF t1] .
  have p2: "AnnTyping G (a_Pi r A1 ?B2) a_Star" using An_Pi[simplified, OF c2 A1] .
  have p3: "AnnTyping G (a_Pi r A2 ?B3) a_Star" using AnnTyping_valid(2)[OF t3] .
  have h: "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    AnnDefEq ((y,Tm A1)#G) (ctx_dom G) (open_co_wrt_tm ?k (a_Var_f y))
      (open_tm_wrt_tm ?B1 (a_Var_f y)) (open_tm_wrt_tm ?B2 (a_Var_f y))"
    using codom_eq left_ext var1 by blast
  have cast': "\<forall>y. y |\<notin>| ?M \<longrightarrow>
    open_tm_wrt_tm ?B3 (a_Var_f y) = open_tm_wrt_tm ?B2 (a_Conv (a_Var_f y) (g_Sym g1))"
    using cast_type by blast
  have eq': "AnnDefEq G (ctx_dom G) (g_PiCong r g1 ?k) (a_Pi r A1 ?B1) (a_Pi r A2 ?B3)"
    by (rule An_PiCong[simplified, OF full h cast' p1 p2 p3])
  show ?thesis using t1 t3 eq' unfolding compatible_types_def by blast
qed

lemma ctx_dom_cons_inc:
  "ctx_dom G |\<subseteq>| ctx_dom ((x,s)#G)"
  by auto

lemma compatible_Pi_types:
  assumes "compatible_types G (a_Pi r A B) (a_Pi r' A' B')"
  shows "AnnTyping G (a_Pi r A B) a_Star \<and> AnnTyping G (a_Pi r' A' B') a_Star"
  using assms AnnTyping_Pi_parts unfolding compatible_types_def by blast

lemma compatible_CPi_types:
  assumes "compatible_types G (a_CPi p B) (a_CPi q B')"
  shows "AnnTyping G (a_CPi p B) a_Star \<and> AnnTyping G (a_CPi q B') a_Star"
  using assms AnnTyping_CPi_parts unfolding compatible_types_def by blast

lemma Ann_compatible:
  "AnnPropWff G p \<Longrightarrow> True"
  "AnnTyping G a A \<Longrightarrow> True"
  "AnnIso G D g p q \<Longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow> AnnPropWff G p \<and> AnnPropWff G q"
  "AnnDefEq G D g a b \<Longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow> compatible_types G a b"
  "AnnCtx G \<Longrightarrow> True"
  "AnnSig S \<Longrightarrow> True"
proof (induct rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_PropCong
  then show ?case by blast
next
  case An_CPiFst
  then show ?case using compatible_CPi_types AnnTyping_CPi_parts by blast
next
  case An_IsoSym
  then show ?case by blast
next
  case An_IsoConv
  then show ?case by blast
next
  case An_Assn
  then show ?case using AnnCtx_lookup_valid AnnWff_compatible by fastforce
next
  case An_Refl
  then show ?case using common_type_compatible by blast
next
  case An_EraseEq
  then show ?case unfolding compatible_types_def by blast
next
  case An_Sym
  then show ?case using AnnTypeEq_sym AnnTyping_valid(2) unfolding compatible_types_def by blast
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro impI)
    assume "D |\<subseteq>| ctx_dom G"
    with An_Trans obtain Q B k where middle: "AnnTyping G a1 Q" and endpt: "AnnTyping G b B"
      and eq: "AnnDefEq G (ctx_dom G) k Q B" unfolding compatible_types_def by blast
    have ty1: "AnnTyping G a1 A1" and ty0: "AnnTyping G a A" and eq0: "AnnDefEq G (ctx_dom G) g3 A A1"
      using An_Trans by blast+
    have "A1 = Q" using Ann_unique(2)[OF ty1] middle by blast
    with eq have eq1: "AnnDefEq G (ctx_dom G) k A1 B" by simp
    have "AnnDefEq G (ctx_dom G) (g_Trans g3 k) A B"
      by (rule AnnTypeEq_trans[OF eq0 eq1 AnnTyping_valid(2)[OF ty0] AnnTyping_valid(2)[OF ty1]])
    then show "compatible_types G a b" using ty0 endpt unfolding compatible_types_def by blast
  qed
next
  case An_Beta
  then show ?case using erased_types_compatible by blast
next
  case An_PiCong
  then show ?case using common_type_compatible by blast
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro impI)
    assume D: "D |\<subseteq>| ctx_dom G"
    have body: "\<forall>x. x |\<notin>| L \<longrightarrow>
      compatible_types ((x,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| L"
      have sub: "D |\<subseteq>| ctx_dom ((x,Tm A1)#G)" by (rule fsubset_trans[OF D ctx_dom_cons_inc])
      have IH: "D |\<subseteq>| ctx_dom ((x,Tm A1)#G) \<longrightarrow>
        compatible_types ((x,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
        using An_AbsCong(3)[THEN spec, of x] x by simp
      show "compatible_types ((x,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
        using IH sub by simp
    qed
    show "compatible_types G (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      by (rule compatible_abs_cong[OF An_AbsCong(1) D An_AbsCong(5,7) body An_AbsCong(4,9,10)])
  qed
next
  case An_AppCong
  then show ?case unfolding compatible_types_def by blast
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro impI)
    assume "D |\<subseteq>| ctx_dom G"
    with An_PiFst(2) have c: "compatible_types G (a_Pi rho A1 B1) (a_Pi rho A2 B2)" by blast
    from compatible_Pi_types[OF c] have p: "AnnTyping G (a_Pi rho A1 B1) a_Star"
      and q: "AnnTyping G (a_Pi rho A2 B2) a_Star" by blast+
    have "AnnTyping G A1 a_Star" "AnnTyping G A2 a_Star"
      using AnnTyping_Pi_parts[OF p] AnnTyping_Pi_parts[OF q] by blast+
    then show "compatible_types G A1 A2" by (rule common_type_compatible)
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro impI)
    assume "D |\<subseteq>| ctx_dom G"
    with An_PiSnd(2) have c: "compatible_types G (a_Pi rho A1 B1) (a_Pi rho A2 B2)" by blast
    from compatible_Pi_types[OF c] have p: "AnnTyping G (a_Pi rho A1 B1) a_Star"
      and q: "AnnTyping G (a_Pi rho A2 B2) a_Star" by blast+
    have a: "AnnTyping G a1 A1" and b: "AnnTyping G a2 A2" using An_PiSnd by blast+
    show "compatible_types G (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)"
      by (rule common_type_compatible[OF AnnTyping_Pi_result[OF p a] AnnTyping_Pi_result[OF q b]])
  qed
next
  case An_CPiCong
  then show ?case using common_type_compatible by blast
next
  case An_CAbsCong
  then show ?case unfolding compatible_types_def by blast
next
  case An_CAppCong
  then show ?case unfolding compatible_types_def by blast
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro impI)
    assume "D |\<subseteq>| ctx_dom G"
    with An_CPiSnd(2) have c: "compatible_types G (a_CPi (Eq a a' A) B1) (a_CPi (Eq b b' B) B2)" by blast
    from compatible_CPi_types[OF c] have p: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star"
      and q: "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star" by blast+
    have a: "AnnDefEq G (ctx_dom G) g2 a a'" and b: "AnnDefEq G (ctx_dom G) g3 b b'"
      using An_CPiSnd by blast+
    show "compatible_types G (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
      by (rule common_type_compatible[OF AnnTyping_CPi_result[OF p a] AnnTyping_CPi_result[OF q b]])
  qed
next
  case An_Cast
  then show ?case using AnnWff_compatible by blast
next
  case An_IsoSnd
  then show ?case using AnnWff_left_type common_type_compatible by blast
qed (rule TrueI)+

lemma AnnDefEq_compatible:
  "AnnDefEq G D g a b \<Longrightarrow> D |\<subseteq>| ctx_dom G \<Longrightarrow> compatible_types G a b"
  using Ann_compatible(4) by blast

section \<open>Annotated syntax checking\<close>

definition fresh_number :: "nat fset \<Rightarrow> nat" where
  "fresh_number S = (if S = {||} then 0 else fresh_for S)"

lemma fresh_number_fresh [simp]: "fresh_number S |\<notin>| S"
  by (auto simp: fresh_number_def)

abbreviation term_name where
  "term_name G a \<equiv> fresh_number (names_ctx G |\<union>| names_tm a)"

abbreviation co_name where
  "co_name G g \<equiv> fresh_number (names_ctx G |\<union>| names_co g)"

fun tm_congruence :: "(relflag \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm) \<Rightarrow> relflag \<Rightarrow>
    nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> co \<Rightarrow> tm \<times> tm \<Rightarrow> tm \<times> tm" where
  "tm_congruence mk r x A C g (b,d) =
    (mk r A (close_tm_tm 0 x b),
     mk r C (close_tm_tm 0 x (open_tm_wrt_tm (close_tm_tm 0 x d)
       (a_Conv (a_Var_f x) (g_Sym g)))))"

fun co_congruence :: "(f_constraint \<Rightarrow> tm \<Rightarrow> tm) \<Rightarrow>
    nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint \<Rightarrow> co \<Rightarrow> tm \<times> tm \<Rightarrow> tm \<times> tm" where
  "co_congruence mk x p q g (b,d) =
    (mk p (close_co_tm 0 x b),
     mk q (close_co_tm 0 x (open_tm_wrt_co (close_co_tm 0 x d)
       (g_Cast (g_Var_f x) (g_Sym g)))))"

function (sequential) candidate_eq :: "f_ctx \<Rightarrow> co \<Rightarrow> (tm \<times> tm) option"
and candidate_iso :: "f_ctx \<Rightarrow> co \<Rightarrow> (f_constraint \<times> f_constraint) option" where
  "candidate_eq G (g_Var_f x) =
    (case map_of G x of Some (Co (Eq a b A)) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None)"
| "candidate_eq G (g_Refl a) = Some (a,a)"
| "candidate_eq G (g_Refl2 a b g) = Some (a,b)"
| "candidate_eq G (g_Beta a b) = Some (a,b)"
| "candidate_eq G (g_Sym g) = map_option prod.swap (candidate_eq G g)"
| "candidate_eq G (g_Trans g h) =
    (case (candidate_eq G g, candidate_eq G h) of
      (Some (a,_), Some (_,b)) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None)"
| "candidate_eq G (g_PiCong r g h) =
    (case candidate_eq G g of None \<Rightarrow> None | Some (A,C) \<Rightarrow>
      (let x = co_name G (g_PiCong r g h) in
        map_option (tm_congruence a_Pi r x A C g)
          (candidate_eq ((x,Tm A)#G) (open_co_wrt_tm h (a_Var_f x)))))"
| "candidate_eq G (g_AbsCong r g h) =
    (case candidate_eq G g of None \<Rightarrow> None | Some (A,C) \<Rightarrow>
      (let x = co_name G (g_AbsCong r g h) in
        map_option (tm_congruence a_Abs r x A C g)
          (candidate_eq ((x,Tm A)#G) (open_co_wrt_tm h (a_Var_f x)))))"
| "candidate_eq G (g_AppCong g r h) =
    (case (candidate_eq G g, candidate_eq G h) of
      (Some (f,k), Some (a,b)) \<Rightarrow> Some (a_App f r a,a_App k r b) | _ \<Rightarrow> None)"
| "candidate_eq G (g_PiFst g) =
    (case candidate_eq G g of Some (a_Pi _ A _,a_Pi _ C _) \<Rightarrow> Some (A,C) | _ \<Rightarrow> None)"
| "candidate_eq G (g_PiSnd g h) =
    (case (candidate_eq G g,candidate_eq G h) of
      (Some (a_Pi _ _ B,a_Pi _ _ D),Some (a,b)) \<Rightarrow>
        Some (open_tm_wrt_tm B a,open_tm_wrt_tm D b) | _ \<Rightarrow> None)"
| "candidate_eq G (g_CPiCong g h) =
    (case candidate_iso G g of None \<Rightarrow> None | Some (p,q) \<Rightarrow>
      (let x = co_name G (g_CPiCong g h) in
        map_option (co_congruence a_CPi x p q g)
          (candidate_eq ((x,Co p)#G) (open_co_wrt_co h (g_Var_f x)))))"
| "candidate_eq G (g_CAbsCong g h k) =
    (case candidate_iso G g of None \<Rightarrow> None | Some (p,q) \<Rightarrow>
      (let x = co_name G (g_CAbsCong g h k) in
        map_option (co_congruence a_CAbs x p q g)
          (candidate_eq ((x,Co p)#G) (open_co_wrt_co h (g_Var_f x)))))"
| "candidate_eq G (g_CAppCong g h k) =
    map_option (\<lambda>(f,j). (a_CApp f h,a_CApp j k)) (candidate_eq G g)"
| "candidate_eq G (g_CPiSnd g h k) =
    (case candidate_eq G g of Some (a_CPi _ B,a_CPi _ D) \<Rightarrow>
        Some (open_tm_wrt_co B h,open_tm_wrt_co D k) | _ \<Rightarrow> None)"
| "candidate_eq G (g_Cast g h) =
    (case candidate_iso G h of Some (_,Eq a b _) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None)"
| "candidate_eq G (g_IsoSnd g) =
    (case candidate_iso G g of Some (Eq _ _ A,Eq _ _ C) \<Rightarrow> Some (A,C) | _ \<Rightarrow> None)"
| "candidate_eq G g = None"
| "candidate_iso G (g_EqCong g A h) =
    (case (candidate_eq G g,candidate_eq G h) of
      (Some (a,b),Some (c,d)) \<Rightarrow> Some (Eq a c A,Eq b d A) | _ \<Rightarrow> None)"
| "candidate_iso G (g_CPiFst g) =
    (case candidate_eq G g of Some (a_CPi p _,a_CPi q _) \<Rightarrow> Some (p,q) | _ \<Rightarrow> None)"
| "candidate_iso G (g_Sym g) = map_option prod.swap (candidate_iso G g)"
| "candidate_iso G (g_IsoConv p q g) = Some (p,q)"
| "candidate_iso G g = None"
  by pat_completeness auto
termination by lexicographic_order

function (sequential) candidate_type :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm option" where
  "candidate_type G a_Star = Some a_Star"
| "candidate_type G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "candidate_type G (a_Fam x) = (if x = Fix then Some FixTy else None)"
| "candidate_type G (a_Pi r A B) = Some a_Star"
| "candidate_type G (a_Abs r A a) =
    (let x = term_name G (a_Abs r A a) in
      map_option (a_Pi r A \<circ> close_tm_tm 0 x)
        (candidate_type ((x,Tm A)#G) (open_tm_wrt_tm a (a_Var_f x))))"
| "candidate_type G (a_App f r a) =
    (case candidate_type G f of Some (a_Pi _ _ B) \<Rightarrow> Some (open_tm_wrt_tm B a) | _ \<Rightarrow> None)"
| "candidate_type G (a_Conv a g) = map_option snd (candidate_eq G g)"
| "candidate_type G (a_CPi p B) = Some a_Star"
| "candidate_type G (a_CAbs p a) =
    (let x = term_name G (a_CAbs p a) in
      map_option (a_CPi p \<circ> close_co_tm 0 x)
        (candidate_type ((x,Co p)#G) (open_tm_wrt_co a (g_Var_f x))))"
| "candidate_type G (a_CApp f g) =
    (case candidate_type G f of Some (a_CPi _ B) \<Rightarrow> Some (open_tm_wrt_co B g) | _ \<Rightarrow> None)"
| "candidate_type G t = None"
  by pat_completeness auto
termination by lexicographic_order

fun check_value :: "nat \<Rightarrow> tm \<Rightarrow> bool"
and check_coerced_value :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "check_value m a_Star = True"
| "check_value m (a_Pi r A B) = scoped_tm m 0 (a_Pi r A B)"
| "check_value m (a_CPi p B) = scoped_tm m 0 (a_CPi p B)"
| "check_value m (a_Abs r A a) = (case r of
    Rel \<Rightarrow> scoped_tm m 0 (a_Abs Rel A a)
  | Irrel \<Rightarrow> scoped_tm m 0 A \<and> check_coerced_value (Suc m) a)"
| "check_value m (a_UAbs r a) = (case r of
    Rel \<Rightarrow> scoped_tm m 0 (a_UAbs Rel a)
  | Irrel \<Rightarrow> check_value (Suc m) a)"
| "check_value m (a_CAbs p a) = scoped_tm m 0 (a_CAbs p a)"
| "check_value m (a_UCAbs a) = scoped_tm m 0 (a_UCAbs a)"
| "check_value m a = False"
| "check_coerced_value m (a_Conv a g) = (scoped_co m 0 g \<and> check_value m a)"
| "check_coerced_value m a = check_value m a"

fun check_beta :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  "check_beta (a_App (a_UAbs r v) s b) t =
    (r = s \<and> scoped_tm 0 0 b \<and> check_value 0 (a_UAbs r v) \<and> t = open_tm_wrt_tm v b)"
| "check_beta (a_CApp (a_UCAbs b) g_Triv) t =
    (scoped_tm 0 0 (a_UCAbs b) \<and> t = open_tm_wrt_co b g_Triv)"
| "check_beta (a_Fam F) t = (F = Fix \<and> t = erase_tm FixDef)"
| "check_beta a t = False"

lemma check_value_open:
  "check_value m (open_tm_wrt_tm_rec m (a_Var_f x) a) = check_value (Suc m) a \<and>
   check_coerced_value m (open_tm_wrt_tm_rec m (a_Var_f x) a) = check_coerced_value (Suc m) a"
proof (induction a arbitrary: m rule: measure_induct_rule[where f=size])
  case (less a)
  then show ?case by (cases a) (auto split: relflag.splits if_splits)
qed

lemmas check_value_open_name [simp] = check_value_open[THEN conjunct1] check_value_open[THEN conjunct2]

lemma check_coerced_by_value:
  "check_value m a \<Longrightarrow> check_coerced_value m a"
  by (cases a) auto

lemma check_value_complete:
  "CoercedValue a \<Longrightarrow> check_coerced_value 0 a"
  "Value b \<Longrightarrow> check_value 0 b"
  "value_type c \<Longrightarrow> check_value 0 c"
proof (induct rule: CoercedValue_Value_value_type.inducts)
  case (Value_UAbsIrrel L a)
  have "check_value 0 (open_tm_wrt_tm a (a_Var_f (fresh_for L)))"
    using Value_UAbsIrrel by (metis fresh_for_fresh)
  then show ?case by simp
next
  case (Value_AbsIrrel A L a)
  have "check_coerced_value 0 (open_tm_wrt_tm a (a_Var_f (fresh_for L)))"
    using Value_AbsIrrel by (metis fresh_for_fresh)
  then show ?case using Value_AbsIrrel by (simp add: lc_scoped)
qed (auto simp: lc_scoped intro: check_coerced_by_value)

lemma check_coerced_valueE:
  assumes "check_coerced_value m a"
  obtains (ordinary) "check_value m a"
    | (conv) b g where "a = a_Conv b g" "scoped_co m 0 g" "check_value m b"
  using assms by (cases a) (auto simp del: check_value.simps)

lemmas scope_value_intros = CoercedValue_Value_value_type.intros[simplified lc_scoped]

lemma check_value_sound:
  "(check_value 0 a \<longrightarrow> Value a) \<and> (check_coerced_value 0 a \<longrightarrow> CoercedValue a)"
proof (induction a rule: measure_induct_rule[where f=size])
  case (less a)
  have small:
    "\<And>b. size b < size a \<Longrightarrow> check_value 0 b \<Longrightarrow> Value b"
    "\<And>b. size b < size a \<Longrightarrow> check_coerced_value 0 b \<Longrightarrow> CoercedValue b"
    using less.IH by blast+
  have V: "check_value 0 a \<Longrightarrow> Value a"
    by (cases a) (auto split: relflag.splits
        intro!: scope_value_intros(8,9)[where L="{||}"]
        intro: scope_value_intros small)
  have "CoercedValue a" if "check_coerced_value 0 a"
    using that
  proof (cases rule: check_coerced_valueE)
    case ordinary
    then show ?thesis using V by (blast intro: scope_value_intros(1))
  next
    case (conv b g)
    with small(1)[of b] show ?thesis by (auto intro!: scope_value_intros(2))
  qed
  with V show ?case by blast
qed

lemma check_beta_correct: "check_beta a b = Beta a b"
proof
  assume "check_beta a b"
  then show "Beta a b"
    by (induct a b rule: check_beta.induct)
       (auto simp: toplevel_def erase_sig_def an_toplevel_def simp del: check_value.simps
         intro: Beta_reduction_in_one_reduction.intros[simplified lc_scoped scoped_tm.simps]
         dest: check_value_sound[THEN conjunct1, rule_format])
next
  assume "Beta a b"
  then show "check_beta a b"
    by (cases rule: Beta.cases)
       (auto simp: lc_scoped toplevel_def erase_sig_def an_toplevel_def dest: check_value_complete(2))
qed

lemma FixTy_wellformed: "AnnTyping [] FixTy a_Star"
proof -
  note pi = An_Pi[simplified]
  note var = An_Var[simplified]
  note add_tm = An_ConsTm[simplified]
  have star: "AnnTyping [] a_Star a_Star" by (rule An_Star[OF An_Empty])
  have opened: "AnnTyping [(x,Tm a_Star)]
      (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)) a_Star" for x
  proof -
    let ?G = "[(x,Tm a_Star)]"
    let ?X = "a_Var_f x"
    let ?F = "a_Pi Rel ?X ?X"
    have G: "AnnCtx ?G" by (rule add_tm[OF An_Empty star]) simp
    have X: "AnnTyping ?G ?X a_Star" by (rule var[OF G]) simp
    have F: "AnnTyping ?G ?F a_Star"
    proof (rule pi[where L="{|x|}"])
      show "\<forall>z. z |\<notin>| {|x|} \<longrightarrow>
        AnnTyping ((z,Tm ?X)#?G) (open_tm_wrt_tm ?X (a_Var_f z)) a_Star"
      proof (intro allI impI)
        fix z assume z: "z |\<notin>| {|x|}"
        then have "AnnCtx ((z,Tm ?X)#?G)" by (intro add_tm[OF G X]) simp
        then show "AnnTyping ((z,Tm ?X)#?G) (open_tm_wrt_tm ?X (a_Var_f z)) a_Star"
          by (simp only: open_tm_wrt_tm_rec.simps, rule var) simp_all
      qed
      show "AnnTyping ?G ?X a_Star" by (rule X)
    qed
    show ?thesis
    proof (rule pi[where L="{|x|}"])
      show "\<forall>z. z |\<notin>| {|x|} \<longrightarrow>
        AnnTyping ((z,Tm ?F)#?G) (open_tm_wrt_tm ?X (a_Var_f z)) a_Star"
      proof (intro allI impI)
        fix z assume z: "z |\<notin>| {|x|}"
        then have "AnnCtx ((z,Tm ?F)#?G)" by (intro add_tm[OF G F]) simp
        then show "AnnTyping ((z,Tm ?F)#?G) (open_tm_wrt_tm ?X (a_Var_f z)) a_Star"
          by (simp only: open_tm_wrt_tm_rec.simps, rule var) simp_all
      qed
      show "AnnTyping ?G ?F a_Star" by (rule F)
    qed
  qed
  show ?thesis unfolding FixTy_def
    by (rule pi[where L="{||}"]) (use opened star in auto)
qed

fun check_rho :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  "check_rho Rel x a = True"
| "check_rho Irrel x a = (x |\<notin>| fv_tm_tm_tm a)"

definition candidate_has_type :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "candidate_has_type G a A \<longleftrightarrow> candidate_type G a = Some A"

fun candidate_constraint :: "f_ctx \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "candidate_constraint G (Eq a b A) =
    (candidate_has_type G a A \<and>
      (case candidate_type G b of None \<Rightarrow> False | Some B \<Rightarrow> erase_tm A = erase_tm B))"

function (sequential) check_tm :: "f_ctx \<Rightarrow> tm \<Rightarrow> bool"
and check_co :: "f_ctx \<Rightarrow> available_props \<Rightarrow> co \<Rightarrow> bool"
and check_iso :: "f_ctx \<Rightarrow> available_props \<Rightarrow> co \<Rightarrow> bool"
and check_prop :: "f_ctx \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "check_tm G a_Star = True"
| "check_tm G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> True | _ \<Rightarrow> False)"
| "check_tm G (a_Fam x) = (x = Fix)"
| "check_tm G (a_Pi r A B) =
    (let x = term_name G (a_Pi r A B); H = (x,Tm A)#G; b = open_tm_wrt_tm B (a_Var_f x) in
      check_tm G A \<and> candidate_has_type G A a_Star \<and> check_tm H b \<and> candidate_has_type H b a_Star)"
| "check_tm G (a_Abs r A a) =
    (let x = term_name G (a_Abs r A a); b = open_tm_wrt_tm a (a_Var_f x) in
      check_tm G A \<and> candidate_has_type G A a_Star \<and> check_tm ((x,Tm A)#G) b \<and>
        check_rho r x (erase_tm b))"
| "check_tm G (a_App f r a) =
    (check_tm G f \<and> check_tm G a \<and>
      (case candidate_type G f of
        Some (a_Pi s A _) \<Rightarrow> r = s \<and> candidate_has_type G a A | _ \<Rightarrow> False))"
| "check_tm G (a_Conv a g) =
    (check_tm G a \<and> check_co G (ctx_dom G) g \<and>
      (case candidate_eq G g of Some (A,B) \<Rightarrow> candidate_has_type G a A \<and> candidate_has_type G B a_Star
        | _ \<Rightarrow> False))"
| "check_tm G (a_CPi p B) =
    (let x = term_name G (a_CPi p B); H = (x,Co p)#G; b = open_tm_wrt_co B (g_Var_f x) in
      check_prop G p \<and> check_tm H b \<and> candidate_has_type H b a_Star)"
| "check_tm G (a_CAbs p a) =
    (let x = term_name G (a_CAbs p a) in check_prop G p \<and> check_tm ((x,Co p)#G) (open_tm_wrt_co a (g_Var_f x)))"
| "check_tm G (a_CApp f g) =
    (check_tm G f \<and> check_co G (ctx_dom G) g \<and>
      (case candidate_type G f of
        Some (a_CPi (Eq a b A) B) \<Rightarrow> candidate_eq G g = Some (a,b) | _ \<Rightarrow> False))"
| "check_tm G a = False"
| "check_co G D (g_Var_f x) =
    (x |\<in>| D \<and> (case map_of G x of Some (Co p) \<Rightarrow> True | _ \<Rightarrow> False))"
| "check_co G D (g_Refl a) = check_tm G a"
| "check_co G D (g_Refl2 a b g) =
    (check_tm G a \<and> check_tm G b \<and> check_co G (ctx_dom G) g \<and> erase_tm a = erase_tm b \<and>
      (case candidate_eq G g of Some (A,B) \<Rightarrow> candidate_has_type G a A \<and> candidate_has_type G b B
        | _ \<Rightarrow> False))"
| "check_co G D (g_Sym g) = check_co G D g"
| "check_co G D (g_Trans g h) =
    (check_co G D g \<and> check_co G D h \<and>
      (case (candidate_eq G g,candidate_eq G h) of (Some (_,b), Some (c,_)) \<Rightarrow> b = c
        | _ \<Rightarrow> False))"
| "check_co G D (g_Beta a b) =
    (check_tm G a \<and> check_tm G b \<and> check_beta (erase_tm a) (erase_tm b) \<and>
      (case (candidate_type G a,candidate_type G b) of (Some A,Some B) \<Rightarrow> erase_tm A = erase_tm B
        | _ \<Rightarrow> False))"
| "check_co G D (g_PiCong r g h) =
    (check_co G D g \<and> (case candidate_eq G g of None \<Rightarrow> False | Some (A,C) \<Rightarrow>
      (let x = co_name G (g_PiCong r g h); H = (x,Tm A)#G; k = open_co_wrt_tm h (a_Var_f x) in
        candidate_has_type G A a_Star \<and> candidate_has_type G C a_Star \<and> check_co H D k \<and>
        (case candidate_eq H k of Some (B,E) \<Rightarrow> candidate_has_type H B a_Star \<and> candidate_has_type H E a_Star
          | _ \<Rightarrow> False))))"
| "check_co G D (g_AbsCong r g h) =
    (check_co G D g \<and> (case candidate_eq G g of None \<Rightarrow> False | Some (A,C) \<Rightarrow>
      (let x = co_name G (g_AbsCong r g h); H = (x,Tm A)#G; k = open_co_wrt_tm h (a_Var_f x) in
        candidate_has_type G A a_Star \<and> candidate_has_type G C a_Star \<and> check_co H D k \<and>
        (case candidate_eq H k of None \<Rightarrow> False | Some (b,d) \<Rightarrow>
          check_rho r x (erase_tm b) \<and> check_rho r x (erase_tm d) \<and>
          check_rho r x (erase_tm (open_tm_wrt_tm (close_tm_tm 0 x d) (a_Conv (a_Var_f x) (g_Sym g))))))))"
| "check_co G D (g_AppCong g r h) =
    (check_co G D g \<and> check_co G D h \<and>
      (case (candidate_eq G g,candidate_eq G h) of (Some (f,k),Some (a,b)) \<Rightarrow>
        (case (candidate_type G f,candidate_type G k) of (Some (a_Pi s A _),Some (a_Pi t B _)) \<Rightarrow>
          r = s \<and> r = t \<and> candidate_has_type G a A \<and> candidate_has_type G b B | _ \<Rightarrow> False)
        | _ \<Rightarrow> False))"
| "check_co G D (g_PiFst g) =
    (check_co G D g \<and>
      (case candidate_eq G g of Some (a_Pi r _ _,a_Pi s _ _) \<Rightarrow> r = s | _ \<Rightarrow> False))"
| "check_co G D (g_PiSnd g h) =
    (check_co G D g \<and> check_co G D h \<and>
      (case (candidate_eq G g,candidate_eq G h) of
        (Some (a_Pi r A _,a_Pi s B _),Some (a,b)) \<Rightarrow>
          r = s \<and> candidate_has_type G a A \<and> candidate_has_type G b B | _ \<Rightarrow> False))"
| "check_co G D (g_CPiCong g h) =
    (check_iso G D g \<and> (case candidate_iso G g of None \<Rightarrow> False | Some (p,q) \<Rightarrow>
      (let x = co_name G (g_CPiCong g h); H = (x,Co p)#G; k = open_co_wrt_co h (g_Var_f x) in
        check_co H D k \<and>
        (case candidate_eq H k of Some (B,E) \<Rightarrow> candidate_has_type H B a_Star \<and> candidate_has_type H E a_Star
          | _ \<Rightarrow> False))))"
| "check_co G D (g_CAbsCong g h k) =
    (check_iso G D g \<and> check_co G (ctx_dom G) k \<and>
      (case candidate_iso G g of None \<Rightarrow> False | Some (p,q) \<Rightarrow>
        (let x = co_name G (g_CAbsCong g h k); H = (x,Co p)#G; v = open_co_wrt_co h (g_Var_f x) in
          check_co H D v \<and>
          (case (candidate_eq G (g_CAbsCong g h k),candidate_eq G k) of
            (Some (a,b),Some (A,B)) \<Rightarrow> candidate_has_type G a A \<and> candidate_has_type G b B
              | _ \<Rightarrow> False))))"
| "check_co G D (g_CAppCong g h k) =
    (check_co G D g \<and> check_co G (ctx_dom G) h \<and> check_co G (ctx_dom G) k \<and>
      (case (candidate_eq G g,candidate_eq G h,candidate_eq G k) of
        (Some (f,j),Some (a,b),Some (c,d)) \<Rightarrow>
          (case (candidate_type G f,candidate_type G j) of
            (Some (a_CPi (Eq a' b' _) _),Some (a_CPi (Eq c' d' _) _)) \<Rightarrow>
              a = a' \<and> b = b' \<and> c = c' \<and> d = d' | _ \<Rightarrow> False)
          | _ \<Rightarrow> False))"
| "check_co G D (g_CPiSnd g h k) =
    (check_co G D g \<and> check_co G (ctx_dom G) h \<and> check_co G (ctx_dom G) k \<and>
      (case candidate_eq G g of Some (a_CPi (Eq a b _) _,a_CPi (Eq c d _) _) \<Rightarrow>
        candidate_eq G h = Some (a,b) \<and> candidate_eq G k = Some (c,d) | _ \<Rightarrow> False))"
| "check_co G D (g_Cast g h) =
    (check_co G D g \<and> check_iso G D h \<and>
      (case candidate_iso G h of Some (Eq a b _,_) \<Rightarrow> candidate_eq G g = Some (a,b) | _ \<Rightarrow> False))"
| "check_co G D (g_IsoSnd g) = check_iso G D g"
| "check_co G D g = False"
| "check_iso G D (g_EqCong g A h) =
    (check_co G D g \<and> check_co G D h \<and>
      (case (candidate_eq G g,candidate_eq G h) of (Some (a,b),Some (c,d)) \<Rightarrow>
        candidate_constraint G (Eq a c A) \<and> candidate_constraint G (Eq b d A)
        | _ \<Rightarrow> False))"
| "check_iso G D (g_CPiFst g) =
    (check_co G D g \<and> (case candidate_eq G g of Some (a_CPi _ _,a_CPi _ _) \<Rightarrow> True | _ \<Rightarrow> False))"
| "check_iso G D (g_Sym g) = check_iso G D g"
| "check_iso G D (g_IsoConv (Eq a b A) (Eq c d B) g) =
    (check_prop G (Eq a b A) \<and> check_prop G (Eq c d B) \<and> check_co G D g \<and>
      candidate_eq G g = Some (A,B) \<and> erase_tm a = erase_tm c \<and> erase_tm b = erase_tm d)"
| "check_iso G D g = False"
| "check_prop G (Eq a b A) = (check_tm G a \<and> check_tm G b \<and> candidate_constraint G (Eq a b A))"
  by pat_completeness auto
termination by lexicographic_order


lemma check_rho_correct: "check_rho r x a = RhoCheck r x a"
  by (cases r) (auto intro: RhoCheck.intros elim: RhoCheck.cases)

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition infer_type :: "tm \<Rightarrow> tm option" where
  "infer_type t = (if check_tm [] t then candidate_type [] t else None)"

theorem FC_typechecker:
  "case infer_type t of Some T \<Rightarrow> AnnTyping [] t T | None \<Rightarrow> (\<forall>T. \<not> AnnTyping [] t T)"
  sorry

export_code infer_type checking SML

end
