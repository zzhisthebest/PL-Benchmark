theory Task
  imports Main "HOL-Library.FSet" "HOL-Library.Confluence"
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

text \<open>Isabelle 2025 cannot generate induction automatically when the
  \<open>Rho_Rel\<close> premise is explicitly \<open>True\<close>. The inductive package
  checks the same introduction rules with generation of induction disabled.\<close>

local_setup \<open>
  let
    fun add_def {quiet_mode, verbose, alt_name, coind, no_elim, skip_mono, ...} =
      Inductive.add_ind_def
        {quiet_mode = quiet_mode, verbose = verbose, alt_name = alt_name,
         coind = coind, no_elim = no_elim, no_ind = true, skip_mono = skip_mono}
  in
    Inductive.gen_add_inductive_cmd add_def true false
      [(\<^binding>\<open>RhoCheck\<close>, SOME \<^verbatim>\<open>relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool\<close>, NoSyn)]
      []
      [(((\<^binding>\<open>Rho_Rel\<close>, []), \<^verbatim>\<open>True \<Longrightarrow> RhoCheck Rel x A\<close>), [], []),
       (((\<^binding>\<open>Rho_IrrRel\<close>, []),
          \<^verbatim>\<open>(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A\<close>), [], [])]
      [] #> snd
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

lemma rho_check_simps [simp]:
  "RhoCheck Rel x a"
  "RhoCheck Irrel x a \<longleftrightarrow> x |\<notin>| fv_tm_tm_tm a"
  by (auto intro: Rho_Rel Rho_IrrRel elim: RhoCheck.cases)

inductive_simps
  typing_star [simp]: "AnnTyping G a_Star A" and
  typing_var [simp]: "AnnTyping G (a_Var_f x) A" and
  typing_app: "AnnTyping G (a_App a r b) A" and
  typing_conv: "AnnTyping G (a_Conv a g) A" and
  typing_capp: "AnnTyping G (a_CApp a g) A" and
  typing_fam: "AnnTyping G (a_Fam F) A" and
  typing_never [simp]:
    "AnnTyping G (a_Var_b n) A" "AnnTyping G (a_UAbs r b) A"
    "AnnTyping G (a_UCAbs b) A" "AnnTyping G (a_Const c) A"
    "AnnTyping G a_Bullet A" "AnnTyping G (a_DataCon c) A"
    "AnnTyping G (a_Case a bs) A"

declare fset_of_list_map [simp del]
declare fset_of_list_elem [simp]


lemma ann_ctx_tm:
  "AnnCtx G \<Longrightarrow> AnnTyping G A a_Star \<Longrightarrow> x \<notin> set (map fst G) \<Longrightarrow>
    AnnCtx ((x, Tm A) # G)"
  using An_ConsTm by force

lemma ann_var_arrow:
  assumes "AnnCtx G" "(x, Tm a_Star) \<in> set G"
  shows "AnnTyping G (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star"
proof (rule An_Pi[where L="ctx_dom G"])
  show "AnnTyping G (a_Var_f x) a_Star"
    by (rule An_Var[OF assms])
  then show "\<forall>y. y |\<notin>| ctx_dom G \<longrightarrow>
      AnnTyping ([(y, Tm (a_Var_f x))] @ G)
        (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) a_Star"
    using assms by (auto intro!: An_Var ann_ctx_tm)
qed

lemma ann_FixTy:
  assumes "AnnCtx G"
  shows "AnnTyping G FixTy a_Star"
  unfolding FixTy_def
proof (rule An_Pi[where L="ctx_dom G"])
  show "AnnTyping G a_Star a_Star"
    by (rule An_Star[OF assms])
  show "\<forall>x. x |\<notin>| ctx_dom G \<longrightarrow>
      AnnTyping ([(x, Tm a_Star)] @ G)
        (open_tm_wrt_tm
           (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))
           (a_Var_f x)) a_Star"
  proof (intro allI impI)
    fix x assume "x |\<notin>| ctx_dom G"
    let ?G = "(x, Tm a_Star) # G"
    let ?U = "a_Pi Rel (a_Var_f x) (a_Var_f x)"
    have ctx: "AnnCtx ?G"
      using assms \<open>x |\<notin>| ctx_dom G\<close>
      by (auto intro: ann_ctx_tm An_Star)
    have U: "AnnTyping ?G ?U a_Star"
      using ctx by (auto intro: ann_var_arrow)
    have "AnnTyping ?G (a_Pi Rel ?U (a_Var_f x)) a_Star"
    proof (rule An_Pi[where L="ctx_dom ?G", OF _ U])
      show "\<forall>y. y |\<notin>| ctx_dom ?G \<longrightarrow>
          AnnTyping ([(y, Tm ?U)] @ ?G)
            (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) a_Star"
      proof (intro allI impI)
        fix y assume y: "y |\<notin>| ctx_dom ?G"
        have fresh_y: "y \<notin> set (map fst ?G)"
          using y by (simp add: fset_of_list_elem)
        from ann_ctx_tm[OF ctx U fresh_y]
        show "AnnTyping ([(y,Tm ?U)] @ ?G) (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) a_Star"
          by simp
      qed
    qed
    then show "AnnTyping ([(x, Tm a_Star)] @ G)
        (open_tm_wrt_tm
           (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))
           (a_Var_f x)) a_Star"
      by simp
  qed
qed

lemma ann_FixDef:
  assumes "AnnCtx G"
  shows "AnnTyping G FixDef FixTy"
  unfolding FixDef_def FixTy_def
proof (rule An_Abs[where L="ctx_dom G"])
  show "AnnTyping G a_Star a_Star" by (rule An_Star[OF assms])
  show "\<forall>x. x |\<notin>| ctx_dom G \<longrightarrow>
      RhoCheck Irrel x (erase_tm (open_tm_wrt_tm
        (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
          (a_App (a_Var_b 0) Rel
            (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0))))
        (a_Var_f x)))"
    by simp
  show "\<forall>x. x |\<notin>| ctx_dom G \<longrightarrow>
      AnnTyping ([(x, Tm a_Star)] @ G)
        (open_tm_wrt_tm
          (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
            (a_App (a_Var_b 0) Rel
              (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0))))
          (a_Var_f x))
        (open_tm_wrt_tm
          (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))
          (a_Var_f x))"
  proof (intro allI impI)
    fix x assume fresh: "x |\<notin>| ctx_dom G"
    let ?G = "(x, Tm a_Star) # G"
    let ?U = "a_Pi Rel (a_Var_f x) (a_Var_f x)"
    let ?b = "a_App (a_Var_b 0) Rel
      (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_b 0))"
    have ctx: "AnnCtx ?G"
      using assms fresh by (auto intro: ann_ctx_tm An_Star)
    have U: "AnnTyping ?G ?U a_Star" using ctx by (auto intro: ann_var_arrow)
    have "AnnTyping ?G (a_Abs Rel ?U ?b) (a_Pi Rel ?U (a_Var_f x))"
    proof (rule An_Abs[where L="ctx_dom ?G", OF U])
      show "\<forall>y. y |\<notin>| ctx_dom ?G \<longrightarrow>
        RhoCheck Rel y (erase_tm (open_tm_wrt_tm ?b (a_Var_f y)))" by simp
      show "\<forall>y. y |\<notin>| ctx_dom ?G \<longrightarrow>
        AnnTyping ([(y, Tm ?U)] @ ?G) (open_tm_wrt_tm ?b (a_Var_f y))
           (open_tm_wrt_tm (a_Var_f x) (a_Var_f y))"
      proof (intro allI impI)
        fix y assume "y |\<notin>| ctx_dom ?G"
        let ?H = "(y, Tm ?U) # ?G"
        have fresh_y: "y \<notin> set (map fst ?G)"
          using \<open>y |\<notin>| ctx_dom ?G\<close> by (simp add: fset_of_list_elem)
        have H: "AnnCtx ?H" by (rule ann_ctx_tm[OF ctx U fresh_y])
        have x: "AnnTyping ?H (a_Var_f x) a_Star" using H by simp
        have y: "AnnTyping ?H (a_Var_f y) ?U" using H by simp
        have F: "AnnTyping ?H (a_Fam Fix) FixTy"
          using H ann_FixTy[OF An_Empty]
          by (auto intro: An_Fam simp: an_toplevel_def)
        from An_App[OF F[unfolded FixTy_def] x]
        have Fx: "AnnTyping ?H (a_App (a_Fam Fix) Irrel (a_Var_f x))
          (a_Pi Rel ?U (a_Var_f x))" by simp
        from An_App[OF Fx y]
        have Fxy: "AnnTyping ?H
          (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_f y))
          (a_Var_f x)" by simp
        show "AnnTyping ([(y, Tm ?U)] @ ?G) (open_tm_wrt_tm ?b (a_Var_f y))
            (open_tm_wrt_tm (a_Var_f x) (a_Var_f y))"
          using An_App[OF y Fxy] by simp
      qed
    qed
    then show "AnnTyping ([(x, Tm a_Star)] @ G)
        (open_tm_wrt_tm
          (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
            (a_App (a_Var_b 0) Rel
              (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0))))
          (a_Var_f x))
        (open_tm_wrt_tm
          (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1))
          (a_Var_f x))"
      by simp
  qed
qed

lemma family_head_preservation:
  assumes "AnnTyping G (a_Fam F) T" "(F, Ax b B) \<in> set an_toplevel"
  shows "AnnTyping G b T"
  using assms by (auto simp: typing_fam an_toplevel_def intro: ann_FixDef)

lemma app_context_preserves_typing:
  assumes "\<And>A. AnnTyping G a A \<Longrightarrow> AnnTyping G a' A"
  shows "AnnTyping G (a_App a rho b) T \<Longrightarrow> AnnTyping G (a_App a' rho b) T"
  using assms by (auto simp: typing_app)

lemma capp_context_preserves_typing:
  assumes "\<And>A. AnnTyping G a A \<Longrightarrow> AnnTyping G a' A"
  shows "AnnTyping G (a_CApp a g) T \<Longrightarrow> AnnTyping G (a_CApp a' g) T"
proof -
  assume "AnnTyping G (a_CApp a g) T"
  then obtain u v A B where F: "AnnTyping G a (a_CPi (Eq u v A) B)"
    and eq: "AnnDefEq G (ctx_dom G) g u v" and T: "T = open_tm_wrt_co B g"
    by (auto simp: typing_capp fset_of_list_map)
  from An_CApp[OF assms[OF F] eq] show ?thesis unfolding T .
qed

lemma conv_context_preserves_typing:
  assumes "\<And>A. AnnTyping G a A \<Longrightarrow> AnnTyping G a' A"
  shows "AnnTyping G (a_Conv a g) T \<Longrightarrow> AnnTyping G (a_Conv a' g) T"
  using assms by (auto simp: typing_conv)

fun scope_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" and scope_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool" and scope_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool" and scope_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "scope_tm n m a_Star = (True)"
| "scope_tm n m (a_Var_b idx) = (idx < n)"
| "scope_tm n m (a_Var_f x) = (True)"
| "scope_tm n m (a_Abs rho A b) = (scope_tm n m A \<and> scope_tm (Suc n) m b)"
| "scope_tm n m (a_UAbs rho b) = (scope_tm (Suc n) m b)"
| "scope_tm n m (a_App a rho b) = (scope_tm n m a \<and> scope_tm n m b)"
| "scope_tm n m (a_Fam F) = (True)"
| "scope_tm n m (a_Const T) = (True)"
| "scope_tm n m (a_Pi rho A B) = (scope_tm n m A \<and> scope_tm (Suc n) m B)"
| "scope_tm n m (a_Conv a g) = (scope_tm n m a \<and> scope_co n m g)"
| "scope_tm n m (a_CPi phi B) = (scope_constraint n m phi \<and> scope_tm n (Suc m) B)"
| "scope_tm n m (a_CAbs phi b) = (scope_constraint n m phi \<and> scope_tm n (Suc m) b)"
| "scope_tm n m (a_UCAbs b) = (scope_tm n (Suc m) b)"
| "scope_tm n m (a_CApp a g) = (scope_tm n m a \<and> scope_co n m g)"
| "scope_tm n m a_Bullet = (True)"
| "scope_tm n m (a_DataCon K) = (True)"
| "scope_tm n m (a_Case a brs5) = (scope_tm n m a \<and> scope_brs n m brs5)"
| "scope_brs n m br_None = (True)"
| "scope_brs n m (br_One K a brs5) = (scope_tm n m a \<and> scope_brs n m brs5)"
| "scope_co n m g_Triv = (True)"
| "scope_co n m (g_Var_b idx) = (idx < m)"
| "scope_co n m (g_Var_f c) = (True)"
| "scope_co n m (g_Beta a b) = (scope_tm n m a \<and> scope_tm n m b)"
| "scope_co n m (g_Refl a) = (scope_tm n m a)"
| "scope_co n m (g_Refl2 a b g) = (scope_tm n m a \<and> scope_tm n m b \<and> scope_co n m g)"
| "scope_co n m (g_Sym g) = (scope_co n m g)"
| "scope_co n m (g_Trans g1 g2) = (scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_PiCong rho g1 g2) = (scope_co n m g1 \<and> scope_co (Suc n) m g2)"
| "scope_co n m (g_AbsCong rho g1 g2) = (scope_co n m g1 \<and> scope_co (Suc n) m g2)"
| "scope_co n m (g_AppCong g1 rho g2) = (scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_PiFst g) = (scope_co n m g)"
| "scope_co n m (g_CPiFst g) = (scope_co n m g)"
| "scope_co n m (g_IsoSnd g) = (scope_co n m g)"
| "scope_co n m (g_PiSnd g1 g2) = (scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_CPiCong g1 g3) = (scope_co n m g1 \<and> scope_co n (Suc m) g3)"
| "scope_co n m (g_CAbsCong g1 g3 g4) = (scope_co n m g1 \<and> scope_co n (Suc m) g3 \<and> scope_co n m g4)"
| "scope_co n m (g_CAppCong g g1 g2) = (scope_co n m g \<and> scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_CPiSnd g g1 g2) = (scope_co n m g \<and> scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_Cast g1 g2) = (scope_co n m g1 \<and> scope_co n m g2)"
| "scope_co n m (g_EqCong g1 A g2) = (scope_co n m g1 \<and> scope_tm n m A \<and> scope_co n m g2)"
| "scope_co n m (g_IsoConv phi1 phi2 g) = (scope_constraint n m phi1 \<and> scope_constraint n m phi2 \<and> scope_co n m g)"
| "scope_co n m (g_Eta a) = (scope_tm n m a)"
| "scope_co n m (g_Left g g') = (scope_co n m g \<and> scope_co n m g')"
| "scope_co n m (g_Right g g') = (scope_co n m g \<and> scope_co n m g')"
| "scope_constraint n m (Eq a b A) = (scope_tm n m a \<and> scope_tm n m b \<and> scope_tm n m A)"

type_synonym free_map = "(nat \<Rightarrow> tm) \<times> (nat \<Rightarrow> co)"

fun map_free_tm :: "free_map \<Rightarrow> tm \<Rightarrow> tm" and map_free_brs :: "free_map \<Rightarrow> brs \<Rightarrow> brs" and map_free_co :: "free_map \<Rightarrow> co \<Rightarrow> co" and map_free_constraint :: "free_map \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "map_free_tm s a_Star = (a_Star)"
| "map_free_tm s (a_Var_b idx) = (a_Var_b idx)"
| "map_free_tm s (a_Var_f x) = (fst s x)"
| "map_free_tm s (a_Abs rho A b) = (a_Abs rho (map_free_tm s A) (map_free_tm s b))"
| "map_free_tm s (a_UAbs rho b) = (a_UAbs rho (map_free_tm s b))"
| "map_free_tm s (a_App a rho b) = (a_App (map_free_tm s a) rho (map_free_tm s b))"
| "map_free_tm s (a_Fam F) = (a_Fam F)"
| "map_free_tm s (a_Const T) = (a_Const T)"
| "map_free_tm s (a_Pi rho A B) = (a_Pi rho (map_free_tm s A) (map_free_tm s B))"
| "map_free_tm s (a_Conv a g) = (a_Conv (map_free_tm s a) (map_free_co s g))"
| "map_free_tm s (a_CPi phi B) = (a_CPi (map_free_constraint s phi) (map_free_tm s B))"
| "map_free_tm s (a_CAbs phi b) = (a_CAbs (map_free_constraint s phi) (map_free_tm s b))"
| "map_free_tm s (a_UCAbs b) = (a_UCAbs (map_free_tm s b))"
| "map_free_tm s (a_CApp a g) = (a_CApp (map_free_tm s a) (map_free_co s g))"
| "map_free_tm s a_Bullet = (a_Bullet)"
| "map_free_tm s (a_DataCon K) = (a_DataCon K)"
| "map_free_tm s (a_Case a brs5) = (a_Case (map_free_tm s a) (map_free_brs s brs5))"
| "map_free_brs s br_None = (br_None)"
| "map_free_brs s (br_One K a brs5) = (br_One K (map_free_tm s a) (map_free_brs s brs5))"
| "map_free_co s g_Triv = (g_Triv)"
| "map_free_co s (g_Var_b idx) = (g_Var_b idx)"
| "map_free_co s (g_Var_f c) = (snd s c)"
| "map_free_co s (g_Beta a b) = (g_Beta (map_free_tm s a) (map_free_tm s b))"
| "map_free_co s (g_Refl a) = (g_Refl (map_free_tm s a))"
| "map_free_co s (g_Refl2 a b g) = (g_Refl2 (map_free_tm s a) (map_free_tm s b) (map_free_co s g))"
| "map_free_co s (g_Sym g) = (g_Sym (map_free_co s g))"
| "map_free_co s (g_Trans g1 g2) = (g_Trans (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_PiCong rho g1 g2) = (g_PiCong rho (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_AbsCong rho g1 g2) = (g_AbsCong rho (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_AppCong g1 rho g2) = (g_AppCong (map_free_co s g1) rho (map_free_co s g2))"
| "map_free_co s (g_PiFst g) = (g_PiFst (map_free_co s g))"
| "map_free_co s (g_CPiFst g) = (g_CPiFst (map_free_co s g))"
| "map_free_co s (g_IsoSnd g) = (g_IsoSnd (map_free_co s g))"
| "map_free_co s (g_PiSnd g1 g2) = (g_PiSnd (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_CPiCong g1 g3) = (g_CPiCong (map_free_co s g1) (map_free_co s g3))"
| "map_free_co s (g_CAbsCong g1 g3 g4) = (g_CAbsCong (map_free_co s g1) (map_free_co s g3) (map_free_co s g4))"
| "map_free_co s (g_CAppCong g g1 g2) = (g_CAppCong (map_free_co s g) (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_CPiSnd g g1 g2) = (g_CPiSnd (map_free_co s g) (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_Cast g1 g2) = (g_Cast (map_free_co s g1) (map_free_co s g2))"
| "map_free_co s (g_EqCong g1 A g2) = (g_EqCong (map_free_co s g1) (map_free_tm s A) (map_free_co s g2))"
| "map_free_co s (g_IsoConv phi1 phi2 g) = (g_IsoConv (map_free_constraint s phi1) (map_free_constraint s phi2) (map_free_co s g))"
| "map_free_co s (g_Eta a) = (g_Eta (map_free_tm s a))"
| "map_free_co s (g_Left g g') = (g_Left (map_free_co s g) (map_free_co s g'))"
| "map_free_co s (g_Right g g') = (g_Right (map_free_co s g) (map_free_co s g'))"
| "map_free_constraint s (Eq a b A) = (Eq (map_free_tm s a) (map_free_tm s b) (map_free_tm s A))"

fun free_co_tm :: "tm \<Rightarrow> nat fset" and free_co_brs :: "brs \<Rightarrow> nat fset" and free_co_co :: "co \<Rightarrow> nat fset" and free_co_constraint :: "f_constraint \<Rightarrow> nat fset" where
  "free_co_tm a_Star = ({||})"
| "free_co_tm (a_Var_b idx) = ({||})"
| "free_co_tm (a_Var_f x) = ({||})"
| "free_co_tm (a_Abs rho A b) = (free_co_tm A |\<union>| free_co_tm b)"
| "free_co_tm (a_UAbs rho b) = (free_co_tm b)"
| "free_co_tm (a_App a rho b) = (free_co_tm a |\<union>| free_co_tm b)"
| "free_co_tm (a_Fam F) = ({||})"
| "free_co_tm (a_Const T) = ({||})"
| "free_co_tm (a_Pi rho A B) = (free_co_tm A |\<union>| free_co_tm B)"
| "free_co_tm (a_Conv a g) = (free_co_tm a |\<union>| free_co_co g)"
| "free_co_tm (a_CPi phi B) = (free_co_constraint phi |\<union>| free_co_tm B)"
| "free_co_tm (a_CAbs phi b) = (free_co_constraint phi |\<union>| free_co_tm b)"
| "free_co_tm (a_UCAbs b) = (free_co_tm b)"
| "free_co_tm (a_CApp a g) = (free_co_tm a |\<union>| free_co_co g)"
| "free_co_tm a_Bullet = ({||})"
| "free_co_tm (a_DataCon K) = ({||})"
| "free_co_tm (a_Case a brs5) = (free_co_tm a |\<union>| free_co_brs brs5)"
| "free_co_brs br_None = ({||})"
| "free_co_brs (br_One K a brs5) = (free_co_tm a |\<union>| free_co_brs brs5)"
| "free_co_co g_Triv = ({||})"
| "free_co_co (g_Var_b idx) = ({||})"
| "free_co_co (g_Var_f c) = ({|c|})"
| "free_co_co (g_Beta a b) = (free_co_tm a |\<union>| free_co_tm b)"
| "free_co_co (g_Refl a) = (free_co_tm a)"
| "free_co_co (g_Refl2 a b g) = (free_co_tm a |\<union>| free_co_tm b |\<union>| free_co_co g)"
| "free_co_co (g_Sym g) = (free_co_co g)"
| "free_co_co (g_Trans g1 g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_PiCong rho g1 g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_AbsCong rho g1 g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_AppCong g1 rho g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_PiFst g) = (free_co_co g)"
| "free_co_co (g_CPiFst g) = (free_co_co g)"
| "free_co_co (g_IsoSnd g) = (free_co_co g)"
| "free_co_co (g_PiSnd g1 g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_CPiCong g1 g3) = (free_co_co g1 |\<union>| free_co_co g3)"
| "free_co_co (g_CAbsCong g1 g3 g4) = (free_co_co g1 |\<union>| free_co_co g3 |\<union>| free_co_co g4)"
| "free_co_co (g_CAppCong g g1 g2) = (free_co_co g |\<union>| free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_CPiSnd g g1 g2) = (free_co_co g |\<union>| free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_Cast g1 g2) = (free_co_co g1 |\<union>| free_co_co g2)"
| "free_co_co (g_EqCong g1 A g2) = (free_co_co g1 |\<union>| free_co_tm A |\<union>| free_co_co g2)"
| "free_co_co (g_IsoConv phi1 phi2 g) = (free_co_constraint phi1 |\<union>| free_co_constraint phi2 |\<union>| free_co_co g)"
| "free_co_co (g_Eta a) = (free_co_tm a)"
| "free_co_co (g_Left g g') = (free_co_co g |\<union>| free_co_co g')"
| "free_co_co (g_Right g g') = (free_co_co g |\<union>| free_co_co g')"
| "free_co_constraint (Eq a b A) = (free_co_tm a |\<union>| free_co_tm b |\<union>| free_co_tm A)"

lemma fresh_name:
  "\<exists>x::nat. x |\<notin>| L"
  by (metis finite_fset infinite_UNIV_nat subsetI subset_UNIV subset_antisym)

lemma cofinite_witness:
  assumes "\<forall>x::nat. x |\<notin>| L \<longrightarrow> P x"
  obtains x where "x |\<notin>| L" "P x"
  using assms fresh_name by blast

lemma scope_mono_tm:
    "scope_tm n m t \<Longrightarrow> n \<le> n2 \<Longrightarrow> m \<le> m2 \<Longrightarrow> scope_tm n2 m2 t"
  and scope_mono_brs:
    "scope_brs n m bs \<Longrightarrow> n \<le> n2 \<Longrightarrow> m \<le> m2 \<Longrightarrow> scope_brs n2 m2 bs"
  and scope_mono_co:
    "scope_co n m g \<Longrightarrow> n \<le> n2 \<Longrightarrow> m \<le> m2 \<Longrightarrow> scope_co n2 m2 g"
  and scope_mono_constraint:
    "scope_constraint n m p \<Longrightarrow> n \<le> n2 \<Longrightarrow> m \<le> m2 \<Longrightarrow> scope_constraint n2 m2 p"
  by (induction t and bs and g and p arbitrary: n m n2 m2 and n m n2 m2 and n m n2 m2 and n m n2 m2
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: less_le_trans)

lemmas scope_mono = scope_mono_tm scope_mono_brs scope_mono_co scope_mono_constraint

lemma scope_open_tm_var_tm:
    "k \<le> n \<Longrightarrow> scope_tm n m (open_tm_wrt_tm_rec k (a_Var_f x) t) = scope_tm (Suc n) m t"
  and scope_open_tm_var_brs:
    "k \<le> n \<Longrightarrow> scope_brs n m (open_brs_wrt_tm_rec k (a_Var_f x) bs) = scope_brs (Suc n) m bs"
  and scope_open_tm_var_co:
    "k \<le> n \<Longrightarrow> scope_co n m (open_co_wrt_tm_rec k (a_Var_f x) g) = scope_co (Suc n) m g"
  and scope_open_tm_var_constraint:
    "k \<le> n \<Longrightarrow> scope_constraint n m (open_constraint_wrt_tm_rec k (a_Var_f x) p) = scope_constraint (Suc n) m p"
  by (induction t and bs and g and p arbitrary: k x n m and k x n m and k x n m and k x n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: less_Suc_eq_le split: if_splits)

lemmas scope_open_tm_var = scope_open_tm_var_tm scope_open_tm_var_brs scope_open_tm_var_co scope_open_tm_var_constraint

lemma scope_open_tm_id_tm:
    "scope_tm n m t \<Longrightarrow> n \<le> k \<Longrightarrow> open_tm_wrt_tm_rec k u t = t"
  and scope_open_tm_id_brs:
    "scope_brs n m bs \<Longrightarrow> n \<le> k \<Longrightarrow> open_brs_wrt_tm_rec k u bs = bs"
  and scope_open_tm_id_co:
    "scope_co n m g \<Longrightarrow> n \<le> k \<Longrightarrow> open_co_wrt_tm_rec k u g = g"
  and scope_open_tm_id_constraint:
    "scope_constraint n m p \<Longrightarrow> n \<le> k \<Longrightarrow> open_constraint_wrt_tm_rec k u p = p"
  by (induction t and bs and g and p arbitrary: k u n m and k u n m and k u n m and k u n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas scope_open_tm_id = scope_open_tm_id_tm scope_open_tm_id_brs scope_open_tm_id_co scope_open_tm_id_constraint

lemma scope_open_tm_tm:
    "scope_tm (Suc n) m t \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scope_tm n m (open_tm_wrt_tm_rec k u t)"
  and scope_open_tm_brs:
    "scope_brs (Suc n) m bs \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scope_brs n m (open_brs_wrt_tm_rec k u bs)"
  and scope_open_tm_co:
    "scope_co (Suc n) m g \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scope_co n m (open_co_wrt_tm_rec k u g)"
  and scope_open_tm_constraint:
    "scope_constraint (Suc n) m p \<Longrightarrow> scope_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scope_constraint n m (open_constraint_wrt_tm_rec k u p)"
  by (induction t and bs and g and p arbitrary: k u n m and k u n m and k u n m and k u n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: scope_mono_tm[where n=0 and m=0] less_le_trans)

lemmas scope_open_tm = scope_open_tm_tm scope_open_tm_brs scope_open_tm_co scope_open_tm_constraint

lemma size_open_tm_tm [simp]:
    "size (open_tm_wrt_tm_rec k (a_Var_f x) t) = size t"
  and size_open_tm_brs [simp]:
    "size (open_brs_wrt_tm_rec k (a_Var_f x) bs) = size bs"
  and size_open_tm_co [simp]:
    "size (open_co_wrt_tm_rec k (a_Var_f x) g) = size g"
  and size_open_tm_constraint [simp]:
    "size (open_constraint_wrt_tm_rec k (a_Var_f x) p) = size p"
  by (induction t and bs and g and p arbitrary: k x and k x and k x and k x
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas size_open_tm = size_open_tm_tm size_open_tm_brs size_open_tm_co size_open_tm_constraint

lemma scope_open_co_var_tm:
    "k \<le> m \<Longrightarrow> scope_tm n m (open_tm_wrt_co_rec k (g_Var_f x) t) = scope_tm n (Suc m) t"
  and scope_open_co_var_brs:
    "k \<le> m \<Longrightarrow> scope_brs n m (open_brs_wrt_co_rec k (g_Var_f x) bs) = scope_brs n (Suc m) bs"
  and scope_open_co_var_co:
    "k \<le> m \<Longrightarrow> scope_co n m (open_co_wrt_co_rec k (g_Var_f x) g) = scope_co n (Suc m) g"
  and scope_open_co_var_constraint:
    "k \<le> m \<Longrightarrow> scope_constraint n m (open_constraint_wrt_co_rec k (g_Var_f x) p) = scope_constraint n (Suc m) p"
  by (induction t and bs and g and p arbitrary: k x n m and k x n m and k x n m and k x n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: less_Suc_eq_le split: if_splits)

lemmas scope_open_co_var = scope_open_co_var_tm scope_open_co_var_brs scope_open_co_var_co scope_open_co_var_constraint

lemma scope_open_co_id_tm:
    "scope_tm n m t \<Longrightarrow> m \<le> k \<Longrightarrow> open_tm_wrt_co_rec k u t = t"
  and scope_open_co_id_brs:
    "scope_brs n m bs \<Longrightarrow> m \<le> k \<Longrightarrow> open_brs_wrt_co_rec k u bs = bs"
  and scope_open_co_id_co:
    "scope_co n m g \<Longrightarrow> m \<le> k \<Longrightarrow> open_co_wrt_co_rec k u g = g"
  and scope_open_co_id_constraint:
    "scope_constraint n m p \<Longrightarrow> m \<le> k \<Longrightarrow> open_constraint_wrt_co_rec k u p = p"
  by (induction t and bs and g and p arbitrary: k u n m and k u n m and k u n m and k u n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas scope_open_co_id = scope_open_co_id_tm scope_open_co_id_brs scope_open_co_id_co scope_open_co_id_constraint

lemma scope_open_co_tm:
    "scope_tm n (Suc m) t \<Longrightarrow> scope_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scope_tm n m (open_tm_wrt_co_rec k u t)"
  and scope_open_co_brs:
    "scope_brs n (Suc m) bs \<Longrightarrow> scope_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scope_brs n m (open_brs_wrt_co_rec k u bs)"
  and scope_open_co_co:
    "scope_co n (Suc m) g \<Longrightarrow> scope_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scope_co n m (open_co_wrt_co_rec k u g)"
  and scope_open_co_constraint:
    "scope_constraint n (Suc m) p \<Longrightarrow> scope_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scope_constraint n m (open_constraint_wrt_co_rec k u p)"
  by (induction t and bs and g and p arbitrary: k u n m and k u n m and k u n m and k u n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: scope_mono_co[where n=0 and m=0] less_le_trans)

lemmas scope_open_co = scope_open_co_tm scope_open_co_brs scope_open_co_co scope_open_co_constraint

lemma size_open_co_tm [simp]:
    "size (open_tm_wrt_co_rec k (g_Var_f x) t) = size t"
  and size_open_co_brs [simp]:
    "size (open_brs_wrt_co_rec k (g_Var_f x) bs) = size bs"
  and size_open_co_co [simp]:
    "size (open_co_wrt_co_rec k (g_Var_f x) g) = size g"
  and size_open_co_constraint [simp]:
    "size (open_constraint_wrt_co_rec k (g_Var_f x) p) = size p"
  by (induction t and bs and g and p arbitrary: k x and k x and k x and k x
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas size_open_co = size_open_co_tm size_open_co_brs size_open_co_co size_open_co_constraint

definition closed_map where
  "closed_map s \<longleftrightarrow> (\<forall>x. scope_tm 0 0 (fst s x)) \<and> (\<forall>x. scope_co 0 0 (snd s x))"

lemma closed_map_components:
  "closed_map s \<Longrightarrow> scope_tm 0 0 (fst s x)"
  "closed_map s \<Longrightarrow> scope_co 0 0 (snd s x)"
  by (auto simp: closed_map_def)

lemma scope_map_free_tm:
    "scope_tm n m t \<Longrightarrow> closed_map s \<Longrightarrow> scope_tm n m (map_free_tm s t)"
  and scope_map_free_brs:
    "scope_brs n m bs \<Longrightarrow> closed_map s \<Longrightarrow> scope_brs n m (map_free_brs s bs)"
  and scope_map_free_co:
    "scope_co n m g \<Longrightarrow> closed_map s \<Longrightarrow> scope_co n m (map_free_co s g)"
  and scope_map_free_constraint:
    "scope_constraint n m p \<Longrightarrow> closed_map s \<Longrightarrow> scope_constraint n m (map_free_constraint s p)"
  by (induction t and bs and g and p arbitrary: n m s and n m s and n m s and n m s
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto intro: closed_map_components(1)[THEN scope_mono_tm] closed_map_components(2)[THEN scope_mono_co])

lemmas scope_map_free = scope_map_free_tm scope_map_free_brs scope_map_free_co scope_map_free_constraint

lemma map_free_open_tm_tm [simp]:
    "closed_map s \<Longrightarrow> map_free_tm s (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (map_free_tm s u) (map_free_tm s t)"
  and map_free_open_tm_brs [simp]:
    "closed_map s \<Longrightarrow> map_free_brs s (open_brs_wrt_tm_rec k u bs) = open_brs_wrt_tm_rec k (map_free_tm s u) (map_free_brs s bs)"
  and map_free_open_tm_co [simp]:
    "closed_map s \<Longrightarrow> map_free_co s (open_co_wrt_tm_rec k u g) = open_co_wrt_tm_rec k (map_free_tm s u) (map_free_co s g)"
  and map_free_open_tm_constraint [simp]:
    "closed_map s \<Longrightarrow> map_free_constraint s (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (map_free_tm s u) (map_free_constraint s p)"
  by (induction t and bs and g and p arbitrary: k u s and k u s and k u s and k u s
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: scope_open_tm_id_tm[where n=0 and m=0, OF closed_map_components(1)]
       scope_open_tm_id_co[where n=0 and m=0, OF closed_map_components(2)])

lemmas map_free_open_tm = map_free_open_tm_tm map_free_open_tm_brs map_free_open_tm_co map_free_open_tm_constraint

lemma map_free_open_co_tm [simp]:
    "closed_map s \<Longrightarrow> map_free_tm s (open_tm_wrt_co_rec k u t) = open_tm_wrt_co_rec k (map_free_co s u) (map_free_tm s t)"
  and map_free_open_co_brs [simp]:
    "closed_map s \<Longrightarrow> map_free_brs s (open_brs_wrt_co_rec k u bs) = open_brs_wrt_co_rec k (map_free_co s u) (map_free_brs s bs)"
  and map_free_open_co_co [simp]:
    "closed_map s \<Longrightarrow> map_free_co s (open_co_wrt_co_rec k u g) = open_co_wrt_co_rec k (map_free_co s u) (map_free_co s g)"
  and map_free_open_co_constraint [simp]:
    "closed_map s \<Longrightarrow> map_free_constraint s (open_constraint_wrt_co_rec k u p) = open_constraint_wrt_co_rec k (map_free_co s u) (map_free_constraint s p)"
  by (induction t and bs and g and p arbitrary: k u s and k u s and k u s and k u s
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: scope_open_co_id_tm[where n=0 and m=0, OF closed_map_components(1)]
       scope_open_co_id_co[where n=0 and m=0, OF closed_map_components(2)])

lemmas map_free_open_co = map_free_open_co_tm map_free_open_co_brs map_free_open_co_co map_free_open_co_constraint

definition erase_map where
  "erase_map s = ((\<lambda>x. erase_tm (fst s x)), g_Var_f)"

lemma erase_open_tm_tm [simp]: "erase_tm (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm t)"
  and erase_open_tm_brs [simp]: "erase_brs (open_brs_wrt_tm_rec k u bs) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs bs)"
  and erase_open_tm_constraint [simp]: "erase_constraint (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint p)"
  by (induction t and bs and p arbitrary: k u and k u and k u
      rule: erase_tm_erase_brs_erase_constraint.induct)
    auto

lemmas erase_open_tm = erase_open_tm_tm erase_open_tm_brs erase_open_tm_constraint

lemma erase_open_co_tm [simp]: "erase_tm (open_tm_wrt_co_rec k u t) = erase_tm t"
  and erase_open_co_brs [simp]: "erase_brs (open_brs_wrt_co_rec k u bs) = erase_brs bs"
  and erase_open_co_constraint [simp]: "erase_constraint (open_constraint_wrt_co_rec k u p) = erase_constraint p"
  by (induction t and bs and p arbitrary: k u and k u and k u
      rule: erase_tm_erase_brs_erase_constraint.induct)
    auto

lemmas erase_open_co = erase_open_co_tm erase_open_co_brs erase_open_co_constraint

lemma erase_map_free_tm [simp]: "erase_tm (map_free_tm s t) = map_free_tm (erase_map s) (erase_tm t)"
  and erase_map_free_brs [simp]: "erase_brs (map_free_brs s bs) = map_free_brs (erase_map s) (erase_brs bs)"
  and erase_map_free_constraint [simp]: "erase_constraint (map_free_constraint s p) = map_free_constraint (erase_map s) (erase_constraint p)"
  by (induction t and bs and p arbitrary: s and s and s
      rule: erase_tm_erase_brs_erase_constraint.induct)
    (auto simp: erase_map_def)

lemmas erase_map_free = erase_map_free_tm erase_map_free_brs erase_map_free_constraint

lemma scope_erase_tm [simp]: "scope_tm n m t \<Longrightarrow> scope_tm n m' (erase_tm t)"
  and scope_erase_brs [simp]: "scope_brs n m bs \<Longrightarrow> scope_brs n m' (erase_brs bs)"
  and scope_erase_constraint [simp]: "scope_constraint n m p \<Longrightarrow> scope_constraint n m' (erase_constraint p)"
  by (induction t and bs and p arbitrary: n m m' and n m m' and n m m'
      rule: erase_tm_erase_brs_erase_constraint.induct)
    auto

lemmas scope_erase = scope_erase_tm scope_erase_brs scope_erase_constraint

lemma closed_erase_map:
  "closed_map s \<Longrightarrow> closed_map (erase_map s)"
  by (auto simp: closed_map_def erase_map_def intro: scope_erase_tm)

definition avoid_map where
  "avoid_map s y \<longleftrightarrow>
    fst s y = a_Var_f y \<and> snd s y = g_Var_f y \<and>
    (\<forall>x. x \<noteq> y \<longrightarrow> y |\<notin>| fv_tm_tm_tm (erase_tm (fst s x)))"

lemma avoid_map_var [simp]:
  "avoid_map s y \<Longrightarrow> map_free_tm s (a_Var_f y) = a_Var_f y"
  "avoid_map s y \<Longrightarrow> map_free_co s (g_Var_f y) = g_Var_f y"
  by (auto simp: avoid_map_def)

lemma map_free_preserves_fresh_tm:
    "x |\<notin>| fv_tm_tm_tm t \<Longrightarrow> avoid_map s x \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (map_free_tm (erase_map s) t)"
  and map_free_preserves_fresh_brs:
    "x |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> avoid_map s x \<Longrightarrow> x |\<notin>| fv_tm_tm_brs (map_free_brs (erase_map s) bs)"
  and map_free_preserves_fresh_co:
    "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> avoid_map s x \<Longrightarrow> x |\<notin>| fv_tm_tm_co (map_free_co (erase_map s) g)"
  and map_free_preserves_fresh_constraint:
    "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> avoid_map s x \<Longrightarrow> x |\<notin>| fv_tm_tm_constraint (map_free_constraint (erase_map s) p)"
  by (induction t and bs and g and p arbitrary: s x and s x and s x and s x
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: avoid_map_def erase_map_def)

lemmas map_free_preserves_fresh = map_free_preserves_fresh_tm map_free_preserves_fresh_brs map_free_preserves_fresh_co map_free_preserves_fresh_constraint

lemma map_free_rho:
  "avoid_map s x \<Longrightarrow> RhoCheck r x (erase_tm t) \<Longrightarrow> RhoCheck r x (erase_tm (map_free_tm s t))"
  using map_free_preserves_fresh_tm[of x "erase_tm t" s]
  by (cases r) auto

lemma map_free_open_as_tm_tm:
    "x |\<notin>| fv_tm_tm_tm t \<Longrightarrow> map_free_tm ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) (open_tm_wrt_tm_rec k (a_Var_f x) t) = open_tm_wrt_tm_rec k u t"
  and map_free_open_as_tm_brs:
    "x |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> map_free_brs ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) (open_brs_wrt_tm_rec k (a_Var_f x) bs) = open_brs_wrt_tm_rec k u bs"
  and map_free_open_as_tm_co:
    "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> map_free_co ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) (open_co_wrt_tm_rec k (a_Var_f x) g) = open_co_wrt_tm_rec k u g"
  and map_free_open_as_tm_constraint:
    "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> map_free_constraint ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) (open_constraint_wrt_tm_rec k (a_Var_f x) p) = open_constraint_wrt_tm_rec k u p"
  by (induction t and bs and g and p arbitrary: k x u and k x u and k x u and k x u
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas map_free_open_as_tm = map_free_open_as_tm_tm map_free_open_as_tm_brs map_free_open_as_tm_co map_free_open_as_tm_constraint

lemma map_free_open_as_co_tm:
    "x |\<notin>| free_co_tm t \<Longrightarrow> map_free_tm (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) (open_tm_wrt_co_rec k (g_Var_f x) t) = open_tm_wrt_co_rec k u t"
  and map_free_open_as_co_brs:
    "x |\<notin>| free_co_brs bs \<Longrightarrow> map_free_brs (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) (open_brs_wrt_co_rec k (g_Var_f x) bs) = open_brs_wrt_co_rec k u bs"
  and map_free_open_as_co_co:
    "x |\<notin>| free_co_co g \<Longrightarrow> map_free_co (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) (open_co_wrt_co_rec k (g_Var_f x) g) = open_co_wrt_co_rec k u g"
  and map_free_open_as_co_constraint:
    "x |\<notin>| free_co_constraint p \<Longrightarrow> map_free_constraint (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) (open_constraint_wrt_co_rec k (g_Var_f x) p) = open_constraint_wrt_co_rec k u p"
  by (induction t and bs and g and p arbitrary: k x u and k x u and k x u and k x u
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas map_free_open_as_co = map_free_open_as_co_tm map_free_open_as_co_brs map_free_open_as_co_co map_free_open_as_co_constraint

lemma map_free_identity_tm [simp]:
    "map_free_tm (a_Var_f, g_Var_f) t = t"
  and map_free_identity_brs [simp]:
    "map_free_brs (a_Var_f, g_Var_f) bs = bs"
  and map_free_identity_co [simp]:
    "map_free_co (a_Var_f, g_Var_f) g = g"
  and map_free_identity_constraint [simp]:
    "map_free_constraint (a_Var_f, g_Var_f) p = p"
  by (induction t and bs and g and p 
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    simp_all

lemmas map_free_identity = map_free_identity_tm map_free_identity_brs map_free_identity_co map_free_identity_constraint

lemma map_free_tm_fresh_tm:
    "x |\<notin>| fv_tm_tm_tm t \<Longrightarrow> map_free_tm ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) t = t"
  and map_free_tm_fresh_brs:
    "x |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> map_free_brs ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) bs = bs"
  and map_free_tm_fresh_co:
    "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> map_free_co ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) g = g"
  and map_free_tm_fresh_constraint:
    "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> map_free_constraint ((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f) p = p"
  by (induction t and bs and g and p arbitrary: x u and x u and x u and x u
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas map_free_tm_fresh = map_free_tm_fresh_tm map_free_tm_fresh_brs map_free_tm_fresh_co map_free_tm_fresh_constraint

lemma map_free_co_fresh_tm:
    "x |\<notin>| free_co_tm t \<Longrightarrow> map_free_tm (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) t = t"
  and map_free_co_fresh_brs:
    "x |\<notin>| free_co_brs bs \<Longrightarrow> map_free_brs (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) bs = bs"
  and map_free_co_fresh_co:
    "x |\<notin>| free_co_co g \<Longrightarrow> map_free_co (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) g = g"
  and map_free_co_fresh_constraint:
    "x |\<notin>| free_co_constraint p \<Longrightarrow> map_free_constraint (a_Var_f, (\<lambda>y. if y = x then u else g_Var_f y)) p = p"
  by (induction t and bs and g and p arbitrary: x u and x u and x u and x u
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    auto

lemmas map_free_co_fresh = map_free_co_fresh_tm map_free_co_fresh_brs map_free_co_fresh_co map_free_co_fresh_constraint

lemma cofinite_const [simp]:
  "(\<forall>x::nat. x |\<notin>| L \<longrightarrow> P) \<longleftrightarrow> P"
  using fresh_name[of L] by blast

declare scope_open_tm_var [simp] scope_open_co_var [simp]

lemma scope_casted_body:
  assumes same: "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_tm b (a_Var_f x) =
      open_tm_wrt_tm a (a_Conv (a_Var_f x) (g_Sym g))"
    and a: "scope_tm 1 0 a" and g: "scope_co 0 0 g"
  shows "scope_tm 1 0 b"
proof -
  from same obtain x where E: "open_tm_wrt_tm b (a_Var_f x) =
    open_tm_wrt_tm a (a_Conv (a_Var_f x) (g_Sym g))"
    by (rule cofinite_witness) blast
  have "scope_tm 0 0 (a_Conv (a_Var_f x) (g_Sym g))" using g by simp
  with a E have "scope_tm 0 0 (open_tm_wrt_tm b (a_Var_f x))"
    using scope_open_tm_tm[where n=0 and m=0 and k=0] by (simp add: E)
  then show ?thesis by simp
qed

fun scope_sort where
  "scope_sort (Tm A) = scope_tm 0 0 A"
| "scope_sort (Co p) = scope_constraint 0 0 p"

lemma imp_conj_split: "(P \<longrightarrow> Q \<and> R) \<longleftrightarrow> (P \<longrightarrow> Q) \<and> (P \<longrightarrow> R)"
  by blast

lemma scope_sort_members:
  assumes "\<forall>x u. (x,u) \<in> set G \<longrightarrow> scope_sort u"
  shows "(x,Tm A) \<in> set G \<Longrightarrow> scope_tm 0 0 A"
    "(c,Co (Eq a b A)) \<in> set G \<Longrightarrow> scope_tm 0 0 a"
    "(c,Co (Eq a b A)) \<in> set G \<Longrightarrow> scope_tm 0 0 b"
  using assms by fastforce+

lemma cofinite_not_all [simp]: "\<not> (\<forall>x::nat. x |\<in>| L)"
  using fresh_name[of L] by blast

lemma scope_ann_prop:
  "AnnPropWff G p \<Longrightarrow> scope_constraint 0 0 p"
  and scope_ann_typing:
  "AnnTyping G a A \<Longrightarrow> scope_tm 0 0 a \<and> scope_tm 0 0 A"
  and scope_ann_iso:
  "AnnIso G D g p q \<Longrightarrow> scope_co 0 0 g \<and> scope_constraint 0 0 p \<and> scope_constraint 0 0 q"
  and scope_ann_eq:
  "AnnDefEq G D g a b \<Longrightarrow> scope_co 0 0 g \<and> scope_tm 0 0 a \<and> scope_tm 0 0 b"
  and scope_ann_ctx:
  "AnnCtx G \<Longrightarrow> (\<forall>x u. (x,u) \<in> set G \<longrightarrow> scope_sort u)"
  and scope_ann_sig:
  "AnnSig S \<Longrightarrow> True"
  by (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
     (auto simp: imp_conj_split all_conj_distrib
       intro: scope_open_tm scope_open_co scope_casted_body[unfolded One_nat_def] scope_sort_members)

lemma lc_scope_constraint:
  "lc_constraint p \<Longrightarrow> scope_constraint 0 0 p"
  and lc_scope_co:
  "lc_co g \<Longrightarrow> scope_co 0 0 g"
  and lc_scope_brs:
  "lc_brs bs \<Longrightarrow> scope_brs 0 0 bs"
  and lc_scope_tm:
  "lc_tm t \<Longrightarrow> scope_tm 0 0 t"
  by (induction rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts)
     (auto simp: imp_conj_split all_conj_distrib)

inductive_simps lc_constructor_simps:
  "lc_tm a_Star"
  "lc_tm (a_Var_b x0)"
  "lc_tm (a_Var_f x0)"
  "lc_tm (a_Abs x0 x1 x2)"
  "lc_tm (a_UAbs x0 x1)"
  "lc_tm (a_App x0 x1 x2)"
  "lc_tm (a_Fam x0)"
  "lc_tm (a_Const x0)"
  "lc_tm (a_Pi x0 x1 x2)"
  "lc_tm (a_Conv x0 x1)"
  "lc_tm (a_CPi x0 x1)"
  "lc_tm (a_CAbs x0 x1)"
  "lc_tm (a_UCAbs x0)"
  "lc_tm (a_CApp x0 x1)"
  "lc_tm a_Bullet"
  "lc_tm (a_DataCon x0)"
  "lc_tm (a_Case x0 x1)"
  "lc_brs br_None"
  "lc_brs (br_One x0 x1 x2)"
  "lc_co g_Triv"
  "lc_co (g_Var_b x0)"
  "lc_co (g_Var_f x0)"
  "lc_co (g_Beta x0 x1)"
  "lc_co (g_Refl x0)"
  "lc_co (g_Refl2 x0 x1 x2)"
  "lc_co (g_Sym x0)"
  "lc_co (g_Trans x0 x1)"
  "lc_co (g_PiCong x0 x1 x2)"
  "lc_co (g_AbsCong x0 x1 x2)"
  "lc_co (g_AppCong x0 x1 x2)"
  "lc_co (g_PiFst x0)"
  "lc_co (g_CPiFst x0)"
  "lc_co (g_IsoSnd x0)"
  "lc_co (g_PiSnd x0 x1)"
  "lc_co (g_CPiCong x0 x1)"
  "lc_co (g_CAbsCong x0 x1 x2)"
  "lc_co (g_CAppCong x0 x1 x2)"
  "lc_co (g_CPiSnd x0 x1 x2)"
  "lc_co (g_Cast x0 x1)"
  "lc_co (g_EqCong x0 x1 x2)"
  "lc_co (g_IsoConv x0 x1 x2)"
  "lc_co (g_Eta x0)"
  "lc_co (g_Left x0 x1)"
  "lc_co (g_Right x0 x1)"
  "lc_constraint (Eq x0 x1 x2)"

lemma scope_lc_by_size:
  "(\<forall>t. size t = n \<longrightarrow> scope_tm 0 0 t \<longrightarrow> lc_tm t) \<and>
   (\<forall>bs. size bs = n \<longrightarrow> scope_brs 0 0 bs \<longrightarrow> lc_brs bs) \<and>
   (\<forall>g. size g = n \<longrightarrow> scope_co 0 0 g \<longrightarrow> lc_co g) \<and>
   (\<forall>p. size p = n \<longrightarrow> scope_constraint 0 0 p \<longrightarrow> lc_constraint p)"
proof (induction n rule: less_induct)
  case (less n)
  then have IH:
    "size t < n \<Longrightarrow> scope_tm 0 0 t \<Longrightarrow> lc_tm t"
    "size bs < n \<Longrightarrow> scope_brs 0 0 bs \<Longrightarrow> lc_brs bs"
    "size g < n \<Longrightarrow> scope_co 0 0 g \<Longrightarrow> lc_co g"
    "size p < n \<Longrightarrow> scope_constraint 0 0 p \<Longrightarrow> lc_constraint p"
    for t bs g p by blast+
  show ?case
  proof (intro conjI allI impI)
    fix t assume "size t = n" "scope_tm 0 0 t"
    then show "lc_tm t"
      apply (cases t)
      apply (simp_all add: lc_constructor_simps)
      by (((intro conjI allI)?; rule IH; simp add: less_Suc_eq_le))+
  next
    fix bs assume "size bs = n" "scope_brs 0 0 bs"
    then show "lc_brs bs"
      apply (cases bs)
      apply (simp_all add: lc_constructor_simps)
      by (((intro conjI allI)?; rule IH; simp add: less_Suc_eq_le))+
  next
    fix g assume "size g = n" "scope_co 0 0 g"
    then show "lc_co g"
      apply (cases g)
      apply (simp_all add: lc_constructor_simps)
      by (((intro conjI allI)?; rule IH; simp add: less_Suc_eq_le))+
  next
    fix p assume "size p = n" "scope_constraint 0 0 p"
    then show "lc_constraint p" apply (cases p)
      apply (simp_all add: lc_constructor_simps)
      by (((intro conjI allI)?; rule IH; simp add: less_Suc_eq_le))+
  qed
qed

lemma scope_lc:
  "scope_tm 0 0 t \<Longrightarrow> lc_tm t"
  "scope_brs 0 0 bs \<Longrightarrow> lc_brs bs"
  "scope_co 0 0 g \<Longrightarrow> lc_co g"
  "scope_constraint 0 0 p \<Longrightarrow> lc_constraint p"
  using scope_lc_by_size by blast+

lemma map_free_lc:
  "lc_tm t \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (map_free_tm s t)"
  "lc_co g \<Longrightarrow> closed_map s \<Longrightarrow> lc_co (map_free_co s g)"
  "lc_constraint p \<Longrightarrow> closed_map s \<Longrightarrow> lc_constraint (map_free_constraint s p)"
  by (blast intro: lc_scope_tm lc_scope_co lc_scope_constraint scope_lc scope_map_free)+

lemma erase_idem [simp]:
  "erase_tm (erase_tm t) = erase_tm t"
  and erase_brs_idem [simp]: "erase_brs (erase_brs bs) = erase_brs bs"
  and erase_constraint_idem [simp]: "erase_constraint (erase_constraint p) = erase_constraint p"
  by (induction t and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma avoid_erase_map [simp]: "avoid_map s x \<Longrightarrow> avoid_map (erase_map s) x"
  by (auto simp: avoid_map_def erase_map_def)

definition valid_map where
  "valid_map s K \<longleftrightarrow> closed_map s \<and> (\<forall>x. x |\<notin>| K \<longrightarrow> avoid_map s x)"

lemma avoid_map_components:
  "avoid_map s y \<Longrightarrow> fst s y = a_Var_f y"
  "avoid_map s y \<Longrightarrow> snd s y = g_Var_f y"
  by (simp_all add: avoid_map_def)

lemma map_free_lc_shape_0:
  "lc_tm (a_Pi r A B) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_Pi r (map_free_tm s A) (map_free_tm s B))"
  using map_free_lc(1)[where t="a_Pi r A B"] by simp

lemma map_free_lc_shape_1:
  "lc_tm (a_CPi p B) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_CPi (map_free_constraint s p) (map_free_tm s B))"
  using map_free_lc(1)[where t="a_CPi p B"] by simp

lemma map_free_lc_shape_2:
  "lc_tm (a_Abs Rel A b) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_Abs Rel (map_free_tm s A) (map_free_tm s b))"
  using map_free_lc(1)[where t="a_Abs Rel A b"] by simp

lemma map_free_lc_shape_3:
  "lc_tm (a_UAbs Rel b) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_UAbs Rel (map_free_tm s b))"
  using map_free_lc(1)[where t="a_UAbs Rel b"] by simp

lemma map_free_lc_shape_4:
  "lc_tm (a_CAbs p b) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_CAbs (map_free_constraint s p) (map_free_tm s b))"
  using map_free_lc(1)[where t="a_CAbs p b"] by simp

lemma map_free_lc_shape_5:
  "lc_tm (a_UCAbs b) \<Longrightarrow> closed_map s \<Longrightarrow> lc_tm (a_UCAbs (map_free_tm s b))"
  using map_free_lc(1)[where t="a_UCAbs b"] by simp

lemma map_free_cv:
  "CoercedValue t \<Longrightarrow> valid_map s K \<Longrightarrow> CoercedValue (map_free_tm s t)"
  and map_free_value: "Value t \<Longrightarrow> valid_map s K \<Longrightarrow> Value (map_free_tm s t)"
  and map_free_value_type: "value_type t \<Longrightarrow> valid_map s K \<Longrightarrow> True"
proof (induction rule: CoercedValue_Value_value_type.inducts)
  case (Value_UAbsIrrel L a)
  show ?case
  proof (simp, rule CoercedValue_Value_value_type.Value_UAbsIrrel[where L="L |\<union>| K"])
    show "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
      Value (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x))"
      using Value_UAbsIrrel by (fastforce simp: valid_map_def avoid_map_def)
  qed
next
  case (Value_AbsIrrel A L a)
  show ?case
  proof (simp, rule CoercedValue_Value_value_type.Value_AbsIrrel[where L="L |\<union>| K"])
    show "lc_tm (map_free_tm s A)"
      using Value_AbsIrrel by (auto simp: valid_map_def intro: map_free_lc)
    show "\<forall>x. x |\<notin>| L |\<union>| K \<longrightarrow>
      CoercedValue (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x))"
      using Value_AbsIrrel by (fastforce simp: valid_map_def avoid_map_def)
  qed
qed (auto intro: CoercedValue_Value_value_type.intros map_free_lc
      map_free_lc_shape_0 map_free_lc_shape_1 map_free_lc_shape_2 map_free_lc_shape_3 map_free_lc_shape_4 map_free_lc_shape_5 simp: valid_map_def)+

lemma map_free_erase_Beta:
  assumes beta: "Beta (erase_tm a) (erase_tm b)" and s: "valid_map s K"
  shows "Beta (erase_tm (map_free_tm s a)) (erase_tm (map_free_tm s b))"
proof -
  have S: "valid_map (erase_map s) K" using s
    by (auto simp: valid_map_def intro: closed_erase_map)
  have C: "closed_map (erase_map s)" using S by (simp add: valid_map_def)
  have "Beta (map_free_tm (erase_map s) u) (map_free_tm (erase_map s) v)"
    if "Beta u v" for u v
    using that
  proof (cases rule: Beta.cases)
    case (Beta_AppAbs b r v)
    have lb: "lc_tm (map_free_tm (erase_map s) b)"
      using Beta_AppAbs C by (auto intro: map_free_lc)
    have v: "Value (map_free_tm (erase_map s) (a_UAbs r v))"
      using Beta_AppAbs map_free_value[OF _ S] by blast
    from Beta_AppAbs lb v C show ?thesis
      by (simp add: Beta_reduction_in_one_reduction.Beta_AppAbs)
  next
    case (Beta_CAppCAbs b)
    have "lc_tm (map_free_tm (erase_map s) (a_UCAbs b))"
      using Beta_CAppCAbs C by (auto intro: map_free_lc_shape_5)
    from this Beta_CAppCAbs C show ?thesis
      by (simp add: Beta_reduction_in_one_reduction.Beta_CAppCAbs)
  next
    case Beta_Axiom
    then show ?thesis
      by (auto simp: toplevel_def erase_sig_def an_toplevel_def FixDef_def
        intro: Beta_reduction_in_one_reduction.Beta_Axiom[unfolded toplevel_def erase_sig_def an_toplevel_def FixDef_def])
  qed
  from this[OF beta] show ?thesis by simp
qed

fun map_free_sort where
  "map_free_sort s (Tm A) = Tm (map_free_tm s A)"
| "map_free_sort s (Co p) = Co (map_free_constraint s p)"

lemma binds_in_ctx_dom:
  "(x,u) \<in> set G \<Longrightarrow> x |\<in>| ctx_dom G"
  by (auto simp: image_iff intro!: bexI[where x="(x,u)"])

lemma ctx_dom_mono:
  "set G \<subseteq> set H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  by (auto simp: fsubset_iff image_iff)

definition ann_env where
  "ann_env s G H D E \<longleftrightarrow>
   (\<forall>W. AnnCtx W \<longrightarrow> set H \<subseteq> set W \<longrightarrow>
     (\<forall>x A. (x,Tm A) \<in> set G \<longrightarrow>
       AnnTyping W (fst s x) (map_free_tm s A)) \<and>
     (\<forall>c a b A F. (c,Co (Eq a b A)) \<in> set G \<longrightarrow>
       ((c |\<in>| D \<and> E |\<subseteq>| F) \<or> ctx_dom H |\<subseteq>| F) \<longrightarrow>
       AnnDefEq W F (snd s c) (map_free_tm s a) (map_free_tm s b)))"

lemma ann_env_tm:
  "ann_env s G H D E \<Longrightarrow> AnnCtx W \<Longrightarrow> set H \<subseteq> set W \<Longrightarrow>
   (x,Tm A) \<in> set G \<Longrightarrow> AnnTyping W (fst s x) (map_free_tm s A)"
  unfolding ann_env_def by blast

lemma ann_env_co:
  "ann_env s G H D E \<Longrightarrow> AnnCtx W \<Longrightarrow> set H \<subseteq> set W \<Longrightarrow>
   (c,Co (Eq a b A)) \<in> set G \<Longrightarrow>
   (c |\<in>| D \<and> E |\<subseteq>| F) \<or> ctx_dom H |\<subseteq>| F \<Longrightarrow>
   AnnDefEq W F (snd s c) (map_free_tm s a) (map_free_tm s b)"
  unfolding ann_env_def by blast

lemma ann_env_full:
  "ann_env s G H D E \<Longrightarrow> ann_env s G H (ctx_dom G) (ctx_dom H)"
  unfolding ann_env_def by blast

lemma ann_env_extend:
  assumes old: "ann_env s G H D E" and avoid: "avoid_map s y" and avail: "y |\<notin>| D"
  shows "ann_env s ((y,U)#G) ((y,map_free_sort s U)#H) D E"
proof (unfold ann_env_def, intro allI impI conjI)
  fix W x A
  assume W: "AnnCtx W" and sub: "set ((y,map_free_sort s U)#H) \<subseteq> set W"
    and bind: "(x,Tm A) \<in> set ((y,U)#G)"
  show "AnnTyping W (fst s x) (map_free_tm s A)"
  proof (cases "(x,Tm A) \<in> set G")
    case True
    show ?thesis by (rule ann_env_tm[OF old W _ True]) (use sub in auto)
  next
    case False
    from False bind have x: "x = y" "U = Tm A" by simp_all
    then have "(x, Tm (map_free_tm s A)) \<in> set W" using sub by auto
    then show ?thesis using x avoid W by (auto simp: avoid_map_def intro: An_Var)
  qed
next
  fix W c a b A F
  assume W: "AnnCtx W" and sub: "set ((y,map_free_sort s U)#H) \<subseteq> set W"
    and bind: "(c,Co (Eq a b A)) \<in> set ((y,U)#G)"
    and avail_F: "(c |\<in>| D \<and> E |\<subseteq>| F) \<or> ctx_dom ((y,map_free_sort s U)#H) |\<subseteq>| F"
  show "AnnDefEq W F (snd s c) (map_free_tm s a) (map_free_tm s b)"
  proof (cases "(c,Co (Eq a b A)) \<in> set G")
    case True
    show ?thesis
    proof (rule ann_env_co[OF old W _ True])
      show "set H \<subseteq> set W" using sub by auto
      show "(c |\<in>| D \<and> E |\<subseteq>| F) \<or> ctx_dom H |\<subseteq>| F"
        using avail_F by (auto simp: fsubset_iff)
    qed
  next
    case False
    from False bind have y: "c = y" "U = Co (Eq a b A)" by simp_all
    have cF: "c |\<in>| F" using y avail avail_F by (auto simp: fsubset_iff)
    from y sub have "(c, Co (Eq (map_free_tm s a) (map_free_tm s b) (map_free_tm s A))) \<in> set W"
      by auto
    with cF W y avoid show ?thesis by (auto simp: avoid_map_def intro: An_Assn)
  qed
qed

lemma ann_map_under_tm:
  assumes env: "ann_env s G H D E" and H: "AnnCtx H"
    and A: "AnnTyping H (map_free_tm s A) a_Star" and s: "valid_map s K"
    and x: "x |\<notin>| L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
  shows "AnnCtx ([(x,Tm (map_free_tm s A))] @ H)"
    "ann_env s ([(x,Tm A)] @ G) ([(x,Tm (map_free_tm s A))] @ H) D E"
    "avoid_map s x" "x |\<notin>| L"
proof -
  show "AnnCtx ([(x,Tm (map_free_tm s A))] @ H)"
    using H A x by (auto intro!: ann_ctx_tm)
  show avoid_x: "avoid_map s x" using s x by (simp add: valid_map_def)
  show "x |\<notin>| L" using x by simp
  show "ann_env s ([(x,Tm A)] @ G) ([(x,Tm (map_free_tm s A))] @ H) D E"
    using ann_env_extend[OF env avoid_x, where U="Tm A"] x by simp
qed

lemma ann_ctx_co:
  "AnnCtx G \<Longrightarrow> AnnPropWff G p \<Longrightarrow> x \<notin> set (map fst G) \<Longrightarrow>
    AnnCtx ((x, Co p) # G)"
  using An_ConsCo by force

lemma ann_map_under_co:
  assumes env: "ann_env s G H D E" and H: "AnnCtx H"
    and p: "AnnPropWff H (map_free_constraint s p)" and s: "valid_map s K"
    and x: "x |\<notin>| L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
  shows "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)"
    "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
    "avoid_map s x" "x |\<notin>| L"
proof -
  show "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)"
    using H p x by (auto intro!: ann_ctx_co)
  show avoid_x: "avoid_map s x" using s x by (simp add: valid_map_def)
  show "x |\<notin>| L" using x by simp
  show "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
    using ann_env_extend[OF env avoid_x, where U="Co p"] x by simp
qed

lemma ann_env_varI:
  "ann_env s G H D E \<Longrightarrow> AnnCtx H \<Longrightarrow> (x,Tm A) \<in> set G \<Longrightarrow>
   AnnTyping H (fst s x) (map_free_tm s A)"
  by (rule ann_env_tm) auto

lemma ann_env_coI:
  "ann_env s G H D E \<Longrightarrow> AnnCtx H \<Longrightarrow> (c,Co (Eq a b A)) \<in> set G \<Longrightarrow>
    c |\<in>| D \<Longrightarrow> AnnDefEq H E (snd s c) (map_free_tm s a) (map_free_tm s b)"
  by (rule ann_env_co) auto

inductive_simps
  typing_pi: "AnnTyping G (a_Pi r A B) T" and
  typing_abs: "AnnTyping G (a_Abs r A b) T" and
  typing_cpi: "AnnTyping G (a_CPi p B) T" and
  typing_cabs: "AnnTyping G (a_CAbs p b) T"

lemma ann_map_prop:
  "AnnPropWff G p \<Longrightarrow>
    \<forall>H D E. AnnCtx H \<longrightarrow> ann_env s G H D E \<longrightarrow> AnnPropWff H (map_free_constraint s p)"
  and ann_map_typing:
  "AnnTyping G a A \<Longrightarrow>
    \<forall>H D E. AnnCtx H \<longrightarrow> ann_env s G H D E \<longrightarrow>
      AnnTyping H (map_free_tm s a) (map_free_tm s A)"
  and ann_map_iso:
  "AnnIso G D g p q \<Longrightarrow>
    \<forall>H E. AnnCtx H \<longrightarrow> ann_env s G H D E \<longrightarrow>
      AnnIso H E (map_free_co s g) (map_free_constraint s p) (map_free_constraint s q)"
  and ann_map_eq:
  "AnnDefEq G D g a b \<Longrightarrow>
    \<forall>H E. AnnCtx H \<longrightarrow> ann_env s G H D E \<longrightarrow>
      AnnDefEq H E (map_free_co s g) (map_free_tm s a) (map_free_tm s b)"
  and ann_map_ctx: "AnnCtx G \<Longrightarrow> True"
  and ann_map_sig: "AnnSig SigCtx \<Longrightarrow> True"
  if s: "valid_map s K"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Wff
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Wff )
next
  case An_Star
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Star )
next
  case An_Var
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Var ann_env_varI)
next
  case (An_Pi L A G B r)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H D E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnTyping H (map_free_tm s A) a_Star" using An_Pi H env
      by fastforce
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (open_tm_wrt_tm (map_free_tm s B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Tm (map_free_tm s A))] @ H)" and env': "ann_env s ([(x,Tm A)] @ G) ([(x,Tm (map_free_tm s A))] @ H) D E"
        using ann_map_under_tm[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_tm[OF env H dom s x] by blast+
      have "AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (map_free_tm s (open_tm_wrt_tm B (a_Var_f x))) (map_free_tm s a_Star)"
        using An_Pi con env' fr by blast
      then show "AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (open_tm_wrt_tm (map_free_tm s B) (a_Var_f x)) a_Star" using C av by (simp add: avoid_map_def)
    qed
    show "AnnTyping H (map_free_tm s (a_Pi r A B)) (map_free_tm s a_Star)"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Pi[OF bod dom] by simp
  qed
next
  case (An_Abs G A L a B r)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H D E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnTyping H (map_free_tm s A) a_Star" using An_Abs H env
      by fastforce
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Tm (map_free_tm s A))] @ H)" and env': "ann_env s ([(x,Tm A)] @ G) ([(x,Tm (map_free_tm s A))] @ H) D E"
        using ann_map_under_tm[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_tm[OF env H dom s x] by blast+
      have "AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (map_free_tm s (open_tm_wrt_tm a (a_Var_f x))) (map_free_tm s (open_tm_wrt_tm B (a_Var_f x)))"
        using An_Abs con env' fr by blast
      then show "AnnTyping ([(x,Tm (map_free_tm s A))] @ H) (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B) (a_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    have rho: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
        using An_Abs fr by blast
      from map_free_rho[OF av this] show "RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s a) (a_Var_f x)))"
        using C av by (simp del: erase_map_free_tm add: avoid_map_def)
    qed
    show "AnnTyping H (map_free_tm s (a_Abs r A a)) (map_free_tm s (a_Pi r A B))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Abs[OF dom bod rho] by simp
  qed
next
  case An_App
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_App )
next
  case An_Conv
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Conv )
next
  case (An_CPi G p L B)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H D E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnPropWff H (map_free_constraint s p)" using An_CPi H env
      by fastforce
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (open_tm_wrt_co (map_free_tm s B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)" and env': "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
        using ann_map_under_co[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_co[OF env H dom s x] by blast+
      have "AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (map_free_tm s (open_tm_wrt_co B (g_Var_f x))) (map_free_tm s a_Star)"
        using An_CPi con env' fr by blast
      then show "AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (open_tm_wrt_co (map_free_tm s B) (g_Var_f x)) a_Star" using C av by (simp add: avoid_map_def)
    qed
    show "AnnTyping H (map_free_tm s (a_CPi p B)) (map_free_tm s a_Star)"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPi[OF dom bod] by simp
  qed
next
  case (An_CAbs G p L a B)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H D E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnPropWff H (map_free_constraint s p)" using An_CAbs H env
      by fastforce
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (open_tm_wrt_co (map_free_tm s a) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)" and env': "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
        using ann_map_under_co[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_co[OF env H dom s x] by blast+
      have "AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (map_free_tm s (open_tm_wrt_co a (g_Var_f x))) (map_free_tm s (open_tm_wrt_co B (g_Var_f x)))"
        using An_CAbs con env' fr by blast
      then show "AnnTyping ([(x,Co (map_free_constraint s p))] @ H) (open_tm_wrt_co (map_free_tm s a) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B) (g_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    show "AnnTyping H (map_free_tm s (a_CAbs p a)) (map_free_tm s (a_CPi p B))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbs[OF dom bod] by simp
  qed
next
  case An_CApp
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CApp )
next
  case An_Fam
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def an_toplevel_def FixTy_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Fam )
next
  case An_PropCong
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PropCong )
next
  case An_CPiFst
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiFst )
next
  case An_IsoSym
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSym )
next
  case An_IsoConv
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoConv )
next
  case An_Assn
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Assn ann_env_coI)
next
  case An_Refl
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Refl )
next
  case An_EraseEq
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_EraseEq )
next
  case An_Sym
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Sym )
next
  case An_Trans
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Trans )
next
  case (An_Beta G a B b C D)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "AnnCtx H" and env: "ann_env s G H D E"
    have l: "AnnTyping H (map_free_tm s a) (map_free_tm s B)"
      using An_Beta H env by blast
    have r: "AnnTyping H (map_free_tm s b) (map_free_tm s C)"
      using An_Beta H env by blast
    have t: "erase_tm (map_free_tm s B) = erase_tm (map_free_tm s C)"
      using An_Beta by simp
    have beta: "Beta (erase_tm (map_free_tm s a)) (erase_tm (map_free_tm s b))"
      using An_Beta map_free_erase_Beta[OF _ s] by blast
    from AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Beta[OF l r t beta, where D=E]
    show "AnnDefEq H E (map_free_co s (g_Beta a b)) (map_free_tm s a) (map_free_tm s b)" by simp
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 r)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnTyping H (map_free_tm s A1) a_Star" using An_PiCong H env
      by (fastforce simp: typing_pi intro: ann_env_full)
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (open_co_wrt_tm (map_free_co s g2) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B1) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Tm (map_free_tm s A1))] @ H)" and env': "ann_env s ([(x,Tm A1)] @ G) ([(x,Tm (map_free_tm s A1))] @ H) D E"
        using ann_map_under_tm[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_tm[OF env H dom s x] by blast+
      have "AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (map_free_co s (open_co_wrt_tm g2 (a_Var_f x))) (map_free_tm s (open_tm_wrt_tm B1 (a_Var_f x))) (map_free_tm s (open_tm_wrt_tm B2 (a_Var_f x)))"
        using An_PiCong con env' fr by blast
      then show "AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (open_co_wrt_tm (map_free_co s g2) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B1) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s B2) (a_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    have same: "\<forall>x. x |\<notin>| ?L \<longrightarrow> (open_tm_wrt_tm (map_free_tm s B3) (a_Var_f x)) = (open_tm_wrt_tm (map_free_tm s B2) (a_Conv (a_Var_f x) (g_Sym (map_free_co s g1))))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "(open_tm_wrt_tm B3 (a_Var_f x)) = (open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1)))" using An_PiCong fr by blast
      from arg_cong[OF this, of "map_free_tm s"] show "(open_tm_wrt_tm (map_free_tm s B3) (a_Var_f x)) = (open_tm_wrt_tm (map_free_tm s B2) (a_Conv (a_Var_f x) (g_Sym (map_free_co s g1))))"
        using C av by (simp add: avoid_map_def)
    qed
    have e: "AnnDefEq H E (map_free_co s g1) (map_free_tm s A1) (map_free_tm s A2)" using An_PiCong env H by fastforce
    have t1: "AnnTyping H (a_Pi r (map_free_tm s A1) (map_free_tm s B1)) a_Star" using An_PiCong env H by fastforce
    have t2: "AnnTyping H (a_Pi r (map_free_tm s A1) (map_free_tm s B2)) a_Star" using An_PiCong env H by fastforce
    have t3: "AnnTyping H (a_Pi r (map_free_tm s A2) (map_free_tm s B3)) a_Star" using An_PiCong env H by fastforce
    show "AnnDefEq H E (map_free_co s (g_PiCong r g1 g2)) (map_free_tm s (a_Pi r A1 B1)) (map_free_tm s (a_Pi r A2 B3))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiCong[OF e bod same t1 t2 t3] by simp
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 r B)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnTyping H (map_free_tm s A1) a_Star" using An_AbsCong H env
      by fastforce
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (open_co_wrt_tm (map_free_co s g2) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s b1) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s b2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Tm (map_free_tm s A1))] @ H)" and env': "ann_env s ([(x,Tm A1)] @ G) ([(x,Tm (map_free_tm s A1))] @ H) D E"
        using ann_map_under_tm[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_tm[OF env H dom s x] by blast+
      have "AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (map_free_co s (open_co_wrt_tm g2 (a_Var_f x))) (map_free_tm s (open_tm_wrt_tm b1 (a_Var_f x))) (map_free_tm s (open_tm_wrt_tm b2 (a_Var_f x)))"
        using An_AbsCong con env' fr by blast
      then show "AnnDefEq ([(x,Tm (map_free_tm s A1))] @ H) E (open_co_wrt_tm (map_free_co s g2) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s b1) (a_Var_f x)) (open_tm_wrt_tm (map_free_tm s b2) (a_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    have same: "\<forall>x. x |\<notin>| ?L \<longrightarrow> (open_tm_wrt_tm (map_free_tm s b3) (a_Var_f x)) = (open_tm_wrt_tm (map_free_tm s b2) (a_Conv (a_Var_f x) (g_Sym (map_free_co s g1))))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "(open_tm_wrt_tm b3 (a_Var_f x)) = (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))" using An_AbsCong fr by blast
      from arg_cong[OF this, of "map_free_tm s"] show "(open_tm_wrt_tm (map_free_tm s b3) (a_Var_f x)) = (open_tm_wrt_tm (map_free_tm s b2) (a_Conv (a_Var_f x) (g_Sym (map_free_co s g1))))"
        using C av by (simp add: avoid_map_def)
    qed
    have rho1: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s b1) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "RhoCheck r x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
        using An_AbsCong fr by blast
      from map_free_rho[OF av this] show "RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s b1) (a_Var_f x)))"
        using C av by (simp del: erase_map_free_tm add: avoid_map_def)
    qed
    have rho3: "\<forall>x. x |\<notin>| ?L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s b3) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "RhoCheck r x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
        using An_AbsCong fr by blast
      from map_free_rho[OF av this] show "RhoCheck r x (erase_tm (open_tm_wrt_tm (map_free_tm s b3) (a_Var_f x)))"
        using C av by (simp del: erase_map_free_tm add: avoid_map_def)
    qed
    have e: "AnnDefEq H E (map_free_co s g1) (map_free_tm s A1) (map_free_tm s A2)" using An_AbsCong env H by fastforce
    have A2: "AnnTyping H (map_free_tm s A2) a_Star" using An_AbsCong env H by fastforce
    have t: "AnnTyping H (a_Abs r (map_free_tm s A1) (map_free_tm s b2)) (map_free_tm s B)" using An_AbsCong env H by fastforce
    show "AnnDefEq H E (map_free_co s (g_AbsCong r g1 g2)) (map_free_tm s (a_Abs r A1 b1)) (map_free_tm s (a_Abs r A2 b3))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AbsCong[OF e bod same dom A2 rho1 rho3 t] by simp
  qed
next
  case An_AppCong
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_AppCong )
next
  case An_PiFst
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiFst )
next
  case An_PiSnd
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_PiSnd )
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnPropWff H (map_free_constraint s p)" using An_CPiCong H env
      by (fastforce simp: typing_cpi intro: ann_env_full)
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (open_co_wrt_co (map_free_co s g3) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B1) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)" and env': "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
        using ann_map_under_co[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_co[OF env H dom s x] by blast+
      have "AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (map_free_co s (open_co_wrt_co g3 (g_Var_f x))) (map_free_tm s (open_tm_wrt_co B1 (g_Var_f x))) (map_free_tm s (open_tm_wrt_co B2 (g_Var_f x)))"
        using An_CPiCong con env' fr by blast
      then show "AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (open_co_wrt_co (map_free_co s g3) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B1) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s B2) (g_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    have same: "\<forall>x. x |\<notin>| ?L \<longrightarrow> (open_tm_wrt_co (map_free_tm s B3) (g_Var_f x)) = (open_tm_wrt_co (map_free_tm s B2) (g_Cast (g_Var_f x) (g_Sym (map_free_co s g1))))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "(open_tm_wrt_co B3 (g_Var_f x)) = (open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1)))" using An_CPiCong fr by blast
      from arg_cong[OF this, of "map_free_tm s"] show "(open_tm_wrt_co (map_free_tm s B3) (g_Var_f x)) = (open_tm_wrt_co (map_free_tm s B2) (g_Cast (g_Var_f x) (g_Sym (map_free_co s g1))))"
        using C av by (simp add: avoid_map_def)
    qed
    have e: "AnnIso H E (map_free_co s g1) (map_free_constraint s p) (map_free_constraint s q)" using An_CPiCong env H by fastforce
    have t1: "AnnTyping H (a_CPi (map_free_constraint s p) (map_free_tm s B1)) a_Star" using An_CPiCong env H by fastforce
    have t2: "AnnTyping H (a_CPi (map_free_constraint s q) (map_free_tm s B3)) a_Star" using An_CPiCong env H by fastforce
    have t3: "AnnTyping H (a_CPi (map_free_constraint s p) (map_free_tm s B2)) a_Star" using An_CPiCong env H by fastforce
    show "AnnDefEq H E (map_free_co s (g_CPiCong g1 g3)) (map_free_tm s (a_CPi p B1)) (map_free_tm s (a_CPi q B3))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiCong[OF e bod same t1 t2 t3] by simp
  qed
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)

  have C: "closed_map s" using s by (simp add: valid_map_def)
  show ?case
  proof (intro allI impI)
    fix H E
    assume H: "AnnCtx H" and env: "ann_env s G H D E"
    let ?L = "L |\<union>| K |\<union>| D |\<union>| ctx_dom H"
    have dom: "AnnPropWff H (map_free_constraint s p)" using An_CAbsCong H env
      by (fastforce simp: typing_cabs intro: ann_env_full)
    have bod: "\<forall>x. x |\<notin>| ?L \<longrightarrow> AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (open_co_wrt_co (map_free_co s g3) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s a1) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s a2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      have con: "AnnCtx ([(x,Co (map_free_constraint s p))] @ H)" and env': "ann_env s ([(x,Co p)] @ G) ([(x,Co (map_free_constraint s p))] @ H) D E"
        using ann_map_under_co[OF env H dom s x] by (blast | simp)+
      have fr: "x |\<notin>| L" and av: "avoid_map s x" using ann_map_under_co[OF env H dom s x] by blast+
      have "AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (map_free_co s (open_co_wrt_co g3 (g_Var_f x))) (map_free_tm s (open_tm_wrt_co a1 (g_Var_f x))) (map_free_tm s (open_tm_wrt_co a2 (g_Var_f x)))"
        using An_CAbsCong con env' fr by blast
      then show "AnnDefEq ([(x,Co (map_free_constraint s p))] @ H) E (open_co_wrt_co (map_free_co s g3) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s a1) (g_Var_f x)) (open_tm_wrt_co (map_free_tm s a2) (g_Var_f x))" using C av by (simp add: avoid_map_def)
    qed
    have same: "\<forall>x. x |\<notin>| ?L \<longrightarrow> (open_tm_wrt_co (map_free_tm s a3) (g_Var_f x)) = (open_tm_wrt_co (map_free_tm s a2) (g_Cast (g_Var_f x) (g_Sym (map_free_co s g1))))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| ?L"
      then have fr: "x |\<notin>| L" and av: "avoid_map s x"
        using s by (auto simp: valid_map_def)
      have "(open_tm_wrt_co a3 (g_Var_f x)) = (open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1)))" using An_CAbsCong fr by blast
      from arg_cong[OF this, of "map_free_tm s"] show "(open_tm_wrt_co (map_free_tm s a3) (g_Var_f x)) = (open_tm_wrt_co (map_free_tm s a2) (g_Cast (g_Var_f x) (g_Sym (map_free_co s g1))))"
        using C av by (simp add: avoid_map_def)
    qed
    have e: "AnnIso H E (map_free_co s g1) (map_free_constraint s p) (map_free_constraint s q)" using An_CAbsCong env H ann_env_full[OF env] by fastforce
    have t1: "AnnTyping H (a_CAbs (map_free_constraint s p) (map_free_tm s a1)) (a_CPi (map_free_constraint s p) (map_free_tm s B1))" using An_CAbsCong env H ann_env_full[OF env] by fastforce
    have t2: "AnnTyping H (a_CAbs (map_free_constraint s p) (map_free_tm s a2)) (map_free_tm s B)" using An_CAbsCong env H ann_env_full[OF env] by fastforce
    have t3: "AnnTyping H (a_CAbs (map_free_constraint s q) (map_free_tm s a3)) (a_CPi (map_free_constraint s q) (map_free_tm s B2))" using An_CAbsCong env H ann_env_full[OF env] by fastforce
    have e4: "AnnDefEq H (ctx_dom H) (map_free_co s g4) (a_CPi (map_free_constraint s p) (map_free_tm s B1)) (a_CPi (map_free_constraint s q) (map_free_tm s B2))" using An_CAbsCong env H ann_env_full[OF env] by fastforce
    show "AnnDefEq H E (map_free_co s (g_CAbsCong g1 g3 g4)) (map_free_tm s (a_CAbs p a1)) (map_free_tm s (a_CAbs q a3))"
      using AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbsCong[OF e bod same t1 t2 t3 e4] by simp
  qed
next
  case An_CAppCong
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAppCong )
next
  case An_CPiSnd
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPiSnd )
next
  case An_Cast
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Cast )
next
  case An_IsoSnd
  then show ?case using s 
    apply (intro allI impI)
    apply (frule ann_env_full)
    by (fastforce simp: valid_map_def
      intro: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_IsoSnd )
next
  case An_Empty
  show ?case by simp
next
  case An_ConsTm
  show ?case by simp
next
  case An_ConsCo
  show ?case by simp
qed simp

lemma ann_context_of_prop:
  "AnnPropWff G p \<Longrightarrow> AnnCtx G"
  and ann_context_of_typing: "AnnTyping G a A \<Longrightarrow> AnnCtx G"
  and ann_context_of_iso: "AnnIso G D g p q \<Longrightarrow> AnnCtx G"
  and ann_context_of_eq: "AnnDefEq G D g a b \<Longrightarrow> AnnCtx G"
  and ann_context_of_ctx: "AnnCtx G \<Longrightarrow> True"
  and ann_context_of_sig: "AnnSig S \<Longrightarrow> True"
  by (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts) auto

lemma identity_env:
  "set G \<subseteq> set H \<Longrightarrow> D |\<subseteq>| E \<Longrightarrow>
   ann_env (a_Var_f, g_Var_f) G H D E"
  unfolding ann_env_def
  by (metis An_Var An_Assn binds_in_ctx_dom subsetD fsubsetD fst_conv snd_conv
      map_free_identity_tm)

lemma valid_identity:
  "valid_map (a_Var_f, g_Var_f) {||}"
  by (auto simp: valid_map_def closed_map_def avoid_map_def)

lemma ann_weaken_typing:
  assumes T: "AnnTyping G a A" and H: "AnnCtx H" and S: "set G \<subseteq> set H"
  shows "AnnTyping H a A"
  using ann_map_typing[OF valid_identity T, rule_format, OF H identity_env[OF S, where D="{||}" and E="{||}"]]
  by simp

lemma ann_weaken_eq:
  assumes Q: "AnnDefEq G D g a b" and H: "AnnCtx H" and S: "set G \<subseteq> set H" and D: "D |\<subseteq>| E"
  shows "AnnDefEq H E g a b"
  using ann_map_eq[OF valid_identity Q, rule_format, OF H identity_env[OF S D]] by simp

fun ctx_names where
  "ctx_names [] = {||}"
| "ctx_names ((x,Tm a)#G) = finsert x (fv_tm_tm_tm a |\<union>| free_co_tm a |\<union>| ctx_names G)"
| "ctx_names ((x,Co p)#G) = finsert x (fv_tm_tm_constraint p |\<union>| free_co_constraint p |\<union>| ctx_names G)"

lemma fresh_ctx_names_tm:
  "(y,Tm A) \<in> set G \<Longrightarrow> x |\<notin>| ctx_names G \<Longrightarrow>
    x \<noteq> y \<and> x |\<notin>| fv_tm_tm_tm A \<and> x |\<notin>| free_co_tm A"
  by (induction G rule: ctx_names.induct) auto

lemma fresh_ctx_names_co:
  "(y,Co p) \<in> set G \<Longrightarrow> x |\<notin>| ctx_names G \<Longrightarrow>
    x \<noteq> y \<and> x |\<notin>| fv_tm_tm_constraint p \<and> x |\<notin>| free_co_constraint p"
  by (induction G rule: ctx_names.induct) auto

lemma ann_open_tm:
  assumes u: "AnnTyping G u A" and body:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "AnnTyping G (open_tm_wrt_tm b u) (open_tm_wrt_tm B u)"
proof -
  let ?S = "L |\<union>| ctx_names G |\<union>| fv_tm_tm_tm A |\<union>| fv_tm_tm_tm b |\<union>| fv_tm_tm_tm B"
  obtain x where fresh: "x |\<notin>| ?S" using fresh_name by blast
  let ?s = "((\<lambda>y. if y = x then u else a_Var_f y), g_Var_f)"
  have V: "valid_map ?s (finsert x (fv_tm_tm_tm (erase_tm u)))"
    using scope_ann_typing[OF u] by (auto simp: valid_map_def closed_map_def avoid_map_def)
  have G: "AnnCtx G" by (rule ann_context_of_typing[OF u])
  have dom: "map_free_tm ?s A = A" using fresh by (auto intro: map_free_tm_fresh_tm)
  have Env: "ann_env ?s ((x,Tm A)#G) G (ctx_dom G) (ctx_dom G)"
  proof (unfold ann_env_def, intro allI impI conjI)
    fix W y T
    assume W: "AnnCtx W" "set G \<subseteq> set W"
      and mem: "(y,Tm T) \<in> set ((x,Tm A)#G)"
    show "AnnTyping W (fst ?s y) (map_free_tm ?s T)"
    proof (cases "(y,Tm T) \<in> set G")
      case True
      have "x \<noteq> y" "map_free_tm ?s T = T"
        using fresh_ctx_names_tm[OF True] fresh by (auto intro: map_free_tm_fresh_tm)
      with W True show ?thesis by (auto intro: An_Var)
    next
      case False
      then have "y = x" "T = A" using mem by simp_all
      with ann_weaken_typing[OF u W] dom show ?thesis by simp
    qed
  next
    fix W c a1 b1 P F
    assume W: "AnnCtx W" "set G \<subseteq> set W"
      and mem: "(c,Co (Eq a1 b1 P)) \<in> set ((x,Tm A)#G)"
      and avail: "(c |\<in>| ctx_dom G \<and> ctx_dom G |\<subseteq>| F) \<or> ctx_dom G |\<subseteq>| F"
    have m: "(c,Co (Eq a1 b1 P)) \<in> set G" using mem by simp
    have "map_free_tm ?s a1 = a1" "map_free_tm ?s b1 = b1"
      using fresh_ctx_names_co[OF m] fresh by (auto intro: map_free_tm_fresh_tm)
    note unmap = this
    have "c |\<in>| F" using binds_in_ctx_dom[OF m] avail by (blast intro: fsubsetD)
    moreover have "(c,Co (Eq a1 b1 P)) \<in> set W" using m W by blast
    ultimately show "AnnDefEq W F (snd ?s c) (map_free_tm ?s a1) (map_free_tm ?s b1)"
      using An_Assn[OF W(1)] unmap by simp
  qed
  have opened: "AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    using body fresh by auto
  from ann_map_typing[OF V opened, rule_format, OF G Env]
  have "AnnTyping G (map_free_tm ?s (open_tm_wrt_tm b (a_Var_f x)))
       (map_free_tm ?s (open_tm_wrt_tm B (a_Var_f x)))" by auto
  then show ?thesis using fresh by (simp add: map_free_open_as_tm_tm)
qed

lemma ann_open_co:
  assumes g: "AnnDefEq G (ctx_dom G) g u v" and body:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Co (Eq u v A))] @ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "AnnTyping G (open_tm_wrt_co b g) (open_tm_wrt_co B g)"
proof -
  let ?S = "L |\<union>| ctx_names G |\<union>| free_co_tm u |\<union>| free_co_tm v
       |\<union>| free_co_tm b |\<union>| free_co_tm B"
  obtain x where fresh: "x |\<notin>| ?S" using fresh_name by blast
  let ?s = "(a_Var_f,(\<lambda>y. if y = x then g else g_Var_f y))"
  have V: "valid_map ?s {|x|}" using scope_ann_eq[OF g]
    by (auto simp: valid_map_def closed_map_def avoid_map_def)
  have G: "AnnCtx G" by (rule ann_context_of_eq[OF g])
  let ?G = "(x,Co (Eq u v A)) # G"
  have Env: "ann_env ?s ?G G (ctx_dom ?G) (ctx_dom G)"
  proof (unfold ann_env_def, intro allI impI conjI)
    fix W y T
    assume W: "AnnCtx W" "set G \<subseteq> set W" and "(y,Tm T) \<in> set ?G"
    then have m: "(y,Tm T) \<in> set G" by simp
    have "map_free_tm ?s T = T"
      using fresh_ctx_names_tm[OF m] fresh by (auto intro: map_free_co_fresh_tm)
    with W m show "AnnTyping W (fst ?s y) (map_free_tm ?s T)" by (auto intro: An_Var)
  next
    fix W c a b T F
    assume W: "AnnCtx W" "set G \<subseteq> set W"
      and mem: "(c,Co (Eq a b T)) \<in> set ?G"
      and avail: "(c |\<in>| ctx_dom ?G \<and> ctx_dom G |\<subseteq>| F) \<or> ctx_dom G |\<subseteq>| F"
    have D: "ctx_dom G |\<subseteq>| F" using avail by blast
    show "AnnDefEq W F (snd ?s c) (map_free_tm ?s a) (map_free_tm ?s b)"
    proof (cases "(c,Co (Eq a b T)) \<in> set G")
      case True
      have "c \<noteq> x" "map_free_tm ?s a = a" "map_free_tm ?s b = b"
        using fresh_ctx_names_co[OF True] fresh by (auto intro: map_free_co_fresh_tm)
      note unmap = this
      have "c |\<in>| F" using binds_in_ctx_dom[OF True] D by (blast intro: fsubsetD)
      moreover have "(c,Co (Eq a b T)) \<in> set W" using True W by blast
      ultimately show ?thesis using An_Assn[OF W(1)] unmap by simp
    next
      case False
      then have "c = x" "a = u" "b = v" using mem by simp_all
      moreover have "map_free_tm ?s u = u" "map_free_tm ?s v = v"
        using fresh by (auto intro: map_free_co_fresh_tm)
      ultimately show ?thesis using ann_weaken_eq[OF g W D] by simp
    qed
  qed
  have opened: "AnnTyping ?G (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    using body fresh by auto
  from ann_map_typing[OF V opened, rule_format, OF G Env]
  have "AnnTyping G (map_free_tm ?s (open_tm_wrt_co b (g_Var_f x)))
       (map_free_tm ?s (open_tm_wrt_co B (g_Var_f x)))" by auto
  then show ?thesis using fresh by (simp add: map_free_open_as_co_tm)
qed

inductive_simps ann_ctx_cons:
  "AnnCtx ((x,Tm A)#G)"
  "AnnCtx ((x,Co p)#G)"

lemma ann_ctx_binding_type:
  "AnnCtx G \<Longrightarrow> (x,Tm A) \<in> set G \<Longrightarrow> AnnTyping G A a_Star"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons binding G)
  obtain y S where binding: "binding = (y,S)" by (cases binding) auto
  show ?case
  proof (cases S)
    case (Tm B)
    from Cons binding Tm have G: "AnnCtx G" and U: "AnnTyping G B a_Star"
      by (auto simp: ann_ctx_cons)
    have "AnnTyping G A a_Star"
    proof (cases "(x,Tm A) \<in> set G")
      case True show ?thesis by (rule Cons.IH[OF G True])
    next
      case False
      then show ?thesis using Cons.prems(2) binding Tm U by auto
    qed
    then show ?thesis by (rule ann_weaken_typing[OF _ Cons.prems(1)]) auto
  next
    case (Co p)
    from Cons binding Co have G: "AnnCtx G" and old: "(x,Tm A) \<in> set G"
      by (auto simp: ann_ctx_cons)
    from Cons.IH[OF G old] show ?thesis by (rule ann_weaken_typing[OF _ Cons.prems(1)]) auto
  qed
qed

lemma ann_typing_regularity:
  "AnnPropWff G p \<Longrightarrow> True"
  and ann_type: "AnnTyping G a A \<Longrightarrow> AnnTyping G A a_Star"
  and "AnnIso G D g p q \<Longrightarrow> True"
  and "AnnDefEq G D g a b \<Longrightarrow> True"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_App G f r A B a)
  from An_App.IH(1) obtain L where bod:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    by (auto simp: typing_pi)
  have arg: "AnnTyping G a A" using An_App by blast
  have "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x))
        (open_tm_wrt_tm a_Star (a_Var_f x))"
    using bod by simp
  from ann_open_tm[OF arg this] show ?case by simp
next
  case (An_CApp G f a b T B g)
  from An_CApp.IH(1) obtain L where bod:
    "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Co (Eq a b T))] @ G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    by (auto simp: typing_cpi)
  have arg: "AnnDefEq G (ctx_dom G) g a b" using An_CApp by blast
  have "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Co (Eq a b T))] @ G) (open_tm_wrt_co B (g_Var_f x))
        (open_tm_wrt_co a_Star (g_Var_f x))"
    using bod by simp
  from ann_open_co[OF arg this] show ?case by simp
next
  case (An_Abs G A L a B r)
  have dom: "AnnTyping G A a_Star" using An_Abs by blast
  have bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using An_Abs by blast
  from AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Pi[OF bod dom]
  show ?case .
next
  case (An_CAbs G p L a B)
  have dom: "AnnPropWff G p" using An_CAbs by blast
  have bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ([(x,Co p)] @ G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using An_CAbs by blast
  from AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPi[OF dom bod]
  show ?case .
next
  case (An_Fam G F a A)
  then have "AnnTyping [] A a_Star" "AnnCtx G" by blast+
  from ann_weaken_typing[OF this] show ?case by simp
qed (auto intro: An_Star ann_ctx_binding_type ann_context_of_typing ann_context_of_prop)


fun close_tm_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" and close_tm_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs" and close_tm_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" and close_tm_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_tm k x a_Star = (a_Star)"
| "close_tm_tm k x (a_Var_b idx) = (if idx < k then a_Var_b idx else a_Var_b (Suc idx))"
| "close_tm_tm k x (a_Var_f y) = (if y = x then a_Var_b k else a_Var_f y)"
| "close_tm_tm k x (a_Abs rho A b) = (a_Abs rho (close_tm_tm k x A) (close_tm_tm (Suc k) x b))"
| "close_tm_tm k x (a_UAbs rho b) = (a_UAbs rho (close_tm_tm (Suc k) x b))"
| "close_tm_tm k x (a_App a rho b) = (a_App (close_tm_tm k x a) rho (close_tm_tm k x b))"
| "close_tm_tm k x (a_Fam F) = (a_Fam F)"
| "close_tm_tm k x (a_Const T) = (a_Const T)"
| "close_tm_tm k x (a_Pi rho A B) = (a_Pi rho (close_tm_tm k x A) (close_tm_tm (Suc k) x B))"
| "close_tm_tm k x (a_Conv a g) = (a_Conv (close_tm_tm k x a) (close_tm_co k x g))"
| "close_tm_tm k x (a_CPi phi B) = (a_CPi (close_tm_constraint k x phi) (close_tm_tm k x B))"
| "close_tm_tm k x (a_CAbs phi b) = (a_CAbs (close_tm_constraint k x phi) (close_tm_tm k x b))"
| "close_tm_tm k x (a_UCAbs b) = (a_UCAbs (close_tm_tm k x b))"
| "close_tm_tm k x (a_CApp a g) = (a_CApp (close_tm_tm k x a) (close_tm_co k x g))"
| "close_tm_tm k x a_Bullet = (a_Bullet)"
| "close_tm_tm k x (a_DataCon K) = (a_DataCon K)"
| "close_tm_tm k x (a_Case a brs5) = (a_Case (close_tm_tm k x a) (close_tm_brs k x brs5))"
| "close_tm_brs k x br_None = (br_None)"
| "close_tm_brs k x (br_One K a brs5) = (br_One K (close_tm_tm k x a) (close_tm_brs k x brs5))"
| "close_tm_co k x g_Triv = (g_Triv)"
| "close_tm_co k x (g_Var_b idx) = (g_Var_b idx)"
| "close_tm_co k x (g_Var_f c) = (g_Var_f c)"
| "close_tm_co k x (g_Beta a b) = (g_Beta (close_tm_tm k x a) (close_tm_tm k x b))"
| "close_tm_co k x (g_Refl a) = (g_Refl (close_tm_tm k x a))"
| "close_tm_co k x (g_Refl2 a b g) = (g_Refl2 (close_tm_tm k x a) (close_tm_tm k x b) (close_tm_co k x g))"
| "close_tm_co k x (g_Sym g) = (g_Sym (close_tm_co k x g))"
| "close_tm_co k x (g_Trans g1 g2) = (g_Trans (close_tm_co k x g1) (close_tm_co k x g2))"
| "close_tm_co k x (g_PiCong rho g1 g2) = (g_PiCong rho (close_tm_co k x g1) (close_tm_co (Suc k) x g2))"
| "close_tm_co k x (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_tm_co k x g1) (close_tm_co (Suc k) x g2))"
| "close_tm_co k x (g_AppCong g1 rho g2) = (g_AppCong (close_tm_co k x g1) rho (close_tm_co k x g2))"
| "close_tm_co k x (g_PiFst g) = (g_PiFst (close_tm_co k x g))"
| "close_tm_co k x (g_CPiFst g) = (g_CPiFst (close_tm_co k x g))"
| "close_tm_co k x (g_IsoSnd g) = (g_IsoSnd (close_tm_co k x g))"
| "close_tm_co k x (g_PiSnd g1 g2) = (g_PiSnd (close_tm_co k x g1) (close_tm_co k x g2))"
| "close_tm_co k x (g_CPiCong g1 g3) = (g_CPiCong (close_tm_co k x g1) (close_tm_co k x g3))"
| "close_tm_co k x (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_tm_co k x g1) (close_tm_co k x g3) (close_tm_co k x g4))"
| "close_tm_co k x (g_CAppCong g g1 g2) = (g_CAppCong (close_tm_co k x g) (close_tm_co k x g1) (close_tm_co k x g2))"
| "close_tm_co k x (g_CPiSnd g g1 g2) = (g_CPiSnd (close_tm_co k x g) (close_tm_co k x g1) (close_tm_co k x g2))"
| "close_tm_co k x (g_Cast g1 g2) = (g_Cast (close_tm_co k x g1) (close_tm_co k x g2))"
| "close_tm_co k x (g_EqCong g1 A g2) = (g_EqCong (close_tm_co k x g1) (close_tm_tm k x A) (close_tm_co k x g2))"
| "close_tm_co k x (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_tm_constraint k x phi1) (close_tm_constraint k x phi2) (close_tm_co k x g))"
| "close_tm_co k x (g_Eta a) = (g_Eta (close_tm_tm k x a))"
| "close_tm_co k x (g_Left g g') = (g_Left (close_tm_co k x g) (close_tm_co k x g'))"
| "close_tm_co k x (g_Right g g') = (g_Right (close_tm_co k x g) (close_tm_co k x g'))"
| "close_tm_constraint k x (Eq a b A) = (Eq (close_tm_tm k x a) (close_tm_tm k x b) (close_tm_tm k x A))"

lemma close_open_tm_tm [simp]:
    "x |\<notin>| fv_tm_tm_tm t \<Longrightarrow> close_tm_tm k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t"
  and close_open_tm_brs [simp]:
    "x |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> close_tm_brs k x (open_brs_wrt_tm_rec k (a_Var_f x) bs) = bs"
  and close_open_tm_co [simp]:
    "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> close_tm_co k x (open_co_wrt_tm_rec k (a_Var_f x) g) = g"
  and close_open_tm_constraint [simp]:
    "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> close_tm_constraint k x (open_constraint_wrt_tm_rec k (a_Var_f x) p) = p"
  by (induction t and bs and g and p arbitrary: k x and k x and k x and k x
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: Suc_diff_1 split: if_splits)

lemmas close_open_tm = close_open_tm_tm close_open_tm_brs close_open_tm_co close_open_tm_constraint

lemma open_close_tm_tm [simp]:
    "open_tm_wrt_tm_rec k (a_Var_f y) (close_tm_tm k x t) = map_free_tm ((\<lambda>z. if z = x then a_Var_f y else a_Var_f z), g_Var_f) t"
  and open_close_tm_brs [simp]:
    "open_brs_wrt_tm_rec k (a_Var_f y) (close_tm_brs k x bs) = map_free_brs ((\<lambda>z. if z = x then a_Var_f y else a_Var_f z), g_Var_f) bs"
  and open_close_tm_co [simp]:
    "open_co_wrt_tm_rec k (a_Var_f y) (close_tm_co k x g) = map_free_co ((\<lambda>z. if z = x then a_Var_f y else a_Var_f z), g_Var_f) g"
  and open_close_tm_constraint [simp]:
    "open_constraint_wrt_tm_rec k (a_Var_f y) (close_tm_constraint k x p) = map_free_constraint ((\<lambda>z. if z = x then a_Var_f y else a_Var_f z), g_Var_f) p"
  by (induction t and bs and g and p arbitrary: k x y and k x y and k x y and k x y
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto split: if_splits)

lemmas open_close_tm = open_close_tm_tm open_close_tm_brs open_close_tm_co open_close_tm_constraint

lemma cofinite_open_tm_inject:
  assumes same: "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)"
  shows "a = b"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b"
    using fresh_name by blast
  then have "open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x)" using same by simp
  from arg_cong[OF this, of "close_tm_tm 0 x"] show ?thesis using x by simp
qed

fun close_co_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" and close_co_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs" and close_co_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co" and close_co_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_co_tm k x a_Star = (a_Star)"
| "close_co_tm k x (a_Var_b idx) = (a_Var_b idx)"
| "close_co_tm k x (a_Var_f y) = (a_Var_f y)"
| "close_co_tm k x (a_Abs rho A b) = (a_Abs rho (close_co_tm k x A) (close_co_tm k x b))"
| "close_co_tm k x (a_UAbs rho b) = (a_UAbs rho (close_co_tm k x b))"
| "close_co_tm k x (a_App a rho b) = (a_App (close_co_tm k x a) rho (close_co_tm k x b))"
| "close_co_tm k x (a_Fam F) = (a_Fam F)"
| "close_co_tm k x (a_Const T) = (a_Const T)"
| "close_co_tm k x (a_Pi rho A B) = (a_Pi rho (close_co_tm k x A) (close_co_tm k x B))"
| "close_co_tm k x (a_Conv a g) = (a_Conv (close_co_tm k x a) (close_co_co k x g))"
| "close_co_tm k x (a_CPi phi B) = (a_CPi (close_co_constraint k x phi) (close_co_tm (Suc k) x B))"
| "close_co_tm k x (a_CAbs phi b) = (a_CAbs (close_co_constraint k x phi) (close_co_tm (Suc k) x b))"
| "close_co_tm k x (a_UCAbs b) = (a_UCAbs (close_co_tm (Suc k) x b))"
| "close_co_tm k x (a_CApp a g) = (a_CApp (close_co_tm k x a) (close_co_co k x g))"
| "close_co_tm k x a_Bullet = (a_Bullet)"
| "close_co_tm k x (a_DataCon K) = (a_DataCon K)"
| "close_co_tm k x (a_Case a brs5) = (a_Case (close_co_tm k x a) (close_co_brs k x brs5))"
| "close_co_brs k x br_None = (br_None)"
| "close_co_brs k x (br_One K a brs5) = (br_One K (close_co_tm k x a) (close_co_brs k x brs5))"
| "close_co_co k x g_Triv = (g_Triv)"
| "close_co_co k x (g_Var_b idx) = (if idx < k then g_Var_b idx else g_Var_b (Suc idx))"
| "close_co_co k x (g_Var_f c) = (if c = x then g_Var_b k else g_Var_f c)"
| "close_co_co k x (g_Beta a b) = (g_Beta (close_co_tm k x a) (close_co_tm k x b))"
| "close_co_co k x (g_Refl a) = (g_Refl (close_co_tm k x a))"
| "close_co_co k x (g_Refl2 a b g) = (g_Refl2 (close_co_tm k x a) (close_co_tm k x b) (close_co_co k x g))"
| "close_co_co k x (g_Sym g) = (g_Sym (close_co_co k x g))"
| "close_co_co k x (g_Trans g1 g2) = (g_Trans (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_PiCong rho g1 g2) = (g_PiCong rho (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_AbsCong rho g1 g2) = (g_AbsCong rho (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_AppCong g1 rho g2) = (g_AppCong (close_co_co k x g1) rho (close_co_co k x g2))"
| "close_co_co k x (g_PiFst g) = (g_PiFst (close_co_co k x g))"
| "close_co_co k x (g_CPiFst g) = (g_CPiFst (close_co_co k x g))"
| "close_co_co k x (g_IsoSnd g) = (g_IsoSnd (close_co_co k x g))"
| "close_co_co k x (g_PiSnd g1 g2) = (g_PiSnd (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_CPiCong g1 g3) = (g_CPiCong (close_co_co k x g1) (close_co_co (Suc k) x g3))"
| "close_co_co k x (g_CAbsCong g1 g3 g4) = (g_CAbsCong (close_co_co k x g1) (close_co_co (Suc k) x g3) (close_co_co k x g4))"
| "close_co_co k x (g_CAppCong g g1 g2) = (g_CAppCong (close_co_co k x g) (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_CPiSnd g g1 g2) = (g_CPiSnd (close_co_co k x g) (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_Cast g1 g2) = (g_Cast (close_co_co k x g1) (close_co_co k x g2))"
| "close_co_co k x (g_EqCong g1 A g2) = (g_EqCong (close_co_co k x g1) (close_co_tm k x A) (close_co_co k x g2))"
| "close_co_co k x (g_IsoConv phi1 phi2 g) = (g_IsoConv (close_co_constraint k x phi1) (close_co_constraint k x phi2) (close_co_co k x g))"
| "close_co_co k x (g_Eta a) = (g_Eta (close_co_tm k x a))"
| "close_co_co k x (g_Left g g') = (g_Left (close_co_co k x g) (close_co_co k x g'))"
| "close_co_co k x (g_Right g g') = (g_Right (close_co_co k x g) (close_co_co k x g'))"
| "close_co_constraint k x (Eq a b A) = (Eq (close_co_tm k x a) (close_co_tm k x b) (close_co_tm k x A))"

lemma close_open_co_tm [simp]:
    "x |\<notin>| free_co_tm t \<Longrightarrow> close_co_tm k x (open_tm_wrt_co_rec k (g_Var_f x) t) = t"
  and close_open_co_brs [simp]:
    "x |\<notin>| free_co_brs bs \<Longrightarrow> close_co_brs k x (open_brs_wrt_co_rec k (g_Var_f x) bs) = bs"
  and close_open_co_co [simp]:
    "x |\<notin>| free_co_co g \<Longrightarrow> close_co_co k x (open_co_wrt_co_rec k (g_Var_f x) g) = g"
  and close_open_co_constraint [simp]:
    "x |\<notin>| free_co_constraint p \<Longrightarrow> close_co_constraint k x (open_constraint_wrt_co_rec k (g_Var_f x) p) = p"
  by (induction t and bs and g and p arbitrary: k x and k x and k x and k x
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto simp: Suc_diff_1 split: if_splits)

lemmas close_open_co = close_open_co_tm close_open_co_brs close_open_co_co close_open_co_constraint

lemma open_close_co_tm [simp]:
    "open_tm_wrt_co_rec k (g_Var_f y) (close_co_tm k x t) = map_free_tm (a_Var_f, (\<lambda>z. if z = x then g_Var_f y else g_Var_f z)) t"
  and open_close_co_brs [simp]:
    "open_brs_wrt_co_rec k (g_Var_f y) (close_co_brs k x bs) = map_free_brs (a_Var_f, (\<lambda>z. if z = x then g_Var_f y else g_Var_f z)) bs"
  and open_close_co_co [simp]:
    "open_co_wrt_co_rec k (g_Var_f y) (close_co_co k x g) = map_free_co (a_Var_f, (\<lambda>z. if z = x then g_Var_f y else g_Var_f z)) g"
  and open_close_co_constraint [simp]:
    "open_constraint_wrt_co_rec k (g_Var_f y) (close_co_constraint k x p) = map_free_constraint (a_Var_f, (\<lambda>z. if z = x then g_Var_f y else g_Var_f z)) p"
  by (induction t and bs and g and p arbitrary: k x y and k x y and k x y and k x y
      rule: tm.induct brs.induct co.induct f_constraint.induct)
    (auto split: if_splits)

lemmas open_close_co = open_close_co_tm open_close_co_brs open_close_co_co open_close_co_constraint

lemma cofinite_open_co_inject:
  assumes same: "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x)"
  shows "a = b"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| free_co_tm a |\<union>| free_co_tm b"
    using fresh_name by blast
  then have "open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x)" using same by simp
  from arg_cong[OF this, of "close_co_tm 0 x"] show ?thesis using x by simp
qed

lemma ann_context_distinct:
  "AnnCtx G \<Longrightarrow> distinct (map fst G)"
  by (induction G rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts(5)) auto

lemma ann_binding_unique:
  assumes "AnnCtx G" "(x,u) \<in> set G" "(x,v) \<in> set G"
  shows "u = v"
  using ann_context_distinct[OF assms(1)] assms(2,3)
  by (induction G) (auto simp: image_iff)

inductive_simps ann_eq_by_proof:
  "AnnDefEq G D g_Triv a b"
  "AnnDefEq G D (g_Var_b x0) a b"
  "AnnDefEq G D (g_Var_f x0) a b"
  "AnnDefEq G D (g_Beta x0 x1) a b"
  "AnnDefEq G D (g_Refl x0) a b"
  "AnnDefEq G D (g_Refl2 x0 x1 x2) a b"
  "AnnDefEq G D (g_Sym x0) a b"
  "AnnDefEq G D (g_Trans x0 x1) a b"
  "AnnDefEq G D (g_PiCong x0 x1 x2) a b"
  "AnnDefEq G D (g_AbsCong x0 x1 x2) a b"
  "AnnDefEq G D (g_AppCong x0 x1 x2) a b"
  "AnnDefEq G D (g_PiFst x0) a b"
  "AnnDefEq G D (g_CPiFst x0) a b"
  "AnnDefEq G D (g_IsoSnd x0) a b"
  "AnnDefEq G D (g_PiSnd x0 x1) a b"
  "AnnDefEq G D (g_CPiCong x0 x1) a b"
  "AnnDefEq G D (g_CAbsCong x0 x1 x2) a b"
  "AnnDefEq G D (g_CAppCong x0 x1 x2) a b"
  "AnnDefEq G D (g_CPiSnd x0 x1 x2) a b"
  "AnnDefEq G D (g_Cast x0 x1) a b"
  "AnnDefEq G D (g_EqCong x0 x1 x2) a b"
  "AnnDefEq G D (g_IsoConv x0 x1 x2) a b"
  "AnnDefEq G D (g_Eta x0) a b"
  "AnnDefEq G D (g_Left x0 x1) a b"
  "AnnDefEq G D (g_Right x0 x1) a b"

inductive_simps ann_iso_by_proof:
  "AnnIso G D g_Triv p q"
  "AnnIso G D (g_Var_b x0) p q"
  "AnnIso G D (g_Var_f x0) p q"
  "AnnIso G D (g_Beta x0 x1) p q"
  "AnnIso G D (g_Refl x0) p q"
  "AnnIso G D (g_Refl2 x0 x1 x2) p q"
  "AnnIso G D (g_Sym x0) p q"
  "AnnIso G D (g_Trans x0 x1) p q"
  "AnnIso G D (g_PiCong x0 x1 x2) p q"
  "AnnIso G D (g_AbsCong x0 x1 x2) p q"
  "AnnIso G D (g_AppCong x0 x1 x2) p q"
  "AnnIso G D (g_PiFst x0) p q"
  "AnnIso G D (g_CPiFst x0) p q"
  "AnnIso G D (g_IsoSnd x0) p q"
  "AnnIso G D (g_PiSnd x0 x1) p q"
  "AnnIso G D (g_CPiCong x0 x1) p q"
  "AnnIso G D (g_CAbsCong x0 x1 x2) p q"
  "AnnIso G D (g_CAppCong x0 x1 x2) p q"
  "AnnIso G D (g_CPiSnd x0 x1 x2) p q"
  "AnnIso G D (g_Cast x0 x1) p q"
  "AnnIso G D (g_EqCong x0 x1 x2) p q"
  "AnnIso G D (g_IsoConv x0 x1 x2) p q"
  "AnnIso G D (g_Eta x0) p q"
  "AnnIso G D (g_Left x0 x1) p q"
  "AnnIso G D (g_Right x0 x1) p q"

lemma ann_proof_endpoints_aux:
  "(\<forall>G D a b a' b'. AnnDefEq G D g a b \<longrightarrow> AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b') \<and>
   (\<forall>G D p q p' q'. AnnIso G D g p q \<longrightarrow> AnnIso G D g p' q' \<longrightarrow> p = p' \<and> q = q')"
proof (induction g rule: measure_induct_rule[where f=size])
  case (less g)
  then have E: "size h < size g \<Longrightarrow> AnnDefEq G D h a b \<Longrightarrow> AnnDefEq G D h a' b' \<Longrightarrow> a = a' \<and> b = b'"
    for h G D a b a' b' by blast
  from less have I: "size h < size g \<Longrightarrow> AnnIso G D h p q \<Longrightarrow> AnnIso G D h p' q' \<Longrightarrow> p = p' \<and> q = q'"
    for h G D p q p' q' by blast
  show ?case
  proof (cases g)
    case (g_PiCong r h j)
    have eq: "\<forall>G D a b a' b'. AnnDefEq G D g a b \<longrightarrow> AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b'"
    proof (intro allI impI)
      fix G D a b a' b' assume A: "AnnDefEq G D g a b" and B: "AnnDefEq G D g a' b'"
      from A g_PiCong obtain p q L a1 a2 c1 where U:
        "a = (a_Pi r p a1)" "b = (a_Pi r q c1)"
        "AnnDefEq G D h p q"
        "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1 (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))"
        "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm c1 (a_Var_f x) = open_tm_wrt_tm a2 (a_Conv (a_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      from B g_PiCong obtain p' q' L' a1' a2' c1' where V:
        "a' = (a_Pi r p' a1')" "b' = (a_Pi r q' c1')"
        "AnnDefEq G D h p' q'"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnDefEq ([(x,Tm p')] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1' (a_Var_f x)) (open_tm_wrt_tm a2' (a_Var_f x))"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> open_tm_wrt_tm c1' (a_Var_f x) = open_tm_wrt_tm a2' (a_Conv (a_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      have lh: "size h < size g" using g_PiCong by simp
      from E[OF lh U(3) V(3)] have PQ: "p = p'" "q = q'" by blast+
      have B12: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          open_tm_wrt_tm a1 (a_Var_f x) = open_tm_wrt_tm a1' (a_Var_f x) \<and>
          open_tm_wrt_tm a2 (a_Var_f x) = open_tm_wrt_tm a2' (a_Var_f x)"
      proof (intro allI impI)
        fix x assume x: "x |\<notin>| L |\<union>| L'"
        have one: "AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1 (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))" using U(4) x by simp
        have two: "AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1' (a_Var_f x)) (open_tm_wrt_tm a2' (a_Var_f x))" using V(4) x PQ by simp
        have lj: "size (open_co_wrt_tm j (a_Var_f x)) < size g" using g_PiCong by simp
        show "open_tm_wrt_tm a1 (a_Var_f x) = open_tm_wrt_tm a1' (a_Var_f x) \<and>
            open_tm_wrt_tm a2 (a_Var_f x) = open_tm_wrt_tm a2' (a_Var_f x)"
          by (rule E[OF lj one two])
      qed
      have a1: "a1 = a1'" and a2: "a2 = a2'"
        using B12 by (intro cofinite_open_tm_inject[where L="L |\<union>| L'"]; blast)+
      have c1: "c1 = c1'"
      proof (rule cofinite_open_tm_inject[where L="L |\<union>| L'"])
        show "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow> open_tm_wrt_tm c1 (a_Var_f x) = open_tm_wrt_tm c1' (a_Var_f x)"
          using a2 U(5) V(5) by auto
      qed
      show "a = a' \<and> b = b'" by (simp add: U(1,2) V(1,2) PQ a1 c1)
    qed
    then show ?thesis using g_PiCong by (simp add: ann_iso_by_proof)
  next
    case (g_AbsCong r h j)
    have eq: "\<forall>G D a b a' b'. AnnDefEq G D g a b \<longrightarrow> AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b'"
    proof (intro allI impI)
      fix G D a b a' b' assume A: "AnnDefEq G D g a b" and B: "AnnDefEq G D g a' b'"
      from A g_AbsCong obtain p q L a1 a2 c1 where U:
        "a = (a_Abs r p a1)" "b = (a_Abs r q c1)"
        "AnnDefEq G D h p q"
        "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1 (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))"
        "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_tm c1 (a_Var_f x) = open_tm_wrt_tm a2 (a_Conv (a_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      from B g_AbsCong obtain p' q' L' a1' a2' c1' where V:
        "a' = (a_Abs r p' a1')" "b' = (a_Abs r q' c1')"
        "AnnDefEq G D h p' q'"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnDefEq ([(x,Tm p')] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1' (a_Var_f x)) (open_tm_wrt_tm a2' (a_Var_f x))"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> open_tm_wrt_tm c1' (a_Var_f x) = open_tm_wrt_tm a2' (a_Conv (a_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      have lh: "size h < size g" using g_AbsCong by simp
      from E[OF lh U(3) V(3)] have PQ: "p = p'" "q = q'" by blast+
      have B12: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          open_tm_wrt_tm a1 (a_Var_f x) = open_tm_wrt_tm a1' (a_Var_f x) \<and>
          open_tm_wrt_tm a2 (a_Var_f x) = open_tm_wrt_tm a2' (a_Var_f x)"
      proof (intro allI impI)
        fix x assume x: "x |\<notin>| L |\<union>| L'"
        have one: "AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1 (a_Var_f x)) (open_tm_wrt_tm a2 (a_Var_f x))" using U(4) x by simp
        have two: "AnnDefEq ([(x,Tm p)] @ G) D (open_co_wrt_tm j (a_Var_f x)) (open_tm_wrt_tm a1' (a_Var_f x)) (open_tm_wrt_tm a2' (a_Var_f x))" using V(4) x PQ by simp
        have lj: "size (open_co_wrt_tm j (a_Var_f x)) < size g" using g_AbsCong by simp
        show "open_tm_wrt_tm a1 (a_Var_f x) = open_tm_wrt_tm a1' (a_Var_f x) \<and>
            open_tm_wrt_tm a2 (a_Var_f x) = open_tm_wrt_tm a2' (a_Var_f x)"
          by (rule E[OF lj one two])
      qed
      have a1: "a1 = a1'" and a2: "a2 = a2'"
        using B12 by (intro cofinite_open_tm_inject[where L="L |\<union>| L'"]; blast)+
      have c1: "c1 = c1'"
      proof (rule cofinite_open_tm_inject[where L="L |\<union>| L'"])
        show "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow> open_tm_wrt_tm c1 (a_Var_f x) = open_tm_wrt_tm c1' (a_Var_f x)"
          using a2 U(5) V(5) by auto
      qed
      show "a = a' \<and> b = b'" by (simp add: U(1,2) V(1,2) PQ a1 c1)
    qed
    then show ?thesis using g_AbsCong by (simp add: ann_iso_by_proof)
  next
    case (g_CPiCong h j)
    have eq: "\<forall>G D a b a' b'. AnnDefEq G D g a b \<longrightarrow> AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b'"
    proof (intro allI impI)
      fix G D a b a' b' assume A: "AnnDefEq G D g a b" and B: "AnnDefEq G D g a' b'"
      from A g_CPiCong obtain p q L a1 a2 c1 where U:
        "a = (a_CPi p a1)" "b = (a_CPi q c1)"
        "AnnIso G D h p q"
        "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
        "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_co c1 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      from B g_CPiCong obtain p' q' L' a1' a2' c1' where V:
        "a' = (a_CPi p' a1')" "b' = (a_CPi q' c1')"
        "AnnIso G D h p' q'"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnDefEq ([(x,Co p')] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> open_tm_wrt_co c1' (g_Var_f x) = open_tm_wrt_co a2' (g_Cast (g_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      have lh: "size h < size g" using g_CPiCong by simp
      from I[OF lh U(3) V(3)] have PQ: "p = p'" "q = q'" by blast+
      have B12: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1' (g_Var_f x) \<and>
          open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2' (g_Var_f x)"
      proof (intro allI impI)
        fix x assume x: "x |\<notin>| L |\<union>| L'"
        have one: "AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))" using U(4) x by simp
        have two: "AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))" using V(4) x PQ by simp
        have lj: "size (open_co_wrt_co j (g_Var_f x)) < size g" using g_CPiCong by simp
        show "open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1' (g_Var_f x) \<and>
            open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2' (g_Var_f x)"
          by (rule E[OF lj one two])
      qed
      have a1: "a1 = a1'" and a2: "a2 = a2'"
        using B12 by (intro cofinite_open_co_inject[where L="L |\<union>| L'"]; blast)+
      have c1: "c1 = c1'"
      proof (rule cofinite_open_co_inject[where L="L |\<union>| L'"])
        show "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow> open_tm_wrt_co c1 (g_Var_f x) = open_tm_wrt_co c1' (g_Var_f x)"
          using a2 U(5) V(5) by auto
      qed
      show "a = a' \<and> b = b'" by (simp add: U(1,2) V(1,2) PQ a1 c1)
    qed
    then show ?thesis using g_CPiCong by (simp add: ann_iso_by_proof)
  next
    case (g_CAbsCong h j k)
    have eq: "\<forall>G D a b a' b'. AnnDefEq G D g a b \<longrightarrow> AnnDefEq G D g a' b' \<longrightarrow> a = a' \<and> b = b'"
    proof (intro allI impI)
      fix G D a b a' b' assume A: "AnnDefEq G D g a b" and B: "AnnDefEq G D g a' b'"
      from A g_CAbsCong obtain p q L a1 a2 c1 where U:
        "a = (a_CAbs p a1)" "b = (a_CAbs q c1)"
        "AnnIso G D h p q"
        "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
        "\<forall>x. x |\<notin>| L \<longrightarrow> open_tm_wrt_co c1 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      from B g_CAbsCong obtain p' q' L' a1' a2' c1' where V:
        "a' = (a_CAbs p' a1')" "b' = (a_CAbs q' c1')"
        "AnnIso G D h p' q'"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> AnnDefEq ([(x,Co p')] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))"
        "\<forall>x. x |\<notin>| L' \<longrightarrow> open_tm_wrt_co c1' (g_Var_f x) = open_tm_wrt_co a2' (g_Cast (g_Var_f x) (g_Sym h))"
        by (auto simp: ann_eq_by_proof)
      have lh: "size h < size g" using g_CAbsCong by simp
      from I[OF lh U(3) V(3)] have PQ: "p = p'" "q = q'" by blast+
      have B12: "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow>
          open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1' (g_Var_f x) \<and>
          open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2' (g_Var_f x)"
      proof (intro allI impI)
        fix x assume x: "x |\<notin>| L |\<union>| L'"
        have one: "AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))" using U(4) x by simp
        have two: "AnnDefEq ([(x,Co p)] @ G) D (open_co_wrt_co j (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x))" using V(4) x PQ by simp
        have lj: "size (open_co_wrt_co j (g_Var_f x)) < size g" using g_CAbsCong by simp
        show "open_tm_wrt_co a1 (g_Var_f x) = open_tm_wrt_co a1' (g_Var_f x) \<and>
            open_tm_wrt_co a2 (g_Var_f x) = open_tm_wrt_co a2' (g_Var_f x)"
          by (rule E[OF lj one two])
      qed
      have a1: "a1 = a1'" and a2: "a2 = a2'"
        using B12 by (intro cofinite_open_co_inject[where L="L |\<union>| L'"]; blast)+
      have c1: "c1 = c1'"
      proof (rule cofinite_open_co_inject[where L="L |\<union>| L'"])
        show "\<forall>x. x |\<notin>| L |\<union>| L' \<longrightarrow> open_tm_wrt_co c1 (g_Var_f x) = open_tm_wrt_co c1' (g_Var_f x)"
          using a2 U(5) V(5) by auto
      qed
      show "a = a' \<and> b = b'" by (simp add: U(1,2) V(1,2) PQ a1 c1)
    qed
    then show ?thesis using g_CAbsCong by (simp add: ann_iso_by_proof)
  next
    case g_Triv
    then show ?thesis by (simp add: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Var_b j)
    then show ?thesis by (simp add: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Var_f j)
    then show ?thesis by (auto simp: ann_eq_by_proof ann_iso_by_proof dest: ann_binding_unique)
  next
    case (g_Beta j k)
    then show ?thesis by (simp add: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Refl j)
    then show ?thesis by (simp add: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Refl2 j k l)
    have lt_l: "size l < size g" using g_Refl2 by simp
    show ?thesis using g_Refl2 E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Sym j)
    have lt_j: "size j < size g" using g_Sym by simp
    show ?thesis using g_Sym E[OF lt_j] I[OF lt_j]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Trans j k)
    have lt_j: "size j < size g" using g_Trans by simp
    have lt_k: "size k < size g" using g_Trans by simp
    show ?thesis using g_Trans E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_AppCong j k l)
    have lt_j: "size j < size g" using g_AppCong by simp
    have lt_l: "size l < size g" using g_AppCong by simp
    show ?thesis using g_AppCong E[OF lt_j] I[OF lt_j] E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_PiFst j)
    have lt_j: "size j < size g" using g_PiFst by simp
    show ?thesis using g_PiFst E[OF lt_j] I[OF lt_j]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_CPiFst j)
    have lt_j: "size j < size g" using g_CPiFst by simp
    show ?thesis using g_CPiFst E[OF lt_j] I[OF lt_j]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_IsoSnd j)
    have lt_j: "size j < size g" using g_IsoSnd by simp
    show ?thesis using g_IsoSnd E[OF lt_j] I[OF lt_j]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_PiSnd j k)
    have lt_j: "size j < size g" using g_PiSnd by simp
    have lt_k: "size k < size g" using g_PiSnd by simp
    show ?thesis using g_PiSnd E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_CAppCong j k l)
    have lt_j: "size j < size g" using g_CAppCong by simp
    have lt_k: "size k < size g" using g_CAppCong by simp
    have lt_l: "size l < size g" using g_CAppCong by simp
    show ?thesis using g_CAppCong E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k] E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_CPiSnd j k l)
    have lt_j: "size j < size g" using g_CPiSnd by simp
    have lt_k: "size k < size g" using g_CPiSnd by simp
    have lt_l: "size l < size g" using g_CPiSnd by simp
    show ?thesis using g_CPiSnd E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k] E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Cast j k)
    have lt_j: "size j < size g" using g_Cast by simp
    have lt_k: "size k < size g" using g_Cast by simp
    show ?thesis using g_Cast E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_EqCong j k l)
    have lt_j: "size j < size g" using g_EqCong by simp
    have lt_l: "size l < size g" using g_EqCong by simp
    show ?thesis using g_EqCong E[OF lt_j] I[OF lt_j] E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_IsoConv j k l)
    have lt_l: "size l < size g" using g_IsoConv by simp
    show ?thesis using g_IsoConv E[OF lt_l] I[OF lt_l]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Eta j)
    then show ?thesis by (simp add: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Left j k)
    have lt_j: "size j < size g" using g_Left by simp
    have lt_k: "size k < size g" using g_Left by simp
    show ?thesis using g_Left E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  next
    case (g_Right j k)
    have lt_j: "size j < size g" using g_Right by simp
    have lt_k: "size k < size g" using g_Right by simp
    show ?thesis using g_Right E[OF lt_j] I[OF lt_j] E[OF lt_k] I[OF lt_k]
      by (fastforce simp: ann_eq_by_proof ann_iso_by_proof)
  qed
qed

lemma ann_eq_endpoints:
  "AnnDefEq G D g a b \<Longrightarrow> AnnDefEq G D g a' b' \<Longrightarrow> a = a' \<and> b = b'"
  using ann_proof_endpoints_aux by blast

lemma fv_open_tm_avoid:
  "x |\<notin>| fv_tm_tm_tm t \<Longrightarrow> x |\<notin>| fv_tm_tm_tm u \<Longrightarrow> x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u t)"
  and fv_open_tm_avoid_brs:
  "x |\<notin>| fv_tm_tm_brs bs \<Longrightarrow> x |\<notin>| fv_tm_tm_tm u \<Longrightarrow> x |\<notin>| fv_tm_tm_brs (open_brs_wrt_tm_rec k u bs)"
  and fv_open_tm_avoid_co:
  "x |\<notin>| fv_tm_tm_co g \<Longrightarrow> x |\<notin>| fv_tm_tm_tm u \<Longrightarrow> x |\<notin>| fv_tm_tm_co (open_co_wrt_tm_rec k u g)"
  and fv_open_tm_avoid_constraint:
  "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> x |\<notin>| fv_tm_tm_tm u \<Longrightarrow> x |\<notin>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u p)"
  by (induction t and bs and g and p arbitrary: x u k and x u k and x u k and x u k
      rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma fv_open_tm_absentD:
  "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) \<Longrightarrow> x |\<notin>| fv_tm_tm_tm t"
  and fv_open_tm_absentD_brs:
  "x |\<notin>| fv_tm_tm_brs (open_brs_wrt_tm_rec k u bs) \<Longrightarrow> x |\<notin>| fv_tm_tm_brs bs"
  and fv_open_tm_absentD_co:
  "x |\<notin>| fv_tm_tm_co (open_co_wrt_tm_rec k u g) \<Longrightarrow> x |\<notin>| fv_tm_tm_co g"
  and fv_open_tm_absentD_constraint:
  "x |\<notin>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u p) \<Longrightarrow> x |\<notin>| fv_tm_tm_constraint p"
  by (induction t and bs and g and p arbitrary: x u k and x u k and x u k and x u k
      rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma typed_irrel_beta_free:
  assumes typed: "AnnTyping G (a_Abs Irrel U w) P" and x: "x |\<notin>| fv_tm_tm_tm (erase_tm w)"
  shows "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm w a))"
proof -
  from typed obtain L where R: "\<forall>y. y |\<notin>| L \<longrightarrow>
      RhoCheck Irrel y (erase_tm (open_tm_wrt_tm w (a_Var_f y)))"
    by (auto simp: typing_abs)
  obtain y where fresh: "y |\<notin>| finsert x (L |\<union>| fv_tm_tm_tm (erase_tm w))"
    using fresh_name by blast
  let ?o = "open_tm_wrt_tm (erase_tm w) (a_Var_f y)"
  have "y |\<notin>| fv_tm_tm_tm ?o" using fresh R by simp
  then have I: "map_free_tm ((\<lambda>z. if z = y then erase_tm a else a_Var_f z),g_Var_f) ?o = ?o"
    by (rule map_free_tm_fresh_tm)
  have "erase_tm (open_tm_wrt_tm w a) = ?o"
    using map_free_open_as_tm_tm[where x=y and k=0 and u="erase_tm a" and t="erase_tm w"] fresh I
    by simp
  moreover have "x |\<notin>| fv_tm_tm_tm ?o"
      proof (rule fv_open_tm_avoid[OF x])
    show "x |\<notin>| fv_tm_tm_tm (a_Var_f y)" using fresh by auto
  qed
  ultimately show ?thesis by simp
qed

lemma head_preserves_absence:
  assumes step: "head_reduction G a a'" and typing: "AnnTyping G a T"
    and fresh: "x |\<notin>| fv_tm_tm_tm (erase_tm a)"
  shows "x |\<notin>| fv_tm_tm_tm (erase_tm a')"
  using step typing fresh
proof (induction arbitrary: T rule: head_reduction.induct)
  case (An_AppLeft b G a a' r)
  then show ?case by (cases r) (fastforce simp: typing_app)+
next
  case (An_AppAbs a r U w G)
  show ?case
  proof (cases r)
    case Rel
    have b: "x |\<notin>| fv_tm_tm_tm (erase_tm w)" and a: "x |\<notin>| fv_tm_tm_tm (erase_tm a)"
      using An_AppAbs.prems Rel by simp_all
    from fv_open_tm_avoid[OF b a, where k=0] show ?thesis by simp
  next
    case Irrel
    from An_AppAbs.prems Irrel obtain T' where "AnnTyping G (a_Abs Irrel U w) T'"
      by (auto simp: typing_app)
    moreover have "x |\<notin>| fv_tm_tm_tm (erase_tm w)" using Irrel An_AppAbs.prems by simp
    ultimately show ?thesis by (rule typed_irrel_beta_free)
  qed
next
  case An_CAppLeft
  then show ?case by (auto simp: typing_capp)
next
  case An_CAppCAbs
  then show ?case by simp
next
  case (An_AbsTerm G U L b b')
  from An_AbsTerm.prems obtain K B where B:
    "\<forall>y. y |\<notin>| K \<longrightarrow>
     AnnTyping ([(y,Tm U)] @ G) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
    by (auto simp: typing_abs)
  obtain y where y: "y |\<notin>| finsert x (K |\<union>| L)" using fresh_name by blast
  have yl: "y |\<notin>| L" using y by simp
  have typed: "AnnTyping ([(y,Tm U)] @ G) (open_tm_wrt_tm b (a_Var_f y))
      (open_tm_wrt_tm B (a_Var_f y))"
    using B y by simp
  have x: "x |\<notin>| fv_tm_tm_tm (erase_tm b)" using An_AbsTerm.prems by simp
  have v: "x |\<notin>| fv_tm_tm_tm (a_Var_f y)" using y by auto
  have x_open: "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f y)))"
    using fv_open_tm_avoid[OF x v, where k=0] by simp
  have "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b' (a_Var_f y)))"
    using An_AbsTerm typed x_open yl by blast
  then have "x |\<notin>| fv_tm_tm_tm (open_tm_wrt_tm (erase_tm b') (a_Var_f y))" by simp
  from fv_open_tm_absentD[OF this] show ?case by simp
next
  case An_Axiom
  then show ?case by (auto simp: an_toplevel_def FixDef_def)
next
  case An_ConvTerm
  then show ?case by (fastforce simp: typing_conv)
next
  case An_Combine
  then show ?case by simp
next
  case (An_Push v G g r A1 B1 A2 B2 b' b g')
  then show ?case by (cases r) auto
next
  case An_CPush
  then show ?case by simp
qed

lemma ann_push_typing:
  assumes T: "AnnTyping G (a_App (a_Conv v g) r b) T"
    and eq: "AnnDefEq G (ctx_dom G) g (a_Pi r A1 B1) (a_Pi r A2 B2)"
  shows "AnnTyping G
      (a_Conv (a_App v r (a_Conv b (g_Sym (g_PiFst g))))
         (g_PiSnd g (g_Refl2 (a_Conv b (g_Sym (g_PiFst g))) b (g_PiFst g)))) T"
proof -
  from T obtain U W where App: "T = open_tm_wrt_tm W b"
    "AnnTyping G (a_Conv v g) (a_Pi r U W)" "AnnTyping G b U"
    by (auto simp: typing_app)
  from App(2) obtain V where V:
    "AnnTyping G v V" "AnnDefEq G (ctx_dom G) g V (a_Pi r U W)"
    "AnnTyping G (a_Pi r U W) a_Star" by (auto simp: typing_conv fset_of_list_map)
  from ann_eq_endpoints[OF eq V(2)] have same: "V = a_Pi r A1 B1" "U = A2" "W = B2" by simp_all
  have v: "AnnTyping G v (a_Pi r A1 B1)" using V same by simp
  have b: "AnnTyping G b A2" using App same by simp
  have A1: "AnnTyping G A1 a_Star" using ann_type[OF v] by (auto simp: typing_pi)
  have A2: "AnnTyping G A2 a_Star" using V same by (auto simp: typing_pi)
  have DA: "AnnDefEq G (ctx_dom G) (g_PiFst g) A1 A2" by (rule An_PiFst[OF eq])
  have star: "AnnTyping G a_Star a_Star" using A1 by (auto intro: ann_context_of_typing)
  have SA: "AnnDefEq G (ctx_dom G) (g_Sym (g_PiFst g)) A2 A1"
    by (rule An_Sym[OF A1 A2 An_Refl[OF star] DA])
  let ?b = "a_Conv b (g_Sym (g_PiFst g))"
  have bt: "AnnTyping G ?b A1" by (rule An_Conv[OF b SA A1])
  have re: "AnnDefEq G (ctx_dom G) (g_Refl2 ?b b (g_PiFst g)) ?b b"
    by (rule An_EraseEq[OF bt b _ DA]) simp
  have "AnnDefEq G (ctx_dom G) (g_PiSnd g (g_Refl2 ?b b (g_PiFst g)))
      (open_tm_wrt_tm B1 ?b) T"
    unfolding App(1) same by (rule An_PiSnd[OF eq re bt b])
  from An_Conv[OF An_App[OF v bt] this ann_type[OF T]]
  show ?thesis .
qed

lemma ann_cpush_typing:
  assumes T: "AnnTyping G (a_CApp (a_Conv v g) h) T"
    and eq: "AnnDefEq G (ctx_dom G) g (a_CPi p B1) (a_CPi q B2)"
  shows "AnnTyping G
      (a_Conv (a_CApp v (g_Cast h (g_Sym (g_CPiFst g))))
         (g_CPiSnd g (g_Cast h (g_Sym (g_CPiFst g))) h)) T"
proof -
  from T obtain a b A W where App: "T = open_tm_wrt_co W h"
    "AnnTyping G (a_Conv v g) (a_CPi (Eq a b A) W)"
    "AnnDefEq G (ctx_dom G) h a b" by (auto simp: typing_capp fset_of_list_map)
  from App(2) obtain V where V: "AnnTyping G v V"
    "AnnDefEq G (ctx_dom G) g V (a_CPi (Eq a b A) W)"
    by (auto simp: typing_conv fset_of_list_map)
  obtain c d C where p: "p = Eq c d C" by (cases p) auto
  from ann_eq_endpoints[OF eq V(2)] have same:
    "V = a_CPi p B1" "q = Eq a b A" "W = B2" by simp_all
  have v: "AnnTyping G v (a_CPi (Eq c d C) B1)" using V same p by simp
  have iso: "AnnIso G (ctx_dom G) (g_CPiFst g) p q" by (rule An_CPiFst[OF eq])
  let ?h = "g_Cast h (g_Sym (g_CPiFst g))"
  have h: "AnnDefEq G (ctx_dom G) ?h c d"
    using An_Cast[OF App(3) An_IsoSym[OF iso[unfolded p same]]] .
  have "AnnDefEq G (ctx_dom G) (g_CPiSnd g ?h h) (open_tm_wrt_co B1 ?h) T"
    unfolding App(1) same by (rule An_CPiSnd[OF eq[unfolded p same] h App(3)])
  from An_Conv[OF An_CApp[OF v h] this ann_type[OF T]] show ?thesis .
qed

theorem preservation:
 "AnnTyping G a A \<Longrightarrow> head_reduction G a a' \<Longrightarrow> AnnTyping G a' A"
proof -
  assume T: "AnnTyping G a A" and R: "head_reduction G a a'"
  from R T show "AnnTyping G a' A"
  proof (induction arbitrary: A rule: head_reduction.induct)
    case An_AppLeft
    then show ?case by (blast intro: app_context_preserves_typing)
  next
    case (An_AppAbs a r U w G)
    from An_AppAbs.prems obtain X B where T: "A = open_tm_wrt_tm B a"
      and lam: "AnnTyping G (a_Abs r U w) (a_Pi r X B)"
      and arg: "AnnTyping G a X" by (auto simp: typing_app)
    from lam obtain L where body:
      "\<forall>x. x |\<notin>| L \<longrightarrow>
        AnnTyping ([(x,Tm X)] @ G) (open_tm_wrt_tm w (a_Var_f x))
          (open_tm_wrt_tm B (a_Var_f x))"
      by (auto simp: typing_abs)
    from ann_open_tm[OF arg body] show ?case unfolding T .
  next
    case An_CAppLeft
    then show ?case by (blast intro: capp_context_preserves_typing)
  next
    case (An_CAppCAbs p b g G)
    from An_CAppCAbs.prems obtain u v U B where T: "A = open_tm_wrt_co B g"
      and lam: "AnnTyping G (a_CAbs p b) (a_CPi (Eq u v U) B)"
      and arg: "AnnDefEq G (ctx_dom G) g u v" by (auto simp: typing_capp fset_of_list_map)
    from lam obtain L where body:
      "\<forall>x. x |\<notin>| L \<longrightarrow>
        AnnTyping ([(x,Co (Eq u v U))] @ G) (open_tm_wrt_co b (g_Var_f x))
          (open_tm_wrt_co B (g_Var_f x))"
      by (auto simp: typing_cabs)
    from ann_open_co[OF arg body] show ?case unfolding T .
  next
    case (An_AbsTerm G U L b b')
    from An_AbsTerm.prems obtain K B where T: "A = a_Pi Irrel U B"
      and body: "\<forall>x. x |\<notin>| K \<longrightarrow>
        AnnTyping ([(x,Tm U)] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      and rho: "\<forall>x. x |\<notin>| K \<longrightarrow> RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
      by (auto simp: typing_abs)
    show ?case unfolding T
    proof (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Abs[where L="K |\<union>| L"])
      show "AnnTyping G U a_Star" using An_AbsTerm by blast
      show "\<forall>x. x |\<notin>| K |\<union>| L \<longrightarrow>
        AnnTyping ([(x,Tm U)] @ G) (open_tm_wrt_tm b' (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
        using An_AbsTerm body by auto
      show "\<forall>x. x |\<notin>| K |\<union>| L \<longrightarrow>
        RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b' (a_Var_f x)))"
      proof (intro allI impI)
        fix x assume x: "x |\<notin>| K |\<union>| L"
        have xl: "x |\<notin>| L" using x by simp
        have red: "head_reduction ([(x,Tm U)] @ G) (open_tm_wrt_tm b (a_Var_f x))
            (open_tm_wrt_tm b' (a_Var_f x))"
          using An_AbsTerm xl by blast
        have typed: "AnnTyping ([(x,Tm U)] @ G) (open_tm_wrt_tm b (a_Var_f x))
            (open_tm_wrt_tm B (a_Var_f x))"
          using body x by simp
        have "x |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
          using rho x by simp
        from head_preserves_absence[OF red typed this]
        show "RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b' (a_Var_f x)))" by simp
      qed
    qed
  next
    case An_Axiom
    then show ?case by (blast intro: family_head_preservation)
  next
    case An_ConvTerm
    then show ?case by (blast intro: conv_context_preserves_typing)
  next
    case (An_Combine g1 g2 v G)
    from An_Combine.prems obtain B where B: "AnnTyping G (a_Conv v g1) B"
        "AnnDefEq G (ctx_dom G) g2 B A" "AnnTyping G A a_Star"
      by (auto simp: typing_conv fset_of_list_map)
    from B(1) obtain C where C: "AnnTyping G v C" "AnnDefEq G (ctx_dom G) g1 C B" "AnnTyping G B a_Star"
      by (auto simp: typing_conv fset_of_list_map)
    have star: "AnnTyping G a_Star a_Star" using C by (auto intro: ann_context_of_typing)
    have "AnnDefEq G (ctx_dom G) (g_Trans g1 g2) C A"
      by (rule An_Trans[OF C(2) B(2) ann_type[OF C(1)] C(3) An_Refl[OF star]])
    from An_Conv[OF C(1) this B(3)] show ?case .
  next
    case An_Push
    then show ?case by (blast intro: ann_push_typing)
  next
    case An_CPush
    then show ?case by (blast intro: ann_cpush_typing)
  qed
qed

lemma family_head_progress:
  assumes "AnnTyping G (a_Fam F) T"
  shows "\<exists>b. head_reduction G (a_Fam F) b"
proof -
  from assms obtain b where "(F, Ax b T) \<in> set an_toplevel"
    by (auto simp: typing_fam)
  then have "head_reduction G (a_Fam F) b" by (rule head_reduction.An_Axiom)
  then show ?thesis by blast
qed

lemma variable_excluded_by_irrelevance:
  "AnnTyping G (a_Var_f x) A \<Longrightarrow> irrelevant G D (a_Var_f x) \<Longrightarrow> False"
  by (auto simp: irrelevant_def)

lemma free_co_open_tm_avoid_tm:
  "x |\<notin>| free_co_tm t \<Longrightarrow> x |\<notin>| free_co_tm u \<Longrightarrow> x |\<notin>| free_co_tm (open_tm_wrt_tm_rec k u t)"
  and free_co_open_tm_avoid_brs:
  "x |\<notin>| free_co_brs bs \<Longrightarrow> x |\<notin>| free_co_tm u \<Longrightarrow> x |\<notin>| free_co_brs (open_brs_wrt_tm_rec k u bs)"
  and free_co_open_tm_avoid_co:
  "x |\<notin>| free_co_co g \<Longrightarrow> x |\<notin>| free_co_tm u \<Longrightarrow> x |\<notin>| free_co_co (open_co_wrt_tm_rec k u g)"
  and free_co_open_tm_avoid_constraint:
  "x |\<notin>| free_co_constraint p \<Longrightarrow> x |\<notin>| free_co_tm u \<Longrightarrow> x |\<notin>| free_co_constraint (open_constraint_wrt_tm_rec k u p)"
  by (induction t and bs and g and p arbitrary: x k u and x k u and x k u and x k u
    rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma free_co_open_co_avoid_tm:
  "x |\<notin>| free_co_tm t \<Longrightarrow> x |\<notin>| free_co_co u \<Longrightarrow> x |\<notin>| free_co_tm (open_tm_wrt_co_rec k u t)"
  and free_co_open_co_avoid_brs:
  "x |\<notin>| free_co_brs bs \<Longrightarrow> x |\<notin>| free_co_co u \<Longrightarrow> x |\<notin>| free_co_brs (open_brs_wrt_co_rec k u bs)"
  and free_co_open_co_avoid_co:
  "x |\<notin>| free_co_co g \<Longrightarrow> x |\<notin>| free_co_co u \<Longrightarrow> x |\<notin>| free_co_co (open_co_wrt_co_rec k u g)"
  and free_co_open_co_avoid_constraint:
  "x |\<notin>| free_co_constraint p \<Longrightarrow> x |\<notin>| free_co_co u \<Longrightarrow> x |\<notin>| free_co_constraint (open_constraint_wrt_co_rec k u p)"
  by (induction t and bs and g and p arbitrary: x k u and x k u and x k u and x k u
    rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma free_co_open_var_tm [simp]:
  "free_co_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = free_co_tm t"
  and free_co_open_var_brs [simp]:
  "free_co_brs (open_brs_wrt_tm_rec k (a_Var_f x) bs) = free_co_brs bs"
  and free_co_open_var_co [simp]:
  "free_co_co (open_co_wrt_tm_rec k (a_Var_f x) g) = free_co_co g"
  and free_co_open_var_constraint [simp]:
  "free_co_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) p) = free_co_constraint p"
  by (induction t and bs and g and p arbitrary: k x and k x and k x and k x
    rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma map_free_agree_tm:
  "(\<forall>x. x |\<in>| fv_tm_tm_tm t \<longrightarrow> fst s x = fst r x) \<Longrightarrow>
   (\<forall>x. x |\<in>| free_co_tm t \<longrightarrow> snd s x = snd r x) \<Longrightarrow>
   map_free_tm s t = map_free_tm r t"
  and map_free_agree_brs:
  "(\<forall>x. x |\<in>| fv_tm_tm_brs bs \<longrightarrow> fst s x = fst r x) \<Longrightarrow>
   (\<forall>x. x |\<in>| free_co_brs bs \<longrightarrow> snd s x = snd r x) \<Longrightarrow>
   map_free_brs s bs = map_free_brs r bs"
  and map_free_agree_co:
  "(\<forall>x. x |\<in>| fv_tm_tm_co g \<longrightarrow> fst s x = fst r x) \<Longrightarrow>
   (\<forall>x. x |\<in>| free_co_co g \<longrightarrow> snd s x = snd r x) \<Longrightarrow>
   map_free_co s g = map_free_co r g"
  and map_free_agree_constraint:
  "(\<forall>x. x |\<in>| fv_tm_tm_constraint p \<longrightarrow> fst s x = fst r x) \<Longrightarrow>
   (\<forall>x. x |\<in>| free_co_constraint p \<longrightarrow> snd s x = snd r x) \<Longrightarrow>
   map_free_constraint s p = map_free_constraint r p"
  by (induction t and bs and g and p arbitrary: s r and s r and s r and s r
    rule: tm.induct brs.induct co.induct f_constraint.induct) auto


definition atom_swap where "atom_swap x y z = (if z=x then y else if z=y then x else z)"

lemma atom_swap_twice [simp]: "atom_swap x y (atom_swap x y z) = z"
  by (auto simp: atom_swap_def)
lemma atom_swap_inj: "inj (atom_swap x y)"
  using atom_swap_twice by (metis injI)

abbreviation swap_map where "swap_map x y \<equiv> (a_Var_f \<circ> atom_swap x y, g_Var_f \<circ> atom_swap x y)"

definition swap_ctx where
  "swap_ctx x y G = map (\<lambda>(z,u). (atom_swap x y z,map_free_sort (swap_map x y) u)) G"

lemma dom_swap_ctx [simp]:
  "ctx_dom (swap_ctx x y G) = atom_swap x y |`| ctx_dom G"
  unfolding swap_ctx_def by (simp add: fset_of_list_map map_map comp_def split_beta)

lemma valid_swap_map:
  "valid_map (swap_map x y) (finsert x {|y|})"
  by (auto simp: valid_map_def closed_map_def avoid_map_def atom_swap_def)

lemma ann_env_swap:
  "ann_env (swap_map x y) G (swap_ctx x y G) D (atom_swap x y |`| D)"
proof (unfold ann_env_def, intro allI impI conjI)
  fix W z A
  assume W: "AnnCtx W" "set (swap_ctx x y G) \<subseteq> set W" and z: "(z,Tm A) \<in> set G"
  have "(atom_swap x y z,Tm (map_free_tm (swap_map x y) A)) \<in> set (swap_ctx x y G)"
    using z by (auto simp: swap_ctx_def image_iff intro!: bexI[where x="(z,Tm A)"])
  with W show "AnnTyping W (fst (swap_map x y) z) (map_free_tm (swap_map x y) A)"
    by (auto intro: An_Var)
next
  fix W c a b A F
  assume W: "AnnCtx W" "set (swap_ctx x y G) \<subseteq> set W"
    and c: "(c,Co (Eq a b A)) \<in> set G"
    and F: "(c |\<in>| D \<and> atom_swap x y |`| D |\<subseteq>| F) \<or> ctx_dom (swap_ctx x y G) |\<subseteq>| F"
  have m: "(atom_swap x y c,Co (Eq (map_free_tm (swap_map x y) a) (map_free_tm (swap_map x y) b)
       (map_free_tm (swap_map x y) A))) \<in> set (swap_ctx x y G)"
    using c by (auto simp: swap_ctx_def image_iff intro!: bexI[where x="(c,Co (Eq a b A))"])
  have "atom_swap x y c |\<in>| F" using F binds_in_ctx_dom[OF m] by (auto simp: fsubset_iff)
  with W m show "AnnDefEq W F (snd (swap_map x y) c) (map_free_tm (swap_map x y) a)
      (map_free_tm (swap_map x y) b)" by (auto intro: An_Assn)
qed


lemma swap_ctx_wf:
  "AnnCtx G \<Longrightarrow> AnnCtx (swap_ctx x y G)"
proof (induction G)
  case Nil
  then show ?case by (simp add: swap_ctx_def An_Empty)
next
  case (Cons bind G)
  obtain z U where B: "bind = (z,U)" by (cases bind) auto
  have old: "AnnCtx G" and z: "z |\<notin>| ctx_dom G"
    using Cons.prems B by (cases U; auto simp: ann_ctx_cons)+
  have G: "AnnCtx (swap_ctx x y G)" by (rule Cons.IH[OF old])
  have "atom_swap x y z |\<notin>| ctx_dom (swap_ctx x y G)"
    using z atom_swap_inj[of x y] by (auto simp: dom_swap_ctx fset_of_list.rep_eq dest: injD)
  then have fresh: "atom_swap x y z \<notin> set (map fst (swap_ctx x y G))"
    using fset_of_list_elem[of "atom_swap x y z" "map fst (swap_ctx x y G)"] by blast
  show ?case
  proof (cases U)
    case (Tm A)
    from Cons.prems B Tm have t: "AnnTyping G A a_Star" by (auto simp: ann_ctx_cons)
    have W: "AnnTyping (swap_ctx x y G) (map_free_tm (swap_map x y) A) a_Star"
      using ann_map_typing[OF valid_swap_map t, rule_format, OF G ann_env_swap] by simp
    from ann_ctx_tm[OF G W fresh] B Tm show ?thesis by (simp add: swap_ctx_def)
  next
    case (Co p)
    from Cons.prems B Co have t: "AnnPropWff G p" by (auto simp: ann_ctx_cons)
    have W: "AnnPropWff (swap_ctx x y G) (map_free_constraint (swap_map x y) p)"
      using ann_map_prop[OF valid_swap_map t, rule_format, OF G ann_env_swap] .
    from ann_ctx_co[OF G W fresh] B Co show ?thesis by (simp add: swap_ctx_def)
  qed
qed

lemma swap_typing:
  assumes t: "AnnTyping G a A"
  shows "AnnTyping (swap_ctx x y G) (map_free_tm (swap_map x y) a)
    (map_free_tm (swap_map x y) A)"
  using ann_map_typing[OF valid_swap_map t, rule_format, OF swap_ctx_wf[OF ann_context_of_typing[OF t]] ann_env_swap] .

lemma swap_defeq_full:
  assumes t: "AnnDefEq G (ctx_dom G) g a b"
  shows "AnnDefEq (swap_ctx x y G) (ctx_dom (swap_ctx x y G))
    (map_free_co (swap_map x y) g) (map_free_tm (swap_map x y) a) (map_free_tm (swap_map x y) b)"
  using ann_map_eq[OF valid_swap_map t, rule_format, OF swap_ctx_wf[OF ann_context_of_eq[OF t]] ann_env_swap] by simp


lemma swap_head:
  "head_reduction G a a' \<Longrightarrow>
    head_reduction (swap_ctx x y G) (map_free_tm (swap_map x y) a) (map_free_tm (swap_map x y) a')"
proof (induction rule: head_reduction.induct)
  case (An_AbsTerm G A L b b')
  have A: "AnnTyping (swap_ctx x y G) (map_free_tm (swap_map x y) A) a_Star"
    using swap_typing[OF An_AbsTerm.hyps(1)] by simp
  let ?s = "swap_map x y"
  let ?p = "atom_swap x y"
  let ?G = "swap_ctx x y G"
  let ?A = "map_free_tm ?s A"
  let ?b = "map_free_tm ?s b"
  let ?b' = "map_free_tm ?s b'"
  have B: "\<forall>z. z |\<notin>| ?p |`| L \<longrightarrow>
    head_reduction ([(z,Tm ?A)] @ ?G) (open_tm_wrt_tm ?b (a_Var_f z)) (open_tm_wrt_tm ?b' (a_Var_f z))"
  proof (intro allI impI)
    fix z assume z: "z |\<notin>| ?p |`| L"
    have "?p z |\<notin>| L" using z by (force simp: fimage_iff)
    with An_AbsTerm.IH have "head_reduction (swap_ctx x y ([(?p z,Tm A)] @ G))
      (map_free_tm ?s (open_tm_wrt_tm b (a_Var_f (?p z)))) (map_free_tm ?s (open_tm_wrt_tm b' (a_Var_f (?p z))))"
      by blast
    then show "head_reduction ([(z,Tm ?A)] @ ?G)
      (open_tm_wrt_tm ?b (a_Var_f z)) (open_tm_wrt_tm ?b' (a_Var_f z))"
      using valid_swap_map[of x y] by (simp add: valid_map_def swap_ctx_def)
  qed
  from head_reduction.An_AbsTerm[OF A B] show ?case by (simp only: map_free_tm.simps)
next
  case An_Axiom
  then show ?case
    by (auto simp: an_toplevel_def FixDef_def
      intro: head_reduction.An_Axiom[unfolded an_toplevel_def FixDef_def])
next
  case (An_AppAbs a r A b G)
  then have V: "Value (map_free_tm (swap_map x y) (a_Abs r A b))"
    using map_free_value[OF _ valid_swap_map] by blast
  let ?s = "swap_map x y"
  have C: "closed_map ?s" using valid_swap_map[of x y] by (simp add: valid_map_def)
  have lc: "lc_tm (map_free_tm ?s a)" using An_AppAbs C by (auto intro: map_free_lc)
  have v: "Value (a_Abs r (map_free_tm ?s A) (map_free_tm ?s b))"
    using V by (simp only: map_free_tm.simps)
  from head_reduction.An_AppAbs[OF lc v] show ?case
    by (simp only: map_free_tm.simps map_free_open_tm_tm[OF C])
next
  case (An_AppLeft b G a a' r)
  have sc: "lc_tm (map_free_tm (swap_map x y) b)"
    using An_AppLeft valid_swap_map by (auto simp: valid_map_def intro: map_free_lc)
  from head_reduction.An_AppLeft[OF sc An_AppLeft.IH] show ?case by (simp only: map_free_tm.simps)
next
  case (An_CAppLeft g G a a')
  have sc: "lc_co (map_free_co (swap_map x y) g)"
    using An_CAppLeft valid_swap_map by (auto simp: valid_map_def intro: map_free_lc)
  from head_reduction.An_CAppLeft[OF sc An_CAppLeft.IH] show ?case by (simp only: map_free_tm.simps)
next
  case (An_CAppCAbs p b g G)
  let ?s = "swap_map x y"
  have C: "closed_map ?s" using valid_swap_map by (simp add: valid_map_def)
  have pp: "lc_constraint (map_free_constraint ?s p)" and
    bb: "lc_tm (a_CAbs (map_free_constraint ?s p) (map_free_tm ?s b))" and
    gg: "lc_co (map_free_co ?s g)"
    using An_CAppCAbs C by (auto intro: map_free_lc map_free_lc_shape_4)+
  from head_reduction.An_CAppCAbs[OF pp bb gg] show ?case
    by (simp only: map_free_tm.simps map_free_open_co_tm[OF C])
next
  case (An_ConvTerm g G a a')
  have sc: "lc_co (map_free_co (swap_map x y) g)"
    using An_ConvTerm valid_swap_map by (auto simp: valid_map_def intro: map_free_lc)
  from head_reduction.An_ConvTerm[OF sc An_ConvTerm.IH] show ?case by (simp only: map_free_tm.simps)
next
  case (An_Combine g1 g2 v G)
  let ?s = "swap_map x y"
  have C: "closed_map ?s" using valid_swap_map by (simp add: valid_map_def)
  have g1: "lc_co (map_free_co ?s g1)" and g2: "lc_co (map_free_co ?s g2)"
    using An_Combine C by (auto intro: map_free_lc)+
  have v: "Value (map_free_tm ?s v)" using An_Combine map_free_value[OF _ valid_swap_map] by blast
  from head_reduction.An_Combine[OF g1 g2 v] show ?case by (simp only: map_free_tm.simps map_free_co.simps)
next
  case (An_Push v G g r A1 B1 A2 B2 b' b g')
  let ?s = "swap_map x y"
  have v: "Value (map_free_tm ?s v)" using An_Push map_free_value[OF _ valid_swap_map] by blast
  have e: "AnnDefEq (swap_ctx x y G) (ctx_dom (swap_ctx x y G)) (map_free_co ?s g)
     (a_Pi r (map_free_tm ?s A1) (map_free_tm ?s B1)) (a_Pi r (map_free_tm ?s A2) (map_free_tm ?s B2))"
    using swap_defeq_full[OF An_Push.hyps(2)] by (simp only: map_free_tm.simps)
  from head_reduction.An_Push[OF v e refl refl, of "map_free_tm ?s b"] show ?case
    by (simp only: An_Push.hyps(3,4) map_free_tm.simps map_free_co.simps)
next
  case (An_CPush v G g p A q B h' h g')
  let ?s = "swap_map x y"
  have v: "Value (map_free_tm ?s v)" using An_CPush map_free_value[OF _ valid_swap_map] by blast
  have e: "AnnDefEq (swap_ctx x y G) (ctx_dom (swap_ctx x y G)) (map_free_co ?s g)
     (a_CPi (map_free_constraint ?s p) (map_free_tm ?s A)) (a_CPi (map_free_constraint ?s q) (map_free_tm ?s B))"
    using swap_defeq_full[OF An_CPush.hyps(2)] by (simp only: map_free_tm.simps)
  from head_reduction.An_CPush[OF v e refl refl, of "map_free_co ?s h"] show ?case
    by (simp only: An_CPush.hyps(3,4) map_free_tm.simps map_free_co.simps)
qed


lemma head_co_absence:
  "head_reduction G a a' \<Longrightarrow> x |\<notin>| free_co_tm a \<Longrightarrow> x |\<notin>| free_co_tm a'"
proof (induction rule: head_reduction.induct)
  case (An_AppAbs a r A w G)
  from An_AppAbs.prems have w: "x |\<notin>| free_co_tm w" and a: "x |\<notin>| free_co_tm a" by simp_all
  from free_co_open_tm_avoid_tm[OF w a, where k=0] show ?case .
next
  case (An_CAppCAbs p b g G)
  from An_CAppCAbs.prems have b: "x |\<notin>| free_co_tm b" and g: "x |\<notin>| free_co_co g" by simp_all
  from free_co_open_co_avoid_tm[OF b g, where k=0] show ?case .
qed (auto simp: an_toplevel_def FixDef_def imp_conj_split all_conj_distrib)


lemma swap_fresh_tm:
  "x |\<notin>| fv_tm_tm_tm a \<Longrightarrow> y |\<notin>| fv_tm_tm_tm a \<Longrightarrow>
   x |\<notin>| free_co_tm a \<Longrightarrow> y |\<notin>| free_co_tm a \<Longrightarrow>
   map_free_tm (swap_map x y) a = a"
  using map_free_agree_tm[where r="(a_Var_f,g_Var_f)"] by (auto simp: atom_swap_def)

lemma swap_fresh_constraint:
  "x |\<notin>| fv_tm_tm_constraint p \<Longrightarrow> y |\<notin>| fv_tm_tm_constraint p \<Longrightarrow>
   x |\<notin>| free_co_constraint p \<Longrightarrow> y |\<notin>| free_co_constraint p \<Longrightarrow>
   map_free_constraint (swap_map x y) p = p"
  using map_free_agree_constraint[where r="(a_Var_f,g_Var_f)"] by (auto simp: atom_swap_def)

lemma swap_fresh_ctx:
  "x |\<notin>| ctx_names G \<Longrightarrow> y |\<notin>| ctx_names G \<Longrightarrow> swap_ctx x y G = G"
  by (induction G rule: ctx_names.induct)
    (auto simp: swap_ctx_def atom_swap_def intro: swap_fresh_tm swap_fresh_constraint)


lemma progress_bind_irrel:
  assumes A: "AnnTyping G A a_Star"
    and body: "\<forall>x. x |\<notin>| L \<longrightarrow> CoercedValue (open_tm_wrt_tm b (a_Var_f x)) \<or>
         (\<exists>u. head_reduction ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) u)"
  shows "CoercedValue (a_Abs Irrel A b) \<or> (\<exists>v. head_reduction G (a_Abs Irrel A b) v)"
proof -
  let ?L = "L |\<union>| ctx_names G |\<union>| fv_tm_tm_tm A |\<union>| free_co_tm A
     |\<union>| fv_tm_tm_tm b |\<union>| free_co_tm b"
  obtain x where x: "x |\<notin>| ?L" using fresh_name by blast
  let ?b = "open_tm_wrt_tm b (a_Var_f x)"
  have s: "valid_map (swap_map x y) (finsert x {|y|})" for y by (rule valid_swap_map)
  have S: "map_free_tm (swap_map x y) ?b = open_tm_wrt_tm b (a_Var_f y)"
    if y: "y |\<notin>| ?L" for y
  proof -
    have "map_free_tm (swap_map x y) b = b" using x y by (auto intro: swap_fresh_tm)
    with s[of y] show ?thesis by (simp add: valid_map_def atom_swap_def)
  qed
  have T: "swap_ctx x y ([(x,Tm A)] @ G) = [(y,Tm A)] @ G"
    if y: "y |\<notin>| ?L" for y
  proof -
    have "map_free_tm (swap_map x y) A = A" using x y by (auto intro: swap_fresh_tm)
    moreover have "swap_ctx x y G = G" using x y by (auto intro: swap_fresh_ctx)
    ultimately show ?thesis unfolding swap_ctx_def by (simp add: atom_swap_def)
  qed
  from body x consider (val) "CoercedValue ?b"
    | (step) u where "head_reduction ([(x,Tm A)] @ G) ?b u" by auto
  then show ?thesis
  proof cases
    case val
    have body_val: "\<forall>y. y |\<notin>| ?L \<longrightarrow> CoercedValue (open_tm_wrt_tm b (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| ?L"
      from map_free_cv[OF val s[of y]] show "CoercedValue (open_tm_wrt_tm b (a_Var_f y))"
        unfolding S[OF y] .
    qed
    have lc: "lc_tm A"
      using scope_ann_typing[OF A] by (auto intro: scope_lc)
    have "Value (a_Abs Irrel A b)" by (rule CoercedValue_Value_value_type.Value_AbsIrrel[OF lc body_val])
    then show ?thesis by (auto intro: CV)
  next
    case (step u)
    let ?K = "?L |\<union>| fv_tm_tm_tm u |\<union>| free_co_tm u"
    let ?u = "close_tm_tm 0 x u"
    have src: "x |\<notin>| free_co_tm ?b" using x by simp
    have C: "x |\<notin>| free_co_tm u" by (rule head_co_absence[OF step src])
    have "\<forall>y. y |\<notin>| ?K \<longrightarrow> head_reduction ([(y,Tm A)] @ G)
      (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm ?u (a_Var_f y))"
    proof (intro allI impI)
      fix y assume y: "y |\<notin>| ?K"
      have fr: "y |\<notin>| ?L" using y by simp
      have sw: "map_free_tm (swap_map x y) u =
          map_free_tm ((\<lambda>z. if z=x then a_Var_f y else a_Var_f z),g_Var_f) u"
        using C y by (auto intro!: map_free_agree_tm simp: atom_swap_def)
      from swap_head[OF step, of x y] show "head_reduction ([(y,Tm A)] @ G)
        (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm ?u (a_Var_f y))"
        unfolding S[OF fr] T[OF fr] sw by simp
    qed
    from head_reduction.An_AbsTerm[OF A this] show ?thesis by blast
  qed
qed

(* The generic de Bruijn substitution and parallel beta-reduction lemmas
   below follow Isabelle's HOL/Proofs/Lambda development by Tobias Nipkow.
   Copyright 1995 TU Muenchen. *)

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


fun
  cd :: "dB => dB"
where
  "cd (Var n) = Var n"
| "cd (Var n \<degree> t) = Var n \<degree> cd t"
| "cd ((s1 \<degree> s2) \<degree> t) = cd (s1 \<degree> s2) \<degree> cd t"
| "cd (Abs u \<degree> t) = (cd u)[cd t/0]"
| "cd (Abs s) = Abs (cd s)"

lemma par_beta_cd: "s => t \<Longrightarrow> t => cd s"
  apply (induct s arbitrary: t rule: cd.induct)
      apply auto
  apply (fast intro!: par_beta_subst)
  done


lemma strong_beta_parallel: "strong_confluentp par_beta"
  unfolding strong_confluentp_def using par_beta_cd by blast

lemma beta_confluent: "confluentp beta"
proof (rule confluentpI)
  fix x y z
  assume Y: "beta\<^sup>*\<^sup>* x y" and Z: "beta\<^sup>*\<^sup>* x z"
  have P: "confluentp par_beta" by (rule strong_confluentp_imp_confluentp[OF strong_beta_parallel])
  have eq: "beta\<^sup>*\<^sup>* = par_beta\<^sup>*\<^sup>*"
    using beta_subset_par_beta par_beta_subset_beta
    by (metis antisym rtranclp_idemp rtranclp_mono)
  show "\<exists>u. beta\<^sup>*\<^sup>* y u \<and> beta\<^sup>*\<^sup>* z u"
    using confluentpD[OF P Y[unfolded eq] Z[unfolded eq]] unfolding eq .
qed

definition db_bullet where "db_bullet = Abs (Var 0)"
definition db_loop_body where
  "db_loop_body = Abs (Abs (Abs (Var 0 \<degree> ((Var 2 \<degree> db_bullet) \<degree> Var 0))))"
definition db_loop_half where "db_loop_half = Abs (db_loop_body \<degree> (Var 0 \<degree> Var 0))"
definition db_loop where "db_loop = db_loop_half \<degree> db_loop_half"

lemma db_closed_lambdas [simp]:
  "lift db_bullet k = db_bullet"
  "lift db_loop k = db_loop"
  "db_bullet[u/k] = db_bullet"
  "db_loop[u/k] = db_loop"
  by (simp_all add: db_bullet_def db_loop_def db_loop_half_def db_loop_body_def subst_Var)

fun db_tm :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> tm \<Rightarrow> dB"
  and db_prop :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> f_constraint \<Rightarrow> dB"
where
  "db_tm d f a_Star = Var d"
| "db_tm d f (a_Var_b k) = Var k"
| "db_tm d f (a_Var_f x) = Var (f x)"
| "db_tm d f (a_Abs r A b) = Abs (db_tm (Suc d) (Suc \<circ> f) b)"
| "db_tm d f (a_UAbs r b) = Abs (db_tm (Suc d) (Suc \<circ> f) b)"
| "db_tm d f (a_App a r b) = db_tm d f a \<degree> db_tm d f b"
| "db_tm d f (a_Fam F) = db_loop"
| "db_tm d f (a_Const T) = Var (d + 4 + T)"
| "db_tm d f (a_Pi r A B) = (Var (d + (if r = Rel then 1 else 2)) \<degree> db_tm d f A)
      \<degree> Abs (db_tm (Suc d) (Suc \<circ> f) B)"
| "db_tm d f (a_Conv a g) = db_tm d f a"
| "db_tm d f (a_CPi p B) = db_prop d f p \<degree> db_tm d f B"
| "db_tm d f (a_CAbs p b) = db_tm d f b"
| "db_tm d f (a_UCAbs b) = db_tm d f b"
| "db_tm d f (a_CApp a g) = db_tm d f a"
| "db_tm d f a_Bullet = db_bullet"
| "db_tm d f (a_DataCon K) = Var d"
| "db_tm d f (a_Case a bs) = Var d"
| "db_prop d f (Eq a b A) = ((Var (d + 3) \<degree> db_tm d f a) \<degree> db_tm d f b) \<degree> db_tm d f A"

definition raise_index where "raise_index k x = (if x < k then x else Suc x)"

lemma raise_zero [simp]: "raise_index 0 = Suc"
  by (simp add: fun_eq_iff raise_index_def)

lemma raise_under_lam [simp]:
  "raise_index (Suc k) \<circ> (Suc \<circ> f) = Suc \<circ> (raise_index k \<circ> f)"
  by (simp add: fun_eq_iff raise_index_def)

lemma db_tm_lift:
  "scope_tm k m t \<Longrightarrow> k \<le> d \<Longrightarrow>
    lift (db_tm d f t) k = db_tm (Suc d) (raise_index k \<circ> f) t"
  and db_prop_lift:
  "scope_constraint k m p \<Longrightarrow> k \<le> d \<Longrightarrow>
    lift (db_prop d f p) k = db_prop (Suc d) (raise_index k \<circ> f) p"
  by (induction d f t and d f p arbitrary: k m and k m rule: db_tm_db_prop.induct)
     (auto simp: raise_index_def fun_eq_iff intro: le_trans)

lemma db_tm_lift_zero:
  "scope_tm 0 m t \<Longrightarrow> lift (db_tm d f t) 0 = db_tm (Suc d) (Suc \<circ> f) t"
  using db_tm_lift[where k=0] by (simp add: raise_index_def fun_eq_iff)

lemma Suc_distrib_if: "Suc (if P then a else b) = (if P then Suc a else Suc b)"
  by simp

lemma db_tm_open:
  "scope_tm 0 m u \<Longrightarrow> k \<le> d \<Longrightarrow>
     (db_tm (Suc d) (raise_index k \<circ> f) t)[db_tm d f u / k] = db_tm d f (open_tm_wrt_tm_rec k u t)"
  and db_prop_open:
  "scope_tm 0 m u \<Longrightarrow> k \<le> d \<Longrightarrow>
     (db_prop (Suc d) (raise_index k \<circ> f) p)[db_tm d f u / k] = db_prop d f (open_constraint_wrt_tm_rec k u p)"
proof (induction d f t and d f p arbitrary: k m u and k m u rule: db_tm_db_prop.induct)
  case (4 d f r A b k m u)
  then show ?case using "4.IH"[of m u "Suc k"]
    by (simp add: db_tm_lift_zero comp_def raise_index_def Suc_distrib_if)
next
  case (5 d f r b k m u)
  then show ?case using "5.IH"[of m u "Suc k"]
    by (simp add: db_tm_lift_zero comp_def raise_index_def Suc_distrib_if)
next
  case (9 d f r A B k m u)
  then show ?case using "9.IH"(2)[of m u "Suc k"]
    by (simp add: db_tm_lift_zero comp_def raise_index_def Suc_distrib_if)
qed (auto simp: db_tm_lift_zero raise_index_def subst_Var fun_eq_iff)


lemma db_tm_open_var:
  "scope_tm (Suc k) m t \<Longrightarrow> f x = k \<Longrightarrow>
    db_tm d f (open_tm_wrt_tm_rec k (a_Var_f x) t) = db_tm d f t"
  and db_prop_open_var:
  "scope_constraint (Suc k) m p \<Longrightarrow> f x = k \<Longrightarrow>
    db_prop d f (open_constraint_wrt_tm_rec k (a_Var_f x) p) = db_prop d f p"
  by (induction d f t and d f p arbitrary: k m x and k m x rule: db_tm_db_prop.induct)
     (auto simp: less_Suc_eq_le)

lemma db_tm_open_co [simp]:
  "db_tm d f (open_tm_wrt_co_rec k g t) = db_tm d f t"
  and db_prop_open_co [simp]:
  "db_prop d f (open_constraint_wrt_co_rec k g p) = db_prop d f p"
  by (induction d f t and d f p arbitrary: k g and k g rule: db_tm_db_prop.induct) auto

lemma db_tm_names:
  "(\<forall>x. x |\<in>| fv_tm_tm_tm t \<longrightarrow> f x = f' x) \<Longrightarrow> db_tm d f t = db_tm d f' t"
  and db_prop_names:
  "(\<forall>x. x |\<in>| fv_tm_tm_constraint p \<longrightarrow> f x = f' x) \<Longrightarrow> db_prop d f p = db_prop d f' p"
  by (induction d f t and d f p arbitrary: f' and f' rule: db_tm_db_prop.induct) auto

lemma db_tm_beta:
  "scope_tm 0 m b \<Longrightarrow>
    (Abs (db_tm (Suc d) (Suc \<circ> f) a) \<degree> db_tm d f b)
      \<rightarrow>\<^sub>\<beta> db_tm d f (open_tm_wrt_tm a b)"
proof -
  assume sc: "scope_tm 0 m b"
  have E: "db_tm d f (open_tm_wrt_tm a b) =
    (db_tm (Suc d) (Suc \<circ> f) a)[db_tm d f b/0]"
    using db_tm_open[OF sc, where k=0 and d=d and f=f and t=a] by simp
  show ?thesis unfolding E by (rule beta.beta)
qed

lemma db_loop_body_sub [simp]: "db_loop_body[u/k] = db_loop_body"
  by (simp add: db_loop_body_def db_bullet_def subst_Var)

lemma db_loop_step:
  "db_loop \<rightarrow>\<^sub>\<beta>\<^sup>* db_tm d f (erase_tm FixDef)"
proof -
  from beta.beta[of "db_loop_body \<degree> (Var 0 \<degree> Var 0)" db_loop_half]
  have one: "db_loop \<rightarrow>\<^sub>\<beta> db_loop_body \<degree> db_loop"
    by (simp add: db_loop_def db_loop_half_def[symmetric])
  from beta.beta[of "Abs (Abs (Var 0 \<degree> ((Var 2 \<degree> db_bullet) \<degree> Var 0)))" db_loop]
  have two: "db_loop_body \<degree> db_loop \<rightarrow>\<^sub>\<beta> db_tm d f (erase_tm FixDef)"
    by (simp add: db_loop_body_def FixDef_def subst_Var)
  show ?thesis using one two by (meson r_into_rtranclp rtranclp.rtrancl_into_rtrancl)
qed

definition db_join where
  "db_join a b \<longleftrightarrow> (\<exists>c. a \<rightarrow>\<^sub>\<beta>\<^sup>* c \<and> b \<rightarrow>\<^sub>\<beta>\<^sup>* c)"

lemma db_join_refl [simp]: "db_join a a" unfolding db_join_def by blast
lemma db_join_sym: "db_join a b \<Longrightarrow> db_join b a" unfolding db_join_def by blast
lemma db_join_trans:
  "db_join a b \<Longrightarrow> db_join b c \<Longrightarrow> db_join a c"
  unfolding db_join_def
  by (meson beta_confluent confluentpD rtranclp_trans)

lemma db_join_step: "a \<rightarrow>\<^sub>\<beta>\<^sup>* b \<Longrightarrow> db_join a b" unfolding db_join_def by blast

lemma db_join_app:
  "db_join a a' \<Longrightarrow> db_join b b' \<Longrightarrow> db_join (a \<degree> b) (a' \<degree> b')"
  unfolding db_join_def by (meson rtrancl_beta_App)

lemma db_join_abs: "db_join a b \<Longrightarrow> db_join (Abs a) (Abs b)"
  unfolding db_join_def by (meson rtrancl_beta_Abs)

definition compile_eq where
  "compile_eq a b \<longleftrightarrow> (\<forall>d f. db_join (db_tm d f a) (db_tm d f b))"

lemma compile_abs:
  assumes eq: "\<forall>x. x |\<notin>| L \<longrightarrow> compile_eq (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    and sc: "scope_tm 1 m a" "scope_tm 1 n b"
  shows "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) a)) (Abs (db_tm (Suc d) (Suc \<circ> f) b))"
proof -
  obtain x where x: "x |\<notin>| L |\<union>| fv_tm_tm_tm a |\<union>| fv_tm_tm_tm b"
    using fresh_name by blast
  let ?f = "(Suc \<circ> f)(x := 0)"
  have "compile_eq (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    using x eq by auto
  then have "db_join (db_tm (Suc d) ?f (open_tm_wrt_tm a (a_Var_f x)))
               (db_tm (Suc d) ?f (open_tm_wrt_tm b (a_Var_f x)))"
    unfolding compile_eq_def by blast
  moreover have "db_tm (Suc d) ?f (open_tm_wrt_tm a (a_Var_f x)) = db_tm (Suc d) (Suc \<circ> f) a"
    using sc(1) x by (simp add: db_tm_open_var[where k=0, unfolded One_nat_def[symmetric]] db_tm_names)
  moreover have "db_tm (Suc d) ?f (open_tm_wrt_tm b (a_Var_f x)) = db_tm (Suc d) (Suc \<circ> f) b"
    using sc(2) x by (simp add: db_tm_open_var[where k=0, unfolded One_nat_def[symmetric]] db_tm_names)
  ultimately show ?thesis by (auto intro: db_join_abs)
qed

lemma compile_eq_refl [simp]: "compile_eq a a" by (simp add: compile_eq_def)
lemma compile_eq_sym: "compile_eq a b \<Longrightarrow> compile_eq b a"
  by (auto simp: compile_eq_def intro: db_join_sym)
lemma compile_eq_trans: "compile_eq a b \<Longrightarrow> compile_eq b c \<Longrightarrow> compile_eq a c"
  by (meson compile_eq_def db_join_trans)

lemma compile_eq_app:
  "compile_eq a a' \<Longrightarrow> compile_eq b b' \<Longrightarrow>
   compile_eq (a_App a r b) (a_App a' s b')"
  by (auto simp: compile_eq_def intro: db_join_app)


lemma scope_par:
  "Par G D a b \<Longrightarrow> scope_tm 0 0 a \<and> scope_tm 0 0 b"
  and "MultiPar G D a b \<Longrightarrow> True"
  and "joins G D a b \<Longrightarrow> True"
  by (induction rule: Par_MultiPar_joins.inducts)
    (auto simp: imp_conj_split all_conj_distrib toplevel_def erase_sig_def an_toplevel_def
      FixDef_def intro: scope_open_tm scope_open_co lc_scope_tm)


lemma compile_par:
  "Par G D a b \<Longrightarrow> compile_eq a b"
  and compile_multi_par: "MultiPar G D a b \<Longrightarrow> compile_eq a b"
  and compile_join: "joins G D a b \<Longrightarrow> compile_eq a b"
proof (induction rule: Par_MultiPar_joins.inducts)
  case (Par_Beta G D a r a' b b')
  have sc: "scope_tm 0 0 b'" using Par_Beta.hyps(2) scope_par by blast
  have "compile_eq (a_App a r b) (a_App (a_UAbs r a') r b')"
    using Par_Beta.IH by (rule compile_eq_app)
  moreover have "compile_eq (a_App (a_UAbs r a') r b') (open_tm_wrt_tm a' b')"
    using sc by (auto simp: compile_eq_def intro: db_join_step r_into_rtranclp db_tm_beta)
  ultimately show ?case by (rule compile_eq_trans)
next
  case (Par_Abs L G D a a' r)
  have Q: "\<forall>x. x |\<notin>| L \<longrightarrow>
    compile_eq (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))"
    using Par_Abs.IH by blast
  have "\<forall>x. x |\<notin>| L \<longrightarrow>
    scope_tm 0 0 (open_tm_wrt_tm a (a_Var_f x)) \<and>
    scope_tm 0 0 (open_tm_wrt_tm a' (a_Var_f x))"
    using Par_Abs scope_par by blast
  then have a: "scope_tm 1 0 a" "scope_tm 1 0 a'" by (simp_all add: imp_conj_split all_conj_distrib fresh_name)
  show ?case unfolding compile_eq_def using compile_abs[OF Q a] by simp
next
  case (Par_Pi G D A A' L B B' r)
  have Q: "\<forall>x. x |\<notin>| L \<longrightarrow>
    compile_eq (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))"
    using Par_Pi.IH by blast
  have "\<forall>x. x |\<notin>| L \<longrightarrow>
    scope_tm 0 0 (open_tm_wrt_tm B (a_Var_f x)) \<and>
    scope_tm 0 0 (open_tm_wrt_tm B' (a_Var_f x))"
    using Par_Pi scope_par by blast
  then have b: "scope_tm 1 0 B" "scope_tm 1 0 B'" by (simp_all add: imp_conj_split all_conj_distrib fresh_name)
  show ?case unfolding compile_eq_def
  proof (intro allI)
    fix d f
    have A': "db_join (db_tm d f A) (db_tm d f A')"
      using Par_Pi.IH(1) unfolding compile_eq_def by blast
    from db_join_app[OF db_join_app[OF db_join_refl A'] compile_abs[OF Q b, of d f]]
    show "db_join (db_tm d f (a_Pi r A B)) (db_tm d f (a_Pi r A' B'))" by (simp only: db_tm.simps)
  qed
next
  case Par_Axiom
  then show ?case
    by (auto simp: toplevel_def erase_sig_def an_toplevel_def compile_eq_def intro: db_join_step db_loop_step)
next
  case Par_App
  show ?case by (rule compile_eq_app[OF Par_App.IH])
next
  case Par_CBeta
  then show ?case by (simp add: compile_eq_def)
next
  case Par_CApp
  then show ?case by (simp add: compile_eq_def)
next
  case Par_CAbs
  then show ?case by (simp add: compile_eq_def imp_conj_split all_conj_distrib fresh_name)
next
  case (Par_CPi G D A A' B B' L a a' T T')
  have bod: "compile_eq a a'"
    using Par_CPi.IH(3) by (simp add: compile_eq_def imp_conj_split all_conj_distrib fresh_name)
  show ?case unfolding compile_eq_def
  proof (intro allI)
    fix d f
    have one: "db_join (db_tm d f A) (db_tm d f A')"
      and two: "db_join (db_tm d f B) (db_tm d f B')"
      and type_fact: "db_join (db_tm d f T) (db_tm d f T')"
      and body: "db_join (db_tm d f a) (db_tm d f a')"
      using bod Par_CPi.IH(1,2,4) unfolding compile_eq_def by blast+
    from db_join_app[OF db_join_app[OF db_join_app[OF db_join_app[OF db_join_refl one] two] type_fact] body]
    show "db_join (db_tm d f (a_CPi (Eq A B T) a)) (db_tm d f (a_CPi (Eq A' B' T') a'))"
      by (simp only: db_tm.simps db_prop.simps)
  qed
next
  case MP_Step
  then show ?case by (blast intro: compile_eq_trans)
next
  case join
  then show ?case by (blast intro: compile_eq_trans compile_eq_sym)
qed simp_all


lemma compile_beta:
  "Beta a b \<Longrightarrow> compile_eq a b"
  and compile_reduction_one_aux: "reduction_in_one a b \<Longrightarrow> True"
  and compile_reduction_aux: "reduction a b \<Longrightarrow> True"
proof (induction rule: Beta_reduction_in_one_reduction.inducts)
  case Beta_AppAbs
  then show ?case
    using db_join_step[OF r_into_rtranclp[where r=beta, OF db_tm_beta[OF lc_scope_tm]]]
    by (simp add: compile_eq_def)
next
  case Beta_CAppCAbs
  then show ?case by (simp add: compile_eq_def)
next
  case Beta_Axiom
  then show ?case
    using db_join_step[OF db_loop_step]
    by (simp add: compile_eq_def toplevel_def erase_sig_def an_toplevel_def)
qed simp_all

fun db_spine where
  "db_spine n [] = Var n"
| "db_spine n (a # as) = db_spine n as \<degree> a"

lemma db_spine_not_abs [simp]: "db_spine n xs \<noteq> Abs a"
  by (cases xs) simp_all


inductive_simps beta_application: "(a \<degree> b) \<rightarrow>\<^sub>\<beta> c"

lemma beta_spine:
  "db_spine n xs \<rightarrow>\<^sub>\<beta> t \<Longrightarrow>
    \<exists>ys. t = db_spine n ys \<and> list_all2 beta\<^sup>*\<^sup>* xs ys"
proof (induction xs arbitrary: t)
  case Nil
  then show ?case by auto
next
  case (Cons x xs)
  from Cons.prems have step: "(db_spine n xs \<degree> x) \<rightarrow>\<^sub>\<beta> t" by simp
  from step have alt:
    "(\<exists>u. t = u \<degree> x \<and> db_spine n xs \<rightarrow>\<^sub>\<beta> u) \<or>
      (\<exists>u. t = db_spine n xs \<degree> u \<and> x \<rightarrow>\<^sub>\<beta> u)"
    by (auto simp: beta_application)
  show ?case using alt
  proof (elim disjE exE conjE)
    fix u assume t: "t = u \<degree> x" and u: "db_spine n xs \<rightarrow>\<^sub>\<beta> u"
    from Cons.IH[OF u] obtain ys where u': "u = db_spine n ys" "list_all2 beta\<^sup>*\<^sup>* xs ys" by blast
    show ?thesis by (rule exI[where x="x#ys"]) (simp add: t u')
  next
    fix u assume t: "t = db_spine n xs \<degree> u" and u: "x \<rightarrow>\<^sub>\<beta> u"
    have xs: "list_all2 beta\<^sup>*\<^sup>* xs xs" by (induction xs) simp_all
    show ?thesis by (rule exI[where x="u#xs"]) (simp add: t xs r_into_rtranclp[where r=beta, OF u])
  qed
qed

lemma db_list_steps_trans:
  "list_all2 beta\<^sup>*\<^sup>* xs ys \<Longrightarrow> list_all2 beta\<^sup>*\<^sup>* ys zs \<Longrightarrow>
    list_all2 beta\<^sup>*\<^sup>* xs zs"
proof (induction arbitrary: zs rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons x xs y ys)
  from Cons.prems obtain z us where z: "zs = z # us" "y \<rightarrow>\<^sub>\<beta>\<^sup>* z"
    "list_all2 beta\<^sup>*\<^sup>* ys us" by (cases zs) auto
  have "x \<rightarrow>\<^sub>\<beta>\<^sup>* z" by (rule rtranclp_trans[OF Cons.hyps(1) z(2)])
  from this Cons.IH[OF z(3)] show ?case by (simp add: z(1))
qed


lemma beta_star_spine:
  assumes "s \<rightarrow>\<^sub>\<beta>\<^sup>* t" "s = db_spine n xs"
  shows "\<exists>ys. t = db_spine n ys \<and> list_all2 beta\<^sup>*\<^sup>* xs ys"
  using assms
proof (induction arbitrary: xs rule: rtranclp_induct)
  case base
  then show ?case by (auto intro: list_all2_refl)
next
  case (step y z)
  then obtain ys where ys: "y = db_spine n ys" "list_all2 beta\<^sup>*\<^sup>* xs ys" by blast
  have B: "db_spine n ys \<rightarrow>\<^sub>\<beta> z" using step.hyps(2) ys(1) by simp
  from beta_spine[OF B] obtain zs where zs: "z = db_spine n zs" "list_all2 beta\<^sup>*\<^sup>* ys zs" by blast
  have "list_all2 beta\<^sup>*\<^sup>* xs zs" by (rule db_list_steps_trans[OF ys(2) zs(2)])
  with zs(1) show ?case by blast
qed

lemma db_spine_inject:
  "db_spine n xs = db_spine m ys \<Longrightarrow> n = m \<and> xs = ys"
  by (induction xs arbitrary: ys) (case_tac ys, auto)+


lemma db_join_spine:
  assumes "db_join (db_spine n xs) (db_spine m ys)"
  shows "n = m \<and> list_all2 db_join xs ys"
proof -
  from assms obtain c where
    a: "db_spine n xs \<rightarrow>\<^sub>\<beta>\<^sup>* c" and b: "db_spine m ys \<rightarrow>\<^sub>\<beta>\<^sup>* c"
    by (auto simp: db_join_def)
  from beta_star_spine[OF a refl] obtain xs' where xs': "c = db_spine n xs'" "list_all2 beta\<^sup>*\<^sup>* xs xs'" by blast
  from beta_star_spine[OF b refl] obtain ys' where ys': "c = db_spine m ys'" "list_all2 beta\<^sup>*\<^sup>* ys ys'" by blast
  from xs' ys' have e: "n = m" "xs' = ys'" using db_spine_inject by metis+
  have "list_all2 db_join xs ys" using xs' ys' e
    by (fastforce simp: list_all2_conv_all_nth db_join_def)
  with e(1) show ?thesis by simp
qed


lemma compile_pi_parts:
  assumes "compile_eq (a_Pi r A B) (a_Pi s C D)"
  shows "r = s" "compile_eq A C"
    "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) B)) (Abs (db_tm (Suc d) (Suc \<circ> f) D))"
proof -
  have J: "d + (if r = Rel then 1 else 2) = d + (if s = Rel then 1 else 2) \<and>
      list_all2 db_join [Abs (db_tm (Suc d) (Suc \<circ> f) B), db_tm d f A]
        [Abs (db_tm (Suc d) (Suc \<circ> f) D), db_tm d f C]" for d f
    by (rule db_join_spine) (use assms in \<open>simp add: compile_eq_def\<close>)
  from J[of d f] show "r = s" by (cases r; cases s) simp_all
  show "compile_eq A C" unfolding compile_eq_def using J by simp
  show "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) B)) (Abs (db_tm (Suc d) (Suc \<circ> f) D))"
    using J[of d f] by simp
qed


lemma compile_cpi_parts:
  assumes "compile_eq (a_CPi (Eq a b A) B) (a_CPi (Eq c e T) U)"
  shows "compile_eq a c" "compile_eq b e" "compile_eq A T" "compile_eq B U"
proof -
  have J: "list_all2 db_join [db_tm d f B, db_tm d f A, db_tm d f b, db_tm d f a]
       [db_tm d f U, db_tm d f T, db_tm d f e, db_tm d f c]" for d f
  proof -
    have "db_join (db_spine (d+3) [db_tm d f B, db_tm d f A, db_tm d f b, db_tm d f a])
       (db_spine (d+3) [db_tm d f U, db_tm d f T, db_tm d f e, db_tm d f c])"
      using assms unfolding compile_eq_def by simp
    from db_join_spine[OF this] show ?thesis by blast
  qed
  show "compile_eq a c" "compile_eq b e" "compile_eq A T" "compile_eq B U"
    unfolding compile_eq_def using J by simp_all
qed

definition ann_code_eq where "ann_code_eq a b \<longleftrightarrow> compile_eq (erase_tm a) (erase_tm b)"

fun ann_code_iso where
  "ann_code_iso (Eq a b A) (Eq c d B) =
    (ann_code_eq a c \<and> ann_code_eq b d \<and> ann_code_eq A B)"

definition code_env where
  "code_env G D \<longleftrightarrow>
    (\<forall>c a b A. (c,Co (Eq a b A)) \<in> set G \<longrightarrow> c |\<in>| D \<longrightarrow> ann_code_eq a b)"

lemma ann_code_eq_refl [simp]: "ann_code_eq a a" by (simp add: ann_code_eq_def)
lemma ann_code_eq_trans:
  "ann_code_eq a b \<Longrightarrow> ann_code_eq b c \<Longrightarrow> ann_code_eq a c"
  by (meson ann_code_eq_def compile_eq_trans)
lemma ann_code_eq_sym: "ann_code_eq a b \<Longrightarrow> ann_code_eq b a"
  by (meson ann_code_eq_def compile_eq_sym)
lemma ann_code_iso_sym: "ann_code_iso p q \<Longrightarrow> ann_code_iso q p"
  by (cases p; cases q) (auto intro: ann_code_eq_sym)

lemma code_env_tm: "code_env G D \<Longrightarrow> code_env ([(x,Tm A)] @ G) D"
  unfolding code_env_def by auto
lemma code_env_co: "code_env G D \<Longrightarrow> x |\<notin>| D \<Longrightarrow> code_env ([(x,Co p)] @ G) D"
  unfolding code_env_def by (cases p) auto

lemma erase_casted_term_body:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_tm v (a_Var_f x) = open_tm_wrt_tm u (a_Conv (a_Var_f x) (g_Sym g))"
  shows "erase_tm v = erase_tm u"
proof (rule cofinite_open_tm_inject[where L=L])
  show "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_tm (erase_tm v) (a_Var_f x) = open_tm_wrt_tm (erase_tm u) (a_Var_f x)"
    using assms by (fastforce dest: arg_cong[where f=erase_tm])
qed

lemma erase_casted_co_body:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow>
    open_tm_wrt_co v (g_Var_f x) = open_tm_wrt_co u (g_Cast (g_Var_f x) (g_Sym g))"
  shows "erase_tm v = erase_tm u"
proof -
  from assms obtain x where "open_tm_wrt_co v (g_Var_f x) =
      open_tm_wrt_co u (g_Cast (g_Var_f x) (g_Sym g))"
    by (rule cofinite_witness) blast
  from arg_cong[OF this, of erase_tm] show ?thesis by simp
qed

lemma ann_code_db_abs:
  assumes bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ann_code_eq (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    and sc: "scope_tm 1 0 a" "scope_tm 1 0 b"
  shows "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm a)))
                 (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm b)))"
proof (rule compile_abs)
  show "\<forall>x. x |\<notin>| L \<longrightarrow>
    compile_eq (open_tm_wrt_tm (erase_tm a) (a_Var_f x)) (open_tm_wrt_tm (erase_tm b) (a_Var_f x))"
    using bod by (simp add: ann_code_eq_def)
  show "scope_tm 1 0 (erase_tm a)" by (rule scope_erase_tm[OF sc(1)])
  show "scope_tm 1 0 (erase_tm b)" by (rule scope_erase_tm[OF sc(2)])
qed

lemma defeq_bodies_scoped:
  assumes all: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnDefEq ([(x,Tm A)] @ G) D (open_co_wrt_tm g (a_Var_f x))
      (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
  shows "scope_tm 1 0 a" "scope_tm 1 0 b"
proof -
  from all obtain x where e: "AnnDefEq ([(x,Tm A)] @ G) D (open_co_wrt_tm g (a_Var_f x))
      (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    by (rule cofinite_witness) blast
  from scope_ann_eq[OF e] show "scope_tm 1 0 a" "scope_tm 1 0 b" by simp_all
qed

lemma code_pi_intro:
  assumes dom: "ann_code_eq A C"
    and bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
       ann_code_eq (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm D (a_Var_f x))"
    and sc: "scope_tm 1 0 B" "scope_tm 1 0 D"
  shows "ann_code_eq (a_Pi r A B) (a_Pi r C D)"
proof (unfold ann_code_eq_def compile_eq_def, intro allI)
  fix d f
  have args: "db_join (db_tm d f (erase_tm A)) (db_tm d f (erase_tm C))"
    using dom unfolding ann_code_eq_def compile_eq_def by blast
  from db_join_app[OF db_join_app[OF db_join_refl args] ann_code_db_abs[OF bod sc, of d f]]
  show "db_join (db_tm d f (erase_tm (a_Pi r A B))) (db_tm d f (erase_tm (a_Pi r C D)))"
    by (simp only: erase_tm.simps db_tm.simps)
qed

lemma code_cpi_intro:
  assumes pq: "ann_code_iso p q" and AB: "ann_code_eq A B"
  shows "ann_code_eq (a_CPi p A) (a_CPi q B)"
proof (unfold ann_code_eq_def compile_eq_def, intro allI)
  fix d f
  obtain a b T where p: "p = Eq a b T" by (cases p) auto
  obtain c e U where q: "q = Eq c e U" by (cases q) auto
  have a: "db_join (db_tm d f (erase_tm a)) (db_tm d f (erase_tm c))"
    and b: "db_join (db_tm d f (erase_tm b)) (db_tm d f (erase_tm e))"
    and T: "db_join (db_tm d f (erase_tm T)) (db_tm d f (erase_tm U))"
    and B: "db_join (db_tm d f (erase_tm A)) (db_tm d f (erase_tm B))"
    using pq AB unfolding p q ann_code_iso.simps ann_code_eq_def compile_eq_def by blast+
  from db_join_app[OF db_join_app[OF db_join_app[OF db_join_app[OF db_join_refl a] b] T] B]
  show "db_join (db_tm d f (erase_tm (a_CPi p A))) (db_tm d f (erase_tm (a_CPi q B)))"
    by (simp only: p q erase_tm.simps erase_constraint.simps db_tm.simps db_prop.simps)
qed

lemma code_pi_inv:
  assumes e: "ann_code_eq (a_Pi r A B) (a_Pi r C D)"
  shows "ann_code_eq A C"
    "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm B)))
             (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm D)))"
proof -
  have t: "compile_eq (a_Pi r (erase_tm A) (erase_tm B)) (a_Pi r (erase_tm C) (erase_tm D))"
    using e by (simp add: ann_code_eq_def)
  from compile_pi_parts(2)[OF t] show "ann_code_eq A C" by (simp add: ann_code_eq_def)
  show "db_join (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm B)))
             (Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm D)))"
    by (rule compile_pi_parts(3)[OF t])
qed

lemma code_cpi_inv:
  assumes E: "ann_code_eq (a_CPi p A) (a_CPi q B)"
  shows "ann_code_iso p q" "ann_code_eq A B"
proof -
  obtain a b T where p: "p = Eq a b T" by (cases p) auto
  obtain c e U where q: "q = Eq c e U" by (cases q) auto
  have e: "compile_eq (a_CPi (Eq (erase_tm a) (erase_tm b) (erase_tm T)) (erase_tm A))
    (a_CPi (Eq (erase_tm c) (erase_tm e) (erase_tm U)) (erase_tm B))"
    using E unfolding p q by (simp add: ann_code_eq_def)
  from compile_cpi_parts[OF e] show "ann_code_iso p q" "ann_code_eq A B"
    by (simp_all add: p q ann_code_eq_def)
qed

lemma code_pi_subst:
  assumes E: "ann_code_eq (a_Pi r A B) (a_Pi r C D)"
    and arg: "ann_code_eq a b" and sc: "scope_tm 0 0 a" "scope_tm 0 0 b"
  shows "ann_code_eq (open_tm_wrt_tm B a) (open_tm_wrt_tm D b)"
proof (unfold ann_code_eq_def compile_eq_def, intro allI)
  fix d f
  let ?B = "Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm B))"
  let ?D = "Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm D))"
  have J: "db_join (?B \<degree> db_tm d f (erase_tm a)) (?D \<degree> db_tm d f (erase_tm b))"
    using code_pi_inv(2)[OF E] arg by (auto simp: ann_code_eq_def compile_eq_def intro: db_join_app)
  have "\<And>t u. scope_tm 0 0 u \<Longrightarrow>
      (Abs (db_tm (Suc d) (Suc \<circ> f) t) \<degree> db_tm d f u)
       \<rightarrow>\<^sub>\<beta>\<^sup>* db_tm d f (open_tm_wrt_tm t u)"
    by (auto intro: r_into_rtranclp db_tm_beta)
  note core = this
  have l: "db_join (?B \<degree> db_tm d f (erase_tm a)) (db_tm d f (open_tm_wrt_tm (erase_tm B) (erase_tm a)))"
    by (rule db_join_step[OF core[OF scope_erase_tm[OF sc(1)]]])
  have r: "db_join (?D \<degree> db_tm d f (erase_tm b)) (db_tm d f (open_tm_wrt_tm (erase_tm D) (erase_tm b)))"
    by (rule db_join_step[OF core[OF scope_erase_tm[OF sc(2)]]])
  from db_join_trans[OF db_join_trans[OF db_join_sym[OF l] J] r]
  show "db_join (db_tm d f (erase_tm (open_tm_wrt_tm B a)))
                (db_tm d f (erase_tm (open_tm_wrt_tm D b)))" by simp
qed

lemma code_ann_prop:
  "AnnPropWff G p \<Longrightarrow> True"
  and code_ann_typing: "AnnTyping G a A \<Longrightarrow> True"
  and code_ann_iso: "AnnIso G D g p q \<Longrightarrow> code_env G D \<longrightarrow> ann_code_iso p q"
  and code_ann_eq: "AnnDefEq G D g a b \<Longrightarrow> code_env G D \<longrightarrow> ann_code_eq a b"
  and code_ann_ctx: "AnnCtx G \<Longrightarrow> True"
  and code_ann_sig: "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 r)
  show ?case
  proof (intro impI)
    assume env: "code_env G D"
    have raw: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Tm A1)] @ G) D
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
      using An_PiCong.IH(2) by blast
    have same: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using An_PiCong.hyps by blast
    have dom: "ann_code_eq A1 A2" using An_PiCong.IH(1) env by blast
    have bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ann_code_eq (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| L"
      have E: "code_env ([(x,Tm A1)] @ G) D" by (rule code_env_tm[OF env])
      have "\<forall>x. x |\<notin>| L \<longrightarrow> (code_env ([(x,Tm A1)] @ G) D \<longrightarrow>
          ann_code_eq (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)))"
        using An_PiCong.IH(2) by blast
      then show "ann_code_eq (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
        using x E by blast
    qed
    have "ann_code_eq (a_Pi r A1 B1) (a_Pi r A2 B2)"
      by (rule code_pi_intro[OF dom bod defeq_bodies_scoped[OF raw]])
    moreover have "erase_tm B3 = erase_tm B2" by (rule erase_casted_term_body[OF same])
    ultimately show "ann_code_eq (a_Pi r A1 B1) (a_Pi r A2 B3)" by (simp add: ann_code_eq_def)
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 r B)
  show ?case
  proof (intro impI)
    assume env: "code_env G D"
    have raw: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnDefEq ([(x,Tm A1)] @ G) D
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
      using An_AbsCong.IH(2) by blast
    have same: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using An_AbsCong.hyps by blast
    have bod: "\<forall>x. x |\<notin>| L \<longrightarrow>
      ann_code_eq (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| L"
      have E: "code_env ([(x,Tm A1)] @ G) D" by (rule code_env_tm[OF env])
      have "\<forall>x. x |\<notin>| L \<longrightarrow> (code_env ([(x,Tm A1)] @ G) D \<longrightarrow>
          ann_code_eq (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)))"
        using An_AbsCong.IH(2) by blast
      then show "ann_code_eq (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
        using x E by blast
    qed
    have "ann_code_eq (a_Abs r A1 b1) (a_Abs r A2 b2)"
      using ann_code_db_abs[OF bod defeq_bodies_scoped[OF raw]]
      by (simp add: ann_code_eq_def compile_eq_def)
    moreover have "erase_tm b3 = erase_tm b2" by (rule erase_casted_term_body[OF same])
    ultimately show "ann_code_eq (a_Abs r A1 b1) (a_Abs r A2 b3)" by (simp add: ann_code_eq_def)
  qed
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  show ?case
  proof (intro impI)
    assume env: "code_env G D"
    have same: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1))"
      using An_CPiCong env by blast
    have dom: "ann_code_iso p q" using An_CPiCong env by blast
    obtain x where x: "x |\<notin>| L |\<union>| D" using fresh_name by blast
    have E: "code_env ([(x,Co p)] @ G) D" by (rule code_env_co[OF env]) (use x in simp)
    have xl: "x |\<notin>| L" using x by simp
    have bod: "ann_code_eq (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
      using An_CPiCong.IH(2) E xl by blast
    then have bb: "ann_code_eq B1 B2" by (simp add: ann_code_eq_def)
    from code_cpi_intro[OF dom bb] erase_casted_co_body[OF same] show "ann_code_eq (a_CPi p B1) (a_CPi q B3)"
      by (simp add: ann_code_eq_def)
  qed
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro impI)
    assume env: "code_env G D"
    have same: "\<forall>x. x |\<notin>| L \<longrightarrow>
      open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))"
      using An_CAbsCong env by blast
    obtain x where x: "x |\<notin>| L |\<union>| D" using fresh_name by blast
    have E: "code_env ([(x,Co p)] @ G) D" by (rule code_env_co[OF env]) (use x in simp)
    have xl: "x |\<notin>| L" using x by simp
    have bod: "ann_code_eq (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
      using An_CAbsCong.IH(2) E xl by blast
    from bod erase_casted_co_body[OF same] show "ann_code_eq (a_CAbs p a1) (a_CAbs q a3)"
      by (simp add: ann_code_eq_def compile_eq_def)
  qed
next
  case An_PiSnd
  then show ?case by (fastforce intro: code_pi_subst dest: scope_ann_typing)
next
  case An_Beta
  then show ?case unfolding ann_code_eq_def by (blast intro: compile_beta)
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 r A B g3)
  then show ?case
    by (cases r) (auto simp: ann_code_eq_def intro: compile_eq_app)+
next
  case An_CAppCong
  then show ?case by (simp add: ann_code_eq_def compile_eq_def)
next
  case An_PropCong
  then show ?case by (auto)
next
  case An_CPiFst
  then show ?case by (blast intro: code_cpi_inv(1))
next
  case An_IsoSym
  then show ?case by (blast intro: ann_code_iso_sym)
next
  case An_IsoConv
  then show ?case by (auto simp: ann_code_eq_def)
next
  case An_Assn
  then show ?case unfolding code_env_def by blast
next
  case An_Refl
  then show ?case by (simp)
next
  case An_EraseEq
  then show ?case by (simp add: ann_code_eq_def)
next
  case An_Sym
  then show ?case by (blast intro: ann_code_eq_sym)
next
  case An_Trans
  then show ?case by (blast intro: ann_code_eq_trans)
next
  case An_PiFst
  then show ?case by (blast intro: code_pi_inv(1))
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro impI)
    assume env: "code_env G D"
    have E: "ann_code_eq (a_CPi (Eq a a' A) B1) (a_CPi (Eq b b' B) B2)"
      using An_CPiSnd.IH(1) env by blast
    from code_cpi_inv(2)[OF E] show "ann_code_eq (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)"
      by (simp add: ann_code_eq_def)
  qed
next
  case An_Cast
  then show ?case by (auto intro: ann_code_eq_sym ann_code_eq_trans)
next
  case An_IsoSnd
  then show ?case by (auto)
qed simp_all

lemma good_code_env:
  assumes G: "AnnGood G D"
  shows "code_env G D"
proof (unfold code_env_def, intro allI impI)
  fix c a b A assume a: "(c,Co (Eq a b A)) \<in> set G" and D: "c |\<in>| D"
  have "(c,Co (Eq (erase_tm a) (erase_tm b) (erase_tm A))) \<in> set (erase_context G)"
    using a by (force simp: erase_context_def)
  with D G obtain t where "Par (erase_context G) D (erase_tm a) t"
    "Par (erase_context G) D (erase_tm b) t"
    unfolding AnnGood_def Good_def by blast
  from compile_par[OF this(1)] compile_par[OF this(2)] show "ann_code_eq a b"
    unfolding ann_code_eq_def by (blast intro: compile_eq_trans compile_eq_sym)
qed

fun type_head :: "tm \<Rightarrow> nat option" where
  "type_head a_Star = Some 0"
| "type_head (a_Pi r A B) = Some (if r = Rel then 1 else 2)"
| "type_head (a_CPi p A) = Some 3"
| "type_head _ = None"

lemma code_head_spine:
  assumes H: "type_head a = Some n"
  shows "\<exists>xs. db_tm d f (erase_tm a) = db_spine (d+n) xs"
proof (cases a)
  case a_Star
  then show ?thesis using H by (intro exI[where x="[]"]) simp
next
  case (a_Pi r A B)
  then show ?thesis using H
    by (intro exI[where x="[Abs (db_tm (Suc d) (Suc \<circ> f) (erase_tm B)), db_tm d f (erase_tm A)]"]) simp
next
  case (a_CPi p A)
  obtain u v B where p: "p = Eq u v B" by (cases p) auto
  from a_CPi p H show ?thesis
    by (intro exI[where x="[db_tm d f (erase_tm A), db_tm d f (erase_tm B),
      db_tm d f (erase_tm v), db_tm d f (erase_tm u)]"]) simp
qed (use H in simp_all)


lemma code_preserves_type_head:
  assumes "AnnGood G (ctx_dom G)" "AnnDefEq G (ctx_dom G) g A B"
    "type_head A = Some n" "type_head B = Some m"
  shows "n = m"
proof -
  from code_ann_eq[OF assms(2), rule_format, OF good_code_env[OF assms(1)]]
  have "db_join (db_tm 0 id (erase_tm A)) (db_tm 0 id (erase_tm B))"
    by (simp add: ann_code_eq_def compile_eq_def)
  moreover from code_head_spine[OF assms(3), of 0 id] obtain xs where
    "db_tm 0 id (erase_tm A) = db_spine n xs" by auto
  moreover from code_head_spine[OF assms(4), of 0 id] obtain ys where
    "db_tm 0 id (erase_tm B) = db_spine m ys" by auto
  ultimately show ?thesis using db_join_spine by simp
qed


lemma value_has_type_head:
  "Value v \<Longrightarrow> AnnTyping G v T \<Longrightarrow> \<exists>n. type_head T = Some n"
  by (erule Value.cases) (auto simp: typing_pi typing_abs typing_cpi typing_cabs)

lemma value_pi_form:
  "Value v \<Longrightarrow> AnnTyping G v (a_Pi r A B) \<Longrightarrow> \<exists>U b. v = a_Abs r U b"
  by (erule Value.cases) (auto simp: typing_pi typing_abs typing_cpi typing_cabs)

lemma value_cpi_form:
  "Value v \<Longrightarrow> AnnTyping G v (a_CPi p B) \<Longrightarrow> \<exists>b. v = a_CAbs p b"
  by (erule Value.cases) (auto simp: typing_pi typing_abs typing_cpi typing_cabs)

lemma not_Rel_iff_Irrel [simp]: "(r \<noteq> Rel) = (r = Irrel)"
  by (cases r) simp_all

lemma pi_head_form:
  "type_head T = Some (if r = Rel then 1 else 2) \<Longrightarrow> \<exists>A B. T = a_Pi r A B"
  by (cases T; cases r) (auto split: if_splits)

lemma cpi_head_form:
  "type_head T = Some 3 \<Longrightarrow> \<exists>p A. T = a_CPi p A"
  by (cases T) (auto split: if_splits)


lemma app_coerced_progress:
  assumes val: "CoercedValue f" and type_fact: "AnnTyping G f (a_Pi r A B)"
    and b: "lc_tm b" and H: "AnnGood G (ctx_dom G)"
  shows "\<exists>t. head_reduction G (a_App f r b) t"
  using val
proof (cases rule: CoercedValue.cases)
  case CV
  from CV have V: "Value f" by simp
  from value_pi_form[OF V type_fact] obtain U w where f: "f = a_Abs r U w" by blast
  show ?thesis unfolding f by (rule exI, rule head_reduction.An_AppAbs[OF b V[unfolded f]])
next
  case (CC g v)
  have f: "f = a_Conv v g" and v: "Value v" using CC by simp_all
  from type_fact[unfolded f] obtain T where V: "AnnTyping G v T" and eq: "AnnDefEq G (ctx_dom G) g T (a_Pi r A B)"
    by (auto simp: typing_conv fset_of_list_map)
  from value_has_type_head[OF v V] obtain n where n: "type_head T = Some n" by blast
  have N: "n = (if r=Rel then 1 else 2)"
    by (rule code_preserves_type_head[OF H eq n]) simp
  from pi_head_form[OF n[unfolded N]] obtain U W where T: "T = a_Pi r U W" by blast
  show ?thesis unfolding f by (rule exI, rule head_reduction.An_Push[OF v eq[unfolded T] refl refl])
qed


lemma capp_coerced_progress:
  assumes val: "CoercedValue f" and type_fact: "AnnTyping G f (a_CPi p B)"
    and h: "lc_co h" and H: "AnnGood G (ctx_dom G)"
  shows "\<exists>t. head_reduction G (a_CApp f h) t"
  using val
proof (cases rule: CoercedValue.cases)
  case CV
  from CV have V: "Value f" by simp
  from value_cpi_form[OF V type_fact] obtain b where b: "f=a_CAbs p b" by blast
  have scp: "lc_constraint p" and scb: "lc_tm (a_CAbs p b)"
    using scope_ann_typing[OF type_fact[unfolded b]] by (auto intro: scope_lc)
  show ?thesis unfolding b by (rule exI, rule head_reduction.An_CAppCAbs[OF scp scb h])
next
  case (CC g v)
  have f: "f = a_Conv v g" and v: "Value v" using CC by simp_all
  from type_fact[unfolded f] obtain T where V: "AnnTyping G v T" and eq: "AnnDefEq G (ctx_dom G) g T (a_CPi p B)"
    by (auto simp: typing_conv fset_of_list_map)
  from value_has_type_head[OF v V] obtain n where n: "type_head T = Some n" by blast
  have N: "n = 3" by (rule code_preserves_type_head[OF H eq n]) simp
  from cpi_head_form[OF n[unfolded N]] obtain q W where T: "T = a_CPi q W" by blast
  show ?thesis unfolding f by (rule exI, rule head_reduction.An_CPush[OF v eq[unfolded T] refl refl])
qed

lemma erase_app_shape:
  "erase_tm (a_App a r b) = a_App (erase_tm a) r (if r=Rel then erase_tm b else a_Bullet)"
  by (cases r) simp_all


lemma erased_by_size:
  "\<forall>t. size t = n \<longrightarrow> scope_tm 0 0 t \<longrightarrow> erased_tm (erase_tm t)"
proof (induction n rule: less_induct)
  case (less n)
  then have I: "size t < n \<Longrightarrow> scope_tm 0 0 t \<Longrightarrow> erased_tm (erase_tm t)" for t by blast
  have I_tm: "size b < n \<Longrightarrow> scope_tm 1 0 b \<Longrightarrow>
        erased_tm (open_tm_wrt_tm (erase_tm b) (a_Var_f x))" for b x
  proof -
    assume a: "size b < n" "scope_tm 1 0 b"
    have "erased_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
      by (rule I) (use a in simp_all)
    then show ?thesis by simp
  qed
  have I_co: "size b < n \<Longrightarrow> scope_tm 0 1 b \<Longrightarrow>
        erased_tm (open_tm_wrt_co (erase_tm b) (g_Var_f x))" for b x
  proof -
    assume a: "size b < n" "scope_tm 0 1 b"
    have "erased_tm (erase_tm (open_tm_wrt_co b (g_Var_f x)))"
      by (rule I) (use a in simp_all)
    moreover have "scope_tm 0 0 (erase_tm b)" by (rule scope_erase_tm[OF a(2)])
    ultimately show ?thesis by (simp add: scope_open_co_id_tm)
  qed
  show ?case
  proof (intro allI impI)
    fix t assume t: "size t = n" "scope_tm 0 0 t"
    show "erased_tm (erase_tm t)"
    proof (cases t)
      case (a_Abs r A b)
      have u: "size b < n" "scope_tm 1 0 b" using t a_Abs by simp_all
      have "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_tm (erase_tm b) (a_Var_f x))" using I_tm[OF u] by blast
      from erased_a_Abs[OF this, where rho=r] a_Abs show ?thesis by simp
    next
      case (a_UAbs r b)
      have u: "size b < n" "scope_tm 1 0 b" using t a_UAbs by simp_all
      have "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_tm (erase_tm b) (a_Var_f x))" using I_tm[OF u] by blast
      from erased_a_Abs[OF this, where rho=r] a_UAbs show ?thesis by simp
    next
      case (a_Pi r A B)
      have u: "size B < n" "scope_tm 1 0 B" using t a_Pi by simp_all
      have a: "erased_tm (erase_tm A)" by (rule I) (use t a_Pi in simp_all)
      have b: "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_tm (erase_tm B) (a_Var_f x))" using I_tm[OF u] by blast
      from erased_a_Pi[OF a b, where rho=r] a_Pi show ?thesis by simp
    next
      case (a_CPi p B)
      obtain a b A where p: "p = Eq a b A" by (cases p) auto
      have u: "size B < n" "scope_tm 0 1 B" using t a_CPi by simp_all
      have a: "erased_tm (erase_tm a)" and b: "erased_tm (erase_tm b)" and A: "erased_tm (erase_tm A)"
        by (rule I; use t a_CPi p in \<open>simp add: less_Suc_eq_le\<close>)+
      have B: "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_co (erase_tm B) (g_Var_f x))" using I_co[OF u] by blast
      from erased_a_CPi[OF a b A B] a_CPi p show ?thesis by simp
    next
      case (a_CAbs p b)
      have u: "size b < n" "scope_tm 0 1 b" using t a_CAbs by simp_all
      have "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_co (erase_tm b) (g_Var_f x))" using I_co[OF u] by blast
      from erased_a_CAbs[OF this] a_CAbs show ?thesis by simp
    next
      case (a_UCAbs b)
      have u: "size b < n" "scope_tm 0 1 b" using t a_UCAbs by simp_all
      have "\<forall>x. x |\<notin>| {||} \<longrightarrow>
        erased_tm (open_tm_wrt_co (erase_tm b) (g_Var_f x))" using I_co[OF u] by blast
      from erased_a_CAbs[OF this] a_UCAbs show ?thesis by simp
    next
      case (a_App a r b)
      have a: "erased_tm (erase_tm a)" and b: "erased_tm (erase_tm b)"
        by (rule I; use t a_App in \<open>simp add: less_Suc_eq_le\<close>)+
      from a b a_App show ?thesis by (cases r) (simp_all add: erased_a_App erased_a_Bullet)
    qed (use t I in \<open>auto simp: less_Suc_eq_le intro: erased_tm.intros\<close>)+
  qed
qed


lemma erased_scoped:
  "scope_tm 0 0 t \<Longrightarrow> erased_tm (erase_tm t)"
  using erased_by_size by blast


lemma par_recontextual:
  "Par G D a b \<Longrightarrow> \<forall>H E. Par H E a b"
  and multi_par_recontextual_aux: "MultiPar G D a b \<Longrightarrow> True"
  and joins_recontextual_aux: "joins G D a b \<Longrightarrow> True"
proof (induction rule: Par_MultiPar_joins.inducts)
  case Par_Refl
  then show ?case by (blast intro: Par_MultiPar_joins.Par_Refl)
next
  case Par_Beta
  then show ?case by (blast intro: Par_MultiPar_joins.Par_Beta)
next
  case Par_App
  then show ?case by (blast intro: Par_MultiPar_joins.Par_App)
next
  case Par_CBeta
  then show ?case by (blast intro: Par_MultiPar_joins.Par_CBeta)
next
  case Par_CApp
  then show ?case by (blast intro: Par_MultiPar_joins.Par_CApp)
next
  case (Par_Abs L G D a a' r)
  then show ?case by (blast intro: Par_MultiPar_joins.Par_Abs[where L=L])
next
  case (Par_Pi G D A A' L B B' r)
  then show ?case by (blast intro: Par_MultiPar_joins.Par_Pi[where L=L])
next
  case (Par_CAbs L G D a a')
  then show ?case by (blast intro: Par_MultiPar_joins.Par_CAbs[where L=L])
next
  case (Par_CPi G D A A' B B' L a a' T T')
  then show ?case by (blast intro: Par_MultiPar_joins.Par_CPi[where L=L])
next
  case Par_Axiom
  then show ?case by (blast intro: Par_MultiPar_joins.Par_Axiom)
qed simp_all


lemma ann_good_cons_tm:
  assumes G: "AnnGood G (ctx_dom G)" and A: "erased_tm (erase_tm A)"
  shows "AnnGood ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G))"
proof -
  let ?H = "((x,Tm A)#G)"
  from G have S: "erased_context (erase_context G)"
    by (simp add: AnnGood_def Good_def)
  have S': "erased_context (erase_context ?H)"
    using S A by (simp add: erased_context_def erase_context_def erased_Tm)
  have dom: "ctx_dom (erase_context G) = ctx_dom G"
    by (simp add: erase_context_def map_map comp_def split_beta)
  have all: "\<forall>c a b T. (c,Co (Eq a b T)) \<in> set (erase_context ?H) \<longrightarrow> c |\<in>| ctx_dom ?H \<longrightarrow>
      (\<exists>v. Par (erase_context ?H) (ctx_dom ?H) a v \<and> Par (erase_context ?H) (ctx_dom ?H) b v)"
  proof (intro allI impI)
    fix c a b T
    assume "(c,Co (Eq a b T)) \<in> set (erase_context ?H)"
    then have m: "(c,Co (Eq a b T)) \<in> set (erase_context G)" by (simp add: erase_context_def)
    have "c |\<in>| ctx_dom G" using binds_in_ctx_dom[OF m] dom by simp
    from G m this obtain v where v: "Par (erase_context G) (ctx_dom G) a v" "Par (erase_context G) (ctx_dom G) b v"
      unfolding AnnGood_def Good_def by blast
    from par_recontextual[OF v(1)] par_recontextual[OF v(2)]
    show "\<exists>v. Par (erase_context ?H) (ctx_dom ?H) a v \<and> Par (erase_context ?H) (ctx_dom ?H) b v"
      by blast
  qed
  with S' show ?thesis by (simp add: AnnGood_def Good_def)
qed

lemma irrelevant_open_abs:
  assumes outer: "irrelevant G (ctx_dom G) (a_Abs Irrel A b)"
    and rho: "RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
    and fresh: "x |\<notin>| ctx_dom G" and A: "AnnTyping G A a_Star"
  shows "irrelevant ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) (open_tm_wrt_tm b (a_Var_f x))"
proof (unfold irrelevant_def, intro conjI allI impI)
  fix y T assume bind: "(y,Tm T) \<in> set ((x,Tm A)#G)"
  show "y |\<notin>| fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
  proof (cases "y=x")
    case True with rho show ?thesis by simp
  next
    case False
    with outer bind have b: "y |\<notin>| fv_tm_tm_tm (erase_tm b)" by (auto simp: irrelevant_def)
    have v: "y |\<notin>| fv_tm_tm_tm (a_Var_f x)" using False by simp
    from fv_open_tm_avoid[OF b v, where k=0] show ?thesis by simp
  qed
next
  have eA: "erased_tm (erase_tm A)" using scope_ann_typing[OF A] by (auto intro: erased_scoped)
  have G: "AnnGood G (ctx_dom G)" using outer by (simp add: irrelevant_def)
  from ann_good_cons_tm[OF G eA] show "AnnGood ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G))" .
qed



lemma progress_ctx_prop:
  "AnnPropWff G p \<Longrightarrow> True"
  and general_progress:
  "AnnTyping G a A \<Longrightarrow> irrelevant G (ctx_dom G) a \<Longrightarrow>
    CoercedValue a \<or> (\<exists>b. head_reduction G a b)"
  and progress_ctx_iso: "AnnIso G D g p q \<Longrightarrow> True"
  and progress_ctx_eq: "AnnDefEq G D g a b \<Longrightarrow> True"
  and progress_ctx_ctx: "AnnCtx G \<Longrightarrow> True"
  and progress_ctx_sig: "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case An_Star
  then show ?case by (auto intro: Value_Star CV)
next
  case (An_Var G x A)
  then show ?case by (auto simp: irrelevant_def)
next
  case (An_Pi L A G B r)
  have dom: "AnnTyping G A a_Star"
    using An_Pi by blast
  have bd: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using An_Pi by blast
  have t: "AnnTyping G (a_Pi r A B) a_Star"
    by (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Pi[OF bd dom])
  have "lc_tm A" "lc_tm (a_Pi r A B)"
    using scope_ann_typing[OF t] by (auto intro: scope_lc)
  then show ?case by (auto intro: CV Value_Pi)
next
  case (An_Abs G A L b B r)
  have dom: "AnnTyping G A a_Star"
    using An_Abs by blast
  have bd: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    using An_Abs by blast
  have rv: "\<forall>x. x |\<notin>| L \<longrightarrow> RhoCheck r x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
    using An_Abs by blast
  have t: "AnnTyping G (a_Abs r A b) (a_Pi r A B)"
    by (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_Abs[OF dom bd rv])
  have sc: "lc_tm A" "lc_tm (a_Abs r A b)" using scope_ann_typing[OF t] by (auto intro: scope_lc)
  show ?case
  proof (cases r)
    case Rel with sc show ?thesis by (auto intro: CV Value_AbsRel)
  next
    case Irrel
    have body: "\<forall>x. x |\<notin>| L |\<union>| ctx_dom G \<longrightarrow>
      CoercedValue (open_tm_wrt_tm b (a_Var_f x)) \<or>
        (\<exists>u. head_reduction ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) u)"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| L |\<union>| ctx_dom G"
      have fresh: "x |\<notin>| ctx_dom G" and outside: "x |\<notin>| L" using x by simp_all
      have rho: "RhoCheck Irrel x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))"
        using An_Abs.hyps Irrel outside by blast
      have "irrelevant ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) (open_tm_wrt_tm b (a_Var_f x))"
        using An_Abs.prems Irrel irrelevant_open_abs[OF _ rho fresh An_Abs.hyps(1)] by simp
      from this outside An_Abs.IH show "CoercedValue (open_tm_wrt_tm b (a_Var_f x)) \<or>
        (\<exists>u. head_reduction ([(x,Tm A)] @ G) (open_tm_wrt_tm b (a_Var_f x)) u)"
        by simp
    qed
    from progress_bind_irrel[OF An_Abs.hyps(1) body] Irrel show ?thesis by simp
  qed
next
  case (An_App G f r A B a)
  have aa: "lc_tm a" using scope_ann_typing[OF An_App.hyps(2)] by (auto intro: scope_lc)
  have "irrelevant G (ctx_dom G) f"
    using An_App.prems by (cases r) (auto simp: irrelevant_def)
  from An_App.IH(1)[OF this] show ?case
  proof
    assume "CoercedValue f"
    moreover have "AnnGood G (ctx_dom G)" using An_App.prems by (simp add: irrelevant_def)
    ultimately show ?thesis using app_coerced_progress[OF _ An_App.hyps(1) aa] by blast
  next
    assume "\<exists>u. head_reduction G f u"
    then show ?thesis using aa by (auto intro: head_reduction.An_AppLeft)
  qed
next
  case (An_Conv G a A g B)
  have lc: "lc_co g" using scope_ann_eq[OF An_Conv.hyps(2)] by (auto intro: scope_lc)
  have "irrelevant G (ctx_dom G) a" using An_Conv.prems by (simp add: irrelevant_def)
  from An_Conv.IH(1)[OF this] show ?case
  proof
    assume "CoercedValue a"
    then show ?thesis using lc by (cases rule: CoercedValue.cases) (auto intro: CC head_reduction.An_Combine)
  next
    assume "\<exists>u. head_reduction G a u"
    then show ?thesis using lc by (auto intro: head_reduction.An_ConvTerm)
  qed
next
  case (An_CPi G p L B)
  have dom: "AnnPropWff G p"
    using An_CPi by blast
  have bd: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Co p)] @ G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using An_CPi by blast
  have t: "AnnTyping G (a_CPi p B) a_Star"
    by (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CPi[OF dom bd])
  have "lc_constraint p" "lc_tm (a_CPi p B)" using scope_ann_typing[OF t] by (auto intro: scope_lc)
  then show ?case by (auto intro: CV Value_CPi)
next
  case (An_CAbs G p L b B)
  have dom: "AnnPropWff G p"
    using An_CAbs by blast
  have bd: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ([(x,Co p)] @ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    using An_CAbs by blast
  have t: "AnnTyping G (a_CAbs p b) (a_CPi p B)"
    by (rule AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.An_CAbs[OF dom bd])
  have "lc_constraint p" "lc_tm (a_CAbs p b)" using scope_ann_typing[OF t] by (auto intro: scope_lc)
  then show ?case by (auto intro: CV Value_CAbs)
next
  case (An_CApp G f a b A B g)
  have lc: "lc_co g" using scope_ann_eq[OF An_CApp.hyps(2)] by (auto intro: scope_lc)
  have "irrelevant G (ctx_dom G) f" using An_CApp.prems by (simp add: irrelevant_def)
  from An_CApp.IH(1)[OF this] show ?case
  proof
    assume "CoercedValue f"
    moreover have "AnnGood G (ctx_dom G)" using An_CApp.prems by (simp add: irrelevant_def)
    ultimately show ?thesis using capp_coerced_progress[OF _ An_CApp.hyps(1) lc] by blast
  next
    assume "\<exists>u. head_reduction G f u"
    then show ?thesis using lc by (auto intro: head_reduction.An_CAppLeft)
  qed
next
  case An_Fam
  then show ?case by (blast intro: head_reduction.An_Axiom)
qed simp_all

theorem progress:
 "irrelevant G (ctx_dom G) a \<Longrightarrow> AnnTyping G a A \<Longrightarrow>
  CoercedValue a \<or> (\<exists>a'. head_reduction G a a')"
proof -
  assume I: "irrelevant G (ctx_dom G) a" and T: "AnnTyping G a A"
  from general_progress[OF T I] show "CoercedValue a \<or> (\<exists>a'. head_reduction G a a')" .
qed

end
