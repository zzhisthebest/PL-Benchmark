theory Task
  imports Main "HOL-Library.FSet"
  keywords "inductive_rules" :: thy_decl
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

text \<open>
  Isabelle2025 fails to derive the induction rule automatically when the
  introduction rule has the redundant premise True. Use the same inductive
  definition and introduction rules, and derive induction from the cases rule.
\<close>

ML \<open>
  val _ =
    Outer_Syntax.local_theory \<^command_keyword>\<open>inductive_rules\<close>
      "define an inductive predicate and derive its introduction and elimination rules"
      (Parse.vars -- (\<^keyword>\<open>where\<close> |-- Parse_Spec.multi_specs)
        >> (fn (predicates, rules) => fn lthy =>
          let
            val ((variables, specifications), _) =
              Specification.read_multi_specs predicates rules
                (Proof_Context.set_mode Proof_Context.mode_abbrev lthy)
          in
            lthy
            |> Inductive.add_inductive
                {quiet_mode = false, verbose = true, alt_name = Binding.empty,
                 coind = false, no_elim = false, no_ind = true, skip_mono = false}
                variables [] specifications []
            |> snd
          end))
\<close>

inductive_rules RhoCheck :: "relflag \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  Rho_Rel: "True \<Longrightarrow> RhoCheck Rel x A"
| Rho_IrrRel: "(\<not> (x |\<in>| (fv_tm_tm_tm A))) \<Longrightarrow> RhoCheck Irrel x A"

lemma RhoCheck_induct [consumes 1, case_names Rho_Rel Rho_IrrRel]:
  assumes "RhoCheck r x A"
    and "\<And>x A. True \<Longrightarrow> P Rel x A"
    and "\<And>x A. \<not> (x |\<in>| fv_tm_tm_tm A) \<Longrightarrow> P Irrel x A"
  shows "P r x A"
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

lemma AnnTyping_FixTy: "AnnTyping [] FixTy a_Star"
proof -
  have star: "AnnTyping [] a_Star a_Star" by (intro An_Star An_Empty)
  have ctx: "AnnCtx [(x, Tm a_Star)]" for x
    using An_ConsTm[OF An_Empty star, of x] by simp
  have var: "AnnTyping [(x, Tm a_Star)] (a_Var_f x) a_Star" for x
    by (rule An_Var[OF ctx]) simp
  have extended: "AnnTyping ((y, Tm A) # [(x, Tm a_Star)]) (a_Var_f x) a_Star"
    if "AnnTyping [(x, Tm a_Star)] A a_Star" "y \<noteq> x" for A x y
    using that by (auto intro!: An_Var An_ConsTm[simplified] ctx)
  have inner: "AnnTyping [(x, Tm a_Star)] (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star" for x
    by (rule An_Pi[where L="{|x|}"]) (auto intro: extended var)
  have body: "AnnTyping [(x, Tm a_Star)]
      (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)) a_Star" for x
    by (rule An_Pi[where L="{|x|}"]) (auto intro: extended inner)
  show ?thesis unfolding FixTy_def by (rule An_Pi[where L="{||}"]) (simp_all add: body star)
qed

lemma AnnTyping_Fix: "AnnTyping G (a_Fam Fix) FixTy" if "AnnCtx G"
  by (rule An_Fam[OF that _ AnnTyping_FixTy, where a=FixDef]) (simp add: an_toplevel_def)

inductive_cases AnnTyping_StarE: "AnnTyping G a_Star T"
  and AnnTyping_VarE: "AnnTyping G (a_Var_f x) T"
  and AnnTyping_AppE: "AnnTyping G (a_App f rho a) T"
  and AnnTyping_ConvE: "AnnTyping G (a_Conv a g) T"
  and AnnTyping_FamE: "AnnTyping G (a_Fam k) T"
  and AnnDefEq_ReflE: "AnnDefEq G D (g_Refl a) A B"

subsection \<open>Inference with scoped coercion variables and explicit equality evidence\<close>

fun rename_tm_names :: "(nat \<Rightarrow> nat) \<Rightarrow> tm \<Rightarrow> tm"
and rename_brs_names :: "(nat \<Rightarrow> nat) \<Rightarrow> brs \<Rightarrow> brs"
and rename_co_names :: "(nat \<Rightarrow> nat) \<Rightarrow> co \<Rightarrow> co"
and rename_constraint_names :: "(nat \<Rightarrow> nat) \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "rename_tm_names f a_Star = a_Star"
| "rename_tm_names f (a_Var_b i) = a_Var_b i"
| "rename_tm_names f (a_Var_f i) = a_Var_f (f i)"
| "rename_tm_names f (a_Abs rho a b) = a_Abs rho (rename_tm_names f a) (rename_tm_names f b)"
| "rename_tm_names f (a_UAbs rho a) = a_UAbs rho (rename_tm_names f a)"
| "rename_tm_names f (a_App a rho b) = a_App (rename_tm_names f a) rho (rename_tm_names f b)"
| "rename_tm_names f (a_Fam i) = a_Fam i"
| "rename_tm_names f (a_Const i) = a_Const i"
| "rename_tm_names f (a_Pi rho a b) = a_Pi rho (rename_tm_names f a) (rename_tm_names f b)"
| "rename_tm_names f (a_Conv a g) = a_Conv (rename_tm_names f a) (rename_co_names f g)"
| "rename_tm_names f (a_CPi phi a) = a_CPi (rename_constraint_names f phi) (rename_tm_names f a)"
| "rename_tm_names f (a_CAbs phi a) = a_CAbs (rename_constraint_names f phi) (rename_tm_names f a)"
| "rename_tm_names f (a_UCAbs a) = a_UCAbs (rename_tm_names f a)"
| "rename_tm_names f (a_CApp a g) = a_CApp (rename_tm_names f a) (rename_co_names f g)"
| "rename_tm_names f a_Bullet = a_Bullet"
| "rename_tm_names f (a_DataCon i) = a_DataCon i"
| "rename_tm_names f (a_Case a bs) = a_Case (rename_tm_names f a) (rename_brs_names f bs)"
| "rename_brs_names f br_None = br_None"
| "rename_brs_names f (br_One i a bs) = br_One i (rename_tm_names f a) (rename_brs_names f bs)"
| "rename_co_names f g_Triv = g_Triv"
| "rename_co_names f (g_Var_b i) = g_Var_b i"
| "rename_co_names f (g_Var_f i) = g_Var_f (f i)"
| "rename_co_names f (g_Beta a b) = g_Beta (rename_tm_names f a) (rename_tm_names f b)"
| "rename_co_names f (g_Refl a) = g_Refl (rename_tm_names f a)"
| "rename_co_names f (g_Refl2 a b g) = g_Refl2 (rename_tm_names f a) (rename_tm_names f b) (rename_co_names f g)"
| "rename_co_names f (g_Sym g) = g_Sym (rename_co_names f g)"
| "rename_co_names f (g_Trans g h) = g_Trans (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_PiCong rho g h) = g_PiCong rho (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_AbsCong rho g h) = g_AbsCong rho (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_AppCong g rho h) = g_AppCong (rename_co_names f g) rho (rename_co_names f h)"
| "rename_co_names f (g_PiFst g) = g_PiFst (rename_co_names f g)"
| "rename_co_names f (g_CPiFst g) = g_CPiFst (rename_co_names f g)"
| "rename_co_names f (g_IsoSnd g) = g_IsoSnd (rename_co_names f g)"
| "rename_co_names f (g_PiSnd g h) = g_PiSnd (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_CPiCong g h) = g_CPiCong (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_CAbsCong g h j) = g_CAbsCong (rename_co_names f g) (rename_co_names f h) (rename_co_names f j)"
| "rename_co_names f (g_CAppCong g h j) = g_CAppCong (rename_co_names f g) (rename_co_names f h) (rename_co_names f j)"
| "rename_co_names f (g_CPiSnd g h j) = g_CPiSnd (rename_co_names f g) (rename_co_names f h) (rename_co_names f j)"
| "rename_co_names f (g_Cast g h) = g_Cast (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_EqCong g a h) = g_EqCong (rename_co_names f g) (rename_tm_names f a) (rename_co_names f h)"
| "rename_co_names f (g_IsoConv phi psi g) = g_IsoConv (rename_constraint_names f phi) (rename_constraint_names f psi) (rename_co_names f g)"
| "rename_co_names f (g_Eta a) = g_Eta (rename_tm_names f a)"
| "rename_co_names f (g_Left g h) = g_Left (rename_co_names f g) (rename_co_names f h)"
| "rename_co_names f (g_Right g h) = g_Right (rename_co_names f g) (rename_co_names f h)"
| "rename_constraint_names f (Eq a b A) = Eq (rename_tm_names f a) (rename_tm_names f b) (rename_tm_names f A)"

fun close_tm_name :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_brs_name :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_co_name :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_constraint_name :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_tm_name k x a_Star = a_Star"
| "close_tm_name k x (a_Var_b i) = (if i < k then a_Var_b i else a_Var_b (Suc i))"
| "close_tm_name k x (a_Var_f i) = (if i = x then a_Var_b k else a_Var_f i)"
| "close_tm_name k x (a_Abs rho a b) = a_Abs rho (close_tm_name k x a) (close_tm_name (Suc k) x b)"
| "close_tm_name k x (a_UAbs rho a) = a_UAbs rho (close_tm_name (Suc k) x a)"
| "close_tm_name k x (a_App a rho b) = a_App (close_tm_name k x a) rho (close_tm_name k x b)"
| "close_tm_name k x (a_Fam i) = a_Fam i"
| "close_tm_name k x (a_Const i) = a_Const i"
| "close_tm_name k x (a_Pi rho a b) = a_Pi rho (close_tm_name k x a) (close_tm_name (Suc k) x b)"
| "close_tm_name k x (a_Conv a g) = a_Conv (close_tm_name k x a) (close_co_name k x g)"
| "close_tm_name k x (a_CPi phi a) = a_CPi (close_constraint_name k x phi) (close_tm_name k x a)"
| "close_tm_name k x (a_CAbs phi a) = a_CAbs (close_constraint_name k x phi) (close_tm_name k x a)"
| "close_tm_name k x (a_UCAbs a) = a_UCAbs (close_tm_name k x a)"
| "close_tm_name k x (a_CApp a g) = a_CApp (close_tm_name k x a) (close_co_name k x g)"
| "close_tm_name k x a_Bullet = a_Bullet"
| "close_tm_name k x (a_DataCon i) = a_DataCon i"
| "close_tm_name k x (a_Case a bs) = a_Case (close_tm_name k x a) (close_brs_name k x bs)"
| "close_brs_name k x br_None = br_None"
| "close_brs_name k x (br_One i a bs) = br_One i (close_tm_name k x a) (close_brs_name k x bs)"
| "close_co_name k x g_Triv = g_Triv"
| "close_co_name k x (g_Var_b i) = g_Var_b i"
| "close_co_name k x (g_Var_f i) = g_Var_f i"
| "close_co_name k x (g_Beta a b) = g_Beta (close_tm_name k x a) (close_tm_name k x b)"
| "close_co_name k x (g_Refl a) = g_Refl (close_tm_name k x a)"
| "close_co_name k x (g_Refl2 a b g) = g_Refl2 (close_tm_name k x a) (close_tm_name k x b) (close_co_name k x g)"
| "close_co_name k x (g_Sym g) = g_Sym (close_co_name k x g)"
| "close_co_name k x (g_Trans g h) = g_Trans (close_co_name k x g) (close_co_name k x h)"
| "close_co_name k x (g_PiCong rho g h) = g_PiCong rho (close_co_name k x g) (close_co_name (Suc k) x h)"
| "close_co_name k x (g_AbsCong rho g h) = g_AbsCong rho (close_co_name k x g) (close_co_name (Suc k) x h)"
| "close_co_name k x (g_AppCong g rho h) = g_AppCong (close_co_name k x g) rho (close_co_name k x h)"
| "close_co_name k x (g_PiFst g) = g_PiFst (close_co_name k x g)"
| "close_co_name k x (g_CPiFst g) = g_CPiFst (close_co_name k x g)"
| "close_co_name k x (g_IsoSnd g) = g_IsoSnd (close_co_name k x g)"
| "close_co_name k x (g_PiSnd g h) = g_PiSnd (close_co_name k x g) (close_co_name k x h)"
| "close_co_name k x (g_CPiCong g h) = g_CPiCong (close_co_name k x g) (close_co_name k x h)"
| "close_co_name k x (g_CAbsCong g h j) = g_CAbsCong (close_co_name k x g) (close_co_name k x h) (close_co_name k x j)"
| "close_co_name k x (g_CAppCong g h j) = g_CAppCong (close_co_name k x g) (close_co_name k x h) (close_co_name k x j)"
| "close_co_name k x (g_CPiSnd g h j) = g_CPiSnd (close_co_name k x g) (close_co_name k x h) (close_co_name k x j)"
| "close_co_name k x (g_Cast g h) = g_Cast (close_co_name k x g) (close_co_name k x h)"
| "close_co_name k x (g_EqCong g a h) = g_EqCong (close_co_name k x g) (close_tm_name k x a) (close_co_name k x h)"
| "close_co_name k x (g_IsoConv phi psi g) = g_IsoConv (close_constraint_name k x phi) (close_constraint_name k x psi) (close_co_name k x g)"
| "close_co_name k x (g_Eta a) = g_Eta (close_tm_name k x a)"
| "close_co_name k x (g_Left g h) = g_Left (close_co_name k x g) (close_co_name k x h)"
| "close_co_name k x (g_Right g h) = g_Right (close_co_name k x g) (close_co_name k x h)"
| "close_constraint_name k x (Eq a b A) = Eq (close_tm_name k x a) (close_tm_name k x b) (close_tm_name k x A)"

lemma rename_open_tm: "rename_tm_names f (open_tm_wrt_tm_rec k u t0) = open_tm_wrt_tm_rec k (rename_tm_names f u) (rename_tm_names f t0)"
and rename_open_brs: "rename_brs_names f (open_brs_wrt_tm_rec k u t1) = open_brs_wrt_tm_rec k (rename_tm_names f u) (rename_brs_names f t1)"
and rename_open_co: "rename_co_names f (open_co_wrt_tm_rec k u t2) = open_co_wrt_tm_rec k (rename_tm_names f u) (rename_co_names f t2)"
and rename_open_constraint: "rename_constraint_names f (open_constraint_wrt_tm_rec k u t3) = open_constraint_wrt_tm_rec k (rename_tm_names f u) (rename_constraint_names f t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto )

lemmas rename_open = rename_open_tm rename_open_brs rename_open_co rename_open_constraint

lemma close_open_name_tm: "x |\<notin>| fv_tm_tm_tm t0 \<Longrightarrow> close_tm_name k x (open_tm_wrt_tm_rec k (a_Var_f x) t0) = t0"
and close_open_name_brs: "x |\<notin>| fv_tm_tm_brs t1 \<Longrightarrow> close_brs_name k x (open_brs_wrt_tm_rec k (a_Var_f x) t1) = t1"
and close_open_name_co: "x |\<notin>| fv_tm_tm_co t2 \<Longrightarrow> close_co_name k x (open_co_wrt_tm_rec k (a_Var_f x) t2) = t2"
and close_open_name_constraint: "x |\<notin>| fv_tm_tm_constraint t3 \<Longrightarrow> close_constraint_name k x (open_constraint_wrt_tm_rec k (a_Var_f x) t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas close_open_name = close_open_name_tm close_open_name_brs close_open_name_co close_open_name_constraint

lemma rename_name_image_tm: "fv_tm_tm_tm (rename_tm_names f t0) = f |`| fv_tm_tm_tm t0"
and rename_name_image_brs: "fv_tm_tm_brs (rename_brs_names f t1) = f |`| fv_tm_tm_brs t1"
and rename_name_image_co: "fv_tm_tm_co (rename_co_names f t2) = f |`| fv_tm_tm_co t2"
and rename_name_image_constraint: "fv_tm_tm_constraint (rename_constraint_names f t3) = f |`| fv_tm_tm_constraint t3"
  by (induction t0 and t1 and t2 and t3
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto )

lemmas rename_name_image = rename_name_image_tm rename_name_image_brs rename_name_image_co rename_name_image_constraint

lemma rename_names_id_tm: "rename_tm_names id t0 = t0"
and rename_names_id_brs: "rename_brs_names id t1 = t1"
and rename_names_id_co: "rename_co_names id t2 = t2"
and rename_names_id_constraint: "rename_constraint_names id t3 = t3"
  by (induction t0 and t1 and t2 and t3
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto )

lemmas rename_names_id = rename_names_id_tm rename_names_id_brs rename_names_id_co rename_names_id_constraint

lemma open_fresh_size_tm: "size (open_tm_wrt_tm_rec k (a_Var_f x) t0) = size t0"
and open_fresh_size_brs: "size (open_brs_wrt_tm_rec k (a_Var_f x) t1) = size t1"
and open_fresh_size_co: "size (open_co_wrt_tm_rec k (a_Var_f x) t2) = size t2"
and open_fresh_size_constraint: "size (open_constraint_wrt_tm_rec k (a_Var_f x) t3) = size t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas open_fresh_size = open_fresh_size_tm open_fresh_size_brs open_fresh_size_co open_fresh_size_constraint

lemma fv_open_upper_tm: "fv_tm_tm_tm (open_tm_wrt_tm_rec k u t0) |\<subseteq>| fv_tm_tm_tm t0 |\<union>| fv_tm_tm_tm u"
and fv_open_upper_brs: "fv_tm_tm_brs (open_brs_wrt_tm_rec k u t1) |\<subseteq>| fv_tm_tm_brs t1 |\<union>| fv_tm_tm_tm u"
and fv_open_upper_co: "fv_tm_tm_co (open_co_wrt_tm_rec k u t2) |\<subseteq>| fv_tm_tm_co t2 |\<union>| fv_tm_tm_tm u"
and fv_open_upper_constraint: "fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t3) |\<subseteq>| fv_tm_tm_constraint t3 |\<union>| fv_tm_tm_tm u"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas fv_open_upper = fv_open_upper_tm fv_open_upper_brs fv_open_upper_co fv_open_upper_constraint

lemma fv_open_lower_tm: "fv_tm_tm_tm t0 |\<subseteq>| fv_tm_tm_tm (open_tm_wrt_tm_rec k u t0)"
and fv_open_lower_brs: "fv_tm_tm_brs t1 |\<subseteq>| fv_tm_tm_brs (open_brs_wrt_tm_rec k u t1)"
and fv_open_lower_co: "fv_tm_tm_co t2 |\<subseteq>| fv_tm_tm_co (open_co_wrt_tm_rec k u t2)"
and fv_open_lower_constraint: "fv_tm_tm_constraint t3 |\<subseteq>| fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas fv_open_lower = fv_open_lower_tm fv_open_lower_brs fv_open_lower_co fv_open_lower_constraint

lemma fv_close_name_tm: "fv_tm_tm_tm (close_tm_name k x t0) = fv_tm_tm_tm t0 |-| {|x|}"
and fv_close_name_brs: "fv_tm_tm_brs (close_brs_name k x t1) = fv_tm_tm_brs t1 |-| {|x|}"
and fv_close_name_co: "fv_tm_tm_co (close_co_name k x t2) = fv_tm_tm_co t2 |-| {|x|}"
and fv_close_name_constraint: "fv_tm_tm_constraint (close_constraint_name k x t3) = fv_tm_tm_constraint t3 |-| {|x|}"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas fv_close_name = fv_close_name_tm fv_close_name_brs fv_close_name_co fv_close_name_constraint


lemma rename_erase_tm:
  "erase_tm (rename_tm_names f a) = rename_tm_names f (erase_tm a)"
and rename_erase_brs: "erase_brs (rename_brs_names f bs) = rename_brs_names f (erase_brs bs)"
and rename_erase_co: "g = (g::co)"
and rename_erase_constraint:
  "erase_constraint (rename_constraint_names f phi) = rename_constraint_names f (erase_constraint phi)"
  apply (induction a and bs and g and phi rule: tm.induct brs.induct co.induct f_constraint.induct)
  apply auto
  subgoal for u r v by (cases r) simp_all
  done



fun free_names_tm :: "bool \<Rightarrow> tm \<Rightarrow> nat fset"
and free_names_brs :: "bool \<Rightarrow> brs \<Rightarrow> nat fset"
and free_names_co :: "bool \<Rightarrow> co \<Rightarrow> nat fset"
and free_names_constraint :: "bool \<Rightarrow> f_constraint \<Rightarrow> nat fset" where
  "free_names_tm p a_Star = {||}"
| "free_names_tm p (a_Var_b i) = {||}"
| "free_names_tm p (a_Var_f i) = (if p then {|i|} else {||})"
| "free_names_tm p (a_Abs rho a b) = free_names_tm p a |\<union>| free_names_tm p b"
| "free_names_tm p (a_UAbs rho a) = free_names_tm p a"
| "free_names_tm p (a_App a rho b) = free_names_tm p a |\<union>| free_names_tm p b"
| "free_names_tm p (a_Fam i) = {||}"
| "free_names_tm p (a_Const i) = {||}"
| "free_names_tm p (a_Pi rho a b) = free_names_tm p a |\<union>| free_names_tm p b"
| "free_names_tm p (a_Conv a g) = free_names_tm p a |\<union>| free_names_co p g"
| "free_names_tm p (a_CPi phi a) = free_names_constraint p phi |\<union>| free_names_tm p a"
| "free_names_tm p (a_CAbs phi a) = free_names_constraint p phi |\<union>| free_names_tm p a"
| "free_names_tm p (a_UCAbs a) = free_names_tm p a"
| "free_names_tm p (a_CApp a g) = free_names_tm p a |\<union>| free_names_co p g"
| "free_names_tm p a_Bullet = {||}"
| "free_names_tm p (a_DataCon i) = {||}"
| "free_names_tm p (a_Case a bs) = free_names_tm p a |\<union>| free_names_brs p bs"
| "free_names_brs p br_None = {||}"
| "free_names_brs p (br_One i a bs) = free_names_tm p a |\<union>| free_names_brs p bs"
| "free_names_co p g_Triv = {||}"
| "free_names_co p (g_Var_b i) = {||}"
| "free_names_co p (g_Var_f i) = (if p then {||} else {|i|})"
| "free_names_co p (g_Beta a b) = free_names_tm p a |\<union>| free_names_tm p b"
| "free_names_co p (g_Refl a) = free_names_tm p a"
| "free_names_co p (g_Refl2 a b g) = free_names_tm p a |\<union>| free_names_tm p b |\<union>| free_names_co p g"
| "free_names_co p (g_Sym g) = free_names_co p g"
| "free_names_co p (g_Trans g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_PiCong rho g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_AbsCong rho g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_AppCong g rho h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_PiFst g) = free_names_co p g"
| "free_names_co p (g_CPiFst g) = free_names_co p g"
| "free_names_co p (g_IsoSnd g) = free_names_co p g"
| "free_names_co p (g_PiSnd g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_CPiCong g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_CAbsCong g h j) = free_names_co p g |\<union>| free_names_co p h |\<union>| free_names_co p j"
| "free_names_co p (g_CAppCong g h j) = free_names_co p g |\<union>| free_names_co p h |\<union>| free_names_co p j"
| "free_names_co p (g_CPiSnd g h j) = free_names_co p g |\<union>| free_names_co p h |\<union>| free_names_co p j"
| "free_names_co p (g_Cast g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_EqCong g a h) = free_names_co p g |\<union>| free_names_tm p a |\<union>| free_names_co p h"
| "free_names_co p (g_IsoConv phi psi g) = free_names_constraint p phi |\<union>| free_names_constraint p psi |\<union>| free_names_co p g"
| "free_names_co p (g_Eta a) = free_names_tm p a"
| "free_names_co p (g_Left g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_co p (g_Right g h) = free_names_co p g |\<union>| free_names_co p h"
| "free_names_constraint p (Eq a b A) = free_names_tm p a |\<union>| free_names_tm p b |\<union>| free_names_tm p A"

fun close_co_in_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm"
and close_co_in_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> brs"
and close_co_in_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> co"
and close_co_in_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "close_co_in_tm k x a_Star = a_Star"
| "close_co_in_tm k x (a_Var_b i) = a_Var_b i"
| "close_co_in_tm k x (a_Var_f i) = a_Var_f i"
| "close_co_in_tm k x (a_Abs rho a b) = a_Abs rho (close_co_in_tm k x a) (close_co_in_tm k x b)"
| "close_co_in_tm k x (a_UAbs rho a) = a_UAbs rho (close_co_in_tm k x a)"
| "close_co_in_tm k x (a_App a rho b) = a_App (close_co_in_tm k x a) rho (close_co_in_tm k x b)"
| "close_co_in_tm k x (a_Fam i) = a_Fam i"
| "close_co_in_tm k x (a_Const i) = a_Const i"
| "close_co_in_tm k x (a_Pi rho a b) = a_Pi rho (close_co_in_tm k x a) (close_co_in_tm k x b)"
| "close_co_in_tm k x (a_Conv a g) = a_Conv (close_co_in_tm k x a) (close_co_in_co k x g)"
| "close_co_in_tm k x (a_CPi phi a) = a_CPi (close_co_in_constraint k x phi) (close_co_in_tm (Suc k) x a)"
| "close_co_in_tm k x (a_CAbs phi a) = a_CAbs (close_co_in_constraint k x phi) (close_co_in_tm (Suc k) x a)"
| "close_co_in_tm k x (a_UCAbs a) = a_UCAbs (close_co_in_tm (Suc k) x a)"
| "close_co_in_tm k x (a_CApp a g) = a_CApp (close_co_in_tm k x a) (close_co_in_co k x g)"
| "close_co_in_tm k x a_Bullet = a_Bullet"
| "close_co_in_tm k x (a_DataCon i) = a_DataCon i"
| "close_co_in_tm k x (a_Case a bs) = a_Case (close_co_in_tm k x a) (close_co_in_brs k x bs)"
| "close_co_in_brs k x br_None = br_None"
| "close_co_in_brs k x (br_One i a bs) = br_One i (close_co_in_tm k x a) (close_co_in_brs k x bs)"
| "close_co_in_co k x g_Triv = g_Triv"
| "close_co_in_co k x (g_Var_b i) = (if i < k then g_Var_b i else g_Var_b (Suc i))"
| "close_co_in_co k x (g_Var_f i) = (if i = x then g_Var_b k else g_Var_f i)"
| "close_co_in_co k x (g_Beta a b) = g_Beta (close_co_in_tm k x a) (close_co_in_tm k x b)"
| "close_co_in_co k x (g_Refl a) = g_Refl (close_co_in_tm k x a)"
| "close_co_in_co k x (g_Refl2 a b g) = g_Refl2 (close_co_in_tm k x a) (close_co_in_tm k x b) (close_co_in_co k x g)"
| "close_co_in_co k x (g_Sym g) = g_Sym (close_co_in_co k x g)"
| "close_co_in_co k x (g_Trans g h) = g_Trans (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_PiCong rho g h) = g_PiCong rho (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_AbsCong rho g h) = g_AbsCong rho (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_AppCong g rho h) = g_AppCong (close_co_in_co k x g) rho (close_co_in_co k x h)"
| "close_co_in_co k x (g_PiFst g) = g_PiFst (close_co_in_co k x g)"
| "close_co_in_co k x (g_CPiFst g) = g_CPiFst (close_co_in_co k x g)"
| "close_co_in_co k x (g_IsoSnd g) = g_IsoSnd (close_co_in_co k x g)"
| "close_co_in_co k x (g_PiSnd g h) = g_PiSnd (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_CPiCong g h) = g_CPiCong (close_co_in_co k x g) (close_co_in_co (Suc k) x h)"
| "close_co_in_co k x (g_CAbsCong g h j) = g_CAbsCong (close_co_in_co k x g) (close_co_in_co (Suc k) x h) (close_co_in_co k x j)"
| "close_co_in_co k x (g_CAppCong g h j) = g_CAppCong (close_co_in_co k x g) (close_co_in_co k x h) (close_co_in_co k x j)"
| "close_co_in_co k x (g_CPiSnd g h j) = g_CPiSnd (close_co_in_co k x g) (close_co_in_co k x h) (close_co_in_co k x j)"
| "close_co_in_co k x (g_Cast g h) = g_Cast (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_EqCong g a h) = g_EqCong (close_co_in_co k x g) (close_co_in_tm k x a) (close_co_in_co k x h)"
| "close_co_in_co k x (g_IsoConv phi psi g) = g_IsoConv (close_co_in_constraint k x phi) (close_co_in_constraint k x psi) (close_co_in_co k x g)"
| "close_co_in_co k x (g_Eta a) = g_Eta (close_co_in_tm k x a)"
| "close_co_in_co k x (g_Left g h) = g_Left (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_co k x (g_Right g h) = g_Right (close_co_in_co k x g) (close_co_in_co k x h)"
| "close_co_in_constraint k x (Eq a b A) = Eq (close_co_in_tm k x a) (close_co_in_tm k x b) (close_co_in_tm k x A)"

abbreviation all_tm_names where "all_tm_names t \<equiv> free_names_tm True t |\<union>| free_names_tm False t"

abbreviation all_constraint_names where "all_constraint_names t \<equiv> free_names_constraint True t |\<union>| free_names_constraint False t"

lemma free_names_term_tm: "free_names_tm True t0 = fv_tm_tm_tm t0"
and free_names_term_brs: "free_names_brs True t1 = fv_tm_tm_brs t1"
and free_names_term_co: "free_names_co True t2 = fv_tm_tm_co t2"
and free_names_term_constraint: "free_names_constraint True t3 = fv_tm_tm_constraint t3"
  by (induction t0 and t1 and t2 and t3
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto)

lemma free_rename_tm: "free_names_tm p (rename_tm_names f t0) = f |`| free_names_tm p t0"
and free_rename_brs: "free_names_brs p (rename_brs_names f t1) = f |`| free_names_brs p t1"
and free_rename_co: "free_names_co p (rename_co_names f t2) = f |`| free_names_co p t2"
and free_rename_constraint: "free_names_constraint p (rename_constraint_names f t3) = f |`| free_names_constraint p t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: p and p and p and p
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto)

lemma rename_name_cong_tm: "(\<And>x. x |\<in>| (free_names_tm True t0 |\<union>| free_names_tm False t0) \<Longrightarrow> f x = g x) \<Longrightarrow> rename_tm_names f t0 = rename_tm_names g t0"
and rename_name_cong_brs: "(\<And>x. x |\<in>| (free_names_brs True t1 |\<union>| free_names_brs False t1) \<Longrightarrow> f x = g x) \<Longrightarrow> rename_brs_names f t1 = rename_brs_names g t1"
and rename_name_cong_co: "(\<And>x. x |\<in>| (free_names_co True t2 |\<union>| free_names_co False t2) \<Longrightarrow> f x = g x) \<Longrightarrow> rename_co_names f t2 = rename_co_names g t2"
and rename_name_cong_constraint: "(\<And>x. x |\<in>| (free_names_constraint True t3 |\<union>| free_names_constraint False t3) \<Longrightarrow> f x = g x) \<Longrightarrow> rename_constraint_names f t3 = rename_constraint_names g t3"
  by (induction t0 and t1 and t2 and t3
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto)

lemma plane_open_tm_upper_tm_member: "x |\<in>| free_names_tm p (open_tm_wrt_tm_rec k u t0) \<Longrightarrow> x |\<in>| free_names_tm p t0 \<or> x |\<in>| free_names_tm p u"
and plane_open_tm_upper_brs_member: "x |\<in>| free_names_brs p (open_brs_wrt_tm_rec k u t1) \<Longrightarrow> x |\<in>| free_names_brs p t1 \<or> x |\<in>| free_names_tm p u"
and plane_open_tm_upper_co_member: "x |\<in>| free_names_co p (open_co_wrt_tm_rec k u t2) \<Longrightarrow> x |\<in>| free_names_co p t2 \<or> x |\<in>| free_names_tm p u"
and plane_open_tm_upper_constraint_member: "x |\<in>| free_names_constraint p (open_constraint_wrt_tm_rec k u t3) \<Longrightarrow> x |\<in>| free_names_constraint p t3 \<or> x |\<in>| free_names_tm p u"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma plane_open_tm_upper_tm: "free_names_tm p (open_tm_wrt_tm_rec k u t0) |\<subseteq>| free_names_tm p t0 |\<union>| free_names_tm p u"
  by (rule fsubsetI) (auto dest: plane_open_tm_upper_tm_member)

lemma plane_open_tm_upper_brs: "free_names_brs p (open_brs_wrt_tm_rec k u t1) |\<subseteq>| free_names_brs p t1 |\<union>| free_names_tm p u"
  by (rule fsubsetI) (auto dest: plane_open_tm_upper_brs_member)

lemma plane_open_tm_upper_co: "free_names_co p (open_co_wrt_tm_rec k u t2) |\<subseteq>| free_names_co p t2 |\<union>| free_names_tm p u"
  by (rule fsubsetI) (auto dest: plane_open_tm_upper_co_member)

lemma plane_open_tm_upper_constraint: "free_names_constraint p (open_constraint_wrt_tm_rec k u t3) |\<subseteq>| free_names_constraint p t3 |\<union>| free_names_tm p u"
  by (rule fsubsetI) (auto dest: plane_open_tm_upper_constraint_member)

lemma plane_open_tm_lower_tm_member: "x |\<in>| free_names_tm p t0 \<Longrightarrow> x |\<in>| free_names_tm p (open_tm_wrt_tm_rec k u t0)"
and plane_open_tm_lower_brs_member: "x |\<in>| free_names_brs p t1 \<Longrightarrow> x |\<in>| free_names_brs p (open_brs_wrt_tm_rec k u t1)"
and plane_open_tm_lower_co_member: "x |\<in>| free_names_co p t2 \<Longrightarrow> x |\<in>| free_names_co p (open_co_wrt_tm_rec k u t2)"
and plane_open_tm_lower_constraint_member: "x |\<in>| free_names_constraint p t3 \<Longrightarrow> x |\<in>| free_names_constraint p (open_constraint_wrt_tm_rec k u t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma plane_open_tm_lower_tm: "free_names_tm p t0 |\<subseteq>| free_names_tm p (open_tm_wrt_tm_rec k u t0)"
  by (rule fsubsetI) (auto dest: plane_open_tm_lower_tm_member)

lemma plane_open_tm_lower_brs: "free_names_brs p t1 |\<subseteq>| free_names_brs p (open_brs_wrt_tm_rec k u t1)"
  by (rule fsubsetI) (auto dest: plane_open_tm_lower_brs_member)

lemma plane_open_tm_lower_co: "free_names_co p t2 |\<subseteq>| free_names_co p (open_co_wrt_tm_rec k u t2)"
  by (rule fsubsetI) (auto dest: plane_open_tm_lower_co_member)

lemma plane_open_tm_lower_constraint: "free_names_constraint p t3 |\<subseteq>| free_names_constraint p (open_constraint_wrt_tm_rec k u t3)"
  by (rule fsubsetI) (auto dest: plane_open_tm_lower_constraint_member)

lemma plane_close_tm_tm: "free_names_tm p (close_tm_name k x t0) = (if p then free_names_tm p t0 |-| {|x|} else free_names_tm p t0)"
and plane_close_tm_brs: "free_names_brs p (close_brs_name k x t1) = (if p then free_names_brs p t1 |-| {|x|} else free_names_brs p t1)"
and plane_close_tm_co: "free_names_co p (close_co_name k x t2) = (if p then free_names_co p t2 |-| {|x|} else free_names_co p t2)"
and plane_close_tm_constraint: "free_names_constraint p (close_constraint_name k x t3) = (if p then free_names_constraint p t3 |-| {|x|} else free_names_constraint p t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma open_close_tm_exact_tm: "open_tm_wrt_tm_rec k (a_Var_f x) (close_tm_name k x t0) = t0"
and open_close_tm_exact_brs: "open_brs_wrt_tm_rec k (a_Var_f x) (close_brs_name k x t1) = t1"
and open_close_tm_exact_co: "open_co_wrt_tm_rec k (a_Var_f x) (close_co_name k x t2) = t2"
and open_close_tm_exact_constraint: "open_constraint_wrt_tm_rec k (a_Var_f x) (close_constraint_name k x t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma plane_open_co_upper_tm_member: "x |\<in>| free_names_tm p (open_tm_wrt_co_rec k u t0) \<Longrightarrow> x |\<in>| free_names_tm p t0 \<or> x |\<in>| free_names_co p u"
and plane_open_co_upper_brs_member: "x |\<in>| free_names_brs p (open_brs_wrt_co_rec k u t1) \<Longrightarrow> x |\<in>| free_names_brs p t1 \<or> x |\<in>| free_names_co p u"
and plane_open_co_upper_co_member: "x |\<in>| free_names_co p (open_co_wrt_co_rec k u t2) \<Longrightarrow> x |\<in>| free_names_co p t2 \<or> x |\<in>| free_names_co p u"
and plane_open_co_upper_constraint_member: "x |\<in>| free_names_constraint p (open_constraint_wrt_co_rec k u t3) \<Longrightarrow> x |\<in>| free_names_constraint p t3 \<or> x |\<in>| free_names_co p u"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma plane_open_co_upper_tm: "free_names_tm p (open_tm_wrt_co_rec k u t0) |\<subseteq>| free_names_tm p t0 |\<union>| free_names_co p u"
  by (rule fsubsetI) (auto dest: plane_open_co_upper_tm_member)

lemma plane_open_co_upper_brs: "free_names_brs p (open_brs_wrt_co_rec k u t1) |\<subseteq>| free_names_brs p t1 |\<union>| free_names_co p u"
  by (rule fsubsetI) (auto dest: plane_open_co_upper_brs_member)

lemma plane_open_co_upper_co: "free_names_co p (open_co_wrt_co_rec k u t2) |\<subseteq>| free_names_co p t2 |\<union>| free_names_co p u"
  by (rule fsubsetI) (auto dest: plane_open_co_upper_co_member)

lemma plane_open_co_upper_constraint: "free_names_constraint p (open_constraint_wrt_co_rec k u t3) |\<subseteq>| free_names_constraint p t3 |\<union>| free_names_co p u"
  by (rule fsubsetI) (auto dest: plane_open_co_upper_constraint_member)

lemma plane_open_co_lower_tm_member: "x |\<in>| free_names_tm p t0 \<Longrightarrow> x |\<in>| free_names_tm p (open_tm_wrt_co_rec k u t0)"
and plane_open_co_lower_brs_member: "x |\<in>| free_names_brs p t1 \<Longrightarrow> x |\<in>| free_names_brs p (open_brs_wrt_co_rec k u t1)"
and plane_open_co_lower_co_member: "x |\<in>| free_names_co p t2 \<Longrightarrow> x |\<in>| free_names_co p (open_co_wrt_co_rec k u t2)"
and plane_open_co_lower_constraint_member: "x |\<in>| free_names_constraint p t3 \<Longrightarrow> x |\<in>| free_names_constraint p (open_constraint_wrt_co_rec k u t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma plane_open_co_lower_tm: "free_names_tm p t0 |\<subseteq>| free_names_tm p (open_tm_wrt_co_rec k u t0)"
  by (rule fsubsetI) (auto dest: plane_open_co_lower_tm_member)

lemma plane_open_co_lower_brs: "free_names_brs p t1 |\<subseteq>| free_names_brs p (open_brs_wrt_co_rec k u t1)"
  by (rule fsubsetI) (auto dest: plane_open_co_lower_brs_member)

lemma plane_open_co_lower_co: "free_names_co p t2 |\<subseteq>| free_names_co p (open_co_wrt_co_rec k u t2)"
  by (rule fsubsetI) (auto dest: plane_open_co_lower_co_member)

lemma plane_open_co_lower_constraint: "free_names_constraint p t3 |\<subseteq>| free_names_constraint p (open_constraint_wrt_co_rec k u t3)"
  by (rule fsubsetI) (auto dest: plane_open_co_lower_constraint_member)

lemma plane_close_co_tm: "free_names_tm p (close_co_in_tm k x t0) = (if \<not> p then free_names_tm p t0 |-| {|x|} else free_names_tm p t0)"
and plane_close_co_brs: "free_names_brs p (close_co_in_brs k x t1) = (if \<not> p then free_names_brs p t1 |-| {|x|} else free_names_brs p t1)"
and plane_close_co_co: "free_names_co p (close_co_in_co k x t2) = (if \<not> p then free_names_co p t2 |-| {|x|} else free_names_co p t2)"
and plane_close_co_constraint: "free_names_constraint p (close_co_in_constraint k x t3) = (if \<not> p then free_names_constraint p t3 |-| {|x|} else free_names_constraint p t3)"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma open_close_co_exact_tm: "open_tm_wrt_co_rec k (g_Var_f x) (close_co_in_tm k x t0) = t0"
and open_close_co_exact_brs: "open_brs_wrt_co_rec k (g_Var_f x) (close_co_in_brs k x t1) = t1"
and open_close_co_exact_co: "open_co_wrt_co_rec k (g_Var_f x) (close_co_in_co k x t2) = t2"
and open_close_co_exact_constraint: "open_constraint_wrt_co_rec k (g_Var_f x) (close_co_in_constraint k x t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma close_open_co_exact_tm: "x |\<notin>| free_names_tm False t0 \<Longrightarrow> close_co_in_tm k x (open_tm_wrt_co_rec k (g_Var_f x) t0) = t0"
and close_open_co_exact_brs: "x |\<notin>| free_names_brs False t1 \<Longrightarrow> close_co_in_brs k x (open_brs_wrt_co_rec k (g_Var_f x) t1) = t1"
and close_open_co_exact_co: "x |\<notin>| free_names_co False t2 \<Longrightarrow> close_co_in_co k x (open_co_wrt_co_rec k (g_Var_f x) t2) = t2"
and close_open_co_exact_constraint: "x |\<notin>| free_names_constraint False t3 \<Longrightarrow> close_co_in_constraint k x (open_constraint_wrt_co_rec k (g_Var_f x) t3) = t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemma star_shape [simp]:
  "rename_tm_names f a = a_Star \<longleftrightarrow> a = a_Star"
  "close_tm_name k x a = a_Star \<longleftrightarrow> a = a_Star"
  "open_tm_wrt_tm_rec k (a_Var_f x) a = a_Star \<longleftrightarrow> a = a_Star"
  "close_co_in_tm k x a = a_Star \<longleftrightarrow> a = a_Star"
  "open_tm_wrt_co_rec k g a = a_Star \<longleftrightarrow> a = a_Star"
  by (cases a; simp split: if_splits)+

fun explicit_compatibility :: "co \<Rightarrow> bool" where
  "explicit_compatibility (g_Refl a) = (a = a_Star)"
| "explicit_compatibility (g_Refl2 a b g) = True"
| "explicit_compatibility g = False"

lemma explicit_compatibility_names [simp]:
  "explicit_compatibility (rename_co_names f g) = explicit_compatibility g"
  "explicit_compatibility (close_co_name k x g) = explicit_compatibility g"
  "explicit_compatibility (open_co_wrt_tm_rec k (a_Var_f x) g) = explicit_compatibility g"
  "explicit_compatibility (close_co_in_co k x g) = explicit_compatibility g"
  "explicit_compatibility (open_co_wrt_co_rec k (g_Var_f x) g) = explicit_compatibility g"
  "explicit_compatibility g \<Longrightarrow> explicit_compatibility (open_co_wrt_co_rec k h g)"
  "explicit_compatibility g \<Longrightarrow> explicit_compatibility (open_co_wrt_tm_rec k a g)"
  by (cases g; simp)+

fun core_term :: "tm \<Rightarrow> bool" and core_co :: "co \<Rightarrow> bool"
and core_iso :: "co \<Rightarrow> bool" where
  "core_term a_Star = True"
| "core_term (a_Var_b n) = True"
| "core_term (a_Var_f x) = True"
| "core_term (a_Fam F) = True"
| "core_term (a_Abs rho A a) = (core_term A \<and> core_term a)"
| "core_term (a_Pi rho A B) = (core_term A \<and> core_term B)"
| "core_term (a_App a rho b) = (core_term a \<and> core_term b)"
| "core_term (a_Conv a (g_Refl b)) = (core_term a \<and> core_term b)"
| "core_term (a_Conv a (g_Refl2 l r g)) = (core_term a \<and> core_term l \<and> core_term r \<and> core_co g)"
| "core_term (a_Conv a (g_Beta l r)) = (core_term a \<and> core_term l \<and> core_term r)"
| "core_term (a_Conv a (g_PiFst g)) = (core_term a \<and> core_co g)"
| "core_term (a_CPi (Eq l r A) B) = (core_term l \<and> core_term r \<and> core_term A \<and> core_term B)"
| "core_term (a_CAbs (Eq l r A) b) = (core_term l \<and> core_term r \<and> core_term A \<and> core_term b)"
| "core_term (a_CApp a g) = (core_term a \<and> core_co g)"
| "core_term a = False"
| "core_co (g_Refl a) = core_term a"
| "core_co (g_Refl2 a b g) = (core_term a \<and> core_term b \<and> core_co g)"
| "core_co (g_Beta a b) = (core_term a \<and> core_term b)"
| "core_co (g_PiFst g) = core_co g"
| "core_co (g_Var_b x) = True"
| "core_co (g_Var_f x) = True"
| "core_co (g_Cast g h) = (core_co g \<and> core_iso h)"
| "core_co (g_Sym g) = (explicit_compatibility g \<and> core_co g)"
| "core_co (g_Trans g h) = (explicit_compatibility g \<and> core_co g \<and> core_co h)"
| "core_co g = False"
| "core_iso (g_CPiFst g) = core_co g"
| "core_iso (g_Sym g) = core_iso g"
| "core_iso (g_IsoConv (Eq a b A) (Eq u v B) g) =
     (core_term a \<and> core_term b \<and> core_term A \<and> core_term u \<and> core_term v \<and> core_term B \<and> core_co g)"
| "core_iso g = False"

lemma core_conv_parts:
  "core_term (a_Conv a g) \<Longrightarrow> core_term a \<and> core_co g"
  by (cases g) simp_all

lemma core_open [simp]:
  "core_term (open_tm_wrt_tm_rec k (a_Var_f x) a) = core_term a"
and core_co_open [simp]:
  "core_co (open_co_wrt_tm_rec k (a_Var_f x) g) = core_co g"
and core_iso_open [simp]:
  "core_iso (open_co_wrt_tm_rec k (a_Var_f x) h) = core_iso h"
  by (induction a and g and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

lemma core_open_tm_preserve:
  "core_term u \<Longrightarrow> core_term a \<Longrightarrow> core_term (open_tm_wrt_tm_rec k u a)"
and core_co_open_tm_preserve:
  "core_term u \<Longrightarrow> core_co g \<Longrightarrow> core_co (open_co_wrt_tm_rec k u g)"
and core_iso_open_tm_preserve:
  "core_term u \<Longrightarrow> core_iso h \<Longrightarrow> core_iso (open_co_wrt_tm_rec k u h)"
  by (induction a and g and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

lemma core_close [simp]: "core_term (close_tm_name k x a) = core_term a"
and core_co_close [simp]: "core_co (close_co_name k x g) = core_co g"
and core_iso_close [simp]: "core_iso (close_co_name k x h) = core_iso h"
  by (induction a and g and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

lemma core_rename [simp]: "core_term (rename_tm_names f a) = core_term a"
and core_co_rename [simp]: "core_co (rename_co_names f g) = core_co g"
and core_iso_rename [simp]: "core_iso (rename_co_names f h) = core_iso h"
  by (induction a and g and h rule: core_term_core_co_core_iso.induct) auto

lemma core_open_co_preserve:
  "core_co g \<Longrightarrow> core_term a \<Longrightarrow> core_term (open_tm_wrt_co_rec k g a)"
and core_co_open_co_preserve:
  "core_co g \<Longrightarrow> core_co p \<Longrightarrow> core_co (open_co_wrt_co_rec k g p)"
and core_iso_open_co_preserve:
  "core_co g \<Longrightarrow> core_iso h \<Longrightarrow> core_iso (open_co_wrt_co_rec k g h)"
  by (induction a and p and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

lemma core_open_co_fresh [simp]:
  "core_term (open_tm_wrt_co_rec k (g_Var_f x) a) = core_term a"
and core_co_open_co_fresh [simp]:
  "core_co (open_co_wrt_co_rec k (g_Var_f x) g) = core_co g"
and core_iso_open_co_fresh [simp]:
  "core_iso (open_co_wrt_co_rec k (g_Var_f x) h) = core_iso h"
  by (induction a and g and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

lemma core_close_co [simp]: "core_term (close_co_in_tm k x a) = core_term a"
and core_co_close_co [simp]: "core_co (close_co_in_co k x g) = core_co g"
and core_iso_close_co [simp]: "core_iso (close_co_in_co k x h) = core_iso h"
  by (induction a and g and h arbitrary: k and k and k rule: core_term_core_co_core_iso.induct) (auto split: if_splits)

fun core_sort :: "f_sort \<Rightarrow> bool" where
  "core_sort (Tm A) = core_term A"
| "core_sort (Co (Eq a b A)) = (core_term a \<and> core_term b \<and> core_term A)"

lemma core_CPi_parts [simp]:
  "core_term (a_CPi phi B) = (core_sort (Co phi) \<and> core_term B)"
  by (cases phi) simp_all

lemma core_CAbs_parts [simp]:
  "core_term (a_CAbs phi b) = (core_sort (Co phi) \<and> core_term b)"
  by (cases phi) simp_all

lemma core_sort_rename [simp]:
  "core_sort (Co (rename_constraint_names f phi)) = core_sort (Co phi)"
  by (cases phi) simp_all

fun sort_names :: "bool \<Rightarrow> f_sort \<Rightarrow> nat fset" where
  "sort_names p (Tm A) = free_names_tm p A"
| "sort_names p (Co phi) = free_names_constraint p phi"

fun name_domain :: "bool \<Rightarrow> f_ctx \<Rightarrow> nat fset" where
  "name_domain p [] = {||}"
| "name_domain p ((x, Tm A) # G) = (if p then finsert x (name_domain p G) else name_domain p G)"
| "name_domain p ((x, Co phi) # G) = (if p then name_domain p G else finsert x (name_domain p G))"

lemma name_domain_subset: "name_domain p G |\<subseteq>| ctx_dom G"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  obtain x s where e: "e = (x, s)" by (cases e) simp
  show ?case unfolding e using finsert_mono[OF Cons.IH, of x] fsubset_finsertI2[OF Cons.IH, of x]
    by (cases s; cases p) (simp_all only: name_domain.simps list.map prod.sel fset_of_list_simps if_True if_False)
qed

lemma name_domain_extend:
  "name_domain p G |\<subseteq>| name_domain p ((x, s) # G)"
  "name_domain p ((x, s) # G) |\<subseteq>| finsert x (name_domain p G)"
  by (cases s; cases p; simp add: fsubset_finsertI)+

lemma term_bind_in_domain: "(x, Tm A) \<in> set G \<Longrightarrow> x |\<in>| name_domain True G"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  obtain y s where e: "e = (y, s)" by (cases e) simp
  then show ?case using Cons by (cases s) auto
qed

lemma co_bind_in_domain: "(x, Co phi) \<in> set G \<Longrightarrow> x |\<in>| name_domain False G"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  obtain y s where e: "e = (y, s)" by (cases e) simp
  then show ?case using Cons by (cases s) auto
qed

definition core_context :: "f_ctx \<Rightarrow> bool" where
  "core_context G = (\<forall>e\<in>set G. core_sort (snd e))"

lemma core_cons [simp]:
  "core_context ((x, Tm A) # G) = (core_term A \<and> core_context G)"
  "core_context ((x, Co phi) # G) = (core_sort (Co phi) \<and> core_context G)"
  by (simp_all add: core_context_def)

lemma core_context_empty [simp]: "core_context []"
  by (simp add: core_context_def)

fun rename_f_sort :: "(nat \<Rightarrow> nat) \<Rightarrow> f_sort \<Rightarrow> f_sort" where
  "rename_f_sort f (Tm A) = Tm (rename_tm_names f A)"
| "rename_f_sort f (Co phi) = Co (rename_constraint_names f phi)"

definition rename_f_ctx :: "(nat \<Rightarrow> nat) \<Rightarrow> f_ctx \<Rightarrow> f_ctx" where
  "rename_f_ctx f G = map (map_prod f (rename_f_sort f)) G"

lemma rename_ctx_cons [simp]:
  "rename_f_ctx f ((x, s) # G) = (f x, rename_f_sort f s) # rename_f_ctx f G"
  by (simp add: rename_f_ctx_def)

lemma rename_ctx_empty [simp]: "rename_f_ctx f [] = []"
  by (simp add: rename_f_ctx_def)

lemma rename_ctx_dom [simp]:
  "ctx_dom (rename_f_ctx f G) = f |`| ctx_dom G"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  obtain x s where "e = (x, s)" by (cases e) simp
  then show ?case by (simp only: rename_ctx_cons list.map prod.sel fset_of_list_simps fimage_finsert Cons.IH)
qed

lemma rename_ctx_binds:
  "(x, s) \<in> set G \<Longrightarrow> (f x, rename_f_sort f s) \<in> set (rename_f_ctx f G)"
  by (force simp: rename_f_ctx_def)

lemma rho_check_simps [simp]:
  "RhoCheck Rel x a"
  "RhoCheck Irrel x a = (x |\<notin>| fv_tm_tm_tm a)"
  by (auto intro: Rho_Rel Rho_IrrRel elim: RhoCheck.cases)

lemma rho_rename [simp]:
  "inj f \<Longrightarrow> RhoCheck rho (f x) (rename_tm_names f t) = RhoCheck rho x t"
  by (cases rho) (auto simp: rename_name_image inj_def fimage.rep_eq)

lemma fresh_name_exists: "\<exists>x::nat. x |\<notin>| L"
proof -
  have "fset L \<noteq> UNIV" by (metis finite_fset infinite_UNIV_nat)
  then show ?thesis by blast
qed

lemma cofinite_image:
  fixes f :: "nat \<Rightarrow> nat"
  assumes "surj f" "\<And>x. x |\<notin>| L \<Longrightarrow> P (f x)"
  shows "\<forall>y. y |\<notin>| (f |`| L) \<longrightarrow> P y"
proof (intro allI impI)
  fix y assume y: "y |\<notin>| (f |`| L)"
  obtain x where fx: "y = f x" using assms(1) by (rule surjE)
  have "x |\<notin>| L" using y fx by (auto simp: fimage.rep_eq)
  then show "P y" using assms(2) fx by simp
qed

lemma fv_cofinite_open:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow>
    free_names_tm p (open_tm_wrt_tm a (a_Var_f x)) |\<subseteq>| finsert x D"
  shows "free_names_tm p a |\<subseteq>| D"
proof (rule fsubsetI)
  fix y assume y: "y |\<in>| free_names_tm p a"
  obtain x where x: "x |\<notin>| finsert y L"
    using fresh_name_exists[of "finsert y L"] by blast
  moreover have "y |\<in>| free_names_tm p (open_tm_wrt_tm a (a_Var_f x))"
    using y by (rule fsubsetD[OF plane_open_tm_lower_tm])
  ultimately show "y |\<in>| D"
    using assms[of x] by (auto dest: fsubsetD)
qed

lemma fv_cofinite_open_co:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow>
    free_names_tm p (open_tm_wrt_co a (g_Var_f x)) |\<subseteq>| finsert x D"
  shows "free_names_tm p a |\<subseteq>| D"
proof (rule fsubsetI)
  fix y assume y: "y |\<in>| free_names_tm p a"
  obtain x where x: "x |\<notin>| finsert y L"
    using fresh_name_exists[of "finsert y L"] by blast
  moreover have "y |\<in>| free_names_tm p (open_tm_wrt_co a (g_Var_f x))"
    using y by (rule fsubsetD[OF plane_open_co_lower_tm])
  ultimately show "y |\<in>| D"
    using assms[of x] by (auto dest: fsubsetD)
qed

lemma fix_ty_core [simp]: "core_term FixTy" "fv_tm_tm_tm FixTy = {||}"
  by (simp_all add: FixTy_def)

lemma fix_ty_rename [simp]: "rename_tm_names f FixTy = FixTy"
  by (simp add: FixTy_def)

lemma binder_rename:
  "rename_tm_names f (open_tm_wrt_tm a (a_Var_f x)) =
    open_tm_wrt_tm (rename_tm_names f a) (a_Var_f (f x))"
  by (simp add: rename_open_tm)

definition swap_name :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "swap_name x y z = (if z = x then y else if z = y then x else z)"

lemma swap_name_invol [simp]: "swap_name x y (swap_name x y z) = z"
  by (simp add: swap_name_def)

lemma swap_name_bij: "bij (swap_name x y)"
proof (rule bijI)
  show "inj (swap_name x y)"
    by (rule injI) (metis swap_name_invol)
  show "surj (swap_name x y)"
    unfolding surj_def by (metis swap_name_invol)
qed

lemma rename_tm_fresh:
  assumes "x |\<notin>| all_tm_names t" "y |\<notin>| all_tm_names t"
  shows "rename_tm_names (swap_name x y) t = t"
proof -
  have "rename_tm_names (swap_name x y) t = rename_tm_names id t"
    using assms by (intro rename_name_cong_tm) (auto simp: swap_name_def)
  then show ?thesis by (simp add: rename_names_id_tm)
qed


lemma rename_constraint_fresh:
  assumes "x |\<notin>| all_constraint_names phi" "y |\<notin>| all_constraint_names phi"
  shows "rename_constraint_names (swap_name x y) phi = phi"
proof -
  have "rename_constraint_names (swap_name x y) phi = rename_constraint_names id phi"
    using assms by (intro rename_name_cong_constraint) (auto simp: swap_name_def)
  then show ?thesis by (simp add: rename_names_id_constraint)
qed

fun scoped_tm :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool"
and scoped_brs :: "nat \<Rightarrow> nat \<Rightarrow> brs \<Rightarrow> bool"
and scoped_co :: "nat \<Rightarrow> nat \<Rightarrow> co \<Rightarrow> bool"
and scoped_constraint :: "nat \<Rightarrow> nat \<Rightarrow> f_constraint \<Rightarrow> bool" where
  "scoped_tm n m a_Star = (True)"
| "scoped_tm n m (a_Var_b i) = (i < n)"
| "scoped_tm n m (a_Var_f i) = (True)"
| "scoped_tm n m (a_Abs rho a b) = (scoped_tm n m a \<and> scoped_tm (Suc n) m b)"
| "scoped_tm n m (a_UAbs rho a) = (scoped_tm (Suc n) m a)"
| "scoped_tm n m (a_App a rho b) = (scoped_tm n m a \<and> scoped_tm n m b)"
| "scoped_tm n m (a_Fam i) = (True)"
| "scoped_tm n m (a_Const i) = (True)"
| "scoped_tm n m (a_Pi rho a b) = (scoped_tm n m a \<and> scoped_tm (Suc n) m b)"
| "scoped_tm n m (a_Conv a g) = (scoped_tm n m a \<and> scoped_co n m g)"
| "scoped_tm n m (a_CPi phi a) = (scoped_constraint n m phi \<and> scoped_tm n (Suc m) a)"
| "scoped_tm n m (a_CAbs phi a) = (scoped_constraint n m phi \<and> scoped_tm n (Suc m) a)"
| "scoped_tm n m (a_UCAbs a) = (scoped_tm n (Suc m) a)"
| "scoped_tm n m (a_CApp a g) = (scoped_tm n m a \<and> scoped_co n m g)"
| "scoped_tm n m a_Bullet = (True)"
| "scoped_tm n m (a_DataCon i) = (True)"
| "scoped_tm n m (a_Case a bs) = (scoped_tm n m a \<and> scoped_brs n m bs)"
| "scoped_brs n m br_None = (True)"
| "scoped_brs n m (br_One i a bs) = (scoped_tm n m a \<and> scoped_brs n m bs)"
| "scoped_co n m g_Triv = (True)"
| "scoped_co n m (g_Var_b i) = (i < m)"
| "scoped_co n m (g_Var_f i) = (True)"
| "scoped_co n m (g_Beta a b) = (scoped_tm n m a \<and> scoped_tm n m b)"
| "scoped_co n m (g_Refl a) = (scoped_tm n m a)"
| "scoped_co n m (g_Refl2 a b g) = (scoped_tm n m a \<and> scoped_tm n m b \<and> scoped_co n m g)"
| "scoped_co n m (g_Sym g) = (scoped_co n m g)"
| "scoped_co n m (g_Trans g h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_co n m (g_PiCong rho g h) = (scoped_co n m g \<and> scoped_co (Suc n) m h)"
| "scoped_co n m (g_AbsCong rho g h) = (scoped_co n m g \<and> scoped_co (Suc n) m h)"
| "scoped_co n m (g_AppCong g rho h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_co n m (g_PiFst g) = (scoped_co n m g)"
| "scoped_co n m (g_CPiFst g) = (scoped_co n m g)"
| "scoped_co n m (g_IsoSnd g) = (scoped_co n m g)"
| "scoped_co n m (g_PiSnd g h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_co n m (g_CPiCong g h) = (scoped_co n m g \<and> scoped_co n (Suc m) h)"
| "scoped_co n m (g_CAbsCong g h j) = (scoped_co n m g \<and> scoped_co n (Suc m) h \<and> scoped_co n m j)"
| "scoped_co n m (g_CAppCong g h j) = (scoped_co n m g \<and> scoped_co n m h \<and> scoped_co n m j)"
| "scoped_co n m (g_CPiSnd g h j) = (scoped_co n m g \<and> scoped_co n m h \<and> scoped_co n m j)"
| "scoped_co n m (g_Cast g h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_co n m (g_EqCong g a h) = (scoped_co n m g \<and> scoped_tm n m a \<and> scoped_co n m h)"
| "scoped_co n m (g_IsoConv phi psi g) = (scoped_constraint n m phi \<and> scoped_constraint n m psi \<and> scoped_co n m g)"
| "scoped_co n m (g_Eta a) = (scoped_tm n m a)"
| "scoped_co n m (g_Left g h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_co n m (g_Right g h) = (scoped_co n m g \<and> scoped_co n m h)"
| "scoped_constraint n m (Eq a b A) = (scoped_tm n m a \<and> scoped_tm n m b \<and> scoped_tm n m A)"

lemma scoped_index_open:
  "k \<le> n \<Longrightarrow>
    (if i < k then i < n else if i = k then True else i - 1 < n) = (i < Suc n)"
  by auto

lemma scoped_open_tm_tm: "k \<le> n \<Longrightarrow> scoped_tm n m (open_tm_wrt_tm_rec k (a_Var_f x) t0) = scoped_tm (Suc n) m t0"
and scoped_open_tm_brs: "k \<le> n \<Longrightarrow> scoped_brs n m (open_brs_wrt_tm_rec k (a_Var_f x) t1) = scoped_brs (Suc n) m t1"
and scoped_open_tm_co: "k \<le> n \<Longrightarrow> scoped_co n m (open_co_wrt_tm_rec k (a_Var_f x) t2) = scoped_co (Suc n) m t2"
and scoped_open_tm_constraint: "k \<le> n \<Longrightarrow> scoped_constraint n m (open_constraint_wrt_tm_rec k (a_Var_f x) t3) = scoped_constraint (Suc n) m t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k n m and k n m and k n m and k n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: scoped_index_open split: if_splits)

lemmas scoped_open_tm = scoped_open_tm_tm scoped_open_tm_brs scoped_open_tm_co scoped_open_tm_constraint

lemma scoped_open_co_tm: "k \<le> m \<Longrightarrow> scoped_tm n m (open_tm_wrt_co_rec k (g_Var_f x) t0) = scoped_tm n (Suc m) t0"
and scoped_open_co_brs: "k \<le> m \<Longrightarrow> scoped_brs n m (open_brs_wrt_co_rec k (g_Var_f x) t1) = scoped_brs n (Suc m) t1"
and scoped_open_co_co: "k \<le> m \<Longrightarrow> scoped_co n m (open_co_wrt_co_rec k (g_Var_f x) t2) = scoped_co n (Suc m) t2"
and scoped_open_co_constraint: "k \<le> m \<Longrightarrow> scoped_constraint n m (open_constraint_wrt_co_rec k (g_Var_f x) t3) = scoped_constraint n (Suc m) t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k n m and k n m and k n m and k n m
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto simp: scoped_index_open split: if_splits)

lemmas scoped_open_co = scoped_open_co_tm scoped_open_co_brs scoped_open_co_co scoped_open_co_constraint

lemma size_open_co_tm: "size (open_tm_wrt_co_rec k (g_Var_f x) t0) = size t0"
and size_open_co_brs: "size (open_brs_wrt_co_rec k (g_Var_f x) t1) = size t1"
and size_open_co_co: "size (open_co_wrt_co_rec k (g_Var_f x) t2) = size t2"
and size_open_co_constraint: "size (open_constraint_wrt_co_rec k (g_Var_f x) t3) = size t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct)
     (auto split: if_splits)

lemmas size_open_co = size_open_co_tm size_open_co_brs size_open_co_co size_open_co_constraint

lemma scoped_rename_tm [simp]: "scoped_tm n m (rename_tm_names f t0) = scoped_tm n m t0"
and scoped_rename_brs [simp]: "scoped_brs n m (rename_brs_names f t1) = scoped_brs n m t1"
and scoped_rename_co [simp]: "scoped_co n m (rename_co_names f t2) = scoped_co n m t2"
and scoped_rename_constraint [simp]: "scoped_constraint n m (rename_constraint_names f t3) = scoped_constraint n m t3"
  by (induction t0 and t1 and t2 and t3 arbitrary: n m and n m and n m and n m
       rule: tm.induct brs.induct co.induct f_constraint.induct) auto


lemma lc_constraint_to_scoped: "lc_constraint phi \<Longrightarrow> scoped_constraint 0 0 phi"
and lc_co_to_scoped: "lc_co g \<Longrightarrow> scoped_co 0 0 g"
and lc_brs_to_scoped: "lc_brs bs \<Longrightarrow> scoped_brs 0 0 bs"
and lc_tm_to_scoped: "lc_tm a \<Longrightarrow> scoped_tm 0 0 a"
  by (induction rule: lc_constraint_lc_co_lc_brs_lc_tm.inducts)
     (auto simp: scoped_open_tm scoped_open_co dest!: spec[where x=0])

lemma scoped_to_lc:
  "(\<forall>a. size a = n \<longrightarrow> scoped_tm 0 0 a \<longrightarrow> lc_tm a) \<and>
   (\<forall>bs. size bs = n \<longrightarrow> scoped_brs 0 0 bs \<longrightarrow> lc_brs bs) \<and>
   (\<forall>g. size g = n \<longrightarrow> scoped_co 0 0 g \<longrightarrow> lc_co g) \<and>
   (\<forall>phi. size phi = n \<longrightarrow> scoped_constraint 0 0 phi \<longrightarrow> lc_constraint phi)"
proof (induction n rule: less_induct)
  case (less n)
  then have tm: "\<And>a. size a < n \<Longrightarrow> scoped_tm 0 0 a \<Longrightarrow> lc_tm a"
    and brs: "\<And>bs. size bs < n \<Longrightarrow> scoped_brs 0 0 bs \<Longrightarrow> lc_brs bs"
    and co: "\<And>g. size g < n \<Longrightarrow> scoped_co 0 0 g \<Longrightarrow> lc_co g"
    and phi: "\<And>phi. size phi < n \<Longrightarrow> scoped_constraint 0 0 phi \<Longrightarrow> lc_constraint phi"
    by blast+
  note rules = lc_constraint_lc_co_lc_brs_lc_tm.intros
  note openings = scoped_open_tm scoped_open_co open_fresh_size size_open_co
  show ?case
  proof (intro conjI allI impI)
    show "size a = n \<Longrightarrow> scoped_tm 0 0 a \<Longrightarrow> lc_tm a" for a
      by (cases a) (auto simp: openings intro!: rules intro: co brs tm phi)
    show "size bs = n \<Longrightarrow> scoped_brs 0 0 bs \<Longrightarrow> lc_brs bs" for bs
      by (cases bs) (auto intro!: rules intro: brs tm)
    show "size g = n \<Longrightarrow> scoped_co 0 0 g \<Longrightarrow> lc_co g" for g
      by (cases g) (auto simp: openings intro!: rules intro: co tm phi)
    show "size phi = n \<Longrightarrow> scoped_constraint 0 0 phi \<Longrightarrow> lc_constraint phi" for phi
      by (cases phi) (auto intro!: rules intro: tm)
  qed
qed

lemma scoped_tm_iff_lc: "scoped_tm 0 0 a = lc_tm a"
  using scoped_to_lc[of "size a"] lc_tm_to_scoped by blast

lemma scoped_brs_iff_lc: "scoped_brs 0 0 bs = lc_brs bs"
  using scoped_to_lc[of "size bs"] lc_brs_to_scoped by blast

lemma scoped_co_iff_lc: "scoped_co 0 0 g = lc_co g"
  using scoped_to_lc[of "size g"] lc_co_to_scoped by blast

lemma scoped_constraint_iff_lc: "scoped_constraint 0 0 phi = lc_constraint phi"
  using scoped_to_lc[of "size phi"] lc_constraint_to_scoped by blast

lemmas scoped_iff_lc = scoped_tm_iff_lc scoped_brs_iff_lc scoped_co_iff_lc scoped_constraint_iff_lc

fun value_at :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  "value_at cast n m a_Star = True"
| "value_at cast n m (a_Pi rho A B) = scoped_tm n m (a_Pi rho A B)"
| "value_at cast n m (a_CPi phi B) = scoped_tm n m (a_CPi phi B)"
| "value_at cast n m (a_Abs Rel A a) = scoped_tm n m (a_Abs Rel A a)"
| "value_at cast n m (a_Abs Irrel A a) = (scoped_tm n m A \<and> value_at True (Suc n) m a)"
| "value_at cast n m (a_UAbs Rel a) = scoped_tm n m (a_UAbs Rel a)"
| "value_at cast n m (a_UAbs Irrel a) = value_at False (Suc n) m a"
| "value_at cast n m (a_CAbs phi a) = scoped_tm n m (a_CAbs phi a)"
| "value_at cast n m (a_UCAbs a) = scoped_tm n m (a_UCAbs a)"
| "value_at cast n m (a_Conv a g) = (cast \<and> value_at False n m a \<and> scoped_co n m g)"
| "value_at cast n m a = False"

lemma value_at_open:
  "k \<le> n \<Longrightarrow>
   value_at cast n m (open_tm_wrt_tm_rec k (a_Var_f x) a) = value_at cast (Suc n) m a"
  by (induction cast n m a arbitrary: k rule: value_at.induct)
     (auto simp: scoped_open_tm split: if_splits)

lemma value_at_cast:
  "value_at False n m a \<Longrightarrow> value_at True n m a"
  by (induction False n m a rule: value_at.induct) simp_all

lemma cofinite_value_test:
  fixes L :: "nat fset"
  shows "(\<forall>x. \<not> (x |\<in>| L) \<longrightarrow> P x \<and> Q) \<Longrightarrow> Q"
  using fresh_name_exists[of L] by blast

lemma coerced_value_test_sound:
  "CoercedValue a \<Longrightarrow> value_at True 0 0 a"
and value_test_sound: "Value a \<Longrightarrow> value_at False 0 0 a"
and value_type_unused: "value_type a \<Longrightarrow> True"
  by (induction rule: CoercedValue_Value_value_type.inducts)
     (auto simp: scoped_iff_lc[symmetric] value_at_open
       intro: value_at_cast dest: cofinite_value_test)

lemma value_at_sound:
  "value_at cast 0 0 a \<Longrightarrow> (if cast then CoercedValue a else Value a)"
proof (induction a arbitrary: cast rule: measure_induct_rule[where f=size])
  case (less a)
  have v: "Value b" if "size b < size a" "value_at False 0 0 b" for b
  proof -
    have "if False then CoercedValue b else Value b" by (rule less.IH[OF that])
    then show ?thesis by simp
  qed
  have c: "CoercedValue b" if "size b < size a" "value_at True 0 0 b" for b
  proof -
    have "if True then CoercedValue b else Value b" by (rule less.IH[OF that])
    then show ?thesis by simp
  qed
  have uabs:
    "value_at flag 0 0 (a_UAbs rho b) =
      (case rho of Rel \<Rightarrow> scoped_tm 0 0 (a_UAbs Rel b)
        | Irrel \<Rightarrow> value_at False (Suc 0) 0 b)" for flag rho b
    by (cases rho) simp_all
  show ?case using less.prems
  proof (cases a)
    case (a_Abs rho A b)
    show ?thesis
    proof (cases rho)
      case Rel
      then have "Value a" using a_Abs less.prems
        by (auto simp: scoped_iff_lc[symmetric] intro!: Value_AbsRel)
      then show ?thesis by (auto intro: CV)
    next
      case Irrel
      have smaller: "size b < size a" by (simp add: a_Abs)
      have scoped: "scoped_tm 0 0 A" and body: "value_at True (Suc 0) 0 b"
        using less.prems a_Abs Irrel by simp_all
      have opened: "CoercedValue (open_tm_wrt_tm b (a_Var_f x))" for x
        by (rule c) (simp_all add: smaller body value_at_open open_fresh_size_tm)
      have "Value a" unfolding a_Abs Irrel
        by (rule Value_AbsIrrel[where L="{||}"]) (simp_all add: opened scoped_iff_lc[symmetric] scoped)
      then show ?thesis by (auto intro: CV)
    qed
  next
    case (a_Conv b g)
    have "size b < size a" by (simp add: a_Conv)
    then show ?thesis using a_Conv less.prems v
      by (cases cast) (auto simp: scoped_iff_lc intro: CC)
  qed (auto simp: uabs scoped_iff_lc[symmetric] value_at_open open_fresh_size_tm split: relflag.splits if_splits
         intro!: CV Value_Star Value_Pi Value_CPi Value_AbsRel Value_UAbsRel Value_CAbs Value_UCAbs
           Value_UAbsIrrel[where L="{||}"] Value_AbsIrrel[where L="{||}"]
         intro: v c)
qed

lemma value_check: "value_at False 0 0 a = Value a"
  using value_test_sound value_at_sound[of False a] by auto

fun beta_check :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  "beta_check (a_App (a_UAbs rho body) rho' arg) b =
     (rho = rho' \<and> scoped_tm 0 0 arg \<and> value_at False 0 0 (a_UAbs rho body)
       \<and> b = open_tm_wrt_tm body arg)"
| "beta_check (a_CApp (a_UCAbs body) g_Triv) b =
     (scoped_tm 0 0 (a_UCAbs body) \<and> b = open_tm_wrt_co body g_Triv)"
| "beta_check (a_Fam F) b = (F = Fix \<and> b = erase_tm FixDef)"
| "beta_check a b = False"

lemma beta_check_correct: "beta_check a b = Beta a b"
proof
  have ucabs_closed: "scoped_tm 0 (Suc 0) body \<Longrightarrow> lc_tm (a_UCAbs body)" for body
    by (simp add: scoped_tm_iff_lc[symmetric])
  assume "beta_check a b"
  then show "Beta a b"
    by (induction a b rule: beta_check.induct)
      (auto simp: scoped_iff_lc value_check toplevel_def erase_sig_def an_toplevel_def
        intro: Beta_AppAbs Beta_CAppCAbs Beta_Axiom ucabs_closed)
next
  assume "Beta a b"
  then show "beta_check a b"
    by cases (auto simp: scoped_tm_iff_lc[symmetric] value_check toplevel_def erase_sig_def an_toplevel_def)
qed

lemma value_at_rename [simp]:
  "value_at cast n m (rename_tm_names f a) = value_at cast n m a"
  by (induction cast n m a rule: value_at.induct) auto

lemma rename_open_co_tm:
  "rename_tm_names f (open_tm_wrt_co_rec k g a) =
   open_tm_wrt_co_rec k (rename_co_names f g) (rename_tm_names f a)"
and rename_open_co_brs:
  "rename_brs_names f (open_brs_wrt_co_rec k g bs) =
   open_brs_wrt_co_rec k (rename_co_names f g) (rename_brs_names f bs)"
and rename_open_co_co:
  "rename_co_names f (open_co_wrt_co_rec k g h) =
   open_co_wrt_co_rec k (rename_co_names f g) (rename_co_names f h)"
and rename_open_co_constraint:
  "rename_constraint_names f (open_constraint_wrt_co_rec k g phi) =
   open_constraint_wrt_co_rec k (rename_co_names f g) (rename_constraint_names f phi)"
  by (induction a and bs and h and phi arbitrary: k and k and k and k
      rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma rename_fix_rhs [simp]: "rename_tm_names f (erase_tm FixDef) = erase_tm FixDef"
  by (simp add: FixDef_def)

lemma value_at_uabs_rename [simp]:
  "value_at cast n m (a_UAbs rho (rename_tm_names f b)) = value_at cast n m (a_UAbs rho b)"
  by (cases rho) simp_all

lemma beta_rename:
  "Beta a b \<Longrightarrow> Beta (rename_tm_names f a) (rename_tm_names f b)"
  unfolding beta_check_correct[symmetric]
  by (induction a b rule: beta_check.induct)
    (auto simp: rename_open_tm rename_open_co_tm)

lemma core_prop_support:
  "AnnPropWff G phi \<Longrightarrow> core_sort (Co phi) \<longrightarrow> core_context G \<longrightarrow>
   free_names_constraint p phi |\<subseteq>| name_domain p G"
and typing_of_core_support:
  "AnnTyping G a A \<Longrightarrow> core_term a \<longrightarrow> core_context G \<longrightarrow>
   core_term A \<and> free_names_tm p a |\<subseteq>| name_domain p G \<and> free_names_tm p A |\<subseteq>| name_domain p G"
and core_iso_support:
  "AnnIso G D g phi psi \<Longrightarrow> core_iso g \<longrightarrow> core_context G \<longrightarrow>
    core_sort (Co phi) \<and> core_sort (Co psi) \<and> free_names_co p g |\<subseteq>| name_domain p G \<and>
    free_names_constraint p phi |\<subseteq>| name_domain p G \<and> free_names_constraint p psi |\<subseteq>| name_domain p G"
and core_equality_support:
  "AnnDefEq G D g a b \<Longrightarrow> core_co g \<longrightarrow> core_context G \<longrightarrow>
    core_term a \<and> core_term b \<and> free_names_co p g |\<subseteq>| name_domain p G \<and>
    free_names_tm p a |\<subseteq>| name_domain p G \<and> free_names_tm p b |\<subseteq>| name_domain p G"
and core_ctx_support:
  "AnnCtx G \<Longrightarrow> core_context G \<longrightarrow>
   (\<forall>x s. (x, s) \<in> set G \<longrightarrow> sort_names p s |\<subseteq>| name_domain p G)"
and "AnnSig sg \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Wff G a A b B)
  then show ?case by auto
next
  case (An_Pi L A G B rho)
  show ?case
  proof (intro impI)
    assume syntax_ok: "core_term (a_Pi rho A B)" and ctx: "core_context G"
    have domain: "free_names_tm p A |\<subseteq>| name_domain p G"
      using An_Pi.IH syntax_ok ctx by auto
    have body: "free_names_tm p B |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_tm B (a_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
      proof (rule fsubset_trans[OF _ name_domain_extend(2)])
        show "free_names_tm p (open_tm_wrt_tm B (a_Var_f x)) |\<subseteq>| name_domain p ((x, Tm A) # G)"
          using An_Pi.IH syntax_ok ctx x by force
      qed
    qed
    show "core_term a_Star \<and> free_names_tm p (a_Pi rho A B) |\<subseteq>| name_domain p G
      \<and> free_names_tm p a_Star |\<subseteq>| name_domain p G"
      using domain body by simp
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro impI)
    assume syntax_ok: "core_term (a_Abs rho A a)" and ctx: "core_context G"
    have domain: "free_names_tm p A |\<subseteq>| name_domain p G"
      using An_Abs.IH syntax_ok ctx by auto
    have opened: "core_term B \<and>
      free_names_tm p (open_tm_wrt_tm a (a_Var_f x)) |\<subseteq>| name_domain p ((x, Tm A) # G) \<and>
      free_names_tm p (open_tm_wrt_tm B (a_Var_f x)) |\<subseteq>| name_domain p ((x, Tm A) # G)"
      if "x |\<notin>| L" for x
      using An_Abs.IH syntax_ok ctx that by force
    have cB: "core_term B"
      using opened fresh_name_exists[of L] by blast
    have a: "free_names_tm p a |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_tm a (a_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
        using opened[OF x] name_domain_extend(2) fsubset_trans by blast
    qed
    have B: "free_names_tm p B |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_tm B (a_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
        using opened[OF x] name_domain_extend(2) fsubset_trans by blast
    qed
    show "core_term (a_Pi rho A B) \<and>
      free_names_tm p (a_Abs rho A a) |\<subseteq>| name_domain p G \<and> free_names_tm p (a_Pi rho A B) |\<subseteq>| name_domain p G"
      using syntax_ok domain a B cB by simp
  qed
next
  case (An_App G b rho A B a)
  then show ?case
    by (auto intro!: fsubsetI intro: core_open_tm_preserve dest: fsubsetD[OF plane_open_tm_upper_tm] fsubsetD)
next
  case (An_Conv G a A g B)
  then show ?case by (auto dest: core_conv_parts)
next
  case (An_Refl G a A D)
  then show ?case by auto
next
  case (An_EraseEq G a A b B g D)
  then show ?case by auto
next
  case (An_Beta G a1 B0 a2 B1 D)
  then show ?case by auto
next
  case (An_Sym G b B a A g1 D g)
  then show ?case by auto
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  then show ?case by auto
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  then show ?case by auto
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  then show ?case by auto
next
  case (An_IsoSym G D g phi1 phi2)
  then show ?case by auto
next
  case (An_IsoConv G D g A B a1 a2 a1' a2')
  then show ?case by auto
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  then show ?case by auto
next
  case (An_CPi G phi L B)
  show ?case
  proof (intro impI)
    assume syntax_ok: "core_term (a_CPi phi B)" and ctx: "core_context G"
    have phi: "core_sort (Co phi)" and cB: "core_term B"
      using syntax_ok by simp_all
    have annotation: "free_names_constraint p phi |\<subseteq>| name_domain p G"
      using An_CPi.IH phi ctx by auto
    have body: "free_names_tm p B |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open_co[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_co B (g_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
      proof (rule fsubset_trans[OF _ name_domain_extend(2)])
        show "free_names_tm p (open_tm_wrt_co B (g_Var_f x)) |\<subseteq>| name_domain p ((x, Co phi) # G)"
          using An_CPi.IH phi ctx cB x by force
      qed
    qed
    show "core_term a_Star \<and> free_names_tm p (a_CPi phi B) |\<subseteq>| name_domain p G \<and>
          free_names_tm p a_Star |\<subseteq>| name_domain p G"
      using annotation body by simp
  qed
next
  case (An_CAbs G phi L a B)
  show ?case
  proof (intro impI)
    assume syntax_ok: "core_term (a_CAbs phi a)" and ctx: "core_context G"
    have phi: "core_sort (Co phi)" and ca: "core_term a"
      using syntax_ok by simp_all
    have annotation: "free_names_constraint p phi |\<subseteq>| name_domain p G"
      using An_CAbs.IH phi ctx by auto
    have opened: "core_term B \<and>
      free_names_tm p (open_tm_wrt_co a (g_Var_f x)) |\<subseteq>| name_domain p ((x, Co phi) # G) \<and>
      free_names_tm p (open_tm_wrt_co B (g_Var_f x)) |\<subseteq>| name_domain p ((x, Co phi) # G)"
      if "x |\<notin>| L" for x
      using An_CAbs.IH phi ctx ca that by force
    have cB: "core_term B" using opened fresh_name_exists[of L] by blast
    have fa: "free_names_tm p a |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open_co[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_co a (g_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
        using opened[OF x] name_domain_extend(2) fsubset_trans by blast
    qed
    have fB: "free_names_tm p B |\<subseteq>| name_domain p G"
    proof (rule fv_cofinite_open_co[where L=L])
      fix x assume x: "x |\<notin>| L"
      show "free_names_tm p (open_tm_wrt_co B (g_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
        using opened[OF x] name_domain_extend(2) fsubset_trans by blast
    qed
    show "core_term (a_CPi phi B) \<and> free_names_tm p (a_CAbs phi a) |\<subseteq>| name_domain p G \<and>
      free_names_tm p (a_CPi phi B) |\<subseteq>| name_domain p G"
      using fa fB annotation phi cB by simp
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro impI)
    assume syntax_ok: "core_term (a_CApp a1 g)" and ctx: "core_context G"
    have ca1: "core_term a1" and cg: "core_co g" using syntax_ok by simp_all
    have cB: "core_term B" and f1: "free_names_tm p a1 |\<subseteq>| name_domain p G"
      and fB: "free_names_tm p B |\<subseteq>| name_domain p G"
      using An_CApp.IH ca1 ctx by auto
    have fg: "free_names_co p g |\<subseteq>| name_domain p G"
      using An_CApp.IH cg ctx by blast
    have "free_names_tm p (open_tm_wrt_co B g) |\<subseteq>| name_domain p G"
      by (rule fsubset_trans[OF plane_open_co_upper_tm]) (simp add: fB fg)
    then show "core_term (open_tm_wrt_co B g) \<and> free_names_tm p (a_CApp a1 g) |\<subseteq>| name_domain p G \<and>
      free_names_tm p (open_tm_wrt_co B g) |\<subseteq>| name_domain p G"
      using core_open_co_preserve[OF cg cB, of 0] f1 fg by simp
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro impI)
    assume "core_co (g_Var_f c)" and ctx: "core_context G"
    have bind: "(c, Co (Eq a b A)) \<in> set G" using An_Assn.hyps by simp
    have pure: "core_term a" "core_term b" using bind ctx by (auto simp: core_context_def)
    have ends: "sort_names p (Co (Eq a b A)) |\<subseteq>| name_domain p G"
      using An_Assn.IH ctx bind by blast
    then show "core_term a \<and> core_term b \<and> free_names_co p (g_Var_f c) |\<subseteq>| name_domain p G \<and>
      free_names_tm p a |\<subseteq>| name_domain p G \<and> free_names_tm p b |\<subseteq>| name_domain p G"
      using pure co_bind_in_domain[OF bind] by (cases p) simp_all
  qed
next
  case (An_Fam G F a A)
  then show ?case by (auto simp: an_toplevel_def)
next
  case (An_Var G x A)
  show ?case
  proof (intro impI)
    assume "core_term (a_Var_f x)" and ctx: "core_context G"
    have bind: "(x, Tm A) \<in> set G" using An_Var.hyps by simp
    have core: "core_term A" using bind ctx by (auto simp: core_context_def)
    have "free_names_tm p A |\<subseteq>| name_domain p G" using An_Var.IH ctx bind by force
    then show "core_term A \<and> free_names_tm p (a_Var_f x) |\<subseteq>| name_domain p G \<and>
      free_names_tm p A |\<subseteq>| name_domain p G"
      using core term_bind_in_domain[OF bind] by (cases p) simp_all
  qed
next
  case (An_ConsTm G A x)
  show ?case
  proof (intro impI allI)
    assume ctx: "core_context ([(x, Tm A)] @ G)"
    fix y s assume bind: "(y, s) \<in> set ([(x, Tm A)] @ G)"
    have head: "free_names_tm p A |\<subseteq>| name_domain p G"
      using An_ConsTm.IH ctx by simp
    have tail: "\<forall>y t. (y, t) \<in> set G \<longrightarrow> sort_names p t |\<subseteq>| name_domain p G"
      using An_ConsTm.IH ctx by simp
    have "sort_names p s |\<subseteq>| name_domain p G" using bind head tail by auto
    then have "sort_names p s |\<subseteq>| name_domain p ((x, Tm A) # G)"
      by (rule fsubset_trans[OF _ name_domain_extend(1)])
    then show "sort_names p s |\<subseteq>| name_domain p ([(x, Tm A)] @ G)" by simp
  qed
next
  case (An_ConsCo G phi x)
  show ?case
  proof (intro impI allI)
    assume ctx: "core_context ([(x, Co phi)] @ G)"
    fix y s assume bind: "(y, s) \<in> set ([(x, Co phi)] @ G)"
    have head: "free_names_constraint p phi |\<subseteq>| name_domain p G"
      using An_ConsCo.IH ctx by simp
    have tail: "\<forall>y t. (y, t) \<in> set G \<longrightarrow> sort_names p t |\<subseteq>| name_domain p G"
      using An_ConsCo.IH ctx by simp
    have "sort_names p s |\<subseteq>| name_domain p G" using bind head tail by auto
    then have "sort_names p s |\<subseteq>| name_domain p ((x, Co phi) # G)"
      by (rule fsubset_trans[OF _ name_domain_extend(1)])
    then show "sort_names p s |\<subseteq>| name_domain p ([(x, Co phi)] @ G)" by simp
  qed
qed auto

lemmas core_wff_intro = An_Wff
lemmas core_refl_intro = An_Refl
lemmas core_beta_intro = An_Beta
lemmas core_pifst_intro = An_PiFst
lemmas core_erase_intro = An_EraseEq
lemmas core_pi_intro = An_Pi[simplified]
lemmas core_abs_intro = An_Abs[simplified]
lemmas core_conv_intro = An_Conv
lemmas core_var_intro = An_Var
lemmas core_cons_intro = An_ConsTm
lemmas core_co_cons_intro = An_ConsCo
lemmas core_cpi_intro = An_CPi[simplified]
lemmas core_cabs_intro = An_CAbs[simplified]
lemmas core_cabs_rule = An_CAbs
lemmas core_capp_intro = An_CApp
lemmas core_assn_intro = An_Assn
lemmas core_cast_intro = An_Cast
lemmas core_isosym_intro = An_IsoSym
lemmas core_isoconv_intro = An_IsoConv
lemmas core_cpifst_intro = An_CPiFst

lemma explicit_compatibility_typing:
  assumes "explicit_compatibility g" and "AnnDefEq G D g a b"
  obtains A B k where "AnnTyping G a A" "AnnTyping G b B" "AnnDefEq G (ctx_dom G) k A B"
proof -
  from assms(2) show thesis
  proof (cases rule: AnnDefEq.cases)
    case An_Refl
    have a: "a = a_Star" using assms(1) An_Refl by simp
    have b: "b = a_Star" using An_Refl a by simp
    have A: "AnnTyping G a_Star a_Star"
      using An_Refl(3)[unfolded a] by (auto elim: AnnTyping_StarE intro: An_Star)
    show thesis using that[OF _ _ core_refl_intro[OF A], unfolded a b] A by simp
  next
    case An_EraseEq
    then show thesis by (auto intro: that[simplified])
  qed (use assms(1) in auto)
qed

lemmas core_sym_intro = An_Sym
lemmas core_trans_intro = An_Trans

lemma renamed_tm_binding:
  "(x, Tm A) \<in> set G \<Longrightarrow> (f x, Tm (rename_tm_names f A)) \<in> set (rename_f_ctx f G)"
  using rename_ctx_binds[of x "Tm A" G f] by simp

lemma renamed_co_binding:
  "(x, Co p) \<in> set G \<Longrightarrow> (f x, Co (rename_constraint_names f p)) \<in> set (rename_f_ctx f G)"
  using rename_ctx_binds[of x "Co p" G f] by simp

lemma renamed_ctx_fresh:
  assumes "inj f" "x |\<notin>| ctx_dom G"
  shows "f x |\<notin>| ctx_dom (rename_f_ctx f G)"
  unfolding rename_ctx_dom using assms by (auto simp: inj_def fimage.rep_eq)

lemma renamed_beta_erasure:
  assumes "Beta (erase_tm a) (erase_tm b)"
  shows "Beta (erase_tm (rename_tm_names f a)) (erase_tm (rename_tm_names f b))"
  using beta_rename[OF assms, of f] by (simp add: rename_erase_tm)

lemma rho_rename_open:
  assumes "inj f" "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "RhoCheck r (f x) (erase_tm (open_tm_wrt_tm (rename_tm_names f a) (a_Var_f (f x))))"
proof -
  have "RhoCheck r (f x) (rename_tm_names f (erase_tm (open_tm_wrt_tm a (a_Var_f x))))"
    using assms by simp
  thus ?thesis by (simp add: rename_erase_tm[symmetric] rename_open_tm)
qed

lemma rename_open_transport:
  assumes "open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm C (a_Conv (a_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_tm (rename_tm_names f B) (a_Var_f (f x)) =
    open_tm_wrt_tm (rename_tm_names f C) (a_Conv (a_Var_f (f x)) (g_Sym (rename_co_names f g)))"
  using arg_cong[OF assms, of "rename_tm_names f"] by (simp add: rename_open_tm)

lemma rename_open_co_transport:
  assumes "open_tm_wrt_co B (g_Var_f x) = open_tm_wrt_co C (g_Cast (g_Var_f x) (g_Sym g))"
  shows "open_tm_wrt_co (rename_tm_names f B) (g_Var_f (f x)) =
    open_tm_wrt_co (rename_tm_names f C) (g_Cast (g_Var_f (f x)) (g_Sym (rename_co_names f g)))"
  using arg_cong[OF assms, of "rename_tm_names f"] by (simp add: rename_open_co_tm)

lemmas AnnDefEq_Intro_PiCong = An_PiCong[simplified]
lemmas AnnDefEq_Intro_AbsCong = An_AbsCong[simplified]
lemmas AnnDefEq_Intro_CPiCong = An_CPiCong[simplified]
lemmas AnnDefEq_Intro_CAbsCong = An_CAbsCong[simplified]

lemma ann_renaming:
  fixes f :: "nat \<Rightarrow> nat"
  assumes bij: "bij f"
  shows ann_prop_rename:
    "AnnPropWff G p \<Longrightarrow> AnnPropWff (rename_f_ctx f G) (rename_constraint_names f p)"
  and ann_typing_rename:
    "AnnTyping G a A \<Longrightarrow> AnnTyping (rename_f_ctx f G) (rename_tm_names f a) (rename_tm_names f A)"
  and ann_iso_rename:
    "AnnIso G D g p q \<Longrightarrow> AnnIso (rename_f_ctx f G) (f |`| D) (rename_co_names f g)
      (rename_constraint_names f p) (rename_constraint_names f q)"
  and ann_equality_rename:
    "AnnDefEq G D g a b \<Longrightarrow> AnnDefEq (rename_f_ctx f G) (f |`| D) (rename_co_names f g)
      (rename_tm_names f a) (rename_tm_names f b)"
  and ann_ctx_rename: "AnnCtx G \<Longrightarrow> AnnCtx (rename_f_ctx f G)"
  and "AnnSig sg \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  show ?case
    unfolding rename_tm_names.simps
    by (rule core_pi_intro[where L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_Pi in \<open>auto simp: rename_open\<close>)
next
  case (An_Abs G A L a B rho)
  show ?case
    unfolding rename_tm_names.simps
    by (rule core_abs_intro[where L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_Abs in \<open>auto simp: rename_open intro: rho_rename_open[OF bij_is_inj[OF bij]]\<close>)
next
  case (An_CPi G p L B)
  show ?case
    unfolding rename_tm_names.simps
    by (rule core_cpi_intro[where L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_CPi in \<open>auto simp: rename_open_co_tm\<close>)
next
  case (An_CAbs G p L a B)
  show ?case
    unfolding rename_tm_names.simps
    by (rule core_cabs_intro[where L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_CAbs in \<open>auto simp: rename_open_co_tm\<close>)
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
    unfolding rename_co_names.simps rename_tm_names.simps
    by (rule AnnDefEq_Intro_PiCong[where ?B2.0="rename_tm_names f B2" and L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_PiCong in \<open>auto simp: rename_open intro: rename_open_transport\<close>)
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
    unfolding rename_co_names.simps rename_tm_names.simps
    by (rule AnnDefEq_Intro_AbsCong[where ?b2.0="rename_tm_names f b2" and L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_AbsCong in \<open>auto simp: rename_open intro: rename_open_transport rho_rename_open[OF bij_is_inj[OF bij]]\<close>)
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  show ?case
    unfolding rename_co_names.simps rename_tm_names.simps
    by (rule AnnDefEq_Intro_CPiCong[where ?B2.0="rename_tm_names f B2" and L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_CPiCong in \<open>auto simp: rename_open_co_tm rename_open_co_co intro: rename_open_co_transport\<close>)
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
    unfolding rename_co_names.simps rename_tm_names.simps
    by (rule AnnDefEq_Intro_CAbsCong[where ?a2.0="rename_tm_names f a2" and L="f |`| L"];
        (rule cofinite_image[OF bij_is_surj[OF bij]])?)
       (use An_CAbsCong in \<open>auto simp: rename_open_co_tm rename_open_co_co rename_ctx_dom[simplified] intro: rename_open_co_transport\<close>)
next
  case (An_Var G x A)
  have bind: "(f x, Tm (rename_tm_names f A)) \<in> set (rename_f_ctx f G)"
    by (rule renamed_tm_binding[OF An_Var.hyps(2)])
  show ?case using core_var_intro[OF An_Var.IH bind] by simp
next
  case (An_Assn G c a b A D)
  have bind: "(f c, Co (Eq (rename_tm_names f a) (rename_tm_names f b) (rename_tm_names f A)))
    \<in> set (rename_f_ctx f G)"
    using renamed_co_binding[OF An_Assn.hyps(2), of f] by simp
  have av: "f c |\<in>| (f |`| D)" using An_Assn.hyps by (auto simp: fimage.rep_eq)
  show ?case using core_assn_intro[OF An_Assn.IH bind av] by simp
next
  case (An_Beta G a1 B0 a2 B1 D)
  have er: "erase_tm (rename_tm_names f B0) = erase_tm (rename_tm_names f B1)"
    using An_Beta.hyps(3) by (simp add: rename_erase_tm)
  show ?case using core_beta_intro[OF An_Beta.IH er renamed_beta_erasure[OF An_Beta.hyps(4)]] by simp
next
  case (An_ConsTm G A x)
  show ?case
    using core_cons_intro[OF An_ConsTm.IH[simplified] renamed_ctx_fresh[OF bij_is_inj[OF bij] An_ConsTm.hyps(3)]]
    by simp
next
  case (An_ConsCo G p x)
  show ?case
    using core_co_cons_intro[OF An_ConsCo.IH renamed_ctx_fresh[OF bij_is_inj[OF bij] An_ConsCo.hyps(3)]]
    by simp
qed (auto simp: rename_open rename_open_co_tm rename_open_co_co rename_ctx_dom[simplified] rename_erase_tm
   bij_is_inj[OF bij] inj_def fimage.rep_eq an_toplevel_def
   intro: rename_ctx_binds An_Empty An_Star An_Var AnnTyping_Fix An_App An_Conv
     An_CApp An_Wff An_PropCong An_CPiFst An_IsoSym An_IsoConv An_Assn An_Refl An_EraseEq
     An_Sym An_Trans An_Beta An_AppCong An_PiFst An_PiSnd An_CAppCong An_CPiSnd An_Cast An_IsoSnd
     An_ConsTm[simplified] An_ConsCo[simplified] beta_rename)

lemma core_renaming_aux:
  fixes f :: "nat \<Rightarrow> nat"
  assumes bij_f: "bij f"
  shows core_prop_rename:
      "AnnPropWff G phi \<Longrightarrow> core_sort (Co phi) \<longrightarrow> core_context G \<longrightarrow>
       AnnPropWff (rename_f_ctx f G) (rename_constraint_names f phi)"
    and core_typing_rename:
      "AnnTyping G a A \<Longrightarrow> core_term a \<longrightarrow> core_context G \<longrightarrow>
       AnnTyping (rename_f_ctx f G) (rename_tm_names f a) (rename_tm_names f A)"
    and core_iso_rename_judgment:
      "AnnIso G D g phi psi \<Longrightarrow> core_iso g \<longrightarrow> core_context G \<longrightarrow>
       AnnIso (rename_f_ctx f G) (f |`| D) (rename_co_names f g)
         (rename_constraint_names f phi) (rename_constraint_names f psi)"
    and core_equality_rename:
      "AnnDefEq G D g a b \<Longrightarrow> core_co g \<longrightarrow> core_context G \<longrightarrow>
       AnnDefEq (rename_f_ctx f G) (f |`| D) (rename_co_names f g) (rename_tm_names f a) (rename_tm_names f b)"
    and core_ctx_rename: "AnnCtx G \<Longrightarrow> core_context G \<longrightarrow> AnnCtx (rename_f_ctx f G)"
    and "AnnSig sg \<Longrightarrow> True"
  using ann_renaming[OF bij_f] by blast+

definition binder_names :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> nat fset" where
  "binder_names G A a = ctx_dom G |\<union>| all_tm_names A |\<union>| all_tm_names a"

lemma rename_ctx_fresh:
  assumes ctx: "AnnCtx G" "core_context G"
    and x: "x |\<notin>| ctx_dom G" and y: "y |\<notin>| ctx_dom G"
  shows "rename_f_ctx (swap_name x y) G = G"
  unfolding rename_f_ctx_def
proof (rule map_idI)
  fix e assume e: "e \<in> set G"
  obtain z s where e_pair: "e = (z, s)" by (cases e) simp
  have fv: "sort_names p s |\<subseteq>| ctx_dom G" for p
  proof (rule fsubset_trans[OF _ name_domain_subset])
    show "sort_names p s |\<subseteq>| name_domain p G"
      using core_ctx_support[OF ctx(1), where p=p] ctx(2) e e_pair by blast
  qed
  have z: "z |\<in>| ctx_dom G"
    using e e_pair by (auto simp: fset_of_list_elem intro: rev_image_eqI)
  have name: "swap_name x y z = z" using x y z by (auto simp: swap_name_def)
  have ren: "rename_f_sort (swap_name x y) s = s"
    using x y fv[of True] fv[of False] by (cases s) (auto intro!: rename_tm_fresh rename_constraint_fresh dest: fsubsetD)
  show "map_prod (swap_name x y) (rename_f_sort (swap_name x y)) e = e"
    unfolding e_pair by (simp add: name ren)
qed

lemma core_open_swap:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term a"
    and fresh: "x |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
      "y |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    and typing: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
      (open_tm_wrt_tm B (a_Var_f x))"
  shows "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y))
    (open_tm_wrt_tm B (a_Var_f y))"
proof -
  let ?f = "swap_name x y"
  have ra: "rename_tm_names ?f a = a" and rA: "rename_tm_names ?f A = A"
    and rB: "rename_tm_names ?f B = B"
    using fresh by (auto simp: binder_names_def intro: rename_tm_fresh)
  have rG: "rename_f_ctx ?f G = G"
    using fresh by (auto simp: binder_names_def intro: rename_ctx_fresh[OF ctx])
  have "AnnTyping (rename_f_ctx ?f ((x, Tm A) # G))
    (rename_tm_names ?f (open_tm_wrt_tm a (a_Var_f x)))
    (rename_tm_names ?f (open_tm_wrt_tm B (a_Var_f x)))"
    using core_typing_rename[OF swap_name_bij typing] core ctx by simp
  then show ?thesis by (simp add: ra rA rB rG binder_rename swap_name_def)
qed

lemma rho_open_swap:
  assumes fresh: "x |\<notin>| all_tm_names a" "y |\<notin>| all_tm_names a"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
proof -
  let ?f = "swap_name x y"
  have "RhoCheck r (?f x)
      (erase_tm (rename_tm_names ?f (open_tm_wrt_tm a (a_Var_f x))))"
    using rho by (simp add: rename_erase_tm bij_is_inj[OF swap_name_bij])
  then show ?thesis
    by (simp add: binder_rename rename_tm_fresh[OF fresh] swap_name_def)
qed

lemma core_open_cofinite:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term a"
    and fresh: "x |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
  shows "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
proof -
  obtain y where y: "y |\<notin>| (L |\<union>| (binder_names G A a |\<union>| all_tm_names B))"
    using fresh_name_exists[of "L |\<union>| (binder_names G A a |\<union>| all_tm_names B)"] by blast
  have fa: "y |\<notin>| L" and fb: "y |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    using y by simp_all
  show ?thesis by (rule core_open_swap[OF ctx core fb fresh body[rule_format, OF fa]])
qed

lemma rho_open_cofinite:
  assumes fresh: "x |\<notin>| all_tm_names a"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow> RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
  shows "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
proof -
  obtain y where y: "y |\<notin>| (L |\<union>| all_tm_names a)"
    using fresh_name_exists[of "L |\<union>| all_tm_names a"] by blast
  have fa: "y |\<notin>| L" and fb: "y |\<notin>| all_tm_names a" using y by simp_all
  show ?thesis by (rule rho_open_swap[OF fb fresh body[rule_format, OF fa]])
qed

lemma core_Pi_at_name:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term B"
    and fresh: "x |\<notin>| binder_names G A B"
    and A: "AnnTyping G A a_Star"
    and B: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  shows "AnnTyping G (a_Pi r A B) a_Star"
proof (rule An_Pi[simplified, OF _ A, where L="binder_names G A B"], intro allI impI)
  fix y assume y: "y |\<notin>| binder_names G A B"
  have "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm a_Star (a_Var_f y))"
    by (rule core_open_swap[OF ctx core, where x=x and y=y and B=a_Star]) (simp_all add: fresh y B)
  then show "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) a_Star" by simp
qed

lemma core_Abs_at_name:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term a"
    and fresh: "x |\<notin>| binder_names G A a"
    and A: "AnnTyping G A a_Star"
    and a: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "AnnTyping G (a_Abs r A a) (a_Pi r A (close_tm_name 0 x C))"
proof -
  let ?B = "close_tm_name 0 x C"
  let ?L = "binder_names G A a |\<union>| all_tm_names ?B"
  have other: "free_names_tm False C |\<subseteq>| name_domain False G"
    using typing_of_core_support[OF a, where p=False] core ctx by simp
  have absent: "x |\<notin>| free_names_tm False C"
    using fresh fsubset_trans[OF other name_domain_subset] by (auto simp: binder_names_def dest: fsubsetD)
  have fresh_x: "x |\<notin>| ?L" using fresh absent by (simp add: plane_close_tm_tm)
  have x_type: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
       (open_tm_wrt_tm ?B (a_Var_f x))"
    using a by (simp add: open_close_tm_exact_tm)
  show ?thesis
  proof (rule An_Abs[simplified, OF A, where L="?L"]; intro allI impI)
    fix y assume "y |\<notin>| ?L"
    then show "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y))
      (open_tm_wrt_tm ?B (a_Var_f y))"
      by (rule core_open_swap[OF ctx core fresh_x _ x_type])
  next
    fix y assume y: "y |\<notin>| ?L"
    show "RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
      using fresh y by (auto simp: binder_names_def intro: rho_open_swap[OF _ _ rho])
  qed
qed

lemma binder_list_bound: "z \<in> set zs \<Longrightarrow> z \<le> foldr max zs (0::nat)"
  by (induction zs) auto

definition choose_binder :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> nat" where
  "choose_binder G A a = Suc (foldr max (sorted_list_of_fset (binder_names G A a)) 0)"

lemma choose_binder_fresh [simp]: "choose_binder G A a |\<notin>| binder_names G A a"
proof
  let ?L = "binder_names G A a"
  assume "choose_binder G A a |\<in>| ?L"
  then have "choose_binder G A a \<in> set (sorted_list_of_fset ?L)" by simp
  from binder_list_bound[OF this] show False by (simp add: choose_binder_def)
qed

abbreviation co_binder_names where
  "co_binder_names G phi t \<equiv> binder_names G (a_CPi phi a_Star) t"

abbreviation choose_co_binder where
  "choose_co_binder G phi t \<equiv> choose_binder G (a_CPi phi a_Star) t"

lemma co_binder_swap:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_sort (Co phi)" "core_term b"
    and fresh: "x |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
      "y |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    and h: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
proof -
  let ?f = "swap_name x y"
  have rphi: "rename_constraint_names ?f phi = phi"
    using fresh by (auto simp: binder_names_def intro: rename_constraint_fresh)
  have rb: "rename_tm_names ?f b = b" and rB: "rename_tm_names ?f B = B"
    using fresh by (auto simp: binder_names_def intro: rename_tm_fresh)
  have rG: "rename_f_ctx ?f G = G"
    using fresh by (auto simp: binder_names_def intro: rename_ctx_fresh[OF ctx])
  have "AnnTyping (rename_f_ctx ?f ((x, Co phi) # G))
      (rename_tm_names ?f (open_tm_wrt_co b (g_Var_f x)))
      (rename_tm_names ?f (open_tm_wrt_co B (g_Var_f x)))"
    using core_typing_rename[OF swap_name_bij h] ctx core by simp
  then show ?thesis by (simp add: rG rphi rb rB rename_open_co_tm swap_name_def)
qed

lemma co_binder_cofinite:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_sort (Co phi)" "core_term b"
    and fresh: "x |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
  shows "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
proof -
  obtain y where y: "y |\<notin>| (L |\<union>| (co_binder_names G phi b |\<union>| all_tm_names B))"
    using fresh_name_exists[of "L |\<union>| (co_binder_names G phi b |\<union>| all_tm_names B)"] by blast
  then have old: "y |\<notin>| L" and usable: "y |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    by simp_all
  show ?thesis by (rule co_binder_swap[OF ctx core usable fresh body[rule_format, OF old]])
qed

lemma core_CAbs_at_name:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_sort (Co phi)" "core_term b"
    and fresh: "x |\<notin>| co_binder_names G phi b"
    and annotation: "AnnPropWff G phi"
    and body: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C"
  shows "AnnTyping G (a_CAbs phi b) (a_CPi phi (close_co_in_tm 0 x C))"
proof -
  let ?B = "close_co_in_tm 0 x C"
  let ?L = "co_binder_names G phi b |\<union>| all_tm_names ?B"
  have other: "free_names_tm True C |\<subseteq>| name_domain True G"
    using typing_of_core_support[OF body, where p=True] core ctx by simp
  have absent: "x |\<notin>| free_names_tm True C"
    using fresh fsubset_trans[OF other name_domain_subset] by (auto simp: binder_names_def dest: fsubsetD)
  have fresh_x: "x |\<notin>| ?L" using fresh absent by (simp add: plane_close_co_tm)
  have at_x: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x))
       (open_tm_wrt_co ?B (g_Var_f x))"
    using body by (simp add: open_close_co_exact_tm)
  show ?thesis
  proof (rule core_cabs_intro[OF annotation, where L="?L"], intro allI impI)
    fix y assume "y |\<notin>| ?L"
    then show "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y))
        (open_tm_wrt_co ?B (g_Var_f y))"
      by (rule co_binder_swap[OF ctx core fresh_x _ at_x])
  qed
qed

inductive_cases AnnTyping_CPiE: "AnnTyping G (a_CPi phi B) T"
  and AnnTyping_CAbsE: "AnnTyping G (a_CAbs phi b) T"
  and AnnTyping_CAppE: "AnnTyping G (a_CApp f g) T"
  and AnnPropWff_EqE: "AnnPropWff G (Eq a b A)"

lemma core_CPi_typing:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_sort (Co phi)" "core_term B"
    and fresh: "x |\<notin>| co_binder_names G phi B"
  shows "AnnTyping G (a_CPi phi B) T =
    (T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star)"
proof
  assume "AnnTyping G (a_CPi phi B) T"
  then obtain L where T: "T = a_Star" and phi: "AnnPropWff G phi"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) a_Star"
    by (rule AnnTyping_CPiE)
  have h: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    by (rule co_binder_cofinite[OF ctx core, where L=L]) (simp_all add: body fresh)
  then show "T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using T phi by simp
next
  assume "T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
  then have T: "T = a_Star" and phi: "AnnPropWff G phi"
    and body: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star" by simp_all
  show "AnnTyping G (a_CPi phi B) T" unfolding T
  proof (rule core_cpi_intro[OF phi, where L="co_binder_names G phi B"], intro allI impI)
    fix y assume y: "y |\<notin>| co_binder_names G phi B"
    have "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) (open_tm_wrt_co a_Star (g_Var_f y))"
      by (rule co_binder_swap[OF ctx core, where x=x]) (simp_all add: fresh y body)
    then show "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) a_Star" by simp
  qed
qed

lemma core_CAbs_typing:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_sort (Co phi)" "core_term b"
    and fresh: "x |\<notin>| co_binder_names G phi b"
  shows "AnnTyping G (a_CAbs phi b) T =
    (AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
      T = a_CPi phi (close_co_in_tm 0 x C)))"
proof
  assume h: "AnnTyping G (a_CAbs phi b) T"
  then obtain B L where T: "T = a_CPi phi B" and phi: "AnnPropWff G phi"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
    by (rule AnnTyping_CAbsE)
  have supp: "free_names_tm p B |\<subseteq>| name_domain p G" for p
    using typing_of_core_support[OF h, where p=p] core ctx T by simp
  have fv: "free_names_tm p B |\<subseteq>| ctx_dom G" for p
    by (rule fsubset_trans[OF supp name_domain_subset])
  have xf: "x |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    using fresh fv[of True] fv[of False] by (auto simp: binder_names_def dest: fsubsetD)
  have b: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    by (rule co_binder_cofinite[OF ctx core xf body])
  have cid: "close_co_in_tm 0 x (open_tm_wrt_co B (g_Var_f x)) = B"
    by (rule close_open_co_exact_tm) (use xf in auto)
  show "AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
    T = a_CPi phi (close_co_in_tm 0 x C))"
  proof (intro conjI)
    show "AnnPropWff G phi" by (rule phi)
    show "\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
      T = a_CPi phi (close_co_in_tm 0 x C)"
      by (rule exI[where x="open_tm_wrt_co B (g_Var_f x)"]) (simp add: T cid b)
  qed
next
  assume "AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
    T = a_CPi phi (close_co_in_tm 0 x C))"
  then obtain C where phi: "AnnPropWff G phi" and b: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C"
    and T: "T = a_CPi phi (close_co_in_tm 0 x C)" by blast
  show "AnnTyping G (a_CAbs phi b) T" unfolding T
    by (rule core_CAbs_at_name[OF ctx core fresh phi b])
qed

lemma prop_typing:
  "AnnPropWff G (Eq a b A) =
   (AnnTyping G a A \<and> (\<exists>B. AnnTyping G b B \<and> erase_tm A = erase_tm B))"
  by (blast intro: An_Wff elim: AnnPropWff_EqE)

lemma capp_typing:
  "AnnTyping G (a_CApp f g) T =
   (\<exists>l r A B. AnnTyping G f (a_CPi (Eq l r A) B) \<and> AnnDefEq G (ctx_dom G) g l r \<and>
     T = open_tm_wrt_co B g)"
  unfolding fset_of_list_map
  by (blast intro: An_CApp[simplified] elim: AnnTyping_CAppE)

inductive_cases AnnTyping_PiE: "AnnTyping G (a_Pi r A B) T"
  and AnnTyping_AbsE: "AnnTyping G (a_Abs r A a) T"

lemma RhoCheck_exec: "RhoCheck r x a = (r = Rel \<or> x |\<notin>| fv_tm_tm_tm a)"
  by (cases r) simp_all

lemma core_Pi_typing:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term B"
    and fresh: "x |\<notin>| binder_names G A B"
  shows "AnnTyping G (a_Pi r A B) T =
    (T = a_Star \<and> AnnTyping G A a_Star \<and>
     AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)"
proof
  assume "AnnTyping G (a_Pi r A B) T"
  then obtain L where T: "T = a_Star" and A: "AnnTyping G A a_Star"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) a_Star"
    by (rule AnnTyping_PiE)
  have "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x))
      (open_tm_wrt_tm a_Star (a_Var_f x))"
    by (rule core_open_cofinite[OF ctx core, where L=L]) (simp_all add: body fresh)
  then show "T = a_Star \<and> AnnTyping G A a_Star \<and>
      AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    by (simp add: T A)
next
  assume "T = a_Star \<and> AnnTyping G A a_Star \<and>
      AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  then show "AnnTyping G (a_Pi r A B) T"
    by (auto intro: core_Pi_at_name[OF ctx core fresh])
qed

lemma core_Abs_typing:
  assumes ctx: "AnnCtx G" "core_context G"
    and core: "core_term A" "core_term a"
    and fresh: "x |\<notin>| binder_names G A a"
  shows "AnnTyping G (a_Abs r A a) T =
    (AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C)))"
proof
  assume h: "AnnTyping G (a_Abs r A a) T"
  then obtain B L where T: "T = a_Pi r A B" and A: "AnnTyping G A a_Star"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
    and rho: "\<forall>y. y |\<notin>| L \<longrightarrow> RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
    by (rule AnnTyping_AbsE)
  have supp: "free_names_tm p B |\<subseteq>| name_domain p G" for p
    using typing_of_core_support[OF h, where p=p] core ctx T by simp
  have support: "free_names_tm p B |\<subseteq>| ctx_dom G" for p
    by (rule fsubset_trans[OF supp name_domain_subset])
  have xB: "x |\<notin>| all_tm_names B"
    using fresh support[of True] support[of False] by (auto simp: binder_names_def dest: fsubsetD)
  have xt: "x |\<notin>| fv_tm_tm_tm B" using xB by (simp add: free_names_term_tm)
  have open_x: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
     (open_tm_wrt_tm B (a_Var_f x))"
    by (rule core_open_cofinite[OF ctx core _ body]) (use fresh xB in simp)
  have rho_x: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    by (rule rho_open_cofinite[OF _ rho]) (use fresh in \<open>simp add: binder_names_def\<close>)
  show "AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C))"
  proof (intro conjI)
    show "AnnTyping G A a_Star" by (rule A)
    show "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))" by (rule rho_x)
    show "\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
        T = a_Pi r A (close_tm_name 0 x C)"
      by (rule exI[where x="open_tm_wrt_tm B (a_Var_f x)"])
        (simp add: open_x close_open_name_tm[OF xt] T)
  qed
next
  assume "AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C))"
  then obtain C where A: "AnnTyping G A a_Star"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    and body: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C"
    and T: "T = a_Pi r A (close_tm_name 0 x C)" by blast
  show "AnnTyping G (a_Abs r A a) T"
    unfolding T by (rule core_Abs_at_name[OF ctx core fresh A body rho])
qed

lemma AnnCtx_distinct_names: "AnnCtx G \<Longrightarrow> distinct (map fst G)"
proof (induction G)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  from Cons.prems show ?case
    by cases (auto intro: Cons.IH simp: fset_of_list_elem)
qed

definition constraint_types_match :: "tm \<Rightarrow> tm option \<Rightarrow> tm option \<Rightarrow> bool" where
  "constraint_types_match A P Q =
    (P = Some A \<and> (case Q of Some B \<Rightarrow> erase_tm A = erase_tm B | None \<Rightarrow> False))"

lemma constraint_types_match_typing:
  assumes a: "\<And>U. (P = Some U) = AnnTyping G a U"
    and b: "\<And>U. (Q = Some U) = AnnTyping G b U"
  shows "constraint_types_match A P Q = AnnPropWff G (Eq a b A)"
  unfolding constraint_types_match_def prop_typing
  by (simp only: a[symmetric] b[symmetric]) (cases Q, auto)

function (sequential) infer_core :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm option"
and infer_core_equality :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (tm \<times> tm) option"
and infer_core_iso :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (f_constraint \<times> f_constraint) option" where
  "infer_core G a_Star = Some a_Star"
| "infer_core G (a_Fam F) = (if F = Fix then Some FixTy else None)"
| "infer_core G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "infer_core G (a_Pi r A B) =
     (if infer_core G A = Some a_Star then
        let x = choose_binder G A B in
        if infer_core ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) = Some a_Star
        then Some a_Star else None
      else None)"
| "infer_core G (a_Abs r A a) =
     (if infer_core G A = Some a_Star then
        let x = choose_binder G A a;
            b = open_tm_wrt_tm a (a_Var_f x)
        in if r = Rel \<or> x |\<notin>| fv_tm_tm_tm (erase_tm b) then
             map_option (\<lambda>C. a_Pi r A (close_tm_name 0 x C)) (infer_core ((x, Tm A) # G) b)
           else None
      else None)"
| "infer_core G (a_App f r a) =
     (case infer_core G f of
        Some (a_Pi s A B) \<Rightarrow>
          if r = s \<and> infer_core G a = Some A then Some (open_tm_wrt_tm B a) else None
      | _ \<Rightarrow> None)"
| "infer_core G (a_Conv a (g_Refl A)) =
     (if infer_core G a = Some A \<and> infer_core G A = Some a_Star then Some A else None)"
| "infer_core G (a_CPi (Eq a b A) B) =
     (if core_term A \<and> constraint_types_match A (infer_core G a) (infer_core G b) then
        let x = choose_co_binder G (Eq a b A) B in
        if infer_core ((x, Co (Eq a b A)) # G) (open_tm_wrt_co B (g_Var_f x)) = Some a_Star then Some a_Star else None
      else None)"
| "infer_core G (a_CAbs (Eq a b A) c) =
     (if core_term A \<and> constraint_types_match A (infer_core G a) (infer_core G b) then
        let x = choose_co_binder G (Eq a b A) c in
        map_option (\<lambda>C. a_CPi (Eq a b A) (close_co_in_tm 0 x C))
          (infer_core ((x, Co (Eq a b A)) # G) (open_tm_wrt_co c (g_Var_f x)))
      else None)"
| "infer_core G (a_Conv a (g_Refl2 l r g)) =
     (if infer_core_equality G (ctx_dom G) (g_Refl2 l r g) = Some (l,r)
         \<and> infer_core G a = Some l \<and> infer_core G r = Some a_Star then Some r else None)"
| "infer_core G (a_Conv a (g_Beta l r)) =
     (if infer_core_equality G (ctx_dom G) (g_Beta l r) = Some (l,r)
         \<and> infer_core G a = Some l \<and> infer_core G r = Some a_Star then Some r else None)"
| "infer_core G (a_Conv a (g_PiFst g)) =
     (case infer_core_equality G (ctx_dom G) (g_PiFst g) of
        Some (A,B) \<Rightarrow> if infer_core G a = Some A then Some B else None
      | None \<Rightarrow> None)"
| "infer_core G (a_CApp f g) =
     (case infer_core G f of
        Some (a_CPi (Eq l r A) B) \<Rightarrow>
          if infer_core_equality G (ctx_dom G) g = Some (l,r) then Some (open_tm_wrt_co B g) else None
      | _ \<Rightarrow> None)"
| "infer_core G t = None"
| "infer_core_equality G D (g_Refl a) = (if infer_core G a \<noteq> None then Some (a,a) else None)"
| "infer_core_equality G D (g_Refl2 a b g) =
     (case (infer_core G a, infer_core G b) of
        (Some A, Some B) \<Rightarrow>
          if erase_tm a = erase_tm b \<and> infer_core_equality G (ctx_dom G) g = Some (A,B) then Some (a,b) else None
      | _ \<Rightarrow> None)"
| "infer_core_equality G D (g_Beta a b) =
     (case (infer_core G a, infer_core G b) of
        (Some A, Some B) \<Rightarrow>
          if erase_tm A = erase_tm B \<and> beta_check (erase_tm a) (erase_tm b) then Some (a,b) else None
      | _ \<Rightarrow> None)"
| "infer_core_equality G D (g_PiFst g) =
     (case infer_core_equality G D g of
        Some (a_Pi r A B, a_Pi s C E) \<Rightarrow> if r = s then Some (A,C) else None
      | _ \<Rightarrow> None)"
| "infer_core_equality G D (g_Var_f c) =
     (if c |\<in>| D then
        case map_of G c of Some (Co (Eq a b A)) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None
      else None)"
| "infer_core_equality G D (g_Cast g h) =
    (case infer_core_iso G D h of
       Some (Eq l r A, Eq a b B) \<Rightarrow> if infer_core_equality G D g = Some (l,r) then Some (a,b) else None
     | None \<Rightarrow> None)"
| "infer_core_equality G D (g_Sym g) =
    (if explicit_compatibility g
     then map_option (\<lambda>(a,b). (b,a)) (infer_core_equality G D g) else None)"
| "infer_core_equality G D (g_Trans g h) =
    (if explicit_compatibility g then
       case (infer_core_equality G D g, infer_core_equality G D h) of
         (Some (a,b), Some (c,d)) \<Rightarrow> if b = c then Some (a,d) else None
       | _ \<Rightarrow> None
     else None)"
| "infer_core_equality G D g = None"
| "infer_core_iso G D (g_CPiFst g) =
    (case infer_core_equality G D g of
       Some (a_CPi phi A, a_CPi psi B) \<Rightarrow> Some (phi,psi)
     | _ \<Rightarrow> None)"
| "infer_core_iso G D (g_Sym g) =
    map_option (\<lambda>(phi,psi). (psi,phi)) (infer_core_iso G D g)"
| "infer_core_iso G D (g_IsoConv (Eq a b A) (Eq u v B) g) =
    (if core_term A \<and> core_term B \<and> infer_core_equality G D g = Some (A,B)
        \<and> constraint_types_match A (infer_core G a) (infer_core G b)
        \<and> constraint_types_match B (infer_core G u) (infer_core G v)
        \<and> erase_tm a = erase_tm u \<and> erase_tm b = erase_tm v
     then Some (Eq a b A, Eq u v B) else None)"
| "infer_core_iso G D g = None"
  by pat_completeness auto
termination
  by (relation "measure (case_sum (size \<circ> snd) (case_sum (size \<circ> snd \<circ> snd) (size \<circ> snd \<circ> snd)))") (auto simp: open_fresh_size_tm size_open_co_tm)

lemma ctx_dom_mono:
  "set G \<subseteq> set H \<Longrightarrow> ctx_dom G |\<subseteq>| ctx_dom H"
  by (simp add: fsubset_iff fimage.rep_eq fset_of_list.rep_eq) blast

lemmas weaken_Conv_rule = An_Conv
lemmas weaken_CApp_rule = An_CApp
lemmas weaken_EraseEq_rule = An_EraseEq
lemmas weaken_Sym_rule = An_Sym
lemmas weaken_Trans_rule = An_Trans
lemmas weaken_AppCong_rule = An_AppCong
lemmas weaken_PiSnd_rule = An_PiSnd
lemmas weaken_CAppCong_rule = An_CAppCong
lemmas weaken_CPiSnd_rule = An_CPiSnd
lemmas weaken_Cast_rule = An_Cast

lemma ann_ctx_extend_tm:
  assumes "AnnCtx H" "AnnTyping H A a_Star" "x |\<notin>| ctx_dom H"
  shows "AnnCtx ((x, Tm A) # H)"
  using An_ConsTm[OF assms] by simp

lemma ann_ctx_extend_co:
  assumes "AnnCtx H" "AnnPropWff H p" "x |\<notin>| ctx_dom H"
  shows "AnnCtx ((x, Co p) # H)"
  using An_ConsCo[OF assms] by simp

lemma cofinite_weaken_binding:
  assumes lift: "\<And>x K. x |\<notin>| L \<Longrightarrow> set ((x, s) # G) \<subseteq> set K \<Longrightarrow>
      AnnCtx K \<Longrightarrow> P K x"
    and sub: "set G \<subseteq> set H"
    and extend: "\<And>x. x |\<notin>| ctx_dom H \<Longrightarrow> AnnCtx ((x, s) # H)"
  shows "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> P ((x, s) # H) x"
proof (intro allI impI)
  fix x assume x: "x |\<notin>| (L |\<union>| ctx_dom H)"
  have "set ((x, s) # G) \<subseteq> set ((x, s) # H)" using sub by auto
  thus "P ((x, s) # H) x" using x by (intro lift extend) auto
qed

lemma ann_prop_weaken:
  "AnnPropWff G p \<Longrightarrow> \<forall>H. set G \<subseteq> set H \<longrightarrow> AnnCtx H \<longrightarrow> AnnPropWff H p"
and ann_typing_weaken:
  "AnnTyping G a A \<Longrightarrow> \<forall>H. set G \<subseteq> set H \<longrightarrow> AnnCtx H \<longrightarrow> AnnTyping H a A"
and ann_iso_weaken:
  "AnnIso G D g p q \<Longrightarrow> \<forall>H E. set G \<subseteq> set H \<longrightarrow> AnnCtx H \<longrightarrow>
     D |\<subseteq>| E \<longrightarrow> AnnIso H E g p q"
and ann_equality_weaken:
  "AnnDefEq G D g a b \<Longrightarrow> \<forall>H E. set G \<subseteq> set H \<longrightarrow> AnnCtx H \<longrightarrow>
     D |\<subseteq>| E \<longrightarrow> AnnDefEq H E g a b"
and "AnnCtx G \<Longrightarrow> True"
and "AnnSig sg \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have A: "AnnTyping H A a_Star" using H An_Pi.IH(2) by blast
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x, Tm A) # H) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_tm[OF H(2) A]])
         (use An_Pi.IH(1)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    show "AnnTyping H (a_Pi rho A B) a_Star"
      by (rule core_pi_intro[OF body A])
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have A: "AnnTyping H A a_Star" using H An_Abs.IH(1) by blast
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x, Tm A) # H) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_tm[OF H(2) A]])
         (use An_Abs.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    show "AnnTyping H (a_Abs rho A a) (a_Pi rho A B)"
      by (rule core_abs_intro[OF A body]) (use An_Abs.hyps(2) in auto)
  qed
next
  case (An_CPi G p L B)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have p: "AnnPropWff H p" using H An_CPi.IH(1) by blast
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x, Co p) # H) (open_tm_wrt_co B (g_Var_f x)) a_Star"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_co[OF H(2) p]])
         (use An_CPi.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    show "AnnTyping H (a_CPi p B) a_Star"
      by (rule core_cpi_intro[OF p body])
  qed
next
  case (An_CAbs G p L a B)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have p: "AnnPropWff H p" using H An_CAbs.IH(1) by blast
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x, Co p) # H) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_co[OF H(2) p]])
         (use An_CAbs.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    show "AnnTyping H (a_CAbs p a) (a_CPi p B)"
      by (rule core_cabs_intro[OF p body])
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have "AnnTyping H (a_Pi rho A1 B1) a_Star" using H An_PiCong.IH(3) by blast
    then have A: "AnnTyping H A1 a_Star" by (auto elim!: AnnTyping_PiE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x, Tm A1) # H) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_tm[OF H(2) A]])
         (use H(3) An_PiCong.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    have first: "AnnDefEq H E g1 A1 A2" using An_PiCong.IH(1) H by blast
    have ty3: "AnnTyping H (a_Pi rho A1 B1) a_Star" using An_PiCong.IH(3) H by blast
    have ty4: "AnnTyping H (a_Pi rho A1 B2) a_Star" using An_PiCong.IH(4) H by blast
    have ty5: "AnnTyping H (a_Pi rho A2 B3) a_Star" using An_PiCong.IH(5) H by blast
    show "AnnDefEq H E (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      by (rule AnnDefEq_Intro_PiCong[where L="L |\<union>| ctx_dom H", simplified, OF first body[simplified] _ ty3 ty4 ty5])
         (use An_PiCong.hyps in auto)+
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have A: "AnnTyping H A1 a_Star" using H An_AbsCong.IH by blast
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x, Tm A1) # H) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_tm[OF H(2) A]])
         (use H(3) An_AbsCong.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    have first: "AnnDefEq H E g1 A1 A2" using An_AbsCong.IH(1) H by blast
    have ty3: "AnnTyping H A1 a_Star" using An_AbsCong.IH(3) H by blast
    have ty4: "AnnTyping H A2 a_Star" using An_AbsCong.IH(4) H by blast
    have ty5: "AnnTyping H (a_Abs rho A1 b2) B" using An_AbsCong.IH(5) H by blast
    show "AnnDefEq H E (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      by (rule AnnDefEq_Intro_AbsCong[where L="L |\<union>| ctx_dom H", simplified, OF first body[simplified] _ ty3 ty4 _ _ ty5])
         (use An_AbsCong.hyps in auto)+
  qed
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have "AnnTyping H (a_CPi p B1) a_Star" using H An_CPiCong.IH(3) by blast
    then have p: "AnnPropWff H p" by (auto elim!: AnnTyping_CPiE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x, Co p) # H) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_co[OF H(2) p]])
         (use H(3) An_CPiCong.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    have first: "AnnIso H E g1 p q" using An_CPiCong.IH(1) H by blast
    have ty3: "AnnTyping H (a_CPi p B1) a_Star" using An_CPiCong.IH(3) H by blast
    have ty4: "AnnTyping H (a_CPi q B3) a_Star" using An_CPiCong.IH(4) H by blast
    have ty5: "AnnTyping H (a_CPi p B2) a_Star" using An_CPiCong.IH(5) H by blast
    show "AnnDefEq H E (g_CPiCong g1 g3) (a_CPi p B1) (a_CPi q B3)"
      by (rule AnnDefEq_Intro_CPiCong[where L="L |\<union>| ctx_dom H", simplified, OF first body[simplified] _ ty3 ty4 ty5])
         (use An_CPiCong.hyps in auto)+
  qed
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have "AnnTyping H (a_CAbs p a1) (a_CPi p B1)" using H An_CAbsCong.IH(3) by blast
    then have p: "AnnPropWff H p" by (auto elim!: AnnTyping_CAbsE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| ctx_dom H) \<longrightarrow> AnnDefEq ((x, Co p) # H) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
      by (rule cofinite_weaken_binding[OF _ H(1) ann_ctx_extend_co[OF H(2) p]])
         (use H(3) An_CAbsCong.IH(2)[rule_format, THEN conjunct2, rule_format] in \<open>simp\<close>)+
    have first: "AnnIso H E g1 p q" using An_CAbsCong.IH(1) H by blast
    have ty3: "AnnTyping H (a_CAbs p a1) (a_CPi p B1)" using An_CAbsCong.IH(3) H by blast
    have ty4: "AnnTyping H (a_CAbs p a2) B" using An_CAbsCong.IH(4) H by blast
    have ty5: "AnnTyping H (a_CAbs q a3) (a_CPi q B2)" using An_CAbsCong.IH(5) H by blast
    have last: "AnnDefEq H (ctx_dom H) g4 (a_CPi p B1) (a_CPi q B2)"
      using An_CAbsCong.IH(6) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_CAbsCong g1 g3 g4) (a_CAbs p a1) (a_CAbs q a3)"
      by (rule AnnDefEq_Intro_CAbsCong[where L="L |\<union>| ctx_dom H", simplified, OF first body[simplified] _ ty3 ty4 ty5 last[simplified]])
         (use An_CAbsCong.hyps in auto)+
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have p1: "AnnTyping H a A"
      using An_Conv.IH(1) H by simp
    have p2: "AnnDefEq H (ctx_dom H) g A B"
      using An_Conv.IH(2) H ctx_dom_mono[OF H(1)] by simp
    have p3: "AnnTyping H B a_Star"
      using An_Conv.IH(3) H by simp
    show "AnnTyping H (a_Conv a g) B" by (rule weaken_Conv_rule[OF p1 p2 p3])
  qed
next
  case (An_CApp G a1 a b A B g)
  show ?case
  proof (intro allI impI)
    fix H assume H: "set G \<subseteq> set H" "AnnCtx H"
    have p1: "AnnTyping H a1 (a_CPi (Eq a b A) B)"
      using An_CApp.IH(1) H by simp
    have p2: "AnnDefEq H (ctx_dom H) g a b"
      using An_CApp.IH(2) H ctx_dom_mono[OF H(1)] by simp
    show "AnnTyping H (a_CApp a1 g) (open_tm_wrt_co B g)" by (rule weaken_CApp_rule[OF p1 p2])
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnTyping H a A"
      using An_EraseEq.IH(1) H by simp
    have p2: "AnnTyping H b B"
      using An_EraseEq.IH(2) H by simp
    have p3: "AnnDefEq H (ctx_dom H) g A B"
      using An_EraseEq.IH(3) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_Refl2 a b g) a b" by (rule weaken_EraseEq_rule[OF p1 p2 An_EraseEq.hyps(3) p3])
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnTyping H b B"
      using An_Sym.IH(1) H by simp
    have p2: "AnnTyping H a A"
      using An_Sym.IH(2) H by simp
    have p3: "AnnDefEq H (ctx_dom H) g1 B A"
      using An_Sym.IH(3) H ctx_dom_mono[OF H(1)] by simp
    have p4: "AnnDefEq H E g b a"
      using An_Sym.IH(4) H by simp
    show "AnnDefEq H E (g_Sym g) a b" by (rule weaken_Sym_rule[OF p1 p2 p3 p4])
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 a a1"
      using An_Trans.IH(1) H by simp
    have p2: "AnnDefEq H E g2 a1 b"
      using An_Trans.IH(2) H by simp
    have p3: "AnnTyping H a A"
      using An_Trans.IH(3) H by simp
    have p4: "AnnTyping H a1 A1"
      using An_Trans.IH(4) H by simp
    have p5: "AnnDefEq H (ctx_dom H) g3 A A1"
      using An_Trans.IH(5) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_Trans g1 g2) a b" by (rule weaken_Trans_rule[OF p1 p2 p3 p4 p5])
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 a1 b1"
      using An_AppCong.IH(1) H by simp
    have p2: "AnnDefEq H E g2 a2 b2"
      using An_AppCong.IH(2) H by simp
    have p3: "AnnTyping H (a_App a1 rho a2) A"
      using An_AppCong.IH(3) H by simp
    have p4: "AnnTyping H (a_App b1 rho b2) B"
      using An_AppCong.IH(4) H by simp
    have p5: "AnnDefEq H (ctx_dom H) g3 A B"
      using An_AppCong.IH(5) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_AppCong g1 rho g2) (a_App a1 rho a2) (a_App b1 rho b2)" by (rule weaken_AppCong_rule[OF p1 p2 p3 p4 p5])
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 (a_Pi rho A1 B1) (a_Pi rho A2 B2)"
      using An_PiSnd.IH(1) H by simp
    have p2: "AnnDefEq H E g2 a1 a2"
      using An_PiSnd.IH(2) H by simp
    have p3: "AnnTyping H a1 A1"
      using An_PiSnd.IH(3) H by simp
    have p4: "AnnTyping H a2 A2"
      using An_PiSnd.IH(4) H by simp
    show "AnnDefEq H E (g_PiSnd g1 g2) (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2)" by (rule weaken_PiSnd_rule[OF p1 p2 p3 p4])
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 a1 b1"
      using An_CAppCong.IH(1) H by simp
    have p2: "AnnDefEq H (ctx_dom H) g2 a2 b2"
      using An_CAppCong.IH(2) H ctx_dom_mono[OF H(1)] by simp
    have p3: "AnnDefEq H (ctx_dom H) g3 a3 b3"
      using An_CAppCong.IH(3) H ctx_dom_mono[OF H(1)] by simp
    have p4: "AnnTyping H (a_CApp a1 g2) A"
      using An_CAppCong.IH(4) H by simp
    have p5: "AnnTyping H (a_CApp b1 g3) B"
      using An_CAppCong.IH(5) H by simp
    have p6: "AnnDefEq H (ctx_dom H) g4 A B"
      using An_CAppCong.IH(6) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_CAppCong g1 g2 g3) (a_CApp a1 g2) (a_CApp b1 g3)" by (rule weaken_CAppCong_rule[OF p1 p2 p3 p4 p5 p6])
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 (a_CPi (Eq a a' A) B1) (a_CPi (Eq b b' B) B2)"
      using An_CPiSnd.IH(1) H by simp
    have p2: "AnnDefEq H (ctx_dom H) g2 a a'"
      using An_CPiSnd.IH(2) H ctx_dom_mono[OF H(1)] by simp
    have p3: "AnnDefEq H (ctx_dom H) g3 b b'"
      using An_CPiSnd.IH(3) H ctx_dom_mono[OF H(1)] by simp
    show "AnnDefEq H E (g_CPiSnd g1 g2 g3) (open_tm_wrt_co B1 g2) (open_tm_wrt_co B2 g3)" by (rule weaken_CPiSnd_rule[OF p1 p2 p3])
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E assume H: "set G \<subseteq> set H" "AnnCtx H" "D |\<subseteq>| E"
    have p1: "AnnDefEq H E g1 a a'"
      using An_Cast.IH(1) H by simp
    have p2: "AnnIso H E g2 (Eq a a' A) (Eq b b' B)"
      using An_Cast.IH(2) H by simp
    show "AnnDefEq H E (g_Cast g1 g2) b b'" by (rule weaken_Cast_rule[OF p1 p2])
  qed
qed (auto intro: An_Wff An_Star An_Var An_App An_Fam An_Conv[simplified] An_CApp[simplified] An_Assn An_Refl An_EraseEq[simplified]
      An_Sym[simplified] An_Trans[simplified] An_Beta An_PiFst An_PiSnd An_AppCong An_CPiFst An_IsoSym An_IsoConv An_Cast
      An_IsoSnd An_CPiSnd[simplified] An_CAppCong[simplified] An_PropCong ctx_dom_mono[simplified] dest: fsubsetD)+

lemma context_co_annotation:
  assumes "AnnCtx G" "(c, Co phi) \<in> set G"
  shows "\<exists>H. set H \<subseteq> set G \<and> AnnPropWff H phi"
  using assms
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  from Cons.prems(1) show ?case
  proof cases
    case (An_ConsTm A x H)
    then show ?thesis using Cons.IH Cons.prems(2) by auto
  next
    case (An_ConsCo psi x H)
    then show ?thesis using Cons.IH Cons.prems(2) by auto
  qed
qed

lemma core_context_co_wff:
  assumes ctx: "AnnCtx G" and core: "core_context G" and bind: "(c, Co phi) \<in> set G"
  shows "AnnPropWff G phi"
proof -
  obtain H where sub: "set H \<subseteq> set G" and h: "AnnPropWff H phi"
    using context_co_annotation[OF ctx bind] by blast
  show ?thesis by (rule ann_prop_weaken[OF h, rule_format, OF sub ctx])
qed

lemma context_tm_annotation:
  assumes "AnnCtx G" "(x, Tm A) \<in> set G"
  shows "\<exists>H. set H \<subseteq> set G \<and> AnnTyping H A a_Star"
  using assms
proof (induction G rule: list.induct)
  case Nil
  then show ?case by simp
next
  case (Cons e G)
  from Cons.prems(1) show ?case
  proof cases
    case (An_ConsTm B y H)
    then show ?thesis using Cons.IH Cons.prems(2) by auto
  next
    case (An_ConsCo phi y H)
    then show ?thesis using Cons.IH Cons.prems(2) by auto
  qed
qed

lemma context_tm_kind:
  assumes ctx: "AnnCtx G" and bind: "(x, Tm A) \<in> set G"
  shows "AnnTyping G A a_Star"
proof -
  obtain H where sub: "set H \<subseteq> set G" and kind: "AnnTyping H A a_Star"
    using context_tm_annotation[OF ctx bind] by blast
  show ?thesis by (rule ann_typing_weaken[OF kind, rule_format, OF sub ctx])
qed

lemma app_typing:
  "AnnTyping G (a_App f rho a) T =
   (\<exists>A B. AnnTyping G f (a_Pi rho A B) \<and> AnnTyping G a A \<and> T = open_tm_wrt_tm B a)"
  by (blast intro: An_App elim: AnnTyping_AppE)

lemma reflexive_conversion_typing:
  "AnnTyping G (a_Conv a (g_Refl A)) T =
   (T = A \<and> AnnTyping G a A \<and> AnnTyping G A a_Star)"
  by (auto intro: An_Conv An_Refl elim!: AnnTyping_ConvE AnnDefEq_ReflE)

inductive_cases AnnDefEq_EraseEqE: "AnnDefEq G D (g_Refl2 a b g) l r"

lemma equality_reflexivity_typing:
  "AnnDefEq G D (g_Refl a) l r = (l = a \<and> r = a \<and> (\<exists>A. AnnTyping G a A))"
  by (blast intro: An_Refl elim: AnnDefEq_ReflE)

lemma equality_erasure_typing:
  "AnnDefEq G D (g_Refl2 a b g) l r = (l = a \<and> r = b \<and> erase_tm a = erase_tm b \<and>
     (\<exists>A B. AnnTyping G a A \<and> AnnTyping G b B \<and> AnnDefEq G (ctx_dom G) g A B))"
  unfolding fset_of_list_map
  by (blast intro: An_EraseEq[simplified] elim: AnnDefEq_EraseEqE)

lemma erasure_conversion_typing:
  "AnnTyping G (a_Conv a (g_Refl2 l r g)) T =
    (T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
     AnnDefEq G (ctx_dom G) (g_Refl2 l r g) l r)"
proof
  assume h: "AnnTyping G (a_Conv a (g_Refl2 l r g)) T"
  from h obtain U where a: "AnnTyping G a U" and star: "AnnTyping G T a_Star"
    and eq: "AnnDefEq G (fst |`| fset_of_list G) (g_Refl2 l r g) U T"
    by (rule AnnTyping_ConvE)
  have "U = l" "T = r" using eq by (auto elim: AnnDefEq_EraseEqE)
  then show "T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
    AnnDefEq G (ctx_dom G) (g_Refl2 l r g) l r"
    using a star eq by simp
next
  assume "T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
    AnnDefEq G (ctx_dom G) (g_Refl2 l r g) l r"
  then show "AnnTyping G (a_Conv a (g_Refl2 l r g)) T" by (auto intro: An_Conv)
qed

inductive_cases AnnDefEq_BetaE: "AnnDefEq G D (g_Beta a b) l r"

lemma equality_beta_typing:
  "AnnDefEq G D (g_Beta a b) l r =
     (l = a \<and> r = b \<and> Beta (erase_tm a) (erase_tm b) \<and>
     (\<exists>A B. AnnTyping G a A \<and> AnnTyping G b B \<and> erase_tm A = erase_tm B))"
  by (blast intro: An_Beta elim: AnnDefEq_BetaE)

lemma beta_conversion_typing:
  "AnnTyping G (a_Conv a (g_Beta l r)) T =
    (T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
     AnnDefEq G (ctx_dom G) (g_Beta l r) l r)"
proof
  assume h: "AnnTyping G (a_Conv a (g_Beta l r)) T"
  from h obtain U where a: "AnnTyping G a U" and star: "AnnTyping G T a_Star"
    and eq: "AnnDefEq G (fst |`| fset_of_list G) (g_Beta l r) U T"
    by (rule AnnTyping_ConvE)
  have "U = l" "T = r" using eq by (auto elim: AnnDefEq_BetaE)
  then show "T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
    AnnDefEq G (ctx_dom G) (g_Beta l r) l r"
    using a star eq by simp
next
  assume "T = r \<and> AnnTyping G a l \<and> AnnTyping G r a_Star \<and>
    AnnDefEq G (ctx_dom G) (g_Beta l r) l r"
  then show "AnnTyping G (a_Conv a (g_Beta l r)) T" by (auto intro: An_Conv)
qed

lemma core_equality_ends_aux:
  "AnnPropWff G phi \<Longrightarrow> True"
and "AnnTyping G a A \<Longrightarrow> True"
and core_iso_propositions:
  "AnnIso G D g phi psi \<Longrightarrow> core_iso g \<longrightarrow> core_context G \<longrightarrow>
     AnnPropWff G phi \<and> AnnPropWff G psi"
and core_equality_ends:
  "AnnDefEq G D g a b \<Longrightarrow> core_co g \<longrightarrow> core_context G \<longrightarrow>
     (\<exists>A B. AnnTyping G a A \<and> AnnTyping G b B)"
and "AnnCtx G \<Longrightarrow> True"
and "AnnSig sg \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof (intro impI)
    assume "core_co (g_PiFst g)" and "core_context G"
    then obtain T1 T2 where "AnnTyping G (a_Pi rho A1 B1) T1" and "AnnTyping G (a_Pi rho A2 B2) T2"
      using An_PiFst.IH by auto
    then have "AnnTyping G A1 a_Star" and "AnnTyping G A2 a_Star" by (auto elim!: AnnTyping_PiE)
    then show "\<exists>A B. AnnTyping G A1 A \<and> AnnTyping G A2 B" by blast
  qed
next
  case (An_Assn G c a b A D)
  show ?case
  proof (intro impI)
    assume "core_co (g_Var_f c)" and ctx: "core_context G"
    have ann: "AnnPropWff G (Eq a b A)"
      by (rule core_context_co_wff[OF An_Assn.hyps(1) ctx An_Assn.hyps(2)])
    then show "\<exists>A B. AnnTyping G a A \<and> AnnTyping G b B" by (blast elim: AnnPropWff_EqE)
  qed
next
  case (An_CPiFst G D g phi1 A2 phi2 B2)
  show ?case
  proof (intro impI)
    assume "core_iso (g_CPiFst g)" and "core_context G"
    then obtain T1 T2 where "AnnTyping G (a_CPi phi1 A2) T1" and "AnnTyping G (a_CPi phi2 B2) T2"
      using An_CPiFst.IH by auto
    then show "AnnPropWff G phi1 \<and> AnnPropWff G phi2" by (auto elim!: AnnTyping_CPiE)
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  then show ?case by auto
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro impI)
    assume "core_co (g_Cast g1 g2)" and "core_context G"
    then have "AnnPropWff G (Eq b b' B)" using An_Cast.IH by simp
    then show "\<exists>A B. AnnTyping G b A \<and> AnnTyping G b' B" by (blast elim: AnnPropWff_EqE)
  qed
qed auto

inductive_cases AnnDefEq_PiFstE: "AnnDefEq G D (g_PiFst g) l r"

lemma equality_projection_typing:
  "AnnDefEq G D (g_PiFst g) l r =
    (\<exists>rho L R. AnnDefEq G D g (a_Pi rho l L) (a_Pi rho r R))"
  by (blast intro: An_PiFst elim: AnnDefEq_PiFstE)

lemma projection_conversion_typing:
  assumes g: "core_co g" and ctx: "core_context G"
  shows "AnnTyping G (a_Conv a (g_PiFst g)) T =
    (\<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) (g_PiFst g) A T)"
proof
  assume "AnnTyping G (a_Conv a (g_PiFst g)) T"
  then obtain A where "AnnTyping G a A" and "AnnDefEq G (fst |`| fset_of_list G) (g_PiFst g) A T"
    by (rule AnnTyping_ConvE)
  then show "\<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) (g_PiFst g) A T"
    unfolding fset_of_list_map by blast
next
  assume "\<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) (g_PiFst g) A T"
  then obtain A where a: "AnnTyping G a A" and eq: "AnnDefEq G (ctx_dom G) (g_PiFst g) A T" by blast
  then obtain rho L R where pair: "AnnDefEq G (ctx_dom G) g (a_Pi rho A L) (a_Pi rho T R)"
    using equality_projection_typing by blast
  have star: "AnnTyping G T a_Star"
    using core_equality_ends[OF pair] g ctx by (blast elim: AnnTyping_PiE)
  show "AnnTyping G (a_Conv a (g_PiFst g)) T" by (rule An_Conv[OF a eq star])
qed

inductive_cases AnnDefEq_AssnE: "AnnDefEq G D (g_Var_f c) l r"

lemma equality_assumption_typing:
  assumes "AnnCtx G"
  shows "AnnDefEq G D (g_Var_f c) l r = (c |\<in>| D \<and> (\<exists>A. map_of G c = Some (Co (Eq l r A))))"
  using assms AnnCtx_distinct_names[OF assms]
  by (simp add: map_of_eq_Some_iff; blast intro: An_Assn elim: AnnDefEq_AssnE)

inductive_cases AnnIso_CPiFstE: "AnnIso G D (g_CPiFst g) phi psi"
  and AnnIso_SymE: "AnnIso G D (g_Sym g) phi psi"
  and AnnDefEq_CastE: "AnnDefEq G D (g_Cast g h) a b"

lemma iso_projection_typing:
  "AnnIso G D (g_CPiFst g) phi psi = (\<exists>A B. AnnDefEq G D g (a_CPi phi A) (a_CPi psi B))"
  by (blast intro: An_CPiFst elim: AnnIso_CPiFstE)

lemma iso_symmetry_typing:
  "AnnIso G D (g_Sym g) phi psi = AnnIso G D g psi phi"
  by (blast intro: An_IsoSym elim: AnnIso_SymE)

lemma equality_cast_typing:
  "AnnDefEq G D (g_Cast g h) a b =
     (\<exists>l r A B. AnnDefEq G D g l r \<and> AnnIso G D h (Eq l r A) (Eq a b B))"
  by (blast intro: An_Cast elim: AnnDefEq_CastE)

inductive_cases AnnIso_ConvE: "AnnIso G D (g_IsoConv (Eq a b A) (Eq u v B) g) phi psi"

lemma iso_conversion_typing:
  "AnnIso G D (g_IsoConv (Eq a b A) (Eq u v B) g) phi psi =
    (phi = Eq a b A \<and> psi = Eq u v B \<and> AnnDefEq G D g A B
      \<and> AnnPropWff G (Eq a b A) \<and> AnnPropWff G (Eq u v B) \<and> erase_tm a = erase_tm u \<and> erase_tm b = erase_tm v)"
  by (blast intro: An_IsoConv elim: AnnIso_ConvE)

lemma infer_core_iso_step:
  assumes term_IH: "\<And>H a A. size a < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_term a \<Longrightarrow> (infer_core H a = Some A) = AnnTyping H a A"
    and co_IH: "\<And>H D h a b. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_co h \<Longrightarrow> (infer_core_equality H D h = Some (a,b)) = AnnDefEq H D h a b"
    and iso_IH: "\<And>H D h phi psi. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_iso h \<Longrightarrow> (infer_core_iso H D h = Some (phi,psi)) = AnnIso H D h phi psi"
    and ctx: "AnnCtx G" "core_context G" and fragment: "core_iso g"
  shows "(infer_core_iso G D g = Some (phi,psi)) = AnnIso G D g phi psi"
proof (cases g)
  case (g_CPiFst h)
  have ch: "core_co h" using fragment g_CPiFst by simp
  have eq: "(infer_core_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_CPiFst ctx ch)
  show ?thesis unfolding g_CPiFst iso_projection_typing
    by (simp only: infer_core_iso.simps eq[symmetric])
      (auto split: option.splits prod.splits tm.splits)
next
  case (g_Sym h)
  have ch: "core_iso h" using fragment g_Sym by simp
  have eq: "(infer_core_iso G D h = Some (psi,phi)) = AnnIso G D h psi phi"
    by (rule iso_IH) (simp_all add: g_Sym ctx ch)
  show ?thesis unfolding g_Sym iso_symmetry_typing
    by (simp only: infer_core_iso.simps eq[symmetric]) (auto split: option.splits prod.splits)
next
  case (g_IsoConv phi1 phi2 h)
  obtain a b A where phi1: "phi1 = Eq a b A" by (cases phi1) simp
  obtain u v B where phi2: "phi2 = Eq u v B" by (cases phi2) simp
  have ca: "core_term a" and cb: "core_term b" and cA: "core_term A"
    and cu: "core_term u" and cv: "core_term v" and cB: "core_term B" and ch: "core_co h"
    using fragment g_IsoConv phi1 phi2 by simp_all
  have a: "(infer_core G a = Some T) = AnnTyping G a T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx ca)
  have b: "(infer_core G b = Some T) = AnnTyping G b T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx cb)
  have u: "(infer_core G u = Some T) = AnnTyping G u T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx cu)
  have v: "(infer_core G v = Some T) = AnnTyping G v T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx cv)
  have eq: "(infer_core_equality G D h = Some (A,B)) = AnnDefEq G D h A B"
    by (rule co_IH) (simp_all add: g_IsoConv phi1 phi2 ctx ch)
  show ?thesis unfolding g_IsoConv phi1 phi2 iso_conversion_typing
    by (auto simp: eq cA cB constraint_types_match_typing[OF a b] constraint_types_match_typing[OF u v])
qed (insert fragment, simp_all)

inductive_cases AnnDefEq_SymE: "AnnDefEq G D (g_Sym g) a b"
  and AnnDefEq_TransE: "AnnDefEq G D (g_Trans g h) a b"

lemma explicit_symmetry_typing:
  assumes "explicit_compatibility g"
  shows "AnnDefEq G D (g_Sym g) a b = AnnDefEq G D g b a"
  using assms by (blast intro: An_Sym elim: AnnDefEq_SymE explicit_compatibility_typing)

lemma explicit_transitivity_typing:
  assumes "explicit_compatibility g"
  shows "AnnDefEq G D (g_Trans g h) a b =
    (\<exists>c. AnnDefEq G D g a c \<and> AnnDefEq G D h c b)"
  using assms by (blast intro: An_Trans elim: AnnDefEq_TransE explicit_compatibility_typing)

lemma infer_core_equality_step:
  assumes term_IH: "\<And>H a A. size a < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_term a \<Longrightarrow> (infer_core H a = Some A) = AnnTyping H a A"
    and co_IH: "\<And>H D h a b. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_co h \<Longrightarrow> (infer_core_equality H D h = Some (a,b)) = AnnDefEq H D h a b"
    and iso_IH: "\<And>H D h phi psi. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_iso h \<Longrightarrow> (infer_core_iso H D h = Some (phi,psi)) = AnnIso H D h phi psi"
    and ctx: "AnnCtx G" "core_context G" and fragment: "core_co g"
  shows "(infer_core_equality G D g = Some (l,r)) = AnnDefEq G D g l r"
proof (cases g)
  case (g_Refl a)
  have ca: "core_term a" using fragment g_Refl by simp
  have a_eq: "(infer_core G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Refl ctx ca)
  have has_a: "(\<exists>U. AnnTyping G a U) = (infer_core G a \<noteq> None)"
    unfolding not_None_eq using a_eq by blast
  show ?thesis unfolding g_Refl equality_reflexivity_typing has_a
    by auto
next
  case (g_Refl2 a b h)
  have ca: "core_term a" and cb: "core_term b" and ch: "core_co h"
    using fragment g_Refl2 by simp_all
  have a_eq: "(infer_core G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Refl2 ctx ca)
  have b_eq: "(infer_core G b = Some U) = AnnTyping G b U" for U
    by (rule term_IH) (simp_all add: g_Refl2 ctx cb)
  have co_eq: "(infer_core_equality G (ctx_dom G) h = Some (A,B)) = AnnDefEq G (ctx_dom G) h A B" for A B
    by (rule co_IH) (simp_all add: g_Refl2 ctx ch)
  show ?thesis unfolding g_Refl2 equality_erasure_typing
    by (simp only: infer_core_equality.simps a_eq[symmetric] b_eq[symmetric] co_eq[symmetric])
      (auto split: option.splits if_splits)
next
  case (g_Beta a b)
  have ca: "core_term a" and cb: "core_term b" using fragment g_Beta by simp_all
  have a_eq: "(infer_core G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Beta ctx ca)
  have b_eq: "(infer_core G b = Some U) = AnnTyping G b U" for U
    by (rule term_IH) (simp_all add: g_Beta ctx cb)
  show ?thesis unfolding g_Beta equality_beta_typing
    by (simp only: infer_core_equality.simps a_eq[symmetric] b_eq[symmetric] beta_check_correct)
      (auto split: option.splits if_splits)
next
  case (g_PiFst h)
  have ch: "core_co h" using fragment g_PiFst by simp
  have eq: "(infer_core_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_PiFst ctx ch)
  show ?thesis unfolding g_PiFst equality_projection_typing
    by (simp only: infer_core_equality.simps eq[symmetric])
      (auto split: option.splits prod.splits tm.splits if_splits)
next
  case (g_Var_f c)
  show ?thesis unfolding g_Var_f equality_assumption_typing[OF ctx(1)]
    by (auto split: option.splits f_sort.splits f_constraint.splits)
next
  case (g_Cast h k)
  have ch: "core_co h" and ck: "core_iso k" using fragment g_Cast by simp_all
  have eq: "(infer_core_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_Cast ctx ch)
  have iso: "(infer_core_iso G D k = Some (phi,psi)) = AnnIso G D k phi psi" for phi psi
    by (rule iso_IH) (simp_all add: g_Cast ctx ck)
  show ?thesis unfolding g_Cast equality_cast_typing
    by (simp only: infer_core_equality.simps iso[symmetric] eq[symmetric])
      (auto split: option.splits prod.splits f_constraint.splits if_splits)
next
  case (g_Sym h)
  have ch: "core_co h" and expl: "explicit_compatibility h" using fragment g_Sym by simp_all
  have eq: "(infer_core_equality G D h = Some (r,l)) = AnnDefEq G D h r l"
    by (rule co_IH) (simp_all add: g_Sym ctx ch)
  show ?thesis unfolding g_Sym explicit_symmetry_typing[OF expl]
    by (simp only: infer_core_equality.simps expl eq[symmetric]) (auto split: option.splits prod.splits)
next
  case (g_Trans h k)
  have ch: "core_co h" and ck: "core_co k" and expl: "explicit_compatibility h"
    using fragment g_Trans by simp_all
  have left: "(infer_core_equality G D h = Some (u,v)) = AnnDefEq G D h u v" for u v
    by (rule co_IH) (simp_all add: g_Trans ctx ch)
  have right: "(infer_core_equality G D k = Some (u,v)) = AnnDefEq G D k u v" for u v
    by (rule co_IH) (simp_all add: g_Trans ctx ck)
  show ?thesis unfolding g_Trans explicit_transitivity_typing[OF expl]
    by (simp only: infer_core_equality.simps expl left[symmetric] right[symmetric])
      (auto split: option.splits prod.splits if_splits)
next
  case (g_Var_b i)
  then show ?thesis by (auto elim: AnnDefEq.cases)
qed (insert fragment, simp_all)

lemma infer_core_term_step:
  assumes term_IH: "\<And>H a A. size a < size t \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_term a \<Longrightarrow> (infer_core H a = Some A) = AnnTyping H a A"
    and co_IH: "\<And>H D h a b. size h < size t \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    core_co h \<Longrightarrow> (infer_core_equality H D h = Some (a,b)) = AnnDefEq H D h a b"
    and ctx: "AnnCtx G" "core_context G" and fragment: "core_term t"
  shows "(infer_core G t = Some T) = AnnTyping G t T"
proof -
  have extend: "AnnCtx ((x, Tm A) # G)" if "AnnTyping G A a_Star" "x |\<notin>| ctx_dom G" for A x
    using An_ConsTm[OF ctx(1) that] by simp
  have extend_co: "AnnCtx ((x, Co phi) # G)"
    if "AnnPropWff G phi" "x |\<notin>| ctx_dom G" for phi x
    using An_ConsCo[OF ctx(1) that] by simp
  show ?thesis
  proof (cases t)
    case a_Star
    then show ?thesis using ctx(1) by (auto intro: An_Star elim: AnnTyping_StarE)
  next
    case (a_Fam F)
    then show ?thesis using ctx(1)
      by (auto simp: an_toplevel_def intro: AnnTyping_Fix elim: AnnTyping_FamE)
  next
    case (a_Var_f x)
    have fact: "AnnTyping G (a_Var_f x) T = (map_of G x = Some (Tm T))"
      using ctx(1) AnnCtx_distinct_names[OF ctx(1)]
      by (auto intro: An_Var elim: AnnTyping_VarE)
    show ?thesis unfolding a_Var_f fact by (auto split: option.splits f_sort.splits)
  next
    case (a_App f rho a)
    have cf: "core_term f" and ca: "core_term a" using fragment a_App by simp_all
    have f_eq: "(infer_core G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_App ctx cf)
    have a_eq: "(infer_core G a = Some U) = AnnTyping G a U" for U
      by (rule term_IH) (simp_all add: a_App ctx ca)
    show ?thesis unfolding a_App app_typing
      by (simp only: infer_core.simps f_eq[symmetric] a_eq[symmetric])
        (auto split: option.splits tm.splits if_splits)
  next
    case (a_Conv a g)
    have ca: "core_term a" and cg: "core_co g" using core_conv_parts fragment a_Conv by blast+
    show ?thesis
    proof (cases g)
      case (g_Refl A)
      have cA: "core_term A" using cg g_Refl by simp
      have a_eq: "(infer_core G a = Some A) = AnnTyping G a A"
        by (rule term_IH) (simp_all add: a_Conv g_Refl ctx ca)
      have A_eq: "(infer_core G A = Some a_Star) = AnnTyping G A a_Star"
        by (rule term_IH) (simp_all add: a_Conv g_Refl ctx cA)
      show ?thesis unfolding a_Conv g_Refl reflexive_conversion_typing
        by (auto simp: a_eq A_eq)
    next
      case (g_Refl2 l r h)
      have cl: "core_term l" and cr: "core_term r" and ch: "core_co h" using cg g_Refl2 by simp_all
      have a_eq: "(infer_core G a = Some l) = AnnTyping G a l"
        by (rule term_IH) (simp_all add: a_Conv g_Refl2 ctx ca)
      have r_eq: "(infer_core G r = Some a_Star) = AnnTyping G r a_Star"
        by (rule term_IH) (simp_all add: a_Conv g_Refl2 ctx cr)
      have g_eq: "(infer_core_equality G (ctx_dom G) (g_Refl2 l r h) = Some (l,r)) =
          AnnDefEq G (ctx_dom G) (g_Refl2 l r h) l r"
        by (rule co_IH) (simp_all add: a_Conv g_Refl2 ctx cg cl cr ch)
      show ?thesis unfolding a_Conv g_Refl2 erasure_conversion_typing
        by (simp only: infer_core.simps a_eq r_eq g_eq; auto)
    next
      case (g_Beta l r)
      have cl: "core_term l" and cr: "core_term r" using cg g_Beta by simp_all
      have a_eq: "(infer_core G a = Some l) = AnnTyping G a l"
        by (rule term_IH) (simp_all add: a_Conv g_Beta ctx ca)
      have r_eq: "(infer_core G r = Some a_Star) = AnnTyping G r a_Star"
        by (rule term_IH) (simp_all add: a_Conv g_Beta ctx cr)
      have g_eq: "(infer_core_equality G (ctx_dom G) (g_Beta l r) = Some (l,r)) =
          AnnDefEq G (ctx_dom G) (g_Beta l r) l r"
        by (rule co_IH) (simp_all add: a_Conv g_Beta ctx cl cr)
      show ?thesis unfolding a_Conv g_Beta beta_conversion_typing
        by (simp only: infer_core.simps a_eq r_eq g_eq; auto)
    next
      case (g_PiFst h)
      have ch: "core_co h" using cg g_PiFst by simp
      have a_eq: "(infer_core G a = Some U) = AnnTyping G a U" for U
        by (rule term_IH) (simp_all add: a_Conv g_PiFst ctx ca)
      have g_eq: "(infer_core_equality G (ctx_dom G) (g_PiFst h) = Some (l,r)) =
          AnnDefEq G (ctx_dom G) (g_PiFst h) l r" for l r
        by (rule co_IH) (simp_all add: a_Conv g_PiFst ctx ch)
      show ?thesis unfolding a_Conv g_PiFst projection_conversion_typing[OF ch ctx(2)]
        by (simp only: infer_core.simps a_eq[symmetric] g_eq[symmetric])
          (auto split: option.splits prod.splits if_splits)
    qed (insert fragment a_Conv, simp_all)

  next
    case (a_Pi r A B)
    let ?x = "choose_binder G A B"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm B (a_Var_f ?x)"
    have cA: "core_term A" and cB: "core_term B" using fragment a_Pi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A B] by (simp add: binder_names_def)
    have A_eq: "(infer_core G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Pi ctx cA)
    have b_eq: "(infer_core ?H ?b = Some a_Star) = AnnTyping ?H ?b a_Star"
      if A: "AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Pi extend[OF A fresh] ctx cA cB open_fresh_size_tm)
    show ?thesis unfolding a_Pi core_Pi_typing[OF ctx cA cB choose_binder_fresh]
      by (cases "AnnTyping G A a_Star") (auto simp: Let_def A_eq b_eq)
  next
    case (a_Abs r A a)
    let ?x = "choose_binder G A a"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm a (a_Var_f ?x)"
    have cA: "core_term A" and ca: "core_term a" using fragment a_Abs by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A a] by (simp add: binder_names_def)
    have A_eq: "(infer_core G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Abs ctx cA)
    have b_eq: "(infer_core ?H ?b = Some U) = AnnTyping ?H ?b U"
      if A: "AnnTyping G A a_Star" for U
      by (rule term_IH) (simp_all add: a_Abs extend[OF A fresh] ctx cA ca open_fresh_size_tm)
    show ?thesis
    proof (cases "AnnTyping G A a_Star")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_Abs core_Abs_typing[OF ctx cA ca choose_binder_fresh]
        using True by (auto simp: Let_def A_eq RhoCheck_exec b_typing split: option.splits if_splits)
    next
      case False
      then show ?thesis unfolding a_Abs core_Abs_typing[OF ctx cA ca choose_binder_fresh]
        by (simp add: A_eq)
    qed
  next
    case (a_CPi phi B)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p B"
    let ?H = "(?x, Co ?p) # G"
    have cn: "core_sort (Co ?p)" and cB: "core_term B"
      and cl: "core_term l" and cr: "core_term r" and cA: "core_term A"
      using fragment a_CPi phi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" B] by (simp add: binder_names_def)
    have l_eq: "(infer_core G l = Some U) = AnnTyping G l U" for U
      by (rule term_IH) (simp_all add: a_CPi phi ctx cl)
    have r_eq: "(infer_core G r = Some U) = AnnTyping G r U" for U
      by (rule term_IH) (simp_all add: a_CPi phi ctx cr)
    have check: "constraint_types_match A (infer_core G l) (infer_core G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(infer_core ?H (open_tm_wrt_co B (g_Var_f ?x)) = Some a_Star) =
        AnnTyping ?H (open_tm_wrt_co B (g_Var_f ?x)) a_Star"
      if "AnnPropWff G ?p"
      by (rule term_IH) (simp_all add: a_CPi phi extend_co[OF that fresh] ctx cB cn cl cr cA size_open_co_tm)
    show ?thesis unfolding a_CPi phi core_CPi_typing[OF ctx cn cB choose_binder_fresh]
      by (cases "AnnPropWff G ?p") (auto simp: Let_def check b_eq cA)
  next
    case (a_CAbs phi b)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p b"
    let ?H = "(?x, Co ?p) # G"
    have cn: "core_sort (Co ?p)" and cb: "core_term b"
      and cl: "core_term l" and cr: "core_term r" and cA: "core_term A"
      using fragment a_CAbs phi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" b] by (simp add: binder_names_def)
    have l_eq: "(infer_core G l = Some U) = AnnTyping G l U" for U
      by (rule term_IH) (simp_all add: a_CAbs phi ctx cl)
    have r_eq: "(infer_core G r = Some U) = AnnTyping G r U" for U
      by (rule term_IH) (simp_all add: a_CAbs phi ctx cr)
    have check: "constraint_types_match A (infer_core G l) (infer_core G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(infer_core ?H (open_tm_wrt_co b (g_Var_f ?x)) = Some U) =
        AnnTyping ?H (open_tm_wrt_co b (g_Var_f ?x)) U"
      if "AnnPropWff G ?p" for U
      by (rule term_IH) (simp_all add: a_CAbs phi extend_co[OF that fresh] ctx cb cn cl cr cA size_open_co_tm)
    show ?thesis
    proof (cases "AnnPropWff G ?p")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_CAbs phi core_CAbs_typing[OF ctx cn cb choose_binder_fresh]
        using True by (auto simp: Let_def check b_typing cA split: option.splits)
    next
      case False
      then show ?thesis unfolding a_CAbs phi core_CAbs_typing[OF ctx cn cb choose_binder_fresh]
        by (simp add: check cA)
    qed
  next
    case (a_CApp f g)
    have cf: "core_term f" and cg: "core_co g" using fragment a_CApp by simp_all
    have f_eq: "(infer_core G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_CApp ctx cf)
    have g_eq: "(infer_core_equality G (ctx_dom G) g = Some (l,r)) = AnnDefEq G (ctx_dom G) g l r" for l r
      by (rule co_IH) (simp_all add: a_CApp ctx cg)
    show ?thesis unfolding a_CApp capp_typing
      by (simp only: infer_core.simps f_eq[symmetric] g_eq[symmetric])
        (auto split: option.splits tm.splits f_constraint.splits if_splits)

  next
    case (a_Var_b n)
    then show ?thesis by (auto elim: AnnTyping.cases)
  qed (insert fragment, simp_all)
qed

lemma inference_correct_at_size:
  "(\<forall>G t T. size t = n \<longrightarrow> AnnCtx G \<longrightarrow> core_context G \<longrightarrow> core_term t \<longrightarrow>
    (infer_core G t = Some T) = AnnTyping G t T) \<and>
   (\<forall>G D g a b. size g = n \<longrightarrow> AnnCtx G \<longrightarrow> core_context G \<longrightarrow> core_co g \<longrightarrow>
    (infer_core_equality G D g = Some (a,b)) = AnnDefEq G D g a b) \<and>
   (\<forall>G D g phi psi. size g = n \<longrightarrow> AnnCtx G \<longrightarrow> core_context G \<longrightarrow> core_iso g \<longrightarrow>
    (infer_core_iso G D g = Some (phi,psi)) = AnnIso G D g phi psi)"
proof (induction n rule: less_induct)
  case (less n)
  have term_IH: "size u < n \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow> core_term u \<Longrightarrow>
    (infer_core H u = Some U) = AnnTyping H u U" for H u U
    using less by blast
  have co_IH: "size h < n \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow> core_co h \<Longrightarrow>
    (infer_core_equality H D h = Some (a,b)) = AnnDefEq H D h a b" for H D h a b
    using less by blast
  have iso_IH: "size h < n \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow> core_iso h \<Longrightarrow>
    (infer_core_iso H D h = Some (phi,psi)) = AnnIso H D h phi psi" for H D h phi psi
    using less by blast
  show ?case
  proof (intro conjI allI impI)
    fix G t T assume sz: "size t = n" and ctx: "AnnCtx G" "core_context G" and ct: "core_term t"
    show "(infer_core G t = Some T) = AnnTyping G t T"
      by (rule infer_core_term_step[OF _ _ ctx ct]) (metis sz term_IH co_IH)+
  next
    fix G D g a b assume sz: "size g = n" and ctx: "AnnCtx G" "core_context G" and cg: "core_co g"
    show "(infer_core_equality G D g = Some (a,b)) = AnnDefEq G D g a b"
      by (rule infer_core_equality_step[OF _ _ _ ctx cg]) (metis sz term_IH co_IH iso_IH)+
  next
    fix G D g phi psi assume sz: "size g = n" and ctx: "AnnCtx G" "core_context G" and cg: "core_iso g"
    show "(infer_core_iso G D g = Some (phi,psi)) = AnnIso G D g phi psi"
      by (rule infer_core_iso_step[OF _ _ _ ctx cg]) (metis sz term_IH co_IH iso_IH)+
  qed
qed

lemma infer_core_correct:
  "AnnCtx G \<Longrightarrow> core_context G \<Longrightarrow> core_term t \<Longrightarrow>
   (infer_core G t = Some T) = AnnTyping G t T"
  using inference_correct_at_size[of "size t"] by blast

lemma infer_core_equality_correct:
  "AnnCtx G \<Longrightarrow> core_context G \<Longrightarrow> core_co g \<Longrightarrow>
   (infer_core_equality G D g = Some (a,b)) = AnnDefEq G D g a b"
  using inference_correct_at_size[of "size g"] by blast

lemma infer_core_iso_correct:
  "AnnCtx G \<Longrightarrow> core_context G \<Longrightarrow> core_iso g \<Longrightarrow>
   (infer_core_iso G D g = Some (phi,psi)) = AnnIso G D g phi psi"
  using inference_correct_at_size[of "size g"] by blast

lemma infer_core_decides:
  assumes "core_term t"
  shows "case infer_core [] t of Some T \<Rightarrow> AnnTyping [] t T
    | None \<Rightarrow> (\<forall>T. \<not> AnnTyping [] t T)"
  using infer_core_correct[OF An_Empty core_context_empty assms]
  by (cases "infer_core [] t") auto

lemma infer_core_accepts_core:
  "infer_core G t = Some T \<Longrightarrow> core_term t"
and infer_core_equality_accepts_core:
  "infer_core_equality H E g = Some P \<Longrightarrow> core_co g"
and infer_core_iso_accepts_core:
  "infer_core_iso I F h = Some Q \<Longrightarrow> core_iso h"
  by (induction G t and H E g and I F h arbitrary: T and P and Q rule: infer_core_infer_core_equality_infer_core_iso.induct)
     (auto simp: Let_def not_None_eq constraint_types_match_def split: option.splits tm.splits prod.splits f_constraint.splits if_splits)

lemma infer_core_sound: "infer_core [] t = Some T \<Longrightarrow> AnnTyping [] t T"
  using infer_core_correct[OF An_Empty core_context_empty] infer_core_accepts_core
  by blast

subsection \<open>Principal candidates for the annotated judgments\<close>

text \<open>
  A candidate is the only possible output of its judgment. Candidate inference
  computes the output from the syntax and context. A successful candidate
  still requires checking the premises of the corresponding rule.
\<close>

lemma fsubset_cofinite_finsert:
  fixes L :: "nat fset"
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> A |\<subseteq>| finsert x B"
  shows "A |\<subseteq>| B"
proof (rule fsubsetI)
  fix y assume y: "y |\<in>| A"
  obtain x where x: "x |\<notin>| finsert y L" using fresh_name_exists[of "finsert y L"] by blast
  have "A |\<subseteq>| finsert x B" by (rule assms) (use x in simp)
  from fsubsetD[OF this y] show "y |\<in>| B" using x by auto
qed

lemma tm_body_support:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> free_names_tm p (open_tm_wrt_tm a (a_Var_f x))
    |\<subseteq>| name_domain p ((x, s) # G)"
  shows "free_names_tm p a |\<subseteq>| name_domain p G"
proof (rule fv_cofinite_open[where L=L])
  fix x assume x: "x |\<notin>| L"
  show "free_names_tm p (open_tm_wrt_tm a (a_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
    by (rule fsubset_trans[OF assms[OF x] name_domain_extend(2)])
qed

lemma tm_co_body_support:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> free_names_tm p (open_tm_wrt_co a (g_Var_f x))
    |\<subseteq>| name_domain p ((x, s) # G)"
  shows "free_names_tm p a |\<subseteq>| name_domain p G"
proof (rule fv_cofinite_open_co[where L=L])
  fix x assume x: "x |\<notin>| L"
  show "free_names_tm p (open_tm_wrt_co a (g_Var_f x)) |\<subseteq>| finsert x (name_domain p G)"
    by (rule fsubset_trans[OF assms[OF x] name_domain_extend(2)])
qed

lemma co_body_support:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> free_names_co p (open_co_wrt_tm g (a_Var_f x))
    |\<subseteq>| name_domain p ((x, s) # G)"
  shows "free_names_co p g |\<subseteq>| name_domain p G"
proof (rule fsubset_cofinite_finsert[where L=L])
  fix x assume x: "x |\<notin>| L"
  show "free_names_co p g |\<subseteq>| finsert x (name_domain p G)"
    by (rule fsubset_trans[OF fsubset_trans[OF plane_open_tm_lower_co assms[OF x]] name_domain_extend(2)])
qed

lemma co_co_body_support:
  assumes "\<And>x. x |\<notin>| L \<Longrightarrow> free_names_co p (open_co_wrt_co g (g_Var_f x))
    |\<subseteq>| name_domain p ((x, s) # G)"
  shows "free_names_co p g |\<subseteq>| name_domain p G"
proof (rule fsubset_cofinite_finsert[where L=L])
  fix x assume x: "x |\<notin>| L"
  show "free_names_co p g |\<subseteq>| finsert x (name_domain p G)"
    by (rule fsubset_trans[OF fsubset_trans[OF plane_open_co_lower_co assms[OF x]] name_domain_extend(2)])
qed

lemma converted_body_support:
  assumes b: "free_names_tm p b |\<subseteq>| D" and g: "free_names_co p g |\<subseteq>| D"
    and e: "\<And>x. x |\<notin>| L \<Longrightarrow>
      open_tm_wrt_tm c (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g))"
  shows "free_names_tm p c |\<subseteq>| D"
proof (rule fv_cofinite_open[where L=L])
  fix x assume x: "x |\<notin>| L"
  have arg: "free_names_tm p (a_Conv (a_Var_f x) (g_Sym g)) |\<subseteq>| finsert x D"
    using g by (cases p) (auto intro: fsubset_finsertI2)
  show "free_names_tm p (open_tm_wrt_tm c (a_Var_f x)) |\<subseteq>| finsert x D"
    unfolding e[OF x]
    by (rule fsubset_trans[OF plane_open_tm_upper_tm funion_least[OF fsubset_finsertI2[OF b] arg]])
qed

lemma open_tm_support_in:
  "free_names_tm p a |\<subseteq>| D \<Longrightarrow> free_names_tm p u |\<subseteq>| D \<Longrightarrow>
    free_names_tm p (open_tm_wrt_tm a u) |\<subseteq>| D"
  by (rule fsubset_trans[OF plane_open_tm_upper_tm funion_least])

lemma open_co_support_in:
  "free_names_tm p a |\<subseteq>| D \<Longrightarrow> free_names_co p g |\<subseteq>| D \<Longrightarrow>
    free_names_tm p (open_tm_wrt_co a g) |\<subseteq>| D"
  by (rule fsubset_trans[OF plane_open_co_upper_tm funion_least])

lemma ann_prop_support:
  "AnnPropWff G phi \<Longrightarrow> free_names_constraint p phi |\<subseteq>| name_domain p G"
and ann_typing_support:
  "AnnTyping G a A \<Longrightarrow> free_names_tm p a |\<subseteq>| name_domain p G
      \<and> free_names_tm p A |\<subseteq>| name_domain p G"
and ann_iso_support:
  "AnnIso G D g phi psi \<Longrightarrow> free_names_co p g |\<subseteq>| name_domain p G
      \<and> free_names_constraint p phi |\<subseteq>| name_domain p G \<and> free_names_constraint p psi |\<subseteq>| name_domain p G"
and ann_eq_support:
  "AnnDefEq G D g a b \<Longrightarrow> free_names_co p g |\<subseteq>| name_domain p G
      \<and> free_names_tm p a |\<subseteq>| name_domain p G \<and> free_names_tm p b |\<subseteq>| name_domain p G"
and ann_ctx_support:
  "AnnCtx G \<Longrightarrow> \<forall>x s. (x,s) \<in> set G \<longrightarrow> sort_names p s |\<subseteq>| name_domain p G"
and "AnnSig sg \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  have "free_names_tm p B |\<subseteq>| name_domain p G"
    by (rule tm_body_support[where L=L and s="Tm A"]) (use An_Pi.IH(1)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  thus ?case using An_Pi.IH(2) by simp
next
  case (An_Abs G A L a B rho)
  have "free_names_tm p a |\<subseteq>| name_domain p G" "free_names_tm p B |\<subseteq>| name_domain p G"
    by (rule tm_body_support[where L=L and s="Tm A"]; use An_Abs.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] An_Abs.IH(2)[rule_format, THEN conjunct2, THEN conjunct2] in simp)+
  thus ?case using An_Abs.IH(1) by simp
next
  case (An_CPi G phi L B)
  have "free_names_tm p B |\<subseteq>| name_domain p G"
    by (rule tm_co_body_support[where L=L and s="Co phi"]) (use An_CPi.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  thus ?case using An_CPi.IH(1) by simp
next
  case (An_CAbs G phi L a B)
  have "free_names_tm p a |\<subseteq>| name_domain p G" "free_names_tm p B |\<subseteq>| name_domain p G"
    by (rule tm_co_body_support[where L=L and s="Co phi"]; use An_CAbs.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] An_CAbs.IH(2)[rule_format, THEN conjunct2, THEN conjunct2] in simp)+
  thus ?case using An_CAbs.IH(1) by simp
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have "free_names_co p g2 |\<subseteq>| name_domain p G"
    by (rule co_body_support[where L=L and s="Tm A1"]) (use An_PiCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  thus ?case using An_PiCong.IH by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have sig: "free_names_co p g1 |\<subseteq>| name_domain p G" using An_AbsCong.IH(1) by blast
  have left: "free_names_tm p b1 |\<subseteq>| name_domain p G" and mid: "free_names_tm p b2 |\<subseteq>| name_domain p G"
    by (rule tm_body_support[where L=L and s="Tm A1"]; use An_AbsCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct2, THEN conjunct1] An_AbsCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct2, THEN conjunct2] in simp)+
  have right: "free_names_tm p b3 |\<subseteq>| name_domain p G"
    by (rule converted_body_support[OF mid sig, where L=L]) (use An_AbsCong in auto)
  have body: "free_names_co p g2 |\<subseteq>| name_domain p G"
    by (rule co_body_support[where L=L and s="Tm A1"]) (use An_AbsCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  show ?case using An_AbsCong.IH(1) left right body by simp
next
  case (An_CPiCong G D g1 phi1 phi2 L g3 B1 B2 B3)
  have "free_names_co p g3 |\<subseteq>| name_domain p G"
    by (rule co_co_body_support[where L=L and s="Co phi1"]) (use An_CPiCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  thus ?case using An_CPiCong.IH by simp
next
  case (An_CAbsCong G D g1 phi1 phi2 L g3 a1 a2 a3 B1 B B2 g4)
  have "free_names_co p g3 |\<subseteq>| name_domain p G"
    by (rule co_co_body_support[where L=L and s="Co phi1"]) (use An_CAbsCong.IH(2)[rule_format, THEN conjunct2, THEN conjunct1] in simp)
  thus ?case using An_CAbsCong.IH by simp
next
  case (An_Var G x A)
  have f: "free_names_tm p A |\<subseteq>| name_domain p G"
    using An_Var.IH[rule_format, OF An_Var.hyps(2)] by simp
  then show ?case using term_bind_in_domain[OF An_Var.hyps(2)] by (cases p) simp_all
next
  case (An_Assn G c a b A D)
  have f: "free_names_constraint p (Eq a b A) |\<subseteq>| name_domain p G"
    using An_Assn.IH[rule_format, OF An_Assn.hyps(2)] by simp
  then show ?case using co_bind_in_domain[OF An_Assn.hyps(2)] by (cases p) simp_all
next
  case (An_ConsTm G A x)
  show ?case
  proof (intro impI allI)
    fix y s assume bind: "(y, s) \<in> set ([(x, Tm A)] @ G)"
    have head: "free_names_tm p A |\<subseteq>| name_domain p G"
      using An_ConsTm.IH by simp
    have tail: "\<forall>y t. (y, t) \<in> set G \<longrightarrow> sort_names p t |\<subseteq>| name_domain p G"
      using An_ConsTm.IH by simp
    have "sort_names p s |\<subseteq>| name_domain p G" using bind head tail by auto
    then have "sort_names p s |\<subseteq>| name_domain p ((x, Tm A) # G)"
      by (rule fsubset_trans[OF _ name_domain_extend(1)])
    then show "sort_names p s |\<subseteq>| name_domain p ([(x, Tm A)] @ G)" by simp
  qed
next
  case (An_ConsCo G phi x)
  show ?case
  proof (intro impI allI)
    fix y s assume bind: "(y, s) \<in> set ([(x, Co phi)] @ G)"
    have head: "free_names_constraint p phi |\<subseteq>| name_domain p G"
      using An_ConsCo.IH by simp
    have tail: "\<forall>y t. (y, t) \<in> set G \<longrightarrow> sort_names p t |\<subseteq>| name_domain p G"
      using An_ConsCo.IH by simp
    have "sort_names p s |\<subseteq>| name_domain p G" using bind head tail by auto
    then have "sort_names p s |\<subseteq>| name_domain p ((x, Co phi) # G)"
      by (rule fsubset_trans[OF _ name_domain_extend(1)])
    then show "sort_names p s |\<subseteq>| name_domain p ([(x, Co phi)] @ G)" by simp
  qed
next
  case (An_App G b rho A B a)
  have "free_names_tm p (open_tm_wrt_tm B a) |\<subseteq>| name_domain p G"
    by (rule open_tm_support_in) (use An_App.IH in simp_all)
  thus ?case using An_App.IH by simp
next
  case (An_CApp G a1 a b A1 B g)
  have "free_names_tm p (open_tm_wrt_co B g) |\<subseteq>| name_domain p G"
    by (rule open_co_support_in) (use An_CApp.IH in simp_all)
  thus ?case using An_CApp.IH by simp
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  have "free_names_tm p (open_tm_wrt_tm B1 a1) |\<subseteq>| name_domain p G"
    "free_names_tm p (open_tm_wrt_tm B2 a2) |\<subseteq>| name_domain p G"
    by (rule open_tm_support_in; use An_PiSnd.IH in simp_all)+
  thus ?case using An_PiSnd.IH by simp
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  have "free_names_tm p (open_tm_wrt_co B1 g2) |\<subseteq>| name_domain p G"
    "free_names_tm p (open_tm_wrt_co B2 g3) |\<subseteq>| name_domain p G"
    by (rule open_co_support_in; use An_CPiSnd.IH in simp_all)+
  thus ?case using An_CPiSnd.IH by simp
qed (auto simp: an_toplevel_def FixTy_def)+

abbreviation all_co_names where
  "all_co_names g \<equiv> free_names_co True g |\<union>| free_names_co False g"

definition choose_coercion_binder :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> co \<Rightarrow> nat" where
  "choose_coercion_binder G D g h =
    Suc (foldr max (sorted_list_of_fset (ctx_dom G |\<union>| D |\<union>| all_co_names g |\<union>| all_co_names h)) 0)"

lemma choose_coercion_binder_fresh:
  "choose_coercion_binder G D g h |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names g |\<union>| all_co_names h)"
proof
  let ?L = "ctx_dom G |\<union>| D |\<union>| all_co_names g |\<union>| all_co_names h"
  assume "choose_coercion_binder G D g h |\<in>| ?L"
  then have "choose_coercion_binder G D g h \<in> set (sorted_list_of_fset ?L)" by simp
  from binder_list_bound[OF this] show False by (simp add: choose_coercion_binder_def)
qed

definition close_converted_body :: "nat \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm" where
  "close_converted_body x g v = close_tm_name 0 x
     (open_tm_wrt_tm (close_tm_name 0 x v) (a_Conv (a_Var_f x) (g_Sym g)))"

definition close_cast_body :: "nat \<Rightarrow> co \<Rightarrow> tm \<Rightarrow> tm" where
  "close_cast_body x g v = close_co_in_tm 0 x
     (open_tm_wrt_co (close_co_in_tm 0 x v) (g_Cast (g_Var_f x) (g_Sym g)))"

function (sequential) candidate_type :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm option"
and candidate_equality :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (tm \<times> tm) option"
and candidate_iso :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (f_constraint \<times> f_constraint) option" where
  "candidate_type G a_Star = Some a_Star"
| "candidate_type G (a_Fam F) = (if F = Fix then Some FixTy else None)"
| "candidate_type G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "candidate_type G (a_Pi r A B) = Some a_Star"
| "candidate_type G (a_CPi p B) = Some a_Star"
| "candidate_type G (a_Abs r A a) = (
    let x = choose_binder G A a in
    map_option (\<lambda>T. a_Pi r A (close_tm_name 0 x T))
      (candidate_type ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))))"
| "candidate_type G (a_CAbs p a) = (
    let x = choose_co_binder G p a in
    map_option (\<lambda>T. a_CPi p (close_co_in_tm 0 x T))
      (candidate_type ((x, Co p) # G) (open_tm_wrt_co a (g_Var_f x))))"
| "candidate_type G (a_App f r a) = (case candidate_type G f of
    Some (a_Pi s A B) \<Rightarrow> if r = s then Some (open_tm_wrt_tm B a) else None | _ \<Rightarrow> None)"
| "candidate_type G (a_CApp f g) = (case candidate_type G f of
    Some (a_CPi p B) \<Rightarrow> Some (open_tm_wrt_co B g) | _ \<Rightarrow> None)"
| "candidate_type G (a_Conv a g) = map_option snd (candidate_equality G (ctx_dom G) g)"
| "candidate_type G a = None"
| "candidate_equality G D (g_Var_f c) = (
    if c |\<in>| D then case map_of G c of Some (Co (Eq a b A)) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None
    else None)"
| "candidate_equality G D (g_Refl a) = Some (a,a)"
| "candidate_equality G D (g_Refl2 a b g) = Some (a,b)"
| "candidate_equality G D (g_Beta a b) = Some (a,b)"
| "candidate_equality G D (g_Sym g) = map_option (\<lambda>(a,b). (b,a)) (candidate_equality G D g)"
| "candidate_equality G D (g_Trans g h) = (
    case (candidate_equality G D g, candidate_equality G D h) of
      (Some (a,b), Some (c,d)) \<Rightarrow> if b = c then Some (a,d) else None
    | _ \<Rightarrow> None)"
| "candidate_equality G D (g_PiCong r g h) = (
    case candidate_equality G D g of None \<Rightarrow> None | Some (A,B) \<Rightarrow>
      let x = choose_coercion_binder G D g h in
      map_option (\<lambda>(u,v). (a_Pi r A (close_tm_name 0 x u), a_Pi r B (close_converted_body x g v)))
        (candidate_equality ((x, Tm A) # G) D (open_co_wrt_tm h (a_Var_f x))))"
| "candidate_equality G D (g_AbsCong r g h) = (
    case candidate_equality G D g of None \<Rightarrow> None | Some (A,B) \<Rightarrow>
      let x = choose_coercion_binder G D g h in
      map_option (\<lambda>(u,v). (a_Abs r A (close_tm_name 0 x u), a_Abs r B (close_converted_body x g v)))
        (candidate_equality ((x, Tm A) # G) D (open_co_wrt_tm h (a_Var_f x))))"
| "candidate_equality G D (g_CPiCong g h) = (
    case candidate_iso G D g of None \<Rightarrow> None | Some (p,q) \<Rightarrow>
      let x = choose_coercion_binder G D g h in
      map_option (\<lambda>(u,v). (a_CPi p (close_co_in_tm 0 x u), a_CPi q (close_cast_body x g v)))
        (candidate_equality ((x, Co p) # G) D (open_co_wrt_co h (g_Var_f x))))"
| "candidate_equality G D (g_CAbsCong g h k) = (
    case candidate_iso G D g of None \<Rightarrow> None | Some (p,q) \<Rightarrow>
      let x = choose_coercion_binder G D g h in
      map_option (\<lambda>(u,v). (a_CAbs p (close_co_in_tm 0 x u), a_CAbs q (close_cast_body x g v)))
        (candidate_equality ((x, Co p) # G) D (open_co_wrt_co h (g_Var_f x))))"
| "candidate_equality G D (g_AppCong g r h) = (
    case (candidate_equality G D g, candidate_equality G D h) of
      (Some (a,b), Some (u,v)) \<Rightarrow> Some (a_App a r u, a_App b r v)
    | _ \<Rightarrow> None)"
| "candidate_equality G D (g_CAppCong g h k) =
    map_option (\<lambda>(a,b). (a_CApp a h, a_CApp b k)) (candidate_equality G D g)"
| "candidate_equality G D (g_PiFst g) = (
    case candidate_equality G D g of Some (a_Pi r A B, a_Pi s C V) \<Rightarrow>
      if r = s then Some (A,C) else None | _ \<Rightarrow> None)"
| "candidate_equality G D (g_PiSnd g h) = (
    case (candidate_equality G D g, candidate_equality G D h) of
      (Some (a_Pi r A B, a_Pi s C V), Some (a,b)) \<Rightarrow>
        if r = s then Some (open_tm_wrt_tm B a, open_tm_wrt_tm V b) else None
    | _ \<Rightarrow> None)"
| "candidate_equality G D (g_CPiSnd g h k) = (
    case candidate_equality G D g of Some (a_CPi p B, a_CPi q V) \<Rightarrow>
      Some (open_tm_wrt_co B h, open_tm_wrt_co V k) | _ \<Rightarrow> None)"
| "candidate_equality G D (g_Cast g h) = (
    case candidate_iso G D h of Some (p, Eq b c T) \<Rightarrow> Some (b,c) | _ \<Rightarrow> None)"
| "candidate_equality G D (g_IsoSnd g) = (
    case candidate_iso G D g of Some (Eq a b A, Eq u v B) \<Rightarrow> Some (A,B) | _ \<Rightarrow> None)"
| "candidate_equality G D g = None"
| "candidate_iso G D (g_CPiFst g) = (
    case candidate_equality G D g of Some (a_CPi p A, a_CPi q B) \<Rightarrow> Some (p,q) | _ \<Rightarrow> None)"
| "candidate_iso G D (g_Sym g) = map_option (\<lambda>(p,q). (q,p)) (candidate_iso G D g)"
| "candidate_iso G D (g_EqCong g A h) = (
    case (candidate_equality G D g, candidate_equality G D h) of
      (Some (a,b), Some (u,v)) \<Rightarrow> Some (Eq a u A, Eq b v A) | _ \<Rightarrow> None)"
| "candidate_iso G D (g_IsoConv p q g) = Some (p,q)"
| "candidate_iso G D g = None"
  by pat_completeness auto
termination
  by (relation "measure (case_sum (size \<circ> snd) (case_sum (size \<circ> snd \<circ> snd) (size \<circ> snd \<circ> snd)))")
     (auto simp: open_fresh_size_co size_open_co_co open_fresh_size_tm size_open_co_tm)

lemma ann_ctx_swap_fresh:
  assumes ctx: "AnnCtx G"
    and x: "x |\<notin>| ctx_dom G" and y: "y |\<notin>| ctx_dom G"
  shows "rename_f_ctx (swap_name x y) G = G"
  unfolding rename_f_ctx_def
proof (rule map_idI)
  fix e assume e: "e \<in> set G"
  obtain z s where e_pair: "e = (z, s)" by (cases e) simp
  have fv: "sort_names p s |\<subseteq>| ctx_dom G" for p
  proof (rule fsubset_trans[OF _ name_domain_subset])
    show "sort_names p s |\<subseteq>| name_domain p G"
      using ann_ctx_support[OF ctx, where p=p] e e_pair by blast
  qed
  have z: "z |\<in>| ctx_dom G"
    using e e_pair by (auto simp: fset_of_list_elem intro: rev_image_eqI)
  have name: "swap_name x y z = z" using x y z by (auto simp: swap_name_def)
  have ren: "rename_f_sort (swap_name x y) s = s"
    using x y fv[of True] fv[of False] by (cases s) (auto intro!: rename_tm_fresh rename_constraint_fresh dest: fsubsetD)
  show "map_prod (swap_name x y) (rename_f_sort (swap_name x y)) e = e"
    unfolding e_pair by (simp add: name ren)
qed

lemma ann_co_swap_fresh:
  assumes "x |\<notin>| all_co_names g" "y |\<notin>| all_co_names g"
  shows "rename_co_names (swap_name x y) g = g"
proof -
  have "rename_co_names (swap_name x y) g = rename_co_names id g"
    by (rule rename_name_cong_co) (use assms in \<open>auto simp: swap_name_def\<close>)
  thus ?thesis by (simp add: rename_names_id_co)
qed

lemma ann_domain_swap_fresh:
  assumes "x |\<notin>| D" "y |\<notin>| D"
  shows "swap_name x y |`| D = D"
proof -
  have "fset (swap_name x y |`| D) = fset D"
    using assms by (auto simp: fimage.rep_eq swap_name_def)
  thus ?thesis by (simp only: fset_inject)
qed

lemma cofinite_at_fresh:
  fixes L :: "nat fset"
  assumes every: "\<forall>y. y |\<notin>| L \<longrightarrow> P y"
    and move: "\<And>y. y |\<notin>| S \<Longrightarrow> P y \<Longrightarrow> P x"
  shows "P x"
proof -
  obtain y where "y |\<notin>| (L |\<union>| S)" using fresh_name_exists[of "L |\<union>| S"] by blast
  thus ?thesis by (blast intro: move every[rule_format])
qed

lemma ann_typing_at_open_tm:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    and opened: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnTyping ((y,Tm A) # G)
      (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
  shows "AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
proof (rule cofinite_at_fresh[OF opened, where S="binder_names G A a |\<union>| all_tm_names B"])
  fix y assume y: "y |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    and ty: "AnnTyping ((y,Tm A) # G) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
  let ?f = "swap_name y x"
  have "rename_tm_names ?f A = A" "rename_tm_names ?f a = a" "rename_tm_names ?f B = B"
    "rename_f_ctx ?f G = G"
    using y fresh by (auto simp: binder_names_def intro: rename_tm_fresh ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using ann_typing_rename[OF swap_name_bij[of y x] ty]
    by (simp add: rename_open_tm swap_name_def)
qed

lemma ann_typing_at_open_co:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (co_binder_names G p a |\<union>| all_tm_names B)"
    and opened: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnTyping ((y,Co p) # G)
      (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
  shows "AnnTyping ((x,Co p) # G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
proof (rule cofinite_at_fresh[OF opened, where S="co_binder_names G p a |\<union>| all_tm_names B"])
  fix y assume y: "y |\<notin>| (co_binder_names G p a |\<union>| all_tm_names B)"
    and ty: "AnnTyping ((y,Co p) # G) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
  let ?f = "swap_name y x"
  have "rename_constraint_names ?f p = p" "rename_tm_names ?f a = a" "rename_tm_names ?f B = B"
    "rename_f_ctx ?f G = G"
    using y fresh by (auto simp: binder_names_def intro: rename_constraint_fresh rename_tm_fresh ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using ann_typing_rename[OF swap_name_bij[of y x] ty]
    by (simp add: rename_open_co_tm swap_name_def)
qed

lemma ann_equality_at_open_tm:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and opened: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm h (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
  shows "AnnDefEq ((x,Tm A) # G) D
    (open_co_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
proof (rule cofinite_at_fresh[OF opened, where S="ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b"])
  fix y assume y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and de: "AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm h (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
  let ?f = "swap_name y x"
  have avail: "?f |`| D = D" by (rule ann_domain_swap_fresh) (use y fresh in simp_all)
  have "rename_tm_names ?f A = A" "rename_tm_names ?f a = a" "rename_tm_names ?f b = b"
    "rename_co_names ?f h = h" "rename_f_ctx ?f G = G"
    using y fresh by (auto intro: rename_tm_fresh ann_co_swap_fresh ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using avail ann_equality_rename[OF swap_name_bij[of y x] de]
    by (simp add: rename_open swap_name_def)
qed

lemma ann_equality_at_open_co:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names p |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and opened: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co p) # G) D
      (open_co_wrt_co h (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
  shows "AnnDefEq ((x,Co p) # G) D
    (open_co_wrt_co h (g_Var_f x)) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
proof (rule cofinite_at_fresh[OF opened, where S="ctx_dom G |\<union>| D |\<union>| all_constraint_names p |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b"])
  fix y assume y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names p |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and de: "AnnDefEq ((y,Co p) # G) D
      (open_co_wrt_co h (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
  let ?f = "swap_name y x"
  have avail: "?f |`| D = D" by (rule ann_domain_swap_fresh) (use y fresh in simp_all)
  have "rename_constraint_names ?f p = p" "rename_tm_names ?f a = a" "rename_tm_names ?f b = b"
    "rename_co_names ?f h = h" "rename_f_ctx ?f G = G"
    using y fresh by (auto intro: rename_constraint_fresh rename_tm_fresh ann_co_swap_fresh
      ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using avail ann_equality_rename[OF swap_name_bij[of y x] de]
    by (simp add: rename_open_co_tm rename_open_co_co swap_name_def)
qed

lemma close_converted_body_result:
  assumes x: "x |\<notin>| (all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g)"
    and eq: "\<forall>y. y |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm c (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
  shows "close_converted_body x g (open_tm_wrt_tm b (a_Var_f x)) = c"
proof -
  have e: "open_tm_wrt_tm c (a_Var_f x) = open_tm_wrt_tm b (a_Conv (a_Var_f x) (g_Sym g))"
  proof (rule cofinite_at_fresh[OF eq, where S="all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g"])
    fix y assume y: "y |\<notin>| (all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g)"
      and e: "open_tm_wrt_tm c (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
    let ?f = "swap_name y x"
    have "rename_tm_names ?f b = b" "rename_tm_names ?f c = c" "rename_co_names ?f g = g"
      using x y by (auto intro: rename_tm_fresh ann_co_swap_fresh)
    thus ?thesis using rename_open_transport[OF e, of ?f] by (simp add: swap_name_def)
  qed
  show ?thesis using x by (simp add: close_converted_body_def close_open_name_tm free_names_term_tm flip: e)
qed

lemma close_cast_body_result:
  assumes x: "x |\<notin>| (all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g)"
    and eq: "\<forall>y. y |\<notin>| L \<longrightarrow>
      open_tm_wrt_co c (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
  shows "close_cast_body x g (open_tm_wrt_co b (g_Var_f x)) = c"
proof -
  have e: "open_tm_wrt_co c (g_Var_f x) = open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym g))"
  proof (rule cofinite_at_fresh[OF eq, where S="all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g"])
    fix y assume y: "y |\<notin>| (all_tm_names b |\<union>| all_tm_names c |\<union>| all_co_names g)"
      and e: "open_tm_wrt_co c (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
    let ?f = "swap_name y x"
    have "rename_tm_names ?f b = b" "rename_tm_names ?f c = c" "rename_co_names ?f g = g"
      using x y by (auto intro: rename_tm_fresh ann_co_swap_fresh)
    thus ?thesis using rename_open_co_transport[OF e, of ?f] by (simp add: swap_name_def)
  qed
  show ?thesis using x by (simp add: close_cast_body_def close_open_co_exact_tm flip: e)
qed

lemma supported_tm_fresh:
  assumes "x |\<notin>| ctx_dom G"
    and "\<And>p. free_names_tm p a |\<subseteq>| name_domain p G"
  shows "x |\<notin>| all_tm_names a"
  using assms(1) fsubset_trans[OF assms(2)[of True] name_domain_subset]
    fsubset_trans[OF assms(2)[of False] name_domain_subset]
  by (auto dest: fsubsetD)

lemma supported_constraint_fresh:
  assumes "x |\<notin>| ctx_dom G"
    and "\<And>p. free_names_constraint p a |\<subseteq>| name_domain p G"
  shows "x |\<notin>| all_constraint_names a"
  using assms(1) fsubset_trans[OF assms(2)[of True] name_domain_subset]
    fsubset_trans[OF assms(2)[of False] name_domain_subset]
  by (auto dest: fsubsetD)

lemma casted_body_support:
  assumes b: "free_names_tm p b |\<subseteq>| D" and g: "free_names_co p g |\<subseteq>| D"
    and e: "\<And>x. x |\<notin>| L \<Longrightarrow>
      open_tm_wrt_co c (g_Var_f x) = open_tm_wrt_co b (g_Cast (g_Var_f x) (g_Sym g))"
  shows "free_names_tm p c |\<subseteq>| D"
proof (rule fv_cofinite_open_co[where L=L])
  fix x assume x: "x |\<notin>| L"
  have arg: "free_names_co p (g_Cast (g_Var_f x) (g_Sym g)) |\<subseteq>| finsert x D"
    using g by (cases p) (auto intro: fsubset_finsertI)
  show "free_names_tm p (open_tm_wrt_co c (g_Var_f x)) |\<subseteq>| finsert x D"
    unfolding e[OF x]
    by (rule fsubset_trans[OF plane_open_co_upper_tm funion_least[OF fsubset_finsertI2[OF b] arg]])
qed

lemma ann_judgment_context:
  "AnnPropWff G p \<Longrightarrow> AnnCtx G"
  and ann_typing_context: "AnnTyping G a A \<Longrightarrow> AnnCtx G"
  and ann_iso_context: "AnnIso G D g p q \<Longrightarrow> AnnCtx G"
  and ann_equality_context: "AnnDefEq G D g a b \<Longrightarrow> AnnCtx G"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig sig \<Longrightarrow> True"
  by (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts) auto

lemma tm_congruence_open:
  assumes ctx: "AnnCtx G" and source: "AnnDefEq G D g A B"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm h (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
    and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
      open_tm_wrt_tm c (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g))"
  defines "x \<equiv> choose_coercion_binder G D g h"
  shows "AnnDefEq ((x,Tm A) # G) D (open_co_wrt_tm h (a_Var_f x))
      (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    and "close_tm_name 0 x (open_tm_wrt_tm a (a_Var_f x)) = a"
    and "close_converted_body x g (open_tm_wrt_tm b (a_Var_f x)) = c"
proof -
  have x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names g |\<union>| all_co_names h)"
    unfolding x_def by (rule choose_coercion_binder_fresh)
  have a: "free_names_tm p a |\<subseteq>| name_domain p G" for p
  proof (rule tm_body_support[where L=L and s="Tm A"])
    fix y assume "y |\<notin>| L"
    from ann_eq_support[OF body[rule_format, OF this], where p=p] show
      "free_names_tm p (open_tm_wrt_tm a (a_Var_f y)) |\<subseteq>| name_domain p ((y,Tm A) # G)" by simp
  qed
  have b: "free_names_tm p b |\<subseteq>| name_domain p G" for p
  proof (rule tm_body_support[where L=L and s="Tm A"])
    fix y assume "y |\<notin>| L"
    from ann_eq_support[OF body[rule_format, OF this], where p=p] show
      "free_names_tm p (open_tm_wrt_tm b (a_Var_f y)) |\<subseteq>| name_domain p ((y,Tm A) # G)" by simp
  qed
  have c: "free_names_tm p c |\<subseteq>| name_domain p G" for p
    by (rule converted_body_support[OF b ann_eq_support[OF source, THEN conjunct1] tr[rule_format]])

  have annot: "free_names_tm p A |\<subseteq>| name_domain p G" for p
    using ann_eq_support[OF source, where p=p] by blast
  have xc: "x |\<notin>| ctx_dom G" using x by simp
  have fresh: "x |\<notin>| all_tm_names A"
    "x |\<notin>| all_tm_names a" "x |\<notin>| all_tm_names b" "x |\<notin>| all_tm_names c"
    by (rule supported_tm_fresh[OF xc annot])
       (rule supported_tm_fresh[OF xc a] supported_tm_fresh[OF xc b] supported_tm_fresh[OF xc c])+
  show "AnnDefEq ((x,Tm A) # G) D (open_co_wrt_tm h (a_Var_f x))
      (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
    by (rule ann_equality_at_open_tm[OF ctx _ body]) (use x fresh in simp)
  show "close_tm_name 0 x (open_tm_wrt_tm a (a_Var_f x)) = a"
    by (rule close_open_name_tm) (use fresh in \<open>simp add: free_names_term_tm\<close>)
  show "close_converted_body x g (open_tm_wrt_tm b (a_Var_f x)) = c"
    by (rule close_converted_body_result[OF _ tr]) (use x fresh in simp)
qed

lemma co_congruence_open:
  assumes ctx: "AnnCtx G" and source: "AnnIso G D g p q"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co p) # G) D
      (open_co_wrt_co h (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
    and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
      open_tm_wrt_co c (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym g))"
  defines "x \<equiv> choose_coercion_binder G D g h"
  shows "AnnDefEq ((x,Co p) # G) D (open_co_wrt_co h (g_Var_f x))
      (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
    and "close_co_in_tm 0 x (open_tm_wrt_co a (g_Var_f x)) = a"
    and "close_cast_body x g (open_tm_wrt_co b (g_Var_f x)) = c"
proof -
  have x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names g |\<union>| all_co_names h)"
    unfolding x_def by (rule choose_coercion_binder_fresh)
  have a: "free_names_tm plane a |\<subseteq>| name_domain plane G" for plane
  proof (rule tm_co_body_support[where L=L and s="Co p"])
    fix y assume "y |\<notin>| L"
    from ann_eq_support[OF body[rule_format, OF this], where p=plane] show
      "free_names_tm plane (open_tm_wrt_co a (g_Var_f y)) |\<subseteq>| name_domain plane ((y,Co p) # G)" by simp
  qed
  have b: "free_names_tm plane b |\<subseteq>| name_domain plane G" for plane
  proof (rule tm_co_body_support[where L=L and s="Co p"])
    fix y assume "y |\<notin>| L"
    from ann_eq_support[OF body[rule_format, OF this], where p=plane] show
      "free_names_tm plane (open_tm_wrt_co b (g_Var_f y)) |\<subseteq>| name_domain plane ((y,Co p) # G)" by simp
  qed
  have c: "free_names_tm plane c |\<subseteq>| name_domain plane G" for plane
    by (rule casted_body_support[OF b ann_iso_support[OF source, THEN conjunct1] tr[rule_format]])

  have annot: "free_names_constraint plane p |\<subseteq>| name_domain plane G" for plane
    using ann_iso_support[OF source, where p=plane] by blast
  have xc: "x |\<notin>| ctx_dom G" using x by simp
  have fresh: "x |\<notin>| all_constraint_names p"
    "x |\<notin>| all_tm_names a" "x |\<notin>| all_tm_names b" "x |\<notin>| all_tm_names c"
    by (rule supported_constraint_fresh[OF xc annot])
       (rule supported_tm_fresh[OF xc a] supported_tm_fresh[OF xc b] supported_tm_fresh[OF xc c])+
  show "AnnDefEq ((x,Co p) # G) D (open_co_wrt_co h (g_Var_f x))
      (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
    by (rule ann_equality_at_open_co[OF ctx _ body]) (use x fresh in simp)
  show "close_co_in_tm 0 x (open_tm_wrt_co a (g_Var_f x)) = a"
    by (rule close_open_co_exact_tm) (use fresh in simp)
  show "close_cast_body x g (open_tm_wrt_co b (g_Var_f x)) = c"
    by (rule close_cast_body_result[OF _ tr]) (use x fresh in simp)
qed

lemma binding_lookup:
  assumes "AnnCtx G" "(x, v) \<in> set G"
  shows "map_of G x = Some v"
  using map_of_eq_Some_iff[OF AnnCtx_distinct_names[OF assms(1)]] assms(2) by blast

lemma candidate_type_step:
  assumes t_IH: "\<And>G u U. size u < size t \<Longrightarrow> AnnTyping G u U \<Longrightarrow> candidate_type G u = Some U"
    and e_IH: "\<And>G D g a b. size g < size t \<Longrightarrow> AnnDefEq G D g a b \<Longrightarrow> candidate_equality G D g = Some (a,b)"
    and ty: "AnnTyping G t T"
  shows "candidate_type G t = Some T"
proof (cases t)
  case (a_Abs r A a)
  obtain L B where T: "T = a_Pi r A B"
    and b: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
    using ty unfolding a_Abs by (rule AnnTyping_AbsE)
  let ?x = "choose_binder G A a"
  have fresh: "?x |\<notin>| binder_names G A a" by simp
  have ctx: "AnnCtx G" by (rule ann_typing_context[OF ty])
  have names: "free_names_tm p B |\<subseteq>| name_domain p G" for p
    using ann_typing_support[OF ty, where p=p] T by simp
  have xB: "?x |\<notin>| all_tm_names B"
    by (rule supported_tm_fresh[OF _ names]) (use fresh in \<open>simp add: binder_names_def\<close>)
  have at_x: "AnnTyping ((?x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f ?x)) (open_tm_wrt_tm B (a_Var_f ?x))"
    by (rule ann_typing_at_open_tm[OF ctx _ b]) (use fresh xB in auto)
  have c: "candidate_type ((?x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f ?x)) = Some (open_tm_wrt_tm B (a_Var_f ?x))"
    by (rule t_IH[OF _ at_x]) (simp add: a_Abs open_fresh_size_tm)
  show ?thesis unfolding a_Abs T
    using close_open_name_tm[of ?x B 0] xB by (simp add: c Let_def free_names_term_tm)
next
  case (a_CAbs p a)
  obtain L B where T: "T = a_CPi p B"
    and b: "\<forall>x. x |\<notin>| L \<longrightarrow>
      AnnTyping ((x,Co p) # G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    using ty unfolding a_CAbs by (rule AnnTyping_CAbsE)
  let ?x = "choose_co_binder G p a"
  have fresh: "?x |\<notin>| co_binder_names G p a" by simp
  have ctx: "AnnCtx G" by (rule ann_typing_context[OF ty])
  have names: "free_names_tm plan B |\<subseteq>| name_domain plan G" for plan
    using ann_typing_support[OF ty, where p=plan] T by simp
  have xB: "?x |\<notin>| all_tm_names B"
    by (rule supported_tm_fresh[OF _ names]) (use fresh in \<open>simp add: binder_names_def\<close>)
  have at_x: "AnnTyping ((?x,Co p) # G) (open_tm_wrt_co a (g_Var_f ?x)) (open_tm_wrt_co B (g_Var_f ?x))"
    by (rule ann_typing_at_open_co[OF ctx _ b]) (use fresh xB in auto)
  have c: "candidate_type ((?x,Co p) # G) (open_tm_wrt_co a (g_Var_f ?x)) = Some (open_tm_wrt_co B (g_Var_f ?x))"
    by (rule t_IH[OF _ at_x]) (simp add: a_CAbs size_open_co_tm)
  show ?thesis unfolding a_CAbs T
    using close_open_co_exact_tm[of ?x B 0] xB by (simp add: c Let_def)
next
  case (a_App f r a)
  obtain A B where f: "AnnTyping G f (a_Pi r A B)" and T: "T = open_tm_wrt_tm B a"
    using ty unfolding a_App by (auto elim!: AnnTyping_AppE)
  have "candidate_type G f = Some (a_Pi r A B)" by (rule t_IH[OF _ f]) (simp add: a_App)
  thus ?thesis unfolding a_App T by simp
next
  case (a_Conv a g)
  obtain A where e: "AnnDefEq G (ctx_dom G) g A T"
    using ty unfolding a_Conv by (auto elim!: AnnTyping_ConvE)
  have "candidate_equality G (ctx_dom G) g = Some (A,T)" by (rule e_IH[OF _ e]) (simp add: a_Conv)
  thus ?thesis unfolding a_Conv by simp
next
  case (a_CApp f g)
  obtain a b A B where f: "AnnTyping G f (a_CPi (Eq a b A) B)" and T: "T = open_tm_wrt_co B g"
    using ty unfolding a_CApp by (auto elim!: AnnTyping_CAppE)
  have "candidate_type G f = Some (a_CPi (Eq a b A) B)" by (rule t_IH[OF _ f]) (simp add: a_CApp)
  thus ?thesis unfolding a_CApp T by simp
qed (insert ty; erule AnnTyping.cases; simp add: an_toplevel_def binding_lookup)+

lemma candidate_iso_step:
  assumes e_IH: "\<And>G D h a b. size h < size g \<Longrightarrow> AnnDefEq G D h a b \<Longrightarrow> candidate_equality G D h = Some (a,b)"
    and i_IH: "\<And>G D h p q. size h < size g \<Longrightarrow> AnnIso G D h p q \<Longrightarrow> candidate_iso G D h = Some (p,q)"
    and iso: "AnnIso G D g p q"
  shows "candidate_iso G D g = Some (p,q)"
  using iso
proof (cases rule: AnnIso.cases)
  case An_PropCong
  thus ?thesis by (simp add: e_IH[OF _ An_PropCong(4)] e_IH[OF _ An_PropCong(5)])
next
  case An_CPiFst
  thus ?thesis by (simp add: e_IH[OF _ An_CPiFst(2)])
next
  case An_IsoSym
  thus ?thesis by (simp add: i_IH[OF _ An_IsoSym(2)])
qed simp

inductive_cases candidate_PiCongE: "AnnDefEq G D (g_PiCong r g h) l r'"
  and candidate_AbsCongE: "AnnDefEq G D (g_AbsCong r g h) l r'"
  and candidate_CPiCongE: "AnnDefEq G D (g_CPiCong g h) l r'"
  and candidate_CAbsCongE: "AnnDefEq G D (g_CAbsCong g h k) l r'"

lemma candidate_equality_step:
  assumes e_IH: "\<And>G D h a b. size h < size g \<Longrightarrow> AnnDefEq G D h a b \<Longrightarrow> candidate_equality G D h = Some (a,b)"
    and i_IH: "\<And>G D h p q. size h < size g \<Longrightarrow> AnnIso G D h p q \<Longrightarrow> candidate_iso G D h = Some (p,q)"
    and eq: "AnnDefEq G D g l r"
  shows "candidate_equality G D g = Some (l,r)"
proof (cases g)
  case (g_PiCong rho u v)
  obtain A B L a b c where shape: "l = a_Pi rho A a" "r = a_Pi rho B c"
    and first: "AnnDefEq G D u A B"
    and bodies: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm v (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
    and transport: "\<forall>y. y |\<notin>| L \<longrightarrow>
       open_tm_wrt_tm c (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym u))"
    using eq unfolding g_PiCong by (rule candidate_PiCongE)
  have U: "candidate_equality G D u = Some (A,B)" by (rule e_IH[OF _ first]) (simp add: g_PiCong)
  let ?x = "choose_coercion_binder G D u v"
  note opened = tm_congruence_open[OF ann_equality_context[OF eq] first bodies transport]
  have V: "candidate_equality ((?x,Tm A) # G) D (open_co_wrt_tm v (a_Var_f ?x)) =
      Some (open_tm_wrt_tm a (a_Var_f ?x), open_tm_wrt_tm b (a_Var_f ?x))"
    by (rule e_IH[OF _ opened(1)]) (simp add: g_PiCong open_fresh_size_co)
  show ?thesis unfolding g_PiCong shape by (simp add: U V opened(2,3) Let_def)
next
  case (g_AbsCong rho u v)
  obtain A B L a b c where shape: "l = a_Abs rho A a" "r = a_Abs rho B c"
    and first: "AnnDefEq G D u A B"
    and bodies: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm v (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
    and transport: "\<forall>y. y |\<notin>| L \<longrightarrow>
       open_tm_wrt_tm c (a_Var_f y) = open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym u))"
    using eq unfolding g_AbsCong by (rule candidate_AbsCongE)
  have U: "candidate_equality G D u = Some (A,B)" by (rule e_IH[OF _ first]) (simp add: g_AbsCong)
  let ?x = "choose_coercion_binder G D u v"
  note opened = tm_congruence_open[OF ann_equality_context[OF eq] first bodies transport]
  have V: "candidate_equality ((?x,Tm A) # G) D (open_co_wrt_tm v (a_Var_f ?x)) =
      Some (open_tm_wrt_tm a (a_Var_f ?x), open_tm_wrt_tm b (a_Var_f ?x))"
    by (rule e_IH[OF _ opened(1)]) (simp add: g_AbsCong open_fresh_size_co)
  show ?thesis unfolding g_AbsCong shape by (simp add: U V opened(2,3) Let_def)
next
  case (g_CPiCong u v)
  obtain A B L a b c where shape: "l = a_CPi A a" "r = a_CPi B c"
    and first: "AnnIso G D u A B"
    and bodies: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co A) # G) D
      (open_co_wrt_co v (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
    and transport: "\<forall>y. y |\<notin>| L \<longrightarrow>
       open_tm_wrt_co c (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym u))"
    using eq unfolding g_CPiCong by (rule candidate_CPiCongE)
  have U: "candidate_iso G D u = Some (A,B)" by (rule i_IH[OF _ first]) (simp add: g_CPiCong)
  let ?x = "choose_coercion_binder G D u v"
  note opened = co_congruence_open[OF ann_equality_context[OF eq] first bodies transport]
  have V: "candidate_equality ((?x,Co A) # G) D (open_co_wrt_co v (g_Var_f ?x)) =
      Some (open_tm_wrt_co a (g_Var_f ?x), open_tm_wrt_co b (g_Var_f ?x))"
    by (rule e_IH[OF _ opened(1)]) (simp add: g_CPiCong size_open_co_co)
  show ?thesis unfolding g_CPiCong shape by (simp add: U V opened(2,3) Let_def)
next
  case (g_CAbsCong u v k)
  obtain A B L a b c where shape: "l = a_CAbs A a" "r = a_CAbs B c"
    and first: "AnnIso G D u A B"
    and bodies: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co A) # G) D
      (open_co_wrt_co v (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
    and transport: "\<forall>y. y |\<notin>| L \<longrightarrow>
       open_tm_wrt_co c (g_Var_f y) = open_tm_wrt_co b (g_Cast (g_Var_f y) (g_Sym u))"
    using eq unfolding g_CAbsCong by (rule candidate_CAbsCongE)
  have U: "candidate_iso G D u = Some (A,B)" by (rule i_IH[OF _ first]) (simp add: g_CAbsCong)
  let ?x = "choose_coercion_binder G D u v"
  note opened = co_congruence_open[OF ann_equality_context[OF eq] first bodies transport]
  have V: "candidate_equality ((?x,Co A) # G) D (open_co_wrt_co v (g_Var_f ?x)) =
      Some (open_tm_wrt_co a (g_Var_f ?x), open_tm_wrt_co b (g_Var_f ?x))"
    by (rule e_IH[OF _ opened(1)]) (simp add: g_CAbsCong size_open_co_co)
  show ?thesis unfolding g_CAbsCong shape by (simp add: U V opened(2,3) Let_def)
qed (insert eq; erule AnnDefEq.cases; (simp add: binding_lookup e_IH i_IH)?) +

lemma candidates_at_size:
  "(\<forall>G t T. size t = n \<longrightarrow> AnnTyping G t T \<longrightarrow> candidate_type G t = Some T) \<and>
   (\<forall>G D g a b. size g = n \<longrightarrow> AnnDefEq G D g a b \<longrightarrow> candidate_equality G D g = Some (a,b)) \<and>
   (\<forall>G D g p q. size g = n \<longrightarrow> AnnIso G D g p q \<longrightarrow> candidate_iso G D g = Some (p,q))"
proof (induction n rule: less_induct)
  case (less n)
  have t: "size u < n \<Longrightarrow> AnnTyping G u U \<Longrightarrow> candidate_type G u = Some U" for G u U
    using less by blast
  have e: "size g < n \<Longrightarrow> AnnDefEq G D g a b \<Longrightarrow> candidate_equality G D g = Some (a,b)"
    for G D g a b using less by blast
  have i: "size g < n \<Longrightarrow> AnnIso G D g p q \<Longrightarrow> candidate_iso G D g = Some (p,q)"
    for G D g p q using less by blast
  show ?case
  proof (intro conjI allI impI)
    fix G u U assume sz: "size u = n" and ty: "AnnTyping G u U"
    show "candidate_type G u = Some U"
      by (rule candidate_type_step[OF _ _ ty]) (metis sz e t)+
  next
    fix G D g a b assume sz: "size g = n" and eq: "AnnDefEq G D g a b"
    show "candidate_equality G D g = Some (a,b)"
      by (rule candidate_equality_step[OF _ _ eq]) (metis sz e i)+
  next
    fix G D g p q assume sz: "size g = n" and iso: "AnnIso G D g p q"
    show "candidate_iso G D g = Some (p,q)"
      by (rule candidate_iso_step[OF _ _ iso]) (metis sz e i)+
  qed
qed

lemma candidate_contains_typing:
  "AnnTyping G t T \<Longrightarrow> candidate_type G t = Some T"
  using candidates_at_size[of "size t"] by blast

lemma candidate_contains_equality:
  "AnnDefEq G D g a b \<Longrightarrow> candidate_equality G D g = Some (a,b)"
  using candidates_at_size[of "size g"] by blast

lemma candidate_contains_iso:
  "AnnIso G D g p q \<Longrightarrow> candidate_iso G D g = Some (p,q)"
  using candidates_at_size[of "size g"] by blast

lemma ann_typing_unique:
  assumes "AnnTyping G t T" "AnnTyping G t U"
  shows "T = U"
  using candidate_contains_typing[OF assms(1)] candidate_contains_typing[OF assms(2)] by simp

fun conversion_coercion :: "co \<Rightarrow> bool" where
  "conversion_coercion (g_PiSnd g h) = (core_co g \<and> core_co h)"
| "conversion_coercion (g_CPiSnd g h k) = (core_co g \<and> core_co h \<and> core_co k)"
| "conversion_coercion (g_IsoSnd g) = core_iso g"
| "conversion_coercion g = core_co g"

fun infer_conversion_coercion :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (tm \<times> tm) option" where
  "infer_conversion_coercion G D (g_PiSnd g h) =
    (case (infer_core_equality G D g, infer_core_equality G D h) of
       (Some (a_Pi r A B, a_Pi s C V), Some (a,b)) \<Rightarrow>
         if r = s \<and> infer_core G a = Some A \<and> infer_core G b = Some C
         then Some (open_tm_wrt_tm B a, open_tm_wrt_tm V b) else None
     | _ \<Rightarrow> None)"
| "infer_conversion_coercion G D (g_CPiSnd g h k) =
    (case infer_core_equality G D g of
       Some (a_CPi (Eq a a' A) B, a_CPi (Eq b b' C) V) \<Rightarrow>
         if infer_core_equality G (ctx_dom G) h = Some (a,a')
           \<and> infer_core_equality G (ctx_dom G) k = Some (b,b')
         then Some (open_tm_wrt_co B h, open_tm_wrt_co V k) else None
     | _ \<Rightarrow> None)"
| "infer_conversion_coercion G D (g_IsoSnd g) =
    (case infer_core_iso G D g of Some (Eq a a' A, Eq b b' B) \<Rightarrow> Some (A,B) | None \<Rightarrow> None)"
| "infer_conversion_coercion G D g = infer_core_equality G D g"

lemma conversion_coercion_extends_core:
  "core_co g \<Longrightarrow> conversion_coercion g"
  by (cases g) simp_all

lemma infer_conversion_coercion_accepts:
  "infer_conversion_coercion G D g = Some (l,r) \<Longrightarrow> conversion_coercion g"
  by (cases g)
     (auto simp: infer_conversion_coercion.simps split: option.splits prod.splits tm.splits f_constraint.splits if_splits
       dest: infer_core_accepts_core infer_core_equality_accepts_core infer_core_iso_accepts_core)

inductive_cases conversion_PiSndE: "AnnDefEq G D (g_PiSnd g h) l r"
  and conversion_CPiSndE: "AnnDefEq G D (g_CPiSnd g h k) l r"
  and conversion_IsoSndE: "AnnDefEq G D (g_IsoSnd g) l r"

lemma conversion_equality_result_core:
  assumes ctx: "core_context G" and fragment: "conversion_coercion g" and eq: "AnnDefEq G D g l r"
  shows "core_term l \<and> core_term r"
proof (cases g)
  case (g_PiSnd h k)
  from eq[unfolded g_PiSnd] obtain rho A B C V a b where
    eq_h: "AnnDefEq G D h (a_Pi rho A B) (a_Pi rho C V)" and eq_k: "AnnDefEq G D k a b"
    and r: "l = open_tm_wrt_tm B a" "r = open_tm_wrt_tm V b" by (rule conversion_PiSndE)
  have sub: "core_co h" "core_co k" using g_PiSnd fragment by simp_all
  have "core_term a" "core_term b" "core_term B" "core_term V"
    using core_equality_support[OF eq_h] core_equality_support[OF eq_k] ctx sub by simp_all
  thus ?thesis unfolding r by (simp add: core_open_tm_preserve)
next
  case (g_CPiSnd h k j)
  from eq[unfolded g_CPiSnd] obtain a a' A B b b' C V where
    eq_h: "AnnDefEq G D h (a_CPi (Eq a a' A) B) (a_CPi (Eq b b' C) V)"
    and r: "l = open_tm_wrt_co B k" "r = open_tm_wrt_co V j" by (rule conversion_CPiSndE)
  have sub: "core_co h" "core_co k" "core_co j" using g_CPiSnd fragment by simp_all
  have "core_term B" "core_term V" using core_equality_support[OF eq_h] ctx sub by simp_all
  thus ?thesis unfolding r by (simp add: sub core_open_co_preserve)
next
  case (g_IsoSnd h)
  from eq[unfolded g_IsoSnd] obtain a a' b b' where
    iso: "AnnIso G D h (Eq a a' l) (Eq b b' r)" by (rule conversion_IsoSndE)
  have "core_iso h" using fragment g_IsoSnd by simp
  thus ?thesis using core_iso_support[OF iso] ctx by simp
qed (insert core_equality_support[OF eq] ctx fragment, simp_all)

lemma infer_conversion_coercion_correct:
  assumes ctx: "AnnCtx G" "core_context G" and frag: "conversion_coercion g"
  shows "(infer_conversion_coercion G D g = Some (l,r)) = AnnDefEq G D g l r"
proof (cases g)
  case (g_PiSnd h k)
  have c: "core_co h" "core_co k" using frag g_PiSnd by simp_all
  note eqs = infer_core_equality_correct[OF ctx c(1)] infer_core_equality_correct[OF ctx c(2)]
  show ?thesis unfolding g_PiSnd
  proof
    assume "infer_conversion_coercion G D (g_PiSnd h k) = Some (l,r)"
    then obtain rho A B C V a b where
      e1: "infer_core_equality G D h = Some (a_Pi rho A B, a_Pi rho C V)"
      and e2: "infer_core_equality G D k = Some (a,b)"
      and a: "infer_core G a = Some A" and b: "infer_core G b = Some C"
      and lr: "l = open_tm_wrt_tm B a" "r = open_tm_wrt_tm V b"
      by (auto split: option.splits prod.splits tm.splits if_splits)
    have ty: "AnnTyping G a A" "AnnTyping G b C"
      by (rule iffD1[OF infer_core_correct[OF ctx infer_core_accepts_core[OF a]] a],
          rule iffD1[OF infer_core_correct[OF ctx infer_core_accepts_core[OF b]] b])
    have de1: "AnnDefEq G D h (a_Pi rho A B) (a_Pi rho C V)" by (rule iffD1[OF eqs(1) e1])
    have de2: "AnnDefEq G D k a b" by (rule iffD1[OF eqs(2) e2])
    show "AnnDefEq G D (g_PiSnd h k) l r" unfolding lr
      by (rule An_PiSnd[OF de1 de2 ty])
  next
    assume "AnnDefEq G D (g_PiSnd h k) l r"
    then obtain rho A B C V a b where
      e1: "AnnDefEq G D h (a_Pi rho A B) (a_Pi rho C V)"
      and e2: "AnnDefEq G D k a b" and a: "AnnTyping G a A" and b: "AnnTyping G b C"
      and lr: "l = open_tm_wrt_tm B a" "r = open_tm_wrt_tm V b" by (rule conversion_PiSndE)
    have ca: "core_term a" and cb: "core_term b"
      using core_equality_support[OF e2] c ctx by simp_all
    show "infer_conversion_coercion G D (g_PiSnd h k) = Some (l,r)"
      using e1 e2 a b unfolding lr
      by (simp add: eqs[symmetric] infer_core_correct[OF ctx ca, symmetric] infer_core_correct[OF ctx cb, symmetric])
  qed
next
  case (g_CPiSnd h k j)
  have c: "core_co h" "core_co k" "core_co j" using frag g_CPiSnd by simp_all
  have inv: "AnnDefEq G D (g_CPiSnd h k j) l r =
    (\<exists>a a' A B b b' C V. AnnDefEq G D h (a_CPi (Eq a a' A) B) (a_CPi (Eq b b' C) V)
       \<and> AnnDefEq G (ctx_dom G) k a a' \<and> AnnDefEq G (ctx_dom G) j b b'
       \<and> l = open_tm_wrt_co B k \<and> r = open_tm_wrt_co V j)"
    unfolding fset_of_list_map by (blast intro: An_CPiSnd[simplified] elim: conversion_CPiSndE)
  show ?thesis unfolding g_CPiSnd inv
    by (simp only: infer_conversion_coercion.simps infer_core_equality_correct[OF ctx c(1), symmetric]
        infer_core_equality_correct[OF ctx c(2), symmetric] infer_core_equality_correct[OF ctx c(3), symmetric])
       (auto split: option.splits prod.splits tm.splits f_constraint.splits if_splits)
next
  case (g_IsoSnd h)
  have c: "core_iso h" using frag g_IsoSnd by simp
  have inv: "AnnDefEq G D (g_IsoSnd h) l r = (\<exists>a a' b b'. AnnIso G D h (Eq a a' l) (Eq b b' r))"
    by (blast intro: An_IsoSnd elim: conversion_IsoSndE)
  show ?thesis unfolding g_IsoSnd inv
    by (simp only: infer_conversion_coercion.simps infer_core_iso_correct[OF ctx c, symmetric])
       (auto split: option.splits prod.splits f_constraint.splits)
qed (insert frag; simp only: infer_conversion_coercion.simps conversion_coercion.simps infer_core_equality_correct[OF ctx])+

lemma ann_open_tm_swap:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
      "y |\<notin>| (binder_names G A a |\<union>| all_tm_names B)"
    and typing: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
      (open_tm_wrt_tm B (a_Var_f x))"
  shows "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y))
    (open_tm_wrt_tm B (a_Var_f y))"
proof -
  let ?f = "swap_name x y"
  have ra: "rename_tm_names ?f a = a" and rA: "rename_tm_names ?f A = A"
    and rB: "rename_tm_names ?f B = B"
    using fresh by (auto simp: binder_names_def intro: rename_tm_fresh)
  have rG: "rename_f_ctx ?f G = G"
    using fresh by (auto simp: binder_names_def intro: ann_ctx_swap_fresh[OF ctx])
  have "AnnTyping (rename_f_ctx ?f ((x, Tm A) # G))
    (rename_tm_names ?f (open_tm_wrt_tm a (a_Var_f x)))
    (rename_tm_names ?f (open_tm_wrt_tm B (a_Var_f x)))"
    using ann_typing_rename[OF swap_name_bij[of x y] typing] by simp
  then show ?thesis by (simp add: ra rA rB rG binder_rename swap_name_def)
qed

lemma ann_open_co_swap:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
      "y |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    and h: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
proof -
  let ?f = "swap_name x y"
  have rphi: "rename_constraint_names ?f phi = phi"
    using fresh by (auto simp: binder_names_def intro: rename_constraint_fresh)
  have rb: "rename_tm_names ?f b = b" and rB: "rename_tm_names ?f B = B"
    using fresh by (auto simp: binder_names_def intro: rename_tm_fresh)
  have rG: "rename_f_ctx ?f G = G"
    using fresh by (auto simp: binder_names_def intro: ann_ctx_swap_fresh[OF ctx])
  have "AnnTyping (rename_f_ctx ?f ((x, Co phi) # G))
      (rename_tm_names ?f (open_tm_wrt_co b (g_Var_f x)))
      (rename_tm_names ?f (open_tm_wrt_co B (g_Var_f x)))"
    using ann_typing_rename[OF swap_name_bij[of x y] h] by simp
  then show ?thesis by (simp add: rG rphi rb rB rename_open_co_tm swap_name_def)
qed

lemma ann_Abs_at_name:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| binder_names G A a"
    and A: "AnnTyping G A a_Star"
    and a: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
  shows "AnnTyping G (a_Abs r A a) (a_Pi r A (close_tm_name 0 x C))"
proof -
  let ?B = "close_tm_name 0 x C"
  let ?L = "binder_names G A a |\<union>| all_tm_names ?B"
  have other: "free_names_tm False C |\<subseteq>| name_domain False G"
    using ann_typing_support[OF a, where p=False] by simp
  have absent: "x |\<notin>| free_names_tm False C"
    using fresh fsubset_trans[OF other name_domain_subset] by (auto simp: binder_names_def dest: fsubsetD)
  have fresh_x: "x |\<notin>| ?L" using fresh absent by (simp add: plane_close_tm_tm)
  have x_type: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
       (open_tm_wrt_tm ?B (a_Var_f x))"
    using a by (simp add: open_close_tm_exact_tm)
  show ?thesis
  proof (rule An_Abs[simplified, OF A, where L="?L"]; intro allI impI)
    fix y assume "y |\<notin>| ?L"
    then show "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y))
      (open_tm_wrt_tm ?B (a_Var_f y))"
      by (rule ann_open_tm_swap[OF ctx fresh_x _ x_type])
  next
    fix y assume y: "y |\<notin>| ?L"
    show "RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
      using fresh y by (auto simp: binder_names_def intro: rho_open_swap[OF _ _ rho])
  qed
qed

lemma ann_CAbs_at_name:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| co_binder_names G phi b"
    and annotation: "AnnPropWff G phi"
    and body: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C"
  shows "AnnTyping G (a_CAbs phi b) (a_CPi phi (close_co_in_tm 0 x C))"
proof -
  let ?B = "close_co_in_tm 0 x C"
  let ?L = "co_binder_names G phi b |\<union>| all_tm_names ?B"
  have other: "free_names_tm True C |\<subseteq>| name_domain True G"
    using ann_typing_support[OF body, where p=True] by simp
  have absent: "x |\<notin>| free_names_tm True C"
    using fresh fsubset_trans[OF other name_domain_subset] by (auto simp: binder_names_def dest: fsubsetD)
  have fresh_x: "x |\<notin>| ?L" using fresh absent by (simp add: plane_close_co_tm)
  have at_x: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x))
       (open_tm_wrt_co ?B (g_Var_f x))"
    using body by (simp add: open_close_co_exact_tm)
  show ?thesis
  proof (rule core_cabs_intro[OF annotation, where L="?L"], intro allI impI)
    fix y assume "y |\<notin>| ?L"
    then show "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y))
        (open_tm_wrt_co ?B (g_Var_f y))"
      by (rule ann_open_co_swap[OF ctx fresh_x _ at_x])
  qed
qed

lemma ann_Pi_at_name:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| binder_names G A B"
    and A: "AnnTyping G A a_Star"
    and B: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  shows "AnnTyping G (a_Pi r A B) a_Star"
proof (rule An_Pi[simplified, OF _ A, where L="binder_names G A B"], intro allI impI)
  fix y assume y: "y |\<notin>| binder_names G A B"
  have "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm a_Star (a_Var_f y))"
    by (rule ann_open_tm_swap[OF ctx, where x=x and y=y and B=a_Star]) (simp_all add: fresh y B)
  then show "AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) a_Star" by simp
qed

lemma ann_Pi_typing:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| binder_names G A B"
  shows "AnnTyping G (a_Pi r A B) T =
    (T = a_Star \<and> AnnTyping G A a_Star \<and>
     AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)"
proof
  assume "AnnTyping G (a_Pi r A B) T"
  then obtain L where T: "T = a_Star" and A: "AnnTyping G A a_Star"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm B (a_Var_f y)) a_Star"
    by (rule AnnTyping_PiE)
  have "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x))
      (open_tm_wrt_tm a_Star (a_Var_f x))"
    by (rule ann_typing_at_open_tm[OF ctx, where L=L]) (simp_all add: body fresh)
  then show "T = a_Star \<and> AnnTyping G A a_Star \<and>
      AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    by (simp add: T A)
next
  assume "T = a_Star \<and> AnnTyping G A a_Star \<and>
      AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
  then show "AnnTyping G (a_Pi r A B) T"
    by (auto intro: ann_Pi_at_name[OF ctx fresh])
qed

lemma ann_Abs_typing:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| binder_names G A a"
  shows "AnnTyping G (a_Abs r A a) T =
    (AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C)))"
proof
  assume h: "AnnTyping G (a_Abs r A a) T"
  then obtain B L where T: "T = a_Pi r A B" and A: "AnnTyping G A a_Star"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Tm A) # G) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y))"
    and rho: "\<forall>y. y |\<notin>| L \<longrightarrow> RhoCheck r y (erase_tm (open_tm_wrt_tm a (a_Var_f y)))"
    by (rule AnnTyping_AbsE)
  have supp: "free_names_tm p B |\<subseteq>| name_domain p G" for p
    using ann_typing_support[OF h, where p=p] T by simp
  have support: "free_names_tm p B |\<subseteq>| ctx_dom G" for p
    by (rule fsubset_trans[OF supp name_domain_subset])
  have xB: "x |\<notin>| all_tm_names B"
    using fresh support[of True] support[of False] by (auto simp: binder_names_def dest: fsubsetD)
  have xt: "x |\<notin>| fv_tm_tm_tm B" using xB by (simp add: free_names_term_tm)
  have open_x: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x))
     (open_tm_wrt_tm B (a_Var_f x))"
    by (rule ann_typing_at_open_tm[OF ctx _ body]) (use fresh xB in simp)
  have rho_x: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    by (rule rho_open_cofinite[OF _ rho]) (use fresh in \<open>simp add: binder_names_def\<close>)
  show "AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C))"
  proof (intro conjI)
    show "AnnTyping G A a_Star" by (rule A)
    show "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))" by (rule rho_x)
    show "\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
        T = a_Pi r A (close_tm_name 0 x C)"
      by (rule exI[where x="open_tm_wrt_tm B (a_Var_f x)"])
        (simp add: open_x close_open_name_tm[OF xt] T)
  qed
next
  assume "AnnTyping G A a_Star \<and> RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) \<and>
      (\<exists>C. AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C \<and>
         T = a_Pi r A (close_tm_name 0 x C))"
  then obtain C where A: "AnnTyping G A a_Star"
    and rho: "RhoCheck r x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))"
    and body: "AnnTyping ((x, Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) C"
    and T: "T = a_Pi r A (close_tm_name 0 x C)" by blast
  show "AnnTyping G (a_Abs r A a) T"
    unfolding T by (rule ann_Abs_at_name[OF ctx fresh A body rho])
qed

lemma ann_CPi_typing:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| co_binder_names G phi B"
  shows "AnnTyping G (a_CPi phi B) T =
    (T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star)"
proof
  assume "AnnTyping G (a_CPi phi B) T"
  then obtain L where T: "T = a_Star" and phi: "AnnPropWff G phi"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) a_Star"
    by (rule AnnTyping_CPiE)
  have h: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    by (rule ann_typing_at_open_co[OF ctx, where L=L]) (simp_all add: body fresh)
  then show "T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using T phi by simp
next
  assume "T = a_Star \<and> AnnPropWff G phi \<and> AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
  then have T: "T = a_Star" and phi: "AnnPropWff G phi"
    and body: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star" by simp_all
  show "AnnTyping G (a_CPi phi B) T" unfolding T
  proof (rule core_cpi_intro[OF phi, where L="co_binder_names G phi B"], intro allI impI)
    fix y assume y: "y |\<notin>| co_binder_names G phi B"
    have "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) (open_tm_wrt_co a_Star (g_Var_f y))"
      by (rule ann_open_co_swap[OF ctx, where x=x]) (simp_all add: fresh y body)
    then show "AnnTyping ((y, Co phi) # G) (open_tm_wrt_co B (g_Var_f y)) a_Star" by simp
  qed
qed

lemma ann_CAbs_typing:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| co_binder_names G phi b"
  shows "AnnTyping G (a_CAbs phi b) T =
    (AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
      T = a_CPi phi (close_co_in_tm 0 x C)))"
proof
  assume h: "AnnTyping G (a_CAbs phi b) T"
  then obtain B L where T: "T = a_CPi phi B" and phi: "AnnPropWff G phi"
    and body: "\<forall>y. y |\<notin>| L \<longrightarrow>
      AnnTyping ((y, Co phi) # G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y))"
    by (rule AnnTyping_CAbsE)
  have supp: "free_names_tm p B |\<subseteq>| name_domain p G" for p
    using ann_typing_support[OF h, where p=p] T by simp
  have fv: "free_names_tm p B |\<subseteq>| ctx_dom G" for p
    by (rule fsubset_trans[OF supp name_domain_subset])
  have xf: "x |\<notin>| (co_binder_names G phi b |\<union>| all_tm_names B)"
    using fresh fv[of True] fv[of False] by (auto simp: binder_names_def dest: fsubsetD)
  have b: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
    by (rule ann_typing_at_open_co[OF ctx xf body])
  have cid: "close_co_in_tm 0 x (open_tm_wrt_co B (g_Var_f x)) = B"
    by (rule close_open_co_exact_tm) (use xf in auto)
  show "AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
    T = a_CPi phi (close_co_in_tm 0 x C))"
  proof (intro conjI)
    show "AnnPropWff G phi" by (rule phi)
    show "\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
      T = a_CPi phi (close_co_in_tm 0 x C)"
      by (rule exI[where x="open_tm_wrt_co B (g_Var_f x)"]) (simp add: T cid b)
  qed
next
  assume "AnnPropWff G phi \<and> (\<exists>C. AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C \<and>
    T = a_CPi phi (close_co_in_tm 0 x C))"
  then obtain C where phi: "AnnPropWff G phi" and b: "AnnTyping ((x, Co phi) # G) (open_tm_wrt_co b (g_Var_f x)) C"
    and T: "T = a_CPi phi (close_co_in_tm 0 x C)" by blast
  show "AnnTyping G (a_CAbs phi b) T" unfolding T
    by (rule ann_CAbs_at_name[OF ctx fresh phi b])
qed

lemma conversion_typing:
  "AnnTyping G (a_Conv a g) T =
    (\<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) g A T \<and> AnnTyping G T a_Star)"
  unfolding fset_of_list_map
  by (blast intro: An_Conv[simplified] elim: AnnTyping_ConvE)

subsection \<open>Validation of annotated judgments\<close>

lemma scope_mono_tm: "scoped_tm n m t \<Longrightarrow> n \<le> N \<Longrightarrow> m \<le> M \<Longrightarrow> scoped_tm N M t"
and scope_mono_brs: "scoped_brs n m bs \<Longrightarrow> n \<le> N \<Longrightarrow> m \<le> M \<Longrightarrow> scoped_brs N M bs"
and scope_mono_co: "scoped_co n m g \<Longrightarrow> n \<le> N \<Longrightarrow> m \<le> M \<Longrightarrow> scoped_co N M g"
and scope_mono_constraint: "scoped_constraint n m p \<Longrightarrow> n \<le> N \<Longrightarrow> m \<le> M \<Longrightarrow> scoped_constraint N M p"
  by (induction t and bs and g and p arbitrary: n m N M and n m N M and n m N M and n m N M
       rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: le_trans)

lemma scope_open_closed_tm_tm: "scoped_tm (Suc n) m t \<Longrightarrow> scoped_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scoped_tm n m (open_tm_wrt_tm_rec k u t)"
and scope_open_closed_tm_brs: "scoped_brs (Suc n) m bs \<Longrightarrow> scoped_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scoped_brs n m (open_brs_wrt_tm_rec k u bs)"
and scope_open_closed_tm_co: "scoped_co (Suc n) m g \<Longrightarrow> scoped_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scoped_co n m (open_co_wrt_tm_rec k u g)"
and scope_open_closed_tm_constraint: "scoped_constraint (Suc n) m p \<Longrightarrow> scoped_tm 0 0 u \<Longrightarrow> k \<le> n \<Longrightarrow> scoped_constraint n m (open_constraint_wrt_tm_rec k u p)"
  by (induction t and bs and g and p arbitrary: k n m and k n m and k n m and k n m
       rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: scoped_index_open split: if_splits intro: scope_mono_tm)

lemma scope_open_closed_co_tm: "scoped_tm n (Suc m) t \<Longrightarrow> scoped_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scoped_tm n m (open_tm_wrt_co_rec k u t)"
and scope_open_closed_co_brs: "scoped_brs n (Suc m) bs \<Longrightarrow> scoped_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scoped_brs n m (open_brs_wrt_co_rec k u bs)"
and scope_open_closed_co_co: "scoped_co n (Suc m) g \<Longrightarrow> scoped_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scoped_co n m (open_co_wrt_co_rec k u g)"
and scope_open_closed_co_constraint: "scoped_constraint n (Suc m) p \<Longrightarrow> scoped_co 0 0 u \<Longrightarrow> k \<le> m \<Longrightarrow> scoped_constraint n m (open_constraint_wrt_co_rec k u p)"
  by (induction t and bs and g and p arbitrary: k n m and k n m and k n m and k n m
       rule: tm.induct brs.induct co.induct f_constraint.induct) (auto simp: scoped_index_open split: if_splits intro: scope_mono_co)

lemma scope_cofinite_tm_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> scoped_tm n m (open_tm_wrt_tm_rec k (a_Var_f x) t)"
    and "k \<le> n"
  shows "scoped_tm (Suc n) m t"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_name_exists[of L] by blast
  from assms(1)[rule_format, OF x] assms(2) show ?thesis by (simp add: scoped_open_tm_tm)
qed

lemma scope_cofinite_co_tm:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> scoped_co n m (open_co_wrt_tm_rec k (a_Var_f x) t)"
    and "k \<le> n"
  shows "scoped_co (Suc n) m t"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_name_exists[of L] by blast
  from assms(1)[rule_format, OF x] assms(2) show ?thesis by (simp add: scoped_open_tm_co)
qed

lemma scope_cofinite_tm_co:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> scoped_tm n m (open_tm_wrt_co_rec k (g_Var_f x) t)"
    and "k \<le> m"
  shows "scoped_tm n (Suc m) t"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_name_exists[of L] by blast
  from assms(1)[rule_format, OF x] assms(2) show ?thesis by (simp add: scoped_open_co_tm)
qed

lemma scope_cofinite_co_co:
  assumes "\<forall>x. x |\<notin>| L \<longrightarrow> scoped_co n m (open_co_wrt_co_rec k (g_Var_f x) t)"
    and "k \<le> m"
  shows "scoped_co n (Suc m) t"
proof -
  obtain x where x: "x |\<notin>| L" using fresh_name_exists[of L] by blast
  from assms(1)[rule_format, OF x] assms(2) show ?thesis by (simp add: scoped_open_co_co)
qed

fun scoped_sort :: "f_sort \<Rightarrow> bool" where
  "scoped_sort (Tm a) = scoped_tm 0 0 a"
| "scoped_sort (Co p) = scoped_constraint 0 0 p"

lemma ann_constraint_scoped:
  "AnnPropWff G p \<Longrightarrow> scoped_constraint 0 0 p"
and ann_typing_scoped:
  "AnnTyping G t T \<Longrightarrow> scoped_tm 0 0 t \<and> scoped_tm 0 0 T"
and ann_iso_scoped:
  "AnnIso G D g p q \<Longrightarrow> scoped_co 0 0 g \<and> scoped_constraint 0 0 p \<and> scoped_constraint 0 0 q"
and ann_eq_scoped:
  "AnnDefEq G D g a b \<Longrightarrow> scoped_co 0 0 g \<and> scoped_tm 0 0 a \<and> scoped_tm 0 0 b"
and ann_ctx_scoped:
  "AnnCtx G \<Longrightarrow> \<forall>x v. (x,v) \<in> set G \<longrightarrow> scoped_sort v"
and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  have "scoped_tm (Suc 0) 0 B"
    by (rule scope_cofinite_tm_tm[where L=L and k=0]) (use An_Pi.IH(1) in auto)
  with An_Pi.IH(2) show ?case by simp
next
  case (An_Abs G A L a B rho)
  have "scoped_tm (Suc 0) 0 a" "scoped_tm (Suc 0) 0 B"
    by (rule scope_cofinite_tm_tm[where L=L and k=0]; use An_Abs.IH(2) in auto)+
  with An_Abs.IH(1) show ?case by simp
next
  case (An_CPi G p L B)
  have "scoped_tm 0 (Suc 0) B"
    by (rule scope_cofinite_tm_co[where L=L and k=0]) (use An_CPi.IH(2) in auto)
  with An_CPi.IH(1) show ?case by simp
next
  case (An_CAbs G p L a B)
  have "scoped_tm 0 (Suc 0) a" "scoped_tm 0 (Suc 0) B"
    by (rule scope_cofinite_tm_co[where L=L and k=0]; use An_CAbs.IH(2) in auto)+
  with An_CAbs.IH(1) show ?case by simp
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  have "scoped_co (Suc 0) 0 g2"
    by (rule scope_cofinite_co_tm[where L=L and k=0]) (use An_PiCong.IH(2) in auto)
  with An_PiCong.IH show ?case by simp
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  have g: "scoped_co 0 0 g1" using An_AbsCong.IH(1) by simp
  have b: "scoped_tm (Suc 0) 0 b1" "scoped_tm (Suc 0) 0 b2"
    by (rule scope_cofinite_tm_tm[where L=L and k=0]; use An_AbsCong.IH(2) in auto)+
  have c: "scoped_tm (Suc 0) 0 b3"
  proof (rule scope_cofinite_tm_tm[where L=L and k=0], intro allI impI)
    fix x assume x: "x |\<notin>| L"
    have transport: "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using An_AbsCong.hyps x by blast
    show "scoped_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x))"
      unfolding transport by (rule scope_open_closed_tm_tm[OF b(2)]) (use g in simp_all)
  qed simp
  have "scoped_co (Suc 0) 0 g2"
    by (rule scope_cofinite_co_tm[where L=L and k=0]) (use An_AbsCong.IH(2) in auto)
  with An_AbsCong.IH g b c show ?case by simp
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  have "scoped_co 0 (Suc 0) g3"
    by (rule scope_cofinite_co_co[where L=L and k=0]) (use An_CPiCong.IH(2) in auto)
  with An_CPiCong.IH show ?case by simp
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  have "scoped_co 0 (Suc 0) g3"
    by (rule scope_cofinite_co_co[where L=L and k=0]) (use An_CAbsCong.IH(2) in auto)
  with An_CAbsCong.IH show ?case by simp
next
  case (An_Assn G c a b A D)
  have "scoped_sort (Co (Eq a b A))" using An_Assn.IH[rule_format, OF An_Assn.hyps(2)] .
  thus ?case by simp
next
  case (An_Var G x A)
  have "scoped_sort (Tm A)" using An_Var.IH[rule_format, OF An_Var.hyps(2)] .
  thus ?case by simp
qed (auto intro: scope_open_closed_tm_tm scope_open_closed_co_tm)

lemma ann_typing_locally_closed:
  "AnnTyping G t T \<Longrightarrow> lc_tm t \<and> lc_tm T"
  using ann_typing_scoped by (simp add: scoped_tm_iff_lc)

fun subst_names_tm :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> tm \<Rightarrow> tm"
and subst_names_brs :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> brs \<Rightarrow> brs"
and subst_names_co :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> co \<Rightarrow> co"
and subst_names_constraint :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_constraint \<Rightarrow> f_constraint" where
  "subst_names_tm F C a_Star = a_Star"
| "subst_names_tm F C (a_Var_b i) = a_Var_b i"
| "subst_names_tm F C (a_Var_f i) = F i"
| "subst_names_tm F C (a_Abs rho a b) = a_Abs rho (subst_names_tm F C a) (subst_names_tm F C b)"
| "subst_names_tm F C (a_UAbs rho a) = a_UAbs rho (subst_names_tm F C a)"
| "subst_names_tm F C (a_App a rho b) = a_App (subst_names_tm F C a) rho (subst_names_tm F C b)"
| "subst_names_tm F C (a_Fam i) = a_Fam i"
| "subst_names_tm F C (a_Const i) = a_Const i"
| "subst_names_tm F C (a_Pi rho a b) = a_Pi rho (subst_names_tm F C a) (subst_names_tm F C b)"
| "subst_names_tm F C (a_Conv a g) = a_Conv (subst_names_tm F C a) (subst_names_co F C g)"
| "subst_names_tm F C (a_CPi phi a) = a_CPi (subst_names_constraint F C phi) (subst_names_tm F C a)"
| "subst_names_tm F C (a_CAbs phi a) = a_CAbs (subst_names_constraint F C phi) (subst_names_tm F C a)"
| "subst_names_tm F C (a_UCAbs a) = a_UCAbs (subst_names_tm F C a)"
| "subst_names_tm F C (a_CApp a g) = a_CApp (subst_names_tm F C a) (subst_names_co F C g)"
| "subst_names_tm F C a_Bullet = a_Bullet"
| "subst_names_tm F C (a_DataCon i) = a_DataCon i"
| "subst_names_tm F C (a_Case a bs) = a_Case (subst_names_tm F C a) (subst_names_brs F C bs)"
| "subst_names_brs F C br_None = br_None"
| "subst_names_brs F C (br_One i a bs) = br_One i (subst_names_tm F C a) (subst_names_brs F C bs)"
| "subst_names_co F C g_Triv = g_Triv"
| "subst_names_co F C (g_Var_b i) = g_Var_b i"
| "subst_names_co F C (g_Var_f i) = C i"
| "subst_names_co F C (g_Beta a b) = g_Beta (subst_names_tm F C a) (subst_names_tm F C b)"
| "subst_names_co F C (g_Refl a) = g_Refl (subst_names_tm F C a)"
| "subst_names_co F C (g_Refl2 a b g) = g_Refl2 (subst_names_tm F C a) (subst_names_tm F C b) (subst_names_co F C g)"
| "subst_names_co F C (g_Sym g) = g_Sym (subst_names_co F C g)"
| "subst_names_co F C (g_Trans g h) = g_Trans (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_PiCong rho g h) = g_PiCong rho (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_AbsCong rho g h) = g_AbsCong rho (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_AppCong g rho h) = g_AppCong (subst_names_co F C g) rho (subst_names_co F C h)"
| "subst_names_co F C (g_PiFst g) = g_PiFst (subst_names_co F C g)"
| "subst_names_co F C (g_CPiFst g) = g_CPiFst (subst_names_co F C g)"
| "subst_names_co F C (g_IsoSnd g) = g_IsoSnd (subst_names_co F C g)"
| "subst_names_co F C (g_PiSnd g h) = g_PiSnd (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_CPiCong g h) = g_CPiCong (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_CAbsCong g h j) = g_CAbsCong (subst_names_co F C g) (subst_names_co F C h) (subst_names_co F C j)"
| "subst_names_co F C (g_CAppCong g h j) = g_CAppCong (subst_names_co F C g) (subst_names_co F C h) (subst_names_co F C j)"
| "subst_names_co F C (g_CPiSnd g h j) = g_CPiSnd (subst_names_co F C g) (subst_names_co F C h) (subst_names_co F C j)"
| "subst_names_co F C (g_Cast g h) = g_Cast (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_EqCong g a h) = g_EqCong (subst_names_co F C g) (subst_names_tm F C a) (subst_names_co F C h)"
| "subst_names_co F C (g_IsoConv phi psi g) = g_IsoConv (subst_names_constraint F C phi) (subst_names_constraint F C psi) (subst_names_co F C g)"
| "subst_names_co F C (g_Eta a) = g_Eta (subst_names_tm F C a)"
| "subst_names_co F C (g_Left g h) = g_Left (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_co F C (g_Right g h) = g_Right (subst_names_co F C g) (subst_names_co F C h)"
| "subst_names_constraint F C (Eq a b A) = Eq (subst_names_tm F C a) (subst_names_tm F C b) (subst_names_tm F C A)"

lemma scope_open_inert_tm_tm: "scoped_tm n m t \<Longrightarrow> n \<le> k \<Longrightarrow> open_tm_wrt_tm_rec k u t = t"
and scope_open_inert_tm_brs: "scoped_brs n m bs \<Longrightarrow> n \<le> k \<Longrightarrow> open_brs_wrt_tm_rec k u bs = bs"
and scope_open_inert_tm_co: "scoped_co n m g \<Longrightarrow> n \<le> k \<Longrightarrow> open_co_wrt_tm_rec k u g = g"
and scope_open_inert_tm_constraint: "scoped_constraint n m p \<Longrightarrow> n \<le> k \<Longrightarrow> open_constraint_wrt_tm_rec k u p = p"
  by (induction t and bs and g and p arbitrary: n m k and n m k and n m k and n m k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

lemma scope_open_inert_co_tm: "scoped_tm n m t \<Longrightarrow> m \<le> k \<Longrightarrow> open_tm_wrt_co_rec k u t = t"
and scope_open_inert_co_brs: "scoped_brs n m bs \<Longrightarrow> m \<le> k \<Longrightarrow> open_brs_wrt_co_rec k u bs = bs"
and scope_open_inert_co_co: "scoped_co n m g \<Longrightarrow> m \<le> k \<Longrightarrow> open_co_wrt_co_rec k u g = g"
and scope_open_inert_co_constraint: "scoped_constraint n m p \<Longrightarrow> m \<le> k \<Longrightarrow> open_constraint_wrt_co_rec k u p = p"
  by (induction t and bs and g and p arbitrary: n m k and n m k and n m k and n m k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits)

definition scoped_replacements :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> bool" where
  "scoped_replacements F C = ((\<forall>x. scoped_tm 0 0 (F x)) \<and> (\<forall>x. scoped_co 0 0 (C x)))"

lemma scoped_replacementsD:
  "scoped_replacements F C \<Longrightarrow> scoped_tm 0 0 (F x)"
  "scoped_replacements F C \<Longrightarrow> scoped_co 0 0 (C x)"
  unfolding scoped_replacements_def by auto

lemma scope_subst_names_tm: "scoped_replacements F C \<Longrightarrow> scoped_tm n m t \<Longrightarrow> scoped_tm n m (subst_names_tm F C t)"
and scope_subst_names_brs: "scoped_replacements F C \<Longrightarrow> scoped_brs n m bs \<Longrightarrow> scoped_brs n m (subst_names_brs F C bs)"
and scope_subst_names_co: "scoped_replacements F C \<Longrightarrow> scoped_co n m g \<Longrightarrow> scoped_co n m (subst_names_co F C g)"
and scope_subst_names_constraint: "scoped_replacements F C \<Longrightarrow> scoped_constraint n m p \<Longrightarrow> scoped_constraint n m (subst_names_constraint F C p)"
  by (induction t and bs and g and p arbitrary: n m and n m and n m and n m rule: tm.induct brs.induct co.induct f_constraint.induct) (auto intro: scope_mono_tm[OF scoped_replacementsD(1)] scope_mono_co[OF scoped_replacementsD(2)])

lemma subst_names_open_tm_tm: "scoped_replacements F C \<Longrightarrow> subst_names_tm F C (open_tm_wrt_tm_rec k u t) =
      open_tm_wrt_tm_rec k (subst_names_tm F C u) (subst_names_tm F C t)"
and subst_names_open_tm_brs: "scoped_replacements F C \<Longrightarrow> subst_names_brs F C (open_brs_wrt_tm_rec k u bs) =
      open_brs_wrt_tm_rec k (subst_names_tm F C u) (subst_names_brs F C bs)"
and subst_names_open_tm_co: "scoped_replacements F C \<Longrightarrow> subst_names_co F C (open_co_wrt_tm_rec k u g) =
      open_co_wrt_tm_rec k (subst_names_tm F C u) (subst_names_co F C g)"
and subst_names_open_tm_constraint: "scoped_replacements F C \<Longrightarrow> subst_names_constraint F C (open_constraint_wrt_tm_rec k u p) =
      open_constraint_wrt_tm_rec k (subst_names_tm F C u) (subst_names_constraint F C p)"
  by (induction t and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits
        simp: scope_open_inert_tm_tm[OF scoped_replacementsD(1)] scope_open_inert_tm_co[OF scoped_replacementsD(2)])

lemma subst_names_open_co_tm: "scoped_replacements F C \<Longrightarrow> subst_names_tm F C (open_tm_wrt_co_rec k u t) =
      open_tm_wrt_co_rec k (subst_names_co F C u) (subst_names_tm F C t)"
and subst_names_open_co_brs: "scoped_replacements F C \<Longrightarrow> subst_names_brs F C (open_brs_wrt_co_rec k u bs) =
      open_brs_wrt_co_rec k (subst_names_co F C u) (subst_names_brs F C bs)"
and subst_names_open_co_co: "scoped_replacements F C \<Longrightarrow> subst_names_co F C (open_co_wrt_co_rec k u g) =
      open_co_wrt_co_rec k (subst_names_co F C u) (subst_names_co F C g)"
and subst_names_open_co_constraint: "scoped_replacements F C \<Longrightarrow> subst_names_constraint F C (open_constraint_wrt_co_rec k u p) =
      open_constraint_wrt_co_rec k (subst_names_co F C u) (subst_names_constraint F C p)"
  by (induction t and bs and g and p arbitrary: k and k and k and k rule: tm.induct brs.induct co.induct f_constraint.induct) (auto split: if_splits
        simp: scope_open_inert_co_tm[OF scoped_replacementsD(1)] scope_open_inert_co_co[OF scoped_replacementsD(2)])

lemma subst_names_same_tm: "(\<And>x. x |\<in>| free_names_tm True t \<Longrightarrow> F x = a_Var_f x) \<Longrightarrow>
      (\<And>x. x |\<in>| free_names_tm False t \<Longrightarrow> C x = g_Var_f x) \<Longrightarrow>
      subst_names_tm F C t = t"
and subst_names_same_brs: "(\<And>x. x |\<in>| free_names_brs True bs \<Longrightarrow> F x = a_Var_f x) \<Longrightarrow>
      (\<And>x. x |\<in>| free_names_brs False bs \<Longrightarrow> C x = g_Var_f x) \<Longrightarrow>
      subst_names_brs F C bs = bs"
and subst_names_same_co: "(\<And>x. x |\<in>| free_names_co True g \<Longrightarrow> F x = a_Var_f x) \<Longrightarrow>
      (\<And>x. x |\<in>| free_names_co False g \<Longrightarrow> C x = g_Var_f x) \<Longrightarrow>
      subst_names_co F C g = g"
and subst_names_same_constraint: "(\<And>x. x |\<in>| free_names_constraint True p \<Longrightarrow> F x = a_Var_f x) \<Longrightarrow>
      (\<And>x. x |\<in>| free_names_constraint False p \<Longrightarrow> C x = g_Var_f x) \<Longrightarrow>
      subst_names_constraint F C p = p"
  by (induction t and bs and g and p  rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma subst_names_avoids_tm: "x |\<notin>| free_names_tm True t \<Longrightarrow>
      (\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| free_names_tm True (F y)) \<Longrightarrow>
      (\<And>y. x |\<notin>| free_names_co True (C y)) \<Longrightarrow>
      x |\<notin>| free_names_tm True (subst_names_tm F C t)"
and subst_names_avoids_brs: "x |\<notin>| free_names_brs True bs \<Longrightarrow>
      (\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| free_names_tm True (F y)) \<Longrightarrow>
      (\<And>y. x |\<notin>| free_names_co True (C y)) \<Longrightarrow>
      x |\<notin>| free_names_brs True (subst_names_brs F C bs)"
and subst_names_avoids_co: "x |\<notin>| free_names_co True g \<Longrightarrow>
      (\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| free_names_tm True (F y)) \<Longrightarrow>
      (\<And>y. x |\<notin>| free_names_co True (C y)) \<Longrightarrow>
      x |\<notin>| free_names_co True (subst_names_co F C g)"
and subst_names_avoids_constraint: "x |\<notin>| free_names_constraint True p \<Longrightarrow>
      (\<And>y. y \<noteq> x \<Longrightarrow> x |\<notin>| free_names_tm True (F y)) \<Longrightarrow>
      (\<And>y. x |\<notin>| free_names_co True (C y)) \<Longrightarrow>
      x |\<notin>| free_names_constraint True (subst_names_constraint F C p)"
  by (induction t and bs and g and p  rule: tm.induct brs.induct co.induct f_constraint.induct) auto

lemma erase_scoped_tm:
  "scoped_tm n m t \<Longrightarrow> scoped_tm n m (erase_tm t)"
and erase_scoped_brs:
  "scoped_brs n m bs \<Longrightarrow> scoped_brs n m (erase_brs bs)"
and erase_scoped_constraint:
  "scoped_constraint n m p \<Longrightarrow> scoped_constraint n m (erase_constraint p)"
  by (induction t and bs and p arbitrary: n m and n m and n m
       rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma erase_subst_names_tm:
  "erase_tm (subst_names_tm F C t) = subst_names_tm (erase_tm \<circ> F) g_Var_f (erase_tm t)"
and erase_subst_names_brs:
  "erase_brs (subst_names_brs F C bs) = subst_names_brs (erase_tm \<circ> F) g_Var_f (erase_brs bs)"
and erase_subst_names_constraint:
  "erase_constraint (subst_names_constraint F C p) = subst_names_constraint (erase_tm \<circ> F) g_Var_f (erase_constraint p)"
  by (induction t and bs and p rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma scoped_replacements_erased:
  "scoped_replacements F C \<Longrightarrow> scoped_replacements (erase_tm \<circ> F) g_Var_f"
  by (auto simp: scoped_replacements_def intro: erase_scoped_tm)

lemma value_at_subst_names:
  "scoped_replacements F C \<Longrightarrow> value_at cast n m t \<Longrightarrow> value_at cast n m (subst_names_tm F C t)"
  by (induction cast n m t rule: value_at.induct)
     (auto intro: scope_subst_names_tm scope_subst_names_co scope_subst_names_constraint)

lemma subst_names_fix_type [simp]:
  "subst_names_tm F C FixTy = FixTy"
  by (simp add: FixTy_def)

lemma subst_names_fix_value [simp]:
  "subst_names_tm F C (erase_tm FixDef) = erase_tm FixDef"
  by (simp add: FixDef_def)

lemmas beta_app_intro = Beta_AppAbs
lemmas beta_capp_intro = Beta_CAppCAbs
lemmas beta_fam_intro = Beta_Axiom

lemma beta_subst_names:
  assumes beta: "Beta a b" and sc: "scoped_replacements F C"
  shows "Beta (subst_names_tm F C a) (subst_names_tm F C b)"
  using beta
proof (cases rule: Beta.cases)
  case (Beta_AppAbs arg rho v)
  have arg: "lc_tm (subst_names_tm F C arg)"
    using Beta_AppAbs scope_subst_names_tm[OF sc, of 0 0 arg]
    by (simp add: scoped_tm_iff_lc[symmetric])
  have v: "Value (a_UAbs rho (subst_names_tm F C v))"
    using Beta_AppAbs(4) value_at_subst_names[OF sc, of False 0 0 "a_UAbs rho v"]
    by (simp only: subst_names_tm.simps value_check)
  from beta_app_intro[OF arg v] show ?thesis
    using Beta_AppAbs by (simp add: subst_names_open_tm_tm[OF sc])
next
  case (Beta_CAppCAbs v)
  have "lc_tm (a_UCAbs (subst_names_tm F C v))"
    using Beta_CAppCAbs(3) scope_subst_names_tm[OF sc, of 0 0 "a_UCAbs v"]
    by (simp only: subst_names_tm.simps scoped_tm_iff_lc)
  from beta_capp_intro[OF this] show ?thesis
    using Beta_CAppCAbs by (simp add: subst_names_open_co_tm[OF sc])
next
  case Beta_Axiom
  have "Beta (a_Fam Fix) (erase_tm FixDef)"
    by (rule beta_fam_intro[where A="erase_tm FixTy"]) (simp add: toplevel_def erase_sig_def an_toplevel_def)
  with Beta_Axiom show ?thesis by (auto simp: toplevel_def erase_sig_def an_toplevel_def)
qed

fun subst_names_sort :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_sort \<Rightarrow> f_sort" where
  "subst_names_sort F C (Tm A) = Tm (subst_names_tm F C A)"
| "subst_names_sort F C (Co p) = Co (subst_names_constraint F C p)"

definition preserves_available ::
  "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_ctx \<Rightarrow> nat fset
    \<Rightarrow> f_ctx \<Rightarrow> nat fset \<Rightarrow> bool" where
  "preserves_available F C G D H E =
   (\<forall>x a b A. (x, Co (Eq a b A)) \<in> set G \<longrightarrow> x |\<in>| D \<longrightarrow>
    AnnDefEq H E (C x) (subst_names_tm F C a) (subst_names_tm F C b))"

definition preserves_context :: "(nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> f_ctx \<Rightarrow> f_ctx \<Rightarrow> bool" where
  "preserves_context F C G H =
    (AnnCtx H \<and> preserves_available F C G (ctx_dom G) H (ctx_dom H) \<and>
      (\<forall>x A. (x, Tm A) \<in> set G \<longrightarrow> AnnTyping H (F x) (subst_names_tm F C A)))"

lemma preserves_contextD:
  "preserves_context F C G H \<Longrightarrow> AnnCtx H"
  "preserves_context F C G H \<Longrightarrow> preserves_available F C G (ctx_dom G) H (ctx_dom H)"
  "preserves_context F C G H \<Longrightarrow> (x,Tm A) \<in> set G \<Longrightarrow> AnnTyping H (F x) (subst_names_tm F C A)"
  unfolding preserves_context_def by auto

lemma preserves_availableD:
  "preserves_available F C G D H E \<Longrightarrow> (x,Co (Eq a b A)) \<in> set G
    \<Longrightarrow> x |\<in>| D \<Longrightarrow> AnnDefEq H E (C x) (subst_names_tm F C a) (subst_names_tm F C b)"
  unfolding preserves_available_def by blast

lemma domain_of_binding: "(x,s) \<in> set G \<Longrightarrow> x |\<in>| ctx_dom G"
  by (auto simp: fset_of_list_elem intro: rev_image_eqI)

lemma extends_preserves_available:
  assumes old: "preserves_available F C G D H E"
    and x: "x |\<notin>| D"
    and h: "AnnCtx ((x,subst_names_sort F C s)#H)"
  shows "preserves_available F C ((x,s)#G) D ((x,subst_names_sort F C s)#H) E"
  unfolding preserves_available_def
proof (intro allI impI)
  fix c a b A assume bind: "(c,Co (Eq a b A)) \<in> set ((x,s)#G)" and c: "c |\<in>| D"
  have "(c,Co (Eq a b A)) \<in> set G" using bind c x by auto
  from preserves_availableD[OF old this c] show
    "AnnDefEq ((x,subst_names_sort F C s)#H) E (C c) (subst_names_tm F C a) (subst_names_tm F C b)"
    by (rule ann_equality_weaken[rule_format]) (use h in auto)
qed

lemma extend_preserves_context:
  assumes map: "preserves_context F C G H"
    and h: "AnnCtx ((x,subst_names_sort F C s)#H)"
    and name: "F x = a_Var_f x" "C x = g_Var_f x"
  shows "preserves_context F C ((x,s)#G) ((x,subst_names_sort F C s)#H)"
proof -
  let ?K = "(x,subst_names_sort F C s)#H"
  have sub: "set H \<subseteq> set ?K" by auto
  have typed: "AnnTyping ?K (F c) (subst_names_tm F C A)" if bind: "(c,Tm A) \<in> set ((x,s)#G)" for c A
  proof (cases "(c,Tm A) \<in> set G")
    case True
    from preserves_contextD(3)[OF map True] show ?thesis by (rule ann_typing_weaken[rule_format, OF _ sub h])
  next
    case False
    then have "c = x" "s = Tm A" using bind by auto
    thus ?thesis using name h by (auto intro: An_Var)
  qed
  have available: "preserves_available F C ((x,s)#G) (ctx_dom ((x,s)#G)) ?K (ctx_dom ?K)"
    unfolding preserves_available_def
  proof (intro allI impI)
    fix c a b A assume bind: "(c, Co (Eq a b A)) \<in> set ((x,s)#G)"
    show "AnnDefEq ?K (ctx_dom ?K) (C c) (subst_names_tm F C a) (subst_names_tm F C b)"
    proof (cases "(c,Co (Eq a b A)) \<in> set G")
      case True
      have e: "AnnDefEq H (ctx_dom H) (C c) (subst_names_tm F C a) (subst_names_tm F C b)"
        by (rule preserves_availableD[OF preserves_contextD(2)[OF map] True domain_of_binding[OF True]])
      from e show ?thesis by (rule ann_equality_weaken[rule_format, OF _ sub h ctx_dom_mono[OF sub]])
    next
      case False
      then have "c = x" "s = Co (Eq a b A)" using bind by auto
      thus ?thesis using name h by (auto intro: An_Assn[simplified])
    qed
  qed
  show ?thesis unfolding preserves_context_def using h available typed by blast
qed

definition protects_names ::
  "nat fset \<Rightarrow> (nat \<Rightarrow> tm) \<Rightarrow> (nat \<Rightarrow> co) \<Rightarrow> bool" where
  "protects_names M F C =
    (\<forall>x. x |\<notin>| M \<longrightarrow>
      (F x = a_Var_f x \<and> C x = g_Var_f x \<and>
       (\<forall>y. y \<noteq> x \<longrightarrow> x |\<notin>| fv_tm_tm_tm (erase_tm (F y)))))"

lemma protects_namesD:
  "protects_names M F C \<Longrightarrow> x |\<notin>| M \<Longrightarrow> F x = a_Var_f x"
  "protects_names M F C \<Longrightarrow> x |\<notin>| M \<Longrightarrow> C x = g_Var_f x"
  "protects_names M F C \<Longrightarrow> x |\<notin>| M \<Longrightarrow> y \<noteq> x \<Longrightarrow>
    x |\<notin>| fv_tm_tm_tm (erase_tm (F y))"
  unfolding protects_names_def by blast+

lemma rho_subst_names:
  assumes rho: "RhoCheck r x (erase_tm a)" and pr: "protects_names M F C" and x: "x |\<notin>| M"
  shows "RhoCheck r x (erase_tm (subst_names_tm F C a))"
proof (cases r)
  case Rel
  thus ?thesis by simp
next
  case Irrel
  have notin: "x |\<notin>| free_names_tm True (erase_tm a)" using rho Irrel by (simp add: free_names_term_tm)
  have "x |\<notin>| free_names_tm True (subst_names_tm (erase_tm \<circ> F) g_Var_f (erase_tm a))"
  proof (rule subst_names_avoids_tm[OF notin])
    fix y assume "y \<noteq> x"
    from protects_namesD(3)[OF pr x this] show "x |\<notin>| free_names_tm True ((erase_tm \<circ> F) y)"
      by (simp add: free_names_term_tm)
  qed simp
  thus ?thesis using Irrel by (simp add: erase_subst_names_tm free_names_term_tm)
qed

lemma beta_subst_erasure:
  assumes "Beta (erase_tm a) (erase_tm b)" "scoped_replacements F C"
  shows "Beta (erase_tm (subst_names_tm F C a)) (erase_tm (subst_names_tm F C b))"
  unfolding erase_subst_names_tm by (rule beta_subst_names[OF assms(1) scoped_replacements_erased[OF assms(2)]])

lemmas subst_rule_Conv = An_Conv[simplified]
lemmas subst_rule_CApp = An_CApp[simplified]
lemmas subst_rule_EraseEq = An_EraseEq[simplified]
lemmas subst_rule_Sym = An_Sym[simplified]
lemmas subst_rule_Trans = An_Trans[simplified]
lemmas subst_rule_Beta = An_Beta[simplified]
lemmas subst_rule_AppCong = An_AppCong[simplified]
lemmas subst_rule_PiSnd = An_PiSnd[simplified]
lemmas subst_rule_CAppCong = An_CAppCong[simplified]
lemmas subst_rule_CPiSnd = An_CPiSnd[simplified]
lemmas subst_rule_Cast = An_Cast[simplified]

lemma ann_substitute_names:
  fixes F :: "nat \<Rightarrow> tm" and C :: "nat \<Rightarrow> co"
  assumes scoped: "scoped_replacements F C" and protected: "protects_names M F C"
  shows ann_subst_wff:
    "AnnPropWff G p \<Longrightarrow> \<forall>H. preserves_context F C G H \<longrightarrow> AnnPropWff H (subst_names_constraint F C p)"
  and ann_subst_typing:
    "AnnTyping G a A \<Longrightarrow> \<forall>H. preserves_context F C G H \<longrightarrow>
      AnnTyping H (subst_names_tm F C a) (subst_names_tm F C A)"
  and ann_subst_iso:
    "AnnIso G D g p q \<Longrightarrow> \<forall>H E. preserves_context F C G H \<longrightarrow>
      preserves_available F C G D H E \<longrightarrow>
      AnnIso H E (subst_names_co F C g) (subst_names_constraint F C p) (subst_names_constraint F C q)"
  and ann_subst_equality:
    "AnnDefEq G D g a b \<Longrightarrow> \<forall>H E. preserves_context F C G H \<longrightarrow>
      preserves_available F C G D H E \<longrightarrow>
      AnnDefEq H E (subst_names_co F C g) (subst_names_tm F C a) (subst_names_tm F C b)"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Pi L A G B rho)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    have domain: "AnnTyping H (subst_names_tm F C A) a_Star" using An_Pi.IH(2)[rule_format, OF map] by simp
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Tm (subst_names_tm F C A)) # H)
      (open_tm_wrt_tm (subst_names_tm F C B) (a_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H)"
      have old: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H" and keep: "x |\<notin>| M"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Tm (subst_names_tm F C A)) # H)"
        by (rule ann_ctx_extend_tm[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Tm A) # G) ((x,Tm (subst_names_tm F C A)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Tm A"] ctx same by simp
      from An_Pi.IH(1)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old lift]
      show "AnnTyping ((x,Tm (subst_names_tm F C A)) # H)
      (open_tm_wrt_tm (subst_names_tm F C B) (a_Var_f x)) a_Star"
        by (simp add: subst_names_open_tm_tm[OF scoped] same)
    qed
    have "AnnTyping H (a_Pi rho (subst_names_tm F C A) (subst_names_tm F C B)) a_Star" by (rule core_pi_intro[OF body domain])
    then show "AnnTyping H (subst_names_tm F C (a_Pi rho A B)) (subst_names_tm F C a_Star)" by simp
  qed
next
  case (An_Abs G A L a B rho)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    have domain: "AnnTyping H (subst_names_tm F C A) a_Star" using An_Abs.IH(1)[rule_format, OF map] by simp
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Tm (subst_names_tm F C A)) # H)
      (open_tm_wrt_tm (subst_names_tm F C a) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C B) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H)"
      have old: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H" and keep: "x |\<notin>| M"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Tm (subst_names_tm F C A)) # H)"
        by (rule ann_ctx_extend_tm[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Tm A) # G) ((x,Tm (subst_names_tm F C A)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Tm A"] ctx same by simp
      from An_Abs.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old lift]
      show "AnnTyping ((x,Tm (subst_names_tm F C A)) # H)
      (open_tm_wrt_tm (subst_names_tm F C a) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C B) (a_Var_f x))"
        by (simp add: subst_names_open_tm_tm[OF scoped] same)
    qed
    have rel: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C a) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))" using An_Abs.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from rho_subst_names[OF old protected keep] show
        "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C a) (a_Var_f x)))"
        by (simp add: subst_names_open_tm_tm[OF scoped] protects_namesD(1)[OF protected keep])
    qed
    have "AnnTyping H (a_Abs rho (subst_names_tm F C A) (subst_names_tm F C a)) (a_Pi rho (subst_names_tm F C A) (subst_names_tm F C B))" by (rule core_abs_intro[OF domain body rel])
    then show "AnnTyping H (subst_names_tm F C (a_Abs rho A a)) (subst_names_tm F C (a_Pi rho A B))" by simp
  qed
next
  case (An_CPi G p L B)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    have domain: "AnnPropWff H (subst_names_constraint F C p)" using An_CPi.IH(1)[rule_format, OF map] by simp
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Co (subst_names_constraint F C p)) # H)
      (open_tm_wrt_co (subst_names_tm F C B) (g_Var_f x)) a_Star"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H)"
      have old: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H" and keep: "x |\<notin>| M"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Co (subst_names_constraint F C p)) # H)"
        by (rule ann_ctx_extend_co[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Co p) # G) ((x,Co (subst_names_constraint F C p)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Co p"] ctx same by simp
      from An_CPi.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old lift]
      show "AnnTyping ((x,Co (subst_names_constraint F C p)) # H)
      (open_tm_wrt_co (subst_names_tm F C B) (g_Var_f x)) a_Star"
        by (simp add: subst_names_open_co_tm[OF scoped] same)
    qed
    have "AnnTyping H (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B)) a_Star" by (rule core_cpi_intro[OF domain body])
    then show "AnnTyping H (subst_names_tm F C (a_CPi p B)) (subst_names_tm F C a_Star)" by simp
  qed
next
  case (An_CAbs G p L a B)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    have domain: "AnnPropWff H (subst_names_constraint F C p)" using An_CAbs.IH(1)[rule_format, OF map] by simp
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H) \<longrightarrow> AnnTyping ((x,Co (subst_names_constraint F C p)) # H)
      (open_tm_wrt_co (subst_names_tm F C a) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C B) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H)"
      have old: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H" and keep: "x |\<notin>| M"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Co (subst_names_constraint F C p)) # H)"
        by (rule ann_ctx_extend_co[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Co p) # G) ((x,Co (subst_names_constraint F C p)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Co p"] ctx same by simp
      from An_CAbs.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old lift]
      show "AnnTyping ((x,Co (subst_names_constraint F C p)) # H)
      (open_tm_wrt_co (subst_names_tm F C a) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C B) (g_Var_f x))"
        by (simp add: subst_names_open_co_tm[OF scoped] same)
    qed
    have "AnnTyping H (a_CAbs (subst_names_constraint F C p) (subst_names_tm F C a)) (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B))" by (rule core_cabs_intro[OF domain body])
    then show "AnnTyping H (subst_names_tm F C (a_CAbs p a)) (subst_names_tm F C (a_CPi p B))" by simp
  qed
next
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and available: "preserves_available F C G D H E"
    have first: "AnnDefEq H E (subst_names_co F C g1) (subst_names_tm F C A1) (subst_names_tm F C A2)" using An_PiCong.IH(1)[rule_format, OF map available] by simp
    have p3: "AnnTyping H (a_Pi rho (subst_names_tm F C A1) (subst_names_tm F C B1)) a_Star" using An_PiCong.IH(3)[rule_format, OF map] by simp
    have p4: "AnnTyping H (a_Pi rho (subst_names_tm F C A1) (subst_names_tm F C B2)) a_Star" using An_PiCong.IH(4)[rule_format, OF map] by simp
    have p5: "AnnTyping H (a_Pi rho (subst_names_tm F C A2) (subst_names_tm F C B3)) a_Star" using An_PiCong.IH(5)[rule_format, OF map] by simp
    have domain: "AnnTyping H (subst_names_tm F C A1) a_Star" using p3 by (auto elim!: AnnTyping_PiE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow> AnnDefEq ((x,Tm (subst_names_tm F C A1)) # H) E (open_co_wrt_tm (subst_names_co F C g2) (a_Var_f x))
      (open_tm_wrt_tm (subst_names_tm F C B1) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C B2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have ol: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
        and keep: "x |\<notin>| M" and unavailable: "x |\<notin>| D"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Tm (subst_names_tm F C A1)) # H)"
        by (rule ann_ctx_extend_tm[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Tm A1) # G) ((x,Tm (subst_names_tm F C A1)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Tm A1"] ctx same by simp
      have avail: "preserves_available F C ((x,Tm A1) # G) D ((x,Tm (subst_names_tm F C A1)) # H) E"
        using extends_preserves_available[OF available unavailable, where s="Tm A1"] ctx by simp
      from An_PiCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF ol lift avail]
      show "AnnDefEq ((x,Tm (subst_names_tm F C A1)) # H) E (open_co_wrt_tm (subst_names_co F C g2) (a_Var_f x))
      (open_tm_wrt_tm (subst_names_tm F C B1) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C B2) (a_Var_f x))"
        by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_tm_co[OF scoped] same)
    qed
    have transfer: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      open_tm_wrt_tm (subst_names_tm F C B3) (a_Var_f x) = open_tm_wrt_tm (subst_names_tm F C B2) (a_Conv (a_Var_f x) (g_Sym (subst_names_co F C g1)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))"
        using An_PiCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from arg_cong[OF old, of "subst_names_tm F C"] show
        "open_tm_wrt_tm (subst_names_tm F C B3) (a_Var_f x) = open_tm_wrt_tm (subst_names_tm F C B2) (a_Conv (a_Var_f x) (g_Sym (subst_names_co F C g1)))"
        by (simp add: subst_names_open_tm_tm[OF scoped] protects_namesD(1,2)[OF protected keep])
    qed
    have "AnnDefEq H E (g_PiCong rho (subst_names_co F C g1) (subst_names_co F C g2))
      (a_Pi rho (subst_names_tm F C A1) (subst_names_tm F C B1)) (a_Pi rho (subst_names_tm F C A2) (subst_names_tm F C B3))"
      by (rule AnnDefEq_Intro_PiCong[where L="L |\<union>| M |\<union>| ctx_dom H |\<union>| D", simplified, OF first body[simplified] transfer[simplified] p3 p4 p5])
    then show "AnnDefEq H E (subst_names_co F C (g_PiCong rho g1 g2))
      (subst_names_tm F C (a_Pi rho A1 B1)) (subst_names_tm F C (a_Pi rho A2 B3))" by simp
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and available: "preserves_available F C G D H E"
    have first: "AnnDefEq H E (subst_names_co F C g1) (subst_names_tm F C A1) (subst_names_tm F C A2)" using An_AbsCong.IH(1)[rule_format, OF map available] by simp
    have p3: "AnnTyping H (subst_names_tm F C A1) a_Star" using An_AbsCong.IH(3)[rule_format, OF map] by simp
    have p4: "AnnTyping H (subst_names_tm F C A2) a_Star" using An_AbsCong.IH(4)[rule_format, OF map] by simp
    have p5: "AnnTyping H (a_Abs rho (subst_names_tm F C A1) (subst_names_tm F C b2)) (subst_names_tm F C B)" using An_AbsCong.IH(5)[rule_format, OF map] by simp
    have domain: "AnnTyping H (subst_names_tm F C A1) a_Star" using p3 .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow> AnnDefEq ((x,Tm (subst_names_tm F C A1)) # H) E (open_co_wrt_tm (subst_names_co F C g2) (a_Var_f x))
      (open_tm_wrt_tm (subst_names_tm F C b1) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C b2) (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have ol: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
        and keep: "x |\<notin>| M" and unavailable: "x |\<notin>| D"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Tm (subst_names_tm F C A1)) # H)"
        by (rule ann_ctx_extend_tm[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Tm A1) # G) ((x,Tm (subst_names_tm F C A1)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Tm A1"] ctx same by simp
      have avail: "preserves_available F C ((x,Tm A1) # G) D ((x,Tm (subst_names_tm F C A1)) # H) E"
        using extends_preserves_available[OF available unavailable, where s="Tm A1"] ctx by simp
      from An_AbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF ol lift avail]
      show "AnnDefEq ((x,Tm (subst_names_tm F C A1)) # H) E (open_co_wrt_tm (subst_names_co F C g2) (a_Var_f x))
      (open_tm_wrt_tm (subst_names_tm F C b1) (a_Var_f x)) (open_tm_wrt_tm (subst_names_tm F C b2) (a_Var_f x))"
        by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_tm_co[OF scoped] same)
    qed
    have transfer: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      open_tm_wrt_tm (subst_names_tm F C b3) (a_Var_f x) = open_tm_wrt_tm (subst_names_tm F C b2) (a_Conv (a_Var_f x) (g_Sym (subst_names_co F C g1)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
        using An_AbsCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from arg_cong[OF old, of "subst_names_tm F C"] show
        "open_tm_wrt_tm (subst_names_tm F C b3) (a_Var_f x) = open_tm_wrt_tm (subst_names_tm F C b2) (a_Conv (a_Var_f x) (g_Sym (subst_names_co F C g1)))"
        by (simp add: subst_names_open_tm_tm[OF scoped] protects_namesD(1,2)[OF protected keep])
    qed
    have rel0: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C b1) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))" using An_AbsCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from rho_subst_names[OF old protected keep] show
        "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C b1) (a_Var_f x)))"
        by (simp add: subst_names_open_tm_tm[OF scoped] protects_namesD(1)[OF protected keep])
    qed
    have rel1: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C b3) (a_Var_f x)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))" using An_AbsCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from rho_subst_names[OF old protected keep] show
        "RhoCheck rho x (erase_tm (open_tm_wrt_tm (subst_names_tm F C b3) (a_Var_f x)))"
        by (simp add: subst_names_open_tm_tm[OF scoped] protects_namesD(1)[OF protected keep])
    qed
    have "AnnDefEq H E (g_AbsCong rho (subst_names_co F C g1) (subst_names_co F C g2))
      (a_Abs rho (subst_names_tm F C A1) (subst_names_tm F C b1)) (a_Abs rho (subst_names_tm F C A2) (subst_names_tm F C b3))"
      by (rule AnnDefEq_Intro_AbsCong[where L="L |\<union>| M |\<union>| ctx_dom H |\<union>| D", simplified, OF first body[simplified] transfer[simplified] p3 p4 rel0[simplified] rel1[simplified] p5])
    then show "AnnDefEq H E (subst_names_co F C (g_AbsCong rho g1 g2))
      (subst_names_tm F C (a_Abs rho A1 b1)) (subst_names_tm F C (a_Abs rho A2 b3))" by simp
  qed
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and available: "preserves_available F C G D H E"
    have first: "AnnIso H E (subst_names_co F C g1) (subst_names_constraint F C p) (subst_names_constraint F C q)" using An_CPiCong.IH(1)[rule_format, OF map available] by simp
    have p3: "AnnTyping H (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B1)) a_Star" using An_CPiCong.IH(3)[rule_format, OF map] by simp
    have p4: "AnnTyping H (a_CPi (subst_names_constraint F C q) (subst_names_tm F C B3)) a_Star" using An_CPiCong.IH(4)[rule_format, OF map] by simp
    have p5: "AnnTyping H (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B2)) a_Star" using An_CPiCong.IH(5)[rule_format, OF map] by simp
    have domain: "AnnPropWff H (subst_names_constraint F C p)" using p3 by (auto elim!: AnnTyping_CPiE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow> AnnDefEq ((x,Co (subst_names_constraint F C p)) # H) E (open_co_wrt_co (subst_names_co F C g3) (g_Var_f x))
      (open_tm_wrt_co (subst_names_tm F C B1) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C B2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have ol: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
        and keep: "x |\<notin>| M" and unavailable: "x |\<notin>| D"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Co (subst_names_constraint F C p)) # H)"
        by (rule ann_ctx_extend_co[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Co p) # G) ((x,Co (subst_names_constraint F C p)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Co p"] ctx same by simp
      have avail: "preserves_available F C ((x,Co p) # G) D ((x,Co (subst_names_constraint F C p)) # H) E"
        using extends_preserves_available[OF available unavailable, where s="Co p"] ctx by simp
      from An_CPiCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF ol lift avail]
      show "AnnDefEq ((x,Co (subst_names_constraint F C p)) # H) E (open_co_wrt_co (subst_names_co F C g3) (g_Var_f x))
      (open_tm_wrt_co (subst_names_tm F C B1) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C B2) (g_Var_f x))"
        by (simp add: subst_names_open_co_tm[OF scoped] subst_names_open_co_co[OF scoped] same)
    qed
    have transfer: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      open_tm_wrt_co (subst_names_tm F C B3) (g_Var_f x) = open_tm_wrt_co (subst_names_tm F C B2) (g_Cast (g_Var_f x) (g_Sym (subst_names_co F C g1)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1))"
        using An_CPiCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from arg_cong[OF old, of "subst_names_tm F C"] show
        "open_tm_wrt_co (subst_names_tm F C B3) (g_Var_f x) = open_tm_wrt_co (subst_names_tm F C B2) (g_Cast (g_Var_f x) (g_Sym (subst_names_co F C g1)))"
        by (simp add: subst_names_open_co_tm[OF scoped] protects_namesD(1,2)[OF protected keep])
    qed
    have "AnnDefEq H E (g_CPiCong (subst_names_co F C g1) (subst_names_co F C g3))
      (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B1)) (a_CPi (subst_names_constraint F C q) (subst_names_tm F C B3))"
      by (rule AnnDefEq_Intro_CPiCong[where L="L |\<union>| M |\<union>| ctx_dom H |\<union>| D", simplified, OF first body[simplified] transfer[simplified] p3 p4 p5])
    then show "AnnDefEq H E (subst_names_co F C (g_CPiCong g1 g3))
      (subst_names_tm F C (a_CPi p B1)) (subst_names_tm F C (a_CPi q B3))" by simp
  qed
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and available: "preserves_available F C G D H E"
    have first: "AnnIso H E (subst_names_co F C g1) (subst_names_constraint F C p) (subst_names_constraint F C q)" using An_CAbsCong.IH(1)[rule_format, OF map available] by simp
    have p3: "AnnTyping H (a_CAbs (subst_names_constraint F C p) (subst_names_tm F C a1)) (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B1))" using An_CAbsCong.IH(3)[rule_format, OF map] by simp
    have p4: "AnnTyping H (a_CAbs (subst_names_constraint F C p) (subst_names_tm F C a2)) (subst_names_tm F C B)" using An_CAbsCong.IH(4)[rule_format, OF map] by simp
    have p5: "AnnTyping H (a_CAbs (subst_names_constraint F C q) (subst_names_tm F C a3)) (a_CPi (subst_names_constraint F C q) (subst_names_tm F C B2))" using An_CAbsCong.IH(5)[rule_format, OF map] by simp
    have domain: "AnnPropWff H (subst_names_constraint F C p)" using p3 by (auto elim!: AnnTyping_CAbsE)
    have body: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow> AnnDefEq ((x,Co (subst_names_constraint F C p)) # H) E (open_co_wrt_co (subst_names_co F C g3) (g_Var_f x))
      (open_tm_wrt_co (subst_names_tm F C a1) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C a2) (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have ol: "x |\<notin>| L" and fresh: "x |\<notin>| ctx_dom H"
        and keep: "x |\<notin>| M" and unavailable: "x |\<notin>| D"
        using x by simp_all
      note same = protects_namesD(1,2)[OF protected keep]
      have ctx: "AnnCtx ((x,Co (subst_names_constraint F C p)) # H)"
        by (rule ann_ctx_extend_co[OF preserves_contextD(1)[OF map] domain fresh])
      have lift: "preserves_context F C ((x,Co p) # G) ((x,Co (subst_names_constraint F C p)) # H)"
        using extend_preserves_context[OF map, where x=x and s="Co p"] ctx same by simp
      have avail: "preserves_available F C ((x,Co p) # G) D ((x,Co (subst_names_constraint F C p)) # H) E"
        using extends_preserves_available[OF available unavailable, where s="Co p"] ctx by simp
      from An_CAbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF ol lift avail]
      show "AnnDefEq ((x,Co (subst_names_constraint F C p)) # H) E (open_co_wrt_co (subst_names_co F C g3) (g_Var_f x))
      (open_tm_wrt_co (subst_names_tm F C a1) (g_Var_f x)) (open_tm_wrt_co (subst_names_tm F C a2) (g_Var_f x))"
        by (simp add: subst_names_open_co_tm[OF scoped] subst_names_open_co_co[OF scoped] same)
    qed
    have transfer: "\<forall>x. x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D) \<longrightarrow>
      open_tm_wrt_co (subst_names_tm F C a3) (g_Var_f x) = open_tm_wrt_co (subst_names_tm F C a2) (g_Cast (g_Var_f x) (g_Sym (subst_names_co F C g1)))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| M |\<union>| ctx_dom H |\<union>| D)"
      have old: "open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))"
        using An_CAbsCong.hyps x by auto
      have keep: "x |\<notin>| M" using x by simp
      from arg_cong[OF old, of "subst_names_tm F C"] show
        "open_tm_wrt_co (subst_names_tm F C a3) (g_Var_f x) = open_tm_wrt_co (subst_names_tm F C a2) (g_Cast (g_Var_f x) (g_Sym (subst_names_co F C g1)))"
        by (simp add: subst_names_open_co_tm[OF scoped] protects_namesD(1,2)[OF protected keep])
    qed
    have last: "AnnDefEq H (ctx_dom H) (subst_names_co F C g4) (a_CPi (subst_names_constraint F C p) (subst_names_tm F C B1)) (a_CPi (subst_names_constraint F C q) (subst_names_tm F C B2))"
      using An_CAbsCong.IH(6)[rule_format, OF map preserves_contextD(2)[OF map]] by simp
    have "AnnDefEq H E (g_CAbsCong (subst_names_co F C g1) (subst_names_co F C g3) (subst_names_co F C g4))
      (a_CAbs (subst_names_constraint F C p) (subst_names_tm F C a1)) (a_CAbs (subst_names_constraint F C q) (subst_names_tm F C a3))"
      by (rule AnnDefEq_Intro_CAbsCong[where L="L |\<union>| M |\<union>| ctx_dom H |\<union>| D", simplified, OF first body[simplified] transfer[simplified] p3 p4 p5 last[simplified]])
    then show "AnnDefEq H E (subst_names_co F C (g_CAbsCong g1 g3 g4))
      (subst_names_tm F C (a_CAbs p a1)) (subst_names_tm F C (a_CAbs q a3))" by simp
  qed
next
  case (An_Conv G a A g B)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_Conv.IH(1)[rule_format, OF map, simplified]
    note p2 = An_Conv.IH(2)[rule_format, OF map full, simplified]
    note p3 = An_Conv.IH(3)[rule_format, OF map, simplified]
    show "AnnTyping H (subst_names_tm F C (a_Conv a g)) (subst_names_tm F C B)"
      using subst_rule_Conv[OF p1 p2 p3] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_CApp G a1 a b A1 B g)
  show ?case
  proof (intro allI impI)
    fix H assume map: "preserves_context F C G H"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_CApp.IH(1)[rule_format, OF map, simplified]
    note p2 = An_CApp.IH(2)[rule_format, OF map full, simplified]
    show "AnnTyping H (subst_names_tm F C (a_CApp a1 g)) (subst_names_tm F C (open_tm_wrt_co B g))"
      using subst_rule_CApp[OF p1 p2] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_EraseEq G a A b B g D)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_EraseEq.IH(1)[rule_format, OF map, simplified]
    note p2 = An_EraseEq.IH(2)[rule_format, OF map, simplified]
    note p3 = An_EraseEq.IH(3)[rule_format, OF map full, simplified]
    have er: "erase_tm (subst_names_tm F C a) = erase_tm (subst_names_tm F C b)"
      using An_EraseEq.hyps(3) by (simp add: erase_subst_names_tm)
    show "AnnDefEq H E (subst_names_co F C (g_Refl2 a b g)) (subst_names_tm F C a) (subst_names_tm F C b)"
      using subst_rule_EraseEq[OF p1 p2 er p3] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_Sym G b B a A g1 D g)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_Sym.IH(1)[rule_format, OF map, simplified]
    note p2 = An_Sym.IH(2)[rule_format, OF map, simplified]
    note p3 = An_Sym.IH(3)[rule_format, OF map full, simplified]
    note p4 = An_Sym.IH(4)[rule_format, OF map avail, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_Sym g)) (subst_names_tm F C a) (subst_names_tm F C b)"
      using subst_rule_Sym[OF p1 p2 p3 p4] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_Trans G D g1 a a1 g2 b A A1 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_Trans.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_Trans.IH(2)[rule_format, OF map avail, simplified]
    note p3 = An_Trans.IH(3)[rule_format, OF map, simplified]
    note p4 = An_Trans.IH(4)[rule_format, OF map, simplified]
    note p5 = An_Trans.IH(5)[rule_format, OF map full, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_Trans g1 g2)) (subst_names_tm F C a) (subst_names_tm F C b)"
      using subst_rule_Trans[OF p1 p2 p3 p4 p5] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_Beta G a1 B0 a2 B1 D)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note p1 = An_Beta.IH(1)[rule_format, OF map, simplified]
    note p2 = An_Beta.IH(2)[rule_format, OF map, simplified]
    have er: "erase_tm (subst_names_tm F C B0) = erase_tm (subst_names_tm F C B1)"
      using An_Beta.hyps(3) by (simp add: erase_subst_names_tm)
    note step = beta_subst_erasure[OF An_Beta.hyps(4) scoped]
    show "AnnDefEq H E (subst_names_co F C (g_Beta a1 a2)) (subst_names_tm F C a1) (subst_names_tm F C a2)"
      using subst_rule_Beta[OF p1 p2 er step] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_AppCong G D g1 a1 b1 g2 a2 b2 rho A B g3)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_AppCong.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_AppCong.IH(2)[rule_format, OF map avail, simplified]
    note p3 = An_AppCong.IH(3)[rule_format, OF map, simplified]
    note p4 = An_AppCong.IH(4)[rule_format, OF map, simplified]
    note p5 = An_AppCong.IH(5)[rule_format, OF map full, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_AppCong g1 rho g2)) (subst_names_tm F C (a_App a1 rho a2)) (subst_names_tm F C (a_App b1 rho b2))"
      using subst_rule_AppCong[OF p1 p2 p3 p4 p5] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note p1 = An_PiSnd.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_PiSnd.IH(2)[rule_format, OF map avail, simplified]
    note p3 = An_PiSnd.IH(3)[rule_format, OF map, simplified]
    note p4 = An_PiSnd.IH(4)[rule_format, OF map, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_PiSnd g1 g2)) (subst_names_tm F C (open_tm_wrt_tm B1 a1)) (subst_names_tm F C (open_tm_wrt_tm B2 a2))"
      using subst_rule_PiSnd[OF p1 p2 p3 p4] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_CAppCong G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B g4)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_CAppCong.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_CAppCong.IH(2)[rule_format, OF map full, simplified]
    note p3 = An_CAppCong.IH(3)[rule_format, OF map full, simplified]
    note p4 = An_CAppCong.IH(4)[rule_format, OF map, simplified]
    note p5 = An_CAppCong.IH(5)[rule_format, OF map, simplified]
    note p6 = An_CAppCong.IH(6)[rule_format, OF map full, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_CAppCong g1 g2 g3)) (subst_names_tm F C (a_CApp a1 g2)) (subst_names_tm F C (a_CApp b1 g3))"
      using subst_rule_CAppCong[OF p1 p2 p3 p4 p5 p6] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note full = preserves_contextD(2)[OF map]
    note p1 = An_CPiSnd.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_CPiSnd.IH(2)[rule_format, OF map full, simplified]
    note p3 = An_CPiSnd.IH(3)[rule_format, OF map full, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_CPiSnd g1 g2 g3)) (subst_names_tm F C (open_tm_wrt_co B1 g2)) (subst_names_tm F C (open_tm_wrt_co B2 g3))"
      using subst_rule_CPiSnd[OF p1 p2 p3] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  show ?case
  proof (intro allI impI)
    fix H E assume map: "preserves_context F C G H" and avail: "preserves_available F C G D H E"
    note p1 = An_Cast.IH(1)[rule_format, OF map avail, simplified]
    note p2 = An_Cast.IH(2)[rule_format, OF map avail, simplified]
    show "AnnDefEq H E (subst_names_co F C (g_Cast g1 g2)) (subst_names_tm F C b) (subst_names_tm F C b')"
      using subst_rule_Cast[OF p1 p2] by (simp add: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped])
  qed
qed (auto simp: subst_names_open_tm_tm[OF scoped] subst_names_open_co_tm[OF scoped] erase_subst_names_tm an_toplevel_def
  intro: An_Star An_Var An_Wff An_App An_Conv An_CApp AnnTyping_Fix An_PropCong An_CPiFst An_IsoSym An_IsoConv
    An_Assn An_Refl An_EraseEq An_Sym An_Trans An_Beta An_AppCong An_PiFst An_PiSnd An_CAppCong An_CPiSnd An_Cast An_IsoSnd
    preserves_contextD(1,3) preserves_availableD beta_subst_names scoped_replacements_erased[OF scoped]
  dest: preserves_contextD(2))

lemma binding_sort_subst_unchanged:
  assumes ctx: "AnnCtx G" and bind: "(x,s) \<in> set G"
    and fixed: "\<And>y. y |\<in>| ctx_dom G \<Longrightarrow> F y = a_Var_f y"
               "\<And>y. y |\<in>| ctx_dom G \<Longrightarrow> C y = g_Var_f y"
  shows "subst_names_sort F C s = s"
proof -
  have s: "sort_names p s |\<subseteq>| ctx_dom G" for p
    by (rule fsubset_trans[OF ann_ctx_support[OF ctx, where p=p, rule_format, OF bind] name_domain_subset])
  show ?thesis
  proof (cases s)
    case (Tm a)
    have dom: "free_names_tm True a |\<subseteq>| ctx_dom G" "free_names_tm False a |\<subseteq>| ctx_dom G"
      using s[of True] s[of False] unfolding Tm by simp_all
    have "subst_names_tm F C a = a"
      by (rule subst_names_same_tm[OF fixed(1)[OF fsubsetD[OF dom(1)]] fixed(2)[OF fsubsetD[OF dom(2)]]])
    thus ?thesis unfolding Tm by simp
  next
    case (Co a)
    have dom: "free_names_constraint True a |\<subseteq>| ctx_dom G" "free_names_constraint False a |\<subseteq>| ctx_dom G"
      using s[of True] s[of False] unfolding Co by simp_all
    have "subst_names_constraint F C a = a"
      by (rule subst_names_same_constraint[OF fixed(1)[OF fsubsetD[OF dom(1)]] fixed(2)[OF fsubsetD[OF dom(2)]]])
    thus ?thesis unfolding Co by simp
  qed
qed

lemma preserve_context_replace_tm:
  assumes G: "AnnCtx G" and H: "AnnCtx H" and sub: "set G \<subseteq> set H"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_tm_names A" and u: "AnnTyping H u A"
  defines "F \<equiv> (\<lambda>y. if y = x then u else a_Var_f y)"
  shows "preserves_context F g_Var_f ((x,Tm A) # G) H"
proof -
  have unchanged: "subst_names_sort F g_Var_f s = s" if b: "(c,s) \<in> set G" for c s
    by (rule binding_sort_subst_unchanged[OF G b]) (use x in \<open>auto simp: F_def\<close>)
  have A: "subst_names_tm F g_Var_f A = A"
    by (rule subst_names_same_tm) (use x in \<open>auto simp: F_def\<close>)
  have av: "preserves_available F g_Var_f ((x,Tm A) # G) (ctx_dom ((x,Tm A) # G)) H (ctx_dom H)"
    unfolding preserves_available_def
  proof (intro allI impI)
    fix c a b T assume bind: "(c,Co (Eq a b T)) \<in> set ((x,Tm A) # G)"
    have b: "(c,Co (Eq a b T)) \<in> set G" using bind by simp
    have mem: "(c,Co (Eq a b T)) \<in> set H" using b sub by blast
    show "AnnDefEq H (ctx_dom H) (g_Var_f c) (subst_names_tm F g_Var_f a) (subst_names_tm F g_Var_f b)"
      using An_Assn[OF H mem domain_of_binding[OF mem]] unchanged[OF b] by simp
  qed
  have t: "AnnTyping H (F c) (subst_names_tm F g_Var_f T)" if b: "(c,Tm T) \<in> set ((x,Tm A) # G)" for c T
  proof (cases "c = x")
    case True
    have "T = A" using True b x domain_of_binding[where x=x and G=G] by auto
    thus ?thesis using True A u by (simp add: F_def)
  next
    case False
    have b: "(c,Tm T) \<in> set G" using False b by auto
    have mem: "(c,Tm T) \<in> set H" using b sub by blast
    show ?thesis using An_Var[OF H mem] unchanged[OF b] False by (simp add: F_def)
  qed
  show ?thesis using H t av unfolding preserves_context_def by blast
qed

lemma preserve_context_replace_co:
  assumes G: "AnnCtx G" and H: "AnnCtx H" and sub: "set G \<subseteq> set H"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_constraint_names (Eq a b A)"
    and h: "AnnDefEq H (ctx_dom H) g a b"
  defines "C \<equiv> (\<lambda>y. if y = x then g else g_Var_f y)"
  shows "preserves_context a_Var_f C ((x,Co (Eq a b A)) # G) H"
proof -
  have unchanged: "subst_names_sort a_Var_f C s = s" if b: "(c,s) \<in> set G" for c s
    by (rule binding_sort_subst_unchanged[OF G b]) (use x in \<open>auto simp: C_def\<close>)
  have p: "subst_names_constraint a_Var_f C (Eq a b A) = Eq a b A"
    by (rule subst_names_same_constraint) (use x in \<open>auto simp: C_def\<close>)
  have av: "preserves_available a_Var_f C ((x,Co (Eq a b A)) # G)
      (ctx_dom ((x,Co (Eq a b A)) # G)) H (ctx_dom H)"
    unfolding preserves_available_def
  proof (intro allI impI)
    fix c u v T assume b: "(c,Co (Eq u v T)) \<in> set ((x,Co (Eq a b A)) # G)"
    show "AnnDefEq H (ctx_dom H) (C c) (subst_names_tm a_Var_f C u) (subst_names_tm a_Var_f C v)"
    proof (cases "c = x")
      case True
      have "u = a" "v = b" using True b x domain_of_binding[where x=x and G=G] by auto
      thus ?thesis using True h p by (simp add: C_def)
    next
      case False
      have z: "(c,Co (Eq u v T)) \<in> set G" using b False by auto
      have mem: "(c,Co (Eq u v T)) \<in> set H" using z sub by blast
      show ?thesis using An_Assn[OF H mem domain_of_binding[OF mem]] unchanged[OF z] False by (simp add: C_def)
    qed
  qed
  have t: "AnnTyping H (a_Var_f c) (subst_names_tm a_Var_f C T)" if b: "(c,Tm T) \<in> set ((x,Co (Eq a b A)) # G)" for c T
  proof -
    have z: "(c,Tm T) \<in> set G" using b by simp
    have mem: "(c,Tm T) \<in> set H" using z sub by blast
    show ?thesis using An_Var[OF H mem] unchanged[OF z] by simp
  qed
  show ?thesis using H t av unfolding preserves_context_def by blast
qed

lemma subst_tm_once_scoped:
  assumes "scoped_tm 0 0 u"
  shows "scoped_replacements (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f"
  using assms by (auto simp: scoped_replacements_def)

lemma subst_co_once_scoped:
  assumes "scoped_co 0 0 g"
  shows "scoped_replacements a_Var_f (\<lambda>y. if y = x then g else g_Var_f y)"
  using assms by (auto simp: scoped_replacements_def)

lemma subst_tm_once_protects:
  "protects_names (finsert x (fv_tm_tm_tm (erase_tm u))) (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f"
  by (auto simp: protects_names_def)

lemma subst_co_once_protects:
  "protects_names {|x|} a_Var_f (\<lambda>y. if y = x then g else g_Var_f y)"
  by (auto simp: protects_names_def)

lemma subst_replace_open_tm:
  assumes f: "x |\<notin>| all_tm_names a" and "scoped_tm 0 0 u"
  shows "subst_names_tm (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f (open_tm_wrt_tm a (a_Var_f x)) =
    open_tm_wrt_tm a u"
proof -
  have id: "subst_names_tm (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f a = a"
    by (rule subst_names_same_tm) (use f in auto)
  show ?thesis by (simp add: subst_names_open_tm_tm[OF subst_tm_once_scoped[OF assms(2)]] id)
qed

lemma subst_replace_open_co:
  assumes f: "x |\<notin>| all_tm_names a" and "scoped_co 0 0 g"
  shows "subst_names_tm a_Var_f (\<lambda>y. if y = x then g else g_Var_f y) (open_tm_wrt_co a (g_Var_f x)) =
    open_tm_wrt_co a g"
proof -
  have id: "subst_names_tm a_Var_f (\<lambda>y. if y = x then g else g_Var_f y) a = a"
    by (rule subst_names_same_tm) (use f in auto)
  show ?thesis by (simp add: subst_names_open_co_tm[OF subst_co_once_scoped[OF assms(2)]] id)
qed

lemma ann_typing_replace_tm:
  assumes G: "AnnCtx G" and H: "AnnCtx H" and sub: "set G \<subseteq> set H"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_tm_names A"
      "x |\<notin>| all_tm_names a" "x |\<notin>| all_tm_names B"
    and u: "AnnTyping H u A"
    and body: "AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))"
  shows "AnnTyping H (open_tm_wrt_tm a u) (open_tm_wrt_tm B u)"
proof -
  have su: "scoped_tm 0 0 u" by (rule ann_typing_scoped[OF u, THEN conjunct1])
  have map: "preserves_context (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f ((x,Tm A) # G) H"
    by (rule preserve_context_replace_tm[OF G H sub x(1,2) u])
  show ?thesis using ann_subst_typing[OF subst_tm_once_scoped[OF su] subst_tm_once_protects body, rule_format, OF map]
    by (simp only: subst_replace_open_tm[OF x(3) su] subst_replace_open_tm[OF x(4) su])
qed

lemma ann_typing_replace_co:
  assumes G: "AnnCtx G" and H: "AnnCtx H" and sub: "set G \<subseteq> set H"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_constraint_names (Eq l r A)"
      "x |\<notin>| all_tm_names a" "x |\<notin>| all_tm_names B"
    and g: "AnnDefEq H (ctx_dom H) g l r"
    and body: "AnnTyping ((x,Co (Eq l r A)) # G) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x))"
  shows "AnnTyping H (open_tm_wrt_co a g) (open_tm_wrt_co B g)"
proof -
  have sc: "scoped_co 0 0 g" by (rule ann_eq_scoped[OF g, THEN conjunct1])
  have map: "preserves_context a_Var_f (\<lambda>y. if y = x then g else g_Var_f y) ((x,Co (Eq l r A)) # G) H"
    by (rule preserve_context_replace_co[OF G H sub x(1,2) g])
  show ?thesis using ann_subst_typing[OF subst_co_once_scoped[OF sc] subst_co_once_protects body, rule_format, OF map]
    by (simp only: subst_replace_open_co[OF x(3) sc] subst_replace_open_co[OF x(4) sc])
qed

lemma ann_pi_instantiate_type:
  assumes pi: "AnnTyping G (a_Pi r A B) a_Star" and u: "AnnTyping G u A"
  shows "AnnTyping G (open_tm_wrt_tm B u) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using pi by (auto elim!: AnnTyping_PiE)
  obtain x where x: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| all_tm_names A |\<union>| all_tm_names B)"
    using fresh_name_exists[of "L |\<union>| ctx_dom G |\<union>| all_tm_names A |\<union>| all_tm_names B"] by blast
  have p: "AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm a_Star (a_Var_f x))"
    using x body by auto
  note ctx = ann_typing_context[OF u]
  show ?thesis using ann_typing_replace_tm[OF ctx ctx subset_refl _ _ _ _ u p] x by simp
qed

lemma ann_cpi_instantiate_type:
  assumes pi: "AnnTyping G (a_CPi (Eq l r A) B) a_Star" and g: "AnnDefEq G (ctx_dom G) g l r"
  shows "AnnTyping G (open_tm_wrt_co B g) a_Star"
proof -
  obtain L where body: "\<forall>x. x |\<notin>| L \<longrightarrow>
    AnnTyping ((x,Co (Eq l r A)) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using pi by (auto elim!: AnnTyping_CPiE)
  obtain x where x: "x |\<notin>| (L |\<union>| ctx_dom G |\<union>| all_constraint_names (Eq l r A) |\<union>| all_tm_names B)"
    using fresh_name_exists[of "L |\<union>| ctx_dom G |\<union>| all_constraint_names (Eq l r A) |\<union>| all_tm_names B"] by blast
  have p: "AnnTyping ((x,Co (Eq l r A)) # G) (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))"
    using x body by auto
  note ctx = ann_equality_context[OF g]
  show ?thesis using ann_typing_replace_co[OF ctx ctx subset_refl _ _ _ _ g p] x by simp
qed

lemma ann_typing_kind:
  "AnnPropWff G p \<Longrightarrow> True"
  and ann_typing_regular: "AnnTyping G a A \<Longrightarrow> AnnTyping G A a_Star"
  and "AnnIso G D g p q \<Longrightarrow> True"
  and "AnnDefEq G D g a b \<Longrightarrow> True"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Abs G A L a B rho)
  have opened: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ((x,Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) a_Star"
    using An_Abs.IH(2) by auto
  show ?case using core_pi_intro[OF opened An_Abs.hyps(1)] .
next
  case (An_CAbs G p L a B)
  have opened: "\<forall>x. x |\<notin>| L \<longrightarrow> AnnTyping ((x,Co p) # G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
    using An_CAbs.IH(2) by auto
  show ?case using core_cpi_intro[OF An_CAbs.hyps(1) opened] .
next
  case (An_Fam G F a A)
  have sub: "set ([] :: f_ctx) \<subseteq> set G" by simp
  show ?case by (rule ann_typing_weaken[OF An_Fam.hyps(3), rule_format, OF sub An_Fam.hyps(1)])
qed (auto intro: An_Star context_tm_kind ann_pi_instantiate_type ann_cpi_instantiate_type
    ann_judgment_context ann_typing_context simp: fset_of_list_map)

lemma ann_context_constraint:
  assumes "AnnCtx G" "(x, Co p) \<in> set G"
  shows "AnnPropWff G p"
proof -
  obtain H where sub: "set H \<subseteq> set G" and h: "AnnPropWff H p"
    using context_co_annotation[OF assms] by blast
  show ?thesis by (rule ann_prop_weaken[OF h, rule_format, OF sub assms(1)])
qed

lemma ann_term_transport_at:
  assumes G: "AnnCtx G" and avail: "D |\<subseteq>| ctx_dom G" and eq: "AnnDefEq G D g A B"
    and A: "AnnTyping G A a_Star" and B: "AnnTyping G B a_Star"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_tm_names A" "x |\<notin>| all_tm_names t"
    and body: "AnnTyping ((x,Tm A)#G) (open_tm_wrt_tm t (a_Var_f x)) T"
  defines "H \<equiv> (x,Tm B)#G" and "u \<equiv> a_Conv (a_Var_f x) (g_Sym g)"
  shows "AnnTyping H (open_tm_wrt_tm t u)
    (subst_names_tm (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f T)"
proof -
  have H: "AnnCtx H" unfolding H_def by (rule ann_ctx_extend_tm[OF G B x(1)])
  have sub: "set G \<subseteq> set H" unfolding H_def by auto
  have E: "D |\<subseteq>| ctx_dom H" by (rule fsubset_trans[OF avail ctx_dom_mono[OF sub]])
  have kA: "AnnTyping H A a_Star" by (rule ann_typing_weaken[OF A, rule_format, OF sub H])
  have kB: "AnnTyping H B a_Star" by (rule ann_typing_weaken[OF B, rule_format, OF sub H])
  have e: "AnnDefEq H (ctx_dom H) g A B" by (rule ann_equality_weaken[OF eq, rule_format, OF sub H E])
  have v: "AnnTyping H (a_Var_f x) B" by (rule An_Var[OF H]) (simp add: H_def)
  have t: "AnnTyping H u A" unfolding u_def
    by (rule An_Conv[OF v An_Sym[OF kA kB An_Refl[OF An_Star[OF H]] e] kA])
  have sc: "scoped_tm 0 0 u" by (rule ann_typing_scoped[OF t, THEN conjunct1])
  have map: "preserves_context (\<lambda>y. if y = x then u else a_Var_f y) g_Var_f ((x,Tm A)#G) H"
    by (rule preserve_context_replace_tm[OF G H sub x(1,2) t])
  from ann_subst_typing[OF subst_tm_once_scoped[OF sc] subst_tm_once_protects body, rule_format, OF map]
  show ?thesis by (simp only: subst_replace_open_tm[OF x(3) sc])
qed

lemma ann_co_transport_at:
  assumes G: "AnnCtx G" and avail: "D |\<subseteq>| ctx_dom G"
    and iso: "AnnIso G D g (Eq a b A) q" and q: "AnnPropWff G q"
    and x: "x |\<notin>| ctx_dom G" "x |\<notin>| all_constraint_names (Eq a b A)" "x |\<notin>| all_tm_names t"
    and body: "AnnTyping ((x,Co (Eq a b A))#G) (open_tm_wrt_co t (g_Var_f x)) T"
  defines "H \<equiv> (x,Co q)#G" and "u \<equiv> g_Cast (g_Var_f x) (g_Sym g)"
  shows "AnnTyping H (open_tm_wrt_co t u)
    (subst_names_tm a_Var_f (\<lambda>y. if y = x then u else g_Var_f y) T)"
proof -
  obtain l r U where ps: "q = Eq l r U" by (cases q) simp
  have H: "AnnCtx H" unfolding H_def by (rule ann_ctx_extend_co[OF G q x(1)])
  have sub: "set G \<subseteq> set H" unfolding H_def by auto
  have E: "D |\<subseteq>| ctx_dom H" by (rule fsubset_trans[OF avail ctx_dom_mono[OF sub]])
  have i: "AnnIso H (ctx_dom H) g (Eq a b A) q" by (rule ann_iso_weaken[OF iso, rule_format, OF sub H E])
  have bind: "(x,Co (Eq l r U)) \<in> set H" by (simp add: H_def ps)
  have v: "AnnDefEq H (ctx_dom H) (g_Var_f x) l r" by (rule An_Assn[OF H bind domain_of_binding[OF bind]])
  have t: "AnnDefEq H (ctx_dom H) u a b" unfolding u_def
    by (rule An_Cast[OF v An_IsoSym[OF i[unfolded ps]]])
  have sc: "scoped_co 0 0 u" by (rule ann_eq_scoped[OF t, THEN conjunct1])
  have map: "preserves_context a_Var_f (\<lambda>y. if y = x then u else g_Var_f y) ((x,Co (Eq a b A))#G) H"
    by (rule preserve_context_replace_co[OF G H sub x(1,2) t])
  from ann_subst_typing[OF subst_co_once_scoped[OF sc] subst_co_once_protects body, rule_format, OF map]
  show ?thesis by (simp only: subst_replace_open_co[OF x(3) sc])
qed

lemma ann_endpoints_typed:
  "AnnPropWff G p \<Longrightarrow> True"
  and "AnnTyping G a A \<Longrightarrow> True"
  and ann_iso_wff:
    "AnnIso G D g p q \<Longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow> AnnPropWff G p \<and> AnnPropWff G q"
  and ann_eq_endpoints:
    "AnnDefEq G D g a b \<Longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow> (\<exists>A B. AnnTyping G a A \<and> AnnTyping G b B)"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro impI)
    assume av: "D |\<subseteq>| ctx_dom G"
    let ?N = "L |\<union>| binder_names G A1 b1 |\<union>| binder_names G A1 b2 |\<union>| binder_names G A2 b3"
    obtain x where x: "x |\<notin>| ?N" using fresh_name_exists[of ?N] by blast
    have ctx: "AnnCtx G" by (rule ann_typing_context[OF An_AbsCong.hyps(3)])
    have old: "x |\<notin>| L" using x by simp
    have sub: "D |\<subseteq>| ctx_dom ((x,Tm A1)#G)"
      by (rule fsubset_trans[OF av ctx_dom_mono]) auto
    obtain T U where T: "AnnTyping ((x,Tm A1)#G) (open_tm_wrt_tm b1 (a_Var_f x)) T"
      and U: "AnnTyping ((x,Tm A1)#G) (open_tm_wrt_tm b2 (a_Var_f x)) U"
      using An_AbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old sub] by blast
    have r1: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
      and r3: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
      using An_AbsCong.hyps old by auto
    have pA: "AnnTyping G A1 a_Star" and pB: "AnnTyping G A2 a_Star"
      using An_AbsCong.hyps by auto
    have fresh: "x |\<notin>| binder_names G A1 b1" "x |\<notin>| binder_names G A2 b3" using x by simp_all
    have "AnnTyping G (a_Abs rho A1 b1) (a_Pi rho A1 (close_tm_name 0 x T))"
      by (rule ann_Abs_at_name[OF ctx fresh(1) pA T r1])
    moreover have re: "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))"
      using An_AbsCong.hyps old by auto
    have "AnnTyping ((x,Tm A2)#G) (open_tm_wrt_tm b3 (a_Var_f x))
      (subst_names_tm (\<lambda>y. if y = x then a_Conv (a_Var_f x) (g_Sym g1) else a_Var_f y) g_Var_f U)"
      unfolding re
      by (rule ann_term_transport_at[OF ctx av An_AbsCong.hyps(1) pA pB _ _ _ U])
         (use x in \<open>simp_all add: binder_names_def\<close>)
    from ann_Abs_at_name[OF ctx fresh(2) pB this r3] calculation show
      "\<exists>A B. AnnTyping G (a_Abs rho A1 b1) A \<and> AnnTyping G (a_Abs rho A2 b3) B" by blast
  qed
next
  case (An_PiSnd G D g1 rho A1 B1 A2 B2 g2 a1 a2)
  show ?case
  proof
    assume av: "D |\<subseteq>| ctx_dom G"
    obtain X Y where p: "AnnTyping G (a_Pi rho A1 B1) X" "AnnTyping G (a_Pi rho A2 B2) Y"
      using An_PiSnd.IH(1)[rule_format, OF av] by blast
    have "X = a_Star" "Y = a_Star" using p by (blast elim: AnnTyping_PiE)+
    then have pi: "AnnTyping G (a_Pi rho A1 B1) a_Star" "AnnTyping G (a_Pi rho A2 B2) a_Star"
      using p by simp_all
    show "\<exists>A B. AnnTyping G (open_tm_wrt_tm B1 a1) A \<and> AnnTyping G (open_tm_wrt_tm B2 a2) B"
      using ann_pi_instantiate_type[OF pi(1) An_PiSnd.hyps(3)] ann_pi_instantiate_type[OF pi(2) An_PiSnd.hyps(4)] by blast
  qed
next
  case (An_CPiSnd G D g1 a a' A B1 b b' B B2 g2 g3)
  show ?case
  proof
    assume av: "D |\<subseteq>| ctx_dom G"
    obtain X Y where p: "AnnTyping G (a_CPi (Eq a a' A) B1) X" "AnnTyping G (a_CPi (Eq b b' B) B2) Y"
      using An_CPiSnd.IH(1)[rule_format, OF av] by blast
    have "X = a_Star" "Y = a_Star" using p by (blast elim: AnnTyping_CPiE)+
    then have pi: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star" "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star"
      using p by simp_all
    show "\<exists>A B. AnnTyping G (open_tm_wrt_co B1 g2) A \<and> AnnTyping G (open_tm_wrt_co B2 g3) B"
      using ann_cpi_instantiate_type[OF pi(1) An_CPiSnd.hyps(2)] ann_cpi_instantiate_type[OF pi(2) An_CPiSnd.hyps(3)] by blast
  qed
next
  case (An_Assn G c a b A D)
  from ann_context_constraint[OF An_Assn.hyps(1,2)] show ?case by (blast elim: AnnPropWff.cases)
next
  case (An_IsoSnd G D g a a' A b b' B)
  then show ?case by (blast elim: AnnPropWff.cases intro: ann_typing_regular)
next
  case An_PiFst
  then show ?case by (blast elim: AnnTyping_PiE)
next
  case An_CPiFst
  then show ?case by (blast elim: AnnTyping_CPiE)
qed (blast elim: AnnPropWff.cases)+

lemma candidate_type_on_typed:
  assumes ex: "\<exists>T. AnnTyping G a T"
  shows "(candidate_type G a = Some T) = AnnTyping G a T"
  using ex candidate_contains_typing by (metis option.inject)

lemma erase_open_tm_tm:
  "erase_tm (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm t)"
and erase_open_tm_brs:
  "erase_brs (open_brs_wrt_tm_rec k u bs) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs bs)"
and erase_open_tm_constraint:
  "erase_constraint (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint p)"
  by (induction t and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct) (auto split: if_splits)

lemma erase_open_co_tm:
  "erase_tm (open_tm_wrt_co_rec k u t) = erase_tm t"
and erase_open_co_brs:
  "erase_brs (open_brs_wrt_co_rec k u bs) = erase_brs bs"
and erase_open_co_constraint:
  "erase_constraint (open_constraint_wrt_co_rec k u p) = erase_constraint p"
  by (induction t and bs and p arbitrary: k and k and k rule: erase_tm_erase_brs_erase_constraint.induct) auto

lemma ann_equality_open_tm_swap:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and de: "AnnDefEq ((y,Tm A) # G) D
      (open_co_wrt_tm h (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y))"
  shows "AnnDefEq ((x,Tm A) # G) D
    (open_co_wrt_tm h (a_Var_f x)) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x))"
proof -
  let ?f = "swap_name y x"
  have avail: "?f |`| D = D" by (rule ann_domain_swap_fresh) (use y fresh in simp_all)
  have "rename_tm_names ?f A = A" "rename_tm_names ?f a = a" "rename_tm_names ?f b = b"
    "rename_co_names ?f h = h" "rename_f_ctx ?f G = G"
    using y fresh by (auto intro: rename_tm_fresh ann_co_swap_fresh ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using avail ann_equality_rename[OF swap_name_bij[of y x] de]
    by (simp add: rename_open swap_name_def)
qed


lemma ann_equality_open_co_swap:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names p |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names p |\<union>| all_co_names h |\<union>| all_tm_names a |\<union>| all_tm_names b)"
    and de: "AnnDefEq ((y,Co p) # G) D
      (open_co_wrt_co h (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y))"
  shows "AnnDefEq ((x,Co p) # G) D
    (open_co_wrt_co h (g_Var_f x)) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x))"
proof -
  let ?f = "swap_name y x"
  have avail: "?f |`| D = D" by (rule ann_domain_swap_fresh) (use y fresh in simp_all)
  have "rename_constraint_names ?f p = p" "rename_tm_names ?f a = a" "rename_tm_names ?f b = b"
    "rename_co_names ?f h = h" "rename_f_ctx ?f G = G"
    using y fresh by (auto intro: rename_constraint_fresh rename_tm_fresh ann_co_swap_fresh
      ann_ctx_swap_fresh[OF ctx])
  thus ?thesis using avail ann_equality_rename[OF swap_name_bij[of y x] de]
    by (simp add: rename_open_co_tm rename_open_co_co swap_name_def)
qed

definition covers_coercions :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> nat fset \<Rightarrow> bool" where
  "covers_coercions G D E =
    (\<forall>x p. (x,Co p) \<in> set G \<longrightarrow> x |\<in>| D \<longrightarrow> x |\<in>| E)"

lemma covers_coercions_add:
  "covers_coercions G D E \<Longrightarrow> x |\<notin>| D \<Longrightarrow> covers_coercions ((x,s)#G) D E"
  by (auto simp: covers_coercions_def)

lemma available_change:
  "AnnPropWff G p \<Longrightarrow> True"
  and "AnnTyping G a A \<Longrightarrow> True"
  and ann_iso_available:
    "AnnIso G D g p q \<Longrightarrow> \<forall>E. covers_coercions G D E \<longrightarrow> AnnIso G E g p q"
  and ann_eq_available:
    "AnnDefEq G D g a b \<Longrightarrow> \<forall>E. covers_coercions G D E \<longrightarrow> AnnDefEq G E g a b"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_PiCong G D g1 A1 A2 L g2 B1 B2 B3 rho)
  show ?case
  proof (intro allI impI)
    fix E assume e: "covers_coercions G D E"
    have first: "AnnDefEq G E g1 A1 A2" using An_PiCong.IH(1)[rule_format, OF e] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> AnnDefEq ((x,Tm A1)#G) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| D)"
      have old: "x |\<notin>| L" using x by simp
      have ext: "covers_coercions ((x,Tm A1)#G) D E"
        by (rule covers_coercions_add[OF e]) (use x in simp)
      show "AnnDefEq ((x,Tm A1)#G) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
        using An_PiCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old ext] .
    qed
    have p0: "AnnTyping G (a_Pi rho A1 B1) a_Star" using An_PiCong.hyps by simp
    have p1: "AnnTyping G (a_Pi rho A1 B2) a_Star" using An_PiCong.hyps by simp
    have p2: "AnnTyping G (a_Pi rho A2 B3) a_Star" using An_PiCong.hyps by simp
    show "AnnDefEq G E (g_PiCong rho g1 g2) (a_Pi rho A1 B1) (a_Pi rho A2 B3)"
      by (rule AnnDefEq_Intro_PiCong[where L="L |\<union>| D", simplified, OF first body[simplified] _ p0 p1 p2]) (use An_PiCong.hyps in auto)+
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof (intro allI impI)
    fix E assume e: "covers_coercions G D E"
    have first: "AnnDefEq G E g1 A1 A2" using An_AbsCong.IH(1)[rule_format, OF e] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> AnnDefEq ((x,Tm A1)#G) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| D)"
      have old: "x |\<notin>| L" using x by simp
      have ext: "covers_coercions ((x,Tm A1)#G) D E"
        by (rule covers_coercions_add[OF e]) (use x in simp)
      show "AnnDefEq ((x,Tm A1)#G) E
      (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
        using An_AbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old ext] .
    qed
    have p0: "AnnTyping G A1 a_Star" using An_AbsCong.hyps by simp
    have p1: "AnnTyping G A2 a_Star" using An_AbsCong.hyps by simp
    have p2: "AnnTyping G (a_Abs rho A1 b2) B" using An_AbsCong.hyps by simp
    show "AnnDefEq G E (g_AbsCong rho g1 g2) (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      by (rule AnnDefEq_Intro_AbsCong[where L="L |\<union>| D", simplified, OF first body[simplified] _ p0 p1 _ _ p2]) (use An_AbsCong.hyps in auto)+
  qed
next
  case (An_CPiCong G D g1 p q L g3 B1 B2 B3)
  show ?case
  proof (intro allI impI)
    fix E assume e: "covers_coercions G D E"
    have first: "AnnIso G E g1 p q" using An_CPiCong.IH(1)[rule_format, OF e] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> AnnDefEq ((x,Co p)#G) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| D)"
      have old: "x |\<notin>| L" using x by simp
      have ext: "covers_coercions ((x,Co p)#G) D E"
        by (rule covers_coercions_add[OF e]) (use x in simp)
      show "AnnDefEq ((x,Co p)#G) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
        using An_CPiCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old ext] .
    qed
    have p0: "AnnTyping G (a_CPi p B1) a_Star" using An_CPiCong.hyps by simp
    have p1: "AnnTyping G (a_CPi q B3) a_Star" using An_CPiCong.hyps by simp
    have p2: "AnnTyping G (a_CPi p B2) a_Star" using An_CPiCong.hyps by simp
    show "AnnDefEq G E (g_CPiCong g1 g3) (a_CPi p B1) (a_CPi q B3)"
      by (rule AnnDefEq_Intro_CPiCong[where L="L |\<union>| D", simplified, OF first body[simplified] _ p0 p1 p2]) (use An_CPiCong.hyps in auto)+
  qed
next
  case (An_CAbsCong G D g1 p q L g3 a1 a2 a3 B1 B B2 g4)
  show ?case
  proof (intro allI impI)
    fix E assume e: "covers_coercions G D E"
    have first: "AnnIso G E g1 p q" using An_CAbsCong.IH(1)[rule_format, OF e] .
    have body: "\<forall>x. x |\<notin>| (L |\<union>| D) \<longrightarrow> AnnDefEq ((x,Co p)#G) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
    proof (intro allI impI)
      fix x assume x: "x |\<notin>| (L |\<union>| D)"
      have old: "x |\<notin>| L" using x by simp
      have ext: "covers_coercions ((x,Co p)#G) D E"
        by (rule covers_coercions_add[OF e]) (use x in simp)
      show "AnnDefEq ((x,Co p)#G) E
      (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))"
        using An_CAbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old ext] .
    qed
    have p0: "AnnTyping G (a_CAbs p a1) (a_CPi p B1)" using An_CAbsCong.hyps by simp
    have p1: "AnnTyping G (a_CAbs p a2) B" using An_CAbsCong.hyps by simp
    have p2: "AnnTyping G (a_CAbs q a3) (a_CPi q B2)" using An_CAbsCong.hyps by simp
    have p3: "AnnDefEq G (ctx_dom G) g4 (a_CPi p B1) (a_CPi q B2)" using An_CAbsCong.hyps by simp
    show "AnnDefEq G E (g_CAbsCong g1 g3 g4) (a_CAbs p a1) (a_CAbs q a3)"
      by (rule AnnDefEq_Intro_CAbsCong[where L="L |\<union>| D", simplified, OF first body[simplified] _ p0 p1 p2 p3[simplified]]) (use An_CAbsCong.hyps in auto)+
  qed
qed (blast intro: An_CPiFst An_IsoSym An_IsoConv An_PropCong An_Refl An_Assn An_Sym An_Trans An_Beta
  An_EraseEq An_PiFst An_PiSnd An_AppCong An_CAppCong An_CPiSnd An_Cast An_IsoSnd
  dest: covers_coercions_def[THEN iffD1, rule_format])+

lemma ann_eq_drop_term_binding_availability:
  assumes "x |\<notin>| ctx_dom G" and "AnnDefEq ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) g a b"
  shows "AnnDefEq ((x,Tm A)#G) (ctx_dom G) g a b"
proof -
  have "covers_coercions ((x,Tm A)#G) (ctx_dom ((x,Tm A)#G)) (ctx_dom G)"
    by (auto simp: covers_coercions_def intro: domain_of_binding[simplified])
  from ann_eq_available[OF assms(2), rule_format, OF this] show ?thesis .
qed

lemma closed_binder_names_tm:
  assumes x: "x |\<notin>| ctx_dom G" and eq: "AnnDefEq ((x,Tm A)#G) D g a b"
  shows "x |\<notin>| all_tm_names (close_tm_name 0 x a)"
    and "x |\<notin>| all_tm_names (close_tm_name 0 x b)"
    and "x |\<notin>| all_co_names (close_co_name 0 x g)"
proof -
  note supports = ann_eq_support[OF eq, where p=False, simplified]
  have av: "x |\<notin>| name_domain False G" using x name_domain_subset[of False G] by (auto dest: fsubsetD)
  have f: "x |\<notin>| free_names_tm False a" "x |\<notin>| free_names_tm False b"
    "x |\<notin>| free_names_co False g" using supports av by (auto dest: fsubsetD)
  show "x |\<notin>| all_tm_names (close_tm_name 0 x a)" "x |\<notin>| all_tm_names (close_tm_name 0 x b)"
    "x |\<notin>| all_co_names (close_co_name 0 x g)"
    using f by (simp_all add: plane_close_tm_tm plane_close_tm_co)
qed

lemma seed_equality_tm:
  assumes ctx: "AnnCtx G" and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h)"
    and eq: "AnnDefEq ((x,Tm A)#G) D (open_co_wrt_tm h (a_Var_f x)) a b"
  defines "L \<equiv> close_tm_name 0 x a" and "R \<equiv> close_tm_name 0 x b"
  shows "\<forall>y. y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R) \<longrightarrow>
    AnnDefEq ((y,Tm A)#G) D (open_co_wrt_tm h (a_Var_f y))
      (open_tm_wrt_tm L (a_Var_f y)) (open_tm_wrt_tm R (a_Var_f y))"
proof (intro allI impI)
  fix y assume y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R)"
  have xdom: "x |\<notin>| ctx_dom G" using fresh by simp
  have f: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R)"
    using closed_binder_names_tm(1,2)[OF xdom eq] fresh by (simp add: L_def R_def)
  have at_x: "AnnDefEq ((x,Tm A)#G) D (open_co_wrt_tm h (a_Var_f x))
      (open_tm_wrt_tm L (a_Var_f x)) (open_tm_wrt_tm R (a_Var_f x))"
    using eq by (simp add: L_def R_def open_close_tm_exact_tm)
  show "AnnDefEq ((y,Tm A)#G) D (open_co_wrt_tm h (a_Var_f y))
      (open_tm_wrt_tm L (a_Var_f y)) (open_tm_wrt_tm R (a_Var_f y))"
    by (rule ann_equality_open_tm_swap[OF ctx y f at_x])
qed

lemma closed_transport_tm:
  assumes fresh: "x |\<notin>| (all_co_names g |\<union>| all_tm_names B)"
  defines "U \<equiv> close_tm_name 0 x (open_tm_wrt_tm B (a_Conv (a_Var_f x) (g_Sym g)))"
  shows "x |\<notin>| all_tm_names U"
    and "\<forall>y. y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)
       \<longrightarrow> open_tm_wrt_tm U (a_Var_f y) = open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g))"
proof -
  let ?t = "a_Conv (a_Var_f x) (g_Sym g)"
  have t: "x |\<notin>| free_names_tm False ?t" using fresh by simp
  have "x |\<notin>| free_names_tm False (open_tm_wrt_tm B ?t)"
    using fresh t by (auto dest: plane_open_tm_upper_tm_member)
  thus xU: "x |\<notin>| all_tm_names U" unfolding U_def by (simp add: plane_close_tm_tm)
  show "\<forall>y. y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)
       \<longrightarrow> open_tm_wrt_tm U (a_Var_f y) = open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g))"
  proof (intro allI impI)
    fix y assume y: "y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)"
    let ?f = "swap_name x y"
    have e: "open_tm_wrt_tm U (a_Var_f x) = open_tm_wrt_tm B ?t"
      by (simp add: U_def open_close_tm_exact_tm)
    have "rename_tm_names ?f B = B" "rename_tm_names ?f U = U" "rename_co_names ?f g = g"
      using fresh xU y by (auto intro: rename_tm_fresh ann_co_swap_fresh)
    thus "open_tm_wrt_tm U (a_Var_f y) = open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g))"
      using rename_open_transport[OF e, of ?f] by (simp add: swap_name_def)
  qed
qed

lemma closed_binder_names_co:
  assumes x: "x |\<notin>| ctx_dom G" and eq: "AnnDefEq ((x,Co A)#G) D g a b"
  shows "x |\<notin>| all_tm_names (close_co_in_tm 0 x a)"
    and "x |\<notin>| all_tm_names (close_co_in_tm 0 x b)"
    and "x |\<notin>| all_co_names (close_co_in_co 0 x g)"
proof -
  note supports = ann_eq_support[OF eq, where p=True, simplified]
  have av: "x |\<notin>| name_domain True G" using x name_domain_subset[of True G] by (auto dest: fsubsetD)
  have f: "x |\<notin>| free_names_tm True a" "x |\<notin>| free_names_tm True b"
    "x |\<notin>| free_names_co True g" using supports av by (auto dest: fsubsetD)
  show "x |\<notin>| all_tm_names (close_co_in_tm 0 x a)" "x |\<notin>| all_tm_names (close_co_in_tm 0 x b)"
    "x |\<notin>| all_co_names (close_co_in_co 0 x g)"
    using f by (simp_all add: plane_close_co_tm plane_close_co_co)
qed

lemma seed_equality_co:
  assumes ctx: "AnnCtx G" and fresh: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names A |\<union>| all_co_names h)"
    and eq: "AnnDefEq ((x,Co A)#G) D (open_co_wrt_co h (g_Var_f x)) a b"
  defines "L \<equiv> close_co_in_tm 0 x a" and "R \<equiv> close_co_in_tm 0 x b"
  shows "\<forall>y. y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R) \<longrightarrow>
    AnnDefEq ((y,Co A)#G) D (open_co_wrt_co h (g_Var_f y))
      (open_tm_wrt_co L (g_Var_f y)) (open_tm_wrt_co R (g_Var_f y))"
proof (intro allI impI)
  fix y assume y: "y |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R)"
  have xdom: "x |\<notin>| ctx_dom G" using fresh by simp
  have f: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names A |\<union>| all_co_names h |\<union>| all_tm_names L |\<union>| all_tm_names R)"
    using closed_binder_names_co(1,2)[OF xdom eq] fresh by (simp add: L_def R_def)
  have at_x: "AnnDefEq ((x,Co A)#G) D (open_co_wrt_co h (g_Var_f x))
      (open_tm_wrt_co L (g_Var_f x)) (open_tm_wrt_co R (g_Var_f x))"
    using eq by (simp add: L_def R_def open_close_co_exact_tm)
  show "AnnDefEq ((y,Co A)#G) D (open_co_wrt_co h (g_Var_f y))
      (open_tm_wrt_co L (g_Var_f y)) (open_tm_wrt_co R (g_Var_f y))"
    by (rule ann_equality_open_co_swap[OF ctx y f at_x])
qed

lemma closed_transport_co:
  assumes fresh: "x |\<notin>| (all_co_names g |\<union>| all_tm_names B)"
  defines "U \<equiv> close_co_in_tm 0 x (open_tm_wrt_co B (g_Cast (g_Var_f x) (g_Sym g)))"
  shows "x |\<notin>| all_tm_names U"
    and "\<forall>y. y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)
       \<longrightarrow> open_tm_wrt_co U (g_Var_f y) = open_tm_wrt_co B (g_Cast (g_Var_f y) (g_Sym g))"
proof -
  let ?t = "g_Cast (g_Var_f x) (g_Sym g)"
  have t: "x |\<notin>| free_names_co True ?t" using fresh by simp
  have "x |\<notin>| free_names_tm True (open_tm_wrt_co B ?t)"
    using fresh t by (auto dest: plane_open_co_upper_tm_member)
  thus xU: "x |\<notin>| all_tm_names U" unfolding U_def by (simp add: plane_close_co_tm)
  show "\<forall>y. y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)
       \<longrightarrow> open_tm_wrt_co U (g_Var_f y) = open_tm_wrt_co B (g_Cast (g_Var_f y) (g_Sym g))"
  proof (intro allI impI)
    fix y assume y: "y |\<notin>| (all_co_names g |\<union>| all_tm_names B |\<union>| all_tm_names U)"
    let ?f = "swap_name x y"
    have e: "open_tm_wrt_co U (g_Var_f x) = open_tm_wrt_co B ?t"
      by (simp add: U_def open_close_co_exact_tm)
    have "rename_tm_names ?f B = B" "rename_tm_names ?f U = U" "rename_co_names ?f g = g"
      using fresh xU y by (auto intro: rename_tm_fresh ann_co_swap_fresh)
    thus "open_tm_wrt_co U (g_Var_f y) = open_tm_wrt_co B (g_Cast (g_Var_f y) (g_Sym g))"
      using rename_open_co_transport[OF e, of ?f] by (simp add: swap_name_def)
  qed
qed

lemma ann_pi_congruence_at_name:
  assumes ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    and g: "AnnDefEq G D g A1 A2"
    and tA: "AnnTyping G A1 a_Star" "AnnTyping G A2 a_Star"
    and x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A1 |\<union>| all_tm_names A2
      |\<union>| all_co_names g |\<union>| all_co_names h |\<union>| all_tm_names B1 |\<union>| all_tm_names B2)"
    and body: "AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm h (a_Var_f x))
       (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))"
    and tB: "AnnTyping ((x,Tm A1)#G) (open_tm_wrt_tm B1 (a_Var_f x)) a_Star"
            "AnnTyping ((x,Tm A1)#G) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star"
  defines "B3 \<equiv> close_tm_name 0 x (open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g)))"
  shows "AnnDefEq G D (g_PiCong r g h) (a_Pi r A1 B1) (a_Pi r A2 B3)"
proof -
  let ?S = "ctx_dom G |\<union>| D |\<union>| all_tm_names A1 |\<union>| all_co_names h |\<union>| all_tm_names B1 |\<union>| all_tm_names B2"
  let ?P = "all_co_names g |\<union>| all_tm_names B2 |\<union>| all_tm_names B3"
  have f: "x |\<notin>| (all_co_names g |\<union>| all_tm_names B2)" using x by simp
  note tr = closed_transport_tm[OF f, folded B3_def]
  have t3: "AnnTyping ((x,Tm A2)#G) (open_tm_wrt_tm B3 (a_Var_f x)) a_Star"
    unfolding B3_def open_close_tm_exact_tm
    using ann_term_transport_at[OF ctx av g tA _ _ _ tB(2)] x by simp
  have pi1: "AnnTyping G (a_Pi r A1 B1) a_Star"
    by (rule ann_Pi_at_name[OF ctx _ tA(1) tB(1)]) (use x in \<open>simp add: binder_names_def\<close>)
  have pi2: "AnnTyping G (a_Pi r A1 B2) a_Star"
    by (rule ann_Pi_at_name[OF ctx _ tA(1) tB(2)]) (use x in \<open>simp add: binder_names_def\<close>)
  have pi3: "AnnTyping G (a_Pi r A2 B3) a_Star"
    by (rule ann_Pi_at_name[OF ctx _ tA(2) t3]) (use x tr(1) in \<open>auto simp: binder_names_def\<close>)
  have bodies: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    AnnDefEq ((y,Tm A1)#G) D (open_co_wrt_tm h (a_Var_f y))
       (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm B2 (a_Var_f y))"
    by (intro allI impI, rule ann_equality_open_tm_swap[OF ctx _ _ body]) (use x in simp_all)
  have transported: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
     open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g))"
    using tr(2) by auto
  show ?thesis by (rule An_PiCong[where L="?S |\<union>| ?P", simplified, OF g bodies[simplified] transported[simplified] pi1 pi2 pi3])
qed

lemma ann_CPi_at_name:
  assumes ctx: "AnnCtx G"
    and fresh: "x |\<notin>| co_binder_names G p B"
    and p: "AnnPropWff G p"
    and B: "AnnTyping ((x,Co p)#G) (open_tm_wrt_co B (g_Var_f x)) a_Star"
  shows "AnnTyping G (a_CPi p B) a_Star"
proof (rule core_cpi_intro[OF p, where L="co_binder_names G p B"], intro allI impI)
  fix y assume y: "y |\<notin>| co_binder_names G p B"
  have f: "x |\<notin>| (co_binder_names G p B |\<union>| all_tm_names a_Star)" using fresh by simp
  have g: "y |\<notin>| (co_binder_names G p B |\<union>| all_tm_names a_Star)" using y by simp
  have b0: "AnnTyping ((x,Co p)#G) (open_tm_wrt_co B (g_Var_f x)) (open_tm_wrt_co a_Star (g_Var_f x))" using B by simp
  show "AnnTyping ((y,Co p)#G) (open_tm_wrt_co B (g_Var_f y)) a_Star"
    using ann_open_co_swap[OF ctx f g b0] by simp
qed

lemma ann_cpi_congruence_at_name:
  assumes ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    and g: "AnnIso G D g (Eq a b A) q"
    and x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names (Eq a b A) |\<union>| all_constraint_names q
      |\<union>| all_co_names g |\<union>| all_co_names h |\<union>| all_tm_names B1 |\<union>| all_tm_names B2)"
    and body: "AnnDefEq ((x,Co (Eq a b A))#G) D (open_co_wrt_co h (g_Var_f x))
       (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))"
    and tB: "AnnTyping ((x,Co (Eq a b A))#G) (open_tm_wrt_co B1 (g_Var_f x)) a_Star"
            "AnnTyping ((x,Co (Eq a b A))#G) (open_tm_wrt_co B2 (g_Var_f x)) a_Star"
  defines "B3 \<equiv> close_co_in_tm 0 x (open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g)))"
  shows "AnnDefEq G D (g_CPiCong g h) (a_CPi (Eq a b A) B1) (a_CPi q B3)"
proof -
  let ?p = "Eq a b A"
  let ?S = "ctx_dom G |\<union>| D |\<union>| all_constraint_names ?p |\<union>| all_co_names h |\<union>| all_tm_names B1 |\<union>| all_tm_names B2"
  let ?P = "all_co_names g |\<union>| all_tm_names B2 |\<union>| all_tm_names B3"
  have f: "x |\<notin>| (all_co_names g |\<union>| all_tm_names B2)" using x by simp
  note tr = closed_transport_co[OF f, folded B3_def]
  note w = ann_iso_wff[OF g, rule_format, OF av]
  have t3: "AnnTyping ((x,Co q)#G) (open_tm_wrt_co B3 (g_Var_f x)) a_Star"
    unfolding B3_def open_close_co_exact_tm
    using ann_co_transport_at[OF ctx av g w[THEN conjunct2] _ _ _ tB(2)] x by simp
  have pi1: "AnnTyping G (a_CPi ?p B1) a_Star"
    by (rule ann_CPi_at_name[OF ctx _ w[THEN conjunct1] tB(1)]) (use x in \<open>simp add: binder_names_def\<close>)
  have pi2: "AnnTyping G (a_CPi ?p B2) a_Star"
    by (rule ann_CPi_at_name[OF ctx _ w[THEN conjunct1] tB(2)]) (use x in \<open>simp add: binder_names_def\<close>)
  have pi3: "AnnTyping G (a_CPi q B3) a_Star"
    by (rule ann_CPi_at_name[OF ctx _ w[THEN conjunct2] t3]) (use x tr(1) in \<open>auto simp: binder_names_def\<close>)
  have bodies: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    AnnDefEq ((y,Co ?p)#G) D (open_co_wrt_co h (g_Var_f y))
       (open_tm_wrt_co B1 (g_Var_f y)) (open_tm_wrt_co B2 (g_Var_f y))"
    by (intro allI impI, rule ann_equality_open_co_swap[OF ctx _ _ body]) (use x in simp_all)
  have transported: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
     open_tm_wrt_co B3 (g_Var_f y) = open_tm_wrt_co B2 (g_Cast (g_Var_f y) (g_Sym g))"
    using tr(2) by auto
  show ?thesis by (rule An_CPiCong[where L="?S |\<union>| ?P", simplified, OF g bodies[simplified] transported[simplified] pi1 pi3 pi2])
qed

definition compatible_types :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "compatible_types G a b =
    (\<exists>A B h. AnnTyping G a A \<and> AnnTyping G b B \<and> AnnDefEq G (ctx_dom G) h A B)"

lemma compatible_typesI:
  "AnnTyping G a A \<Longrightarrow> AnnTyping G b B \<Longrightarrow> AnnDefEq G (ctx_dom G) h A B
    \<Longrightarrow> compatible_types G a b"
  unfolding compatible_types_def by blast

lemma compatible_same_type:
  assumes "AnnTyping G a A" "AnnTyping G b A"
  shows "compatible_types G a b"
  by (rule compatible_typesI[OF assms An_Refl[OF ann_typing_regular[OF assms(1)]]])

lemma compatible_erased_types:
  assumes "AnnTyping G a A" "AnnTyping G b B" "erase_tm A = erase_tm B"
  shows "compatible_types G a b"
  by (rule compatible_typesI[OF assms(1,2) An_EraseEq[OF ann_typing_regular[OF assms(1)] ann_typing_regular[OF assms(2)]
     assms(3) An_Refl[OF An_Star[OF ann_typing_context[OF assms(1)]]]]])

lemma compatible_constraint:
  "AnnPropWff G (Eq a b A) \<Longrightarrow> compatible_types G a b"
  by (blast elim: AnnPropWff.cases intro: compatible_erased_types)

lemma compatible_types_swap:
  assumes "compatible_types G a b"
  shows "compatible_types G b a"
proof -
  obtain A B h where a: "AnnTyping G a A" and b: "AnnTyping G b B" and h: "AnnDefEq G (ctx_dom G) h A B"
    using assms unfolding compatible_types_def by blast
  have e: "AnnDefEq G (ctx_dom G) (g_Sym h) B A"
    by (rule An_Sym[OF ann_typing_regular[OF a] ann_typing_regular[OF b]
       An_Refl[OF An_Star[OF ann_typing_context[OF a]]] h])
  show ?thesis by (rule compatible_typesI[OF b a e])
qed

lemma compatible_types_trans:
  assumes "compatible_types G a b" "compatible_types G b c"
  shows "compatible_types G a c"
proof -
  obtain A B h where a: "AnnTyping G a A" and b: "AnnTyping G b B" and h: "AnnDefEq G (ctx_dom G) h A B"
    using assms(1) unfolding compatible_types_def by blast
  obtain B' C k where b': "AnnTyping G b B'" and c: "AnnTyping G c C" and k: "AnnDefEq G (ctx_dom G) k B' C"
    using assms(2) unfolding compatible_types_def by blast
  have same: "B' = B" using ann_typing_unique[OF b' b] .
  have e: "AnnDefEq G (ctx_dom G) (g_Trans h k) A C"
    by (rule An_Trans[OF h k[unfolded same] ann_typing_regular[OF a] ann_typing_regular[OF b]
       An_Refl[OF An_Star[OF ann_typing_context[OF a]]]])
  show ?thesis by (rule compatible_typesI[OF a c e])
qed

lemma equality_is_compatible:
  "AnnPropWff G p \<Longrightarrow> True"
  and "AnnTyping G a A \<Longrightarrow> True"
  and "AnnIso G D h p q \<Longrightarrow> True"
  and ann_eq_compatible:
    "AnnDefEq G D g a b \<Longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow> compatible_types G a b"
  and "AnnCtx G \<Longrightarrow> True"
  and "AnnSig S \<Longrightarrow> True"
proof (induction rule: AnnPropWff_AnnTyping_AnnIso_AnnDefEq_AnnCtx_AnnSig.inducts)
  case (An_Assn G c a b A D)
  from ann_context_constraint[OF An_Assn.hyps(1,2)] show ?case by (blast intro: compatible_constraint)
next
  case (An_Cast G D g1 a a' g2 A b b' B)
  then show ?case using ann_iso_wff[OF An_Cast.hyps(2), rule_format]
    by (blast intro: compatible_constraint)
next
  case (An_IsoSnd G D g a a' A b b' B)
  show ?case
  proof
    assume av: "D |\<subseteq>| ctx_dom G"
    have "AnnTyping G A a_Star" "AnnTyping G B a_Star"
      using ann_iso_wff[OF An_IsoSnd.hyps(1), rule_format, OF av]
      by (blast elim: AnnPropWff.cases intro: ann_typing_regular)+
    thus "compatible_types G A B" by (rule compatible_same_type)
  qed
next
  case (An_PiFst G D g rho A1 B1 A2 B2)
  show ?case
  proof
    assume "D |\<subseteq>| ctx_dom G"
    with ann_eq_endpoints[OF An_PiFst.hyps(1), rule_format] have "AnnTyping G A1 a_Star" "AnnTyping G A2 a_Star"
      by (blast elim: AnnTyping_PiE)+
    thus "compatible_types G A1 A2" by (rule compatible_same_type)
  qed
next
  case (An_PiSnd G D g rho A1 B1 A2 B2 h a b)
  show ?case
  proof
    assume "D |\<subseteq>| ctx_dom G"
    with ann_eq_endpoints[OF An_PiSnd.hyps(1), rule_format] obtain X Y where p:
      "AnnTyping G (a_Pi rho A1 B1) X" "AnnTyping G (a_Pi rho A2 B2) Y" by blast
    have "X = a_Star" "Y = a_Star" using p by (blast elim: AnnTyping_PiE)+
    then have pi: "AnnTyping G (a_Pi rho A1 B1) a_Star" "AnnTyping G (a_Pi rho A2 B2) a_Star"
      using p by simp_all
    show "compatible_types G (open_tm_wrt_tm B1 a) (open_tm_wrt_tm B2 b)"
      by (rule compatible_same_type[OF ann_pi_instantiate_type[OF pi(1) An_PiSnd.hyps(3)]
        ann_pi_instantiate_type[OF pi(2) An_PiSnd.hyps(4)]])
  qed
next
  case (An_CPiSnd G D g a a' A B1 b b' B B2 h k)
  show ?case
  proof
    assume "D |\<subseteq>| ctx_dom G"
    with ann_eq_endpoints[OF An_CPiSnd.hyps(1), rule_format] obtain X Y where p:
      "AnnTyping G (a_CPi (Eq a a' A) B1) X" "AnnTyping G (a_CPi (Eq b b' B) B2) Y" by blast
    have "X = a_Star" "Y = a_Star" using p by (blast elim: AnnTyping_CPiE)+
    then have pi: "AnnTyping G (a_CPi (Eq a a' A) B1) a_Star" "AnnTyping G (a_CPi (Eq b b' B) B2) a_Star"
      using p by simp_all
    show "compatible_types G (open_tm_wrt_co B1 h) (open_tm_wrt_co B2 k)"
      by (rule compatible_same_type[OF ann_cpi_instantiate_type[OF pi(1) An_CPiSnd.hyps(2)]
        ann_cpi_instantiate_type[OF pi(2) An_CPiSnd.hyps(3)]])
  qed
next
  case (An_AbsCong G D g1 A1 A2 L g2 b1 b2 b3 rho B)
  show ?case
  proof
    assume av: "D |\<subseteq>| ctx_dom G"
    let ?N = "L |\<union>| ctx_dom G |\<union>| D |\<union>| all_co_names g1 |\<union>| all_co_names g2
      |\<union>| binder_names G A1 b1 |\<union>| binder_names G A1 b2 |\<union>| binder_names G A2 b3"
    obtain x where x: "x |\<notin>| ?N" using fresh_name_exists[of ?N] by blast
    have pA: "AnnTyping G A1 a_Star" and pB: "AnnTyping G A2 a_Star"
      using An_AbsCong.hyps by auto
    have ctx: "AnnCtx G" by (rule ann_typing_context[OF pA])
    let ?H = "(x,Tm A1)#G"
    let ?K = "(x,Tm A2)#G"
    have old: "x |\<notin>| L" and xdom: "x |\<notin>| ctx_dom G" using x by simp_all
    have sub: "D |\<subseteq>| ctx_dom ?H"
      by (rule fsubset_trans[OF av ctx_dom_mono]) auto
    obtain T U k where T: "AnnTyping ?H (open_tm_wrt_tm b1 (a_Var_f x)) T"
      and U: "AnnTyping ?H (open_tm_wrt_tm b2 (a_Var_f x)) U"
      and eq: "AnnDefEq ?H (ctx_dom ?H) k T U"
      using An_AbsCong.IH(2)[rule_format, THEN conjunct2, rule_format, unfolded append_Cons append_Nil, OF old sub]
      unfolding compatible_types_def by blast
    note k = ann_eq_drop_term_binding_availability[OF xdom eq]
    let ?t = "close_tm_name 0 x T"
    let ?u = "close_tm_name 0 x U"
    let ?h = "close_co_name 0 x k"
    let ?s = "a_Conv (a_Var_f x) (g_Sym g1)"
    let ?v = "close_tm_name 0 x (open_tm_wrt_tm ?u ?s)"
    have f: "x |\<notin>| all_tm_names ?t" "x |\<notin>| all_tm_names ?u" "x |\<notin>| all_co_names ?h"
      by (rule closed_binder_names_tm[OF xdom k])+
    have r1: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
      and r3: "RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))"
      using An_AbsCong.hyps old by auto
    have fresh: "x |\<notin>| binder_names G A1 b1" "x |\<notin>| binder_names G A2 b3" using x by simp_all
    have abs1: "AnnTyping G (a_Abs rho A1 b1) (a_Pi rho A1 ?t)"
      by (rule ann_Abs_at_name[OF ctx fresh(1) pA T r1])
    have tr: "open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 ?s"
      using An_AbsCong.hyps old by auto
    have sc: "scoped_tm 0 0 ?s" using ann_eq_scoped[OF An_AbsCong.hyps(1)] by simp
    have subst: "subst_names_tm (\<lambda>y. if y=x then ?s else a_Var_f y) g_Var_f U = open_tm_wrt_tm ?u ?s"
      using subst_replace_open_tm[OF f(2) sc] by (simp add: open_close_tm_exact_tm)
    have right: "AnnTyping ?K (open_tm_wrt_tm b3 (a_Var_f x)) (open_tm_wrt_tm ?u ?s)" unfolding tr
      using ann_term_transport_at[OF ctx av An_AbsCong.hyps(1) pA pB _ _ _ U] x subst
      by (auto simp: binder_names_def)
    have abs3: "AnnTyping G (a_Abs rho A2 b3) (a_Pi rho A2 ?v)"
      by (rule ann_Abs_at_name[OF ctx fresh(2) pB right r3])
    have g: "AnnDefEq G (ctx_dom G) g1 A1 A2"
      by (rule ann_equality_weaken[OF An_AbsCong.hyps(1), rule_format, OF subset_refl ctx av])
    have b: "AnnDefEq ?H (ctx_dom G) (open_co_wrt_tm ?h (a_Var_f x))
      (open_tm_wrt_tm ?t (a_Var_f x)) (open_tm_wrt_tm ?u (a_Var_f x))"
      using k by (simp add: open_close_tm_exact_tm open_close_tm_exact_co)
    have t: "AnnTyping ?H (open_tm_wrt_tm ?t (a_Var_f x)) a_Star" "AnnTyping ?H (open_tm_wrt_tm ?u (a_Var_f x)) a_Star"
      using ann_typing_regular[OF T] ann_typing_regular[OF U] by (simp_all add: open_close_tm_exact_tm)
    have eq_types: "AnnDefEq G (ctx_dom G) (g_PiCong rho g1 ?h) (a_Pi rho A1 ?t) (a_Pi rho A2 ?v)"
      by (rule ann_pi_congruence_at_name[OF ctx fsubset_refl g pA pB _ b t]) (use f x in \<open>auto simp: binder_names_def\<close>)
    show "compatible_types G (a_Abs rho A1 b1) (a_Abs rho A2 b3)"
      by (rule compatible_typesI[OF abs1 abs3 eq_types])
  qed
qed (blast intro: compatible_same_type compatible_erased_types compatible_typesI compatible_types_swap compatible_types_trans)+

lemma ann_abs_congruence_at_name:
  assumes ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    and g: "AnnDefEq G D g A1 A2"
    and tA: "AnnTyping G A1 a_Star" "AnnTyping G A2 a_Star"
    and x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_tm_names A1 |\<union>| all_tm_names A2
      |\<union>| all_co_names g |\<union>| all_co_names h |\<union>| all_tm_names b1 |\<union>| all_tm_names b2)"
    and body: "AnnDefEq ((x,Tm A1)#G) D (open_co_wrt_tm h (a_Var_f x))
       (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))"
    and rho1: "RhoCheck r x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))"
    and rho2: "RhoCheck r x (erase_tm (open_tm_wrt_tm b2 (a_Var_f x)))"
  defines "b3 \<equiv> close_tm_name 0 x (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g)))"
  shows "AnnDefEq G D (g_AbsCong r g h) (a_Abs r A1 b1) (a_Abs r A2 b3)"
proof -
  let ?S = "ctx_dom G |\<union>| D |\<union>| all_tm_names A1 |\<union>| all_co_names h |\<union>| all_tm_names b1 |\<union>| all_tm_names b2"
  let ?P = "all_co_names g |\<union>| all_tm_names b2 |\<union>| all_tm_names b3"
  have f: "x |\<notin>| (all_co_names g |\<union>| all_tm_names b2)" using x by simp
  note tr = closed_transport_tm[OF f, folded b3_def]
  have rho3: "RhoCheck r x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))" unfolding b3_def
    using rho2 by (simp add: open_close_tm_exact_tm erase_open_tm_tm)
  have av': "D |\<subseteq>| ctx_dom ((x,Tm A1)#G)"
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  obtain C where b2: "AnnTyping ((x,Tm A1)#G) (open_tm_wrt_tm b2 (a_Var_f x)) C"
    using ann_eq_endpoints[OF body, rule_format, OF av'] by blast
  have tf: "x |\<notin>| binder_names G A1 b2" using x by (simp add: binder_names_def)
  have lam: "AnnTyping G (a_Abs r A1 b2) (a_Pi r A1 (close_tm_name 0 x C))"
    by (rule ann_Abs_at_name[OF ctx tf tA(1) b2 rho2])
  have bodies: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    AnnDefEq ((y,Tm A1)#G) D (open_co_wrt_tm h (a_Var_f y))
       (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm b2 (a_Var_f y))"
    by (intro allI impI, rule ann_equality_open_tm_swap[OF ctx _ _ body]) (use x in simp_all)
  have transported: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
     open_tm_wrt_tm b3 (a_Var_f y) = open_tm_wrt_tm b2 (a_Conv (a_Var_f y) (g_Sym g))"
    using tr(2) by auto
  have left: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    RhoCheck r y (erase_tm (open_tm_wrt_tm b1 (a_Var_f y)))"
    by (intro allI impI, rule rho_open_swap[OF _ _ rho1]) (use x in simp_all)
  have right: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    RhoCheck r y (erase_tm (open_tm_wrt_tm b3 (a_Var_f y)))"
    by (intro allI impI, rule rho_open_swap[OF tr(1) _ rho3]) simp
  show ?thesis
    by (rule An_AbsCong[where L="?S |\<union>| ?P", simplified, OF g bodies[simplified]
        transported[simplified] tA left[simplified] right[simplified] lam])
qed

lemma ann_cabs_congruence_at_name:
  assumes ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    and g: "AnnIso G D g (Eq a b A) q"
    and x: "x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_constraint_names (Eq a b A) |\<union>| all_constraint_names q
      |\<union>| all_co_names g |\<union>| all_co_names h |\<union>| all_tm_names b1 |\<union>| all_tm_names b2)"
    and body: "AnnDefEq ((x,Co (Eq a b A))#G) D (open_co_wrt_co h (g_Var_f x))
       (open_tm_wrt_co b1 (g_Var_f x)) (open_tm_wrt_co b2 (g_Var_f x))"
    and h: "AnnDefEq G (ctx_dom G) k T U"
  defines "b3 \<equiv> close_co_in_tm 0 x (open_tm_wrt_co b2 (g_Cast (g_Var_f x) (g_Sym g)))"
  assumes t1: "candidate_type G (a_CAbs (Eq a b A) b1) = Some T"
    and t2: "candidate_type G (a_CAbs q b3) = Some U"
  shows "AnnDefEq G D (g_CAbsCong g h k) (a_CAbs (Eq a b A) b1) (a_CAbs q b3)"
proof -
  let ?p = "Eq a b A"
  let ?S = "ctx_dom G |\<union>| D |\<union>| all_constraint_names ?p |\<union>| all_co_names h |\<union>| all_tm_names b1 |\<union>| all_tm_names b2"
  let ?P = "all_co_names g |\<union>| all_tm_names b2 |\<union>| all_tm_names b3"
  have f: "x |\<notin>| (all_co_names g |\<union>| all_tm_names b2)" using x by simp
  note tr = closed_transport_co[OF f, folded b3_def]
  note w = ann_iso_wff[OF g, rule_format, OF av]
  have av': "D |\<subseteq>| ctx_dom ((x,Co ?p)#G)"
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  obtain C V where b: "AnnTyping ((x,Co ?p)#G) (open_tm_wrt_co b1 (g_Var_f x)) C"
     "AnnTyping ((x,Co ?p)#G) (open_tm_wrt_co b2 (g_Var_f x)) V"
    using ann_eq_endpoints[OF body, rule_format, OF av'] by blast
  obtain W where b3: "AnnTyping ((x,Co q)#G) (open_tm_wrt_co b3 (g_Var_f x)) W"
    using ann_co_transport_at[OF ctx av g w[THEN conjunct2] _ _ _ b(2)] x
    unfolding b3_def open_close_co_exact_tm by auto
  note abs = ann_CAbs_at_name[OF ctx, where phi="?p"]
  have t: "AnnTyping G (a_CAbs ?p b1) (a_CPi ?p (close_co_in_tm 0 x C))"
    by (rule abs[OF _ w[THEN conjunct1] b(1)]) (use x in \<open>simp add: binder_names_def\<close>)
  have v: "AnnTyping G (a_CAbs ?p b2) (a_CPi ?p (close_co_in_tm 0 x V))"
    by (rule abs[OF _ w[THEN conjunct1] b(2)]) (use x in \<open>simp add: binder_names_def\<close>)
  have u: "AnnTyping G (a_CAbs q b3) (a_CPi q (close_co_in_tm 0 x W))"
    by (rule ann_CAbs_at_name[OF ctx _ w[THEN conjunct2] b3])
       (use x tr(1) in \<open>auto simp: binder_names_def\<close>)
  have S: "T = a_CPi ?p (close_co_in_tm 0 x C)" "U = a_CPi q (close_co_in_tm 0 x W)"
    using t1 t2 candidate_contains_typing[OF t] candidate_contains_typing[OF u] by simp_all
  have bodies: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
    AnnDefEq ((y,Co ?p)#G) D (open_co_wrt_co h (g_Var_f y))
       (open_tm_wrt_co b1 (g_Var_f y)) (open_tm_wrt_co b2 (g_Var_f y))"
    by (intro allI impI, rule ann_equality_open_co_swap[OF ctx _ _ body]) (use x in simp_all)
  have transported: "\<forall>y. y |\<notin>| (?S |\<union>| ?P) \<longrightarrow>
     open_tm_wrt_co b3 (g_Var_f y) = open_tm_wrt_co b2 (g_Cast (g_Var_f y) (g_Sym g))"
    using tr(2) by auto
  show ?thesis
    by (rule An_CAbsCong[where L="?S |\<union>| ?P", simplified,
      OF g bodies[simplified] transported[simplified] t v u h[unfolded S, simplified]])
qed

definition candidate_application :: "f_ctx \<Rightarrow> relflag \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "candidate_application G r f a =
    (case candidate_type G f of Some (a_Pi s A B) \<Rightarrow> (r = s \<and> candidate_type G a = Some A) | _ \<Rightarrow> False)"

fun coercion_arguments_match :: "tm option \<Rightarrow> (tm \<times> tm) option \<Rightarrow> bool" where
  "coercion_arguments_match (Some (a_CPi (Eq a b A) B)) y = (y = Some (a,b))"
| "coercion_arguments_match _ _ = False"

function (sequential) validate_type :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm option"
and validate_equality :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (tm \<times> tm) option"
and validate_iso :: "f_ctx \<Rightarrow> nat fset \<Rightarrow> co \<Rightarrow> (f_constraint \<times> f_constraint) option" where
  "validate_type G a_Star = Some a_Star"
| "validate_type G (a_Fam F) = (if F = Fix then Some FixTy else None)"
| "validate_type G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "validate_type G (a_Pi r A B) =
     (if validate_type G A = Some a_Star then
        let x = choose_binder G A B in
        if validate_type ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) = Some a_Star
        then Some a_Star else None
      else None)"
| "validate_type G (a_Abs r A a) =
     (if validate_type G A = Some a_Star then
        let x = choose_binder G A a;
            b = open_tm_wrt_tm a (a_Var_f x)
        in if r = Rel \<or> x |\<notin>| fv_tm_tm_tm (erase_tm b) then
             map_option (\<lambda>C. a_Pi r A (close_tm_name 0 x C)) (validate_type ((x, Tm A) # G) b)
           else None
      else None)"
| "validate_type G (a_App f r a) =
     (case validate_type G f of
        Some (a_Pi s A B) \<Rightarrow>
          if r = s \<and> validate_type G a = Some A then Some (open_tm_wrt_tm B a) else None
      | _ \<Rightarrow> None)"
| "validate_type G (a_CPi (Eq a b A) B) =
     (if constraint_types_match A (validate_type G a) (validate_type G b) then
        let x = choose_co_binder G (Eq a b A) B in
        if validate_type ((x, Co (Eq a b A)) # G) (open_tm_wrt_co B (g_Var_f x)) = Some a_Star then Some a_Star else None
      else None)"
| "validate_type G (a_CAbs (Eq a b A) c) =
     (if constraint_types_match A (validate_type G a) (validate_type G b) then
        let x = choose_co_binder G (Eq a b A) c in
        map_option (\<lambda>C. a_CPi (Eq a b A) (close_co_in_tm 0 x C))
          (validate_type ((x, Co (Eq a b A)) # G) (open_tm_wrt_co c (g_Var_f x)))
      else None)"
| "validate_type G (a_Conv a g) =
     (case validate_equality G (ctx_dom G) g of
        Some (A,B) \<Rightarrow>
          if validate_type G a = Some A \<and> candidate_type G B = Some a_Star then Some B else None
      | None \<Rightarrow> None)"
| "validate_type G (a_CApp f g) =
     (case validate_type G f of
        Some (a_CPi (Eq l r A) B) \<Rightarrow>
          if validate_equality G (ctx_dom G) g = Some (l,r) then Some (open_tm_wrt_co B g) else None
      | _ \<Rightarrow> None)"
| "validate_type G t = None"
| "validate_equality G D (g_Refl a) = (if validate_type G a \<noteq> None then Some (a,a) else None)"
| "validate_equality G D (g_Refl2 a b g) =
     (case (validate_type G a, validate_type G b) of
        (Some A, Some B) \<Rightarrow>
          if erase_tm a = erase_tm b \<and> validate_equality G (ctx_dom G) g = Some (A,B) then Some (a,b) else None
      | _ \<Rightarrow> None)"
| "validate_equality G D (g_Beta a b) =
     (case (validate_type G a, validate_type G b) of
        (Some A, Some B) \<Rightarrow>
          if erase_tm A = erase_tm B \<and> beta_check (erase_tm a) (erase_tm b) then Some (a,b) else None
      | _ \<Rightarrow> None)"
| "validate_equality G D (g_PiFst g) =
     (case validate_equality G D g of
        Some (a_Pi r A B, a_Pi s C E) \<Rightarrow> if r = s then Some (A,C) else None
      | _ \<Rightarrow> None)"
| "validate_equality G D (g_Var_f c) =
     (if c |\<in>| D then
        case map_of G c of Some (Co (Eq a b A)) \<Rightarrow> Some (a,b) | _ \<Rightarrow> None
      else None)"
| "validate_equality G D (g_Cast g h) =
    (case validate_iso G D h of
       Some (Eq l r A, Eq a b B) \<Rightarrow> if validate_equality G D g = Some (l,r) then Some (a,b) else None
     | None \<Rightarrow> None)"
| "validate_equality G D (g_Sym g) =
    map_option (\<lambda>(a,b). (b,a)) (validate_equality G D g)"
| "validate_equality G D (g_Trans g h) =
    (case (validate_equality G D g, validate_equality G D h) of
       (Some (a,b), Some (c,d)) \<Rightarrow> if b = c then Some (a,d) else None
     | _ \<Rightarrow> None)"
| "validate_equality G D (g_PiSnd g h) =
    (case (validate_equality G D g, validate_equality G D h) of
       (Some (a_Pi r A B, a_Pi s C V), Some (a,b)) \<Rightarrow>
         if r = s \<and> candidate_type G a = Some A \<and> candidate_type G b = Some C
         then Some (open_tm_wrt_tm B a, open_tm_wrt_tm V b) else None
     | _ \<Rightarrow> None)"
| "validate_equality G D (g_CPiSnd g h k) =
    (case validate_equality G D g of
       Some (a_CPi (Eq a a' A) B, a_CPi (Eq b b' C) V) \<Rightarrow>
         if validate_equality G (ctx_dom G) h = Some (a,a') \<and> validate_equality G (ctx_dom G) k = Some (b,b')
         then Some (open_tm_wrt_co B h, open_tm_wrt_co V k) else None
     | _ \<Rightarrow> None)"
| "validate_equality G D (g_IsoSnd g) =
    (case validate_iso G D g of Some (Eq a a' A, Eq b b' B) \<Rightarrow> Some (A,B) | None \<Rightarrow> None)"
| "validate_equality G D (g_AppCong g r h) =
    (case (validate_equality G D g, validate_equality G D h) of
       (Some (f,k), Some (a,b)) \<Rightarrow>
         if candidate_application G r f a \<and> candidate_application G r k b
         then Some (a_App f r a, a_App k r b) else None
     | _ \<Rightarrow> None)"
| "validate_equality G D (g_CAppCong g h k) =
    (case validate_equality G D g of
       Some (a,b) \<Rightarrow>
         if coercion_arguments_match (candidate_type G a) (validate_equality G (ctx_dom G) h)
           \<and> coercion_arguments_match (candidate_type G b) (validate_equality G (ctx_dom G) k)
         then Some (a_CApp a h, a_CApp b k) else None
     | _ \<Rightarrow> None)"
| "validate_equality G D (g_PiCong r g h) =
    (case validate_equality G D g of
       Some (A,B) \<Rightarrow>
         if candidate_type G A = Some a_Star \<and> candidate_type G B = Some a_Star then
           let x = choose_coercion_binder G D g h; H = (x, Tm A) # G in
           (case validate_equality H D (open_co_wrt_tm h (a_Var_f x)) of
             Some (u,v) \<Rightarrow>
               if candidate_type H u = Some a_Star \<and> candidate_type H v = Some a_Star
               then Some (a_Pi r A (close_tm_name 0 x u), a_Pi r B (close_converted_body x g v)) else None
           | None \<Rightarrow> None)
         else None
     | None \<Rightarrow> None)"
| "validate_equality G D (g_AbsCong r g h) =
    (case validate_equality G D g of
       Some (A,B) \<Rightarrow>
         if candidate_type G A = Some a_Star \<and> candidate_type G B = Some a_Star then
           let x = choose_coercion_binder G D g h; H = (x, Tm A) # G in
           (case validate_equality H D (open_co_wrt_tm h (a_Var_f x)) of
             Some (u,v) \<Rightarrow>
               if (r = Rel \<or> x |\<notin>| fv_tm_tm_tm (erase_tm u))
                 \<and> (r = Rel \<or> x |\<notin>| fv_tm_tm_tm (erase_tm v))
               then Some (a_Abs r A (close_tm_name 0 x u), a_Abs r B (close_converted_body x g v)) else None
           | None \<Rightarrow> None)
         else None
     | None \<Rightarrow> None)"
| "validate_equality G D (g_CPiCong g h) =
    (case validate_iso G D g of
       Some (p,q) \<Rightarrow>
         let x = choose_coercion_binder G D g h; H = (x, Co p) # G in
         (case validate_equality H D (open_co_wrt_co h (g_Var_f x)) of
            Some (u,v) \<Rightarrow>
              if candidate_type H u = Some a_Star \<and> candidate_type H v = Some a_Star
              then Some (a_CPi p (close_co_in_tm 0 x u), a_CPi q (close_cast_body x g v)) else None
          | None \<Rightarrow> None)
     | None \<Rightarrow> None)"
| "validate_equality G D (g_CAbsCong g h k) =
    (case validate_iso G D g of
       Some (p,q) \<Rightarrow>
         let x = choose_coercion_binder G D g h; H = (x, Co p) # G in
         (case validate_equality H D (open_co_wrt_co h (g_Var_f x)) of
            Some (u,v) \<Rightarrow>
              let a = a_CAbs p (close_co_in_tm 0 x u); b = a_CAbs q (close_cast_body x g v) in
              (case validate_equality G (ctx_dom G) k of
                 Some (A,B) \<Rightarrow>
                   if candidate_type G a = Some A \<and> candidate_type G b = Some B then Some (a,b) else None
               | None \<Rightarrow> None)
          | None \<Rightarrow> None)
     | None \<Rightarrow> None)"
| "validate_equality G D g = None"
| "validate_iso G D (g_CPiFst g) =
    (case validate_equality G D g of
       Some (a_CPi phi A, a_CPi psi B) \<Rightarrow> Some (phi,psi)
     | _ \<Rightarrow> None)"
| "validate_iso G D (g_Sym g) =
    map_option (\<lambda>(phi,psi). (psi,phi)) (validate_iso G D g)"
| "validate_iso G D (g_IsoConv (Eq a b A) (Eq u v B) g) =
    (if validate_equality G D g = Some (A,B)
        \<and> constraint_types_match A (validate_type G a) (validate_type G b)
        \<and> constraint_types_match B (validate_type G u) (validate_type G v)
        \<and> erase_tm a = erase_tm u \<and> erase_tm b = erase_tm v
     then Some (Eq a b A, Eq u v B) else None)"
| "validate_iso G D (g_EqCong g A h) =
    (case (validate_equality G D g, validate_equality G D h) of
       (Some (a,b), Some (u,v)) \<Rightarrow>
         if constraint_types_match A (candidate_type G a) (candidate_type G u)
           \<and> constraint_types_match A (candidate_type G b) (candidate_type G v)
         then Some (Eq a u A, Eq b v A) else None
     | _ \<Rightarrow> None)"
| "validate_iso G D g = None"
  by pat_completeness auto
termination
  by (relation "measure (case_sum (size \<circ> snd) (case_sum (size \<circ> snd \<circ> snd) (size \<circ> snd \<circ> snd)))") (auto simp: open_fresh_size_tm size_open_co_tm open_fresh_size_co size_open_co_co)

lemma typed_equality_candidates:
  assumes "AnnDefEq G D g a b" "D |\<subseteq>| ctx_dom G"
  shows "(candidate_type G a = Some A) = AnnTyping G a A"
    and "(candidate_type G b = Some B) = AnnTyping G b B"
proof -
  note ty = ann_eq_endpoints[OF assms(1), rule_format, OF assms(2)]
  show "(candidate_type G a = Some A) = AnnTyping G a A"
    by (rule candidate_type_on_typed) (use ty in blast)
  show "(candidate_type G b = Some B) = AnnTyping G b B"
    by (rule candidate_type_on_typed) (use ty in blast)
qed

lemma equality_symmetry:
  assumes av: "D |\<subseteq>| ctx_dom G"
  shows "AnnDefEq G D (g_Sym g) b a = AnnDefEq G D g a b"
proof
  show "AnnDefEq G D (g_Sym g) b a \<Longrightarrow> AnnDefEq G D g a b"
    by (blast elim: AnnDefEq_SymE)
next
  assume "AnnDefEq G D g a b"
  from ann_eq_compatible[OF this, rule_format, OF av] obtain A B k where
    "AnnTyping G a A" "AnnTyping G b B" "AnnDefEq G (ctx_dom G) k A B"
    unfolding compatible_types_def by blast
  thus "AnnDefEq G D (g_Sym g) b a" using \<open>AnnDefEq G D g a b\<close> by (rule An_Sym)
qed

lemma equality_transitivity:
  assumes av: "D |\<subseteq>| ctx_dom G"
  shows "AnnDefEq G D (g_Trans g h) a b = (\<exists>c. AnnDefEq G D g a c \<and> AnnDefEq G D h c b)"
proof
  show "AnnDefEq G D (g_Trans g h) a b \<Longrightarrow> \<exists>c. AnnDefEq G D g a c \<and> AnnDefEq G D h c b"
    by (blast elim: AnnDefEq_TransE)
next
  assume "\<exists>c. AnnDefEq G D g a c \<and> AnnDefEq G D h c b"
  then obtain c where g: "AnnDefEq G D g a c" and h: "AnnDefEq G D h c b" by blast
  from ann_eq_compatible[OF g, rule_format, OF av] obtain A C k where
    "AnnTyping G a A" "AnnTyping G c C" "AnnDefEq G (ctx_dom G) k A C"
    unfolding compatible_types_def by blast
  thus "AnnDefEq G D (g_Trans g h) a b" by (rule An_Trans[OF g h])
qed

lemma candidate_application_correct:
  assumes f: "\<exists>A. AnnTyping G f A" and a: "\<exists>A. AnnTyping G a A"
  shows "candidate_application G r f a = (\<exists>A. AnnTyping G (a_App f r a) A)"
  unfolding candidate_application_def app_typing
  by (simp only: candidate_type_on_typed[OF f, symmetric] candidate_type_on_typed[OF a, symmetric])
     (auto split: option.splits tm.splits)

lemma candidate_coercion_application:
  assumes f: "\<exists>A. AnnTyping G f A" and g: "AnnDefEq G (ctx_dom G) g a b"
  shows "coercion_arguments_match (candidate_type G f) (Some (a,b)) =
    (\<exists>A B. AnnTyping G f (a_CPi (Eq a b A) B))"
proof -
  have "coercion_arguments_match P (Some (a,b)) = (\<exists>A B. P = Some (a_CPi (Eq a b A) B))" for P
  proof (cases P)
    case (Some T)
    then show ?thesis
    proof (cases T)
      case (a_CPi p B)
      then show ?thesis using Some by (cases p) auto
    qed (use Some in simp_all)
  qed simp
  thus ?thesis by (simp only: candidate_type_on_typed[OF f])
qed

lemma ann_app_congruence:
  assumes av: "D |\<subseteq>| ctx_dom G" and f: "AnnDefEq G D g f k" and a: "AnnDefEq G D h a b"
    and l: "AnnTyping G (a_App f r a) L" and s: "AnnTyping G (a_App k r b) R"
  shows "AnnDefEq G D (g_AppCong g r h) (a_App f r a) (a_App k r b)"
proof -
  obtain A B where fa: "AnnTyping G f (a_Pi r A B)" and ta: "AnnTyping G a A" and L: "L = open_tm_wrt_tm B a"
    using l by (rule AnnTyping_AppE)
  obtain C V where ka: "AnnTyping G k (a_Pi r C V)" and tb: "AnnTyping G b C" and R: "R = open_tm_wrt_tm V b"
    using s by (rule AnnTyping_AppE)
  obtain X Y p where t1: "AnnTyping G f X" and t2: "AnnTyping G k Y" and e: "AnnDefEq G (ctx_dom G) p X Y"
    using ann_eq_compatible[OF f, rule_format, OF av] unfolding compatible_types_def by blast
  have xy: "X = a_Pi r A B" "Y = a_Pi r C V" using ann_typing_unique[OF t1 fa] ann_typing_unique[OF t2 ka] .
  have h: "AnnDefEq G (ctx_dom G) h a b"
    by (rule ann_equality_weaken[OF a, rule_format, OF subset_refl ann_typing_context[OF l] av])
  have eq: "AnnDefEq G (ctx_dom G) (g_PiSnd p h) L R" unfolding L R
    by (rule An_PiSnd[OF e[unfolded xy] h ta tb])
  show ?thesis by (rule An_AppCong[OF f a l s eq])
qed

lemma ann_capp_congruence:
  assumes av: "D |\<subseteq>| ctx_dom G" and f: "AnnDefEq G D g f k"
    and a: "AnnDefEq G (ctx_dom G) h a b" and b: "AnnDefEq G (ctx_dom G) j u v"
    and l: "AnnTyping G f (a_CPi (Eq a b A) B)" and r: "AnnTyping G k (a_CPi (Eq u v C) V)"
  shows "AnnDefEq G D (g_CAppCong g h j) (a_CApp f h) (a_CApp k j)"
proof -
  obtain X Y p where t1: "AnnTyping G f X" and t2: "AnnTyping G k Y" and e: "AnnDefEq G (ctx_dom G) p X Y"
    using ann_eq_compatible[OF f, rule_format, OF av] unfolding compatible_types_def by blast
  have xy: "X = a_CPi (Eq a b A) B" "Y = a_CPi (Eq u v C) V"
    using ann_typing_unique[OF t1 l] ann_typing_unique[OF t2 r] .
  have eq: "AnnDefEq G (ctx_dom G) (g_CPiSnd p h j) (open_tm_wrt_co B h) (open_tm_wrt_co V j)"
    by (rule An_CPiSnd[OF e[unfolded xy] a b])
  show ?thesis by (rule An_CAppCong[OF f a b An_CApp[OF l a] An_CApp[OF r b] eq])
qed

lemma equality_cpi_snd:
  "AnnDefEq G D (g_CPiSnd h k j) l r =
    (\<exists>a a' A B b b' C V. AnnDefEq G D h (a_CPi (Eq a a' A) B) (a_CPi (Eq b b' C) V)
       \<and> AnnDefEq G (ctx_dom G) k a a' \<and> AnnDefEq G (ctx_dom G) j b b'
       \<and> l = open_tm_wrt_co B k \<and> r = open_tm_wrt_co V j)"
    unfolding fset_of_list_map by (blast intro: An_CPiSnd[simplified] elim: conversion_CPiSndE)

lemma equality_iso_snd:
  "AnnDefEq G D (g_IsoSnd h) l r = (\<exists>a a' b b'. AnnIso G D h (Eq a a' l) (Eq b b' r))"
    by (blast intro: An_IsoSnd elim: conversion_IsoSndE)

inductive_cases AnnIso_PropCongE: "AnnIso G D (g_EqCong g A h) p q"
  and AnnDefEq_AppCongE: "AnnDefEq G D (g_AppCong g r h) a b"
  and AnnDefEq_CAppCongE: "AnnDefEq G D (g_CAppCong g h j) a b"

lemma equality_app_cong:
  assumes av: "D |\<subseteq>| ctx_dom G"
  shows "AnnDefEq G D (g_AppCong g r h) l s =
    (\<exists>f k a b. AnnDefEq G D g f k \<and> AnnDefEq G D h a b \<and>
      candidate_application G r f a \<and> candidate_application G r k b \<and>
      l = a_App f r a \<and> s = a_App k r b)"
proof
  assume "AnnDefEq G D (g_AppCong g r h) l s"
  then obtain f k a b L R where g: "AnnDefEq G D g f k" and h: "AnnDefEq G D h a b"
    and lr: "l = a_App f r a" "s = a_App k r b"
    and tf: "AnnTyping G (a_App f r a) L" and tk: "AnnTyping G (a_App k r b) R"
    by (rule AnnDefEq_AppCongE)
  have f: "\<exists>T. AnnTyping G f T" and k: "\<exists>T. AnnTyping G k T"
    using ann_eq_endpoints[OF g, rule_format, OF av] by blast+
  have a: "\<exists>T. AnnTyping G a T" and b: "\<exists>T. AnnTyping G b T"
    using ann_eq_endpoints[OF h, rule_format, OF av] by blast+
  from candidate_application_correct[OF f a] candidate_application_correct[OF k b] tf tk g h lr
  show "\<exists>f k a b. AnnDefEq G D g f k \<and> AnnDefEq G D h a b \<and>
      candidate_application G r f a \<and> candidate_application G r k b \<and>
      l = a_App f r a \<and> s = a_App k r b" by blast
next
  assume "\<exists>f k a b. AnnDefEq G D g f k \<and> AnnDefEq G D h a b \<and>
      candidate_application G r f a \<and> candidate_application G r k b \<and>
      l = a_App f r a \<and> s = a_App k r b"
  then obtain f k a b where g: "AnnDefEq G D g f k" and h: "AnnDefEq G D h a b"
    and lr: "l = a_App f r a" "s = a_App k r b"
    and tf: "candidate_application G r f a" and tk: "candidate_application G r k b" by blast
  have f: "\<exists>T. AnnTyping G f T" and k: "\<exists>T. AnnTyping G k T"
    using ann_eq_endpoints[OF g, rule_format, OF av] by blast+
  have a: "\<exists>T. AnnTyping G a T" and b: "\<exists>T. AnnTyping G b T"
    using ann_eq_endpoints[OF h, rule_format, OF av] by blast+
  obtain L R where l: "AnnTyping G (a_App f r a) L" and r: "AnnTyping G (a_App k r b) R"
    using tf tk candidate_application_correct[OF f a] candidate_application_correct[OF k b] by blast
  show "AnnDefEq G D (g_AppCong g r h) l s" unfolding lr
    by (rule ann_app_congruence[OF av g h l r])
qed

lemma equality_capp_cong:
  assumes av: "D |\<subseteq>| ctx_dom G"
  shows "AnnDefEq G D (g_CAppCong g h j) l s =
    (\<exists>f k a b u v. AnnDefEq G D g f k \<and> AnnDefEq G (ctx_dom G) h a b
      \<and> AnnDefEq G (ctx_dom G) j u v
      \<and> coercion_arguments_match (candidate_type G f) (Some (a,b))
      \<and> coercion_arguments_match (candidate_type G k) (Some (u,v))
      \<and> l = a_CApp f h \<and> s = a_CApp k j)"
proof
  assume "AnnDefEq G D (g_CAppCong g h j) l s"
  then obtain f k L R where g: "AnnDefEq G D g f k" and lr: "l = a_CApp f h" "s = a_CApp k j"
    and tf: "AnnTyping G (a_CApp f h) L" and tk: "AnnTyping G (a_CApp k j) R"
    by (rule AnnDefEq_CAppCongE)
  obtain a b A B where h: "AnnDefEq G (ctx_dom G) h a b" and fa: "AnnTyping G f (a_CPi (Eq a b A) B)"
    using tf[unfolded capp_typing] by blast
  obtain u v C V where j: "AnnDefEq G (ctx_dom G) j u v" and ka: "AnnTyping G k (a_CPi (Eq u v C) V)"
    using tk[unfolded capp_typing] by blast
  have z: "coercion_arguments_match (candidate_type G f) (Some (a,b))"
    "coercion_arguments_match (candidate_type G k) (Some (u,v))"
    using candidate_contains_typing[OF fa] candidate_contains_typing[OF ka] by simp_all
  show "\<exists>f k a b u v. AnnDefEq G D g f k \<and> AnnDefEq G (ctx_dom G) h a b
      \<and> AnnDefEq G (ctx_dom G) j u v
      \<and> coercion_arguments_match (candidate_type G f) (Some (a,b))
      \<and> coercion_arguments_match (candidate_type G k) (Some (u,v))
      \<and> l = a_CApp f h \<and> s = a_CApp k j"
    using g lr h j z by blast
next
  assume "\<exists>f k a b u v. AnnDefEq G D g f k \<and> AnnDefEq G (ctx_dom G) h a b
      \<and> AnnDefEq G (ctx_dom G) j u v
      \<and> coercion_arguments_match (candidate_type G f) (Some (a,b))
      \<and> coercion_arguments_match (candidate_type G k) (Some (u,v))
      \<and> l = a_CApp f h \<and> s = a_CApp k j"
  then obtain f k a b u v where g: "AnnDefEq G D g f k" and lr: "l = a_CApp f h" "s = a_CApp k j"
    and h: "AnnDefEq G (ctx_dom G) h a b" and j: "AnnDefEq G (ctx_dom G) j u v"
    and tf: "coercion_arguments_match (candidate_type G f) (Some (a,b))"
    and tk: "coercion_arguments_match (candidate_type G k) (Some (u,v))" by blast
  have f: "\<exists>T. AnnTyping G f T" and k: "\<exists>T. AnnTyping G k T"
    using ann_eq_endpoints[OF g, rule_format, OF av] by blast+
  obtain A B C V where f: "AnnTyping G f (a_CPi (Eq a b A) B)" and k: "AnnTyping G k (a_CPi (Eq u v C) V)"
    using candidate_coercion_application[OF f h] candidate_coercion_application[OF k j] tf tk by blast
  show "AnnDefEq G D (g_CAppCong g h j) l s" unfolding lr
    by (rule ann_capp_congruence[OF av g h j f k])
qed

lemma coercion_arguments_match_none [simp]: "\<not> coercion_arguments_match P None"
proof (cases P)
  case (Some T)
  then show ?thesis
  proof (cases T)
    case (a_CPi p B)
    then show ?thesis using Some by (cases p) simp
  qed (use Some in simp_all)
qed simp

lemma equality_pi_snd:
  assumes av: "D |\<subseteq>| ctx_dom G"
  shows "AnnDefEq G D (g_PiSnd g h) l r =
   (\<exists>rho A B C V a b. AnnDefEq G D g (a_Pi rho A B) (a_Pi rho C V) \<and>
     AnnDefEq G D h a b \<and> candidate_type G a = Some A \<and> candidate_type G b = Some C
      \<and> l = open_tm_wrt_tm B a \<and> r = open_tm_wrt_tm V b)"
proof
  assume "AnnDefEq G D (g_PiSnd g h) l r"
  then obtain rho A B C V a b where
    g: "AnnDefEq G D g (a_Pi rho A B) (a_Pi rho C V)" and h: "AnnDefEq G D h a b"
    and t: "AnnTyping G a A" "AnnTyping G b C"
    and out: "l = open_tm_wrt_tm B a" "r = open_tm_wrt_tm V b" by (rule conversion_PiSndE)
  show "\<exists>rho A B C V a b. AnnDefEq G D g (a_Pi rho A B) (a_Pi rho C V) \<and>
     AnnDefEq G D h a b \<and> candidate_type G a = Some A \<and> candidate_type G b = Some C
      \<and> l = open_tm_wrt_tm B a \<and> r = open_tm_wrt_tm V b"
    using g h out candidate_contains_typing[OF t(1)] candidate_contains_typing[OF t(2)] by blast
next
  assume "\<exists>rho A B C V a b. AnnDefEq G D g (a_Pi rho A B) (a_Pi rho C V) \<and>
     AnnDefEq G D h a b \<and> candidate_type G a = Some A \<and> candidate_type G b = Some C
      \<and> l = open_tm_wrt_tm B a \<and> r = open_tm_wrt_tm V b"
  then obtain rho A B C V a b where
    g: "AnnDefEq G D g (a_Pi rho A B) (a_Pi rho C V)" and h: "AnnDefEq G D h a b"
    and t: "candidate_type G a = Some A" "candidate_type G b = Some C"
    and out: "l = open_tm_wrt_tm B a" "r = open_tm_wrt_tm V b" by blast
  note w = typed_equality_candidates[OF h av]
  show "AnnDefEq G D (g_PiSnd g h) l r" unfolding out
    by (rule An_PiSnd[OF g h iffD1[OF w(1) t(1)] iffD1[OF w(2) t(2)]])
qed

lemma validate_type_step:
  assumes term_IH: "\<And>H a A. size a < size t \<Longrightarrow> AnnCtx H \<Longrightarrow>
      (validate_type H a = Some A) = AnnTyping H a A"
    and equality_IH: "\<And>H E g a b. size g < size t \<Longrightarrow> AnnCtx H \<Longrightarrow>
      E |\<subseteq>| ctx_dom H \<Longrightarrow> (validate_equality H E g = Some (a,b)) = AnnDefEq H E g a b"
    and ctx: "AnnCtx G"
  shows "(validate_type G t = Some T) = AnnTyping G t T"
proof -
  have extend: "AnnCtx ((x, Tm A) # G)" if "AnnTyping G A a_Star" "x |\<notin>| ctx_dom G" for A x
    using An_ConsTm[OF ctx that] by simp
  have extend_co: "AnnCtx ((x, Co phi) # G)"
    if "AnnPropWff G phi" "x |\<notin>| ctx_dom G" for phi x
    using An_ConsCo[OF ctx that] by simp
  show ?thesis
  proof (cases t)
    case a_Star
    then show ?thesis using ctx by (auto intro: An_Star elim: AnnTyping_StarE)
  next
    case (a_Fam F)
    then show ?thesis using ctx
      by (auto simp: an_toplevel_def intro: AnnTyping_Fix elim: AnnTyping_FamE)
  next
    case (a_Var_f x)
    have fact: "AnnTyping G (a_Var_f x) T = (map_of G x = Some (Tm T))"
      using ctx AnnCtx_distinct_names[OF ctx]
      by (auto intro: An_Var elim: AnnTyping_VarE)
    show ?thesis unfolding a_Var_f fact by (auto split: option.splits f_sort.splits)
  next
    case (a_App f rho a)
    have f_eq: "(validate_type G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_App ctx)
    have a_eq: "(validate_type G a = Some U) = AnnTyping G a U" for U
      by (rule term_IH) (simp_all add: a_App ctx)
    show ?thesis unfolding a_App app_typing
      by (simp only: validate_type.simps f_eq[symmetric] a_eq[symmetric])
        (auto split: option.splits tm.splits if_splits)
  next
    case (a_Conv a g)
    have a_eq: "(validate_type G a = Some U) = AnnTyping G a U" for U
      by (rule term_IH) (simp_all add: a_Conv ctx)
    have eq: "(validate_equality G (ctx_dom G) g = Some (u,v)) = AnnDefEq G (ctx_dom G) g u v" for u v
      by (rule equality_IH) (simp_all add: a_Conv ctx)
    show ?thesis
    proof (cases "validate_equality G (ctx_dom G) g")
      case None
      then show ?thesis unfolding a_Conv conversion_typing
        by (simp only: validate_type.simps eq[symmetric]) auto
    next
      case (Some p)
      obtain A B where p: "p = (A,B)" by (cases p) simp
      have de: "AnnDefEq G (ctx_dom G) g A B" using Some eq p by blast
      have B_eq: "(candidate_type G B = Some a_Star) = AnnTyping G B a_Star"
        by (rule candidate_type_on_typed) (use ann_eq_endpoints[OF de, rule_format, OF fsubset_refl] in blast)
      show ?thesis unfolding a_Conv conversion_typing
        using Some p by (simp only: validate_type.simps eq[symmetric] a_eq[symmetric]) (auto simp: B_eq)
    qed
  next
    case (a_Pi r A B)
    let ?x = "choose_binder G A B"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm B (a_Var_f ?x)"
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A B] by (simp add: binder_names_def)
    have A_eq: "(validate_type G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Pi ctx)
    have b_eq: "(validate_type ?H ?b = Some a_Star) = AnnTyping ?H ?b a_Star"
      if A: "AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Pi extend[OF A fresh] ctx open_fresh_size_tm)
    show ?thesis unfolding a_Pi ann_Pi_typing[OF ctx choose_binder_fresh]
      by (cases "AnnTyping G A a_Star") (auto simp: Let_def A_eq b_eq)
  next
    case (a_Abs r A a)
    let ?x = "choose_binder G A a"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm a (a_Var_f ?x)"
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A a] by (simp add: binder_names_def)
    have A_eq: "(validate_type G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Abs ctx)
    have b_eq: "(validate_type ?H ?b = Some U) = AnnTyping ?H ?b U"
      if A: "AnnTyping G A a_Star" for U
      by (rule term_IH) (simp_all add: a_Abs extend[OF A fresh] ctx open_fresh_size_tm)
    show ?thesis
    proof (cases "AnnTyping G A a_Star")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_Abs ann_Abs_typing[OF ctx choose_binder_fresh]
        using True by (auto simp: Let_def A_eq RhoCheck_exec b_typing split: option.splits if_splits)
    next
      case False
      then show ?thesis unfolding a_Abs ann_Abs_typing[OF ctx choose_binder_fresh]
        by (simp add: A_eq)
    qed
  next
    case (a_CPi phi B)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p B"
    let ?H = "(?x, Co ?p) # G"
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" B] by (simp add: binder_names_def)
    have l_eq: "(validate_type G l = Some U) = AnnTyping G l U" for U
      by (rule term_IH) (simp_all add: a_CPi phi ctx)
    have r_eq: "(validate_type G r = Some U) = AnnTyping G r U" for U
      by (rule term_IH) (simp_all add: a_CPi phi ctx)
    have check: "constraint_types_match A (validate_type G l) (validate_type G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(validate_type ?H (open_tm_wrt_co B (g_Var_f ?x)) = Some a_Star) =
        AnnTyping ?H (open_tm_wrt_co B (g_Var_f ?x)) a_Star"
      if "AnnPropWff G ?p"
      by (rule term_IH) (simp_all add: a_CPi phi extend_co[OF that fresh] ctx size_open_co_tm)
    show ?thesis unfolding a_CPi phi ann_CPi_typing[OF ctx choose_binder_fresh]
      by (cases "AnnPropWff G ?p") (auto simp: Let_def check b_eq)
  next
    case (a_CAbs phi b)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p b"
    let ?H = "(?x, Co ?p) # G"
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" b] by (simp add: binder_names_def)
    have l_eq: "(validate_type G l = Some U) = AnnTyping G l U" for U
      by (rule term_IH) (simp_all add: a_CAbs phi ctx)
    have r_eq: "(validate_type G r = Some U) = AnnTyping G r U" for U
      by (rule term_IH) (simp_all add: a_CAbs phi ctx)
    have check: "constraint_types_match A (validate_type G l) (validate_type G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(validate_type ?H (open_tm_wrt_co b (g_Var_f ?x)) = Some U) =
        AnnTyping ?H (open_tm_wrt_co b (g_Var_f ?x)) U"
      if "AnnPropWff G ?p" for U
      by (rule term_IH) (simp_all add: a_CAbs phi extend_co[OF that fresh] ctx size_open_co_tm)
    show ?thesis
    proof (cases "AnnPropWff G ?p")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_CAbs phi ann_CAbs_typing[OF ctx choose_binder_fresh]
        using True by (auto simp: Let_def check b_typing split: option.splits)
    next
      case False
      then show ?thesis unfolding a_CAbs phi ann_CAbs_typing[OF ctx choose_binder_fresh]
        by (simp add: check)
    qed
  next
    case (a_CApp f g)
    have f_eq: "(validate_type G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_CApp ctx)
    have g_eq: "(validate_equality G (ctx_dom G) g = Some (l,r)) = AnnDefEq G (ctx_dom G) g l r" for l r
      by (rule equality_IH) (simp_all add: a_CApp ctx)
    show ?thesis unfolding a_CApp capp_typing
      by (simp only: validate_type.simps f_eq[symmetric] g_eq[symmetric])
        (auto split: option.splits tm.splits f_constraint.splits if_splits)

  next
    case (a_Var_b n)
    then show ?thesis by (auto elim: AnnTyping.cases)
  qed (auto elim: AnnTyping.cases)
qed

lemma candidate_congruence_constraints:
  assumes e: "\<And>a b. X = Some (a,b) \<Longrightarrow> AnnDefEq G D h a b"
    and f: "\<And>a b. Y = Some (a,b) \<Longrightarrow> AnnDefEq G D k a b"
    and av: "D |\<subseteq>| ctx_dom G"
  shows "((case (X,Y) of (Some (a,b), Some (u,v)) \<Rightarrow>
      if constraint_types_match A (candidate_type G a) (candidate_type G u)
        \<and> constraint_types_match A (candidate_type G b) (candidate_type G v)
      then Some (Eq a u A, Eq b v A) else None | _ \<Rightarrow> None) = Some (phi,psi)) =
    (\<exists>a b u v. X = Some (a,b) \<and> Y = Some (u,v)
      \<and> AnnPropWff G (Eq a u A) \<and> AnnPropWff G (Eq b v A)
      \<and> phi = Eq a u A \<and> psi = Eq b v A)"
proof (cases X; cases Y)
  fix m n assume x: "X = Some m" and y: "Y = Some n"
  obtain a b where u: "m = (a,b)" by (cases m) simp
  obtain c d where v: "n = (c,d)" by (cases n) simp
  note eq1 = typed_equality_candidates[OF e[OF x[unfolded u]] av]
  note eq2 = typed_equality_candidates[OF f[OF y[unfolded v]] av]
  show ?thesis unfolding x y u v
    by (auto simp: constraint_types_match_typing[OF eq1(1) eq2(1)] constraint_types_match_typing[OF eq1(2) eq2(2)])
qed simp_all

lemma validate_iso_step:
  assumes term_IH: "\<And>H a A. size a < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    (validate_type H a = Some A) = AnnTyping H a A"
    and co_IH: "\<And>H D h a b. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    D |\<subseteq>| ctx_dom H \<Longrightarrow> (validate_equality H D h = Some (a,b)) = AnnDefEq H D h a b"
    and iso_IH: "\<And>H D h phi psi. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    D |\<subseteq>| ctx_dom H \<Longrightarrow> (validate_iso H D h = Some (phi,psi)) = AnnIso H D h phi psi"
    and ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
  shows "(validate_iso G D g = Some (phi,psi)) = AnnIso G D g phi psi"
proof (cases g)
  case (g_CPiFst h)
  have eq: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_CPiFst ctx av[simplified])
  show ?thesis unfolding g_CPiFst iso_projection_typing
    by (simp only: validate_iso.simps eq[symmetric])
      (auto split: option.splits prod.splits tm.splits)
next
  case (g_Sym h)
  have eq: "(validate_iso G D h = Some (psi,phi)) = AnnIso G D h psi phi"
    by (rule iso_IH) (simp_all add: g_Sym ctx av[simplified])
  show ?thesis unfolding g_Sym iso_symmetry_typing
    by (simp only: validate_iso.simps eq[symmetric]) (auto split: option.splits prod.splits)
next
  case (g_IsoConv phi1 phi2 h)
  obtain a b A where phi1: "phi1 = Eq a b A" by (cases phi1) simp
  obtain u v B where phi2: "phi2 = Eq u v B" by (cases phi2) simp
  have a: "(validate_type G a = Some T) = AnnTyping G a T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx av[simplified])
  have b: "(validate_type G b = Some T) = AnnTyping G b T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx av[simplified])
  have u: "(validate_type G u = Some T) = AnnTyping G u T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx av[simplified])
  have v: "(validate_type G v = Some T) = AnnTyping G v T" for T
    by (rule term_IH) (simp_all add: g_IsoConv phi1 phi2 ctx av[simplified])
  have eq: "(validate_equality G D h = Some (A,B)) = AnnDefEq G D h A B"
    by (rule co_IH) (simp_all add: g_IsoConv phi1 phi2 ctx av[simplified])
  show ?thesis unfolding g_IsoConv phi1 phi2 iso_conversion_typing
    by (auto simp: eq constraint_types_match_typing[OF a b] constraint_types_match_typing[OF u v])
next
  case (g_EqCong h A k)
  have e: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_EqCong ctx av[simplified])
  have f: "(validate_equality G D k = Some (a,b)) = AnnDefEq G D k a b" for a b
    by (rule co_IH) (simp_all add: g_EqCong ctx av[simplified])
  have inv:
    "AnnIso G D (g_EqCong h A k) phi psi =
      (\<exists>a b u v. AnnDefEq G D h a b \<and> AnnDefEq G D k u v
        \<and> AnnPropWff G (Eq a u A) \<and> AnnPropWff G (Eq b v A)
        \<and> phi = Eq a u A \<and> psi = Eq b v A)"
    by (blast intro: An_PropCong elim: AnnIso_PropCongE)
  show ?thesis unfolding g_EqCong inv
    by (simp only: e[symmetric] f[symmetric] validate_iso.simps;
        rule candidate_congruence_constraints[OF _ _ av])
       (use e f in simp_all)
qed (auto elim: AnnIso.cases)

lemma fresh_for_typed_term:
  assumes "AnnTyping G a A" and "x |\<notin>| ctx_dom G"
  shows "x |\<notin>| all_tm_names a"
  by (rule supported_tm_fresh[OF assms(2)]) (use ann_typing_support[OF assms(1)] in blast)

lemma validate_equality_step:
  assumes term_IH: "\<And>H a A. size a < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    (validate_type H a = Some A) = AnnTyping H a A"
    and co_IH: "\<And>H D h a b. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    D |\<subseteq>| ctx_dom H \<Longrightarrow> (validate_equality H D h = Some (a,b)) = AnnDefEq H D h a b"
    and iso_IH: "\<And>H D h phi psi. size h < size g \<Longrightarrow> AnnCtx H \<Longrightarrow>
    D |\<subseteq>| ctx_dom H \<Longrightarrow> (validate_iso H D h = Some (phi,psi)) = AnnIso H D h phi psi"
    and ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
  shows "(validate_equality G D g = Some (l,r)) = AnnDefEq G D g l r"
proof (cases g)
  case (g_Refl a)
  have a_eq: "(validate_type G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Refl ctx av[simplified])
  have has_a: "(\<exists>U. AnnTyping G a U) = (validate_type G a \<noteq> None)"
    unfolding not_None_eq using a_eq by blast
  show ?thesis unfolding g_Refl equality_reflexivity_typing has_a
    by auto
next
  case (g_Refl2 a b h)
  have a_eq: "(validate_type G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Refl2 ctx av[simplified])
  have b_eq: "(validate_type G b = Some U) = AnnTyping G b U" for U
    by (rule term_IH) (simp_all add: g_Refl2 ctx av[simplified])
  have co_eq: "(validate_equality G (ctx_dom G) h = Some (A,B)) = AnnDefEq G (ctx_dom G) h A B" for A B
    by (rule co_IH) (simp_all add: g_Refl2 ctx av[simplified])
  show ?thesis unfolding g_Refl2 equality_erasure_typing
    by (simp only: validate_equality.simps a_eq[symmetric] b_eq[symmetric] co_eq[symmetric])
      (auto split: option.splits if_splits)
next
  case (g_Beta a b)
  have a_eq: "(validate_type G a = Some U) = AnnTyping G a U" for U
    by (rule term_IH) (simp_all add: g_Beta ctx av[simplified])
  have b_eq: "(validate_type G b = Some U) = AnnTyping G b U" for U
    by (rule term_IH) (simp_all add: g_Beta ctx av[simplified])
  show ?thesis unfolding g_Beta equality_beta_typing
    by (simp only: validate_equality.simps a_eq[symmetric] b_eq[symmetric] beta_check_correct)
      (auto split: option.splits if_splits)
next
  case (g_PiFst h)
  have eq: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_PiFst ctx av[simplified])
  show ?thesis unfolding g_PiFst equality_projection_typing
    by (simp only: validate_equality.simps eq[symmetric])
      (auto split: option.splits prod.splits tm.splits if_splits)
next
  case (g_Var_f c)
  show ?thesis unfolding g_Var_f equality_assumption_typing[OF ctx]
    by (auto split: option.splits f_sort.splits f_constraint.splits)
next
  case (g_Cast h k)
  have eq: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_Cast ctx av[simplified])
  have iso: "(validate_iso G D k = Some (phi,psi)) = AnnIso G D k phi psi" for phi psi
    by (rule iso_IH) (simp_all add: g_Cast ctx av[simplified])
  show ?thesis unfolding g_Cast equality_cast_typing
    by (simp only: validate_equality.simps iso[symmetric] eq[symmetric])
      (auto split: option.splits prod.splits f_constraint.splits if_splits)
next
  case (g_Sym h)
  have eq: "(validate_equality G D h = Some (r,l)) = AnnDefEq G D h r l"
    by (rule co_IH) (simp_all add: g_Sym ctx av[simplified])
  show ?thesis unfolding g_Sym equality_symmetry[OF av]
    by (simp only: validate_equality.simps eq[symmetric]) (auto split: option.splits prod.splits)
next
  case (g_Trans h k)
  have left: "(validate_equality G D h = Some (u,v)) = AnnDefEq G D h u v" for u v
    by (rule co_IH) (simp_all add: g_Trans ctx av[simplified])
  have right: "(validate_equality G D k = Some (u,v)) = AnnDefEq G D k u v" for u v
    by (rule co_IH) (simp_all add: g_Trans ctx av[simplified])
  show ?thesis unfolding g_Trans equality_transitivity[OF av]
    by (simp only: validate_equality.simps left[symmetric] right[symmetric])
      (auto split: option.splits prod.splits if_splits)
next
  case (g_Var_b i)
  then show ?thesis by (auto elim: AnnDefEq.cases)
next
  case (g_PiSnd h k)
  have e0: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_PiSnd ctx av[simplified])
  have e1: "(validate_equality G D k = Some (a,b)) = AnnDefEq G D k a b" for a b
    by (rule co_IH) (simp_all add: g_PiSnd ctx av[simplified])
  show ?thesis unfolding g_PiSnd equality_pi_snd[OF av]
    by (simp only: validate_equality.simps e0[symmetric] e1[symmetric])
      (auto split: option.splits prod.splits tm.splits f_constraint.splits if_splits)
next
  case (g_CPiSnd h k j)
  have e0: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_CPiSnd ctx av[simplified])
  have e1: "(validate_equality G (ctx_dom G) k = Some (a,b)) = AnnDefEq G (ctx_dom G) k a b" for a b
    by (rule co_IH) (simp_all add: g_CPiSnd ctx av[simplified])
  have e2: "(validate_equality G (ctx_dom G) j = Some (a,b)) = AnnDefEq G (ctx_dom G) j a b" for a b
    by (rule co_IH) (simp_all add: g_CPiSnd ctx av[simplified])
  show ?thesis unfolding g_CPiSnd equality_cpi_snd
    by (simp only: validate_equality.simps e0[symmetric] e1[symmetric] e2[symmetric])
      (auto split: option.splits prod.splits tm.splits f_constraint.splits if_splits)
next
  case (g_IsoSnd h)
  have e0: "(validate_iso G D h = Some (a,b)) = AnnIso G D h a b" for a b
    by (rule iso_IH) (simp_all add: g_IsoSnd ctx av[simplified])
  show ?thesis unfolding g_IsoSnd equality_iso_snd
    by (simp only: validate_equality.simps e0[symmetric])
      (auto split: option.splits prod.splits tm.splits f_constraint.splits if_splits)
next
  case (g_AppCong h rho k)
  have e0: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_AppCong ctx av[simplified])
  have e1: "(validate_equality G D k = Some (a,b)) = AnnDefEq G D k a b" for a b
    by (rule co_IH) (simp_all add: g_AppCong ctx av[simplified])
  show ?thesis unfolding g_AppCong equality_app_cong[OF av]
    by (simp only: validate_equality.simps e0[symmetric] e1[symmetric])
      (auto split: option.splits prod.splits tm.splits f_constraint.splits if_splits)
next
  case (g_CAppCong h k j)
  have e0: "(validate_equality G D h = Some (a,b)) = AnnDefEq G D h a b" for a b
    by (rule co_IH) (simp_all add: g_CAppCong ctx av[simplified])
  have e1: "(validate_equality G (ctx_dom G) k = Some (a,b)) = AnnDefEq G (ctx_dom G) k a b" for a b
    by (rule co_IH) (simp_all add: g_CAppCong ctx av[simplified])
  have e2: "(validate_equality G (ctx_dom G) j = Some (a,b)) = AnnDefEq G (ctx_dom G) j a b" for a b
    by (rule co_IH) (simp_all add: g_CAppCong ctx av[simplified])
  show ?thesis unfolding g_CAppCong equality_capp_cong[OF av]
    by (cases "validate_equality G (ctx_dom G) k"; cases "validate_equality G (ctx_dom G) j";
        simp only: validate_equality.simps e0[symmetric] e1[symmetric] e2[symmetric])
       ((auto split: option.splits prod.splits if_splits; (metis prod.exhaust)?))+
next
  case (g_PiCong rho h k)
  let ?x = "choose_coercion_binder G D h k"
  have x: "?x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names h |\<union>| all_co_names k)" by (rule choose_coercion_binder_fresh)
  have xd: "?x |\<notin>| ctx_dom G" using x by simp
  have sub: "D |\<subseteq>| ctx_dom ((?x,Tm A)#G)" for A
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  have first: "(validate_equality G D h = Some (A,B)) = AnnDefEq G D h A B" for A B
    by (rule co_IH) (simp_all add: g_PiCong ctx av[simplified])
  have opened: "(validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (u,v)) = AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) u v"
    if H: "AnnCtx ((?x,Tm A)#G)" for A u v
    by (rule co_IH) (simp_all add: g_PiCong H sub[simplified] open_fresh_size_co)
  show ?thesis unfolding g_PiCong
  proof
    assume result: "validate_equality G D (g_PiCong rho h k) = Some (l,r)"
    then obtain A B u v where f: "validate_equality G D h = Some (A,B)"
      and star: "candidate_type G A = Some a_Star" "candidate_type G B = Some a_Star"
      and p: "validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (u,v)"
      and kind: "candidate_type ((?x,Tm A)#G) u = Some a_Star" "candidate_type ((?x,Tm A)#G) v = Some a_Star"
      and out: "l = a_Pi rho A (close_tm_name 0 ?x u)" "r = a_Pi rho B (close_converted_body ?x h v)"
      by (auto simp: Let_def RhoCheck_exec split: option.splits prod.splits if_splits)
    have g: "AnnDefEq G D h A B" by (rule iffD1[OF first f])
    note type_g = typed_equality_candidates[OF g av]
    have w: "AnnTyping G A a_Star" "AnnTyping G B a_Star"
      by (rule iffD1[OF type_g(1) star(1)], rule iffD1[OF type_g(2) star(2)])
    have H: "AnnCtx ((?x,Tm A)#G)" by (rule ann_ctx_extend_tm[OF ctx w(1) xd])
    have e: "AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) u v" by (rule iffD1[OF opened[OF H] p])
    let ?U = "close_tm_name 0 ?x u"
    let ?V = "close_tm_name 0 ?x v"
    have e': "AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x))
      (open_tm_wrt_tm ?U (a_Var_f ?x)) (open_tm_wrt_tm ?V (a_Var_f ?x))"
      using e by (simp add: open_close_tm_exact_tm)
    have fresh: "?x |\<notin>| all_tm_names ?U" "?x |\<notin>| all_tm_names ?V"
      by (rule closed_binder_names_tm[OF xd e])+
    have ann: "?x |\<notin>| all_tm_names A" "?x |\<notin>| all_tm_names B"
      by (rule fresh_for_typed_term[OF w(1) xd], rule fresh_for_typed_term[OF w(2) xd])
    have kind': "AnnTyping ((?x,Tm A)#G) (open_tm_wrt_tm ?U (a_Var_f ?x)) a_Star"
      "AnnTyping ((?x,Tm A)#G) (open_tm_wrt_tm ?V (a_Var_f ?x)) a_Star"
      using kind typed_equality_candidates[OF e sub] by (simp_all add: open_close_tm_exact_tm)
    show "AnnDefEq G D (g_PiCong rho h k) l r" unfolding out close_converted_body_def
      by (rule ann_pi_congruence_at_name[OF ctx av g w(1,2) _ e' kind'(1,2)])
         (use x ann fresh  in simp)
  next
    assume "AnnDefEq G D (g_PiCong rho h k) l r"
    then obtain A B L b1 b2 b3 where
      out: "l = a_Pi rho A b1" "r = a_Pi rho B b3" and g: "AnnDefEq G D h A B"
      and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A)#G) D
        (open_co_wrt_tm k (a_Var_f y)) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm b2 (a_Var_f y))"
      and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
        open_tm_wrt_tm b3 (a_Var_f y) = open_tm_wrt_tm b2 (a_Conv (a_Var_f y) (g_Sym h))"
      and t1: "AnnTyping G (a_Pi rho A b1) a_Star" and t2: "AnnTyping G (a_Pi rho A b2) a_Star"
      and t3: "AnnTyping G (a_Pi rho B b3) a_Star"
      by (rule candidate_PiCongE)
    note step = tm_congruence_open[OF ctx g body tr]
    have first_ok: "validate_equality G D h = Some (A,B)" by (rule iffD2[OF first g])
    have kinds: "AnnTyping G A a_Star" "AnnTyping G B a_Star"
      using t1 t3 by (blast elim: AnnTyping_PiE)+
    have star: "candidate_type G A = Some a_Star" "candidate_type G B = Some a_Star"
      by (rule candidate_contains_typing[OF kinds(1)], rule candidate_contains_typing[OF kinds(2)])
    have H: "AnnCtx ((?x,Tm A)#G)" by (rule ann_ctx_extend_tm[OF ctx kinds(1) xd])
    have body_ok: "validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (open_tm_wrt_tm b1 (a_Var_f ?x), open_tm_wrt_tm b2 (a_Var_f ?x))"
      by (rule iffD2[OF opened[OF H] step(1)])
    have xb: "?x |\<notin>| binder_names G A b1" "?x |\<notin>| binder_names G A b2"
      using fresh_for_typed_term[OF t1 xd] fresh_for_typed_term[OF t2 xd] xd by (simp_all add: binder_names_def)
    have kind: "candidate_type ((?x,Tm A)#G) (open_tm_wrt_tm b1 (a_Var_f ?x)) = Some a_Star"
      "candidate_type ((?x,Tm A)#G) (open_tm_wrt_tm b2 (a_Var_f ?x)) = Some a_Star"
      by (rule candidate_contains_typing[OF iffD1[OF ann_Pi_typing[OF ctx xb(1)] t1, THEN conjunct2, THEN conjunct2]],
          rule candidate_contains_typing[OF iffD1[OF ann_Pi_typing[OF ctx xb(2)] t2, THEN conjunct2, THEN conjunct2]])
    show "validate_equality G D (g_PiCong rho h k) = Some (l,r)" unfolding out
      by (simp add: Let_def first_ok body_ok step(2,3) RhoCheck_exec[symmetric] star kind)
  qed
next
  case (g_AbsCong rho h k)
  let ?x = "choose_coercion_binder G D h k"
  have x: "?x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names h |\<union>| all_co_names k)" by (rule choose_coercion_binder_fresh)
  have xd: "?x |\<notin>| ctx_dom G" using x by simp
  have sub: "D |\<subseteq>| ctx_dom ((?x,Tm A)#G)" for A
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  have first: "(validate_equality G D h = Some (A,B)) = AnnDefEq G D h A B" for A B
    by (rule co_IH) (simp_all add: g_AbsCong ctx av[simplified])
  have opened: "(validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (u,v)) = AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) u v"
    if H: "AnnCtx ((?x,Tm A)#G)" for A u v
    by (rule co_IH) (simp_all add: g_AbsCong H sub[simplified] open_fresh_size_co)
  show ?thesis unfolding g_AbsCong
  proof
    assume result: "validate_equality G D (g_AbsCong rho h k) = Some (l,r)"
    then obtain A B u v where f: "validate_equality G D h = Some (A,B)"
      and star: "candidate_type G A = Some a_Star" "candidate_type G B = Some a_Star"
      and p: "validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (u,v)"
      and relevance: "RhoCheck rho ?x (erase_tm u)" "RhoCheck rho ?x (erase_tm v)"
      and out: "l = a_Abs rho A (close_tm_name 0 ?x u)" "r = a_Abs rho B (close_converted_body ?x h v)"
      by (auto simp: Let_def RhoCheck_exec split: option.splits prod.splits if_splits)
    have g: "AnnDefEq G D h A B" by (rule iffD1[OF first f])
    note type_g = typed_equality_candidates[OF g av]
    have w: "AnnTyping G A a_Star" "AnnTyping G B a_Star"
      by (rule iffD1[OF type_g(1) star(1)], rule iffD1[OF type_g(2) star(2)])
    have H: "AnnCtx ((?x,Tm A)#G)" by (rule ann_ctx_extend_tm[OF ctx w(1) xd])
    have e: "AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) u v" by (rule iffD1[OF opened[OF H] p])
    let ?U = "close_tm_name 0 ?x u"
    let ?V = "close_tm_name 0 ?x v"
    have e': "AnnDefEq ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x))
      (open_tm_wrt_tm ?U (a_Var_f ?x)) (open_tm_wrt_tm ?V (a_Var_f ?x))"
      using e by (simp add: open_close_tm_exact_tm)
    have fresh: "?x |\<notin>| all_tm_names ?U" "?x |\<notin>| all_tm_names ?V"
      by (rule closed_binder_names_tm[OF xd e])+
    have ann: "?x |\<notin>| all_tm_names A" "?x |\<notin>| all_tm_names B"
      by (rule fresh_for_typed_term[OF w(1) xd], rule fresh_for_typed_term[OF w(2) xd])
    have rel': "RhoCheck rho ?x (erase_tm (open_tm_wrt_tm ?U (a_Var_f ?x)))"
      "RhoCheck rho ?x (erase_tm (open_tm_wrt_tm ?V (a_Var_f ?x)))"
      using relevance by (simp_all add: open_close_tm_exact_tm)
    show "AnnDefEq G D (g_AbsCong rho h k) l r" unfolding out close_converted_body_def
      by (rule ann_abs_congruence_at_name[OF ctx av g w(1,2) _ e' rel'(1,2)])
         (use x ann fresh  in simp)
  next
    assume "AnnDefEq G D (g_AbsCong rho h k) l r"
    then obtain A B L b1 b2 b3 M where
      out: "l = a_Abs rho A b1" "r = a_Abs rho B b3" and g: "AnnDefEq G D h A B"
      and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Tm A)#G) D
        (open_co_wrt_tm k (a_Var_f y)) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm b2 (a_Var_f y))"
      and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
        open_tm_wrt_tm b3 (a_Var_f y) = open_tm_wrt_tm b2 (a_Conv (a_Var_f y) (g_Sym h))"
      and kinds: "AnnTyping G A a_Star" "AnnTyping G B a_Star"
      and r1: "\<forall>y. y |\<notin>| L \<longrightarrow> RhoCheck rho y (erase_tm (open_tm_wrt_tm b1 (a_Var_f y)))"
      and middle: "AnnTyping G (a_Abs rho A b2) M"
      by (rule candidate_AbsCongE)
    note step = tm_congruence_open[OF ctx g body tr]
    have first_ok: "validate_equality G D h = Some (A,B)" by (rule iffD2[OF first g])
    have star: "candidate_type G A = Some a_Star" "candidate_type G B = Some a_Star"
      by (rule candidate_contains_typing[OF kinds(1)], rule candidate_contains_typing[OF kinds(2)])
    have H: "AnnCtx ((?x,Tm A)#G)" by (rule ann_ctx_extend_tm[OF ctx kinds(1) xd])
    have body_ok: "validate_equality ((?x,Tm A)#G) D (open_co_wrt_tm k (a_Var_f ?x)) = Some (open_tm_wrt_tm b1 (a_Var_f ?x), open_tm_wrt_tm b2 (a_Var_f ?x))"
      by (rule iffD2[OF opened[OF H] step(1)])
    have support: "free_names_tm plane b1 |\<subseteq>| name_domain plane G" for plane
      using ann_eq_support[OF \<open>AnnDefEq G D (g_AbsCong rho h k) l r\<close>, where p=plane] unfolding out by simp
    have fresh: "?x |\<notin>| all_tm_names b1"
      by (rule supported_tm_fresh[OF xd support])
    have tf: "?x |\<notin>| binder_names G A b2"
      using fresh_for_typed_term[OF middle xd] xd by (simp add: binder_names_def)
    have relevance1: "RhoCheck rho ?x (erase_tm (open_tm_wrt_tm b1 (a_Var_f ?x)))"
      by (rule rho_open_cofinite[OF fresh r1])
    have relevance2: "RhoCheck rho ?x (erase_tm (open_tm_wrt_tm b2 (a_Var_f ?x)))"
      using iffD1[OF ann_Abs_typing[OF ctx tf] middle] by simp
    show "validate_equality G D (g_AbsCong rho h k) = Some (l,r)" unfolding out
      by (simp add: Let_def first_ok body_ok step(2,3) RhoCheck_exec[symmetric] star relevance1 relevance2)
  qed
next
  case (g_CPiCong h k)
  let ?x = "choose_coercion_binder G D h k"
  have x: "?x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names h |\<union>| all_co_names k)" by (rule choose_coercion_binder_fresh)
  have xd: "?x |\<notin>| ctx_dom G" using x by simp
  have sub: "D |\<subseteq>| ctx_dom ((?x,Co A)#G)" for A
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  have first: "(validate_iso G D h = Some (A,B)) = AnnIso G D h A B" for A B
    by (rule iso_IH) (simp_all add: g_CPiCong ctx av[simplified])
  have opened: "(validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (u,v)) = AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) u v"
    if H: "AnnCtx ((?x,Co A)#G)" for A u v
    by (rule co_IH) (simp_all add: g_CPiCong H sub[simplified] size_open_co_co)
  show ?thesis unfolding g_CPiCong
  proof
    assume result: "validate_equality G D (g_CPiCong h k) = Some (l,r)"
    then obtain A B u v where f: "validate_iso G D h = Some (A,B)"
      and p: "validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (u,v)"
      and kind: "candidate_type ((?x,Co A)#G) u = Some a_Star" "candidate_type ((?x,Co A)#G) v = Some a_Star"
      and out: "l = a_CPi A (close_co_in_tm 0 ?x u)" "r = a_CPi B (close_cast_body ?x h v)"
      by (auto simp: Let_def RhoCheck_exec split: option.splits prod.splits if_splits)
    have g: "AnnIso G D h A B" by (rule iffD1[OF first f])
    obtain a b P where E: "A = Eq a b P" by (cases A) simp
    have w: "AnnPropWff G A" "AnnPropWff G B" using ann_iso_wff[OF g, rule_format, OF av] by simp_all
    have H: "AnnCtx ((?x,Co A)#G)" by (rule ann_ctx_extend_co[OF ctx w(1) xd])
    have e: "AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) u v" by (rule iffD1[OF opened[OF H] p])
    let ?U = "close_co_in_tm 0 ?x u"
    let ?V = "close_co_in_tm 0 ?x v"
    have e': "AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x))
      (open_tm_wrt_co ?U (g_Var_f ?x)) (open_tm_wrt_co ?V (g_Var_f ?x))"
      using e by (simp add: open_close_co_exact_tm)
    have fresh: "?x |\<notin>| all_tm_names ?U" "?x |\<notin>| all_tm_names ?V"
      by (rule closed_binder_names_co[OF xd e])+
    have ann: "?x |\<notin>| all_constraint_names A" "?x |\<notin>| all_constraint_names B"
      by (rule supported_constraint_fresh[OF xd ann_prop_support[OF w(1)]],
          rule supported_constraint_fresh[OF xd ann_prop_support[OF w(2)]])
    have kind': "AnnTyping ((?x,Co A)#G) (open_tm_wrt_co ?U (g_Var_f ?x)) a_Star"
      "AnnTyping ((?x,Co A)#G) (open_tm_wrt_co ?V (g_Var_f ?x)) a_Star"
      using kind typed_equality_candidates[OF e sub] by (simp_all add: open_close_co_exact_tm)
    show "AnnDefEq G D (g_CPiCong h k) l r" unfolding out E close_cast_body_def
      by (rule ann_cpi_congruence_at_name[OF ctx av g[unfolded E] _ e'[unfolded E] kind'[unfolded E]])
         (use x ann fresh E in simp)
  next
    assume "AnnDefEq G D (g_CPiCong h k) l r"
    then obtain A B L b1 b2 b3 where
      out: "l = a_CPi A b1" "r = a_CPi B b3" and g: "AnnIso G D h A B"
      and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co A)#G) D
        (open_co_wrt_co k (g_Var_f y)) (open_tm_wrt_co b1 (g_Var_f y)) (open_tm_wrt_co b2 (g_Var_f y))"
      and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
        open_tm_wrt_co b3 (g_Var_f y) = open_tm_wrt_co b2 (g_Cast (g_Var_f y) (g_Sym h))"
      and t1: "AnnTyping G (a_CPi A b1) a_Star" and t2: "AnnTyping G (a_CPi A b2) a_Star"
      by (rule candidate_CPiCongE)
    note step = co_congruence_open[OF ctx g body tr]
    have first_ok: "validate_iso G D h = Some (A,B)" by (rule iffD2[OF first g])
    have kindA: "AnnPropWff G A" using ann_iso_wff[OF g, rule_format, OF av] by simp
    have H: "AnnCtx ((?x,Co A)#G)" by (rule ann_ctx_extend_co[OF ctx kindA xd])
    have body_ok: "validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (open_tm_wrt_co b1 (g_Var_f ?x), open_tm_wrt_co b2 (g_Var_f ?x))"
      by (rule iffD2[OF opened[OF H] step(1)])
    have xb: "?x |\<notin>| co_binder_names G A b1" "?x |\<notin>| co_binder_names G A b2"
      using fresh_for_typed_term[OF t1 xd] fresh_for_typed_term[OF t2 xd] xd by (simp_all add: binder_names_def)
    have kind: "candidate_type ((?x,Co A)#G) (open_tm_wrt_co b1 (g_Var_f ?x)) = Some a_Star"
      "candidate_type ((?x,Co A)#G) (open_tm_wrt_co b2 (g_Var_f ?x)) = Some a_Star"
      by (rule candidate_contains_typing[OF iffD1[OF ann_CPi_typing[OF ctx xb(1)] t1, THEN conjunct2, THEN conjunct2]],
          rule candidate_contains_typing[OF iffD1[OF ann_CPi_typing[OF ctx xb(2)] t2, THEN conjunct2, THEN conjunct2]])
    show "validate_equality G D (g_CPiCong h k) = Some (l,r)" unfolding out
      by (simp add: Let_def first_ok body_ok step(2,3) RhoCheck_exec[symmetric]  kind)
  qed
next
  case (g_CAbsCong h k j)
  let ?x = "choose_coercion_binder G D h k"
  have x: "?x |\<notin>| (ctx_dom G |\<union>| D |\<union>| all_co_names h |\<union>| all_co_names k)" by (rule choose_coercion_binder_fresh)
  have xd: "?x |\<notin>| ctx_dom G" using x by simp
  have sub: "D |\<subseteq>| ctx_dom ((?x,Co A)#G)" for A
    by (rule fsubset_trans[OF av ctx_dom_mono]) auto
  have first: "(validate_iso G D h = Some (A,B)) = AnnIso G D h A B" for A B
    by (rule iso_IH) (simp_all add: g_CAbsCong ctx av[simplified])
  have opened: "(validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (u,v)) = AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) u v"
    if H: "AnnCtx ((?x,Co A)#G)" for A u v
    by (rule co_IH) (simp_all add: g_CAbsCong H sub[simplified] size_open_co_co)
  have last: "(validate_equality G (ctx_dom G) j = Some (T,U)) = AnnDefEq G (ctx_dom G) j T U" for T U
    by (rule co_IH) (simp_all add: g_CAbsCong ctx)
  show ?thesis unfolding g_CAbsCong
  proof
    assume result: "validate_equality G D (g_CAbsCong h k j) = Some (l,r)"
    then obtain A B u v T U where f: "validate_iso G D h = Some (A,B)"
      and p: "validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (u,v)"
      and check_j: "validate_equality G (ctx_dom G) j = Some (T,U)"
      and kind: "candidate_type G (a_CAbs A (close_co_in_tm 0 ?x u)) = Some T" "candidate_type G (a_CAbs B (close_cast_body ?x h v)) = Some U"
      and out: "l = a_CAbs A (close_co_in_tm 0 ?x u)" "r = a_CAbs B (close_cast_body ?x h v)"
      by (auto simp: Let_def RhoCheck_exec split: option.splits prod.splits if_splits)
    have g: "AnnIso G D h A B" by (rule iffD1[OF first f])
    obtain a b P where E: "A = Eq a b P" by (cases A) simp
    have w: "AnnPropWff G A" "AnnPropWff G B" using ann_iso_wff[OF g, rule_format, OF av] by simp_all
    have H: "AnnCtx ((?x,Co A)#G)" by (rule ann_ctx_extend_co[OF ctx w(1) xd])
    have e: "AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) u v" by (rule iffD1[OF opened[OF H] p])
    let ?U = "close_co_in_tm 0 ?x u"
    let ?V = "close_co_in_tm 0 ?x v"
    have e': "AnnDefEq ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x))
      (open_tm_wrt_co ?U (g_Var_f ?x)) (open_tm_wrt_co ?V (g_Var_f ?x))"
      using e by (simp add: open_close_co_exact_tm)
    have fresh: "?x |\<notin>| all_tm_names ?U" "?x |\<notin>| all_tm_names ?V"
      by (rule closed_binder_names_co[OF xd e])+
    have ann: "?x |\<notin>| all_constraint_names A" "?x |\<notin>| all_constraint_names B"
      by (rule supported_constraint_fresh[OF xd ann_prop_support[OF w(1)]],
          rule supported_constraint_fresh[OF xd ann_prop_support[OF w(2)]])
    have last': "AnnDefEq G (ctx_dom G) j T U" by (rule iffD1[OF last check_j])
    show "AnnDefEq G D (g_CAbsCong h k j) l r" unfolding out E close_cast_body_def
      by (rule ann_cabs_congruence_at_name[OF ctx av g[unfolded E] _ e'[unfolded E] last'])
         (use x ann fresh E kind in \<open>simp_all add: close_cast_body_def\<close>)
  next
    assume "AnnDefEq G D (g_CAbsCong h k j) l r"
    then obtain A B L b1 b2 b3 T U where
      out: "l = a_CAbs A b1" "r = a_CAbs B b3" and g: "AnnIso G D h A B"
      and body: "\<forall>y. y |\<notin>| L \<longrightarrow> AnnDefEq ((y,Co A)#G) D
        (open_co_wrt_co k (g_Var_f y)) (open_tm_wrt_co b1 (g_Var_f y)) (open_tm_wrt_co b2 (g_Var_f y))"
      and tr: "\<forall>y. y |\<notin>| L \<longrightarrow>
        open_tm_wrt_co b3 (g_Var_f y) = open_tm_wrt_co b2 (g_Cast (g_Var_f y) (g_Sym h))"
      and typing: "AnnTyping G (a_CAbs A b1) (a_CPi A T)" "AnnTyping G (a_CAbs B b3) (a_CPi B U)"
      and last': "AnnDefEq G (fst |`| fset_of_list G) j (a_CPi A T) (a_CPi B U)"
      by (rule candidate_CAbsCongE)
    note step = co_congruence_open[OF ctx g body tr]
    have first_ok: "validate_iso G D h = Some (A,B)" by (rule iffD2[OF first g])
    have kindA: "AnnPropWff G A" using ann_iso_wff[OF g, rule_format, OF av] by simp
    have H: "AnnCtx ((?x,Co A)#G)" by (rule ann_ctx_extend_co[OF ctx kindA xd])
    have body_ok: "validate_equality ((?x,Co A)#G) D (open_co_wrt_co k (g_Var_f ?x)) = Some (open_tm_wrt_co b1 (g_Var_f ?x), open_tm_wrt_co b2 (g_Var_f ?x))"
      by (rule iffD2[OF opened[OF H] step(1)])
    have last_raw: "AnnDefEq G (ctx_dom G) j (a_CPi A T) (a_CPi B U)" using last' by simp
    have last_ok: "validate_equality G (ctx_dom G) j = Some (a_CPi A T,a_CPi B U)"
      by (rule iffD2[OF last last_raw])
    note cand = candidate_contains_typing[OF typing(1)] candidate_contains_typing[OF typing(2)]
    show "validate_equality G D (g_CAbsCong h k j) = Some (l,r)" unfolding out
      by (simp add: Let_def first_ok body_ok step(2,3) RhoCheck_exec[symmetric] last_ok[simplified] cand del: candidate_type.simps)
  qed
qed (auto elim: AnnDefEq.cases)

lemma validation_at_size:
  "(\<forall>G t T. size t = n \<longrightarrow> AnnCtx G \<longrightarrow>
       (validate_type G t = Some T) = AnnTyping G t T) \<and>
   (\<forall>G D g a b. size g = n \<longrightarrow> AnnCtx G \<longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow>
       (validate_equality G D g = Some (a,b)) = AnnDefEq G D g a b) \<and>
   (\<forall>G D g p q. size g = n \<longrightarrow> AnnCtx G \<longrightarrow> D |\<subseteq>| ctx_dom G \<longrightarrow>
       (validate_iso G D g = Some (p,q)) = AnnIso G D g p q)"
proof (induction n rule: less_induct)
  case (less n)
  have T: "size a < n \<Longrightarrow> AnnCtx G \<Longrightarrow> (validate_type G a = Some A) = AnnTyping G a A" for G a A
    using less by blast
  have E: "size g < n \<Longrightarrow> AnnCtx G \<Longrightarrow> D |\<subseteq>| ctx_dom G \<Longrightarrow>
      (validate_equality G D g = Some (a,b)) = AnnDefEq G D g a b" for G D g a b
    using less by blast
  have I: "size g < n \<Longrightarrow> AnnCtx G \<Longrightarrow> D |\<subseteq>| ctx_dom G \<Longrightarrow>
      (validate_iso G D g = Some (p,q)) = AnnIso G D g p q" for G D g p q
    using less by blast
  show ?case
  proof (intro conjI allI impI)
    fix G :: f_ctx and a A :: tm
    assume n: "size a = n" and ctx: "AnnCtx G"
    show "(validate_type G a = Some A) = AnnTyping G a A"
      by (rule validate_type_step[OF _ _ ctx]) (metis n T E)+
  next
    fix G :: f_ctx and D :: available_props and g :: co and a b :: tm
    assume n: "size g = n" and ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    show "(validate_equality G D g = Some (a,b)) = AnnDefEq G D g a b"
      by (rule validate_equality_step[OF _ _ _ ctx av]) (metis n T E I)+
  next
    fix G :: f_ctx and D :: available_props and g :: co and p q :: f_constraint
    assume n: "size g = n" and ctx: "AnnCtx G" and av: "D |\<subseteq>| ctx_dom G"
    show "(validate_iso G D g = Some (p,q)) = AnnIso G D g p q"
      by (rule validate_iso_step[OF _ _ _ ctx av]) (metis n T E I)+
  qed
qed

lemma validate_type_correct:
  "AnnCtx G \<Longrightarrow> (validate_type G t = Some T) = AnnTyping G t T"
  using validation_at_size[of "size t"] by blast

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition infer_type :: "tm \<Rightarrow> tm option" where
  "infer_type t = validate_type [] t"

lemma infer_type_correct:
  "(infer_type t = Some T) = AnnTyping [] t T"
  unfolding infer_type_def by (rule validate_type_correct[OF An_Empty])

theorem FC_typechecker:
  "case infer_type t of Some T \<Rightarrow> AnnTyping [] t T | None \<Rightarrow> (\<forall>T. \<not> AnnTyping [] t T)"
proof (cases "infer_type t")
  case None
  have no_typing: "\<not> AnnTyping [] t T" for T
  proof
    assume typed: "AnnTyping [] t T"
    from iffD2[OF infer_type_correct typed] None show False by simp
  qed
  show ?thesis by (simp add: None no_typing)
next
  case (Some T)
  have "AnnTyping [] t T" by (rule iffD1[OF infer_type_correct Some])
  with Some show ?thesis by simp
qed

export_code infer_type checking SML

end
