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

fun nested_term :: "tm \<Rightarrow> bool" where
  "nested_term a_Star = True"
| "nested_term (a_Var_b n) = True"
| "nested_term (a_Var_f x) = True"
| "nested_term (a_Fam F) = True"
| "nested_term (a_App f r a) = (nested_term f \<and> nested_term a)"
| "nested_term (a_Conv a g) = (nested_term a \<and> conversion_coercion g)"
| "nested_term (a_CApp f g) = (nested_term f \<and> conversion_coercion g)"
| "nested_term (a_Pi r A B) = (core_term A \<and> nested_term B)"
| "nested_term (a_Abs r A a) = (core_term A \<and> nested_term a)"
| "nested_term (a_CPi phi B) = (core_sort (Co phi) \<and> nested_term B)"
| "nested_term (a_CAbs phi a) = (core_sort (Co phi) \<and> nested_term a)"
| "nested_term a = False"

lemma conversion_coercion_open_names [simp]:
  "conversion_coercion (open_co_wrt_tm_rec k (a_Var_f x) g) = conversion_coercion g"
  "conversion_coercion (open_co_wrt_co_rec k (g_Var_f x) g) = conversion_coercion g"
  by (cases g; simp split: if_splits)+

lemma core_constraint_open_names [simp]:
  "core_sort (Co (open_constraint_wrt_tm_rec k (a_Var_f x) phi)) = core_sort (Co phi)"
  "core_sort (Co (open_constraint_wrt_co_rec k (g_Var_f x) phi)) = core_sort (Co phi)"
  by (cases phi; simp)+

lemma nested_open_names [simp]:
  "nested_term (open_tm_wrt_tm_rec k (a_Var_f x) t) = nested_term t"
  "nested_term (open_tm_wrt_co_rec k (g_Var_f x) t) = nested_term t"
  by (induction t arbitrary: k rule: nested_term.induct; simp split: if_splits)+

lemma core_term_is_nested:
  "core_term t \<Longrightarrow> nested_term t"
  and "core_co g \<Longrightarrow> True"
  and "core_iso p \<Longrightarrow> True"
  by (induction t and g and p rule: core_term_core_co_core_iso.induct) (auto intro: conversion_coercion_extends_core)

function (sequential) infer_nested_type :: "f_ctx \<Rightarrow> tm \<Rightarrow> tm option" where
  "infer_nested_type G a_Star = Some a_Star"
| "infer_nested_type G (a_Fam F) = (if F = Fix then Some FixTy else None)"
| "infer_nested_type G (a_Var_f x) = (case map_of G x of Some (Tm A) \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "infer_nested_type G (a_Pi r A B) =
     (if infer_core G A = Some a_Star then
        let x = choose_binder G A B in
        if infer_nested_type ((x, Tm A) # G) (open_tm_wrt_tm B (a_Var_f x)) = Some a_Star
        then Some a_Star else None
      else None)"
| "infer_nested_type G (a_Abs r A a) =
     (if infer_core G A = Some a_Star then
        let x = choose_binder G A a;
            b = open_tm_wrt_tm a (a_Var_f x)
        in if r = Rel \<or> x |\<notin>| fv_tm_tm_tm (erase_tm b) then
             map_option (\<lambda>C. a_Pi r A (close_tm_name 0 x C)) (infer_nested_type ((x, Tm A) # G) b)
           else None
      else None)"
| "infer_nested_type G (a_CPi (Eq a b A) B) =
     (if core_term A \<and> constraint_types_match A (infer_core G a) (infer_core G b) then
        let x = choose_co_binder G (Eq a b A) B in
        if infer_nested_type ((x, Co (Eq a b A)) # G) (open_tm_wrt_co B (g_Var_f x)) = Some a_Star then Some a_Star else None
      else None)"
| "infer_nested_type G (a_CAbs (Eq a b A) c) =
     (if core_term A \<and> constraint_types_match A (infer_core G a) (infer_core G b) then
        let x = choose_co_binder G (Eq a b A) c in
        map_option (\<lambda>C. a_CPi (Eq a b A) (close_co_in_tm 0 x C))
          (infer_nested_type ((x, Co (Eq a b A)) # G) (open_tm_wrt_co c (g_Var_f x)))
      else None)"
| "infer_nested_type G (a_App f r a) =
     (case infer_nested_type G f of
        Some (a_Pi s A B) \<Rightarrow>
          if r = s \<and> infer_nested_type G a = Some A then Some (open_tm_wrt_tm B a) else None
      | _ \<Rightarrow> None)"
| "infer_nested_type G (a_Conv a g) =
     (case infer_conversion_coercion G (ctx_dom G) g of
        Some (A,B) \<Rightarrow> if infer_nested_type G a = Some A \<and> infer_core G B = Some a_Star then Some B else None
      | None \<Rightarrow> None)"
| "infer_nested_type G (a_CApp f g) =
     (case infer_nested_type G f of
        Some (a_CPi (Eq l r A) B) \<Rightarrow>
          if infer_conversion_coercion G (ctx_dom G) g = Some (l,r) then Some (open_tm_wrt_co B g) else None
      | _ \<Rightarrow> None)"
| "infer_nested_type G t = None"
  by pat_completeness auto
termination
  by (relation "measure (size \<circ> snd)") (auto simp: open_fresh_size_tm size_open_co_tm)

lemma conversion_typing:
  "AnnTyping G (a_Conv a g) T =
    (\<exists>A. AnnTyping G a A \<and> AnnDefEq G (ctx_dom G) g A T \<and> AnnTyping G T a_Star)"
  unfolding fset_of_list_map
  by (blast intro: An_Conv[simplified] elim: AnnTyping_ConvE)

lemma infer_nested_type_step:
  assumes term_IH: "\<And>H a A. size a < size t \<Longrightarrow> AnnCtx H \<Longrightarrow> core_context H \<Longrightarrow>
    nested_term a \<Longrightarrow> (infer_nested_type H a = Some A) = AnnTyping H a A"
    and ctx: "AnnCtx G" "core_context G" and fragment: "nested_term t"
  shows "(infer_nested_type G t = Some T) = AnnTyping G t T"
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
    have cf: "nested_term f" and ca: "nested_term a" using fragment a_App by simp_all
    have f_eq: "(infer_nested_type G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_App ctx cf)
    have a_eq: "(infer_nested_type G a = Some U) = AnnTyping G a U" for U
      by (rule term_IH) (simp_all add: a_App ctx ca)
    show ?thesis unfolding a_App app_typing
      by (simp only: infer_nested_type.simps f_eq[symmetric] a_eq[symmetric])
        (auto split: option.splits tm.splits if_splits)
  next
    case (a_Conv a g)
    have ca: "nested_term a" and cg: "conversion_coercion g" using fragment a_Conv by simp_all
    have a_eq: "(infer_nested_type G a = Some U) = AnnTyping G a U" for U
      by (rule term_IH) (simp_all add: a_Conv ctx ca)
    note eq = infer_conversion_coercion_correct[OF ctx cg, where D="ctx_dom G"]
    show ?thesis
    proof (cases "infer_conversion_coercion G (ctx_dom G) g")
      case None
      then show ?thesis unfolding a_Conv conversion_typing
        by (simp only: infer_nested_type.simps eq[symmetric]) auto
    next
      case (Some p)
      obtain A B where p: "p = (A,B)" by (cases p) simp
      have de: "AnnDefEq G (ctx_dom G) g A B" using Some eq p by blast
      have cB: "core_term B" using conversion_equality_result_core[OF ctx(2) cg de] by simp
      have B_eq: "(infer_core G B = Some a_Star) = AnnTyping G B a_Star"
        by (rule infer_core_correct[OF ctx cB])
      show ?thesis unfolding a_Conv conversion_typing
        using Some p by (simp only: infer_nested_type.simps eq[symmetric] a_eq[symmetric]) (auto simp: B_eq)
    qed
  next
    case (a_Pi r A B)
    let ?x = "choose_binder G A B"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm B (a_Var_f ?x)"
    have cA: "core_term A" and cB: "nested_term B" using fragment a_Pi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A B] by (simp add: binder_names_def)
    have A_eq: "(infer_core G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule infer_core_correct[OF ctx cA])
    have b_eq: "(infer_nested_type ?H ?b = Some a_Star) = AnnTyping ?H ?b a_Star"
      if A: "AnnTyping G A a_Star"
      by (rule term_IH) (simp_all add: a_Pi extend[OF A fresh] ctx cA cB open_fresh_size_tm)
    show ?thesis unfolding a_Pi ann_Pi_typing[OF ctx(1) choose_binder_fresh]
      by (cases "AnnTyping G A a_Star") (auto simp: Let_def A_eq b_eq)
  next
    case (a_Abs r A a)
    let ?x = "choose_binder G A a"
    let ?H = "(?x, Tm A) # G"
    let ?b = "open_tm_wrt_tm a (a_Var_f ?x)"
    have cA: "core_term A" and ca: "nested_term a" using fragment a_Abs by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G A a] by (simp add: binder_names_def)
    have A_eq: "(infer_core G A = Some a_Star) = AnnTyping G A a_Star"
      by (rule infer_core_correct[OF ctx cA])
    have b_eq: "(infer_nested_type ?H ?b = Some U) = AnnTyping ?H ?b U"
      if A: "AnnTyping G A a_Star" for U
      by (rule term_IH) (simp_all add: a_Abs extend[OF A fresh] ctx cA ca open_fresh_size_tm)
    show ?thesis
    proof (cases "AnnTyping G A a_Star")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_Abs ann_Abs_typing[OF ctx(1) choose_binder_fresh]
        using True by (auto simp: Let_def A_eq RhoCheck_exec b_typing split: option.splits if_splits)
    next
      case False
      then show ?thesis unfolding a_Abs ann_Abs_typing[OF ctx(1) choose_binder_fresh]
        by (simp add: A_eq)
    qed
  next
    case (a_CPi phi B)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p B"
    let ?H = "(?x, Co ?p) # G"
    have cn: "core_sort (Co ?p)" and cB: "nested_term B"
      and cl: "core_term l" and cr: "core_term r" and cA: "core_term A"
      using fragment a_CPi phi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" B] by (simp add: binder_names_def)
    have l_eq: "(infer_core G l = Some U) = AnnTyping G l U" for U
      by (rule infer_core_correct[OF ctx cl])
    have r_eq: "(infer_core G r = Some U) = AnnTyping G r U" for U
      by (rule infer_core_correct[OF ctx cr])
    have check: "constraint_types_match A (infer_core G l) (infer_core G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(infer_nested_type ?H (open_tm_wrt_co B (g_Var_f ?x)) = Some a_Star) =
        AnnTyping ?H (open_tm_wrt_co B (g_Var_f ?x)) a_Star"
      if "AnnPropWff G ?p"
      by (rule term_IH) (simp_all add: a_CPi phi extend_co[OF that fresh] ctx cB cn cl cr cA size_open_co_tm)
    show ?thesis unfolding a_CPi phi ann_CPi_typing[OF ctx(1) choose_binder_fresh]
      by (cases "AnnPropWff G ?p") (auto simp: Let_def check b_eq cA)
  next
    case (a_CAbs phi b)
    obtain l r A where phi: "phi = Eq l r A" by (cases phi) simp
    let ?p = "Eq l r A"
    let ?x = "choose_co_binder G ?p b"
    let ?H = "(?x, Co ?p) # G"
    have cn: "core_sort (Co ?p)" and cb: "nested_term b"
      and cl: "core_term l" and cr: "core_term r" and cA: "core_term A"
      using fragment a_CAbs phi by simp_all
    have fresh: "?x |\<notin>| ctx_dom G"
      using choose_binder_fresh[of G "a_CPi ?p a_Star" b] by (simp add: binder_names_def)
    have l_eq: "(infer_core G l = Some U) = AnnTyping G l U" for U
      by (rule infer_core_correct[OF ctx cl])
    have r_eq: "(infer_core G r = Some U) = AnnTyping G r U" for U
      by (rule infer_core_correct[OF ctx cr])
    have check: "constraint_types_match A (infer_core G l) (infer_core G r) = AnnPropWff G ?p"
      by (rule constraint_types_match_typing[OF l_eq r_eq])
    have b_eq: "(infer_nested_type ?H (open_tm_wrt_co b (g_Var_f ?x)) = Some U) =
        AnnTyping ?H (open_tm_wrt_co b (g_Var_f ?x)) U"
      if "AnnPropWff G ?p" for U
      by (rule term_IH) (simp_all add: a_CAbs phi extend_co[OF that fresh] ctx cb cn cl cr cA size_open_co_tm)
    show ?thesis
    proof (cases "AnnPropWff G ?p")
      case True
      note b_typing = b_eq[OF True, symmetric]
      show ?thesis unfolding a_CAbs phi ann_CAbs_typing[OF ctx(1) choose_binder_fresh]
        using True by (auto simp: Let_def check b_typing cA split: option.splits)
    next
      case False
      then show ?thesis unfolding a_CAbs phi ann_CAbs_typing[OF ctx(1) choose_binder_fresh]
        by (simp add: check cA)
    qed
  next
    case (a_CApp f g)
    have cf: "nested_term f" and cg: "conversion_coercion g" using fragment a_CApp by simp_all
    have f_eq: "(infer_nested_type G f = Some U) = AnnTyping G f U" for U
      by (rule term_IH) (simp_all add: a_CApp ctx cf)
    have g_eq: "(infer_conversion_coercion G (ctx_dom G) g = Some (l,r)) = AnnDefEq G (ctx_dom G) g l r" for l r
      by (rule infer_conversion_coercion_correct[OF ctx cg])
    show ?thesis unfolding a_CApp capp_typing
      by (simp only: infer_nested_type.simps f_eq[symmetric] g_eq[symmetric])
        (auto split: option.splits tm.splits f_constraint.splits if_splits)

  next
    case (a_Var_b n)
    then show ?thesis by (auto elim: AnnTyping.cases)
  qed (insert fragment, simp_all)
qed


lemma infer_nested_type_correct:
  assumes "AnnCtx G" "core_context G" "nested_term t"
  shows "(infer_nested_type G t = Some T) = AnnTyping G t T"
  using assms
proof (induction t arbitrary: G T rule: measure_induct_rule[where f=size])
  case (less t)
  show ?case
    by (rule infer_nested_type_step[OF _ less.prems]) (use less.IH in blast)
qed

lemma infer_nested_type_supported:
  "infer_nested_type G t = Some T \<Longrightarrow> nested_term t"
  by (induction G t arbitrary: T rule: infer_nested_type.induct)
     (auto simp: Let_def constraint_types_match_def
        split: option.splits prod.splits tm.splits f_constraint.splits if_splits
        dest: infer_core_accepts_core infer_conversion_coercion_accepts)

(* Implementation slots: replace the dummy bodies, keeping the signatures. *)
definition infer_type :: "tm \<Rightarrow> tm option" where
  "infer_type t = infer_nested_type [] t"

lemma infer_type_sound:
  assumes "infer_type t = Some T"
  shows "AnnTyping [] t T"
proof -
  have ok: "infer_nested_type [] t = Some T" using assms unfolding infer_type_def .
  show ?thesis using ok infer_nested_type_correct[OF An_Empty core_context_empty infer_nested_type_supported[OF ok]] by blast
qed

lemma infer_type_nested_correct:
  assumes "nested_term t"
  shows "(infer_type t = Some T) = AnnTyping [] t T"
  unfolding infer_type_def by (rule infer_nested_type_correct[OF An_Empty core_context_empty assms])

lemma infer_type_core_correct:
  "core_term t \<Longrightarrow> (infer_type t = Some T) = AnnTyping [] t T"
  by (rule infer_type_nested_correct[OF core_term_is_nested(1)])

lemma infer_type_conversion_correct:
  "nested_term a \<Longrightarrow> conversion_coercion g \<Longrightarrow>
    (infer_type (a_Conv a g) = Some T) = AnnTyping [] (a_Conv a g) T"
  by (rule infer_type_nested_correct) simp

lemma infer_type_on_core_terms:
  assumes "core_term t"
  shows "case infer_type t of Some T \<Rightarrow> AnnTyping [] t T
    | None \<Rightarrow> (\<forall>T. \<not> AnnTyping [] t T)"
  using infer_type_core_correct[OF assms] by (cases "infer_type t") auto

lemma infer_type_returns_candidate:
  "infer_type t = Some T \<Longrightarrow> candidate_type [] t = Some T"
  by (rule candidate_contains_typing[OF infer_type_sound])

lemma no_candidate_excludes_typing:
  assumes "candidate_type [] t = None"
  shows "\<forall>T. \<not> AnnTyping [] t T"
proof (intro allI notI)
  fix T assume "AnnTyping [] t T"
  from candidate_contains_typing[OF this] assms show False by simp
qed

lemma infer_type_without_candidate:
  assumes "candidate_type [] t = None"
  shows "infer_type t = None \<and> (\<forall>T. \<not> AnnTyping [] t T)"
proof (cases "infer_type t")
  case None
  thus ?thesis using no_candidate_excludes_typing[OF assms] by simp
next
  case (Some T)
  from infer_type_returns_candidate[OF Some] assms show ?thesis by simp
qed

theorem FC_typechecker:
  "case infer_type t of Some T \<Rightarrow> AnnTyping [] t T | None \<Rightarrow> (\<forall>T. \<not> AnnTyping [] t T)"
  sorry

export_code infer_type checking SML

end
