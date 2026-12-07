Require Import Language.

Inductive erased_sort : sort -> Prop :=
| erased_Tm : forall a, erased_tm a -> erased_sort (Tm a)
| erased_Co : forall a b A, erased_tm a -> erased_tm b -> erased_tm A -> erased_sort (Co (Eq a b A)).

Definition erased_context : context -> Prop :=
  Forall (fun p => match p with (a,s) => erased_sort s end).

Definition Good (G : context) (D : available_props):=
  erased_context G /\
  forall c1 A B1 T1,
    binds c1 (Co (Eq A B1 T1)) G
    -> c1 `in` D
    -> exists C, Par G D A C /\ Par G D B1 C.

Definition AnnGood G D := Good (erase_context G) D.

Definition irrelevant G D (a : tm) :=
  (forall x A, binds x (Tm A) G -> x `notin` fv_tm_tm_tm (erase_tm a)) /\ AnnGood G D.

Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

Scheme tm_ind' := Induction for tm Sort Prop
  with brs_ind' := Induction for brs Sort Prop
  with co_ind' := Induction for co Sort Prop
  with constraint_ind' := Induction for constraint Sort Prop.
Combined Scheme tm_mutind from tm_ind', brs_ind', co_ind', constraint_ind'.

Scheme lc_tm_ind' := Induction for lc_tm Sort Prop
  with lc_brs_ind' := Induction for lc_brs Sort Prop
  with lc_co_ind' := Induction for lc_co Sort Prop
  with lc_constraint_ind' := Induction for lc_constraint Sort Prop.
Combined Scheme lc_mutind from lc_tm_ind', lc_brs_ind', lc_co_ind', lc_constraint_ind'.

Fixpoint subst_tm_tm (u:tm) (z:atom) (t : tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b n) => a_Var_b n
  | (a_Var_f x) => if x == z then u else a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (subst_tm_tm u z A) (subst_tm_tm u z b)
  | (a_UAbs rho b) => a_UAbs rho (subst_tm_tm u z b)
  | (a_App a rho b) => a_App (subst_tm_tm u z a) rho (subst_tm_tm u z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (subst_tm_tm u z A) (subst_tm_tm u z B)
  | (a_Conv a g) => a_Conv (subst_tm_tm u z a) (subst_tm_co u z g)
  | (a_CPi phi B) => a_CPi (subst_tm_constraint u z phi) (subst_tm_tm u z B)
  | (a_CAbs phi b) => a_CAbs (subst_tm_constraint u z phi) (subst_tm_tm u z b)
  | (a_UCAbs b) => a_UCAbs (subst_tm_tm u z b)
  | (a_CApp a g) => a_CApp (subst_tm_tm u z a) (subst_tm_co u z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (subst_tm_tm u z a) (subst_tm_brs u z brs5)
  end
with subst_tm_brs (u:tm) (z:atom) (t : brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (subst_tm_tm u z a) (subst_tm_brs u z brs5)
  end
with subst_tm_co (u:tm) (z:atom) (t : co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b n) => g_Var_b n
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (subst_tm_tm u z a) (subst_tm_tm u z b)
  | (g_Refl a) => g_Refl (subst_tm_tm u z a)
  | (g_Refl2 a b g) => g_Refl2 (subst_tm_tm u z a) (subst_tm_tm u z b) (subst_tm_co u z g)
  | (g_Sym g) => g_Sym (subst_tm_co u z g)
  | (g_Trans g1 g2) => g_Trans (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (subst_tm_co u z g1) rho (subst_tm_co u z g2)
  | (g_PiFst g) => g_PiFst (subst_tm_co u z g)
  | (g_CPiFst g) => g_CPiFst (subst_tm_co u z g)
  | (g_IsoSnd g) => g_IsoSnd (subst_tm_co u z g)
  | (g_PiSnd g1 g2) => g_PiSnd (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (subst_tm_co u z g1) (subst_tm_co u z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (subst_tm_co u z g1) (subst_tm_co u z g3) (subst_tm_co u z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (subst_tm_co u z g) (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (subst_tm_co u z g) (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_Cast g1 g2) => g_Cast (subst_tm_co u z g1) (subst_tm_co u z g2)
  | (g_EqCong g1 A g2) => g_EqCong (subst_tm_co u z g1) (subst_tm_tm u z A) (subst_tm_co u z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (subst_tm_constraint u z phi1) (subst_tm_constraint u z phi2) (subst_tm_co u z g)
  | (g_Eta a) => g_Eta (subst_tm_tm u z a)
  | (g_Left g g2) => g_Left (subst_tm_co u z g) (subst_tm_co u z g2)
  | (g_Right g g2) => g_Right (subst_tm_co u z g) (subst_tm_co u z g2)
  end
with subst_tm_constraint (u:tm) (z:atom) (t : constraint) {struct t} : constraint :=
  match t with
  | (Eq a b A) => Eq (subst_tm_tm u z a) (subst_tm_tm u z b) (subst_tm_tm u z A)
  end.

Fixpoint subst_co_tm (u:co) (z:atom) (t : tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b n) => a_Var_b n
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (subst_co_tm u z A) (subst_co_tm u z b)
  | (a_UAbs rho b) => a_UAbs rho (subst_co_tm u z b)
  | (a_App a rho b) => a_App (subst_co_tm u z a) rho (subst_co_tm u z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (subst_co_tm u z A) (subst_co_tm u z B)
  | (a_Conv a g) => a_Conv (subst_co_tm u z a) (subst_co_co u z g)
  | (a_CPi phi B) => a_CPi (subst_co_constraint u z phi) (subst_co_tm u z B)
  | (a_CAbs phi b) => a_CAbs (subst_co_constraint u z phi) (subst_co_tm u z b)
  | (a_UCAbs b) => a_UCAbs (subst_co_tm u z b)
  | (a_CApp a g) => a_CApp (subst_co_tm u z a) (subst_co_co u z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (subst_co_tm u z a) (subst_co_brs u z brs5)
  end
with subst_co_brs (u:co) (z:atom) (t : brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (subst_co_tm u z a) (subst_co_brs u z brs5)
  end
with subst_co_co (u:co) (z:atom) (t : co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b n) => g_Var_b n
  | (g_Var_f c) => if c == z then u else g_Var_f c
  | (g_Beta a b) => g_Beta (subst_co_tm u z a) (subst_co_tm u z b)
  | (g_Refl a) => g_Refl (subst_co_tm u z a)
  | (g_Refl2 a b g) => g_Refl2 (subst_co_tm u z a) (subst_co_tm u z b) (subst_co_co u z g)
  | (g_Sym g) => g_Sym (subst_co_co u z g)
  | (g_Trans g1 g2) => g_Trans (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (subst_co_co u z g1) rho (subst_co_co u z g2)
  | (g_PiFst g) => g_PiFst (subst_co_co u z g)
  | (g_CPiFst g) => g_CPiFst (subst_co_co u z g)
  | (g_IsoSnd g) => g_IsoSnd (subst_co_co u z g)
  | (g_PiSnd g1 g2) => g_PiSnd (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (subst_co_co u z g1) (subst_co_co u z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (subst_co_co u z g1) (subst_co_co u z g3) (subst_co_co u z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (subst_co_co u z g) (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (subst_co_co u z g) (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_Cast g1 g2) => g_Cast (subst_co_co u z g1) (subst_co_co u z g2)
  | (g_EqCong g1 A g2) => g_EqCong (subst_co_co u z g1) (subst_co_tm u z A) (subst_co_co u z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (subst_co_constraint u z phi1) (subst_co_constraint u z phi2) (subst_co_co u z g)
  | (g_Eta a) => g_Eta (subst_co_tm u z a)
  | (g_Left g g2) => g_Left (subst_co_co u z g) (subst_co_co u z g2)
  | (g_Right g g2) => g_Right (subst_co_co u z g) (subst_co_co u z g2)
  end
with subst_co_constraint (u:co) (z:atom) (t : constraint) {struct t} : constraint :=
  match t with
  | (Eq a b A) => Eq (subst_co_tm u z a) (subst_co_tm u z b) (subst_co_tm u z A)
  end.

Fixpoint close_tt_tm (k:nat) (z:atom) (t : tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b n) => if lt_dec n k then a_Var_b n else a_Var_b (S n)
  | (a_Var_f x) => if x == z then a_Var_b k else a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (close_tt_tm k z A) (close_tt_tm (S k) z b)
  | (a_UAbs rho b) => a_UAbs rho (close_tt_tm (S k) z b)
  | (a_App a rho b) => a_App (close_tt_tm k z a) rho (close_tt_tm k z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (close_tt_tm k z A) (close_tt_tm (S k) z B)
  | (a_Conv a g) => a_Conv (close_tt_tm k z a) (close_tt_co k z g)
  | (a_CPi phi B) => a_CPi (close_tt_constraint k z phi) (close_tt_tm k z B)
  | (a_CAbs phi b) => a_CAbs (close_tt_constraint k z phi) (close_tt_tm k z b)
  | (a_UCAbs b) => a_UCAbs (close_tt_tm k z b)
  | (a_CApp a g) => a_CApp (close_tt_tm k z a) (close_tt_co k z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (close_tt_tm k z a) (close_tt_brs k z brs5)
  end
with close_tt_brs (k:nat) (z:atom) (t : brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (close_tt_tm k z a) (close_tt_brs k z brs5)
  end
with close_tt_co (k:nat) (z:atom) (t : co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b n) => g_Var_b n
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (close_tt_tm k z a) (close_tt_tm k z b)
  | (g_Refl a) => g_Refl (close_tt_tm k z a)
  | (g_Refl2 a b g) => g_Refl2 (close_tt_tm k z a) (close_tt_tm k z b) (close_tt_co k z g)
  | (g_Sym g) => g_Sym (close_tt_co k z g)
  | (g_Trans g1 g2) => g_Trans (close_tt_co k z g1) (close_tt_co k z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (close_tt_co k z g1) (close_tt_co (S k) z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (close_tt_co k z g1) (close_tt_co (S k) z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (close_tt_co k z g1) rho (close_tt_co k z g2)
  | (g_PiFst g) => g_PiFst (close_tt_co k z g)
  | (g_CPiFst g) => g_CPiFst (close_tt_co k z g)
  | (g_IsoSnd g) => g_IsoSnd (close_tt_co k z g)
  | (g_PiSnd g1 g2) => g_PiSnd (close_tt_co k z g1) (close_tt_co k z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (close_tt_co k z g1) (close_tt_co k z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (close_tt_co k z g1) (close_tt_co k z g3) (close_tt_co k z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (close_tt_co k z g) (close_tt_co k z g1) (close_tt_co k z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (close_tt_co k z g) (close_tt_co k z g1) (close_tt_co k z g2)
  | (g_Cast g1 g2) => g_Cast (close_tt_co k z g1) (close_tt_co k z g2)
  | (g_EqCong g1 A g2) => g_EqCong (close_tt_co k z g1) (close_tt_tm k z A) (close_tt_co k z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (close_tt_constraint k z phi1) (close_tt_constraint k z phi2) (close_tt_co k z g)
  | (g_Eta a) => g_Eta (close_tt_tm k z a)
  | (g_Left g g2) => g_Left (close_tt_co k z g) (close_tt_co k z g2)
  | (g_Right g g2) => g_Right (close_tt_co k z g) (close_tt_co k z g2)
  end
with close_tt_constraint (k:nat) (z:atom) (t : constraint) {struct t} : constraint :=
  match t with
  | (Eq a b A) => Eq (close_tt_tm k z a) (close_tt_tm k z b) (close_tt_tm k z A)
  end.

Fixpoint close_tc_tm (k:nat) (z:atom) (t : tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b n) => a_Var_b n
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (close_tc_tm k z A) (close_tc_tm k z b)
  | (a_UAbs rho b) => a_UAbs rho (close_tc_tm k z b)
  | (a_App a rho b) => a_App (close_tc_tm k z a) rho (close_tc_tm k z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (close_tc_tm k z A) (close_tc_tm k z B)
  | (a_Conv a g) => a_Conv (close_tc_tm k z a) (close_tc_co k z g)
  | (a_CPi phi B) => a_CPi (close_tc_constraint k z phi) (close_tc_tm (S k) z B)
  | (a_CAbs phi b) => a_CAbs (close_tc_constraint k z phi) (close_tc_tm (S k) z b)
  | (a_UCAbs b) => a_UCAbs (close_tc_tm (S k) z b)
  | (a_CApp a g) => a_CApp (close_tc_tm k z a) (close_tc_co k z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (close_tc_tm k z a) (close_tc_brs k z brs5)
  end
with close_tc_brs (k:nat) (z:atom) (t : brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (close_tc_tm k z a) (close_tc_brs k z brs5)
  end
with close_tc_co (k:nat) (z:atom) (t : co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b n) => if lt_dec n k then g_Var_b n else g_Var_b (S n)
  | (g_Var_f c) => if c == z then g_Var_b k else g_Var_f c
  | (g_Beta a b) => g_Beta (close_tc_tm k z a) (close_tc_tm k z b)
  | (g_Refl a) => g_Refl (close_tc_tm k z a)
  | (g_Refl2 a b g) => g_Refl2 (close_tc_tm k z a) (close_tc_tm k z b) (close_tc_co k z g)
  | (g_Sym g) => g_Sym (close_tc_co k z g)
  | (g_Trans g1 g2) => g_Trans (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (close_tc_co k z g1) rho (close_tc_co k z g2)
  | (g_PiFst g) => g_PiFst (close_tc_co k z g)
  | (g_CPiFst g) => g_CPiFst (close_tc_co k z g)
  | (g_IsoSnd g) => g_IsoSnd (close_tc_co k z g)
  | (g_PiSnd g1 g2) => g_PiSnd (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (close_tc_co k z g1) (close_tc_co (S k) z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (close_tc_co k z g1) (close_tc_co (S k) z g3) (close_tc_co k z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (close_tc_co k z g) (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (close_tc_co k z g) (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_Cast g1 g2) => g_Cast (close_tc_co k z g1) (close_tc_co k z g2)
  | (g_EqCong g1 A g2) => g_EqCong (close_tc_co k z g1) (close_tc_tm k z A) (close_tc_co k z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (close_tc_constraint k z phi1) (close_tc_constraint k z phi2) (close_tc_co k z g)
  | (g_Eta a) => g_Eta (close_tc_tm k z a)
  | (g_Left g g2) => g_Left (close_tc_co k z g) (close_tc_co k z g2)
  | (g_Right g g2) => g_Right (close_tc_co k z g) (close_tc_co k z g2)
  end
with close_tc_constraint (k:nat) (z:atom) (t : constraint) {struct t} : constraint :=
  match t with
  | (Eq a b A) => Eq (close_tc_tm k z a) (close_tc_tm k z b) (close_tc_tm k z A)
  end.

Fixpoint fvc_tm  (t : tm) {struct t} : vars :=
  match t with
  | a_Star => {}
  | (a_Var_b n) => {}
  | (a_Var_f x) => {}
  | (a_Abs rho A b) => (fvc_tm A) \u (fvc_tm b)
  | (a_UAbs rho b) => (fvc_tm b)
  | (a_App a rho b) => (fvc_tm a) \u (fvc_tm b)
  | (a_Fam F) => {}
  | (a_Const T) => {}
  | (a_Pi rho A B) => (fvc_tm A) \u (fvc_tm B)
  | (a_Conv a g) => (fvc_tm a) \u (fvc_co g)
  | (a_CPi phi B) => (fvc_constraint phi) \u (fvc_tm B)
  | (a_CAbs phi b) => (fvc_constraint phi) \u (fvc_tm b)
  | (a_UCAbs b) => (fvc_tm b)
  | (a_CApp a g) => (fvc_tm a) \u (fvc_co g)
  | a_Bullet => {}
  | (a_DataCon K) => {}
  | (a_Case a brs5) => (fvc_tm a) \u (fvc_brs brs5)
  end
with fvc_brs  (t : brs) {struct t} : vars :=
  match t with
  | br_None => {}
  | (br_One K a brs5) => (fvc_tm a) \u (fvc_brs brs5)
  end
with fvc_co  (t : co) {struct t} : vars :=
  match t with
  | g_Triv => {}
  | (g_Var_b n) => {}
  | (g_Var_f c) => {{c}}
  | (g_Beta a b) => (fvc_tm a) \u (fvc_tm b)
  | (g_Refl a) => (fvc_tm a)
  | (g_Refl2 a b g) => (fvc_tm a) \u (fvc_tm b) \u (fvc_co g)
  | (g_Sym g) => (fvc_co g)
  | (g_Trans g1 g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_PiCong rho g1 g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_AbsCong rho g1 g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_AppCong g1 rho g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_PiFst g) => (fvc_co g)
  | (g_CPiFst g) => (fvc_co g)
  | (g_IsoSnd g) => (fvc_co g)
  | (g_PiSnd g1 g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_CPiCong g1 g3) => (fvc_co g1) \u (fvc_co g3)
  | (g_CAbsCong g1 g3 g4) => (fvc_co g1) \u (fvc_co g3) \u (fvc_co g4)
  | (g_CAppCong g g1 g2) => (fvc_co g) \u (fvc_co g1) \u (fvc_co g2)
  | (g_CPiSnd g g1 g2) => (fvc_co g) \u (fvc_co g1) \u (fvc_co g2)
  | (g_Cast g1 g2) => (fvc_co g1) \u (fvc_co g2)
  | (g_EqCong g1 A g2) => (fvc_co g1) \u (fvc_tm A) \u (fvc_co g2)
  | (g_IsoConv phi1 phi2 g) => (fvc_constraint phi1) \u (fvc_constraint phi2) \u (fvc_co g)
  | (g_Eta a) => (fvc_tm a)
  | (g_Left g g2) => (fvc_co g) \u (fvc_co g2)
  | (g_Right g g2) => (fvc_co g) \u (fvc_co g2)
  end
with fvc_constraint  (t : constraint) {struct t} : vars :=
  match t with
  | (Eq a b A) => (fvc_tm a) \u (fvc_tm b) \u (fvc_tm A)
  end.

Fixpoint degt_tm (k:nat) (t : tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b n) => n < k
  | (a_Var_f x) => True
  | (a_Abs rho A b) => (degt_tm k A) /\ (degt_tm (S k) b)
  | (a_UAbs rho b) => (degt_tm (S k) b)
  | (a_App a rho b) => (degt_tm k a) /\ (degt_tm k b)
  | (a_Fam F) => True
  | (a_Const T) => True
  | (a_Pi rho A B) => (degt_tm k A) /\ (degt_tm (S k) B)
  | (a_Conv a g) => (degt_tm k a) /\ (degt_co k g)
  | (a_CPi phi B) => (degt_constraint k phi) /\ (degt_tm k B)
  | (a_CAbs phi b) => (degt_constraint k phi) /\ (degt_tm k b)
  | (a_UCAbs b) => (degt_tm k b)
  | (a_CApp a g) => (degt_tm k a) /\ (degt_co k g)
  | a_Bullet => True
  | (a_DataCon K) => True
  | (a_Case a brs5) => (degt_tm k a) /\ (degt_brs k brs5)
  end
with degt_brs (k:nat) (t : brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One K a brs5) => (degt_tm k a) /\ (degt_brs k brs5)
  end
with degt_co (k:nat) (t : co) {struct t} : Prop :=
  match t with
  | g_Triv => True
  | (g_Var_b n) => True
  | (g_Var_f c) => True
  | (g_Beta a b) => (degt_tm k a) /\ (degt_tm k b)
  | (g_Refl a) => (degt_tm k a)
  | (g_Refl2 a b g) => (degt_tm k a) /\ (degt_tm k b) /\ (degt_co k g)
  | (g_Sym g) => (degt_co k g)
  | (g_Trans g1 g2) => (degt_co k g1) /\ (degt_co k g2)
  | (g_PiCong rho g1 g2) => (degt_co k g1) /\ (degt_co (S k) g2)
  | (g_AbsCong rho g1 g2) => (degt_co k g1) /\ (degt_co (S k) g2)
  | (g_AppCong g1 rho g2) => (degt_co k g1) /\ (degt_co k g2)
  | (g_PiFst g) => (degt_co k g)
  | (g_CPiFst g) => (degt_co k g)
  | (g_IsoSnd g) => (degt_co k g)
  | (g_PiSnd g1 g2) => (degt_co k g1) /\ (degt_co k g2)
  | (g_CPiCong g1 g3) => (degt_co k g1) /\ (degt_co k g3)
  | (g_CAbsCong g1 g3 g4) => (degt_co k g1) /\ (degt_co k g3) /\ (degt_co k g4)
  | (g_CAppCong g g1 g2) => (degt_co k g) /\ (degt_co k g1) /\ (degt_co k g2)
  | (g_CPiSnd g g1 g2) => (degt_co k g) /\ (degt_co k g1) /\ (degt_co k g2)
  | (g_Cast g1 g2) => (degt_co k g1) /\ (degt_co k g2)
  | (g_EqCong g1 A g2) => (degt_co k g1) /\ (degt_tm k A) /\ (degt_co k g2)
  | (g_IsoConv phi1 phi2 g) => (degt_constraint k phi1) /\ (degt_constraint k phi2) /\ (degt_co k g)
  | (g_Eta a) => (degt_tm k a)
  | (g_Left g g2) => (degt_co k g) /\ (degt_co k g2)
  | (g_Right g g2) => (degt_co k g) /\ (degt_co k g2)
  end
with degt_constraint (k:nat) (t : constraint) {struct t} : Prop :=
  match t with
  | (Eq a b A) => (degt_tm k a) /\ (degt_tm k b) /\ (degt_tm k A)
  end.

Fixpoint degc_tm (k:nat) (t : tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b n) => True
  | (a_Var_f x) => True
  | (a_Abs rho A b) => (degc_tm k A) /\ (degc_tm k b)
  | (a_UAbs rho b) => (degc_tm k b)
  | (a_App a rho b) => (degc_tm k a) /\ (degc_tm k b)
  | (a_Fam F) => True
  | (a_Const T) => True
  | (a_Pi rho A B) => (degc_tm k A) /\ (degc_tm k B)
  | (a_Conv a g) => (degc_tm k a) /\ (degc_co k g)
  | (a_CPi phi B) => (degc_constraint k phi) /\ (degc_tm (S k) B)
  | (a_CAbs phi b) => (degc_constraint k phi) /\ (degc_tm (S k) b)
  | (a_UCAbs b) => (degc_tm (S k) b)
  | (a_CApp a g) => (degc_tm k a) /\ (degc_co k g)
  | a_Bullet => True
  | (a_DataCon K) => True
  | (a_Case a brs5) => (degc_tm k a) /\ (degc_brs k brs5)
  end
with degc_brs (k:nat) (t : brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One K a brs5) => (degc_tm k a) /\ (degc_brs k brs5)
  end
with degc_co (k:nat) (t : co) {struct t} : Prop :=
  match t with
  | g_Triv => True
  | (g_Var_b n) => n < k
  | (g_Var_f c) => True
  | (g_Beta a b) => (degc_tm k a) /\ (degc_tm k b)
  | (g_Refl a) => (degc_tm k a)
  | (g_Refl2 a b g) => (degc_tm k a) /\ (degc_tm k b) /\ (degc_co k g)
  | (g_Sym g) => (degc_co k g)
  | (g_Trans g1 g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_PiCong rho g1 g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_AbsCong rho g1 g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_AppCong g1 rho g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_PiFst g) => (degc_co k g)
  | (g_CPiFst g) => (degc_co k g)
  | (g_IsoSnd g) => (degc_co k g)
  | (g_PiSnd g1 g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_CPiCong g1 g3) => (degc_co k g1) /\ (degc_co (S k) g3)
  | (g_CAbsCong g1 g3 g4) => (degc_co k g1) /\ (degc_co (S k) g3) /\ (degc_co k g4)
  | (g_CAppCong g g1 g2) => (degc_co k g) /\ (degc_co k g1) /\ (degc_co k g2)
  | (g_CPiSnd g g1 g2) => (degc_co k g) /\ (degc_co k g1) /\ (degc_co k g2)
  | (g_Cast g1 g2) => (degc_co k g1) /\ (degc_co k g2)
  | (g_EqCong g1 A g2) => (degc_co k g1) /\ (degc_tm k A) /\ (degc_co k g2)
  | (g_IsoConv phi1 phi2 g) => (degc_constraint k phi1) /\ (degc_constraint k phi2) /\ (degc_co k g)
  | (g_Eta a) => (degc_tm k a)
  | (g_Left g g2) => (degc_co k g) /\ (degc_co k g2)
  | (g_Right g g2) => (degc_co k g) /\ (degc_co k g2)
  end
with degc_constraint (k:nat) (t : constraint) {struct t} : Prop :=
  match t with
  | (Eq a b A) => (degc_tm k a) /\ (degc_tm k b) /\ (degc_tm k A)
  end.

Fixpoint size_tm  (t : tm) {struct t} : nat :=
  match t with
  | a_Star => 1
  | (a_Var_b n) => 1
  | (a_Var_f x) => 1
  | (a_Abs rho A b) => 1 + (size_tm A) + (size_tm b)
  | (a_UAbs rho b) => 1 + (size_tm b)
  | (a_App a rho b) => 1 + (size_tm a) + (size_tm b)
  | (a_Fam F) => 1
  | (a_Const T) => 1
  | (a_Pi rho A B) => 1 + (size_tm A) + (size_tm B)
  | (a_Conv a g) => 1 + (size_tm a) + (size_co g)
  | (a_CPi phi B) => 1 + (size_constraint phi) + (size_tm B)
  | (a_CAbs phi b) => 1 + (size_constraint phi) + (size_tm b)
  | (a_UCAbs b) => 1 + (size_tm b)
  | (a_CApp a g) => 1 + (size_tm a) + (size_co g)
  | a_Bullet => 1
  | (a_DataCon K) => 1
  | (a_Case a brs5) => 1 + (size_tm a) + (size_brs brs5)
  end
with size_brs  (t : brs) {struct t} : nat :=
  match t with
  | br_None => 1
  | (br_One K a brs5) => 1 + (size_tm a) + (size_brs brs5)
  end
with size_co  (t : co) {struct t} : nat :=
  match t with
  | g_Triv => 1
  | (g_Var_b n) => 1
  | (g_Var_f c) => 1
  | (g_Beta a b) => 1 + (size_tm a) + (size_tm b)
  | (g_Refl a) => 1 + (size_tm a)
  | (g_Refl2 a b g) => 1 + (size_tm a) + (size_tm b) + (size_co g)
  | (g_Sym g) => 1 + (size_co g)
  | (g_Trans g1 g2) => 1 + (size_co g1) + (size_co g2)
  | (g_PiCong rho g1 g2) => 1 + (size_co g1) + (size_co g2)
  | (g_AbsCong rho g1 g2) => 1 + (size_co g1) + (size_co g2)
  | (g_AppCong g1 rho g2) => 1 + (size_co g1) + (size_co g2)
  | (g_PiFst g) => 1 + (size_co g)
  | (g_CPiFst g) => 1 + (size_co g)
  | (g_IsoSnd g) => 1 + (size_co g)
  | (g_PiSnd g1 g2) => 1 + (size_co g1) + (size_co g2)
  | (g_CPiCong g1 g3) => 1 + (size_co g1) + (size_co g3)
  | (g_CAbsCong g1 g3 g4) => 1 + (size_co g1) + (size_co g3) + (size_co g4)
  | (g_CAppCong g g1 g2) => 1 + (size_co g) + (size_co g1) + (size_co g2)
  | (g_CPiSnd g g1 g2) => 1 + (size_co g) + (size_co g1) + (size_co g2)
  | (g_Cast g1 g2) => 1 + (size_co g1) + (size_co g2)
  | (g_EqCong g1 A g2) => 1 + (size_co g1) + (size_tm A) + (size_co g2)
  | (g_IsoConv phi1 phi2 g) => 1 + (size_constraint phi1) + (size_constraint phi2) + (size_co g)
  | (g_Eta a) => 1 + (size_tm a)
  | (g_Left g g2) => 1 + (size_co g) + (size_co g2)
  | (g_Right g g2) => 1 + (size_co g) + (size_co g2)
  end
with size_constraint  (t : constraint) {struct t} : nat :=
  match t with
  | (Eq a b A) => 1 + (size_tm a) + (size_tm b) + (size_tm A)
  end.

Arguments lt_eq_lt_dec : simpl never.
Arguments lt_dec : simpl never.

Ltac dsplit := repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  | |- _ /\ _ => split
  end.

Ltac var_cases1 := repeat match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | |- context [if ?t then _ else _] => destruct t
  | H : context [if ?t then _ else _] |- _ => destruct t
  end; subst; simpl in *.
Ltac var_cases := var_cases1; var_cases1.

Ltac mut := apply tm_mutind; simpl; intros; dsplit; var_cases; simpl in *;
  try solve [f_equal; eauto; lia | eauto; lia | intuition (eauto; lia) | exfalso; lia].

(** degrees *)
Lemma deg_mono :
  (forall t k k', degt_tm k t -> k <= k' -> degt_tm k' t) /\
  (forall t k k', degt_brs k t -> k <= k' -> degt_brs k' t) /\
  (forall t k k', degt_co k t -> k <= k' -> degt_co k' t) /\
  (forall t k k', degt_constraint k t -> k <= k' -> degt_constraint k' t).
Proof. mut; intuition (eauto with arith; try lia). Qed.

Lemma degc_mono :
  (forall t k k', degc_tm k t -> k <= k' -> degc_tm k' t) /\
  (forall t k k', degc_brs k t -> k <= k' -> degc_brs k' t) /\
  (forall t k k', degc_co k t -> k <= k' -> degc_co k' t) /\
  (forall t k k', degc_constraint k t -> k <= k' -> degc_constraint k' t).
Proof. mut; intuition (eauto with arith; try lia). Qed.

Lemma open_degt :
  (forall t k u, degt_tm k t -> open_tm_wrt_tm_rec k u t = t) /\
  (forall t k u, degt_brs k t -> open_brs_wrt_tm_rec k u t = t) /\
  (forall t k u, degt_co k t -> open_co_wrt_tm_rec k u t = t) /\
  (forall t k u, degt_constraint k t -> open_constraint_wrt_tm_rec k u t = t).
Proof. mut. Qed.

Lemma open_degc :
  (forall t k u, degc_tm k t -> open_tm_wrt_co_rec k u t = t) /\
  (forall t k u, degc_brs k t -> open_brs_wrt_co_rec k u t = t) /\
  (forall t k u, degc_co k t -> open_co_wrt_co_rec k u t = t) /\
  (forall t k u, degc_constraint k t -> open_constraint_wrt_co_rec k u t = t).
Proof. mut. Qed.

Lemma degt_open_inv :
  (forall t k u, degt_tm k (open_tm_wrt_tm_rec k u t) -> degt_tm (S k) t) /\
  (forall t k u, degt_brs k (open_brs_wrt_tm_rec k u t) -> degt_brs (S k) t) /\
  (forall t k u, degt_co k (open_co_wrt_tm_rec k u t) -> degt_co (S k) t) /\
  (forall t k u, degt_constraint k (open_constraint_wrt_tm_rec k u t) -> degt_constraint (S k) t).
Proof. mut. Qed.

Lemma degc_open_inv :
  (forall t k u, degc_tm k (open_tm_wrt_co_rec k u t) -> degc_tm (S k) t) /\
  (forall t k u, degc_brs k (open_brs_wrt_co_rec k u t) -> degc_brs (S k) t) /\
  (forall t k u, degc_co k (open_co_wrt_co_rec k u t) -> degc_co (S k) t) /\
  (forall t k u, degc_constraint k (open_constraint_wrt_co_rec k u t) -> degc_constraint (S k) t).
Proof. mut. Qed.

Lemma degc_OT_inv :
  (forall t n k u, degc_tm n (open_tm_wrt_tm_rec k u t) -> degc_tm n t) /\
  (forall t n k u, degc_brs n (open_brs_wrt_tm_rec k u t) -> degc_brs n t) /\
  (forall t n k u, degc_co n (open_co_wrt_tm_rec k u t) -> degc_co n t) /\
  (forall t n k u, degc_constraint n (open_constraint_wrt_tm_rec k u t) -> degc_constraint n t).
Proof. mut. Qed.

Lemma degt_OC_inv :
  (forall t n k u, degt_tm n (open_tm_wrt_co_rec k u t) -> degt_tm n t) /\
  (forall t n k u, degt_brs n (open_brs_wrt_co_rec k u t) -> degt_brs n t) /\
  (forall t n k u, degt_co n (open_co_wrt_co_rec k u t) -> degt_co n t) /\
  (forall t n k u, degt_constraint n (open_constraint_wrt_co_rec k u t) -> degt_constraint n t).
Proof. mut. Qed.

Lemma degt_open :
  (forall t k u, degt_tm (S k) t -> degt_tm k u -> degt_tm k (open_tm_wrt_tm_rec k u t)) /\
  (forall t k u, degt_brs (S k) t -> degt_tm k u -> degt_brs k (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, degt_co (S k) t -> degt_tm k u -> degt_co k (open_co_wrt_tm_rec k u t)) /\
  (forall t k u, degt_constraint (S k) t -> degt_tm k u -> degt_constraint k (open_constraint_wrt_tm_rec k u t)).
Proof. mut; intuition (eauto using (proj1 deg_mono) with arith; try lia). Qed.

Lemma degc_open :
  (forall t k u, degc_tm (S k) t -> degc_co k u -> degc_tm k (open_tm_wrt_co_rec k u t)) /\
  (forall t k u, degc_brs (S k) t -> degc_co k u -> degc_brs k (open_brs_wrt_co_rec k u t)) /\
  (forall t k u, degc_co (S k) t -> degc_co k u -> degc_co k (open_co_wrt_co_rec k u t)) /\
  (forall t k u, degc_constraint (S k) t -> degc_co k u -> degc_constraint k (open_constraint_wrt_co_rec k u t)).
Proof. mut; intuition (eauto using (proj1 (proj2 (proj2 degc_mono))) with arith; try lia). Qed.

Lemma degc_OT :
  (forall t n k u, degc_tm n t -> degc_tm n u -> degc_tm n (open_tm_wrt_tm_rec k u t)) /\
  (forall t n k u, degc_brs n t -> degc_tm n u -> degc_brs n (open_brs_wrt_tm_rec k u t)) /\
  (forall t n k u, degc_co n t -> degc_tm n u -> degc_co n (open_co_wrt_tm_rec k u t)) /\
  (forall t n k u, degc_constraint n t -> degc_tm n u -> degc_constraint n (open_constraint_wrt_tm_rec k u t)).
Proof. mut; intuition (eauto using (proj1 degc_mono) with arith; try lia). Qed.

Lemma degt_OC :
  (forall t n k u, degt_tm n t -> degt_co n u -> degt_tm n (open_tm_wrt_co_rec k u t)) /\
  (forall t n k u, degt_brs n t -> degt_co n u -> degt_brs n (open_brs_wrt_co_rec k u t)) /\
  (forall t n k u, degt_co n t -> degt_co n u -> degt_co n (open_co_wrt_co_rec k u t)) /\
  (forall t n k u, degt_constraint n t -> degt_co n u -> degt_constraint n (open_constraint_wrt_co_rec k u t)).
Proof. mut; intuition (eauto using (proj1 (proj2 (proj2 deg_mono))) with arith; try lia). Qed.
Definition deg_mono_tm := proj1 deg_mono.
Definition deg_mono_brs := proj1 (proj2 deg_mono).
Definition deg_mono_co := proj1 (proj2 (proj2 deg_mono)).
Definition deg_mono_constraint := proj2 (proj2 (proj2 deg_mono)).
Definition degc_mono_tm := proj1 degc_mono.
Definition degc_mono_brs := proj1 (proj2 degc_mono).
Definition degc_mono_co := proj1 (proj2 (proj2 degc_mono)).
Definition degc_mono_constraint := proj2 (proj2 (proj2 degc_mono)).
Definition open_degt_tm := proj1 open_degt.
Definition open_degt_brs := proj1 (proj2 open_degt).
Definition open_degt_co := proj1 (proj2 (proj2 open_degt)).
Definition open_degt_constraint := proj2 (proj2 (proj2 open_degt)).
Definition open_degc_tm := proj1 open_degc.
Definition open_degc_brs := proj1 (proj2 open_degc).
Definition open_degc_co := proj1 (proj2 (proj2 open_degc)).
Definition open_degc_constraint := proj2 (proj2 (proj2 open_degc)).
Definition degt_open_inv_tm := proj1 degt_open_inv.
Definition degt_open_inv_brs := proj1 (proj2 degt_open_inv).
Definition degt_open_inv_co := proj1 (proj2 (proj2 degt_open_inv)).
Definition degt_open_inv_constraint := proj2 (proj2 (proj2 degt_open_inv)).
Definition degc_open_inv_tm := proj1 degc_open_inv.
Definition degc_open_inv_brs := proj1 (proj2 degc_open_inv).
Definition degc_open_inv_co := proj1 (proj2 (proj2 degc_open_inv)).
Definition degc_open_inv_constraint := proj2 (proj2 (proj2 degc_open_inv)).
Definition degc_OT_inv_tm := proj1 degc_OT_inv.
Definition degc_OT_inv_brs := proj1 (proj2 degc_OT_inv).
Definition degc_OT_inv_co := proj1 (proj2 (proj2 degc_OT_inv)).
Definition degc_OT_inv_constraint := proj2 (proj2 (proj2 degc_OT_inv)).
Definition degt_OC_inv_tm := proj1 degt_OC_inv.
Definition degt_OC_inv_brs := proj1 (proj2 degt_OC_inv).
Definition degt_OC_inv_co := proj1 (proj2 (proj2 degt_OC_inv)).
Definition degt_OC_inv_constraint := proj2 (proj2 (proj2 degt_OC_inv)).
Definition degt_open_tm := proj1 degt_open.
Definition degt_open_brs := proj1 (proj2 degt_open).
Definition degt_open_co := proj1 (proj2 (proj2 degt_open)).
Definition degt_open_constraint := proj2 (proj2 (proj2 degt_open)).
Definition degc_open_tm := proj1 degc_open.
Definition degc_open_brs := proj1 (proj2 degc_open).
Definition degc_open_co := proj1 (proj2 (proj2 degc_open)).
Definition degc_open_constraint := proj2 (proj2 (proj2 degc_open)).
Definition degc_OT_tm := proj1 degc_OT.
Definition degc_OT_brs := proj1 (proj2 degc_OT).
Definition degc_OT_co := proj1 (proj2 (proj2 degc_OT)).
Definition degc_OT_constraint := proj2 (proj2 (proj2 degc_OT)).
Definition degt_OC_tm := proj1 degt_OC.
Definition degt_OC_brs := proj1 (proj2 degt_OC).
Definition degt_OC_co := proj1 (proj2 (proj2 degt_OC)).
Definition degt_OC_constraint := proj2 (proj2 (proj2 degt_OC)).

#[export] Hint Constructors lc_tm lc_co lc_brs lc_constraint : core.

Definition some_atom : atom := proj1_sig (atom_fresh empty).

Lemma lc_deg :
  (forall t, lc_tm t -> degt_tm 0 t /\ degc_tm 0 t) /\
  (forall t, lc_brs t -> degt_brs 0 t /\ degc_brs 0 t) /\
  (forall t, lc_co t -> degt_co 0 t /\ degc_co 0 t) /\
  (forall t, lc_constraint t -> degt_constraint 0 t /\ degc_constraint 0 t).
Proof.
  apply lc_mutind; simpl; intros; dsplit; auto;
  unfold open_tm_wrt_tm, open_co_wrt_tm, open_tm_wrt_co, open_co_wrt_co in *;
  repeat match goal with
   | H : forall _ : _, _ /\ _ |- _ =>
       let h1 := fresh in let h2 := fresh in
       destruct (H some_atom) as [h1 h2]; clear H
   end;
  repeat split; auto;
  eauto using degt_open_inv_tm, degc_OT_inv_tm, degt_open_inv_co, degc_OT_inv_co,
    degc_open_inv_tm, degt_OC_inv_tm, degc_open_inv_co, degt_OC_inv_co.
Qed.

Lemma size_open_var :
  (forall t k x, size_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = size_tm t) /\
  (forall t k x, size_brs (open_brs_wrt_tm_rec k (a_Var_f x) t) = size_brs t) /\
  (forall t k x, size_co (open_co_wrt_tm_rec k (a_Var_f x) t) = size_co t) /\
  (forall t k x, size_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) t) = size_constraint t).
Proof. mut. Qed.
Lemma size_openc_var :
  (forall t k x, size_tm (open_tm_wrt_co_rec k (g_Var_f x) t) = size_tm t) /\
  (forall t k x, size_brs (open_brs_wrt_co_rec k (g_Var_f x) t) = size_brs t) /\
  (forall t k x, size_co (open_co_wrt_co_rec k (g_Var_f x) t) = size_co t) /\
  (forall t k x, size_constraint (open_constraint_wrt_co_rec k (g_Var_f x) t) = size_constraint t).
Proof. mut. Qed.
Definition size_open_var_tm := proj1 size_open_var.
Definition size_open_var_brs := proj1 (proj2 size_open_var).
Definition size_open_var_co := proj1 (proj2 (proj2 size_open_var)).
Definition size_open_var_constraint := proj2 (proj2 (proj2 size_open_var)).
Definition size_openc_var_tm := proj1 size_openc_var.
Definition size_openc_var_brs := proj1 (proj2 size_openc_var).
Definition size_openc_var_co := proj1 (proj2 (proj2 size_openc_var)).
Definition size_openc_var_constraint := proj2 (proj2 (proj2 size_openc_var)).

Lemma deg_lc_size : forall n,
  (forall t, size_tm t <= n -> degt_tm 0 t -> degc_tm 0 t -> lc_tm t) /\
  (forall t, size_brs t <= n -> degt_brs 0 t -> degc_brs 0 t -> lc_brs t) /\
  (forall t, size_co t <= n -> degt_co 0 t -> degc_co 0 t -> lc_co t) /\
  (forall t, size_constraint t <= n -> degt_constraint 0 t -> degc_constraint 0 t -> lc_constraint t).
Proof.
  induction n.
  - repeat split; intros t; destruct t; simpl; intros; lia.
  - destruct IHn as (IH1 & IH2 & IH3 & IH4).
    repeat split; intros t; destruct t; simpl; intros; dsplit;
    try lia; constructor;
    try (intros; unfold open_tm_wrt_tm, open_co_wrt_tm, open_tm_wrt_co, open_co_wrt_co);
    first [ apply IH1 | apply IH2 | apply IH3 | apply IH4 ];
    try rewrite size_open_var_tm; try rewrite size_open_var_co;
    try rewrite size_openc_var_tm; try rewrite size_openc_var_co;
    try lia;
    first [apply degt_open_tm | apply degt_open_co | apply degc_open_tm | apply degc_open_co
          | apply degc_OT_tm | apply degc_OT_co | apply degt_OC_tm | apply degt_OC_co | idtac]; simpl; auto.
Qed.

Lemma deg_lc_tm : forall t, degt_tm 0 t -> degc_tm 0 t -> lc_tm t.
Proof. intros. eapply (deg_lc_size (size_tm t)); eauto. Qed.
Lemma deg_lc_co : forall t, degt_co 0 t -> degc_co 0 t -> lc_co t.
Proof. intros. eapply (deg_lc_size (size_co t)); eauto. Qed.
Lemma deg_lc_brs : forall t, degt_brs 0 t -> degc_brs 0 t -> lc_brs t.
Proof. intros. eapply (deg_lc_size (size_brs t)); eauto. Qed.
Lemma deg_lc_constraint : forall t, degt_constraint 0 t -> degc_constraint 0 t -> lc_constraint t.
Proof. intros. eapply (deg_lc_size (size_constraint t)); eauto. Qed.

(** lc terms are invariant under opening *)
Lemma lc_open_id_tm : forall t k u, lc_tm t -> open_tm_wrt_tm_rec k u t = t.
Proof. intros. apply open_degt_tm. eapply deg_mono_tm. apply lc_deg; auto. lia. Qed.
Lemma lc_open_id_co : forall t k u, lc_co t -> open_co_wrt_tm_rec k u t = t.
Proof. intros. apply open_degt_co. eapply deg_mono_co. apply lc_deg; auto. lia. Qed.
Lemma lc_open_id_brs : forall t k u, lc_brs t -> open_brs_wrt_tm_rec k u t = t.
Proof. intros. apply open_degt_brs. eapply deg_mono_brs. apply lc_deg; auto. lia. Qed.
Lemma lc_open_id_constraint : forall t k u, lc_constraint t -> open_constraint_wrt_tm_rec k u t = t.
Proof. intros. apply open_degt_constraint. eapply deg_mono_constraint. apply lc_deg; auto. lia. Qed.
Lemma lc_openc_id_tm : forall t k u, lc_tm t -> open_tm_wrt_co_rec k u t = t.
Proof. intros. apply open_degc_tm. eapply degc_mono_tm. apply lc_deg; auto. lia. Qed.
Lemma lc_openc_id_co : forall t k u, lc_co t -> open_co_wrt_co_rec k u t = t.
Proof. intros. apply open_degc_co. eapply degc_mono_co. apply lc_deg; auto. lia. Qed.
Lemma lc_openc_id_brs : forall t k u, lc_brs t -> open_brs_wrt_co_rec k u t = t.
Proof. intros. apply open_degc_brs. eapply degc_mono_brs. apply lc_deg; auto. lia. Qed.
Lemma lc_openc_id_constraint : forall t k u, lc_constraint t -> open_constraint_wrt_co_rec k u t = t.
Proof. intros. apply open_degc_constraint. eapply degc_mono_constraint. apply lc_deg; auto. lia. Qed.

(** bodies *)
Lemma lc_body_tm_tm : forall b x u, lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm u ->
  lc_tm (open_tm_wrt_tm b u).
Proof.
  intros. apply lc_deg in H. apply lc_deg in H0. dsplit.
  apply deg_lc_tm. apply degt_open_tm; auto. eapply degt_open_inv_tm; eauto.
  apply degc_OT_tm; eauto. eapply degc_OT_inv_tm; eauto.
Qed.
Lemma lc_body_co_tm : forall b x u, lc_co (open_co_wrt_tm b (a_Var_f x)) -> lc_tm u ->
  lc_co (open_co_wrt_tm b u).
Proof.
  intros. apply lc_deg in H. apply lc_deg in H0. dsplit.
  apply deg_lc_co. apply degt_open_co; auto. eapply degt_open_inv_co; eauto.
  apply degc_OT_co; eauto. eapply degc_OT_inv_co; eauto.
Qed.
Lemma lc_body_tm_co : forall b x u, lc_tm (open_tm_wrt_co b (g_Var_f x)) -> lc_co u ->
  lc_tm (open_tm_wrt_co b u).
Proof.
  intros. apply lc_deg in H. apply lc_deg in H0. dsplit.
  apply deg_lc_tm. apply degt_OC_tm; eauto. eapply degt_OC_inv_tm; eauto.
  apply degc_open_tm; auto. eapply degc_open_inv_tm; eauto.
Qed.
Lemma lc_body_co_co : forall b x u, lc_co (open_co_wrt_co b (g_Var_f x)) -> lc_co u ->
  lc_co (open_co_wrt_co b u).
Proof.
  intros. apply lc_deg in H. apply lc_deg in H0. dsplit.
  apply deg_lc_co. apply degt_OC_co; eauto. eapply degt_OC_inv_co; eauto.
  apply degc_open_co; auto. eapply degc_open_inv_co; eauto.
Qed.

Lemma lc_open_Abs : forall rho A b u, lc_tm (a_Abs rho A b) -> lc_tm u -> lc_tm (open_tm_wrt_tm b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_tm; eauto. Unshelve. exact some_atom. Qed.
Lemma lc_open_UAbs : forall rho b u, lc_tm (a_UAbs rho b) -> lc_tm u -> lc_tm (open_tm_wrt_tm b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_tm; eauto. Unshelve. exact some_atom. Qed.
Lemma lc_open_Pi : forall rho A b u, lc_tm (a_Pi rho A b) -> lc_tm u -> lc_tm (open_tm_wrt_tm b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_tm; eauto. Unshelve. exact some_atom. Qed.
Lemma lc_open_CPi : forall phi b u, lc_tm (a_CPi phi b) -> lc_co u -> lc_tm (open_tm_wrt_co b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_co; eauto. Unshelve. exact some_atom. Qed.
Lemma lc_open_CAbs : forall phi b u, lc_tm (a_CAbs phi b) -> lc_co u -> lc_tm (open_tm_wrt_co b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_co; eauto. Unshelve. exact some_atom. Qed.
Lemma lc_open_UCAbs : forall b u, lc_tm (a_UCAbs b) -> lc_co u -> lc_tm (open_tm_wrt_co b u).
Proof. intros. inversion H; subst. eapply lc_body_tm_co; eauto. Unshelve. exact some_atom. Qed.

Lemma lc_Abs_ex : forall rho A b x, lc_tm A -> lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm (a_Abs rho A b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_tm; eauto. Qed.
Lemma lc_UAbs_ex : forall rho b x, lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm (a_UAbs rho b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_tm; eauto. Qed.
Lemma lc_Pi_ex : forall rho A b x, lc_tm A -> lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm (a_Pi rho A b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_tm; eauto. Qed.
Lemma lc_CPi_ex : forall phi b x, lc_constraint phi -> lc_tm (open_tm_wrt_co b (g_Var_f x)) -> lc_tm (a_CPi phi b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_co; eauto. Qed.
Lemma lc_CAbs_ex : forall phi b x, lc_constraint phi -> lc_tm (open_tm_wrt_co b (g_Var_f x)) -> lc_tm (a_CAbs phi b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_co; eauto. Qed.
Lemma lc_UCAbs_ex : forall b x, lc_tm (open_tm_wrt_co b (g_Var_f x)) -> lc_tm (a_UCAbs b).
Proof. intros. constructor; auto. intros. eapply lc_body_tm_co; eauto. Qed.
Lemma lc_PiCong_ex : forall rho g1 g2 x, lc_co g1 -> lc_co (open_co_wrt_tm g2 (a_Var_f x)) -> lc_co (g_PiCong rho g1 g2).
Proof. intros. constructor; auto. intros. eapply lc_body_co_tm; eauto. Qed.
Lemma lc_AbsCong_ex : forall rho g1 g2 x, lc_co g1 -> lc_co (open_co_wrt_tm g2 (a_Var_f x)) -> lc_co (g_AbsCong rho g1 g2).
Proof. intros. constructor; auto. intros. eapply lc_body_co_tm; eauto. Qed.
Lemma lc_CPiCong_ex : forall g1 g3 x, lc_co g1 -> lc_co (open_co_wrt_co g3 (g_Var_f x)) -> lc_co (g_CPiCong g1 g3).
Proof. intros. constructor; auto. intros. eapply lc_body_co_co; eauto. Qed.
Lemma lc_CAbsCong_ex : forall g1 g3 g4 x, lc_co g1 -> lc_co (open_co_wrt_co g3 (g_Var_f x)) -> lc_co g4 -> lc_co (g_CAbsCong g1 g3 g4).
Proof. intros. constructor; auto. intros. eapply lc_body_co_co; eauto. Qed.
(** ** substitution *)
Ltac inst_ih k u := repeat match goal with
  | H : forall (_ : nat) (_ : ?T), _ |- _ =>
      let h1 := fresh "IH" in let h2 := fresh "IH" in
      pose proof (H k u) as h1; pose proof (H (S k) u) as h2; clear H
  end.

Lemma subst_fresh :
  (forall t u z, z `notin` fv_tm_tm_tm t -> subst_tm_tm u z t = t) /\
  (forall t u z, z `notin` fv_tm_tm_brs t -> subst_tm_brs u z t = t) /\
  (forall t u z, z `notin` fv_tm_tm_co t -> subst_tm_co u z t = t) /\
  (forall t u z, z `notin` fv_tm_tm_constraint t -> subst_tm_constraint u z t = t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto. Qed.
Lemma substc_fresh :
  (forall t u z, z `notin` fvc_tm t -> subst_co_tm u z t = t) /\
  (forall t u z, z `notin` fvc_brs t -> subst_co_brs u z t = t) /\
  (forall t u z, z `notin` fvc_co t -> subst_co_co u z t = t) /\
  (forall t u z, z `notin` fvc_constraint t -> subst_co_constraint u z t = t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto. Qed.
Definition subst_fresh_tm := proj1 subst_fresh.
Definition subst_fresh_brs := proj1 (proj2 subst_fresh).
Definition subst_fresh_co := proj1 (proj2 (proj2 subst_fresh)).
Definition subst_fresh_constraint := proj2 (proj2 (proj2 subst_fresh)).
Definition substc_fresh_tm := proj1 substc_fresh.
Definition substc_fresh_brs := proj1 (proj2 substc_fresh).
Definition substc_fresh_co := proj1 (proj2 (proj2 substc_fresh)).
Definition substc_fresh_constraint := proj2 (proj2 (proj2 substc_fresh)).

Lemma subst_open :
  (forall t k v u z, lc_tm u -> subst_tm_tm u z (open_tm_wrt_tm_rec k v t) =
     open_tm_wrt_tm_rec k (subst_tm_tm u z v) (subst_tm_tm u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_brs u z (open_brs_wrt_tm_rec k v t) =
     open_brs_wrt_tm_rec k (subst_tm_tm u z v) (subst_tm_brs u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_co u z (open_co_wrt_tm_rec k v t) =
     open_co_wrt_tm_rec k (subst_tm_tm u z v) (subst_tm_co u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_constraint u z (open_constraint_wrt_tm_rec k v t) =
     open_constraint_wrt_tm_rec k (subst_tm_tm u z v) (subst_tm_constraint u z t)).
Proof. mut; try (rewrite lc_open_id_tm; auto). Qed.
Lemma subst_openc :
  (forall t k v u z, lc_tm u -> subst_tm_tm u z (open_tm_wrt_co_rec k v t) =
     open_tm_wrt_co_rec k (subst_tm_co u z v) (subst_tm_tm u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_brs u z (open_brs_wrt_co_rec k v t) =
     open_brs_wrt_co_rec k (subst_tm_co u z v) (subst_tm_brs u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_co u z (open_co_wrt_co_rec k v t) =
     open_co_wrt_co_rec k (subst_tm_co u z v) (subst_tm_co u z t)) /\
  (forall t k v u z, lc_tm u -> subst_tm_constraint u z (open_constraint_wrt_co_rec k v t) =
     open_constraint_wrt_co_rec k (subst_tm_co u z v) (subst_tm_constraint u z t)).
Proof. mut; try (rewrite lc_openc_id_tm; auto). Qed.
Lemma substc_open :
  (forall t k v u z, lc_co u -> subst_co_tm u z (open_tm_wrt_tm_rec k v t) =
     open_tm_wrt_tm_rec k (subst_co_tm u z v) (subst_co_tm u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_brs u z (open_brs_wrt_tm_rec k v t) =
     open_brs_wrt_tm_rec k (subst_co_tm u z v) (subst_co_brs u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_co u z (open_co_wrt_tm_rec k v t) =
     open_co_wrt_tm_rec k (subst_co_tm u z v) (subst_co_co u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_constraint u z (open_constraint_wrt_tm_rec k v t) =
     open_constraint_wrt_tm_rec k (subst_co_tm u z v) (subst_co_constraint u z t)).
Proof. mut; try (rewrite lc_open_id_co; auto). Qed.
Lemma substc_openc :
  (forall t k v u z, lc_co u -> subst_co_tm u z (open_tm_wrt_co_rec k v t) =
     open_tm_wrt_co_rec k (subst_co_co u z v) (subst_co_tm u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_brs u z (open_brs_wrt_co_rec k v t) =
     open_brs_wrt_co_rec k (subst_co_co u z v) (subst_co_brs u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_co u z (open_co_wrt_co_rec k v t) =
     open_co_wrt_co_rec k (subst_co_co u z v) (subst_co_co u z t)) /\
  (forall t k v u z, lc_co u -> subst_co_constraint u z (open_constraint_wrt_co_rec k v t) =
     open_constraint_wrt_co_rec k (subst_co_co u z v) (subst_co_constraint u z t)).
Proof. mut; try (rewrite lc_openc_id_co; auto). Qed.
Definition subst_open_tm := proj1 subst_open.
Definition subst_open_brs := proj1 (proj2 subst_open).
Definition subst_open_co := proj1 (proj2 (proj2 subst_open)).
Definition subst_open_constraint := proj2 (proj2 (proj2 subst_open)).
Definition subst_openc_tm := proj1 subst_openc.
Definition subst_openc_brs := proj1 (proj2 subst_openc).
Definition subst_openc_co := proj1 (proj2 (proj2 subst_openc)).
Definition subst_openc_constraint := proj2 (proj2 (proj2 subst_openc)).
Definition substc_open_tm := proj1 substc_open.
Definition substc_open_brs := proj1 (proj2 substc_open).
Definition substc_open_co := proj1 (proj2 (proj2 substc_open)).
Definition substc_open_constraint := proj2 (proj2 (proj2 substc_open)).
Definition substc_openc_tm := proj1 substc_openc.
Definition substc_openc_brs := proj1 (proj2 substc_openc).
Definition substc_openc_co := proj1 (proj2 (proj2 substc_openc)).
Definition substc_openc_constraint := proj2 (proj2 (proj2 substc_openc)).

Lemma subst_intro :
  (forall t k u z, z `notin` fv_tm_tm_tm t -> subst_tm_tm u z (open_tm_wrt_tm_rec k (a_Var_f z) t) = open_tm_wrt_tm_rec k u t) /\
  (forall t k u z, z `notin` fv_tm_tm_brs t -> subst_tm_brs u z (open_brs_wrt_tm_rec k (a_Var_f z) t) = open_brs_wrt_tm_rec k u t) /\
  (forall t k u z, z `notin` fv_tm_tm_co t -> subst_tm_co u z (open_co_wrt_tm_rec k (a_Var_f z) t) = open_co_wrt_tm_rec k u t) /\
  (forall t k u z, z `notin` fv_tm_tm_constraint t -> subst_tm_constraint u z (open_constraint_wrt_tm_rec k (a_Var_f z) t) = open_constraint_wrt_tm_rec k u t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto. Qed.
Lemma substc_intro :
  (forall t k u z, z `notin` fvc_tm t -> subst_co_tm u z (open_tm_wrt_co_rec k (g_Var_f z) t) = open_tm_wrt_co_rec k u t) /\
  (forall t k u z, z `notin` fvc_brs t -> subst_co_brs u z (open_brs_wrt_co_rec k (g_Var_f z) t) = open_brs_wrt_co_rec k u t) /\
  (forall t k u z, z `notin` fvc_co t -> subst_co_co u z (open_co_wrt_co_rec k (g_Var_f z) t) = open_co_wrt_co_rec k u t) /\
  (forall t k u z, z `notin` fvc_constraint t -> subst_co_constraint u z (open_constraint_wrt_co_rec k (g_Var_f z) t) = open_constraint_wrt_co_rec k u t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto. Qed.
Definition subst_intro_tm := proj1 subst_intro.
Definition subst_intro_brs := proj1 (proj2 subst_intro).
Definition subst_intro_co := proj1 (proj2 (proj2 subst_intro)).
Definition subst_intro_constraint := proj2 (proj2 (proj2 subst_intro)).
Definition substc_intro_tm := proj1 substc_intro.
Definition substc_intro_brs := proj1 (proj2 substc_intro).
Definition substc_intro_co := proj1 (proj2 (proj2 substc_intro)).
Definition substc_intro_constraint := proj2 (proj2 (proj2 substc_intro)).

Lemma subst_id :
  (forall t z, subst_tm_tm (a_Var_f z) z t = t) /\
  (forall t z, subst_tm_brs (a_Var_f z) z t = t) /\
  (forall t z, subst_tm_co (a_Var_f z) z t = t) /\
  (forall t z, subst_tm_constraint (a_Var_f z) z t = t).
Proof. mut. Qed.
Lemma substc_id :
  (forall t z, subst_co_tm (g_Var_f z) z t = t) /\
  (forall t z, subst_co_brs (g_Var_f z) z t = t) /\
  (forall t z, subst_co_co (g_Var_f z) z t = t) /\
  (forall t z, subst_co_constraint (g_Var_f z) z t = t).
Proof. mut. Qed.
Definition subst_id_tm := proj1 subst_id.
Definition subst_id_brs := proj1 (proj2 subst_id).
Definition subst_id_co := proj1 (proj2 (proj2 subst_id)).
Definition subst_id_constraint := proj2 (proj2 (proj2 subst_id)).
Definition substc_id_tm := proj1 substc_id.
Definition substc_id_brs := proj1 (proj2 substc_id).
Definition substc_id_co := proj1 (proj2 (proj2 substc_id)).
Definition substc_id_constraint := proj2 (proj2 (proj2 substc_id)).

Lemma degt_subst :
  (forall t k u z, degt_tm k t -> degt_tm 0 u -> degt_tm k (subst_tm_tm u z t)) /\
  (forall t k u z, degt_brs k t -> degt_tm 0 u -> degt_brs k (subst_tm_brs u z t)) /\
  (forall t k u z, degt_co k t -> degt_tm 0 u -> degt_co k (subst_tm_co u z t)) /\
  (forall t k u z, degt_constraint k t -> degt_tm 0 u -> degt_constraint k (subst_tm_constraint u z t)).
Proof. mut; eapply deg_mono_tm; eauto; lia. Qed.
Lemma degc_subst :
  (forall t k u z, degc_tm k t -> degc_tm 0 u -> degc_tm k (subst_tm_tm u z t)) /\
  (forall t k u z, degc_brs k t -> degc_tm 0 u -> degc_brs k (subst_tm_brs u z t)) /\
  (forall t k u z, degc_co k t -> degc_tm 0 u -> degc_co k (subst_tm_co u z t)) /\
  (forall t k u z, degc_constraint k t -> degc_tm 0 u -> degc_constraint k (subst_tm_constraint u z t)).
Proof. mut; eapply degc_mono_tm; eauto; lia. Qed.
Lemma degt_substc :
  (forall t k u z, degt_tm k t -> degt_co 0 u -> degt_tm k (subst_co_tm u z t)) /\
  (forall t k u z, degt_brs k t -> degt_co 0 u -> degt_brs k (subst_co_brs u z t)) /\
  (forall t k u z, degt_co k t -> degt_co 0 u -> degt_co k (subst_co_co u z t)) /\
  (forall t k u z, degt_constraint k t -> degt_co 0 u -> degt_constraint k (subst_co_constraint u z t)).
Proof. mut; eapply deg_mono_co; eauto; lia. Qed.
Lemma degc_substc :
  (forall t k u z, degc_tm k t -> degc_co 0 u -> degc_tm k (subst_co_tm u z t)) /\
  (forall t k u z, degc_brs k t -> degc_co 0 u -> degc_brs k (subst_co_brs u z t)) /\
  (forall t k u z, degc_co k t -> degc_co 0 u -> degc_co k (subst_co_co u z t)) /\
  (forall t k u z, degc_constraint k t -> degc_co 0 u -> degc_constraint k (subst_co_constraint u z t)).
Proof. mut; eapply degc_mono_co; eauto; lia. Qed.
Definition degt_subst_tm := proj1 degt_subst.
Definition degt_subst_brs := proj1 (proj2 degt_subst).
Definition degt_subst_co := proj1 (proj2 (proj2 degt_subst)).
Definition degt_subst_constraint := proj2 (proj2 (proj2 degt_subst)).
Definition degc_subst_tm := proj1 degc_subst.
Definition degc_subst_brs := proj1 (proj2 degc_subst).
Definition degc_subst_co := proj1 (proj2 (proj2 degc_subst)).
Definition degc_subst_constraint := proj2 (proj2 (proj2 degc_subst)).
Definition degt_substc_tm := proj1 degt_substc.
Definition degt_substc_brs := proj1 (proj2 degt_substc).
Definition degt_substc_co := proj1 (proj2 (proj2 degt_substc)).
Definition degt_substc_constraint := proj2 (proj2 (proj2 degt_substc)).
Definition degc_substc_tm := proj1 degc_substc.
Definition degc_substc_brs := proj1 (proj2 degc_substc).
Definition degc_substc_co := proj1 (proj2 (proj2 degc_substc)).
Definition degc_substc_constraint := proj2 (proj2 (proj2 degc_substc)).

Ltac lc_subst_tac := intros;
  match goal with H : _ , H' : _ |- _ => idtac end;
  repeat match goal with H : lc_tm _ |- _ => apply lc_deg in H | H : lc_co _ |- _ => apply lc_deg in H
   | H : lc_brs _ |- _ => apply lc_deg in H | H : lc_constraint _ |- _ => apply lc_deg in H end;
  dsplit.

Lemma lc_subst_tm : forall t u z, lc_tm t -> lc_tm u -> lc_tm (subst_tm_tm u z t).
Proof. lc_subst_tac. apply deg_lc_tm; eauto using degt_subst_tm, degc_subst_tm. Qed.
Lemma lc_subst_co : forall t u z, lc_co t -> lc_tm u -> lc_co (subst_tm_co u z t).
Proof. lc_subst_tac. apply deg_lc_co; eauto using degt_subst_co, degc_subst_co. Qed.
Lemma lc_subst_brs : forall t u z, lc_brs t -> lc_tm u -> lc_brs (subst_tm_brs u z t).
Proof. lc_subst_tac. apply deg_lc_brs; eauto using degt_subst_brs, degc_subst_brs. Qed.
Lemma lc_subst_constraint : forall t u z, lc_constraint t -> lc_tm u -> lc_constraint (subst_tm_constraint u z t).
Proof. lc_subst_tac. apply deg_lc_constraint; eauto using degt_subst_constraint, degc_subst_constraint. Qed.
Lemma lc_substc_tm : forall t u z, lc_tm t -> lc_co u -> lc_tm (subst_co_tm u z t).
Proof. lc_subst_tac. apply deg_lc_tm; eauto using degt_substc_tm, degc_substc_tm. Qed.
Lemma lc_substc_co : forall t u z, lc_co t -> lc_co u -> lc_co (subst_co_co u z t).
Proof. lc_subst_tac. apply deg_lc_co; eauto using degt_substc_co, degc_substc_co. Qed.
Lemma lc_substc_brs : forall t u z, lc_brs t -> lc_co u -> lc_brs (subst_co_brs u z t).
Proof. lc_subst_tac. apply deg_lc_brs; eauto using degt_substc_brs, degc_substc_brs. Qed.
Lemma lc_substc_constraint : forall t u z, lc_constraint t -> lc_co u -> lc_constraint (subst_co_constraint u z t).
Proof. lc_subst_tac. apply deg_lc_constraint; eauto using degt_substc_constraint, degc_substc_constraint. Qed.

(** ** closing *)
Lemma open_close :
  (forall t k u z, open_tm_wrt_tm_rec k u (close_tt_tm k z t) = subst_tm_tm u z t) /\
  (forall t k u z, open_brs_wrt_tm_rec k u (close_tt_brs k z t) = subst_tm_brs u z t) /\
  (forall t k u z, open_co_wrt_tm_rec k u (close_tt_co k z t) = subst_tm_co u z t) /\
  (forall t k u z, open_constraint_wrt_tm_rec k u (close_tt_constraint k z t) = subst_tm_constraint u z t).
Proof. mut. Qed.
Lemma openc_closec :
  (forall t k u z, open_tm_wrt_co_rec k u (close_tc_tm k z t) = subst_co_tm u z t) /\
  (forall t k u z, open_brs_wrt_co_rec k u (close_tc_brs k z t) = subst_co_brs u z t) /\
  (forall t k u z, open_co_wrt_co_rec k u (close_tc_co k z t) = subst_co_co u z t) /\
  (forall t k u z, open_constraint_wrt_co_rec k u (close_tc_constraint k z t) = subst_co_constraint u z t).
Proof. mut. Qed.
Lemma close_open :
  (forall t k z, z `notin` fv_tm_tm_tm t -> close_tt_tm k z (open_tm_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k z, z `notin` fv_tm_tm_brs t -> close_tt_brs k z (open_brs_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k z, z `notin` fv_tm_tm_co t -> close_tt_co k z (open_co_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k z, z `notin` fv_tm_tm_constraint t -> close_tt_constraint k z (open_constraint_wrt_tm_rec k (a_Var_f z) t) = t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto; lia. Qed.
Lemma closec_openc :
  (forall t k z, z `notin` fvc_tm t -> close_tc_tm k z (open_tm_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k z, z `notin` fvc_brs t -> close_tc_brs k z (open_brs_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k z, z `notin` fvc_co t -> close_tc_co k z (open_co_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k z, z `notin` fvc_constraint t -> close_tc_constraint k z (open_constraint_wrt_co_rec k (g_Var_f z) t) = t).
Proof. mut; destruct_notin; try fsetdec; f_equal; eauto; lia. Qed.
Definition open_close_tm := proj1 open_close.
Definition open_close_brs := proj1 (proj2 open_close).
Definition open_close_co := proj1 (proj2 (proj2 open_close)).
Definition open_close_constraint := proj2 (proj2 (proj2 open_close)).
Definition openc_closec_tm := proj1 openc_closec.
Definition openc_closec_brs := proj1 (proj2 openc_closec).
Definition openc_closec_co := proj1 (proj2 (proj2 openc_closec)).
Definition openc_closec_constraint := proj2 (proj2 (proj2 openc_closec)).
Definition close_open_tm := proj1 close_open.
Definition close_open_brs := proj1 (proj2 close_open).
Definition close_open_co := proj1 (proj2 (proj2 close_open)).
Definition close_open_constraint := proj2 (proj2 (proj2 close_open)).
Definition closec_openc_tm := proj1 closec_openc.
Definition closec_openc_brs := proj1 (proj2 closec_openc).
Definition closec_openc_co := proj1 (proj2 (proj2 closec_openc)).
Definition closec_openc_constraint := proj2 (proj2 (proj2 closec_openc)).

Lemma open_inj_tm : forall t1 t2 x, x `notin` fv_tm_tm_tm t1 \u fv_tm_tm_tm t2 ->
  open_tm_wrt_tm t1 (a_Var_f x) = open_tm_wrt_tm t2 (a_Var_f x) -> t1 = t2.
Proof.
  unfold open_tm_wrt_tm; intros.
  rewrite <- (close_open_tm t1 0 x), <- (close_open_tm t2 0 x); try fsetdec. congruence.
Qed.
Lemma openc_inj_tm : forall t1 t2 x, x `notin` fvc_tm t1 \u fvc_tm t2 ->
  open_tm_wrt_co t1 (g_Var_f x) = open_tm_wrt_co t2 (g_Var_f x) -> t1 = t2.
Proof.
  unfold open_tm_wrt_co; intros.
  rewrite <- (closec_openc_tm t1 0 x), <- (closec_openc_tm t2 0 x); try fsetdec. congruence.
Qed.
Lemma open_inj_co : forall t1 t2 x, x `notin` fv_tm_tm_co t1 \u fv_tm_tm_co t2 ->
  open_co_wrt_tm t1 (a_Var_f x) = open_co_wrt_tm t2 (a_Var_f x) -> t1 = t2.
Proof.
  unfold open_co_wrt_tm; intros.
  rewrite <- (close_open_co t1 0 x), <- (close_open_co t2 0 x); try fsetdec. congruence.
Qed.
Lemma openc_inj_co : forall t1 t2 x, x `notin` fvc_co t1 \u fvc_co t2 ->
  open_co_wrt_co t1 (g_Var_f x) = open_co_wrt_co t2 (g_Var_f x) -> t1 = t2.
Proof.
  unfold open_co_wrt_co; intros.
  rewrite <- (closec_openc_co t1 0 x), <- (closec_openc_co t2 0 x); try fsetdec. congruence.
Qed.

(** ** free variables *)
Ltac fv_tac k u := inst_ih k u; try fsetdec.

Lemma fv_open_upper :
  (forall t k u, fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm_tm_tm t \u fv_tm_tm_tm u) /\
  (forall t k u, fv_tm_tm_brs (open_brs_wrt_tm_rec k u t) [<=] fv_tm_tm_brs t \u fv_tm_tm_tm u) /\
  (forall t k u, fv_tm_tm_co (open_co_wrt_tm_rec k u t) [<=] fv_tm_tm_co t \u fv_tm_tm_tm u) /\
  (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_tm u).
Proof. mut; fv_tac k u. Qed.
Lemma fv_open_lower :
  (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k u t)) /\
  (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t)).
Proof. mut; fv_tac k u. Qed.
Lemma fv_openc_upper :
  (forall t k u, fv_tm_tm_tm (open_tm_wrt_co_rec k u t) [<=] fv_tm_tm_tm t \u fv_tm_tm_co u) /\
  (forall t k u, fv_tm_tm_brs (open_brs_wrt_co_rec k u t) [<=] fv_tm_tm_brs t \u fv_tm_tm_co u) /\
  (forall t k u, fv_tm_tm_co (open_co_wrt_co_rec k u t) [<=] fv_tm_tm_co t \u fv_tm_tm_co u) /\
  (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_co u).
Proof. mut; fv_tac k u. Qed.
Lemma fv_openc_lower :
  (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k u t)) /\
  (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t)).
Proof. mut; fv_tac k u. Qed.
Lemma fvc_open_upper :
  (forall t k u, fvc_tm (open_tm_wrt_tm_rec k u t) [<=] fvc_tm t \u fvc_tm u) /\
  (forall t k u, fvc_brs (open_brs_wrt_tm_rec k u t) [<=] fvc_brs t \u fvc_tm u) /\
  (forall t k u, fvc_co (open_co_wrt_tm_rec k u t) [<=] fvc_co t \u fvc_tm u) /\
  (forall t k u, fvc_constraint (open_constraint_wrt_tm_rec k u t) [<=] fvc_constraint t \u fvc_tm u).
Proof. mut; fv_tac k u. Qed.
Lemma fvc_open_lower :
  (forall t k u, fvc_tm t [<=] fvc_tm (open_tm_wrt_tm_rec k u t)) /\
  (forall t k u, fvc_brs t [<=] fvc_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k u, fvc_co t [<=] fvc_co (open_co_wrt_tm_rec k u t)) /\
  (forall t k u, fvc_constraint t [<=] fvc_constraint (open_constraint_wrt_tm_rec k u t)).
Proof. mut; fv_tac k u. Qed.
Lemma fvc_openc_upper :
  (forall t k u, fvc_tm (open_tm_wrt_co_rec k u t) [<=] fvc_tm t \u fvc_co u) /\
  (forall t k u, fvc_brs (open_brs_wrt_co_rec k u t) [<=] fvc_brs t \u fvc_co u) /\
  (forall t k u, fvc_co (open_co_wrt_co_rec k u t) [<=] fvc_co t \u fvc_co u) /\
  (forall t k u, fvc_constraint (open_constraint_wrt_co_rec k u t) [<=] fvc_constraint t \u fvc_co u).
Proof. mut; fv_tac k u. Qed.
Lemma fvc_openc_lower :
  (forall t k u, fvc_tm t [<=] fvc_tm (open_tm_wrt_co_rec k u t)) /\
  (forall t k u, fvc_brs t [<=] fvc_brs (open_brs_wrt_co_rec k u t)) /\
  (forall t k u, fvc_co t [<=] fvc_co (open_co_wrt_co_rec k u t)) /\
  (forall t k u, fvc_constraint t [<=] fvc_constraint (open_constraint_wrt_co_rec k u t)).
Proof. mut; fv_tac k u. Qed.
Definition fv_open_upper_tm := proj1 fv_open_upper.
Definition fv_open_upper_brs := proj1 (proj2 fv_open_upper).
Definition fv_open_upper_co := proj1 (proj2 (proj2 fv_open_upper)).
Definition fv_open_upper_constraint := proj2 (proj2 (proj2 fv_open_upper)).
Definition fv_open_lower_tm := proj1 fv_open_lower.
Definition fv_open_lower_brs := proj1 (proj2 fv_open_lower).
Definition fv_open_lower_co := proj1 (proj2 (proj2 fv_open_lower)).
Definition fv_open_lower_constraint := proj2 (proj2 (proj2 fv_open_lower)).
Definition fv_openc_upper_tm := proj1 fv_openc_upper.
Definition fv_openc_upper_brs := proj1 (proj2 fv_openc_upper).
Definition fv_openc_upper_co := proj1 (proj2 (proj2 fv_openc_upper)).
Definition fv_openc_upper_constraint := proj2 (proj2 (proj2 fv_openc_upper)).
Definition fv_openc_lower_tm := proj1 fv_openc_lower.
Definition fv_openc_lower_brs := proj1 (proj2 fv_openc_lower).
Definition fv_openc_lower_co := proj1 (proj2 (proj2 fv_openc_lower)).
Definition fv_openc_lower_constraint := proj2 (proj2 (proj2 fv_openc_lower)).
Definition fvc_open_upper_tm := proj1 fvc_open_upper.
Definition fvc_open_upper_brs := proj1 (proj2 fvc_open_upper).
Definition fvc_open_upper_co := proj1 (proj2 (proj2 fvc_open_upper)).
Definition fvc_open_upper_constraint := proj2 (proj2 (proj2 fvc_open_upper)).
Definition fvc_open_lower_tm := proj1 fvc_open_lower.
Definition fvc_open_lower_brs := proj1 (proj2 fvc_open_lower).
Definition fvc_open_lower_co := proj1 (proj2 (proj2 fvc_open_lower)).
Definition fvc_open_lower_constraint := proj2 (proj2 (proj2 fvc_open_lower)).
Definition fvc_openc_upper_tm := proj1 fvc_openc_upper.
Definition fvc_openc_upper_brs := proj1 (proj2 fvc_openc_upper).
Definition fvc_openc_upper_co := proj1 (proj2 (proj2 fvc_openc_upper)).
Definition fvc_openc_upper_constraint := proj2 (proj2 (proj2 fvc_openc_upper)).
Definition fvc_openc_lower_tm := proj1 fvc_openc_lower.
Definition fvc_openc_lower_brs := proj1 (proj2 fvc_openc_lower).
Definition fvc_openc_lower_co := proj1 (proj2 (proj2 fvc_openc_lower)).
Definition fvc_openc_lower_constraint := proj2 (proj2 (proj2 fvc_openc_lower)).

Ltac fvs_tac u z := repeat match goal with
  | H : forall (_ : ?T) (_ : atom), _ |- _ =>
      let h1 := fresh "IH" in pose proof (H u z) as h1; clear H
  end; try fsetdec.

Lemma fv_subst_upper :
  (forall t u z, fv_tm_tm_tm (subst_tm_tm u z t) [<=] fv_tm_tm_tm u \u remove z (fv_tm_tm_tm t)) /\
  (forall t u z, fv_tm_tm_brs (subst_tm_brs u z t) [<=] fv_tm_tm_tm u \u remove z (fv_tm_tm_brs t)) /\
  (forall t u z, fv_tm_tm_co (subst_tm_co u z t) [<=] fv_tm_tm_tm u \u remove z (fv_tm_tm_co t)) /\
  (forall t u z, fv_tm_tm_constraint (subst_tm_constraint u z t) [<=] fv_tm_tm_tm u \u remove z (fv_tm_tm_constraint t)).
Proof. mut; fvs_tac u z. Qed.
Lemma fvc_subst_upper :
  (forall t u z, fvc_tm (subst_tm_tm u z t) [<=] fvc_tm u \u fvc_tm t) /\
  (forall t u z, fvc_brs (subst_tm_brs u z t) [<=] fvc_tm u \u fvc_brs t) /\
  (forall t u z, fvc_co (subst_tm_co u z t) [<=] fvc_tm u \u fvc_co t) /\
  (forall t u z, fvc_constraint (subst_tm_constraint u z t) [<=] fvc_tm u \u fvc_constraint t).
Proof. mut; fvs_tac u z. Qed.
Lemma fv_substc_upper :
  (forall t u z, fv_tm_tm_tm (subst_co_tm u z t) [<=] fv_tm_tm_co u \u fv_tm_tm_tm t) /\
  (forall t u z, fv_tm_tm_brs (subst_co_brs u z t) [<=] fv_tm_tm_co u \u fv_tm_tm_brs t) /\
  (forall t u z, fv_tm_tm_co (subst_co_co u z t) [<=] fv_tm_tm_co u \u fv_tm_tm_co t) /\
  (forall t u z, fv_tm_tm_constraint (subst_co_constraint u z t) [<=] fv_tm_tm_co u \u fv_tm_tm_constraint t).
Proof. mut; fvs_tac u z. Qed.
Lemma fvc_substc_upper :
  (forall t u z, fvc_tm (subst_co_tm u z t) [<=] fvc_co u \u remove z (fvc_tm t)) /\
  (forall t u z, fvc_brs (subst_co_brs u z t) [<=] fvc_co u \u remove z (fvc_brs t)) /\
  (forall t u z, fvc_co (subst_co_co u z t) [<=] fvc_co u \u remove z (fvc_co t)) /\
  (forall t u z, fvc_constraint (subst_co_constraint u z t) [<=] fvc_co u \u remove z (fvc_constraint t)).
Proof. mut; fvs_tac u z. Qed.
Definition fv_subst_upper_tm := proj1 fv_subst_upper.
Definition fv_subst_upper_brs := proj1 (proj2 fv_subst_upper).
Definition fv_subst_upper_co := proj1 (proj2 (proj2 fv_subst_upper)).
Definition fv_subst_upper_constraint := proj2 (proj2 (proj2 fv_subst_upper)).
Definition fvc_subst_upper_tm := proj1 fvc_subst_upper.
Definition fvc_subst_upper_brs := proj1 (proj2 fvc_subst_upper).
Definition fvc_subst_upper_co := proj1 (proj2 (proj2 fvc_subst_upper)).
Definition fvc_subst_upper_constraint := proj2 (proj2 (proj2 fvc_subst_upper)).
Definition fv_substc_upper_tm := proj1 fv_substc_upper.
Definition fv_substc_upper_brs := proj1 (proj2 fv_substc_upper).
Definition fv_substc_upper_co := proj1 (proj2 (proj2 fv_substc_upper)).
Definition fv_substc_upper_constraint := proj2 (proj2 (proj2 fv_substc_upper)).
Definition fvc_substc_upper_tm := proj1 fvc_substc_upper.
Definition fvc_substc_upper_brs := proj1 (proj2 fvc_substc_upper).
Definition fvc_substc_upper_co := proj1 (proj2 (proj2 fvc_substc_upper)).
Definition fvc_substc_upper_constraint := proj2 (proj2 (proj2 fvc_substc_upper)).

Lemma fv_close :
  (forall t k z, fv_tm_tm_tm (close_tt_tm k z t) [<=] remove z (fv_tm_tm_tm t)) /\
  (forall t k z, fv_tm_tm_brs (close_tt_brs k z t) [<=] remove z (fv_tm_tm_brs t)) /\
  (forall t k z, fv_tm_tm_co (close_tt_co k z t) [<=] remove z (fv_tm_tm_co t)) /\
  (forall t k z, fv_tm_tm_constraint (close_tt_constraint k z t) [<=] remove z (fv_tm_tm_constraint t)).
Proof. mut; fv_tac k z. Qed.
Lemma fvc_closec :
  (forall t k z, fvc_tm (close_tc_tm k z t) [<=] remove z (fvc_tm t)) /\
  (forall t k z, fvc_brs (close_tc_brs k z t) [<=] remove z (fvc_brs t)) /\
  (forall t k z, fvc_co (close_tc_co k z t) [<=] remove z (fvc_co t)) /\
  (forall t k z, fvc_constraint (close_tc_constraint k z t) [<=] remove z (fvc_constraint t)).
Proof. mut; fv_tac k z. Qed.
Definition fv_close_tm := proj1 fv_close.
Definition fv_close_brs := proj1 (proj2 fv_close).
Definition fv_close_co := proj1 (proj2 (proj2 fv_close)).
Definition fv_close_constraint := proj2 (proj2 (proj2 fv_close)).
Definition fvc_closec_tm := proj1 fvc_closec.
Definition fvc_closec_brs := proj1 (proj2 fvc_closec).
Definition fvc_closec_co := proj1 (proj2 (proj2 fvc_closec)).
Definition fvc_closec_constraint := proj2 (proj2 (proj2 fvc_closec)).
(** ** convenient wrappers *)
Ltac destruct_if := match goal with |- context [if ?t then _ else _] => destruct t end.
Lemma subst_open_tm_wrt_tm : forall t v u z, lc_tm u ->
  subst_tm_tm u z (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_tm_tm u z t) (subst_tm_tm u z v).
Proof. intros. unfold open_tm_wrt_tm. apply subst_open_tm; auto. Qed.
Lemma subst_open_var_tm : forall t x u z, x <> z -> lc_tm u ->
  subst_tm_tm u z (open_tm_wrt_tm t (a_Var_f x)) = open_tm_wrt_tm (subst_tm_tm u z t) (a_Var_f x).
Proof. intros. rewrite subst_open_tm_wrt_tm; auto. simpl. destruct_if; congruence. Qed.
Lemma subst_open_var_co : forall t x u z, x <> z -> lc_tm u ->
  subst_tm_co u z (open_co_wrt_tm t (a_Var_f x)) = open_co_wrt_tm (subst_tm_co u z t) (a_Var_f x).
Proof. intros. unfold open_co_wrt_tm. rewrite subst_open_co; auto. simpl. destruct_if; congruence. Qed.
Lemma subst_open_tm_wrt_co : forall t g u z, lc_tm u ->
  subst_tm_tm u z (open_tm_wrt_co t g) = open_tm_wrt_co (subst_tm_tm u z t) (subst_tm_co u z g).
Proof. intros. unfold open_tm_wrt_co. apply subst_openc_tm; auto. Qed.
Lemma subst_openc_var_tm : forall t c u z, lc_tm u ->
  subst_tm_tm u z (open_tm_wrt_co t (g_Var_f c)) = open_tm_wrt_co (subst_tm_tm u z t) (g_Var_f c).
Proof. intros. rewrite subst_open_tm_wrt_co; auto. Qed.
Lemma subst_openc_var_co : forall t c u z, lc_tm u ->
  subst_tm_co u z (open_co_wrt_co t (g_Var_f c)) = open_co_wrt_co (subst_tm_co u z t) (g_Var_f c).
Proof. intros. unfold open_co_wrt_co. rewrite subst_openc_co; auto. Qed.

Lemma substc_open_tm_wrt_tm : forall t v u z, lc_co u ->
  subst_co_tm u z (open_tm_wrt_tm t v) = open_tm_wrt_tm (subst_co_tm u z t) (subst_co_tm u z v).
Proof. intros. unfold open_tm_wrt_tm. apply substc_open_tm; auto. Qed.
Lemma substc_open_var_tm : forall t x u z, lc_co u ->
  subst_co_tm u z (open_tm_wrt_tm t (a_Var_f x)) = open_tm_wrt_tm (subst_co_tm u z t) (a_Var_f x).
Proof. intros. rewrite substc_open_tm_wrt_tm; auto. Qed.
Lemma substc_open_var_co : forall t x u z, lc_co u ->
  subst_co_co u z (open_co_wrt_tm t (a_Var_f x)) = open_co_wrt_tm (subst_co_co u z t) (a_Var_f x).
Proof. intros. unfold open_co_wrt_tm. rewrite substc_open_co; auto. Qed.
Lemma substc_open_tm_wrt_co : forall t g u z, lc_co u ->
  subst_co_tm u z (open_tm_wrt_co t g) = open_tm_wrt_co (subst_co_tm u z t) (subst_co_co u z g).
Proof. intros. unfold open_tm_wrt_co. apply substc_openc_tm; auto. Qed.
Lemma substc_openc_var_tm : forall t c u z, c <> z -> lc_co u ->
  subst_co_tm u z (open_tm_wrt_co t (g_Var_f c)) = open_tm_wrt_co (subst_co_tm u z t) (g_Var_f c).
Proof. intros. rewrite substc_open_tm_wrt_co; auto. simpl. destruct_if; congruence. Qed.
Lemma substc_openc_var_co : forall t c u z, c <> z -> lc_co u ->
  subst_co_co u z (open_co_wrt_co t (g_Var_f c)) = open_co_wrt_co (subst_co_co u z t) (g_Var_f c).
Proof. intros. unfold open_co_wrt_co. rewrite substc_openc_co; auto. simpl. destruct_if; congruence. Qed.

Lemma subst_intro_tm_wrt_tm : forall t u z, z `notin` fv_tm_tm_tm t ->
  open_tm_wrt_tm t u = subst_tm_tm u z (open_tm_wrt_tm t (a_Var_f z)).
Proof. intros. unfold open_tm_wrt_tm. rewrite subst_intro_tm; auto. Qed.
Lemma substc_intro_tm_wrt_co : forall t u z, z `notin` fvc_tm t ->
  open_tm_wrt_co t u = subst_co_tm u z (open_tm_wrt_co t (g_Var_f z)).
Proof. intros. unfold open_tm_wrt_co. rewrite substc_intro_tm; auto. Qed.

(** ** co-free terms (no coercions besides triv) *)
Fixpoint cofree_tm (t : tm) : Prop :=
  match t with
  | a_Abs _ A b => cofree_tm A /\ cofree_tm b
  | a_UAbs _ b => cofree_tm b
  | a_App a _ b => cofree_tm a /\ cofree_tm b
  | a_Pi _ A B => cofree_tm A /\ cofree_tm B
  | a_Conv _ _ => False
  | a_CPi phi B => cofree_constraint phi /\ cofree_tm B
  | a_CAbs phi b => cofree_constraint phi /\ cofree_tm b
  | a_UCAbs b => cofree_tm b
  | a_CApp a g => cofree_tm a /\ g = g_Triv
  | a_Case _ _ => False
  | _ => True
  end
with cofree_constraint (phi : constraint) : Prop :=
  match phi with Eq a b A => cofree_tm a /\ cofree_tm b /\ cofree_tm A end.

Lemma cofree_openc_id :
  (forall t, cofree_tm t -> forall k g, open_tm_wrt_co_rec k g t = t) /\
  (forall t : brs, True) /\ (forall t : co, True) /\
  (forall t, cofree_constraint t -> forall k g, open_constraint_wrt_co_rec k g t = t).
Proof. mut. Qed.

Lemma cofree_open_inv :
  (forall t k u, cofree_tm (open_tm_wrt_tm_rec k u t) -> cofree_tm t) /\
  (forall t : brs, True) /\ (forall t : co, True) /\
  (forall t k u, cofree_constraint (open_constraint_wrt_tm_rec k u t) -> cofree_constraint t).
Proof. mut. destruct g; simpl in *; try discriminate; auto. Qed.

Lemma cofree_openc_inv :
  (forall t k c, cofree_tm (open_tm_wrt_co_rec k (g_Var_f c) t) -> cofree_tm t) /\
  (forall t : brs, True) /\ (forall t : co, True) /\
  (forall t k c, cofree_constraint (open_constraint_wrt_co_rec k (g_Var_f c) t) -> cofree_constraint t).
Proof.
  mut. destruct g; simpl in *; var_cases; try discriminate; auto.
Qed.

Lemma cofree_erase :
  (forall t, cofree_tm (erase_tm t)) /\
  (forall t : brs, True) /\ (forall t : co, True) /\
  (forall t, cofree_constraint (erase_constraint t)).
Proof. mut. all: destruct rho; simpl; auto. Qed.

Lemma erase_openc_id : forall t k g, open_tm_wrt_co_rec k g (erase_tm t) = erase_tm t.
Proof. intros. apply cofree_openc_id. apply cofree_erase. Qed.

(** ** erasure *)
Lemma erase_open :
  (forall t k u, erase_tm (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm t)) /\
  (forall t k u, erase_brs (open_brs_wrt_tm_rec k u t) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs t)) /\
  (forall t : co, True) /\
  (forall t k u, erase_constraint (open_constraint_wrt_tm_rec k u t) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint t)).
Proof. mut. all: destruct rho; simpl; f_equal; auto. Qed.
Lemma erase_openc :
  (forall t k u, erase_tm (open_tm_wrt_co_rec k u t) = erase_tm t) /\
  (forall t k u, erase_brs (open_brs_wrt_co_rec k u t) = erase_brs t) /\
  (forall t : co, True) /\
  (forall t k u, erase_constraint (open_constraint_wrt_co_rec k u t) = erase_constraint t).
Proof. mut. all: destruct rho; simpl; f_equal; auto. Qed.
Lemma erase_subst :
  (forall t u z, erase_tm (subst_tm_tm u z t) = subst_tm_tm (erase_tm u) z (erase_tm t)) /\
  (forall t u z, erase_brs (subst_tm_brs u z t) = subst_tm_brs (erase_tm u) z (erase_brs t)) /\
  (forall t : co, True) /\
  (forall t u z, erase_constraint (subst_tm_constraint u z t) = subst_tm_constraint (erase_tm u) z (erase_constraint t)).
Proof. mut. all: destruct rho; simpl; f_equal; auto. Qed.
Lemma erase_substc :
  (forall t u z, erase_tm (subst_co_tm u z t) = erase_tm t) /\
  (forall t u z, erase_brs (subst_co_brs u z t) = erase_brs t) /\
  (forall t : co, True) /\
  (forall t u z, erase_constraint (subst_co_constraint u z t) = erase_constraint t).
Proof. mut. all: destruct rho; simpl; f_equal; auto. Qed.
Lemma fv_erase :
  (forall t, fv_tm_tm_tm (erase_tm t) [<=] fv_tm_tm_tm t) /\
  (forall t, fv_tm_tm_brs (erase_brs t) [<=] fv_tm_tm_brs t) /\
  (forall t : co, True) /\
  (forall t, fv_tm_tm_constraint (erase_constraint t) [<=] fv_tm_tm_constraint t).
Proof. mut; try fsetdec. all: destruct rho; simpl; fsetdec. Qed.
Definition erase_open_tm := proj1 erase_open.
Definition erase_open_brs := proj1 (proj2 erase_open).
Definition erase_open_co := proj1 (proj2 (proj2 erase_open)).
Definition erase_open_constraint := proj2 (proj2 (proj2 erase_open)).
Definition erase_openc_tm := proj1 erase_openc.
Definition erase_openc_brs := proj1 (proj2 erase_openc).
Definition erase_openc_co := proj1 (proj2 (proj2 erase_openc)).
Definition erase_openc_constraint := proj2 (proj2 (proj2 erase_openc)).
Definition erase_subst_tm := proj1 erase_subst.
Definition erase_subst_brs := proj1 (proj2 erase_subst).
Definition erase_subst_co := proj1 (proj2 (proj2 erase_subst)).
Definition erase_subst_constraint := proj2 (proj2 (proj2 erase_subst)).
Definition erase_substc_tm := proj1 erase_substc.
Definition erase_substc_brs := proj1 (proj2 erase_substc).
Definition erase_substc_co := proj1 (proj2 (proj2 erase_substc)).
Definition erase_substc_constraint := proj2 (proj2 (proj2 erase_substc)).
Definition fv_erase_tm := proj1 fv_erase.
Definition fv_erase_brs := proj1 (proj2 fv_erase).
Definition fv_erase_co := proj1 (proj2 (proj2 fv_erase)).
Definition fv_erase_constraint := proj2 (proj2 (proj2 fv_erase)).

Lemma erase_open_tm_wrt_tm : forall t u, erase_tm (open_tm_wrt_tm t u) = open_tm_wrt_tm (erase_tm t) (erase_tm u).
Proof. intros. unfold open_tm_wrt_tm. apply erase_open_tm. Qed.
Lemma erase_open_tm_wrt_co : forall t u, erase_tm (open_tm_wrt_co t u) = erase_tm t.
Proof. intros. unfold open_tm_wrt_co. apply erase_openc_tm. Qed.

Lemma lc_erase :
  (forall t, lc_tm t -> lc_tm (erase_tm t)) /\
  (forall t, lc_brs t -> lc_brs (erase_brs t)) /\
  (forall t, lc_co t -> True) /\
  (forall t, lc_constraint t -> lc_constraint (erase_constraint t)).
Proof.
  apply lc_mutind; simpl; intros; auto.
  all: try solve [constructor; auto; intros;
    first [ rewrite <- erase_open_tm_wrt_tm with (u := a_Var_f x); auto
          | unfold open_tm_wrt_co; rewrite erase_openc_id;
            rewrite <- (erase_openc_tm _ 0 (g_Var_f some_atom)); eauto ]].
  destruct rho; simpl; constructor; auto.
Qed.
Definition lc_erase_tm := proj1 lc_erase.
Definition lc_erase_brs := proj1 (proj2 lc_erase).
Definition lc_erase_co := proj1 (proj2 (proj2 lc_erase)).
Definition lc_erase_constraint := proj2 (proj2 (proj2 lc_erase)).

Lemma erased_erase :
  (forall t, lc_tm t -> erased_tm (erase_tm t)) /\
  (forall t, lc_brs t -> True) /\
  (forall t, lc_co t -> True) /\
  (forall t, lc_constraint t -> match erase_constraint t with Eq a b A => erased_tm a /\ erased_tm b /\ erased_tm A end).
Proof.
  apply lc_mutind; simpl; intros; dsplit; auto.
  all: try solve [econstructor; auto; instantiate (1 := empty); intros;
    first [ rewrite <- erase_open_tm_wrt_tm with (u := a_Var_f x); auto
          | unfold open_tm_wrt_co; rewrite erase_openc_id;
            rewrite <- (erase_openc_tm _ 0 (g_Var_f some_atom)); eauto ]].
  all: try solve [destruct rho; simpl; constructor; auto; constructor].
  all: try solve [destruct phi as [a b A]; simpl in *; dsplit; apply (erased_a_CPi empty); auto; intros;
    unfold open_tm_wrt_co; rewrite erase_openc_id;
    rewrite <- (erase_openc_tm _ 0 (g_Var_f some_atom)); eauto].
  all: try solve [constructor].
Qed.
Definition erased_erase_tm := proj1 erased_erase.

Lemma erased_lc : forall t, erased_tm t -> lc_tm t.
Proof.
  induction 1; auto.
  - pick fresh x. eapply lc_UAbs_ex; eauto.
  - pick fresh x. eapply lc_Pi_ex; eauto.
  - pick fresh c. eapply lc_CPi_ex; eauto.
  - pick fresh c. eapply lc_UCAbs_ex; eauto.
Qed.

Lemma erased_cofree : forall t, erased_tm t -> cofree_tm t.
Proof.
  induction 1; simpl; auto.
  - pick fresh x. eapply cofree_open_inv; eauto.
  - pick fresh x. split; auto. eapply cofree_open_inv; eauto.
  - pick fresh x. repeat split; auto. eapply cofree_openc_inv; eauto.
  - pick fresh x. eapply cofree_openc_inv; eauto.
Qed.

Lemma erased_openc_id : forall t k g, erased_tm t -> open_tm_wrt_co_rec k g t = t.
Proof. intros. apply cofree_openc_id; auto. apply erased_cofree; auto. Qed.

(** ** values *)
Scheme CV_mut := Induction for CoercedValue Sort Prop
  with Value_mut := Induction for Value Sort Prop.
Combined Scheme CV_Value_mutind from CV_mut, Value_mut.

Lemma Value_lc : (forall a, CoercedValue a -> lc_tm a) /\ (forall a, Value a -> lc_tm a).
Proof.
  apply CV_Value_mutind; intros; auto.
  - pick fresh x. eapply lc_UAbs_ex; eauto.
  - pick fresh x. eapply lc_Abs_ex; eauto.
Qed.

Ltac lcs := match goal with
  | H : lc_tm ?t |- lc_tm _ => apply (lc_subst_tm t _ _ H); assumption
  | H : lc_co ?t |- lc_co _ => apply (lc_subst_co t _ _ H); assumption
  | H : lc_constraint ?t |- lc_constraint _ => apply (lc_subst_constraint t _ _ H); assumption
  end.

Lemma Value_subst :
  (forall a, CoercedValue a -> forall u z, lc_tm u -> CoercedValue (subst_tm_tm u z a)) /\
  (forall a, Value a -> forall u z, lc_tm u -> Value (subst_tm_tm u z a)).
Proof.
  apply CV_Value_mutind; intros; simpl.
  all: try solve [econstructor; try lcs; eauto].
  - apply (Value_UAbsIrrel (L \u {{z}})). intros.
    rewrite <- subst_open_var_tm; auto.
  - apply (Value_AbsIrrel (L \u {{z}})). eauto using lc_subst_tm. intros.
    rewrite <- subst_open_var_tm; auto.
Qed.

Lemma binds_toplevel : forall F a A, binds F (Ax a A) toplevel -> F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  unfold toplevel, an_toplevel. simpl. intros.
  destruct H as [H|H]; inversion H; auto.
Qed.
Lemma binds_an_toplevel : forall F a A, binds F (Ax a A) an_toplevel -> F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  unfold an_toplevel. simpl. intros.
  destruct H as [H|H]; inversion H; auto.
Qed.

Lemma Beta_subst : forall a b u z, Beta a b -> lc_tm u -> Beta (subst_tm_tm u z a) (subst_tm_tm u z b).
Proof.
  intros. destruct H; simpl.
  - rewrite subst_open_tm_wrt_tm; auto. constructor. apply lc_subst_tm; auto.
    apply (Value_subst) with (u:=u) (z:=z) in H1; auto.
  - unfold open_tm_wrt_co. rewrite subst_openc_tm; auto. simpl.
    constructor. apply (lc_subst_tm _ _ _ H); auto.
  - pose proof H as H'. apply binds_toplevel in H'. dsplit; subst.
    rewrite subst_fresh_tm. econstructor; eauto.
    simpl. fsetdec.
Qed.

(** ** all free variables *)
Definition fva_tm t := fv_tm_tm_tm t \u fvc_tm t.
Definition fva_co g := fv_tm_tm_co g \u fvc_co g.
Definition fva_constraint p := fv_tm_tm_constraint p \u fvc_constraint p.
Definition fva_sort s := match s with Tm A => fva_tm A | Co p => fva_constraint p end.

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : tm => fv_tm_tm_tm x \u fvc_tm x) in
  let D := gather_atoms_with (fun x : co => fv_tm_tm_co x \u fvc_co x) in
  let E := gather_atoms_with (fun x : constraint => fv_tm_tm_constraint x \u fvc_constraint x) in
  let F := gather_atoms_with (fun x : context => dom x) in
  constr:(A \u B \u C \u D \u E \u F).

Lemma fva_open_tm_upper : forall t u, fva_tm (open_tm_wrt_tm t u) [<=] fva_tm t \u fva_tm u.
Proof. unfold fva_tm, open_tm_wrt_tm; intros. pose proof (fv_open_upper_tm t 0 u). pose proof (fvc_open_upper_tm t 0 u). fsetdec. Qed.
Lemma fva_open_tm_lower : forall t u, fva_tm t [<=] fva_tm (open_tm_wrt_tm t u).
Proof. unfold fva_tm, open_tm_wrt_tm; intros. pose proof (fv_open_lower_tm t 0 u). pose proof (fvc_open_lower_tm t 0 u). fsetdec. Qed.
Lemma fva_openc_tm_upper : forall t u, fva_tm (open_tm_wrt_co t u) [<=] fva_tm t \u fva_co u.
Proof. unfold fva_tm, fva_co, open_tm_wrt_co; intros. pose proof (fv_openc_upper_tm t 0 u). pose proof (fvc_openc_upper_tm t 0 u). fsetdec. Qed.
Lemma fva_openc_tm_lower : forall t u, fva_tm t [<=] fva_tm (open_tm_wrt_co t u).
Proof. unfold fva_tm, open_tm_wrt_co; intros. pose proof (fv_openc_lower_tm t 0 u). pose proof (fvc_openc_lower_tm t 0 u). fsetdec. Qed.
Lemma fva_open_co_upper : forall t u, fva_co (open_co_wrt_tm t u) [<=] fva_co t \u fva_tm u.
Proof. unfold fva_tm, fva_co, open_co_wrt_tm; intros. pose proof (fv_open_upper_co t 0 u). pose proof (fvc_open_upper_co t 0 u). fsetdec. Qed.
Lemma fva_open_co_lower : forall t u, fva_co t [<=] fva_co (open_co_wrt_tm t u).
Proof. unfold fva_co, open_co_wrt_tm; intros. pose proof (fv_open_lower_co t 0 u). pose proof (fvc_open_lower_co t 0 u). fsetdec. Qed.
Lemma fva_openc_co_upper : forall t u, fva_co (open_co_wrt_co t u) [<=] fva_co t \u fva_co u.
Proof. unfold fva_co, open_co_wrt_co; intros. pose proof (fv_openc_upper_co t 0 u). pose proof (fvc_openc_upper_co t 0 u). fsetdec. Qed.
Lemma fva_openc_co_lower : forall t u, fva_co t [<=] fva_co (open_co_wrt_co t u).
Proof. unfold fva_co, open_co_wrt_co; intros. pose proof (fv_openc_lower_co t 0 u). pose proof (fvc_openc_lower_co t 0 u). fsetdec. Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

Scheme AnnPropWff_ind' := Induction for AnnPropWff Sort Prop
with AnnTyping_ind' := Induction for AnnTyping Sort Prop
with AnnIso_ind' := Induction for AnnIso Sort Prop
with AnnDefEq_ind' := Induction for AnnDefEq Sort Prop
with AnnCtx_ind' := Induction for AnnCtx Sort Prop.
Combined Scheme ann_mutind from AnnPropWff_ind', AnnTyping_ind', AnnIso_ind', AnnDefEq_ind', AnnCtx_ind'.

Lemma ann_ctx :
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G) /\
  (forall G, AnnCtx G -> True).
Proof. apply ann_mutind; intros; auto. Qed.
Definition Typing_Ctx := proj1 (proj2 ann_ctx).
Definition DefEq_Ctx := proj1 (proj2 (proj2 (proj2 ann_ctx))).
Definition Iso_Ctx := proj1 (proj2 (proj2 ann_ctx)).
Definition PropWff_Ctx := proj1 ann_ctx.

Lemma AnnCtx_uniq : forall G, AnnCtx G -> uniq G.
Proof. induction 1; auto. Qed.

Definition lc_sort s := match s with Tm A => lc_tm A | Co phi => lc_constraint phi end.

Ltac inv_lc := repeat match goal with
  | H : lc_tm (a_Pi _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_CPi _ _) |- _ => inversion H; subst; clear H
  | H : lc_constraint (Eq _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_Abs _ _ _) |- _ => inversion H; subst; clear H
  | H : lc_tm (a_CAbs _ _) |- _ => inversion H; subst; clear H
  end.

Ltac lc_bind :=
  let x := fresh "x" in pick fresh x;
  repeat match goal with H : forall _ : _, _ `notin` _ -> _ |- _ =>
     let h := fresh in pose proof (H x ltac:(fsetdec)) as h; clear H end; dsplit;
  first [eapply lc_Abs_ex | eapply lc_Pi_ex | eapply lc_CPi_ex | eapply lc_CAbs_ex | eapply lc_PiCong_ex
        | eapply lc_AbsCong_ex | eapply lc_CPiCong_ex | eapply lc_CAbsCong_ex]; eauto.

Lemma ann_lc :
  (forall G phi, AnnPropWff G phi -> lc_constraint phi) /\
  (forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> lc_co g /\ lc_tm a /\ lc_tm b) /\
  (forall G, AnnCtx G -> forall x s, binds x s G -> lc_sort s).
Proof.
  apply ann_mutind; intros; dsplit; auto.
  all: try solve [repeat split; auto; try (pick fresh x; edestruct H as [? ?]; eauto;
                                 eauto using lc_Pi_ex, lc_Abs_ex, lc_CPi_ex, lc_CAbs_ex)].
  all: try solve [match goal with H : lc_tm (a_Pi ?r ?A ?B) |- lc_tm (open_tm_wrt_tm ?B ?a) => apply (lc_open_Pi r A B a H); auto end].
  all: try solve [match goal with H : lc_tm (a_CPi ?p ?B) |- lc_tm (open_tm_wrt_co ?B ?g) => apply (lc_open_CPi p B g H); auto end].
  all: try solve [inv_lc; auto].
  all: try solve [eapply lc_open_CPi; eauto].
  all: try solve [eapply H; eauto].
  all: try solve [match goal with H : forall _ _, binds _ _ _ -> lc_sort _, b : binds _ _ _ |- _ =>
                    pose proof (H _ _ b) as Hb; simpl in Hb; inversion Hb; auto end].
  all: try solve [match goal with H : binds _ _ nil |- _ => inversion H end].
  all: try solve [match goal with H : binds _ _ (_ ++ _) |- _ =>
                    destruct H as [H|H]; [inversion H; subst; simpl; auto | eauto] end].
  all: try solve [lc_bind].
  all: try solve [lc_bind; match goal with e : forall _, _ -> open_tm_wrt_tm _ _ = _ |- _ =>
             rewrite e; auto; eapply lc_body_tm_tm; eauto end].
  all: try solve [let x := fresh "x" in pick fresh x; eapply (lc_Abs_ex _ _ _ x); auto;
    match goal with e : forall _, _ -> open_tm_wrt_tm _ _ = _ |- _ => rewrite e; auto end;
    eapply lc_open_Abs; eauto].
Qed.
Lemma Typing_lc1 : forall G a A, AnnTyping G a A -> lc_tm a.
Proof. intros. apply (proj1 (proj2 ann_lc)) in H. tauto. Qed.
Lemma Typing_lc2 : forall G a A, AnnTyping G a A -> lc_tm A.
Proof. intros. apply (proj1 (proj2 ann_lc)) in H. tauto. Qed.
Lemma DefEq_lc_co : forall G D g a b, AnnDefEq G D g a b -> lc_co g.
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 ann_lc)))) in H. tauto. Qed.
Lemma DefEq_lc1 : forall G D g a b, AnnDefEq G D g a b -> lc_tm a.
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 ann_lc)))) in H. tauto. Qed.
Lemma DefEq_lc2 : forall G D g a b, AnnDefEq G D g a b -> lc_tm b.
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 ann_lc)))) in H. tauto. Qed.
Lemma Iso_lc : forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2.
Proof. intros. apply (proj1 (proj2 (proj2 ann_lc))) in H. tauto. Qed.
Lemma PropWff_lc : forall G phi, AnnPropWff G phi -> lc_constraint phi.
Proof. apply ann_lc. Qed.

(** ** free variables of judgments *)
Ltac fva_fs := unfold fva_tm, fva_co, fva_constraint in *; simpl in *; fsetdec.

Ltac use_body H x :=
  let h := fresh "HB" in
  destruct (H x ltac:(auto)) as h; dsplit.

Lemma fvb_tt : forall B x (s : sort) (G : context), fva_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom (x ~ s ++ G) -> x `notin` fva_tm B -> fva_tm B [<=] dom G.
Proof. intros. pose proof (fva_open_tm_lower B (a_Var_f x)). simpl in *. fsetdec. Qed.
Lemma fvb_tc : forall B x (s : sort) (G : context), fva_tm (open_tm_wrt_co B (g_Var_f x)) [<=] dom (x ~ s ++ G) -> x `notin` fva_tm B -> fva_tm B [<=] dom G.
Proof. intros. pose proof (fva_openc_tm_lower B (g_Var_f x)). simpl in *. fsetdec. Qed.
Lemma fvb_ct : forall B x (s : sort) (G : context), fva_co (open_co_wrt_tm B (a_Var_f x)) [<=] dom (x ~ s ++ G) -> x `notin` fva_co B -> fva_co B [<=] dom G.
Proof. intros. pose proof (fva_open_co_lower B (a_Var_f x)). simpl in *. fsetdec. Qed.
Lemma fvb_cc : forall B x (s : sort) (G : context), fva_co (open_co_wrt_co B (g_Var_f x)) [<=] dom (x ~ s ++ G) -> x `notin` fva_co B -> fva_co B [<=] dom G.
Proof. intros. pose proof (fva_openc_co_lower B (g_Var_f x)). simpl in *. fsetdec. Qed.
Lemma fvb_eq : forall b3 b2 g1 y S, open_tm_wrt_tm b3 (a_Var_f y) = open_tm_wrt_tm b2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  fva_tm b2 [<=] S -> fva_co g1 [<=] S -> y `notin` fva_tm b3 -> fva_tm b3 [<=] S.
Proof.
  intros. pose proof (fva_open_tm_lower b3 (a_Var_f y)). rewrite H in H3.
  pose proof (fva_open_tm_upper b2 (a_Conv (a_Var_f y) (g_Sym g1))). unfold fva_tm, fva_co in *. simpl in *. fsetdec.
Qed.

Ltac keep_fresh y := match goal with F : y `notin` _ |- _ => clear - F end.

Ltac fv_bind :=
  let y := fresh "y" in pick fresh y;
  repeat match goal with H : forall _ : _, _ `notin` _ -> _ |- _ =>
     let h := fresh in pose proof (H y ltac:(fsetdec)) as h; clear H end; dsplit;
  repeat match goal with
   | h : fva_tm (open_tm_wrt_tm ?t (a_Var_f y)) [<=] dom (y ~ _ ++ ?G) |- _ =>
        apply fvb_tt in h; [| keep_fresh y; unfold fva_tm; fsetdec]
   | h : fva_tm (open_tm_wrt_co ?t (g_Var_f y)) [<=] dom (y ~ _ ++ ?G) |- _ =>
        apply fvb_tc in h; [| keep_fresh y; unfold fva_tm; fsetdec]
   | h : fva_co (open_co_wrt_tm ?t (a_Var_f y)) [<=] dom (y ~ _ ++ ?G) |- _ =>
        apply fvb_ct in h; [| keep_fresh y; unfold fva_co; fsetdec]
   | h : fva_co (open_co_wrt_co ?t (g_Var_f y)) [<=] dom (y ~ _ ++ ?G) |- _ =>
        apply fvb_cc in h; [| keep_fresh y; unfold fva_co; fsetdec]
   end;
  try match goal with e : open_tm_wrt_tm ?b3 (a_Var_f y) = open_tm_wrt_tm ?b2 _ |- _ [<=] dom ?G =>
        assert (fva_tm b3 [<=] dom G) by (eapply fvb_eq; [ apply e | auto | auto | keep_fresh y; unfold fva_tm; fsetdec ])
      end;
  repeat match goal with H : context [y] |- _ => clear H end; fva_fs.

Lemma ann_fv :
  (forall G phi, AnnPropWff G phi -> fva_constraint phi [<=] dom G) /\
  (forall G a A, AnnTyping G a A -> fva_tm a [<=] dom G /\ fva_tm A [<=] dom G) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> fva_co g [<=] dom G /\ fva_constraint p1 [<=] dom G /\ fva_constraint p2 [<=] dom G) /\
  (forall G D g a b, AnnDefEq G D g a b -> fva_co g [<=] dom G /\ fva_tm a [<=] dom G /\ fva_tm b [<=] dom G) /\
  (forall G, AnnCtx G -> forall x s, binds x s G -> fva_sort s [<=] dom G).
Proof.
  apply ann_mutind; intros; dsplit; try solve [repeat split; fva_fs].
  all: try solve [match goal with |- context [open_tm_wrt_tm ?t ?u] => pose proof (fva_open_tm_upper t u); fva_fs end].
  all: try solve [match goal with |- context [open_tm_wrt_co ?t ?u] => pose proof (fva_openc_tm_upper t u); fva_fs end].
  all: try solve [match goal with b : binds _ _ _ , H : forall _ _, binds _ _ _ -> _ |- _ =>
      pose proof (H _ _ b); apply binds_In in b; simpl in *; fva_fs end].
  all: try solve [match goal with H : binds _ _ nil |- _ => inversion H end].
  all: try solve [match goal with H : binds _ _ (_ ++ _) |- _ =>
                    destruct H as [H|H]; [inversion H; subst; simpl; fva_fs | simpl; eauto; fva_fs] end].
  all: try solve [match goal with H : binds _ _ (_ ++ _) , IH : forall _ _, binds _ _ _ -> _ |- _ =>
                    destruct H as [H|H]; [inversion H; subst; simpl; fva_fs | pose proof (IH _ _ H); simpl in *; fva_fs] end].
  all: try solve [fv_bind].
Qed.
Lemma Typing_fv : forall G a A, AnnTyping G a A -> fva_tm a [<=] dom G /\ fva_tm A [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma DefEq_fv : forall G D g a b, AnnDefEq G D g a b -> fva_co g [<=] dom G /\ fva_tm a [<=] dom G /\ fva_tm b [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma Ctx_fv : forall G, AnnCtx G -> forall x s, binds x s G -> fva_sort s [<=] dom G.
Proof. apply ann_fv. Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** monotonicity in the available props *)
Ltac spec_D :=
  try match goal with C : forall c, c `in` ?D -> c `in` dom ?G -> c `in` ?D' |- _ =>
    repeat match goal with H : forall D'', (forall c, c `in` D -> c `in` dom G -> c `in` D'') -> _ |- _ =>
      specialize (H D' C) end end.

Lemma ann_Dmono :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnIso G D' g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnDefEq G D' g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto; spec_D.
  all: try solve [econstructor; eassumption].
  all: try solve [econstructor; try eassumption; match goal with H : forall _, _ -> _ -> _ `in` _ |- _ => apply H; eauto using binds_In end].
  all: try solve [match goal with
   H : forall x, x `notin` ?L -> forall D0, (forall c, c `in` ?D -> _ -> _) -> _ ,
   C : forall c, c `in` ?D -> c `in` dom ?G -> c `in` ?D1 |- _ =>
     first [eapply An_PiCong with (L := L \u D) | eapply An_AbsCong with (L := L \u D)
           | eapply An_CPiCong with (L := L \u D) | eapply An_CAbsCong with (L := L \u D)];
     try eassumption; intros;
     first [ apply H; [fsetdec|]; intros; simpl in *; apply C; auto; fsetdec
           | match goal with h : forall x, x `notin` L -> _ |- _ => apply h; fsetdec end ]
   end].
Qed.
Lemma DefEq_Dmono : forall G D g a b, AnnDefEq G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnDefEq G D' g a b.
Proof. apply ann_Dmono. Qed.
Lemma Iso_Dmono : forall G D g a b, AnnIso G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnIso G D' g a b.
Proof. apply ann_Dmono. Qed.
Lemma DefEq_dom : forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (dom G) g a b.
Proof. intros. eapply DefEq_Dmono; eauto. Qed.
Lemma DefEq_sub : forall G D D' g a b, AnnDefEq G D g a b -> D [<=] D' -> AnnDefEq G D' g a b.
Proof. intros. eapply DefEq_Dmono; eauto. Qed.

(** ** weakening *)
Definition ctx_incl (G G' : context) := forall x s, binds x s G -> binds x s G'.

Lemma ctx_incl_dom : forall G G', ctx_incl G G' -> dom G [<=] dom G'.
Proof.
  induction G as [|[y s] G]; simpl; intros G' H z Hz. fsetdec.
  apply add_iff in Hz. destruct Hz.
  - subst. eapply binds_In. apply H. auto.
  - apply IHG; auto. intros ? ? ?. apply H. auto.
Qed.
Lemma ctx_incl_cons : forall G G' x s, ctx_incl G G' -> ctx_incl (x ~ s ++ G) (x ~ s ++ G').
Proof. unfold ctx_incl, binds. intros. simpl in *. destruct H0 as [H0|H0]; [left; auto | right; apply H; auto]. Qed.
Lemma DefEq_dom_weak : forall G G' g a b, AnnDefEq G' (dom G) g a b -> ctx_incl G G' -> AnnDefEq G' (dom G') g a b.
Proof. intros. eapply DefEq_sub; eauto. apply ctx_incl_dom; auto. Qed.

Lemma inv_Pi_Star : forall G rho A B T, AnnTyping G (a_Pi rho A B) T -> AnnTyping G A a_Star.
Proof. intros. inversion H; auto. Qed.
Lemma inv_CPi_wff : forall G phi B T, AnnTyping G (a_CPi phi B) T -> AnnPropWff G phi.
Proof. intros. inversion H; auto. Qed.
Lemma inv_CAbs_wff : forall G phi B T, AnnTyping G (a_CAbs phi B) T -> AnnPropWff G phi.
Proof. intros. inversion H; auto. Qed.

Ltac spec_W :=
  try match goal with HC : AnnCtx ?G', HI : ctx_incl ?G ?G' |- _ =>
   repeat match goal with H : forall G'', AnnCtx G'' -> ctx_incl G G'' -> _ |- _ => specialize (H G' HC HI) end;
   repeat match goal with H : AnnDefEq G' (dom G) _ _ _ |- _ =>
     let h := fresh in pose proof (DefEq_dom_weak _ _ _ _ _ H HI) as h; clear H end
  end.

Ltac wk_side := first [ eassumption | eapply inv_Pi_Star; eassumption
                      | eapply inv_CPi_wff; eassumption | eapply inv_CAbs_wff; eassumption ].

Lemma ann_weaken :
  (forall G phi, AnnPropWff G phi -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnPropWff G' phi) /\
  (forall G a A, AnnTyping G a A -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnTyping G' a A) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnIso G' D g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnDefEq G' D g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto; spec_W.
  all: try solve [econstructor; eassumption].
  all: try solve [econstructor; try eassumption; match goal with H : ctx_incl _ _ |- _ => apply H; assumption end].
  all: try solve [match goal with
    H : forall x, x `notin` ?L -> forall G'', AnnCtx G'' -> ctx_incl _ G'' -> _ , HC : AnnCtx ?G' |- _ =>
     first [eapply An_Pi with (L := L \u dom G') | eapply An_Abs with (L := L \u dom G')
           | eapply An_CPi with (L := L \u dom G') | eapply An_CAbs with (L := L \u dom G')
           | eapply An_PiCong with (L := L \u dom G') | eapply An_AbsCong with (L := L \u dom G')
           | eapply An_CPiCong with (L := L \u dom G') | eapply An_CAbsCong with (L := L \u dom G')];
     try eassumption; intros;
     first [ apply H; [fsetdec | econstructor; [exact HC | wk_side | fsetdec] | apply ctx_incl_cons; assumption]
           | match goal with h : forall x, x `notin` L -> _ |- _ => apply h; fsetdec end ]
    end].
  all: try solve [match goal with b0 : binds _ _ ?G, HI : ctx_incl ?G _ |- _ => eapply An_Assn; [eassumption | apply HI; exact b0 | eassumption] end].
Qed.
Lemma Typing_weaken : forall G a A, AnnTyping G a A -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnTyping G' a A.
Proof. apply ann_weaken. Qed.
Lemma DefEq_weaken : forall G D g a b, AnnDefEq G D g a b -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnDefEq G' D g a b.
Proof. apply ann_weaken. Qed.
Lemma PropWff_weaken : forall G phi, AnnPropWff G phi -> forall G', AnnCtx G' -> ctx_incl G G' -> AnnPropWff G' phi.
Proof. apply ann_weaken. Qed.
Lemma ctx_incl_app : forall G1 G2, ctx_incl G1 (G2 ++ G1).
Proof. unfold ctx_incl. intros. apply binds_app_3; auto. Qed.
Lemma ctx_incl_nil : forall G, ctx_incl nil G.
Proof. unfold ctx_incl. intros. inversion H. Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** substitution of terms *)
Definition subst_sort u x s :=
  match s with Tm A => Tm (subst_tm_tm u x A) | Co p => Co (subst_tm_constraint u x p) end.

Lemma AnnCtx_strengthen : forall G2 G1, AnnCtx (G2 ++ G1) -> AnnCtx G1.
Proof. induction G2 as [|[y s] G2]; simpl; intros; auto. inversion H; subst; eauto. Qed.

Lemma ctx_fresh_binds : forall G2 x s G1 y s', AnnCtx (G2 ++ x ~ s ++ G1) -> binds y s' G1 -> x `notin` fva_sort s'.
Proof.
  intros. pose proof (AnnCtx_strengthen _ _ H) as H1. simpl in H1. inversion H1; subst;
  pose proof (Ctx_fv _ ltac:(eassumption) _ _ H0); fsetdec.
Qed.
Lemma ctx_fresh_dom : forall G2 x s G1, AnnCtx (G2 ++ x ~ s ++ G1) -> x `notin` dom G1 /\ x `notin` dom G2.
Proof.
  intros. apply AnnCtx_uniq in H. split.
  - apply uniq_app_2 in H. simpl in H. inversion H; auto.
  - eapply fresh_mid_head; eauto.
Qed.

Lemma subst_sort_fresh : forall u x s, x `notin` fva_sort s -> subst_sort u x s = s.
Proof.
  destruct s; simpl; unfold fva_tm, fva_constraint; intros; f_equal; apply subst_fresh_tm || apply subst_fresh_constraint; fsetdec.
Qed.

Lemma binds_subst_ctx : forall G2 x A G1 y s u, AnnCtx (G2 ++ x ~ Tm A ++ G1) ->
  binds y s (G2 ++ x ~ Tm A ++ G1) -> y <> x -> binds y (subst_sort u x s) (map (subst_sort u x) G2 ++ G1).
Proof.
  intros. apply binds_app_1 in H0. destruct H0.
  - apply binds_app_2. apply binds_map_2. auto.
  - apply binds_app_1 in H0. destruct H0. simpl in H0. destruct H0 as [H0|H0]; [inversion H0; subst; congruence | inversion H0].
    apply binds_app_3. rewrite subst_sort_fresh; auto. eapply ctx_fresh_binds; eauto.
Qed.

Lemma subst_eq_tt : forall B3 B2 g1 y u x, y <> x -> lc_tm u ->
  (open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1))) ->
  open_tm_wrt_tm (subst_tm_tm u x B3) (a_Var_f y) = open_tm_wrt_tm (subst_tm_tm u x B2) (a_Conv (a_Var_f y) (g_Sym (subst_tm_co u x g1))).
Proof.
  intros. rewrite <- subst_open_var_tm; auto. rewrite H1. rewrite subst_open_tm_wrt_tm; auto.
  simpl. destruct_if; congruence.
Qed.
Lemma subst_eq_tc : forall B3 B2 g1 c u x, lc_tm u ->
  (open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) ->
  open_tm_wrt_co (subst_tm_tm u x B3) (g_Var_f c) = open_tm_wrt_co (subst_tm_tm u x B2) (g_Cast (g_Var_f c) (g_Sym (subst_tm_co u x g1))).
Proof.
  intros. rewrite <- subst_openc_var_tm; auto. rewrite H0. rewrite subst_open_tm_wrt_co; auto.
Qed.

Lemma RhoCheck_subst : forall rho y a u x, RhoCheck rho y (erase_tm (open_tm_wrt_tm a (a_Var_f y))) ->
  y <> x -> y `notin` fv_tm_tm_tm u -> lc_tm u ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (subst_tm_tm u x a) (a_Var_f y))).
Proof.
  intros. rewrite <- subst_open_var_tm; auto. rewrite erase_subst_tm.
  inversion H; subst; constructor; auto.
  pose proof (fv_subst_upper_tm (erase_tm (open_tm_wrt_tm a (a_Var_f y))) (erase_tm u) x).
  pose proof (fv_erase_tm u). fsetdec.
Qed.

Lemma erase_eq_subst : forall A B u x, erase_tm A = erase_tm B -> erase_tm (subst_tm_tm u x A) = erase_tm (subst_tm_tm u x B).
Proof. intros. rewrite !erase_subst_tm. congruence. Qed.

Lemma dom_subst_ctx : forall G2 x s G1 u, dom (map (subst_sort u x) G2 ++ G1) [<=] dom (G2 ++ x ~ s ++ G1).
Proof. intros. rewrite !dom_app, dom_map. simpl. fsetdec. Qed.

Lemma subst_var_case : forall G2 x A G1 u y B,
  AnnCtx (G2 ++ x ~ Tm A ++ G1) -> AnnCtx (map (subst_sort u x) G2 ++ G1) -> AnnTyping G1 u A ->
  binds y (Tm B) (G2 ++ x ~ Tm A ++ G1) ->
  AnnTyping (map (subst_sort u x) G2 ++ G1) (if y == x then u else a_Var_f y) (subst_tm_tm u x B).
Proof.
  intros. destruct_if.
  - subst. assert (B = A). { apply AnnCtx_uniq in H. eapply binds_mid_eq in H2; eauto. inversion H2; auto. } subst.
    rewrite subst_fresh_tm. eapply Typing_weaken; eauto using ctx_incl_app.
    destruct (Typing_fv _ _ _ H1). destruct (ctx_fresh_dom _ _ _ _ H). unfold fva_tm in *. fsetdec.
  - constructor; auto. eapply (binds_subst_ctx _ _ _ _ _ (Tm B)); eauto.
Qed.
Lemma subst_assn_case : forall G2 x A G1 u c a b A1,
  AnnCtx (G2 ++ x ~ Tm A ++ G1) -> binds c (Co (Eq a b A1)) (G2 ++ x ~ Tm A ++ G1) ->
  binds c (Co (Eq (subst_tm_tm u x a) (subst_tm_tm u x b) (subst_tm_tm u x A1))) (map (subst_sort u x) G2 ++ G1).
Proof.
  intros. eapply (binds_subst_ctx _ _ _ _ _ (Co (Eq a b A1))); eauto.
  intro; subst. apply AnnCtx_uniq in H. eapply binds_mid_eq in H0; eauto. discriminate.
Qed.

Ltac subst_body H y Hu :=
  match type of Hu with AnnTyping ?G1 ?u ?A =>
  match type of H with forall _, _ -> forall G1' G2' x' A' u', _ ~ ?s ++ ?G2 ++ ?x ~ Tm A ++ G1 = _ -> _ =>
    let h := fresh in
    pose proof (H y ltac:(fsetdec) G1 (y ~ s ++ G2) x A u eq_refl Hu) as h;
    repeat (rewrite subst_open_var_tm in h by (auto; fsetdec));
    repeat (rewrite subst_open_var_co in h by (auto; fsetdec));
    repeat (rewrite subst_openc_var_tm in h by auto);
    repeat (rewrite subst_openc_var_co in h by auto);
    simpl in h; simpl; exact h
  end end.

Ltac subst_bind :=
  match goal with
  | H : forall y, y `notin` ?L -> forall G1' G2' x' A' u', _ ~ _ ++ ?G2 ++ ?x ~ Tm ?A ++ ?G1 = _ -> _ ,
    Hu : AnnTyping ?G1 ?u ?A |- _ =>
     first [ eapply An_Pi with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_Abs with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_CPi with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_CAbs with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_PiCong with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_AbsCong with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_CPiCong with (L := L \u {{x}} \u fv_tm_tm_tm u)
           | eapply An_CAbsCong with (L := L \u {{x}} \u fv_tm_tm_tm u) ];
     first [ let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
     first [ subst_body H y Hu
           | match goal with H' : forall y, y `notin` L -> forall G1' G2' x' A' u', _ |- _ => subst_body H' y Hu end
           | apply subst_eq_tt; [fsetdec | auto | match goal with e : forall y, y `notin` L -> _ = _ |- _ => apply e; fsetdec end]
           | apply subst_eq_tc; [auto | match goal with e : forall y, y `notin` L -> _ = _ |- _ => apply e; fsetdec end]
           | apply RhoCheck_subst; [match goal with r : forall y, y `notin` L -> RhoCheck _ _ _ |- _ => apply r; fsetdec end | fsetdec | fsetdec | auto] ]
     | eassumption ]
  end.

Ltac spec_S :=
  try match goal with Hu : AnnTyping ?G1 ?u ?A ,
     H0 : forall G1' G2' x' A' u', ?G2 ++ ?x ~ Tm ?A ++ ?G1 = _ -> _ |- _ =>
  repeat match goal with H : forall G1' G2' x' A' u', G2 ++ x ~ Tm A ++ G1 = G2' ++ x' ~ Tm A' ++ G1' -> AnnTyping G1' u' A' -> _ |- _ =>
      specialize (H G1 G2 x A u eq_refl Hu) end;
  repeat match goal with H : AnnDefEq (map _ _ ++ _) (dom (_ ++ _ ++ G1)) _ _ _ |- _ =>
     let h := fresh in pose proof (DefEq_dom _ _ _ _ _ H) as h; clear H end;
  repeat match goal with hb : Beta (erase_tm ?A1) (erase_tm ?B1), Hlc : lc_tm u |- _ =>
     lazymatch A1 with subst_tm_tm _ _ _ => fail | _ => idtac end;
     let h := fresh in pose proof (Beta_subst _ _ (erase_tm u) x hb (lc_erase_tm _ Hlc)) as h;
     rewrite <- !erase_subst_tm in h; clear hb end;
  repeat match goal with e : erase_tm ?A1 = erase_tm ?B1 |- _ =>
     lazymatch A1 with subst_tm_tm _ _ _ => fail | _ => idtac end;
     let h := fresh in pose proof (erase_eq_subst A1 B1 u x e) as h; clear e end
  end.

Lemma ann_subst :
  (forall G0 phi, AnnPropWff G0 phi -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 -> AnnTyping G1 u A ->
      AnnPropWff (map (subst_sort u x) G2 ++ G1) (subst_tm_constraint u x phi)) /\
  (forall G0 a B, AnnTyping G0 a B -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 -> AnnTyping G1 u A ->
      AnnTyping (map (subst_sort u x) G2 ++ G1) (subst_tm_tm u x a) (subst_tm_tm u x B)) /\
  (forall G0 D g p1 p2, AnnIso G0 D g p1 p2 -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 -> AnnTyping G1 u A ->
      AnnIso (map (subst_sort u x) G2 ++ G1) D (subst_tm_co u x g) (subst_tm_constraint u x p1) (subst_tm_constraint u x p2)) /\
  (forall G0 D g a b, AnnDefEq G0 D g a b -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 -> AnnTyping G1 u A ->
      AnnDefEq (map (subst_sort u x) G2 ++ G1) D (subst_tm_co u x g) (subst_tm_tm u x a) (subst_tm_tm u x b)) /\
  (forall G0, AnnCtx G0 -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 -> AnnTyping G1 u A ->
      AnnCtx (map (subst_sort u x) G2 ++ G1)).
Proof.
  apply ann_mutind; intros; subst.
  all: try match goal with Hu : AnnTyping ?G1 ?u ?A |- _ =>
         let h := fresh "Hlc" in assert (h : lc_tm u) by (eapply Typing_lc1; eauto) end.
  all: spec_S; simpl.
  all: try solve [econstructor; eassumption].
  all: try solve [rewrite subst_open_tm_wrt_tm; auto; econstructor; eassumption].
  all: try solve [rewrite subst_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [rewrite !subst_open_tm_wrt_tm; auto; econstructor; eassumption].
  all: try solve [rewrite !subst_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [simpl in *; rewrite subst_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [eapply subst_var_case; eassumption].
  all: try solve [eapply An_Assn; [eassumption | eapply (subst_assn_case); eassumption | eassumption]].
  all: try solve [match goal with b : binds _ (Ax _ ?A) an_toplevel |- _ =>
     pose proof b as b'; apply binds_an_toplevel in b'; dsplit; subst;
     rewrite subst_fresh_tm; [econstructor; eassumption | simpl; fsetdec] end].
  all: try solve [match goal with H : nil = ?G2 ++ _ |- _ => destruct G2; simpl in H; discriminate end].
  all: try solve [match goal with H : (?y ~ ?s ++ ?G) = ?G2 ++ ?x ~ Tm ?A ++ ?G1 |- _ =>
       destruct G2 as [|[z s'] G2]; simpl in H; inversion H; subst; simpl;
       first [ assumption | econstructor;
         [ match goal with IH : forall G1' G2' x' A' u', _ = _ -> AnnTyping _ _ _ -> AnnCtx _ |- _ => eapply IH; [reflexivity | eassumption] end
         | match goal with IH : forall G1' G2' x' A' u', _ = _ -> AnnTyping _ _ _ -> _ |- _ => eapply IH; [reflexivity | eassumption] end
         | match goal with
             | n : ?z `notin` dom (?G2 ++ ?x ~ ?s ++ ?G1) |- ?z `notin` dom (map (subst_sort ?u _) _ ++ _) => pose proof (dom_subst_ctx G2 x s G1 u); fsetdec
             | n : ?z `notin` dom (?G2 ++ (?x, ?s) :: ?G1) |- ?z `notin` dom (map (subst_sort ?u _) _ ++ _) => pose proof (dom_subst_ctx G2 x s G1 u); fsetdec end ] ] end].
  all: try solve [simpl in *; rewrite !subst_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [subst_bind].
  all: try solve [simpl in *; subst_bind].
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** substitution of coercions *)
Definition substc_sort g c s :=
  match s with Tm A => Tm (subst_co_tm g c A) | Co p => Co (subst_co_constraint g c p) end.

Lemma substc_sort_fresh : forall u x s, x `notin` fva_sort s -> substc_sort u x s = s.
Proof.
  destruct s; simpl; unfold fva_tm, fva_constraint; intros; f_equal; apply substc_fresh_tm || apply substc_fresh_constraint; fsetdec.
Qed.

Lemma binds_substc_ctx : forall G2 x p G1 y s u, AnnCtx (G2 ++ x ~ Co p ++ G1) ->
  binds y s (G2 ++ x ~ Co p ++ G1) -> y <> x -> binds y (substc_sort u x s) (map (substc_sort u x) G2 ++ G1).
Proof.
  intros. apply binds_app_1 in H0. destruct H0.
  - apply binds_app_2. apply binds_map_2. auto.
  - apply binds_app_1 in H0. destruct H0. simpl in H0. destruct H0 as [H0|H0]; [inversion H0; subst; congruence | inversion H0].
    apply binds_app_3. rewrite substc_sort_fresh; auto. eapply ctx_fresh_binds; eauto.
Qed.
Lemma dom_substc_ctx : forall G2 x s G1 u, dom (map (substc_sort u x) G2 ++ G1) [<=] dom (G2 ++ x ~ s ++ G1).
Proof. intros. rewrite !dom_app, dom_map. simpl. fsetdec. Qed.

Lemma substc_eq_tt : forall B3 B2 g1 y u x, lc_co u ->
  (open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1))) ->
  open_tm_wrt_tm (subst_co_tm u x B3) (a_Var_f y) = open_tm_wrt_tm (subst_co_tm u x B2) (a_Conv (a_Var_f y) (g_Sym (subst_co_co u x g1))).
Proof.
  intros. rewrite <- substc_open_var_tm; auto. rewrite H0. rewrite substc_open_tm_wrt_tm; auto.
Qed.
Lemma substc_eq_tc : forall B3 B2 g1 c u x, c <> x -> lc_co u ->
  (open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) ->
  open_tm_wrt_co (subst_co_tm u x B3) (g_Var_f c) = open_tm_wrt_co (subst_co_tm u x B2) (g_Cast (g_Var_f c) (g_Sym (subst_co_co u x g1))).
Proof.
  intros. rewrite <- substc_openc_var_tm; auto. rewrite H1. rewrite substc_open_tm_wrt_co; auto.
  simpl. destruct_if; congruence.
Qed.
Lemma RhoCheck_substc : forall rho y a u x, RhoCheck rho y (erase_tm (open_tm_wrt_tm a (a_Var_f y))) -> lc_co u ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (subst_co_tm u x a) (a_Var_f y))).
Proof. intros. rewrite <- substc_open_var_tm; auto. rewrite erase_substc_tm. auto. Qed.

Lemma substc_var_case : forall G2 c p G1 u y B,
  AnnCtx (G2 ++ c ~ Co p ++ G1) -> AnnCtx (map (substc_sort u c) G2 ++ G1) ->
  binds y (Tm B) (G2 ++ c ~ Co p ++ G1) ->
  AnnTyping (map (substc_sort u c) G2 ++ G1) (a_Var_f y) (subst_co_tm u c B).
Proof.
  intros. constructor; auto. eapply (binds_substc_ctx _ _ _ _ _ (Tm B)); eauto.
  intro; subst. apply AnnCtx_uniq in H. eapply binds_mid_eq in H1; eauto. discriminate.
Qed.

Lemma substc_assn_case : forall G2 c a0 b0 A0 G1 g c' a b A1 D,
  AnnCtx (G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1) -> AnnCtx (map (substc_sort g c) G2 ++ G1) ->
  AnnDefEq G1 (dom G1) g a0 b0 ->
  binds c' (Co (Eq a b A1)) (G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1) -> c' `in` D ->
  AnnDefEq (map (substc_sort g c) G2 ++ G1) (D \u dom G1) (if c' == c then g else g_Var_f c')
     (subst_co_tm g c a) (subst_co_tm g c b).
Proof.
  intros. destruct_if.
  - subst. assert (Eq a b A1 = Eq a0 b0 A0). { apply AnnCtx_uniq in H. eapply binds_mid_eq in H2; eauto. inversion H2; auto. }
    inversion H4; subst.
    destruct (DefEq_fv _ _ _ _ _ H1) as [? [? ?]]. destruct (ctx_fresh_dom _ _ _ _ H).
    rewrite !substc_fresh_tm; try (unfold fva_tm in *; fsetdec).
    eapply DefEq_sub. eapply DefEq_weaken; eauto using ctx_incl_app. fsetdec.
  - eapply An_Assn; eauto. eapply (binds_substc_ctx _ _ _ _ _ (Co (Eq a b A1))); eauto.
Qed.

Lemma erase_eq_substc : forall A B u x, erase_tm A = erase_tm B -> erase_tm (subst_co_tm u x A) = erase_tm (subst_co_tm u x B).
Proof. intros. rewrite !erase_substc_tm. congruence. Qed.

Ltac spec_C :=
  try match goal with Hg : AnnDefEq ?G1 (dom ?G1) ?g ?a0 ?b0 ,
     H0 : forall G1' G2' c' a0' b0' A0' g', ?G2 ++ ?c ~ Co (Eq ?a0 ?b0 ?A0) ++ ?G1 = _ -> _ |- _ =>
  repeat match goal with H : forall G1' G2' c' a0' b0' A0' g', G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 = _ -> _ |- _ =>
      specialize (H G1 G2 c a0 b0 A0 g eq_refl Hg) end;
  repeat match goal with H : AnnDefEq (map _ _ ++ _) (dom (_ ++ _ ++ G1) \u dom G1) _ _ _ |- _ =>
     let h := fresh in pose proof (DefEq_dom _ _ _ _ _ H) as h; clear H end;
  repeat match goal with e : erase_tm ?A1 = erase_tm ?B1 |- _ =>
     lazymatch A1 with subst_co_tm _ _ _ => fail | _ => idtac end;
     let h := fresh in pose proof (erase_eq_substc A1 B1 g c e) as h; clear e end;
  repeat match goal with hb : Beta (erase_tm ?A1) (erase_tm ?B1) |- _ =>
     lazymatch A1 with subst_co_tm _ _ _ => fail | _ => idtac end;
     let h := fresh in assert (h : Beta (erase_tm (subst_co_tm g c A1)) (erase_tm (subst_co_tm g c B1)))
       by (rewrite !erase_substc_tm; exact hb); clear hb end
  end.

Ltac substc_body H y Hg :=
  match type of Hg with AnnDefEq ?G1 _ ?g ?a0 ?b0 =>
  match type of H with forall _, _ -> forall G1' G2' c' a0' b0' A0' g', _ ~ ?s ++ ?G2 ++ ?c ~ Co (Eq a0 b0 ?A0) ++ G1 = _ -> _ =>
    let h := fresh in
    pose proof (H y ltac:(fsetdec) G1 (y ~ s ++ G2) c a0 b0 A0 g eq_refl Hg) as h;
    repeat (rewrite substc_open_var_tm in h by auto);
    repeat (rewrite substc_open_var_co in h by auto);
    repeat (rewrite substc_openc_var_tm in h by (auto; fsetdec));
    repeat (rewrite substc_openc_var_co in h by (auto; fsetdec));
    simpl in h; simpl; exact h
  end end.

Ltac substc_bind :=
  match goal with
  | H : forall y, y `notin` ?L -> forall G1' G2' c' a0' b0' A0' g', _ ~ _ ++ ?G2 ++ ?c ~ Co (Eq ?a0 ?b0 ?A0) ++ ?G1 = _ -> _ ,
    Hg : AnnDefEq ?G1 (dom ?G1) ?g ?a0 ?b0 |- _ =>
     first [ eapply An_Pi with (L := L \u {{c}})
           | eapply An_Abs with (L := L \u {{c}})
           | eapply An_CPi with (L := L \u {{c}})
           | eapply An_CAbs with (L := L \u {{c}})
           | eapply An_PiCong with (L := L \u {{c}})
           | eapply An_AbsCong with (L := L \u {{c}})
           | eapply An_CPiCong with (L := L \u {{c}})
           | eapply An_CAbsCong with (L := L \u {{c}}) ];
     first [ let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
     first [ substc_body H y Hg
           | match goal with H' : forall y, y `notin` L -> forall G1' G2' c' a0' b0' A0' g', _ |- _ => substc_body H' y Hg end
           | apply substc_eq_tt; [auto | match goal with e : forall y, y `notin` L -> _ = _ |- _ => apply e; fsetdec end]
           | apply substc_eq_tc; [fsetdec | auto | match goal with e : forall y, y `notin` L -> _ = _ |- _ => apply e; fsetdec end]
           | apply RhoCheck_substc; [match goal with r : forall y, y `notin` L -> RhoCheck _ _ _ |- _ => apply r; fsetdec end | auto] ]
     | eassumption ]
  end.

Lemma ann_substc :
  (forall G0 phi, AnnPropWff G0 phi -> forall G1 G2 c a0 b0 A0 g, G0 = G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 -> AnnDefEq G1 (dom G1) g a0 b0 ->
      AnnPropWff (map (substc_sort g c) G2 ++ G1) (subst_co_constraint g c phi)) /\
  (forall G0 a B, AnnTyping G0 a B -> forall G1 G2 c a0 b0 A0 g, G0 = G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 -> AnnDefEq G1 (dom G1) g a0 b0 ->
      AnnTyping (map (substc_sort g c) G2 ++ G1) (subst_co_tm g c a) (subst_co_tm g c B)) /\
  (forall G0 D h p1 p2, AnnIso G0 D h p1 p2 -> forall G1 G2 c a0 b0 A0 g, G0 = G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 -> AnnDefEq G1 (dom G1) g a0 b0 ->
      AnnIso (map (substc_sort g c) G2 ++ G1) (D \u dom G1) (subst_co_co g c h) (subst_co_constraint g c p1) (subst_co_constraint g c p2)) /\
  (forall G0 D h a b, AnnDefEq G0 D h a b -> forall G1 G2 c a0 b0 A0 g, G0 = G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 -> AnnDefEq G1 (dom G1) g a0 b0 ->
      AnnDefEq (map (substc_sort g c) G2 ++ G1) (D \u dom G1) (subst_co_co g c h) (subst_co_tm g c a) (subst_co_tm g c b)) /\
  (forall G0, AnnCtx G0 -> forall G1 G2 c a0 b0 A0 g, G0 = G2 ++ c ~ Co (Eq a0 b0 A0) ++ G1 -> AnnDefEq G1 (dom G1) g a0 b0 ->
      AnnCtx (map (substc_sort g c) G2 ++ G1)).
Proof.
  apply ann_mutind; intros; subst.
  all: try match goal with Hg : AnnDefEq ?G1 (dom ?G1) ?g ?a0 ?b0 |- context [subst_co_co ?g _ _] =>
         let h := fresh "Hlc" in assert (h : lc_co g) by (eapply DefEq_lc_co; eauto) end.
  all: try match goal with Hg : AnnDefEq ?G1 (dom ?G1) ?g ?a0 ?b0 |- context [subst_co_tm ?g _ _] =>
         let h := fresh "Hlc" in assert (h : lc_co g) by (eapply DefEq_lc_co; eauto) end.
  all: try match goal with Hg : AnnDefEq ?G1 (dom ?G1) ?g ?a0 ?b0 |- context [subst_co_constraint ?g _ _] =>
         let h := fresh "Hlc" in assert (h : lc_co g) by (eapply DefEq_lc_co; eauto) end.
  all: spec_C; simpl.
  all: try solve [econstructor; eassumption].
  all: try solve [simpl in *; rewrite substc_open_tm_wrt_tm; auto; econstructor; eassumption].
  all: try solve [simpl in *; rewrite substc_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [simpl in *; rewrite !substc_open_tm_wrt_tm; auto; econstructor; eassumption].
  all: try solve [simpl in *; rewrite !substc_open_tm_wrt_co; auto; econstructor; eassumption].
  all: try solve [eapply substc_var_case; eassumption].
  all: try solve [eapply substc_assn_case; eassumption].
  all: try solve [match goal with b : binds _ (Ax _ ?A) an_toplevel |- _ =>
     pose proof b as b'; apply binds_an_toplevel in b'; dsplit; subst;
     rewrite substc_fresh_tm; [econstructor; eassumption | simpl; fsetdec] end].
  all: try solve [match goal with H : nil = ?G2 ++ _ |- _ => destruct G2; simpl in H; discriminate end].
  all: try solve [match goal with H : (?y ~ ?s ++ ?G) = ?G2 ++ ?x ~ Co ?p ++ ?G1 |- _ =>
       destruct G2 as [|[z s'] G2]; simpl in H; inversion H; subst; simpl;
       first [ assumption | econstructor;
         [ match goal with IH : forall G1' G2' c' a0' b0' A0' g', _ = _ -> AnnDefEq _ _ _ _ _ -> AnnCtx _ |- _ => eapply IH; [reflexivity | eassumption] end
         | match goal with IH : forall G1' G2' c' a0' b0' A0' g', _ = _ -> AnnDefEq _ _ _ _ _ -> _ |- _ => eapply IH; [reflexivity | eassumption] end
         | match goal with
             | n : ?z `notin` dom (?G2 ++ ?x ~ ?s ++ ?G1) |- ?z `notin` dom (map (substc_sort ?u _) _ ++ _) => pose proof (dom_substc_ctx G2 x s G1 u); fsetdec
             | n : ?z `notin` dom (?G2 ++ (?x, ?s) :: ?G1) |- ?z `notin` dom (map (substc_sort ?u _) _ ++ _) => pose proof (dom_substc_ctx G2 x s G1 u); fsetdec end ] ] end].
  all: try solve [substc_bind].
  all: try solve [simpl in *; substc_bind].
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** corollaries of substitution *)
Lemma Typing_subst1 : forall x A G a B u, AnnTyping (x ~ Tm A ++ G) a B -> AnnTyping G u A ->
  AnnTyping G (subst_tm_tm u x a) (subst_tm_tm u x B).
Proof. intros. pose proof (proj1 (proj2 ann_subst) _ _ _ H G nil x A u eq_refl H0). simpl in H1. auto. Qed.

Lemma Typing_open : forall L G A a B u,
  (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  AnnTyping G u A -> AnnTyping G (open_tm_wrt_tm a u) (open_tm_wrt_tm B u).
Proof.
  intros. pick fresh x for (L \u fv_tm_tm_tm a \u fv_tm_tm_tm B).
  rewrite (subst_intro_tm_wrt_tm a u x), (subst_intro_tm_wrt_tm B u x); try fsetdec.
  eapply Typing_subst1; eauto.
Qed.

Lemma Typing_substc1 : forall c a0 b0 A0 G a B g, AnnTyping (c ~ Co (Eq a0 b0 A0) ++ G) a B -> AnnDefEq G (dom G) g a0 b0 ->
  AnnTyping G (subst_co_tm g c a) (subst_co_tm g c B).
Proof. intros. pose proof (proj1 (proj2 ann_substc) _ _ _ H G nil c a0 b0 A0 g eq_refl H0). simpl in H1. auto. Qed.

Lemma Typing_openc : forall L G a0 b0 A0 a B g,
  (forall c, c `notin` L -> AnnTyping (c ~ Co (Eq a0 b0 A0) ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))) ->
  AnnDefEq G (dom G) g a0 b0 -> AnnTyping G (open_tm_wrt_co a g) (open_tm_wrt_co B g).
Proof.
  intros. pick fresh c for (L \u fvc_tm a \u fvc_tm B).
  rewrite (substc_intro_tm_wrt_co a g c), (substc_intro_tm_wrt_co B g c); try fsetdec.
  eapply Typing_substc1; eauto.
Qed.

(** ** regularity *)
Lemma Ctx_binds_typing : forall G, AnnCtx G -> forall x A, binds x (Tm A) G -> AnnTyping G A a_Star.
Proof.
  induction 1; intros.
  - inversion H.
  - assert (HC : AnnCtx (x ~ Tm A ++ G)) by (constructor; auto).
    destruct H2 as [H2|H2].
    + inversion H2; subst. eapply Typing_weaken; eauto. apply ctx_incl_app.
    + eapply Typing_weaken; eauto. apply ctx_incl_app.
  - assert (HC : AnnCtx (c ~ Co phi ++ G)) by (constructor; auto).
    destruct H2 as [H2|H2].
    + inversion H2.
    + eapply Typing_weaken; eauto. apply ctx_incl_app.
Qed.

Lemma Typing_regular : forall G a A, AnnTyping G a A -> AnnTyping G A a_Star.
Proof.
  induction 1.
  - constructor; auto.
  - eapply Ctx_binds_typing; eauto.
  - constructor. eapply Typing_Ctx; eauto.
  - apply (An_Pi L); auto.
  - inversion IHAnnTyping1; subst.
    change a_Star with (open_tm_wrt_tm a_Star a).
    eapply Typing_open; eauto.
  - auto.
  - constructor. eapply PropWff_Ctx; eauto.
  - apply (An_CPi L); auto.
  - inversion IHAnnTyping; subst.
    change a_Star with (open_tm_wrt_co a_Star g).
    eapply Typing_openc; eauto.
  - eapply Typing_weaken; eauto. apply ctx_incl_nil.
Qed.

(** ** uniqueness of coercion kinds *)
Ltac uniq_ih := repeat match goal with
  | IH : forall D' a' b' (Hq : AnnDefEq ?G D' ?g a' b'), _ = a' /\ _ = b', H : AnnDefEq ?G _ ?g _ _ |- _ =>
      destruct (IH _ _ _ H); clear H; subst
  | IH : forall D' a' b' (Hq : AnnIso ?G D' ?g a' b'), _ = a' /\ _ = b', H : AnnIso ?G _ ?g _ _ |- _ =>
      destruct (IH _ _ _ H); clear H; subst
  | H : a_Pi _ _ _ = a_Pi _ _ _ |- _ => inversion H; clear H; subst
  | H : a_CPi _ _ = a_CPi _ _ |- _ => inversion H; clear H; subst
  | H : Eq _ _ _ = Eq _ _ _ |- _ => inversion H; clear H; subst
  end.

Ltac fr x := match goal with F : x `notin` _ |- _ => clear - F; fsetdec end.
Ltac eq_close x := repeat match goal with
  | e : forall y, y `notin` _ -> ?op ?B (?v y) = _ |- context [?op ?B (?v x)] => rewrite (e x) by fr x end.
Ltac uniq_bind :=
  match goal with
  | IH : forall x, x `notin` ?L -> forall D' a' b' (Hq : AnnDefEq _ D' _ a' b'), _ ,
    H : forall x, x `notin` ?L0 -> AnnDefEq _ _ _ _ _ |- _ =>
     let x := fresh "x" in pick fresh x;
     let h1 := fresh in let h2 := fresh in
     destruct (IH x ltac:(fr x) _ _ _ (H x ltac:(fr x))) as [h1 h2];
     first [apply open_inj_tm in h1 | apply openc_inj_tm in h1]; [| fr x];
     first [apply open_inj_tm in h2 | apply openc_inj_tm in h2]; [| fr x]; subst;
     split; f_equal;
     first [ apply (open_inj_tm _ _ x); [fr x | eq_close x; reflexivity]
           | apply (openc_inj_tm _ _ x); [fr x | eq_close x; reflexivity] ]
  end.

Lemma ann_unique :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D' q1 q2 (Hq : AnnIso G D' g q1 q2), p1 = q1 /\ p2 = q2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D' a' b' (Hq : AnnDefEq G D' g a' b'), a = a' /\ b = b') /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto.
  all: try (inversion Hq; subst; clear Hq).
  all: uniq_ih; auto.
  all: try solve [match goal with b1 : binds ?c (Co _) ?G, b2 : binds ?c (Co _) ?G, Hc : AnnCtx ?G |- _ =>
     pose proof (binds_unique _ _ _ _ _ b1 b2 (AnnCtx_uniq _ Hc)) as Hb; inversion Hb; subst; auto end].
  all: try solve [uniq_bind].
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** the toplevel signature is well typed *)
Lemma Fix_binds : binds Fix (Ax FixDef FixTy) an_toplevel.
Proof. unfold an_toplevel. left. auto. Qed.

Lemma Star_typing : forall G, AnnCtx G -> AnnTyping G a_Star a_Star.
Proof. intros. constructor. auto. Qed.

Lemma Pi_var_typing : forall G x, AnnCtx G -> binds x (Tm a_Star) G ->
  AnnTyping G (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star.
Proof.
  intros. apply (An_Pi (dom G)).
  - intros y Hy. change (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) with (a_Var_f x).
    apply An_Var.
    + apply An_ConsTm; [auto | apply An_Var; auto | fsetdec].
    + right. auto.
  - constructor; auto.
Qed.

Lemma FixTy_typing : forall G, AnnCtx G -> AnnTyping G FixTy a_Star.
Proof.
  intros. unfold FixTy. apply (An_Pi (dom G)); [|apply Star_typing; auto].
  intros x Hx.
  change (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x))
    with (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)).
  assert (HC : AnnCtx (x ~ Tm a_Star ++ G)) by (constructor; auto using Star_typing).
  apply (An_Pi (dom G \u {{x}})).
  - intros y Hy. change (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) with (a_Var_f x).
    apply An_Var.
    + apply An_ConsTm; [auto | apply Pi_var_typing; [auto | simpl; auto] | simpl; fsetdec].
    + simpl; auto.
  - apply Pi_var_typing; simpl; auto.
Qed.

Lemma An_App' : forall G b rho a B A T, AnnTyping G b (a_Pi rho A B) -> AnnTyping G a A -> T = open_tm_wrt_tm B a -> AnnTyping G (a_App b rho a) T.
Proof. intros. subst. econstructor; eauto. Qed.

Lemma FixDef_typing : AnnTyping nil FixDef FixTy.
Proof.
  unfold FixDef, FixTy.
  apply (An_Abs empty); [apply Star_typing; constructor | | ].
  - intros x Hx.
    change (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x))
      with (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)).
    change (open_tm_wrt_tm (a_Abs Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1))
             (a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_b 1)) Rel (a_Var_b 0)))) (a_Var_f x))
      with (a_Abs Rel (a_Pi Rel (a_Var_f x) (a_Var_f x))
             (a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_b 0)))).
    assert (HC : AnnCtx (x ~ Tm a_Star ++ nil)) by (apply An_ConsTm; [constructor | apply Star_typing; constructor | simpl; fsetdec]).
    apply (An_Abs {{x}}).
    + apply Pi_var_typing; simpl; auto.
    + intros y Hy.
      change (open_tm_wrt_tm (a_App (a_Var_b 0) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_b 0))) (a_Var_f y))
        with (a_App (a_Var_f y) Rel (a_App (a_App (a_Fam Fix) Irrel (a_Var_f x)) Rel (a_Var_f y))).
      change (open_tm_wrt_tm (a_Var_f x) (a_Var_f y)) with (a_Var_f x).
      assert (HC2 : AnnCtx (y ~ Tm (a_Pi Rel (a_Var_f x) (a_Var_f x)) ++ x ~ Tm a_Star ++ nil)).
      { apply An_ConsTm; [auto | apply Pi_var_typing; simpl; auto | simpl; fsetdec]. }
      eapply An_App'; [ apply An_Var; [auto | simpl; auto] | | reflexivity ].
      eapply An_App'.
      { eapply An_App'.
        { eapply An_Fam; [auto | apply Fix_binds | apply FixTy_typing; constructor]. }
        { apply An_Var; [auto | simpl; auto]. }
        reflexivity. }
      { apply An_Var; [auto | simpl; auto]. }
      reflexivity.
    + intros. constructor. auto.
  - intros x Hx. constructor. simpl. fsetdec.
Qed.

Lemma Fix_typing : forall G, AnnCtx G -> AnnTyping G FixDef FixTy.
Proof. intros. eapply Typing_weaken. apply FixDef_typing. auto. apply ctx_incl_nil. Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** head reduction does not introduce relevant free variables *)
Lemma hr_fv : forall G a a', head_reduction G a a' -> forall A, AnnTyping G a A ->
  fv_tm_tm_tm (erase_tm a') [<=] fv_tm_tm_tm (erase_tm a).
Proof.
  induction 1; intros T HT; inversion HT; subst; simpl.
  - destruct rho; simpl; pose proof (IHhead_reduction _ ltac:(eassumption)); fsetdec.
  - match goal with H : AnnTyping _ (a_Abs _ _ _) _ |- _ => inversion H; subst end.
    rewrite erase_open_tm_wrt_tm.
    destruct rho; simpl.
    + pose proof (fv_open_upper_tm (erase_tm w) 0 (erase_tm a)). unfold open_tm_wrt_tm. fsetdec.
    + pick fresh x for (L \u fv_tm_tm_tm (erase_tm w) \u fv_tm_tm_tm (erase_tm a)).
      match goal with H : forall x, x `notin` L -> RhoCheck Irrel x _ |- _ =>
        pose proof (H x ltac:(fsetdec)) as Hr; inversion Hr; subst end.
      rewrite (subst_intro_tm_wrt_tm (erase_tm w) (erase_tm a) x); [|fsetdec].
      change (a_Var_f x) with (erase_tm (a_Var_f x)).
      rewrite <- erase_open_tm_wrt_tm. rewrite subst_fresh_tm; auto.
      rewrite erase_open_tm_wrt_tm. simpl.
      pose proof (fv_open_upper_tm (erase_tm w) 0 (a_Var_f x)).
      rewrite erase_open_tm_wrt_tm in H1. simpl in H1. unfold open_tm_wrt_tm in *. simpl in *. fsetdec.
  - pose proof (IHhead_reduction _ ltac:(eassumption)). fsetdec.
  - rewrite erase_open_tm_wrt_co. fsetdec.
  - pick fresh x for (L \u L0 \u fv_tm_tm_tm (erase_tm b) \u fv_tm_tm_tm (erase_tm b')).
    match goal with IH : forall y, y `notin` L -> forall T0, AnnTyping _ _ T0 -> _ ,
                    H : forall x, x `notin` L0 -> AnnTyping _ (open_tm_wrt_tm b _) _ |- _ =>
      pose proof (IH x ltac:(fsetdec) _ (H x ltac:(fsetdec))) as H2 end.
    rewrite !erase_open_tm_wrt_tm in H2. simpl in H2.
    pose proof (fv_open_lower_tm (erase_tm b') 0 (a_Var_f x)).
    pose proof (fv_open_upper_tm (erase_tm b) 0 (a_Var_f x)).
    unfold open_tm_wrt_tm in *. simpl in *. fsetdec.
  - apply binds_an_toplevel in H. dsplit; subst. simpl. fsetdec.
  - pose proof (IHhead_reduction _ ltac:(eassumption)). fsetdec.
  - fsetdec.
  - destruct rho; simpl; fsetdec.
  - fsetdec.
Qed.

(** ** preservation *)
Lemma Refl_Star : forall G, AnnCtx G -> AnnDefEq G (dom G) (g_Refl a_Star) a_Star a_Star.
Proof. intros. eapply An_Refl. constructor. auto. Qed.

Lemma DefEq_unique : forall G D D' g a b a' b', AnnDefEq G D g a b -> AnnDefEq G D' g a' b' -> a = a' /\ b = b'.
Proof. intros. eapply ann_unique; eauto. Qed.

Theorem preservation_gen : forall G a a', head_reduction G a a' -> forall A, AnnTyping G a A -> AnnTyping G a' A.
Proof.
  induction 1; intros T HT; inversion HT; subst.
  - (* AppLeft *) econstructor; eauto.
  - (* AppAbs *)
    match goal with H : AnnTyping _ (a_Abs _ _ _) _ |- _ => inversion H; subst end.
    eapply Typing_open; eauto.
  - (* CAppLeft *) econstructor; eauto.
  - (* CAppCAbs *)
    match goal with H : AnnTyping _ (a_CAbs _ _) _ |- _ => inversion H; subst end.
    eapply Typing_openc; eauto.
  - (* AbsTerm *)
    apply (An_Abs (L \u L0)); auto.
    all: intros x Hx.
    all: try solve [match goal with IH : forall y, y `notin` ?L -> forall T0, AnnTyping _ _ T0 -> _ ,
                                   Hb : forall x, x `notin` ?L0 -> AnnTyping _ _ _ |- _ =>
                     apply IH; [fsetdec | apply Hb; fsetdec] end].
      match goal with Hr : forall x, x `notin` L0 -> RhoCheck Irrel x _ |- _ =>
        pose proof (Hr x ltac:(fsetdec)) as Hr'; inversion Hr'; subst end.
      constructor.
      match goal with H : forall x, x `notin` L0 -> AnnTyping _ (open_tm_wrt_tm b _) _ |- _ =>
        match goal with Hh : forall x, x `notin` L -> head_reduction _ _ _ |- _ =>
        pose proof (hr_fv _ _ _ (Hh x ltac:(fsetdec)) _ (H x ltac:(fsetdec))) end end.
      fsetdec.
  - (* Axiom *)
    repeat match goal with Hb : binds _ (Ax _ _) an_toplevel |- _ => apply binds_an_toplevel in Hb; dsplit; subst end.
    apply Fix_typing; auto.
  - (* ConvTerm *) econstructor; eauto.
  - (* Combine *)
    match goal with H : AnnTyping _ (a_Conv v g1) _ |- _ => inversion H; subst end.
    eapply An_Conv; eauto.
    eapply An_Trans; eauto.
    + eapply Typing_regular; eauto.
    + apply Refl_Star. eapply Typing_Ctx; eauto.
  - (* Push *)
    match goal with H : AnnTyping _ (a_Conv v g) _ |- _ => inversion H; subst end.
    match goal with H1 : AnnDefEq G (dom G) g (a_Pi rho A1 B1) (a_Pi rho A2 B2),
                    H2 : AnnDefEq G (dom G) g ?T0 (a_Pi rho ?A ?B) |- _ =>
      destruct (DefEq_unique _ _ _ _ _ _ _ _ H1 H2) as [E1 E2]; inversion E2; subst end.
    assert (HC : AnnCtx G) by (eapply Typing_Ctx; eauto).
    assert (HA1 : AnnTyping G A1 a_Star).
    { match goal with Hv : AnnTyping G v (a_Pi rho A1 B1) |- _ =>
        apply Typing_regular in Hv; eapply inv_Pi_Star; eauto end. }
    match goal with Hp : AnnTyping G (a_Pi rho ?A ?B) a_Star |- _ =>
      assert (HA2 : AnnTyping G A a_Star) by (eapply inv_Pi_Star; eauto) end.
    assert (Hb' : AnnTyping G (a_Conv b (g_Sym (g_PiFst g))) A1).
    { eapply An_Conv; eauto. eapply An_Sym; eauto. apply Refl_Star; auto. eapply An_PiFst; eauto. }
    eapply An_Conv.
    + eapply An_App; eauto.
    + eapply An_PiSnd; eauto. eapply An_EraseEq; eauto. eapply An_PiFst; eauto.
    + eapply Typing_regular; eauto.
  - (* CPush *)
    match goal with H : AnnTyping _ (a_Conv v g) _ |- _ => inversion H; subst end.
    match goal with H1 : AnnDefEq G (dom G) g (a_CPi phi1 A1) (a_CPi phi2 A2),
                    H2 : AnnDefEq G (dom G) g ?T0 (a_CPi _ _) |- _ =>
      destruct (DefEq_unique _ _ _ _ _ _ _ _ H1 H2) as [E1 E2]; inversion E2; subst end.
    destruct phi1 as [a1 b1 T1].
    assert (Hg1' : AnnDefEq G (dom G) (g_Cast g1 (g_Sym (g_CPiFst g))) a1 b1).
    { eapply An_Cast; eauto. eapply An_IsoSym. eapply An_CPiFst. eauto. }
    eapply An_Conv.
    + eapply An_CApp; eauto.
    + eapply An_CPiSnd; eauto.
    + eapply Typing_regular; eauto.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.


(** * Parallel reduction on erased terms *)
Lemma Par_any : forall G D a b, Par G D a b -> forall G' D', Par G' D' a b.
Proof. induction 1; intros; eauto using Par. Qed.

#[export] Hint Resolve Par_Refl : core.

Lemma lc_FixDef : lc_tm (erase_tm FixDef).
Proof. apply lc_erase_tm. eapply Typing_lc1. apply FixDef_typing. Qed.
Lemma erased_FixDef : erased_tm (erase_tm FixDef).
Proof. apply erased_erase_tm. eapply Typing_lc1. apply FixDef_typing. Qed.
Lemma fv_FixDef : fv_tm_tm_tm (erase_tm FixDef) [=] empty.
Proof. simpl. fsetdec. Qed.

Lemma Par_lc : forall G D a b, Par G D a b -> lc_tm a /\ lc_tm b.
Proof.
  induction 1; dsplit; repeat split; auto.
  - eapply lc_open_UAbs; eauto.
  - eapply lc_open_UCAbs; eauto.
  - pick fresh x. destruct (H0 x) as [? ?]; auto. eapply lc_UAbs_ex; eauto.
  - pick fresh x. destruct (H0 x) as [? ?]; auto. eapply lc_UAbs_ex; eauto.
  - pick fresh x. destruct (H1 x) as [? ?]; auto. eapply lc_Pi_ex; eauto.
  - pick fresh x. destruct (H1 x) as [? ?]; auto. eapply lc_Pi_ex; eauto.
  - pick fresh x. destruct (H0 x) as [? ?]; auto. eapply lc_UCAbs_ex; eauto.
  - pick fresh x. destruct (H0 x) as [? ?]; auto. eapply lc_UCAbs_ex; eauto.
  - pick fresh x. destruct (H2 x) as [? ?]; auto. eapply lc_CPi_ex; eauto.
  - pick fresh x. destruct (H2 x) as [? ?]; auto. eapply lc_CPi_ex; eauto.
  - apply binds_toplevel in H. dsplit; subst. apply lc_FixDef.
Qed.
Lemma Par_lc1 : forall G D a b, Par G D a b -> lc_tm a.
Proof. intros. apply Par_lc in H. tauto. Qed.
Lemma Par_lc2 : forall G D a b, Par G D a b -> lc_tm b.
Proof. intros. apply Par_lc in H. tauto. Qed.

Lemma erased_subst : forall t u x, erased_tm t -> erased_tm u -> erased_tm (subst_tm_tm u x t).
Proof.
  intros t u x H Hu. assert (lc_tm u) by (apply erased_lc; auto).
  induction H; simpl; try destruct_if; auto; try solve [constructor; auto].
  - apply (erased_a_Abs (L \u {{x}})). intros. rewrite <- subst_open_var_tm; auto.
  - apply (erased_a_Pi (L \u {{x}})); auto. intros. rewrite <- subst_open_var_tm; auto.
  - apply (erased_a_CPi L); auto. intros. rewrite <- subst_openc_var_tm; auto.
  - apply (erased_a_CAbs L); auto. intros. rewrite <- subst_openc_var_tm; auto.
Qed.

Lemma erased_open : forall rho a u, erased_tm (a_UAbs rho a) -> erased_tm u -> erased_tm (open_tm_wrt_tm a u).
Proof.
  intros. inversion H; subst. pick fresh x for (L \u fv_tm_tm_tm a).
  rewrite (subst_intro_tm_wrt_tm a u x); auto. apply erased_subst; auto.
Qed.

Lemma erased_UCAbs_body : forall a, erased_tm (a_UCAbs a) -> erased_tm a /\ forall k g, open_tm_wrt_co_rec k g a = a.
Proof.
  intros. inversion H; subst. pick fresh c for L.
  assert (Hc : cofree_tm a). { eapply cofree_openc_inv. apply erased_cofree. apply H1. auto. }
  pose proof (proj1 cofree_openc_id a Hc) as Hid.
  split; auto. pose proof (H1 c ltac:(auto)). unfold open_tm_wrt_co in H0. rewrite Hid in H0. auto.
Qed.
Lemma erased_CPi_body : forall phi a, erased_tm (a_CPi phi a) -> erased_tm a /\ forall k g, open_tm_wrt_co_rec k g a = a.
Proof.
  intros. inversion H; subst.
  match goal with Hb : forall c, c `notin` ?L -> erased_tm (open_tm_wrt_co a (g_Var_f c)) |- _ =>
  pick fresh c for L;
  assert (Hc : cofree_tm a) by (eapply cofree_openc_inv; apply erased_cofree; apply Hb; auto);
  pose proof (proj1 cofree_openc_id a Hc) as Hid;
  split; auto; pose proof (Hb c ltac:(auto)) as H0 end. unfold open_tm_wrt_co in H0. rewrite Hid in H0. auto.
Qed.

Lemma Par_erased : forall G D a b, Par G D a b -> erased_tm a -> erased_tm b.
Proof.
  induction 1; intros He; auto.
  all: try solve [inversion He; subst; eapply erased_open; eauto].
  all: try solve [inversion He; subst; constructor; auto].
  all: try solve [inversion He; subst; match goal with IH : erased_tm ?a -> erased_tm (a_UCAbs ?a'), Ha : erased_tm ?a |- _ =>
      destruct (erased_UCAbs_body a' (IH Ha)) as [E1 E2]; unfold open_tm_wrt_co; rewrite E2; auto end].
  all: try solve [inversion He; subst; match goal with IH : forall x, x `notin` ?L -> erased_tm _ -> erased_tm _, Hb : forall x, x `notin` ?L0 -> erased_tm _ |- _ =>
        first [apply (erased_a_Abs (L \u L0)) | apply (erased_a_Pi (L \u L0)) | apply (erased_a_CAbs (L \u L0)) | apply (erased_a_CPi (L \u L0))];
        auto; intros; apply IH; try fsetdec; try (apply Hb; fsetdec) end].
  all: try solve [match goal with Hb : binds _ _ toplevel |- _ => apply binds_toplevel in Hb; dsplit; subst; apply erased_FixDef end].
Qed.

Lemma Par_refl_subst : forall t u u' x, erased_tm t -> Par nil empty u u' ->
  Par nil empty (subst_tm_tm u x t) (subst_tm_tm u' x t).
Proof.
  intros t u u' x H Hu. destruct (Par_lc _ _ _ _ Hu) as [Hl1 Hl2].
  induction H; simpl; try destruct_if; auto; try solve [constructor; auto | eauto using Par].
  - apply (Par_Abs (L \u {{x}})). intros. rewrite <- !subst_open_var_tm; auto.
  - apply (Par_Pi (L \u {{x}})); auto. intros. rewrite <- !subst_open_var_tm; auto.
  - apply (Par_CPi L); auto. intros. rewrite <- !subst_openc_var_tm; auto.
  - apply (Par_CAbs L); auto. intros. rewrite <- !subst_openc_var_tm; auto.
Qed.

Lemma Par_subst : forall G D a a', Par G D a a' -> forall b b' x, erased_tm a -> Par nil empty b b' ->
  Par nil empty (subst_tm_tm b x a) (subst_tm_tm b' x a').
Proof.
  intros G D a a' H. induction H; intros b0 b0' x He Hb;
  destruct (Par_lc _ _ _ _ Hb) as [Hl1 Hl2]; simpl.
  - apply Par_refl_subst; auto.
  - inversion He; subst. rewrite subst_open_tm_wrt_tm; auto. eapply Par_Beta.
    eapply IHPar1; eauto. eapply IHPar2; eauto.
  - inversion He; subst. eapply Par_App; eauto.
  - inversion He; subst. unfold open_tm_wrt_co. rewrite subst_openc_tm; auto. simpl.
    eapply Par_CBeta. eapply IHPar; eauto.
  - inversion He; subst. eapply Par_CApp; eauto.
  - inversion He; subst. apply (Par_Abs (L \u L0 \u {{x}})). intros.
    rewrite <- !subst_open_var_tm; auto.
  - inversion He; subst. apply (Par_Pi (L \u L0 \u {{x}})); auto. intros.
    rewrite <- !subst_open_var_tm; auto.
  - inversion He; subst. apply (Par_CAbs (L \u L0)). intros.
    rewrite <- !subst_openc_var_tm; auto.
  - inversion He; subst. apply (Par_CPi (L \u L0)); auto. intros.
    rewrite <- !subst_openc_var_tm; auto.
  - pose proof H as H'. apply binds_toplevel in H'. dsplit; subst.
    rewrite subst_fresh_tm. eapply Par_Axiom; eauto. rewrite fv_FixDef. fsetdec.
Qed.

Lemma Par_subst0 : forall a a', Par nil empty a a' -> forall b b' x, erased_tm a -> Par nil empty b b' ->
  Par nil empty (subst_tm_tm b x a) (subst_tm_tm b' x a').
Proof. intros. eapply Par_subst; eauto. Qed.

Lemma Par_open : forall L a a' b b' rho,
  (forall x, x `notin` L -> Par nil empty (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x))) ->
  erased_tm (a_UAbs rho a) -> Par nil empty b b' ->
  Par nil empty (open_tm_wrt_tm a b) (open_tm_wrt_tm a' b').
Proof.
  intros. inversion H0; subst. pick fresh x for (L \u L0 \u fv_tm_tm_tm a \u fv_tm_tm_tm a').
  rewrite (subst_intro_tm_wrt_tm a b x), (subst_intro_tm_wrt_tm a' b' x); auto.
  apply Par_subst0; auto.
Qed.

(** ** inversion *)
Lemma Par_UAbs_inv : forall G D rho a c, Par G D (a_UAbs rho a) c ->
  exists a' L, c = a_UAbs rho a' /\ forall x, x `notin` L -> Par nil empty (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm a' (a_Var_f x)).
Proof.
  intros. inversion H; subst.
  - exists a, empty. split; auto. intros. constructor. inversion H0; auto.
  - exists a', L. split; auto. intros. eapply Par_any; eauto.
Qed.
Lemma Par_Pi_inv : forall G D rho A B c, Par G D (a_Pi rho A B) c ->
  exists A' B' L, c = a_Pi rho A' B' /\ Par nil empty A A' /\
    forall x, x `notin` L -> Par nil empty (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. exists A, B, empty. repeat split; auto.
  - exists A', B', L. repeat split; eauto using Par_any.
Qed.
Lemma Par_UCAbs_inv : forall G D a c, Par G D (a_UCAbs a) c ->
  exists a' L, c = a_UCAbs a' /\ forall x, x `notin` L -> Par nil empty (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co a' (g_Var_f x)).
Proof.
  intros. inversion H; subst.
  - exists a, empty. split; auto. intros. constructor. inversion H0; auto.
  - exists a', L. split; auto. intros. eapply Par_any; eauto.
Qed.
Lemma Par_CPi_inv : forall G D A B A1 a c, Par G D (a_CPi (Eq A B A1) a) c ->
  exists A' B' A1' a' L, c = a_CPi (Eq A' B' A1') a' /\ Par nil empty A A' /\ Par nil empty B B' /\ Par nil empty A1 A1' /\
    forall x, x `notin` L -> Par nil empty (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co a' (g_Var_f x)).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. inversion H3; subst. exists A, B, A1, a, empty. repeat split; auto.
  - exists A', B', A1', a', L. repeat split; eauto using Par_any.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

Definition P a b := Par nil empty a b.

Lemma erased_body_openc : forall t c, erased_tm (open_tm_wrt_co t (g_Var_f c)) -> forall k g, open_tm_wrt_co_rec k g t = t.
Proof.
  intros. apply cofree_openc_id. eapply cofree_openc_inv. apply erased_cofree. apply H.
Qed.
Lemma lc_openc_id' : forall t c, lc_tm t -> open_tm_wrt_co t (g_Var_f c) = t.
Proof. intros. apply lc_openc_id_tm. auto. Qed.

Lemma Par_close : forall L a a' x,
  x `notin` L \u fv_tm_tm_tm a ->
  (forall y, y `notin` L -> erased_tm (open_tm_wrt_tm a (a_Var_f y))) ->
  P (open_tm_wrt_tm a (a_Var_f x)) a' ->
  forall y, y `notin` L \u fv_tm_tm_tm a \u {{x}} ->
  P (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm (close_tt_tm 0 x a') (a_Var_f y)).
Proof.
  intros. unfold open_tm_wrt_tm at 2. rewrite open_close_tm.
  rewrite (subst_intro_tm_wrt_tm a (a_Var_f y) x); [|fsetdec].
  apply Par_subst0; auto; try (apply H0; fsetdec).
Qed.
Lemma close_open_var : forall a x, open_tm_wrt_tm (close_tt_tm 0 x a) (a_Var_f x) = a.
Proof. intros. unfold open_tm_wrt_tm. rewrite open_close_tm. apply subst_id_tm. Qed.
Lemma fv_close_notin : forall a x, x `notin` fv_tm_tm_tm (close_tt_tm 0 x a).
Proof. intros. pose proof (fv_close_tm a 0 x). fsetdec. Qed.

Lemma erased_UAbs_inv : forall rho a, erased_tm (a_UAbs rho a) -> exists L, forall x, x `notin` L -> erased_tm (open_tm_wrt_tm a (a_Var_f x)).
Proof. intros. inversion H; subst. eauto. Qed.
Lemma erased_Pi_inv : forall rho A B, erased_tm (a_Pi rho A B) -> erased_tm A /\ exists L, forall x, x `notin` L -> erased_tm (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. inversion H; subst. eauto. Qed.

Ltac erased_inv := repeat match goal with
  | H : erased_tm (a_App _ _ _) |- _ => inversion H; subst; clear H
  | H : erased_tm (a_CApp _ _) |- _ => inversion H; subst; clear H
  end.

Lemma Par_diamond : forall G D a b1, Par G D a b1 -> forall b2, P a b2 -> erased_tm a ->
  exists c, P b1 c /\ P b2 c.
Proof.
  induction 1; intros b2 Hb2 He; unfold P in *.
  - (* refl *) exists b2. split; auto. apply Par_Refl. eapply Par_lc2; eauto.
  - (* beta *)
    erased_inv. inversion Hb2; subst.
    + exists (open_tm_wrt_tm a' b'). split.
      * apply Par_Refl. eapply Par_lc2. eapply Par_Beta; eauto.
      * eapply Par_Beta; eapply Par_any; eauto.
    + destruct (IHPar1 _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      destruct (IHPar2 _ ltac:(eassumption) ltac:(auto)) as [e [He1 He2]].
      destruct (Par_UAbs_inv _ _ _ _ _ Hc1) as [d [L1 [E1 Hd1]]]. subst.
      destruct (Par_UAbs_inv _ _ _ _ _ Hc2) as [d' [L2 [E2 Hd2]]]. inversion E2; subst.
      exists (open_tm_wrt_tm d' e). split.
      * eapply Par_open; eauto; eapply Par_erased; eauto.
      * eapply Par_open; eauto; eapply Par_erased; eauto.
    + destruct (IHPar1 _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      destruct (IHPar2 _ ltac:(eassumption) ltac:(auto)) as [e [He1 He2]].
      destruct (Par_UAbs_inv _ _ _ _ _ Hc1) as [d [L1 [E1 Hd1]]]. subst.
      exists (open_tm_wrt_tm d e). split.
      * eapply Par_open; eauto; eapply Par_erased; eauto.
      * eapply Par_Beta; eauto.
  - (* app *)
    erased_inv. inversion Hb2; subst.
    + exists (a_App a' rho b'). split.
      * apply Par_Refl. eapply Par_lc2. eapply Par_App; eauto.
      * eapply Par_App; eapply Par_any; eauto.
    + destruct (IHPar1 _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      destruct (IHPar2 _ ltac:(eassumption) ltac:(auto)) as [e [He1 He2]].
      destruct (Par_UAbs_inv _ _ _ _ _ Hc2) as [d [L1 [E1 Hd1]]]. subst.
      exists (open_tm_wrt_tm d e). split.
      * eapply Par_Beta; eauto.
      * eapply Par_open; eauto; eapply Par_erased; eauto.
    + destruct (IHPar1 _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      destruct (IHPar2 _ ltac:(eassumption) ltac:(auto)) as [e [He1 He2]].
      exists (a_App c1 rho e). split; eapply Par_App; eauto.
  - (* cbeta *)
    erased_inv. inversion Hb2; subst.
    + exists (open_tm_wrt_co a' g_Triv). split.
      * apply Par_Refl. eapply Par_lc2. eapply Par_CBeta; eauto.
      * eapply Par_CBeta; eapply Par_any; eauto.
    + destruct (IHPar _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      pose proof (Par_erased _ _ _ _ H ltac:(auto)) as Ea.
      pose proof (Par_erased _ _ _ _ Hc1 Ea) as Ec.
      destruct (Par_UCAbs_inv _ _ _ _ Hc1) as [d [L1 [E1 Hd1]]]. subst.
      destruct (Par_UCAbs_inv _ _ _ _ Hc2) as [d' [L2 [E2 Hd2]]]. inversion E2; subst.
      destruct (erased_UCAbs_body _ Ea) as [_ Ia]. destruct (erased_UCAbs_body _ Ec) as [_ Id].
      match goal with Hs : Par nil empty a (a_UCAbs ?x) |- _ => destruct (erased_UCAbs_body _ (Par_erased _ _ _ _ Hs ltac:(auto))) as [_ Ia'] end.
      exists d'. unfold open_tm_wrt_co in *. rewrite Ia, Ia'.
      pick fresh c for (L1 \u L2). pose proof (Hd1 c ltac:(auto)) as P1. pose proof (Hd2 c ltac:(auto)) as P2.
      rewrite Ia, Id in P1. rewrite Ia', Id in P2. auto.
    + destruct (IHPar _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      pose proof (Par_erased _ _ _ _ H ltac:(auto)) as Ea.
      pose proof (Par_erased _ _ _ _ Hc1 Ea) as Ec.
      destruct (Par_UCAbs_inv _ _ _ _ Hc1) as [d [L1 [E1 Hd1]]]. subst.
      destruct (erased_UCAbs_body _ Ea) as [_ Ia]. destruct (erased_UCAbs_body _ Ec) as [_ Id].
      exists (open_tm_wrt_co d g_Triv). split.
      * unfold open_tm_wrt_co in *. rewrite Ia, Id.
        pick fresh c for L1. pose proof (Hd1 c ltac:(auto)) as P1. rewrite Ia, Id in P1. auto.
      * eapply Par_CBeta; eauto.
  - (* capp *)
    erased_inv. inversion Hb2; subst.
    + exists (a_CApp a' g_Triv). split.
      * apply Par_Refl. eapply Par_lc2. eapply Par_CApp; eauto.
      * eapply Par_CApp; eapply Par_any; eauto.
    + destruct (IHPar _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      match goal with Hs : Par nil empty a (a_UCAbs _) |- _ => pose proof (Par_erased _ _ _ _ Hs ltac:(auto)) as Ea end.
      pose proof (Par_erased _ _ _ _ Hc2 Ea) as Ec.
      destruct (Par_UCAbs_inv _ _ _ _ Hc2) as [d [L1 [E1 Hd1]]]. subst.
      destruct (erased_UCAbs_body _ Ea) as [_ Ia]. destruct (erased_UCAbs_body _ Ec) as [_ Id].
      exists (open_tm_wrt_co d g_Triv). split.
      * eapply Par_CBeta; eauto.
      * unfold open_tm_wrt_co in *. rewrite Ia, Id.
        pick fresh c for L1. pose proof (Hd1 c ltac:(auto)) as P1. rewrite Ia, Id in P1. auto.
    + destruct (IHPar _ ltac:(eassumption) ltac:(auto)) as [c1 [Hc1 Hc2]].
      exists (a_CApp c1 g_Triv). split; eapply Par_CApp; eauto.
  - (* abs *)
    destruct (erased_UAbs_inv _ _ He) as [L0 H4].
    destruct (Par_UAbs_inv _ _ _ _ _ Hb2) as [a'' [L2 [E2 H3]]]. subst.
    pick fresh x for (L \u L0 \u L2 \u fv_tm_tm_tm a \u fv_tm_tm_tm a' \u fv_tm_tm_tm a'').
    destruct (H0 x ltac:(auto) _ (H3 x ltac:(auto)) (H4 x ltac:(auto))) as [c [Hc1 Hc2]].
    exists (a_UAbs rho (close_tt_tm 0 x c)). split.
    + apply (Par_Abs (L \u L0 \u fv_tm_tm_tm a' \u {{x}})). intros.
      eapply (Par_close (L \u L0)); eauto.
      * intros. eapply Par_erased; eauto.
    + apply (Par_Abs (L2 \u L0 \u fv_tm_tm_tm a'' \u {{x}})). intros.
      eapply (Par_close (L2 \u L0)); eauto.
      * intros. eapply Par_erased; eauto.
  - (* pi *)
    destruct (erased_Pi_inv _ _ _ He) as [EA [L0 H7]].
    destruct (Par_Pi_inv _ _ _ _ _ _ Hb2) as [A'' [B'' [L2 [E2 [HA H4]]]]]. subst.
    destruct (IHPar _ HA ltac:(auto)) as [cA [HcA1 HcA2]].
    pick fresh x for (L \u L0 \u L2 \u fv_tm_tm_tm B \u fv_tm_tm_tm B' \u fv_tm_tm_tm B'').
    destruct (H1 x ltac:(auto) _ (H4 x ltac:(auto)) (H7 x ltac:(auto))) as [c [Hc1 Hc2]].
    exists (a_Pi rho cA (close_tt_tm 0 x c)). split.
    + apply (Par_Pi (L \u L0 \u fv_tm_tm_tm B' \u {{x}})); auto. intros.
      eapply (Par_close (L \u L0)); eauto.
      * intros. eapply Par_erased; eauto.
    + apply (Par_Pi (L2 \u L0 \u fv_tm_tm_tm B'' \u {{x}})); auto. intros.
      eapply (Par_close (L2 \u L0)); eauto.
      * intros. eapply Par_erased; eauto.
  - (* cabs *)
    destruct (erased_UCAbs_body _ He) as [Ea Ia].
    destruct (Par_UCAbs_inv _ _ _ _ Hb2) as [a'' [L2 [E2 H3]]]. subst.
    pick fresh c for (L \u L2).
    pose proof (H3 c ltac:(auto)) as H3c. pose proof (H c ltac:(auto)) as Hc.
    unfold open_tm_wrt_co in H3c, Hc. rewrite Ia in H3c, Hc.
    pose proof (Par_erased _ _ _ _ Hc Ea) as E1. pose proof (Par_erased _ _ _ _ H3c Ea) as E3.
    rewrite (erased_body_openc _ _ E1) in Hc. rewrite (erased_body_openc _ _ E3) in H3c.
    pose proof (erased_body_openc _ _ E1) as I1. pose proof (erased_body_openc _ _ E3) as I3.
    unfold open_tm_wrt_co in E1, E3. rewrite I1 in E1. rewrite I3 in E3.
    destruct (H0 c ltac:(auto) a'' ltac:(unfold open_tm_wrt_co; rewrite Ia; exact H3c) ltac:(unfold open_tm_wrt_co; rewrite Ia; auto)) as [d [Hd1 Hd2]].
    unfold open_tm_wrt_co in Hd1. rewrite I1 in Hd1.
    assert (Ed : erased_tm d) by (eapply Par_erased; eauto).
    exists (a_UCAbs d). split.
    + apply (Par_CAbs empty). intros. unfold open_tm_wrt_co. rewrite I1, (erased_openc_id d); auto.
    + apply (Par_CAbs empty). intros. unfold open_tm_wrt_co. rewrite I3, (erased_openc_id d); auto.
  - (* cpi *)
    inversion He; subst.
    destruct (erased_CPi_body _ _ He) as [Ea Ia].
    destruct (Par_CPi_inv _ _ _ _ _ _ _ Hb2) as [A'' [B'' [A1'' [a'' [L2 [E2 [HA [HB [HA1 H5]]]]]]]]]. subst.
    destruct (IHPar1 _ HA ltac:(auto)) as [cA [HcA1 HcA2]].
    destruct (IHPar2 _ HB ltac:(auto)) as [cB [HcB1 HcB2]].
    destruct (IHPar3 _ HA1 ltac:(auto)) as [cA1 [HcA11 HcA12]].
    pick fresh c for (L \u L2).
    pose proof (H5 c ltac:(auto)) as H3c. pose proof (H1 c ltac:(auto)) as Hc.
    unfold open_tm_wrt_co in H3c, Hc. rewrite Ia in H3c, Hc.
    pose proof (Par_erased _ _ _ _ Hc Ea) as E1. pose proof (Par_erased _ _ _ _ H3c Ea) as E3.
    pose proof (erased_body_openc _ _ E1) as I1. pose proof (erased_body_openc _ _ E3) as I3.
    rewrite I1 in Hc. rewrite I3 in H3c.
    destruct (H2 c ltac:(auto) a'' ltac:(unfold open_tm_wrt_co; rewrite Ia; exact H3c) ltac:(unfold open_tm_wrt_co; rewrite Ia; auto)) as [d [Hd1 Hd2]].
    unfold open_tm_wrt_co in Hd1. rewrite I1 in Hd1.
    assert (Ed : erased_tm d). { eapply Par_erased; [exact Hd1 | rewrite <- (I1 0 (g_Var_f c)); exact E1]. }
    exists (a_CPi (Eq cA cB cA1) d). split.
    + apply (Par_CPi empty); auto. intros. unfold open_tm_wrt_co. rewrite I1, (erased_openc_id d); auto.
    + apply (Par_CPi empty); auto. intros. unfold open_tm_wrt_co. rewrite I3, (erased_openc_id d); auto.
  - (* axiom *)
    inversion Hb2; subst.
    + exists a. split; eauto using Par_Axiom. apply Par_Refl. apply binds_toplevel in H. dsplit; subst. apply lc_FixDef.
    + repeat match goal with Hb : binds _ _ toplevel |- _ => apply binds_toplevel in Hb; dsplit; subst end.
      exists (erase_tm FixDef). split; apply Par_Refl; apply lc_FixDef.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** * multi-step reduction and joinability *)
Inductive mpar : tm -> tm -> Prop :=
| mp_refl : forall a, mpar a a
| mp_step : forall a b c, P a b -> mpar b c -> mpar a c.
#[export] Hint Constructors mpar : core.

Definition joinsE a b := exists c, mpar a c /\ mpar b c.

Lemma mpar_trans : forall a b c, mpar a b -> mpar b c -> mpar a c.
Proof. induction 1; eauto. Qed.
Lemma mpar_one : forall a b, P a b -> mpar a b.
Proof. eauto. Qed.
Lemma mpar_erased : forall a b, mpar a b -> erased_tm a -> erased_tm b.
Proof. induction 1; eauto using Par_erased. Qed.

Lemma strip : forall a b, P a b -> forall c, mpar a c -> erased_tm a -> exists d, mpar b d /\ P c d.
Proof.
  intros a b H c H1. revert b H. induction H1; intros.
  - exists b. split; auto; try (apply Par_Refl; eapply Par_lc2; eauto).
  - destruct (Par_diamond _ _ _ _ H0 _ H H2) as [d [Hd1 Hd2]].
    destruct (IHmpar d Hd2 ltac:(eapply Par_erased; eauto)) as [e [He1 He2]].
    exists e. split; eauto.
Qed.

Lemma confluence : forall a b, mpar a b -> forall c, mpar a c -> erased_tm a -> exists d, mpar b d /\ mpar c d.
Proof.
  induction 1; intros.
  - exists c. auto.
  - destruct (strip _ _ H _ H1 H2) as [d [Hd1 Hd2]].
    destruct (IHmpar d Hd1 ltac:(eapply Par_erased; eauto)) as [e [He1 He2]].
    exists e. split; eauto.
Qed.

Lemma joins_refl : forall a, joinsE a a.
Proof. intros. exists a. auto. Qed.
Lemma joins_sym : forall a b, joinsE a b -> joinsE b a.
Proof. intros a b [c [H1 H2]]. exists c. auto. Qed.
Lemma joins_trans : forall a b c, joinsE a b -> joinsE b c -> erased_tm b -> joinsE a c.
Proof.
  intros a b c [d [H1 H2]] [e [H3 H4]] Hb.
  destruct (confluence _ _ H2 _ H3 Hb) as [f [Hf1 Hf2]].
  exists f. split; eapply mpar_trans; eauto.
Qed.

(** ** congruences *)
Lemma mpar_App : forall a a' b b' rho, mpar a a' -> mpar b b' -> lc_tm a' -> lc_tm b ->
  mpar (a_App a rho b) (a_App a' rho b').
Proof.
  intros a a' b b' rho H1. induction H1; intros.
  - induction H; auto. eapply mp_step. apply Par_App; [apply Par_Refl; auto | eauto]. apply IHmpar; auto.
    eapply Par_lc2; eauto.
  - eapply mp_step. apply Par_App; [eauto | apply Par_Refl; auto]. eauto.
Qed.
Lemma mpar_CApp : forall a a', mpar a a' -> mpar (a_CApp a g_Triv) (a_CApp a' g_Triv).
Proof. induction 1; eauto. eapply mp_step; eauto. apply Par_CApp. auto. Qed.

Lemma mpar_UCAbs : forall a a', mpar a a' -> erased_tm a -> mpar (a_UCAbs a) (a_UCAbs a').
Proof.
  induction 1; intros; auto.
  pose proof (Par_erased _ _ _ _ H H1).
  eapply mp_step; [|apply IHmpar; auto].
  apply (Par_CAbs empty). intros. unfold open_tm_wrt_co.
  rewrite !erased_openc_id; auto.
Qed.

Lemma mpar_CPi : forall a b A B a' b' A' B',
  mpar a a' -> mpar b b' -> mpar A A' -> mpar B B' -> erased_tm a -> erased_tm b -> erased_tm A -> erased_tm B ->
  mpar (a_CPi (Eq a b A) B) (a_CPi (Eq a' b' A') B').
Proof.
  intros a b A B a' b' A' B' Ma Mb MA MB Ea Eb EA EB.
  assert (CP : forall a b A B a1 b1 A1 B1, P a a1 -> P b b1 -> P A A1 -> P B B1 -> erased_tm B ->
                 P (a_CPi (Eq a b A) B) (a_CPi (Eq a1 b1 A1) B1)).
  { intros. apply (Par_CPi empty); auto. intros. unfold open_tm_wrt_co.
    rewrite !erased_openc_id; eauto using Par_erased. }
  assert (Ea' : erased_tm a') by (eapply mpar_erased; eauto).
  assert (Eb' : erased_tm b') by (eapply mpar_erased; eauto).
  assert (EA' : erased_tm A') by (eapply mpar_erased; eauto).
  apply mpar_trans with (b := a_CPi (Eq a' b A) B).
  { clear - Ma Ea Eb EA EB CP. revert Ea. induction Ma; intros; auto.
    eapply mp_step; [|apply IHMa; eauto using Par_erased].
    apply CP; auto; apply Par_Refl; apply erased_lc; auto. }
  apply mpar_trans with (b := a_CPi (Eq a' b' A) B).
  { clear - Mb Ea' Eb EA EB CP. revert Eb. induction Mb; intros; auto.
    eapply mp_step; [|apply IHMb; eauto using Par_erased].
    apply CP; auto; apply Par_Refl; apply erased_lc; auto. }
  apply mpar_trans with (b := a_CPi (Eq a' b' A') B).
  { clear - MA Ea' Eb' EA EB CP. revert EA. induction MA; intros; auto.
    eapply mp_step; [|apply IHMA; eauto using Par_erased].
    apply CP; auto; apply Par_Refl; apply erased_lc; auto. }
  { clear - MB Ea' Eb' EA' EB CP. revert EB. induction MB; intros; auto.
    eapply mp_step; [|apply IHMB; eauto using Par_erased].
    apply CP; auto; apply Par_Refl; apply erased_lc; auto. }
Qed.

Lemma mpar_Pi_l : forall rho A A' B, mpar A A' -> erased_tm (a_Pi rho A B) -> mpar (a_Pi rho A B) (a_Pi rho A' B).
Proof.
  intros rho A A' B H. induction H; intros; auto.
  inversion H1; subst.
  eapply mp_step; [|apply IHmpar; apply (erased_a_Pi L); eauto using Par_erased].
  apply (Par_Pi L); auto. intros. apply Par_Refl. apply erased_lc; auto.
Qed.

Lemma mpar_body : forall x s t, mpar s t -> forall B, s = open_tm_wrt_tm B (a_Var_f x) -> x `notin` fv_tm_tm_tm B ->
  erased_tm s ->
  exists B', t = open_tm_wrt_tm B' (a_Var_f x) /\ x `notin` fv_tm_tm_tm B' /\
   forall (Q : tm -> Prop),
     (forall B1 B2, (forall y, y `notin` fv_tm_tm_tm B1 \u fv_tm_tm_tm B2 \u {{x}} ->
                       P (open_tm_wrt_tm B1 (a_Var_f y)) (open_tm_wrt_tm B2 (a_Var_f y))) ->
        Q B1 -> Q B2) -> Q B -> Q B'.
Proof.
  induction 1; intros; subst.
  - exists B. repeat split; auto.
  - set (B1 := close_tt_tm 0 x b).
    assert (Eb : b = open_tm_wrt_tm B1 (a_Var_f x)) by (unfold B1; rewrite close_open_var; auto).
    assert (Fb : x `notin` fv_tm_tm_tm B1) by apply fv_close_notin.
    destruct (IHmpar B1 Eb Fb ltac:(eapply Par_erased; eauto)) as [B' [E1 [F1 HQ]]].
    exists B'. repeat split; auto.
    intros Q HQ1 HQB. apply HQ; auto. apply (HQ1 B); auto.
    intros. rewrite (subst_intro_tm_wrt_tm B (a_Var_f y) x); auto.
    rewrite (subst_intro_tm_wrt_tm B1 (a_Var_f y) x); auto.
    rewrite <- Eb. apply Par_subst0; auto.
Qed.

Lemma mpar_Pi_r : forall rho A B B' x, mpar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) ->
  x `notin` fv_tm_tm_tm B \u fv_tm_tm_tm B' -> erased_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm A ->
  mpar (a_Pi rho A B) (a_Pi rho A B').
Proof.
  intros. destruct (mpar_body _ _ _ H B eq_refl ltac:(auto) H1) as [B'' [E1 [F1 HQ]]].
  apply open_inj_tm in E1; [|fsetdec]. subst.
  apply (HQ (fun B2 => mpar (a_Pi rho A B) (a_Pi rho A B2))); auto.
  intros. eapply mpar_trans; eauto. eapply mp_step; [|apply mp_refl].
  apply (Par_Pi (fv_tm_tm_tm B1 \u fv_tm_tm_tm B2 \u {{x}})); auto.
Qed.
Lemma mpar_UAbs_r : forall rho B B' x, mpar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) ->
  x `notin` fv_tm_tm_tm B \u fv_tm_tm_tm B' -> erased_tm (open_tm_wrt_tm B (a_Var_f x)) ->
  mpar (a_UAbs rho B) (a_UAbs rho B').
Proof.
  intros. destruct (mpar_body _ _ _ H B eq_refl ltac:(auto) H1) as [B'' [E1 [F1 HQ]]].
  apply open_inj_tm in E1; [|fsetdec]. subst.
  apply (HQ (fun B2 => mpar (a_UAbs rho B) (a_UAbs rho B2))); auto.
  intros. eapply mpar_trans; eauto. eapply mp_step; [|apply mp_refl].
  apply (Par_Abs (fv_tm_tm_tm B1 \u fv_tm_tm_tm B2 \u {{x}})); auto.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** ** inversion of multi-step reduction *)
Lemma mpar_Pi_inv : forall rho A B c, mpar (a_Pi rho A B) c -> erased_tm (a_Pi rho A B) ->
  exists A' B' L, c = a_Pi rho A' B' /\ mpar A A' /\ forall x, x `notin` L -> mpar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)).
Proof.
  intros rho A B c H. remember (a_Pi rho A B) as t eqn:Et. revert rho A B Et.
  induction H; intros rho0 A0 B0 Et He; subst.
  - exists A0, B0, empty. repeat split; auto.
  - destruct (Par_Pi_inv _ _ _ _ _ _ H) as [A1 [B1 [L1 [E1 [HA HB]]]]]. subst.
    destruct (IHmpar _ _ _ eq_refl ltac:(eapply Par_erased; eauto)) as [A2 [B2 [L2 [E2 [HA2 HB2]]]]]. subst.
    exists A2, B2, (L1 \u L2). repeat split; eauto.
    intros x Hx. eapply mp_step; [apply HB; fsetdec | apply HB2; fsetdec].
Qed.

Lemma mpar_CPi_inv : forall a b A B c, mpar (a_CPi (Eq a b A) B) c -> erased_tm (a_CPi (Eq a b A) B) ->
  exists a' b' A' B', c = a_CPi (Eq a' b' A') B' /\ mpar a a' /\ mpar b b' /\ mpar A A' /\ mpar B B'.
Proof.
  intros a b A B c H. remember (a_CPi (Eq a b A) B) as t eqn:Et. revert a b A B Et.
  induction H; intros a0 b0 A0 B0 Et H1; subst.
  - exists a0, b0, A0, B0. repeat split; auto.
  - destruct (Par_CPi_inv _ _ _ _ _ _ _ H) as [a1 [b1 [A1 [B1 [L1 [E1 [Ha [Hb [HA HB]]]]]]]]]. subst.
    assert (E2 : erased_tm (a_CPi (Eq a1 b1 A1) B1)) by (eapply Par_erased; eauto).
    destruct (IHmpar _ _ _ _ eq_refl E2) as [a2 [b2 [A2 [B2 [E3 [Ha2 [Hb2 [HA2 HB2]]]]]]]]. subst.
    exists a2, b2, A2, B2. repeat split; eauto.
    destruct (erased_CPi_body _ _ H1) as [_ I1]. destruct (erased_CPi_body _ _ E2) as [_ I2].
    pick fresh c for L1. pose proof (HB c ltac:(auto)) as HBc. unfold open_tm_wrt_co in HBc.
    rewrite I1, I2 in HBc. eauto.
Qed.

Lemma Par_Star_inv : forall G D c, Par G D a_Star c -> c = a_Star.
Proof. intros. inversion H; auto. Qed.
Lemma mpar_Star : forall c, mpar a_Star c -> c = a_Star.
Proof. intros. remember a_Star as t eqn:Et. induction H; subst; auto. apply Par_Star_inv in H. subst. auto. Qed.
Lemma mpar_Pi_shape : forall rho A B c, mpar (a_Pi rho A B) c -> exists A' B', c = a_Pi rho A' B'.
Proof.
  intros. remember (a_Pi rho A B) as t eqn:Et. revert rho A B Et. induction H; intros; subst; eauto.
  inversion H; subst; eauto.
Qed.
Lemma mpar_CPi_shape : forall phi B c, mpar (a_CPi phi B) c -> exists phi' B', c = a_CPi phi' B'.
Proof.
  intros. remember (a_CPi phi B) as t eqn:Et. revert phi B Et. induction H; intros; subst; eauto.
  inversion H; subst; eauto.
Qed.

Lemma joins_Star_Pi : forall rho A B, joinsE a_Star (a_Pi rho A B) -> False.
Proof.
  intros rho A B [c [H1 H2]]. apply mpar_Star in H1. subst.
  destruct (mpar_Pi_shape _ _ _ _ H2) as [? [? E]]. discriminate.
Qed.
Lemma joins_CPi_Pi : forall phi B0 rho A B, joinsE (a_CPi phi B0) (a_Pi rho A B) -> False.
Proof.
  intros phi B0 rho A B [c [H1 H2]]. destruct (mpar_CPi_shape _ _ _ H1) as [? [? E]]. subst.
  destruct (mpar_Pi_shape _ _ _ _ H2) as [? [? E]]. discriminate.
Qed.
Lemma joins_Pi_Pi : forall rho A B rho' A' B', joinsE (a_Pi rho A B) (a_Pi rho' A' B') -> rho = rho'.
Proof.
  intros rho A B rho' A' B' [c [H1 H2]]. destruct (mpar_Pi_shape _ _ _ _ H1) as [? [? E]]. subst.
  destruct (mpar_Pi_shape _ _ _ _ H2) as [? [? E]]. inversion E; auto.
Qed.
Lemma joins_Star_CPi : forall phi B, joinsE a_Star (a_CPi phi B) -> False.
Proof.
  intros phi B [c [H1 H2]]. apply mpar_Star in H1. subst.
  destruct (mpar_CPi_shape _ _ _ H2) as [? [? E]]. discriminate.
Qed.

(** ** joinability congruences *)
Lemma erased_mpar_lc : forall a b, mpar a b -> erased_tm a -> lc_tm b.
Proof. intros. apply erased_lc. eapply mpar_erased; eauto. Qed.

Lemma joins_App : forall a a' b b' rho, joinsE a a' -> joinsE b b' ->
  erased_tm a -> erased_tm a' -> erased_tm b -> erased_tm b' -> joinsE (a_App a rho b) (a_App a' rho b').
Proof.
  intros a a' b b' rho [c [H1 H2]] [d [H3 H4]] Ea Ea' Eb Eb'.
  exists (a_App c rho d). split; apply mpar_App; eauto using erased_mpar_lc, erased_lc.
Qed.
Lemma joins_CApp : forall a a', joinsE a a' -> joinsE (a_CApp a g_Triv) (a_CApp a' g_Triv).
Proof. intros a a' [c [H1 H2]]. exists (a_CApp c g_Triv). split; apply mpar_CApp; auto. Qed.
Lemma joins_UCAbs : forall a a', joinsE a a' -> erased_tm a -> erased_tm a' -> joinsE (a_UCAbs a) (a_UCAbs a').
Proof. intros a a' [c [H1 H2]] E1 E2. exists (a_UCAbs c). split; apply mpar_UCAbs; auto. Qed.
Lemma joins_CPi : forall a b A B a' b' A' B', joinsE a a' -> joinsE b b' -> joinsE A A' -> joinsE B B' ->
  erased_tm a -> erased_tm b -> erased_tm A -> erased_tm B ->
  erased_tm a' -> erased_tm b' -> erased_tm A' -> erased_tm B' ->
  joinsE (a_CPi (Eq a b A) B) (a_CPi (Eq a' b' A') B').
Proof.
  intros a b A B a' b' A' B' [c1 [H1 H2]] [c2 [H3 H4]] [c3 [H5 H6]] [c4 [H7 H8]]; intros.
  exists (a_CPi (Eq c1 c2 c3) c4). split; apply mpar_CPi; auto.
Qed.

Lemma joins_Pi : forall L rho A B A' B', joinsE A A' ->
  (forall x, x `notin` L -> joinsE (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  erased_tm (a_Pi rho A B) -> erased_tm (a_Pi rho A' B') -> joinsE (a_Pi rho A B) (a_Pi rho A' B').
Proof.
  intros L rho A B A' B' [cA [HA1 HA2]] HB E1 E2.
  destruct (erased_Pi_inv _ _ _ E1) as [EA [L1 EB]].
  destruct (erased_Pi_inv _ _ _ E2) as [EA' [L2 EB']].
  pick fresh x for (L \u L1 \u L2 \u fv_tm_tm_tm B \u fv_tm_tm_tm B').
  destruct (HB x ltac:(auto)) as [d [Hd1 Hd2]].
  exists (a_Pi rho cA (close_tt_tm 0 x d)). split.
  - eapply mpar_trans. apply mpar_Pi_l; eauto.
    eapply mpar_Pi_r with (x := x); eauto.
    + rewrite close_open_var. auto.
    + pose proof (fv_close_notin d x). fsetdec.
    + eapply erased_mpar_lc; eauto.
  - eapply mpar_trans. apply mpar_Pi_l; eauto.
    eapply mpar_Pi_r with (x := x); eauto.
    + rewrite close_open_var. auto.
    + pose proof (fv_close_notin d x). fsetdec.
    + eapply erased_mpar_lc; eauto.
Qed.

Lemma joins_UAbs : forall L rho B B',
  (forall x, x `notin` L -> joinsE (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  erased_tm (a_UAbs rho B) -> erased_tm (a_UAbs rho B') -> joinsE (a_UAbs rho B) (a_UAbs rho B').
Proof.
  intros L rho B B' HB E1 E2.
  destruct (erased_UAbs_inv _ _ E1) as [L1 EB].
  destruct (erased_UAbs_inv _ _ E2) as [L2 EB'].
  pick fresh x for (L \u L1 \u L2 \u fv_tm_tm_tm B \u fv_tm_tm_tm B').
  destruct (HB x ltac:(auto)) as [d [Hd1 Hd2]].
  exists (a_UAbs rho (close_tt_tm 0 x d)). split.
  - eapply mpar_UAbs_r with (x := x); eauto.
    + rewrite close_open_var. auto.
    + pose proof (fv_close_notin d x). fsetdec.
  - eapply mpar_UAbs_r with (x := x); eauto.
    + rewrite close_open_var. auto.
    + pose proof (fv_close_notin d x). fsetdec.
Qed.

Lemma mpar_subst_l : forall s t u x, mpar s t -> erased_tm s -> lc_tm u ->
  mpar (subst_tm_tm u x s) (subst_tm_tm u x t).
Proof.
  induction 1; intros; auto.
  eapply mp_step; [|apply IHmpar; eauto using Par_erased].
  apply Par_subst0; auto.
Qed.
Lemma mpar_subst_r : forall u e t x, mpar u e -> erased_tm t ->
  mpar (subst_tm_tm u x t) (subst_tm_tm e x t).
Proof.
  induction 1; intros; auto.
  eapply mp_step; [|apply IHmpar; auto]. apply Par_refl_subst; auto.
Qed.

Lemma mpar_open_body : forall L B D u e,
  (forall x, x `notin` L -> mpar (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm D (a_Var_f x))) ->
  (forall x, x `notin` L -> erased_tm (open_tm_wrt_tm B (a_Var_f x))) ->
  mpar u e -> erased_tm u -> mpar (open_tm_wrt_tm B u) (open_tm_wrt_tm D e).
Proof.
  intros. pick fresh x for (L \u fv_tm_tm_tm B \u fv_tm_tm_tm D).
  rewrite (subst_intro_tm_wrt_tm B u x), (subst_intro_tm_wrt_tm D e x); auto.
  apply mpar_trans with (b := subst_tm_tm u x (open_tm_wrt_tm D (a_Var_f x))).
  - apply mpar_subst_l; [apply H; fsetdec | apply H0; fsetdec | eauto using erased_lc].
  - apply mpar_subst_r; auto. eapply mpar_erased; [apply H; fsetdec | apply H0; fsetdec].
Qed.

Lemma Beta_Par : forall G D a b, Beta a b -> Par G D a b.
Proof.
  intros. destruct H.
  - apply Par_Beta; apply Par_Refl; auto. apply Value_lc in H0. auto.
  - apply Par_CBeta. apply Par_Refl. auto.
  - eapply Par_Axiom; eauto.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** * Consistency: annotated equalities imply joinability of the erasures *)
Definition GoodA G D := forall c a b A, binds c (Co (Eq a b A)) G -> c `in` D -> joinsE (erase_tm a) (erase_tm b).

Lemma GoodA_tm : forall G D x A, GoodA G D -> GoodA (x ~ Tm A ++ G) D.
Proof. unfold GoodA. intros. destruct H0 as [H0|H0]; [inversion H0 | eauto]. Qed.
Lemma GoodA_co : forall G D c phi, GoodA G D -> c `notin` D -> GoodA (c ~ Co phi ++ G) D.
Proof. unfold GoodA. intros. destruct H1 as [H1|H1]; [inversion H1; subst; fsetdec | eauto]. Qed.

Ltac erl := apply erased_erase_tm; first [eapply Typing_lc1; eassumption | eapply DefEq_lc1; eassumption
                                          | eapply DefEq_lc2; eassumption | eapply Typing_lc2; eassumption].

Lemma erased_erase_CPi_parts : forall a b A B, lc_tm (a_CPi (Eq a b A) B) ->
  erased_tm (erase_tm a) /\ erased_tm (erase_tm b) /\ erased_tm (erase_tm A) /\ erased_tm (erase_tm B).
Proof.
  intros. apply erased_erase_tm in H. simpl in H. destruct (erased_CPi_body _ _ H) as [E _].
  inversion H; subst. auto.
Qed.
Lemma erased_erase_CAbs_body : forall phi b, lc_tm (a_CAbs phi b) -> erased_tm (erase_tm b).
Proof. intros. apply erased_erase_tm in H. simpl in H. apply (erased_UCAbs_body _ H). Qed.

Lemma erase_eq_open_tt : forall L B3 B2 g1,
  (forall x, x `notin` L -> open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))) ->
  erase_tm B3 = erase_tm B2.
Proof.
  intros. pick fresh x for (L \u fv_tm_tm_tm (erase_tm B3) \u fv_tm_tm_tm (erase_tm B2)).
  pose proof (f_equal erase_tm (H x ltac:(auto))). rewrite !erase_open_tm_wrt_tm in H0. simpl in H0.
  eapply open_inj_tm; eauto.
Qed.
Lemma erase_eq_open_tc : forall L B3 B2 g1,
  (forall c, c `notin` L -> open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) ->
  erase_tm B3 = erase_tm B2.
Proof.
  intros. pick fresh c for L. pose proof (f_equal erase_tm (H c ltac:(auto))). rewrite !erase_open_tm_wrt_co in H0. auto.
Qed.

Lemma ann_bridge :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> GoodA G D ->
     match p1, p2 with Eq a b A, Eq a' b' A' =>
       joinsE (erase_tm a) (erase_tm a') /\ joinsE (erase_tm b) (erase_tm b') /\ joinsE (erase_tm A) (erase_tm A') end) /\
  (forall G D g a b, AnnDefEq G D g a b -> GoodA G D -> joinsE (erase_tm a) (erase_tm b)) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; try exact I.
  - (* PropCong *) repeat split; eauto using joins_refl.
  - (* CPiFst *)
    destruct phi1 as [a1 b1 c1], phi2 as [a2 b2 c2].
    match goal with Hd : AnnDefEq _ _ _ ?l ?r |- _ =>
      assert (E1 : erased_tm (erase_tm l)) by erl; assert (E2 : erased_tm (erase_tm r)) by erl end.
    match goal with IH : GoodA _ _ -> joinsE _ _, HG : GoodA _ _ |- _ => destruct (IH HG) as [c [M1 M2]] end.
    simpl in *.
    destruct (mpar_CPi_inv _ _ _ _ _ M1 E1) as [x1 [y1 [z1 [w1 [Ec [Mx [My [Mz Mw]]]]]]]]. subst.
    destruct (mpar_CPi_inv _ _ _ _ _ M2 E2) as [x2 [y2 [z2 [w2 [Ec [Mx2 [My2 [Mz2 Mw2]]]]]]]].
    inversion Ec; subst.
    repeat split; [exists x2 | exists y2 | exists z2]; auto.
  - (* IsoSym *)
    destruct phi1, phi2.
    match goal with IH : GoodA _ _ -> _, HG : GoodA _ _ |- _ => destruct (IH HG) as [? [? ?]] end.
    repeat split; apply joins_sym; auto.
  - (* IsoConv *)
    simpl. repeat split; first [ match goal with e : erase_tm ?x = erase_tm ?y |- joinsE (erase_tm ?x) (erase_tm ?y) => rewrite e; apply joins_refl end | auto ].
  - (* Assn *) eauto.
  - (* Refl *) apply joins_refl.
  - (* EraseEq *) match goal with e : erase_tm ?x = erase_tm ?y |- joinsE (erase_tm ?x) (erase_tm ?y) => rewrite e; apply joins_refl end.
  - (* Sym *) apply joins_sym. auto.
  - (* Trans *) eapply joins_trans; eauto. erl.
  - (* Beta *) exists (erase_tm a2). split; auto. apply mpar_one. apply Beta_Par. auto.
  - (* PiCong *)
    simpl.
    match goal with e : forall x, x `notin` L -> open_tm_wrt_tm B3 _ = _ |- _ => rewrite (erase_eq_open_tt _ _ _ _ e) end.
    assert (E1 : erased_tm (erase_tm (a_Pi rho A1 B1))) by erl.
    assert (E2 : erased_tm (erase_tm (a_Pi rho A2 B3))) by erl.
    simpl in E1, E2.
    match goal with e : forall x, x `notin` L -> open_tm_wrt_tm B3 _ = _ |- _ => rewrite (erase_eq_open_tt _ _ _ _ e) in E2 end.
    apply (joins_Pi (L \u dom G)); auto.
    intros x Hx. rewrite <- !(erase_open_tm_wrt_tm _ (a_Var_f x)).
    match goal with IH : forall x, x `notin` L -> GoodA _ _ -> _ |- _ => apply IH; [fsetdec | apply GoodA_tm; auto] end.
  - (* AbsCong *)
    simpl.
    match goal with e : forall x, x `notin` L -> open_tm_wrt_tm b3 _ = _ |- _ => rewrite (erase_eq_open_tt _ _ _ _ e) end.
    apply (joins_UAbs (L \u dom G)).
    + intros x Hx. rewrite <- !(erase_open_tm_wrt_tm _ (a_Var_f x)).
      match goal with IH : forall x, x `notin` L -> GoodA _ _ -> _ |- _ => apply IH; [fsetdec | apply GoodA_tm; auto] end.
    + apply (erased_a_Abs L). intros x Hx. rewrite <- (erase_open_tm_wrt_tm _ (a_Var_f x)).
      match goal with Hd : forall x, x `notin` L -> AnnDefEq _ _ _ (open_tm_wrt_tm b1 _) _ |- _ =>
        apply erased_erase_tm; eapply DefEq_lc1; apply Hd; auto end.
    + apply (erased_a_Abs L). intros x Hx. rewrite <- (erase_open_tm_wrt_tm _ (a_Var_f x)).
      match goal with Hd : forall x, x `notin` L -> AnnDefEq _ _ _ (open_tm_wrt_tm b1 _) _ |- _ =>
        apply erased_erase_tm; eapply DefEq_lc2; apply Hd; auto end.
  - (* AppCong *)
    destruct rho; simpl.
    + apply joins_App; auto; erl.
    + apply joins_App; auto using joins_refl; try erl; constructor.
  - (* PiFst *)
    match goal with Hd : AnnDefEq _ _ _ ?l ?r |- _ =>
      assert (E1 : erased_tm (erase_tm l)) by erl; assert (E2 : erased_tm (erase_tm r)) by erl end.
    match goal with IH : GoodA _ _ -> joinsE _ _, HG : GoodA _ _ |- _ => destruct (IH HG) as [c [M1 M2]] end.
    simpl in *.
    destruct (mpar_Pi_inv _ _ _ _ M1 E1) as [A1' [B1' [L1 [Ec [MA1 MB1]]]]]. subst.
    destruct (mpar_Pi_inv _ _ _ _ M2 E2) as [A2' [B2' [L2 [Ec [MA2 MB2]]]]]. inversion Ec; subst.
    exists A2'. auto.
  - (* PiSnd *)
    match goal with Hd : AnnDefEq _ _ g1 ?l ?r |- _ =>
      assert (E1 : erased_tm (erase_tm l)) by erl; assert (E2 : erased_tm (erase_tm r)) by erl end.
    match goal with IH : GoodA _ _ -> joinsE (erase_tm (a_Pi _ _ _)) _, HG : GoodA _ _ |- _ => destruct (IH HG) as [c [M1 M2]] end.
    match goal with IH : GoodA _ _ -> joinsE (erase_tm a1) _, HG : GoodA _ _ |- _ => destruct (IH HG) as [e [Me1 Me2]] end.
    simpl in *.
    destruct (mpar_Pi_inv _ _ _ _ M1 E1) as [A1' [B1' [L1 [Ec [MA1 MB1]]]]]. subst.
    destruct (mpar_Pi_inv _ _ _ _ M2 E2) as [A2' [B2' [L2 [Ec [MA2 MB2]]]]]. inversion Ec; subst.
    destruct (erased_Pi_inv _ _ _ E1) as [_ [L3 EB1]]. destruct (erased_Pi_inv _ _ _ E2) as [_ [L4 EB2]].
    rewrite !erase_open_tm_wrt_tm.
    exists (open_tm_wrt_tm B2' e). split.
    + apply (mpar_open_body (L1 \u L3)); auto; try erl.
    + apply (mpar_open_body (L2 \u L4)); auto; try erl.
  - (* CPiCong *)
    destruct phi1 as [p1 q1 r1], phi2 as [p2 q2 r2]. simpl in *.
    match goal with e : forall c, c `notin` L -> open_tm_wrt_co B3 _ = _ |- _ => rewrite (erase_eq_open_tc _ _ _ _ e) end.
    match goal with Ht : AnnTyping _ (a_CPi (Eq p1 q1 r1) B1) _ |- _ =>
      destruct (erased_erase_CPi_parts _ _ _ _ (Typing_lc1 _ _ _ Ht)) as [Ep1 [Eq1 [Er1 EB1]]] end.
    match goal with Ht : AnnTyping _ (a_CPi (Eq p1 q1 r1) B2) _ |- _ =>
      destruct (erased_erase_CPi_parts _ _ _ _ (Typing_lc1 _ _ _ Ht)) as [_ [_ [_ EB2]]] end.
    match goal with Ht : AnnTyping _ (a_CPi (Eq p2 q2 r2) B3) _ |- _ =>
      destruct (erased_erase_CPi_parts _ _ _ _ (Typing_lc1 _ _ _ Ht)) as [Ep2 [Eq2 [Er2 _]]] end.
    match goal with IH : GoodA _ _ -> joinsE _ _ /\ _, HG : GoodA _ _ |- _ => destruct (IH HG) as [J1 [J2 J3]] end.
    pick fresh c for (L \u D).
    match goal with IH : forall c, c `notin` L -> GoodA _ _ -> _, HG : GoodA _ _ |- _ =>
      pose proof (IH c ltac:(auto) (GoodA_co _ _ _ _ HG ltac:(auto))) as J4 end.
    rewrite !erase_open_tm_wrt_co in J4.
    apply joins_CPi; auto.
  - (* CAbsCong *)
    simpl.
    match goal with e : forall c, c `notin` L -> open_tm_wrt_co a3 _ = _ |- _ => rewrite (erase_eq_open_tc _ _ _ _ e) end.
    match goal with Ht : AnnTyping _ (a_CAbs phi1 a1) _ |- _ => pose proof (erased_erase_CAbs_body _ _ (Typing_lc1 _ _ _ Ht)) as E1 end.
    match goal with Ht : AnnTyping _ (a_CAbs phi1 a2) _ |- _ => pose proof (erased_erase_CAbs_body _ _ (Typing_lc1 _ _ _ Ht)) as E2 end.
    pick fresh c for (L \u D).
    match goal with IH : forall c, c `notin` L -> GoodA _ _ -> _, HG : GoodA _ _ |- _ =>
      pose proof (IH c ltac:(auto) (GoodA_co _ _ _ _ HG ltac:(auto))) as J4 end.
    rewrite !erase_open_tm_wrt_co in J4.
    apply joins_UCAbs; auto.
  - (* CAppCong *) simpl. apply joins_CApp. auto.
  - (* CPiSnd *)
    rewrite !erase_open_tm_wrt_co.
    match goal with Hd : AnnDefEq _ _ g1 ?l ?r |- _ =>
      assert (E1 : erased_tm (erase_tm l)) by erl; assert (E2 : erased_tm (erase_tm r)) by erl end.
    match goal with IH : GoodA _ _ -> joinsE (erase_tm (a_CPi _ _)) _, HG : GoodA _ _ |- _ => destruct (IH HG) as [w [M1 M2]] end.
    simpl in *.
    destruct (mpar_CPi_inv _ _ _ _ _ M1 E1) as [x1 [y1 [z1 [w1 [Ec [Mx [My [Mz Mw]]]]]]]]. subst.
    destruct (mpar_CPi_inv _ _ _ _ _ M2 E2) as [x2 [y2 [z2 [w2 [Ec [Mx2 [My2 [Mz2 Mw2]]]]]]]].
    inversion Ec; subst. exists w2. auto.
  - (* Cast *)
    match goal with Hd : AnnDefEq _ _ g1 ?l ?r |- _ =>
      assert (E1 : erased_tm (erase_tm l)) by erl; assert (E2 : erased_tm (erase_tm r)) by erl end.
    match goal with IH : GoodA _ _ -> joinsE _ _, HG : GoodA _ _ |- _ => pose proof (IH HG) as J0 end.
    match goal with IH : GoodA _ _ -> _ /\ _, HG : GoodA _ _ |- _ => pose proof (IH HG) as J end.
    simpl in J. destruct J as [J1 [J2 J3]].
    eapply joins_trans; [apply joins_sym; exact J1 | | auto].
    eapply joins_trans; [exact J0 | exact J2 | auto].
  - (* IsoSnd *)
    match goal with IH : GoodA _ _ -> _, HG : GoodA _ _ |- _ => pose proof (IH HG) as J end.
    simpl in J. tauto.
Qed.
Require Import Stdlib.Arith.Arith Stdlib.micromega.Lia.

(** * Progress *)
Lemma hr_weaken : forall G a b, head_reduction G a b -> forall G', AnnCtx G' -> ctx_incl G G' -> head_reduction G' a b.
Proof.
  induction 1; intros G' HC HI.
  - apply An_AppLeft; auto.
  - apply An_AppAbs; auto.
  - apply An_CAppLeft; auto.
  - apply An_CAppCAbs; auto.
  - assert (HA : AnnTyping G' A a_Star) by (eapply Typing_weaken; eauto).
    apply (An_AbsTerm (L \u dom G')); auto.
    intros x Hx. apply H1; [fsetdec | | apply ctx_incl_cons; auto].
    apply An_ConsTm; auto.
  - eapply An_Axiom; eauto.
  - apply An_ConvTerm; auto.
  - apply An_Combine; auto.
  - eapply An_Push; eauto. eapply DefEq_dom_weak; [eapply DefEq_weaken; eauto | auto].
  - eapply An_CPush; eauto. eapply DefEq_dom_weak; [eapply DefEq_weaken; eauto | auto].
Qed.

Lemma fv_FixDef_ann : fv_tm_tm_tm FixDef [=] empty.
Proof. simpl. fsetdec. Qed.

Lemma hr_subst : forall G0 a b, head_reduction G0 a b -> forall G1 G2 x A u, G0 = G2 ++ x ~ Tm A ++ G1 ->
  AnnTyping G1 u A -> head_reduction (map (subst_sort u x) G2 ++ G1) (subst_tm_tm u x a) (subst_tm_tm u x b).
Proof.
  induction 1; intros G1 G2 x A0 u E Hu; subst; assert (Hlc : lc_tm u) by (eapply Typing_lc1; eauto); simpl.
  - apply An_AppLeft; eauto using lc_subst_tm.
  - rewrite subst_open_tm_wrt_tm; auto. apply An_AppAbs; eauto using lc_subst_tm.
    apply (proj2 Value_subst _ H0 u x Hlc).
  - apply An_CAppLeft; eauto using lc_subst_co.
  - rewrite subst_open_tm_wrt_co; auto. apply An_CAppCAbs; eauto using lc_subst_co, lc_subst_constraint.
    apply (lc_subst_tm _ u x H0 Hlc).
  - apply (An_AbsTerm (L \u {{x}})).
    + apply (proj1 (proj2 ann_subst) _ _ _ H G1 G2 x A0 u eq_refl Hu).
    + intros y Hy. rewrite <- !subst_open_var_tm; auto.
      apply (H1 y ltac:(auto) G1 (y ~ Tm A ++ G2) x A0 u eq_refl Hu).
  - pose proof H as H'. apply binds_an_toplevel in H'. dsplit; subst.
    rewrite subst_fresh_tm. eapply An_Axiom; eauto. rewrite fv_FixDef_ann. fsetdec.
  - apply An_ConvTerm; eauto using lc_subst_co.
  - apply An_Combine; eauto using lc_subst_co. apply (proj2 Value_subst _ H1 u x Hlc).
  - subst. simpl. eapply An_Push; eauto.
    + apply (proj2 Value_subst _ H u x Hlc).
    + pose proof (proj1 (proj2 (proj2 (proj2 ann_subst))) _ _ _ _ _ H0 G1 G2 x A0 u eq_refl Hu) as Hd.
      simpl in Hd. eapply DefEq_dom; eauto.
  - subst. simpl. eapply An_CPush; eauto.
    + apply (proj2 Value_subst _ H u x Hlc).
    + pose proof (proj1 (proj2 (proj2 (proj2 ann_subst))) _ _ _ _ _ H0 G1 G2 x A0 u eq_refl Hu) as Hd.
      simpl in Hd. eapply DefEq_dom; eauto.
Qed.

Lemma hr_rename : forall x A G b c y, head_reduction (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) c ->
  AnnTyping G A a_Star -> x `notin` dom G \u fv_tm_tm_tm b -> y `notin` dom G -> y <> x ->
  head_reduction (y ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f y)) (subst_tm_tm (a_Var_f y) x c).
Proof.
  intros.
  assert (HC0 : AnnCtx G) by (eapply Typing_Ctx; eauto).
  assert (HC1 : AnnCtx (y ~ Tm A ++ G)) by (apply An_ConsTm; auto).
  assert (HC2 : AnnCtx (x ~ Tm A ++ y ~ Tm A ++ G)).
  { apply An_ConsTm; [auto | eapply (Typing_weaken G); [eauto | auto | apply ctx_incl_app] | simpl; fsetdec]. }
  assert (H' : head_reduction (x ~ Tm A ++ y ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) c).
  { eapply hr_weaken; eauto. apply ctx_incl_cons. apply ctx_incl_app. }
  assert (Hy : AnnTyping (y ~ Tm A ++ G) (a_Var_f y) A).
  { apply An_Var; simpl; auto. }
  pose proof (hr_subst _ _ _ H' (y ~ Tm A ++ G) nil x A (a_Var_f y) eq_refl Hy) as Hs.
  simpl in Hs. rewrite (subst_intro_tm_wrt_tm b (a_Var_f y) x); auto.
Qed.

Lemma canonical_Pi : forall G v rho A B, Value v -> AnnTyping G v (a_Pi rho A B) -> exists A' w, v = a_Abs rho A' w.
Proof. intros. inversion H; subst; inversion H0; subst; eauto. Qed.
Lemma canonical_CPi : forall G v phi B, Value v -> AnnTyping G v (a_CPi phi B) -> exists b, v = a_CAbs phi b.
Proof. intros. inversion H; subst; inversion H0; subst; eauto. Qed.
Lemma value_type_shape : forall G v T, Value v -> AnnTyping G v T ->
  T = a_Star \/ (exists rho A B, T = a_Pi rho A B) \/ (exists phi B, T = a_CPi phi B).
Proof. intros. inversion H; subst; inversion H0; subst; eauto 6. Qed.

Lemma DefEq_joins : forall G D g a b, AnnDefEq G D g a b -> GoodA G D -> joinsE (erase_tm a) (erase_tm b).
Proof. intros. eapply ann_bridge; eauto. Qed.

Lemma consist_Pi : forall G g T0 v rho A B, Value v -> AnnTyping G v T0 ->
  AnnDefEq G (dom G) g T0 (a_Pi rho A B) -> GoodA G (dom G) -> exists A' B', T0 = a_Pi rho A' B'.
Proof.
  intros. pose proof (DefEq_joins _ _ _ _ _ H1 H2) as J. simpl in J.
  destruct (value_type_shape _ _ _ H H0) as [E | [[rho' [A' [B' E]]] | [phi [B' E]]]]; subst; simpl in J.
  - exfalso. eapply joins_Star_Pi; eauto.
  - apply joins_Pi_Pi in J. subst. eauto.
  - exfalso. eapply joins_CPi_Pi; eauto.
Qed.
Lemma consist_CPi : forall G g T0 v phi B, Value v -> AnnTyping G v T0 ->
  AnnDefEq G (dom G) g T0 (a_CPi phi B) -> GoodA G (dom G) -> exists phi' B', T0 = a_CPi phi' B'.
Proof.
  intros. pose proof (DefEq_joins _ _ _ _ _ H1 H2) as J. simpl in J.
  destruct (value_type_shape _ _ _ H H0) as [E | [[rho' [A' [B' E]]] | [phi' [B' E]]]]; subst; simpl in J.
  - exfalso. eapply joins_Star_CPi; eauto.
  - exfalso. eapply joins_CPi_Pi; apply joins_sym; eauto.
  - eauto.
Qed.

Lemma AnnGood_GoodA : forall G D, AnnGood G D -> GoodA G D.
Proof.
  unfold AnnGood, Good, GoodA. intros G D [_ H] c a b A Hb Hc.
  assert (Hb' : binds c (Co (Eq (erase_tm a) (erase_tm b) (erase_tm A))) (erase_context G)).
  { unfold erase_context. apply (binds_map_2 _ _ erase_sort _ _ _ Hb). }
  destruct (H _ _ _ _ Hb' Hc) as [C [P1 P2]].
  exists C. split; apply mpar_one; eapply Par_any; eauto.
Qed.

Lemma irr_sub : forall G D a b, irrelevant G D a -> fv_tm_tm_tm (erase_tm b) [<=] fv_tm_tm_tm (erase_tm a) -> irrelevant G D b.
Proof. unfold irrelevant. intros G D a b [H1 H2] Hs. split; auto. intros. pose proof (H1 _ _ H). fsetdec. Qed.

Lemma irrelevant_ext : forall G x A a, irrelevant G (dom G) (a_Abs Irrel A a) -> AnnTyping G A a_Star ->
  x `notin` dom G -> RhoCheck Irrel x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  irrelevant (x ~ Tm A ++ G) (dom (x ~ Tm A ++ G)) (open_tm_wrt_tm a (a_Var_f x)).
Proof.
  unfold irrelevant. intros G x A a [Hfv Hgood] HA Hx Hr. split.
  - intros y B Hb. destruct Hb as [Hb|Hb].
    + inversion Hb; subst. inversion Hr; subst. auto.
    + pose proof (Hfv _ _ Hb) as Hy. apply binds_In in Hb. simpl in Hy.
      rewrite erase_open_tm_wrt_tm. pose proof (fv_open_upper_tm (erase_tm a) 0 (erase_tm (a_Var_f x))).
      simpl in H. unfold open_tm_wrt_tm. assert (y <> x) by (intro; subst; fsetdec). fsetdec.
  - unfold AnnGood, Good in *. destruct Hgood as [He Hj]. split.
    + unfold erased_context, erase_context in *. simpl. constructor; auto.
      simpl. constructor. apply erased_erase_tm. eapply Typing_lc1; eauto.
    + intros c1 A0 B1 T1 Hb Hc. simpl in Hb. destruct Hb as [Hb|Hb]; [inversion Hb|].
      assert (Hc' : c1 `in` dom G).
      { apply binds_In in Hb. unfold erase_context in Hb. rewrite dom_map in Hb. auto. }
      destruct (Hj _ _ _ _ Hb Hc') as [C [P1 P2]].
      exists C. split; eapply Par_any; eauto.
Qed.

Theorem progress_gen : forall G a A, AnnTyping G a A -> irrelevant G (dom G) a ->
  CoercedValue a \/ exists a', head_reduction G a a'.
Proof.
  induction 1; intros Hirr; pose proof Hirr as [Hfv Hgood].
  - left. constructor. constructor.
  - exfalso. apply (Hfv x A H0). simpl. fsetdec.
  - left. constructor. constructor. eapply Typing_lc1; eauto. eapply Typing_lc1. eapply (An_Pi L); eauto.
  - destruct rho.
    + left. constructor. constructor. eapply Typing_lc1; eauto. eapply Typing_lc1. eapply (An_Abs L); eauto.
    + pick fresh x for (L \u dom G \u fv_tm_tm_tm a).
      destruct (H1 x ltac:(auto) (irrelevant_ext G x A a Hirr H ltac:(auto) (H2 x ltac:(auto)))) as [CV | [a' Hr]].
      * left. constructor. apply (Value_AbsIrrel (L \u {{x}} \u dom G \u fv_tm_tm_tm a)).
        eapply Typing_lc1; eauto.
        intros y Hy. destruct (y == x); [subst; auto|].
        rewrite (subst_intro_tm_wrt_tm a (a_Var_f y) x); [|fsetdec].
        apply (proj1 Value_subst); auto.
      * right. exists (a_Abs Irrel A (close_tt_tm 0 x a')).
        apply (An_AbsTerm (L \u {{x}} \u dom G \u fv_tm_tm_tm a)); auto.
        intros y Hy. unfold open_tm_wrt_tm at 2. rewrite open_close_tm.
        destruct (y == x); [subst; rewrite subst_id_tm; auto|].
        apply hr_rename; auto; fsetdec.
  - assert (Hb : irrelevant G (dom G) b) by (eapply irr_sub; eauto; destruct rho; simpl; fsetdec).
    destruct (IHAnnTyping1 Hb) as [CV | [b' Hr]].
    + inversion CV; subst.
      * destruct (canonical_Pi _ _ _ _ _ H1 H) as [A' [w E]]. subst.
        right. exists (open_tm_wrt_tm w a). apply An_AppAbs; auto. eapply Typing_lc1; eauto.
      * inversion H; subst.
        destruct (consist_Pi _ _ _ _ _ _ _ H2 H5 H7 (AnnGood_GoodA _ _ Hgood)) as [A' [B' E]]. subst.
        right. eexists. eapply An_Push; eauto.
    + right. exists (a_App b' rho a). apply An_AppLeft; auto. eapply Typing_lc1; eauto.
  - assert (Ha : irrelevant G (dom G) a) by (eapply irr_sub; eauto; simpl; fsetdec).
    destruct (IHAnnTyping1 Ha) as [CV | [a' Hr]].
    + inversion CV; subst.
      * left. apply CC; auto. eapply DefEq_lc_co; eauto.
      * right. eexists. apply An_Combine; auto. eapply DefEq_lc_co; eauto.
    + right. exists (a_Conv a' g). apply An_ConvTerm; auto. eapply DefEq_lc_co; eauto.
  - left. constructor. constructor. eapply PropWff_lc; eauto. eapply Typing_lc1. eapply (An_CPi L); eauto.
  - left. constructor. constructor. eapply PropWff_lc; eauto. eapply Typing_lc1. eapply (An_CAbs L); eauto.
  - assert (Ha : irrelevant G (dom G) a1) by (eapply irr_sub; eauto; simpl; fsetdec).
    destruct (IHAnnTyping Ha) as [CV | [a' Hr]].
    + inversion CV; subst.
      * destruct (canonical_CPi _ _ _ _ H1 H) as [b0 E]. subst.
        right. exists (open_tm_wrt_co b0 g). apply An_CAppCAbs.
        -- eapply PropWff_lc. inversion H; eauto.
        -- eapply Typing_lc1; eauto.
        -- eapply DefEq_lc_co; eauto.
      * inversion H; subst.
        destruct (consist_CPi _ _ _ _ _ _ H2 H5 H7 (AnnGood_GoodA _ _ Hgood)) as [phi' [B' E]]. subst.
        right. eexists. eapply An_CPush; eauto.
    + right. exists (a_CApp a' g). apply An_CAppLeft; auto. eapply DefEq_lc_co; eauto.
  - right. eexists. eapply An_Axiom; eauto.
Qed.

Theorem preservation : forall G a A, AnnTyping G a A -> forall a', head_reduction G a a' -> AnnTyping G a' A.
Proof. intros. eapply preservation_gen; eauto. Qed.

Theorem progress : forall G a A, irrelevant G (dom G) a -> AnnTyping G a A -> CoercedValue a \/ exists a', head_reduction G a a'.
Proof. intros. eapply progress_gen; eauto. Qed.
