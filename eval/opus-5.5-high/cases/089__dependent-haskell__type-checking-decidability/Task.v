From Stdlib Require Import Lia List.
Require Import Language.

(* ---------------- S1 ---------------- *)

(* ===================================================================== *)
(** * Syntax infrastructure *)

Scheme tm_mind := Induction for tm Sort Prop
  with brs_mind := Induction for brs Sort Prop
  with co_mind := Induction for co Sort Prop
  with constraint_mind := Induction for constraint Sort Prop.
Combined Scheme syn_mutind from tm_mind, brs_mind, co_mind, constraint_mind.

(** free coercion variables *)
Fixpoint fv_co_co_tm (a5:tm) : atoms :=
  match a5 with
  | a_Star => {}
  | a_Var_b _ => {}
  | a_Var_f x => {}
  | a_Abs _ A b => fv_co_co_tm A \u fv_co_co_tm b
  | a_UAbs _ b => fv_co_co_tm b
  | a_App a _ b => fv_co_co_tm a \u fv_co_co_tm b
  | a_Fam _ => {}
  | a_Const _ => {}
  | a_Pi _ A B => fv_co_co_tm A \u fv_co_co_tm B
  | a_Conv a g => fv_co_co_tm a \u fv_co_co_co g
  | a_CPi phi B => fv_co_co_constraint phi \u fv_co_co_tm B
  | a_CAbs phi b => fv_co_co_constraint phi \u fv_co_co_tm b
  | a_UCAbs b => fv_co_co_tm b
  | a_CApp a g => fv_co_co_tm a \u fv_co_co_co g
  | a_Bullet => {}
  | a_DataCon _ => {}
  | a_Case a brs5 => fv_co_co_tm a \u fv_co_co_brs brs5
  end
with fv_co_co_brs (b5:brs) : atoms :=
  match b5 with
  | br_None => {}
  | br_One _ a brs5 => fv_co_co_tm a \u fv_co_co_brs brs5
  end
with fv_co_co_co (g5:co) : atoms :=
  match g5 with
  | g_Triv => {}
  | g_Var_b _ => {}
  | g_Var_f c => {{c}}
  | g_Beta a b => fv_co_co_tm a \u fv_co_co_tm b
  | g_Refl a => fv_co_co_tm a
  | g_Refl2 a b g => fv_co_co_tm a \u fv_co_co_tm b \u fv_co_co_co g
  | g_Sym g => fv_co_co_co g
  | g_Trans g1 g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_PiCong _ g1 g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_AbsCong _ g1 g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_AppCong g1 _ g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_PiFst g => fv_co_co_co g
  | g_CPiFst g => fv_co_co_co g
  | g_IsoSnd g => fv_co_co_co g
  | g_PiSnd g1 g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_CPiCong g1 g3 => fv_co_co_co g1 \u fv_co_co_co g3
  | g_CAbsCong g1 g3 g4 => fv_co_co_co g1 \u fv_co_co_co g3 \u fv_co_co_co g4
  | g_CAppCong g g1 g2 => fv_co_co_co g \u fv_co_co_co g1 \u fv_co_co_co g2
  | g_CPiSnd g g1 g2 => fv_co_co_co g \u fv_co_co_co g1 \u fv_co_co_co g2
  | g_Cast g1 g2 => fv_co_co_co g1 \u fv_co_co_co g2
  | g_EqCong g1 A g2 => fv_co_co_co g1 \u fv_co_co_tm A \u fv_co_co_co g2
  | g_IsoConv phi1 phi2 g => fv_co_co_constraint phi1 \u fv_co_co_constraint phi2 \u fv_co_co_co g
  | g_Eta a => fv_co_co_tm a
  | g_Left g g' => fv_co_co_co g \u fv_co_co_co g'
  | g_Right g g' => fv_co_co_co g \u fv_co_co_co g'
  end
with fv_co_co_constraint (phi5:constraint) : atoms :=
  match phi5 with
  | Eq a b A => fv_co_co_tm a \u fv_co_co_tm b \u fv_co_co_tm A
  end.

Definition fva_tm a := fv_tm_tm_tm a \u fv_co_co_tm a.
Definition fva_brs a := fv_tm_tm_brs a \u fv_co_co_brs a.
Definition fva_co a := fv_tm_tm_co a \u fv_co_co_co a.
Definition fva_constraint a := fv_tm_tm_constraint a \u fv_co_co_constraint a.

Fixpoint size_tm (a5:tm) : nat :=
  match a5 with
  | a_Star => 1
  | a_Var_b _ => 1
  | a_Var_f x => 1
  | a_Abs _ A b => 1 + size_tm A + size_tm b
  | a_UAbs _ b => 1 + size_tm b
  | a_App a _ b => 1 + size_tm a + size_tm b
  | a_Fam _ => 1
  | a_Const _ => 1
  | a_Pi _ A B => 1 + size_tm A + size_tm B
  | a_Conv a g => 1 + size_tm a + size_co g
  | a_CPi phi B => 1 + size_constraint phi + size_tm B
  | a_CAbs phi b => 1 + size_constraint phi + size_tm b
  | a_UCAbs b => 1 + size_tm b
  | a_CApp a g => 1 + size_tm a + size_co g
  | a_Bullet => 1
  | a_DataCon _ => 1
  | a_Case a brs5 => 1 + size_tm a + size_brs brs5
  end
with size_brs (b5:brs) : nat :=
  match b5 with
  | br_None => 1
  | br_One _ a brs5 => 1 + size_tm a + size_brs brs5
  end
with size_co (g5:co) : nat :=
  match g5 with
  | g_Triv => 1
  | g_Var_b _ => 1
  | g_Var_f c => 1
  | g_Beta a b => 1 + size_tm a + size_tm b
  | g_Refl a => 1 + size_tm a
  | g_Refl2 a b g => 1 + size_tm a + size_tm b + size_co g
  | g_Sym g => 1 + size_co g
  | g_Trans g1 g2 => 1 + size_co g1 + size_co g2
  | g_PiCong _ g1 g2 => 1 + size_co g1 + size_co g2
  | g_AbsCong _ g1 g2 => 1 + size_co g1 + size_co g2
  | g_AppCong g1 _ g2 => 1 + size_co g1 + size_co g2
  | g_PiFst g => 1 + size_co g
  | g_CPiFst g => 1 + size_co g
  | g_IsoSnd g => 1 + size_co g
  | g_PiSnd g1 g2 => 1 + size_co g1 + size_co g2
  | g_CPiCong g1 g3 => 1 + size_co g1 + size_co g3
  | g_CAbsCong g1 g3 g4 => 1 + size_co g1 + size_co g3 + size_co g4
  | g_CAppCong g g1 g2 => 1 + size_co g + size_co g1 + size_co g2
  | g_CPiSnd g g1 g2 => 1 + size_co g + size_co g1 + size_co g2
  | g_Cast g1 g2 => 1 + size_co g1 + size_co g2
  | g_EqCong g1 A g2 => 1 + size_co g1 + size_tm A + size_co g2
  | g_IsoConv phi1 phi2 g => 1 + size_constraint phi1 + size_constraint phi2 + size_co g
  | g_Eta a => 1 + size_tm a
  | g_Left g g' => 1 + size_co g + size_co g'
  | g_Right g g' => 1 + size_co g + size_co g'
  end
with size_constraint (phi5:constraint) : nat :=
  match phi5 with
  | Eq a b A => 1 + size_tm a + size_tm b + size_tm A
  end.

(** local closure, as a boolean: k = term indices bound, j = coercion indices bound *)
Fixpoint lcb_tm (k j:nat) (a5:tm) : bool :=
  match a5 with
  | a_Star => true
  | a_Var_b n => Nat.ltb n k
  | a_Var_f x => true
  | a_Abs _ A b => lcb_tm k j A && lcb_tm (S k) j b
  | a_UAbs _ b => lcb_tm (S k) j b
  | a_App a _ b => lcb_tm k j a && lcb_tm k j b
  | a_Fam _ => true
  | a_Const _ => true
  | a_Pi _ A B => lcb_tm k j A && lcb_tm (S k) j B
  | a_Conv a g => lcb_tm k j a && lcb_co k j g
  | a_CPi phi B => lcb_constraint k j phi && lcb_tm k (S j) B
  | a_CAbs phi b => lcb_constraint k j phi && lcb_tm k (S j) b
  | a_UCAbs b => lcb_tm k (S j) b
  | a_CApp a g => lcb_tm k j a && lcb_co k j g
  | a_Bullet => true
  | a_DataCon _ => true
  | a_Case a brs5 => lcb_tm k j a && lcb_brs k j brs5
  end
with lcb_brs (k j:nat) (b5:brs) : bool :=
  match b5 with
  | br_None => true
  | br_One _ a brs5 => lcb_tm k j a && lcb_brs k j brs5
  end
with lcb_co (k j:nat) (g5:co) : bool :=
  match g5 with
  | g_Triv => true
  | g_Var_b n => Nat.ltb n j
  | g_Var_f c => true
  | g_Beta a b => lcb_tm k j a && lcb_tm k j b
  | g_Refl a => lcb_tm k j a
  | g_Refl2 a b g => lcb_tm k j a && lcb_tm k j b && lcb_co k j g
  | g_Sym g => lcb_co k j g
  | g_Trans g1 g2 => lcb_co k j g1 && lcb_co k j g2
  | g_PiCong _ g1 g2 => lcb_co k j g1 && lcb_co (S k) j g2
  | g_AbsCong _ g1 g2 => lcb_co k j g1 && lcb_co (S k) j g2
  | g_AppCong g1 _ g2 => lcb_co k j g1 && lcb_co k j g2
  | g_PiFst g => lcb_co k j g
  | g_CPiFst g => lcb_co k j g
  | g_IsoSnd g => lcb_co k j g
  | g_PiSnd g1 g2 => lcb_co k j g1 && lcb_co k j g2
  | g_CPiCong g1 g3 => lcb_co k j g1 && lcb_co k (S j) g3
  | g_CAbsCong g1 g3 g4 => lcb_co k j g1 && lcb_co k (S j) g3 && lcb_co k j g4
  | g_CAppCong g g1 g2 => lcb_co k j g && lcb_co k j g1 && lcb_co k j g2
  | g_CPiSnd g g1 g2 => lcb_co k j g && lcb_co k j g1 && lcb_co k j g2
  | g_Cast g1 g2 => lcb_co k j g1 && lcb_co k j g2
  | g_EqCong g1 A g2 => lcb_co k j g1 && lcb_tm k j A && lcb_co k j g2
  | g_IsoConv phi1 phi2 g => lcb_constraint k j phi1 && lcb_constraint k j phi2 && lcb_co k j g
  | g_Eta a => lcb_tm k j a
  | g_Left g g' => lcb_co k j g && lcb_co k j g'
  | g_Right g g' => lcb_co k j g && lcb_co k j g'
  end
with lcb_constraint (k j:nat) (phi5:constraint) : bool :=
  match phi5 with
  | Eq a b A => lcb_tm k j a && lcb_tm k j b && lcb_tm k j A
  end.

(** closing *)
Fixpoint close_tm_wrt_tm_rec (k:nat) (x:atom) (a5:tm) : tm :=
  match a5 with
  | a_Star => a_Star
  | a_Var_b n => if lt_dec n k then a_Var_b n else a_Var_b (S n)
  | a_Var_f y => if x == y then a_Var_b k else a_Var_f y
  | a_Abs rho A b => a_Abs rho (close_tm_wrt_tm_rec k x A) (close_tm_wrt_tm_rec (S k) x b)
  | a_UAbs rho b => a_UAbs rho (close_tm_wrt_tm_rec (S k) x b)
  | a_App a rho b => a_App (close_tm_wrt_tm_rec k x a) rho (close_tm_wrt_tm_rec k x b)
  | a_Fam F => a_Fam F
  | a_Const T => a_Const T
  | a_Pi rho A B => a_Pi rho (close_tm_wrt_tm_rec k x A) (close_tm_wrt_tm_rec (S k) x B)
  | a_Conv a g => a_Conv (close_tm_wrt_tm_rec k x a) (close_co_wrt_tm_rec k x g)
  | a_CPi phi B => a_CPi (close_constraint_wrt_tm_rec k x phi) (close_tm_wrt_tm_rec k x B)
  | a_CAbs phi b => a_CAbs (close_constraint_wrt_tm_rec k x phi) (close_tm_wrt_tm_rec k x b)
  | a_UCAbs b => a_UCAbs (close_tm_wrt_tm_rec k x b)
  | a_CApp a g => a_CApp (close_tm_wrt_tm_rec k x a) (close_co_wrt_tm_rec k x g)
  | a_Bullet => a_Bullet
  | a_DataCon K => a_DataCon K
  | a_Case a brs5 => a_Case (close_tm_wrt_tm_rec k x a) (close_brs_wrt_tm_rec k x brs5)
  end
with close_brs_wrt_tm_rec (k:nat) (x:atom) (b5:brs) : brs :=
  match b5 with
  | br_None => br_None
  | br_One K a brs5 => br_One K (close_tm_wrt_tm_rec k x a) (close_brs_wrt_tm_rec k x brs5)
  end
with close_co_wrt_tm_rec (k:nat) (x:atom) (g5:co) : co :=
  match g5 with
  | g_Triv => g_Triv
  | g_Var_b n => g_Var_b n
  | g_Var_f c => g_Var_f c
  | g_Beta a b => g_Beta (close_tm_wrt_tm_rec k x a) (close_tm_wrt_tm_rec k x b)
  | g_Refl a => g_Refl (close_tm_wrt_tm_rec k x a)
  | g_Refl2 a b g => g_Refl2 (close_tm_wrt_tm_rec k x a) (close_tm_wrt_tm_rec k x b) (close_co_wrt_tm_rec k x g)
  | g_Sym g => g_Sym (close_co_wrt_tm_rec k x g)
  | g_Trans g1 g2 => g_Trans (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g2)
  | g_PiCong rho g1 g2 => g_PiCong rho (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec (S k) x g2)
  | g_AbsCong rho g1 g2 => g_AbsCong rho (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec (S k) x g2)
  | g_AppCong g1 rho g2 => g_AppCong (close_co_wrt_tm_rec k x g1) rho (close_co_wrt_tm_rec k x g2)
  | g_PiFst g => g_PiFst (close_co_wrt_tm_rec k x g)
  | g_CPiFst g => g_CPiFst (close_co_wrt_tm_rec k x g)
  | g_IsoSnd g => g_IsoSnd (close_co_wrt_tm_rec k x g)
  | g_PiSnd g1 g2 => g_PiSnd (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g2)
  | g_CPiCong g1 g3 => g_CPiCong (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g3)
  | g_CAbsCong g1 g3 g4 => g_CAbsCong (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g3) (close_co_wrt_tm_rec k x g4)
  | g_CAppCong g g1 g2 => g_CAppCong (close_co_wrt_tm_rec k x g) (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g2)
  | g_CPiSnd g g1 g2 => g_CPiSnd (close_co_wrt_tm_rec k x g) (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g2)
  | g_Cast g1 g2 => g_Cast (close_co_wrt_tm_rec k x g1) (close_co_wrt_tm_rec k x g2)
  | g_EqCong g1 A g2 => g_EqCong (close_co_wrt_tm_rec k x g1) (close_tm_wrt_tm_rec k x A) (close_co_wrt_tm_rec k x g2)
  | g_IsoConv phi1 phi2 g => g_IsoConv (close_constraint_wrt_tm_rec k x phi1) (close_constraint_wrt_tm_rec k x phi2) (close_co_wrt_tm_rec k x g)
  | g_Eta a => g_Eta (close_tm_wrt_tm_rec k x a)
  | g_Left g g' => g_Left (close_co_wrt_tm_rec k x g) (close_co_wrt_tm_rec k x g')
  | g_Right g g' => g_Right (close_co_wrt_tm_rec k x g) (close_co_wrt_tm_rec k x g')
  end
with close_constraint_wrt_tm_rec (k:nat) (x:atom) (phi5:constraint) : constraint :=
  match phi5 with
  | Eq a b A => Eq (close_tm_wrt_tm_rec k x a) (close_tm_wrt_tm_rec k x b) (close_tm_wrt_tm_rec k x A)
  end.

Fixpoint close_tm_wrt_co_rec (k:nat) (x:atom) (a5:tm) : tm :=
  match a5 with
  | a_Star => a_Star
  | a_Var_b n => a_Var_b n
  | a_Var_f y => a_Var_f y
  | a_Abs rho A b => a_Abs rho (close_tm_wrt_co_rec k x A) (close_tm_wrt_co_rec k x b)
  | a_UAbs rho b => a_UAbs rho (close_tm_wrt_co_rec k x b)
  | a_App a rho b => a_App (close_tm_wrt_co_rec k x a) rho (close_tm_wrt_co_rec k x b)
  | a_Fam F => a_Fam F
  | a_Const T => a_Const T
  | a_Pi rho A B => a_Pi rho (close_tm_wrt_co_rec k x A) (close_tm_wrt_co_rec k x B)
  | a_Conv a g => a_Conv (close_tm_wrt_co_rec k x a) (close_co_wrt_co_rec k x g)
  | a_CPi phi B => a_CPi (close_constraint_wrt_co_rec k x phi) (close_tm_wrt_co_rec (S k) x B)
  | a_CAbs phi b => a_CAbs (close_constraint_wrt_co_rec k x phi) (close_tm_wrt_co_rec (S k) x b)
  | a_UCAbs b => a_UCAbs (close_tm_wrt_co_rec (S k) x b)
  | a_CApp a g => a_CApp (close_tm_wrt_co_rec k x a) (close_co_wrt_co_rec k x g)
  | a_Bullet => a_Bullet
  | a_DataCon K => a_DataCon K
  | a_Case a brs5 => a_Case (close_tm_wrt_co_rec k x a) (close_brs_wrt_co_rec k x brs5)
  end
with close_brs_wrt_co_rec (k:nat) (x:atom) (b5:brs) : brs :=
  match b5 with
  | br_None => br_None
  | br_One K a brs5 => br_One K (close_tm_wrt_co_rec k x a) (close_brs_wrt_co_rec k x brs5)
  end
with close_co_wrt_co_rec (k:nat) (x:atom) (g5:co) : co :=
  match g5 with
  | g_Triv => g_Triv
  | g_Var_b n => if lt_dec n k then g_Var_b n else g_Var_b (S n)
  | g_Var_f c => if x == c then g_Var_b k else g_Var_f c
  | g_Beta a b => g_Beta (close_tm_wrt_co_rec k x a) (close_tm_wrt_co_rec k x b)
  | g_Refl a => g_Refl (close_tm_wrt_co_rec k x a)
  | g_Refl2 a b g => g_Refl2 (close_tm_wrt_co_rec k x a) (close_tm_wrt_co_rec k x b) (close_co_wrt_co_rec k x g)
  | g_Sym g => g_Sym (close_co_wrt_co_rec k x g)
  | g_Trans g1 g2 => g_Trans (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_PiCong rho g1 g2 => g_PiCong rho (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_AbsCong rho g1 g2 => g_AbsCong rho (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_AppCong g1 rho g2 => g_AppCong (close_co_wrt_co_rec k x g1) rho (close_co_wrt_co_rec k x g2)
  | g_PiFst g => g_PiFst (close_co_wrt_co_rec k x g)
  | g_CPiFst g => g_CPiFst (close_co_wrt_co_rec k x g)
  | g_IsoSnd g => g_IsoSnd (close_co_wrt_co_rec k x g)
  | g_PiSnd g1 g2 => g_PiSnd (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_CPiCong g1 g3 => g_CPiCong (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec (S k) x g3)
  | g_CAbsCong g1 g3 g4 => g_CAbsCong (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec (S k) x g3) (close_co_wrt_co_rec k x g4)
  | g_CAppCong g g1 g2 => g_CAppCong (close_co_wrt_co_rec k x g) (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_CPiSnd g g1 g2 => g_CPiSnd (close_co_wrt_co_rec k x g) (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_Cast g1 g2 => g_Cast (close_co_wrt_co_rec k x g1) (close_co_wrt_co_rec k x g2)
  | g_EqCong g1 A g2 => g_EqCong (close_co_wrt_co_rec k x g1) (close_tm_wrt_co_rec k x A) (close_co_wrt_co_rec k x g2)
  | g_IsoConv phi1 phi2 g => g_IsoConv (close_constraint_wrt_co_rec k x phi1) (close_constraint_wrt_co_rec k x phi2) (close_co_wrt_co_rec k x g)
  | g_Eta a => g_Eta (close_tm_wrt_co_rec k x a)
  | g_Left g g' => g_Left (close_co_wrt_co_rec k x g) (close_co_wrt_co_rec k x g')
  | g_Right g g' => g_Right (close_co_wrt_co_rec k x g) (close_co_wrt_co_rec k x g')
  end
with close_constraint_wrt_co_rec (k:nat) (x:atom) (phi5:constraint) : constraint :=
  match phi5 with
  | Eq a b A => Eq (close_tm_wrt_co_rec k x a) (close_tm_wrt_co_rec k x b) (close_tm_wrt_co_rec k x A)
  end.

(** substitution of a term for a term variable *)
Fixpoint tsub_tm (s:tm) (x:atom) (a5:tm) : tm :=
  match a5 with
  | a_Star => a_Star
  | a_Var_b n => a_Var_b n
  | a_Var_f y => if x == y then s else a_Var_f y
  | a_Abs rho A b => a_Abs rho (tsub_tm s x A) (tsub_tm s x b)
  | a_UAbs rho b => a_UAbs rho (tsub_tm s x b)
  | a_App a rho b => a_App (tsub_tm s x a) rho (tsub_tm s x b)
  | a_Fam F => a_Fam F
  | a_Const T => a_Const T
  | a_Pi rho A B => a_Pi rho (tsub_tm s x A) (tsub_tm s x B)
  | a_Conv a g => a_Conv (tsub_tm s x a) (tsub_co s x g)
  | a_CPi phi B => a_CPi (tsub_constraint s x phi) (tsub_tm s x B)
  | a_CAbs phi b => a_CAbs (tsub_constraint s x phi) (tsub_tm s x b)
  | a_UCAbs b => a_UCAbs (tsub_tm s x b)
  | a_CApp a g => a_CApp (tsub_tm s x a) (tsub_co s x g)
  | a_Bullet => a_Bullet
  | a_DataCon K => a_DataCon K
  | a_Case a brs5 => a_Case (tsub_tm s x a) (tsub_brs s x brs5)
  end
with tsub_brs (s:tm) (x:atom) (b5:brs) : brs :=
  match b5 with
  | br_None => br_None
  | br_One K a brs5 => br_One K (tsub_tm s x a) (tsub_brs s x brs5)
  end
with tsub_co (s:tm) (x:atom) (g5:co) : co :=
  match g5 with
  | g_Triv => g_Triv
  | g_Var_b n => g_Var_b n
  | g_Var_f c => g_Var_f c
  | g_Beta a b => g_Beta (tsub_tm s x a) (tsub_tm s x b)
  | g_Refl a => g_Refl (tsub_tm s x a)
  | g_Refl2 a b g => g_Refl2 (tsub_tm s x a) (tsub_tm s x b) (tsub_co s x g)
  | g_Sym g => g_Sym (tsub_co s x g)
  | g_Trans g1 g2 => g_Trans (tsub_co s x g1) (tsub_co s x g2)
  | g_PiCong rho g1 g2 => g_PiCong rho (tsub_co s x g1) (tsub_co s x g2)
  | g_AbsCong rho g1 g2 => g_AbsCong rho (tsub_co s x g1) (tsub_co s x g2)
  | g_AppCong g1 rho g2 => g_AppCong (tsub_co s x g1) rho (tsub_co s x g2)
  | g_PiFst g => g_PiFst (tsub_co s x g)
  | g_CPiFst g => g_CPiFst (tsub_co s x g)
  | g_IsoSnd g => g_IsoSnd (tsub_co s x g)
  | g_PiSnd g1 g2 => g_PiSnd (tsub_co s x g1) (tsub_co s x g2)
  | g_CPiCong g1 g3 => g_CPiCong (tsub_co s x g1) (tsub_co s x g3)
  | g_CAbsCong g1 g3 g4 => g_CAbsCong (tsub_co s x g1) (tsub_co s x g3) (tsub_co s x g4)
  | g_CAppCong g g1 g2 => g_CAppCong (tsub_co s x g) (tsub_co s x g1) (tsub_co s x g2)
  | g_CPiSnd g g1 g2 => g_CPiSnd (tsub_co s x g) (tsub_co s x g1) (tsub_co s x g2)
  | g_Cast g1 g2 => g_Cast (tsub_co s x g1) (tsub_co s x g2)
  | g_EqCong g1 A g2 => g_EqCong (tsub_co s x g1) (tsub_tm s x A) (tsub_co s x g2)
  | g_IsoConv phi1 phi2 g => g_IsoConv (tsub_constraint s x phi1) (tsub_constraint s x phi2) (tsub_co s x g)
  | g_Eta a => g_Eta (tsub_tm s x a)
  | g_Left g g' => g_Left (tsub_co s x g) (tsub_co s x g')
  | g_Right g g' => g_Right (tsub_co s x g) (tsub_co s x g')
  end
with tsub_constraint (s:tm) (x:atom) (phi5:constraint) : constraint :=
  match phi5 with
  | Eq a b A => Eq (tsub_tm s x a) (tsub_tm s x b) (tsub_tm s x A)
  end.

(** substitution of a coercion for a coercion variable *)
Fixpoint csub_tm (s:co) (x:atom) (a5:tm) : tm :=
  match a5 with
  | a_Star => a_Star
  | a_Var_b n => a_Var_b n
  | a_Var_f y => a_Var_f y
  | a_Abs rho A b => a_Abs rho (csub_tm s x A) (csub_tm s x b)
  | a_UAbs rho b => a_UAbs rho (csub_tm s x b)
  | a_App a rho b => a_App (csub_tm s x a) rho (csub_tm s x b)
  | a_Fam F => a_Fam F
  | a_Const T => a_Const T
  | a_Pi rho A B => a_Pi rho (csub_tm s x A) (csub_tm s x B)
  | a_Conv a g => a_Conv (csub_tm s x a) (csub_co s x g)
  | a_CPi phi B => a_CPi (csub_constraint s x phi) (csub_tm s x B)
  | a_CAbs phi b => a_CAbs (csub_constraint s x phi) (csub_tm s x b)
  | a_UCAbs b => a_UCAbs (csub_tm s x b)
  | a_CApp a g => a_CApp (csub_tm s x a) (csub_co s x g)
  | a_Bullet => a_Bullet
  | a_DataCon K => a_DataCon K
  | a_Case a brs5 => a_Case (csub_tm s x a) (csub_brs s x brs5)
  end
with csub_brs (s:co) (x:atom) (b5:brs) : brs :=
  match b5 with
  | br_None => br_None
  | br_One K a brs5 => br_One K (csub_tm s x a) (csub_brs s x brs5)
  end
with csub_co (s:co) (x:atom) (g5:co) : co :=
  match g5 with
  | g_Triv => g_Triv
  | g_Var_b n => g_Var_b n
  | g_Var_f c => if x == c then s else g_Var_f c
  | g_Beta a b => g_Beta (csub_tm s x a) (csub_tm s x b)
  | g_Refl a => g_Refl (csub_tm s x a)
  | g_Refl2 a b g => g_Refl2 (csub_tm s x a) (csub_tm s x b) (csub_co s x g)
  | g_Sym g => g_Sym (csub_co s x g)
  | g_Trans g1 g2 => g_Trans (csub_co s x g1) (csub_co s x g2)
  | g_PiCong rho g1 g2 => g_PiCong rho (csub_co s x g1) (csub_co s x g2)
  | g_AbsCong rho g1 g2 => g_AbsCong rho (csub_co s x g1) (csub_co s x g2)
  | g_AppCong g1 rho g2 => g_AppCong (csub_co s x g1) rho (csub_co s x g2)
  | g_PiFst g => g_PiFst (csub_co s x g)
  | g_CPiFst g => g_CPiFst (csub_co s x g)
  | g_IsoSnd g => g_IsoSnd (csub_co s x g)
  | g_PiSnd g1 g2 => g_PiSnd (csub_co s x g1) (csub_co s x g2)
  | g_CPiCong g1 g3 => g_CPiCong (csub_co s x g1) (csub_co s x g3)
  | g_CAbsCong g1 g3 g4 => g_CAbsCong (csub_co s x g1) (csub_co s x g3) (csub_co s x g4)
  | g_CAppCong g g1 g2 => g_CAppCong (csub_co s x g) (csub_co s x g1) (csub_co s x g2)
  | g_CPiSnd g g1 g2 => g_CPiSnd (csub_co s x g) (csub_co s x g1) (csub_co s x g2)
  | g_Cast g1 g2 => g_Cast (csub_co s x g1) (csub_co s x g2)
  | g_EqCong g1 A g2 => g_EqCong (csub_co s x g1) (csub_tm s x A) (csub_co s x g2)
  | g_IsoConv phi1 phi2 g => g_IsoConv (csub_constraint s x phi1) (csub_constraint s x phi2) (csub_co s x g)
  | g_Eta a => g_Eta (csub_tm s x a)
  | g_Left g g' => g_Left (csub_co s x g) (csub_co s x g')
  | g_Right g g' => g_Right (csub_co s x g) (csub_co s x g')
  end
with csub_constraint (s:co) (x:atom) (phi5:constraint) : constraint :=
  match phi5 with
  | Eq a b A => Eq (csub_tm s x a) (csub_tm s x b) (csub_tm s x A)
  end.

Definition close_tm_wrt_tm x a := close_tm_wrt_tm_rec 0 x a.
Definition close_tm_wrt_co c a := close_tm_wrt_co_rec 0 c a.
Definition close_co_wrt_tm x g := close_co_wrt_tm_rec 0 x g.
Definition close_co_wrt_co c g := close_co_wrt_co_rec 0 c g.

(* ===================================================================== *)
(** ** Tactics *)

Arguments lt_eq_lt_dec : simpl never.
Arguments lt_dec : simpl never.

Ltac bsimpl :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H
  | |- (_ && _) = true => apply andb_true_intro; split
  | |- Nat.ltb _ _ = true => apply Nat.ltb_lt
  end.

Ltac destr_dec :=
  repeat match goal with
  | |- context [lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?n ?k] |- _ => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
  | |- context [if ?t then _ else _] => destruct t
  | H : context [if ?t then _ else _] |- _ => destruct t
  end.

(* ===================================================================== *)
(** ** Size *)

Lemma size_pos :
  (forall a, 1 <= size_tm a) /\ (forall b, 1 <= size_brs b) /\
  (forall g, 1 <= size_co g) /\ (forall p, 1 <= size_constraint p).
Proof. apply syn_mutind; intros; simpl; lia. Qed.

Lemma size_open_tm :
  (forall a k x, size_tm (open_tm_wrt_tm_rec k (a_Var_f x) a) = size_tm a) /\
  (forall b k x, size_brs (open_brs_wrt_tm_rec k (a_Var_f x) b) = size_brs b) /\
  (forall g k x, size_co (open_co_wrt_tm_rec k (a_Var_f x) g) = size_co g) /\
  (forall p k x, size_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) p) = size_constraint p).
Proof.
  apply syn_mutind; intros; simpl; destr_dec; simpl; auto;
  repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H; clear H end; auto.
Qed.

Lemma size_open_co :
  (forall a k x, size_tm (open_tm_wrt_co_rec k (g_Var_f x) a) = size_tm a) /\
  (forall b k x, size_brs (open_brs_wrt_co_rec k (g_Var_f x) b) = size_brs b) /\
  (forall g k x, size_co (open_co_wrt_co_rec k (g_Var_f x) g) = size_co g) /\
  (forall p k x, size_constraint (open_constraint_wrt_co_rec k (g_Var_f x) p) = size_constraint p).
Proof.
  apply syn_mutind; intros; simpl; destr_dec; simpl; auto;
  repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H; clear H end; auto.
Qed.

Lemma size_open_tm_tm : forall a x, size_tm (open_tm_wrt_tm a (a_Var_f x)) = size_tm a.
Proof. intros; apply size_open_tm. Qed.
Lemma size_open_co_tm : forall g x, size_co (open_co_wrt_tm g (a_Var_f x)) = size_co g.
Proof. intros; apply size_open_tm. Qed.
Lemma size_open_tm_co : forall a x, size_tm (open_tm_wrt_co a (g_Var_f x)) = size_tm a.
Proof. intros; apply size_open_co. Qed.
Lemma size_open_co_co : forall g x, size_co (open_co_wrt_co g (g_Var_f x)) = size_co g.
Proof. intros; apply size_open_co. Qed.

(* ===================================================================== *)
(** ** Local closure *)

Lemma lcb_mono :
  (forall a k j k' j', lcb_tm k j a = true -> k <= k' -> j <= j' -> lcb_tm k' j' a = true) /\
  (forall b k j k' j', lcb_brs k j b = true -> k <= k' -> j <= j' -> lcb_brs k' j' b = true) /\
  (forall g k j k' j', lcb_co k j g = true -> k <= k' -> j <= j' -> lcb_co k' j' g = true) /\
  (forall p k j k' j', lcb_constraint k j p = true -> k <= k' -> j <= j' -> lcb_constraint k' j' p = true).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; try lia; eauto with arith.
Qed.

Lemma open_tm_lcb_id :
  (forall a k j u, lcb_tm k j a = true -> open_tm_wrt_tm_rec k u a = a) /\
  (forall b k j u, lcb_brs k j b = true -> open_brs_wrt_tm_rec k u b = b) /\
  (forall g k j u, lcb_co k j g = true -> open_co_wrt_tm_rec k u g = g) /\
  (forall p k j u, lcb_constraint k j p = true -> open_constraint_wrt_tm_rec k u p = p).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; try lia;
  f_equal; eauto.
Qed.

Lemma open_co_lcb_id :
  (forall a k j u, lcb_tm k j a = true -> open_tm_wrt_co_rec j u a = a) /\
  (forall b k j u, lcb_brs k j b = true -> open_brs_wrt_co_rec j u b = b) /\
  (forall g k j u, lcb_co k j g = true -> open_co_wrt_co_rec j u g = g) /\
  (forall p k j u, lcb_constraint k j p = true -> open_constraint_wrt_co_rec j u p = p).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; try lia;
  f_equal; eauto.
Qed.

Lemma lcb_open_tm_inv :
  (forall a k j u, lcb_tm k j (open_tm_wrt_tm_rec k u a) = true -> lcb_tm (S k) j a = true) /\
  (forall b k j u, lcb_brs k j (open_brs_wrt_tm_rec k u b) = true -> lcb_brs (S k) j b = true) /\
  (forall g k j u, lcb_co k j (open_co_wrt_tm_rec k u g) = true -> lcb_co (S k) j g = true) /\
  (forall p k j u, lcb_constraint k j (open_constraint_wrt_tm_rec k u p) = true -> lcb_constraint (S k) j p = true).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; simpl in *; bsimpl; try lia; eauto.
Qed.

Lemma lcb_open_co_inv :
  (forall a k j u, lcb_tm k j (open_tm_wrt_co_rec j u a) = true -> lcb_tm k (S j) a = true) /\
  (forall b k j u, lcb_brs k j (open_brs_wrt_co_rec j u b) = true -> lcb_brs k (S j) b = true) /\
  (forall g k j u, lcb_co k j (open_co_wrt_co_rec j u g) = true -> lcb_co k (S j) g = true) /\
  (forall p k j u, lcb_constraint k j (open_constraint_wrt_co_rec j u p) = true -> lcb_constraint k (S j) p = true).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; simpl in *; bsimpl; try lia; eauto.
Qed.

Lemma lcb_open_tm :
  (forall a k j u, lcb_tm (S k) j a = true -> lcb_tm k j u = true -> lcb_tm k j (open_tm_wrt_tm_rec k u a) = true) /\
  (forall b k j u, lcb_brs (S k) j b = true -> lcb_tm k j u = true -> lcb_brs k j (open_brs_wrt_tm_rec k u b) = true) /\
  (forall g k j u, lcb_co (S k) j g = true -> lcb_tm k j u = true -> lcb_co k j (open_co_wrt_tm_rec k u g) = true) /\
  (forall p k j u, lcb_constraint (S k) j p = true -> lcb_tm k j u = true -> lcb_constraint k j (open_constraint_wrt_tm_rec k u p) = true).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; simpl in *; bsimpl; try lia; eauto;
  match goal with H : _ |- _ => eapply H; eauto; eapply lcb_mono; eauto; lia end.
Qed.

Lemma lcb_open_co :
  (forall a k j u, lcb_tm k (S j) a = true -> lcb_co k j u = true -> lcb_tm k j (open_tm_wrt_co_rec j u a) = true) /\
  (forall b k j u, lcb_brs k (S j) b = true -> lcb_co k j u = true -> lcb_brs k j (open_brs_wrt_co_rec j u b) = true) /\
  (forall g k j u, lcb_co k (S j) g = true -> lcb_co k j u = true -> lcb_co k j (open_co_wrt_co_rec j u g) = true) /\
  (forall p k j u, lcb_constraint k (S j) p = true -> lcb_co k j u = true -> lcb_constraint k j (open_constraint_wrt_co_rec j u p) = true).
Proof.
  apply syn_mutind; intros; simpl in *; bsimpl; destr_dec; simpl in *; bsimpl; try lia; eauto;
  match goal with H : _ |- _ => eapply H; eauto; eapply lcb_mono; eauto; lia end.
Qed.

(* ---------------- S2a ---------------- *)

(** ** Free variables and opening *)

Ltac inst_k k :=
  repeat match goal with
  | H : forall _ : nat, _ |- _ =>
      let H1 := fresh "IHk" in let H2 := fresh "IHk" in
      pose proof (H k) as H1; pose proof (H (S k)) as H2; clear H
  end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac fv_solve := intros; simpl; destr_dec; simpl; subst; try (split; fsetdec).

Lemma fv_open_tm_upper : forall u,
  (forall a k, fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) [<=] fv_tm_tm_tm u \u fv_tm_tm_tm a /\
               fv_co_co_tm (open_tm_wrt_tm_rec k u a) [<=] fv_co_co_tm u \u fv_co_co_tm a) /\
  (forall b k, fv_tm_tm_brs (open_brs_wrt_tm_rec k u b) [<=] fv_tm_tm_tm u \u fv_tm_tm_brs b /\
               fv_co_co_brs (open_brs_wrt_tm_rec k u b) [<=] fv_co_co_tm u \u fv_co_co_brs b) /\
  (forall g k, fv_tm_tm_co (open_co_wrt_tm_rec k u g) [<=] fv_tm_tm_tm u \u fv_tm_tm_co g /\
               fv_co_co_co (open_co_wrt_tm_rec k u g) [<=] fv_co_co_tm u \u fv_co_co_co g) /\
  (forall p k, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u p) [<=] fv_tm_tm_tm u \u fv_tm_tm_constraint p /\
               fv_co_co_constraint (open_constraint_wrt_tm_rec k u p) [<=] fv_co_co_tm u \u fv_co_co_constraint p).
Proof. intro u; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_open_co_upper : forall u,
  (forall a k, fv_tm_tm_tm (open_tm_wrt_co_rec k u a) [<=] fv_tm_tm_co u \u fv_tm_tm_tm a /\
               fv_co_co_tm (open_tm_wrt_co_rec k u a) [<=] fv_co_co_co u \u fv_co_co_tm a) /\
  (forall b k, fv_tm_tm_brs (open_brs_wrt_co_rec k u b) [<=] fv_tm_tm_co u \u fv_tm_tm_brs b /\
               fv_co_co_brs (open_brs_wrt_co_rec k u b) [<=] fv_co_co_co u \u fv_co_co_brs b) /\
  (forall g k, fv_tm_tm_co (open_co_wrt_co_rec k u g) [<=] fv_tm_tm_co u \u fv_tm_tm_co g /\
               fv_co_co_co (open_co_wrt_co_rec k u g) [<=] fv_co_co_co u \u fv_co_co_co g) /\
  (forall p k, fv_tm_tm_constraint (open_constraint_wrt_co_rec k u p) [<=] fv_tm_tm_co u \u fv_tm_tm_constraint p /\
               fv_co_co_constraint (open_constraint_wrt_co_rec k u p) [<=] fv_co_co_co u \u fv_co_co_constraint p).
Proof. intro u; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_open_tm_lower : forall u,
  (forall a k, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u a) /\
               fv_co_co_tm a [<=] fv_co_co_tm (open_tm_wrt_tm_rec k u a)) /\
  (forall b k, fv_tm_tm_brs b [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k u b) /\
               fv_co_co_brs b [<=] fv_co_co_brs (open_brs_wrt_tm_rec k u b)) /\
  (forall g k, fv_tm_tm_co g [<=] fv_tm_tm_co (open_co_wrt_tm_rec k u g) /\
               fv_co_co_co g [<=] fv_co_co_co (open_co_wrt_tm_rec k u g)) /\
  (forall p k, fv_tm_tm_constraint p [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u p) /\
               fv_co_co_constraint p [<=] fv_co_co_constraint (open_constraint_wrt_tm_rec k u p)).
Proof. intro u; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_open_co_lower : forall u,
  (forall a k, fv_tm_tm_tm a [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k u a) /\
               fv_co_co_tm a [<=] fv_co_co_tm (open_tm_wrt_co_rec k u a)) /\
  (forall b k, fv_tm_tm_brs b [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k u b) /\
               fv_co_co_brs b [<=] fv_co_co_brs (open_brs_wrt_co_rec k u b)) /\
  (forall g k, fv_tm_tm_co g [<=] fv_tm_tm_co (open_co_wrt_co_rec k u g) /\
               fv_co_co_co g [<=] fv_co_co_co (open_co_wrt_co_rec k u g)) /\
  (forall p k, fv_tm_tm_constraint p [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k u p) /\
               fv_co_co_constraint p [<=] fv_co_co_constraint (open_constraint_wrt_co_rec k u p)).
Proof. intro u; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_close_tm : forall x,
  (forall a k, fv_tm_tm_tm (close_tm_wrt_tm_rec k x a) [=] remove x (fv_tm_tm_tm a) /\
               fv_co_co_tm (close_tm_wrt_tm_rec k x a) [=] fv_co_co_tm a) /\
  (forall b k, fv_tm_tm_brs (close_brs_wrt_tm_rec k x b) [=] remove x (fv_tm_tm_brs b) /\
               fv_co_co_brs (close_brs_wrt_tm_rec k x b) [=] fv_co_co_brs b) /\
  (forall g k, fv_tm_tm_co (close_co_wrt_tm_rec k x g) [=] remove x (fv_tm_tm_co g) /\
               fv_co_co_co (close_co_wrt_tm_rec k x g) [=] fv_co_co_co g) /\
  (forall p k, fv_tm_tm_constraint (close_constraint_wrt_tm_rec k x p) [=] remove x (fv_tm_tm_constraint p) /\
               fv_co_co_constraint (close_constraint_wrt_tm_rec k x p) [=] fv_co_co_constraint p).
Proof. intro x; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_close_co : forall x,
  (forall a k, fv_tm_tm_tm (close_tm_wrt_co_rec k x a) [=] fv_tm_tm_tm a /\
               fv_co_co_tm (close_tm_wrt_co_rec k x a) [=] remove x (fv_co_co_tm a)) /\
  (forall b k, fv_tm_tm_brs (close_brs_wrt_co_rec k x b) [=] fv_tm_tm_brs b /\
               fv_co_co_brs (close_brs_wrt_co_rec k x b) [=] remove x (fv_co_co_brs b)) /\
  (forall g k, fv_tm_tm_co (close_co_wrt_co_rec k x g) [=] fv_tm_tm_co g /\
               fv_co_co_co (close_co_wrt_co_rec k x g) [=] remove x (fv_co_co_co g)) /\
  (forall p k, fv_tm_tm_constraint (close_constraint_wrt_co_rec k x p) [=] fv_tm_tm_constraint p /\
               fv_co_co_constraint (close_constraint_wrt_co_rec k x p) [=] remove x (fv_co_co_constraint p)).
Proof. intro x; apply syn_mutind; fv_solve; inst_k k; split; fsetdec. Qed.

Lemma fv_tsub : forall s x,
  (forall a, fv_tm_tm_tm (tsub_tm s x a) [<=] fv_tm_tm_tm s \u remove x (fv_tm_tm_tm a) /\
             fv_co_co_tm (tsub_tm s x a) [<=] fv_co_co_tm s \u fv_co_co_tm a) /\
  (forall b, fv_tm_tm_brs (tsub_brs s x b) [<=] fv_tm_tm_tm s \u remove x (fv_tm_tm_brs b) /\
             fv_co_co_brs (tsub_brs s x b) [<=] fv_co_co_tm s \u fv_co_co_brs b) /\
  (forall g, fv_tm_tm_co (tsub_co s x g) [<=] fv_tm_tm_tm s \u remove x (fv_tm_tm_co g) /\
             fv_co_co_co (tsub_co s x g) [<=] fv_co_co_tm s \u fv_co_co_co g) /\
  (forall p, fv_tm_tm_constraint (tsub_constraint s x p) [<=] fv_tm_tm_tm s \u remove x (fv_tm_tm_constraint p) /\
             fv_co_co_constraint (tsub_constraint s x p) [<=] fv_co_co_tm s \u fv_co_co_constraint p).
Proof.
  intros s x; apply syn_mutind; fv_solve;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; split; fsetdec.
Qed.

Lemma fv_csub : forall s x,
  (forall a, fv_tm_tm_tm (csub_tm s x a) [<=] fv_tm_tm_co s \u fv_tm_tm_tm a /\
             fv_co_co_tm (csub_tm s x a) [<=] fv_co_co_co s \u remove x (fv_co_co_tm a)) /\
  (forall b, fv_tm_tm_brs (csub_brs s x b) [<=] fv_tm_tm_co s \u fv_tm_tm_brs b /\
             fv_co_co_brs (csub_brs s x b) [<=] fv_co_co_co s \u remove x (fv_co_co_brs b)) /\
  (forall g, fv_tm_tm_co (csub_co s x g) [<=] fv_tm_tm_co s \u fv_tm_tm_co g /\
             fv_co_co_co (csub_co s x g) [<=] fv_co_co_co s \u remove x (fv_co_co_co g)) /\
  (forall p, fv_tm_tm_constraint (csub_constraint s x p) [<=] fv_tm_tm_co s \u fv_tm_tm_constraint p /\
             fv_co_co_constraint (csub_constraint s x p) [<=] fv_co_co_co s \u remove x (fv_co_co_constraint p)).
Proof.
  intros s x; apply syn_mutind; fv_solve;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; split; fsetdec.
Qed.


(* ---------------- S3 ---------------- *)

(** ** Close / open *)

Lemma close_open_tm : forall x,
  (forall a k, x `notin` fv_tm_tm_tm a -> close_tm_wrt_tm_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) a) = a) /\
  (forall b k, x `notin` fv_tm_tm_brs b -> close_brs_wrt_tm_rec k x (open_brs_wrt_tm_rec k (a_Var_f x) b) = b) /\
  (forall g k, x `notin` fv_tm_tm_co g -> close_co_wrt_tm_rec k x (open_co_wrt_tm_rec k (a_Var_f x) g) = g) /\
  (forall p k, x `notin` fv_tm_tm_constraint p -> close_constraint_wrt_tm_rec k x (open_constraint_wrt_tm_rec k (a_Var_f x) p) = p).
Proof.
  intro x; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try fsetdec; try lia;
  f_equal; auto.
Qed.

Lemma close_open_co : forall x,
  (forall a k, x `notin` fv_co_co_tm a -> close_tm_wrt_co_rec k x (open_tm_wrt_co_rec k (g_Var_f x) a) = a) /\
  (forall b k, x `notin` fv_co_co_brs b -> close_brs_wrt_co_rec k x (open_brs_wrt_co_rec k (g_Var_f x) b) = b) /\
  (forall g k, x `notin` fv_co_co_co g -> close_co_wrt_co_rec k x (open_co_wrt_co_rec k (g_Var_f x) g) = g) /\
  (forall p k, x `notin` fv_co_co_constraint p -> close_constraint_wrt_co_rec k x (open_constraint_wrt_co_rec k (g_Var_f x) p) = p).
Proof.
  intro x; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try fsetdec; try lia;
  f_equal; auto.
Qed.

Lemma open_close_tm : forall x u,
  (forall a k, open_tm_wrt_tm_rec k u (close_tm_wrt_tm_rec k x a) = tsub_tm u x a) /\
  (forall b k, open_brs_wrt_tm_rec k u (close_brs_wrt_tm_rec k x b) = tsub_brs u x b) /\
  (forall g k, open_co_wrt_tm_rec k u (close_co_wrt_tm_rec k x g) = tsub_co u x g) /\
  (forall p k, open_constraint_wrt_tm_rec k u (close_constraint_wrt_tm_rec k x p) = tsub_constraint u x p).
Proof.
  intros x u; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia;
  f_equal; auto.
Qed.

Lemma open_close_co : forall x u,
  (forall a k, open_tm_wrt_co_rec k u (close_tm_wrt_co_rec k x a) = csub_tm u x a) /\
  (forall b k, open_brs_wrt_co_rec k u (close_brs_wrt_co_rec k x b) = csub_brs u x b) /\
  (forall g k, open_co_wrt_co_rec k u (close_co_wrt_co_rec k x g) = csub_co u x g) /\
  (forall p k, open_constraint_wrt_co_rec k u (close_constraint_wrt_co_rec k x p) = csub_constraint u x p).
Proof.
  intros x u; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia;
  f_equal; auto.
Qed.

(** ** Substitution *)

Lemma tsub_fresh : forall s x,
  (forall a, x `notin` fv_tm_tm_tm a -> tsub_tm s x a = a) /\
  (forall b, x `notin` fv_tm_tm_brs b -> tsub_brs s x b = b) /\
  (forall g, x `notin` fv_tm_tm_co g -> tsub_co s x g = g) /\
  (forall p, x `notin` fv_tm_tm_constraint p -> tsub_constraint s x p = p).
Proof.
  intros s x; apply syn_mutind; intros; simpl in *; destr_dec; subst; try fsetdec;
  f_equal; auto.
Qed.

Lemma csub_fresh : forall s x,
  (forall a, x `notin` fv_co_co_tm a -> csub_tm s x a = a) /\
  (forall b, x `notin` fv_co_co_brs b -> csub_brs s x b = b) /\
  (forall g, x `notin` fv_co_co_co g -> csub_co s x g = g) /\
  (forall p, x `notin` fv_co_co_constraint p -> csub_constraint s x p = p).
Proof.
  intros s x; apply syn_mutind; intros; simpl in *; destr_dec; subst; try fsetdec;
  f_equal; auto.
Qed.

Lemma tsub_open_tm : forall s x, lcb_tm 0 0 s = true ->
  (forall a k u, tsub_tm s x (open_tm_wrt_tm_rec k u a) = open_tm_wrt_tm_rec k (tsub_tm s x u) (tsub_tm s x a)) /\
  (forall b k u, tsub_brs s x (open_brs_wrt_tm_rec k u b) = open_brs_wrt_tm_rec k (tsub_tm s x u) (tsub_brs s x b)) /\
  (forall g k u, tsub_co s x (open_co_wrt_tm_rec k u g) = open_co_wrt_tm_rec k (tsub_tm s x u) (tsub_co s x g)) /\
  (forall p k u, tsub_constraint s x (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (tsub_tm s x u) (tsub_constraint s x p)).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia; try (f_equal; auto; fail).
  symmetry. eapply (proj1 open_tm_lcb_id). eapply (proj1 lcb_mono); eauto; lia.
Qed.

Lemma tsub_open_co : forall s x, lcb_tm 0 0 s = true ->
  (forall a k u, tsub_tm s x (open_tm_wrt_co_rec k u a) = open_tm_wrt_co_rec k (tsub_co s x u) (tsub_tm s x a)) /\
  (forall b k u, tsub_brs s x (open_brs_wrt_co_rec k u b) = open_brs_wrt_co_rec k (tsub_co s x u) (tsub_brs s x b)) /\
  (forall g k u, tsub_co s x (open_co_wrt_co_rec k u g) = open_co_wrt_co_rec k (tsub_co s x u) (tsub_co s x g)) /\
  (forall p k u, tsub_constraint s x (open_constraint_wrt_co_rec k u p) = open_constraint_wrt_co_rec k (tsub_co s x u) (tsub_constraint s x p)).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia; try (f_equal; auto; fail).
  symmetry. eapply (proj1 open_co_lcb_id). eapply (proj1 lcb_mono); eauto; lia.
Qed.

Lemma csub_open_tm : forall s x, lcb_co 0 0 s = true ->
  (forall a k u, csub_tm s x (open_tm_wrt_tm_rec k u a) = open_tm_wrt_tm_rec k (csub_tm s x u) (csub_tm s x a)) /\
  (forall b k u, csub_brs s x (open_brs_wrt_tm_rec k u b) = open_brs_wrt_tm_rec k (csub_tm s x u) (csub_brs s x b)) /\
  (forall g k u, csub_co s x (open_co_wrt_tm_rec k u g) = open_co_wrt_tm_rec k (csub_tm s x u) (csub_co s x g)) /\
  (forall p k u, csub_constraint s x (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (csub_tm s x u) (csub_constraint s x p)).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia; try (f_equal; auto; fail).
  symmetry. eapply (proj1 (proj2 (proj2 open_tm_lcb_id))). eapply (proj1 (proj2 (proj2 lcb_mono))); eauto; lia.
Qed.

Lemma csub_open_co : forall s x, lcb_co 0 0 s = true ->
  (forall a k u, csub_tm s x (open_tm_wrt_co_rec k u a) = open_tm_wrt_co_rec k (csub_co s x u) (csub_tm s x a)) /\
  (forall b k u, csub_brs s x (open_brs_wrt_co_rec k u b) = open_brs_wrt_co_rec k (csub_co s x u) (csub_brs s x b)) /\
  (forall g k u, csub_co s x (open_co_wrt_co_rec k u g) = open_co_wrt_co_rec k (csub_co s x u) (csub_co s x g)) /\
  (forall p k u, csub_constraint s x (open_constraint_wrt_co_rec k u p) = open_constraint_wrt_co_rec k (csub_co s x u) (csub_constraint s x p)).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try (f_equal; lia); try lia; try (f_equal; auto; fail).
  symmetry. eapply (proj1 (proj2 (proj2 open_co_lcb_id))). eapply (proj1 (proj2 (proj2 lcb_mono))); eauto; lia.
Qed.

Lemma tsub_intro : forall s x,
  (forall a k, x `notin` fv_tm_tm_tm a -> tsub_tm s x (open_tm_wrt_tm_rec k (a_Var_f x) a) = open_tm_wrt_tm_rec k s a) /\
  (forall b k, x `notin` fv_tm_tm_brs b -> tsub_brs s x (open_brs_wrt_tm_rec k (a_Var_f x) b) = open_brs_wrt_tm_rec k s b) /\
  (forall g k, x `notin` fv_tm_tm_co g -> tsub_co s x (open_co_wrt_tm_rec k (a_Var_f x) g) = open_co_wrt_tm_rec k s g) /\
  (forall p k, x `notin` fv_tm_tm_constraint p -> tsub_constraint s x (open_constraint_wrt_tm_rec k (a_Var_f x) p) = open_constraint_wrt_tm_rec k s p).
Proof.
  intros s x; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try fsetdec; try lia; f_equal; auto.
Qed.

Lemma csub_intro : forall s x,
  (forall a k, x `notin` fv_co_co_tm a -> csub_tm s x (open_tm_wrt_co_rec k (g_Var_f x) a) = open_tm_wrt_co_rec k s a) /\
  (forall b k, x `notin` fv_co_co_brs b -> csub_brs s x (open_brs_wrt_co_rec k (g_Var_f x) b) = open_brs_wrt_co_rec k s b) /\
  (forall g k, x `notin` fv_co_co_co g -> csub_co s x (open_co_wrt_co_rec k (g_Var_f x) g) = open_co_wrt_co_rec k s g) /\
  (forall p k, x `notin` fv_co_co_constraint p -> csub_constraint s x (open_constraint_wrt_co_rec k (g_Var_f x) p) = open_constraint_wrt_co_rec k s p).
Proof.
  intros s x; apply syn_mutind; intros; simpl in *; destr_dec; simpl; destr_dec; subst;
    try fsetdec; try lia; f_equal; auto.
Qed.

Lemma lcb_tsub : forall s x, lcb_tm 0 0 s = true ->
  (forall a k j, lcb_tm k j a = true -> lcb_tm k j (tsub_tm s x a) = true) /\
  (forall b k j, lcb_brs k j b = true -> lcb_brs k j (tsub_brs s x b) = true) /\
  (forall g k j, lcb_co k j g = true -> lcb_co k j (tsub_co s x g) = true) /\
  (forall p k j, lcb_constraint k j p = true -> lcb_constraint k j (tsub_constraint s x p) = true).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; bsimpl; auto.
  eapply (proj1 lcb_mono); eauto; lia.
Qed.

Lemma lcb_csub : forall s x, lcb_co 0 0 s = true ->
  (forall a k j, lcb_tm k j a = true -> lcb_tm k j (csub_tm s x a) = true) /\
  (forall b k j, lcb_brs k j b = true -> lcb_brs k j (csub_brs s x b) = true) /\
  (forall g k j, lcb_co k j g = true -> lcb_co k j (csub_co s x g) = true) /\
  (forall p k j, lcb_constraint k j p = true -> lcb_constraint k j (csub_constraint s x p) = true).
Proof.
  intros s x Hs; apply syn_mutind; intros; simpl in *; destr_dec; simpl; bsimpl; auto.
  eapply (proj1 (proj2 (proj2 lcb_mono))); eauto; lia.
Qed.

(* ---------------- S4 ---------------- *)

(** ** Decidable equality *)

Lemma relflag_eq_dec : forall (a b : relflag), {a = b} + {a <> b}.
Proof. decide equality. Defined.

Lemma tm_eq_dec : forall (a b : tm), {a = b} + {a <> b}
with brs_eq_dec : forall (a b : brs), {a = b} + {a <> b}
with co_eq_dec : forall (a b : co), {a = b} + {a <> b}
with constraint_eq_dec : forall (a b : constraint), {a = b} + {a <> b}.
Proof.
  all: decide equality.
  all: try apply eq_dec; try apply PeanoNat.Nat.eq_dec; try apply relflag_eq_dec.
Defined.

(** ** lc_tm <-> lcb *)

Scheme lc_tm_mind := Induction for lc_tm Sort Prop
  with lc_brs_mind := Induction for lc_brs Sort Prop
  with lc_co_mind := Induction for lc_co Sort Prop
  with lc_constraint_mind := Induction for lc_constraint Sort Prop.
Combined Scheme lc_mutind from lc_tm_mind, lc_brs_mind, lc_co_mind, lc_constraint_mind.

Definition some_atom : atom := proj1_sig (atom_fresh empty).

Lemma lc_lcb :
  (forall a, lc_tm a -> lcb_tm 0 0 a = true) /\
  (forall b, lc_brs b -> lcb_brs 0 0 b = true) /\
  (forall g, lc_co g -> lcb_co 0 0 g = true) /\
  (forall p, lc_constraint p -> lcb_constraint 0 0 p = true).
Proof.
  apply lc_mutind; intros; simpl; bsimpl; auto;
  try (eapply (proj1 lcb_open_tm_inv); eauto; fail);
  try (eapply (proj1 lcb_open_co_inv); eauto; fail);
  try (eapply (proj1 (proj2 (proj2 lcb_open_tm_inv))); eauto; fail);
  try (eapply (proj1 (proj2 (proj2 lcb_open_co_inv))); eauto; fail).
  Unshelve. all: exact some_atom.
Qed.

Lemma lcb_lc_aux : forall n,
  (forall a, size_tm a <= n -> lcb_tm 0 0 a = true -> lc_tm a) /\
  (forall b, size_brs b <= n -> lcb_brs 0 0 b = true -> lc_brs b) /\
  (forall g, size_co g <= n -> lcb_co 0 0 g = true -> lc_co g) /\
  (forall p, size_constraint p <= n -> lcb_constraint 0 0 p = true -> lc_constraint p).
Proof.
  induction n.
  - pose proof size_pos as (P1 & P2 & P3 & P4).
    repeat split; intros x Hs; [specialize (P1 x)|specialize (P2 x)|specialize (P3 x)|specialize (P4 x)]; lia.
  - destruct IHn as (IHa & IHb & IHg & IHp).
    pose proof size_pos as (P1 & P2 & P3 & P4).
    repeat split; intros []; simpl; intros Hs Hl; bsimpl; try lia;
      constructor; intros;
      try solve [ match goal with
      | |- lc_tm (open_tm_wrt_tm _ _) => apply IHa;
          [rewrite size_open_tm_tm; lia | apply (proj1 lcb_open_tm); simpl; auto]
      | |- lc_tm (open_tm_wrt_co _ _) => apply IHa;
          [rewrite size_open_tm_co; lia | apply (proj1 lcb_open_co); simpl; auto]
      | |- lc_co (open_co_wrt_tm _ _) => apply IHg;
          [rewrite size_open_co_tm; lia | apply (proj1 (proj2 (proj2 lcb_open_tm))); simpl; auto]
      | |- lc_co (open_co_wrt_co _ _) => apply IHg;
          [rewrite size_open_co_co; lia | apply (proj1 (proj2 (proj2 lcb_open_co))); simpl; auto]
      | |- lc_tm _ => apply IHa; [lia | auto]
      | |- lc_brs _ => apply IHb; [lia | auto]
      | |- lc_co _ => apply IHg; [lia | auto]
      | |- lc_constraint _ => apply IHp; [lia | auto]
      end ].
Qed.

Lemma lc_tm_iff : forall a, lc_tm a <-> lcb_tm 0 0 a = true.
Proof. split. apply lc_lcb. apply (proj1 (lcb_lc_aux (size_tm a))); auto. Qed.
Lemma lc_co_iff : forall g, lc_co g <-> lcb_co 0 0 g = true.
Proof. split. apply lc_lcb. apply (proj1 (proj2 (proj2 (lcb_lc_aux (size_co g))))); auto. Qed.
Lemma lc_constraint_iff : forall g, lc_constraint g <-> lcb_constraint 0 0 g = true.
Proof. split. apply lc_lcb. apply (proj2 (proj2 (proj2 (lcb_lc_aux (size_constraint g))))); auto. Qed.

Lemma lc_tm_dec : forall a, {lc_tm a} + {~ lc_tm a}.
Proof.
  intro a. destruct (lcb_tm 0 0 a) eqn:E.
  left; apply lc_tm_iff; auto. right; rewrite lc_tm_iff; congruence.
Defined.
Lemma lc_co_dec : forall a, {lc_co a} + {~ lc_co a}.
Proof.
  intro a. destruct (lcb_co 0 0 a) eqn:E.
  left; apply lc_co_iff; auto. right; rewrite lc_co_iff; congruence.
Defined.
Lemma lc_constraint_dec : forall a, {lc_constraint a} + {~ lc_constraint a}.
Proof.
  intro a. destruct (lcb_constraint 0 0 a) eqn:E.
  left; apply lc_constraint_iff; auto. right; rewrite lc_constraint_iff; congruence.
Defined.

(** ** Erasure *)

Lemma erase_open_tm : forall u,
  (forall a k, erase_tm (open_tm_wrt_tm_rec k u a) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm a)) /\
  (forall b k, erase_brs (open_brs_wrt_tm_rec k u b) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs b)) /\
  (forall g : co, True) /\
  (forall p k, erase_constraint (open_constraint_wrt_tm_rec k u p) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint p)).
Proof.
  intro u; apply syn_mutind; intros; auto; try destruct rho; simpl; destr_dec; simpl; auto;
  f_equal; auto.
Qed.

Lemma erase_open_co : forall u,
  (forall a k, erase_tm (open_tm_wrt_co_rec k u a) = erase_tm a) /\
  (forall b k, erase_brs (open_brs_wrt_co_rec k u b) = erase_brs b) /\
  (forall g : co, True) /\
  (forall p k, erase_constraint (open_constraint_wrt_co_rec k u p) = erase_constraint p).
Proof.
  intro u; apply syn_mutind; intros; auto; try destruct rho; simpl; destr_dec; simpl; auto;
  f_equal; auto.
Qed.

Lemma erase_tsub : forall s x,
  (forall a, erase_tm (tsub_tm s x a) = tsub_tm (erase_tm s) x (erase_tm a)) /\
  (forall b, erase_brs (tsub_brs s x b) = tsub_brs (erase_tm s) x (erase_brs b)) /\
  (forall g : co, True) /\
  (forall p, erase_constraint (tsub_constraint s x p) = tsub_constraint (erase_tm s) x (erase_constraint p)).
Proof.
  intros s x; apply syn_mutind; intros; auto; try destruct rho; simpl; destr_dec; simpl; auto;
  f_equal; auto.
Qed.

Lemma erase_csub : forall s x,
  (forall a, erase_tm (csub_tm s x a) = erase_tm a) /\
  (forall b, erase_brs (csub_brs s x b) = erase_brs b) /\
  (forall g : co, True) /\
  (forall p, erase_constraint (csub_constraint s x p) = erase_constraint p).
Proof.
  intros s x; apply syn_mutind; intros; auto; try destruct rho; simpl; destr_dec; simpl; auto;
  f_equal; auto.
Qed.

Lemma fv_erase :
  (forall a, fv_tm_tm_tm (erase_tm a) [<=] fv_tm_tm_tm a) /\
  (forall b, fv_tm_tm_brs (erase_brs b) [<=] fv_tm_tm_brs b) /\
  (forall g : co, True) /\
  (forall p, fv_tm_tm_constraint (erase_constraint p) [<=] fv_tm_tm_constraint p).
Proof.
  apply syn_mutind; intros; auto; try destruct rho; simpl; fsetdec.
Qed.

Lemma lcb_erase :
  (forall a k j, lcb_tm k j a = true -> lcb_tm k j (erase_tm a) = true) /\
  (forall b k j, lcb_brs k j b = true -> lcb_brs k j (erase_brs b) = true) /\
  (forall g : co, True) /\
  (forall p k j, lcb_constraint k j p = true -> lcb_constraint k j (erase_constraint p) = true).
Proof.
  apply syn_mutind; intros; auto; try destruct rho; simpl in *; bsimpl; auto.
Qed.

(** ** Convenient specializations *)

Lemma close_open_tm_tm : forall x a, x `notin` fv_tm_tm_tm a ->
  close_tm_wrt_tm x (open_tm_wrt_tm a (a_Var_f x)) = a.
Proof. intros; apply close_open_tm; auto. Qed.
Lemma close_open_co_tm : forall x a, x `notin` fv_tm_tm_co a ->
  close_co_wrt_tm x (open_co_wrt_tm a (a_Var_f x)) = a.
Proof. intros; apply close_open_tm; auto. Qed.
Lemma close_open_tm_co : forall x a, x `notin` fv_co_co_tm a ->
  close_tm_wrt_co x (open_tm_wrt_co a (g_Var_f x)) = a.
Proof. intros; apply close_open_co; auto. Qed.
Lemma close_open_co_co : forall x a, x `notin` fv_co_co_co a ->
  close_co_wrt_co x (open_co_wrt_co a (g_Var_f x)) = a.
Proof. intros; apply close_open_co; auto. Qed.

Lemma tsub_id :
  forall x, (forall a, tsub_tm (a_Var_f x) x a = a) /\ (forall b, tsub_brs (a_Var_f x) x b = b) /\
  (forall g, tsub_co (a_Var_f x) x g = g) /\ (forall p, tsub_constraint (a_Var_f x) x p = p).
Proof. intro x; apply syn_mutind; intros; simpl; destr_dec; subst; f_equal; auto. Qed.
Lemma csub_id :
  forall x, (forall a, csub_tm (g_Var_f x) x a = a) /\ (forall b, csub_brs (g_Var_f x) x b = b) /\
  (forall g, csub_co (g_Var_f x) x g = g) /\ (forall p, csub_constraint (g_Var_f x) x p = p).
Proof. intro x; apply syn_mutind; intros; simpl; destr_dec; subst; f_equal; auto. Qed.

Lemma open_close_tm_tm : forall x a u,
  open_tm_wrt_tm (close_tm_wrt_tm x a) u = tsub_tm u x a.
Proof. intros; apply open_close_tm. Qed.
Lemma open_close_co_tm : forall x a u,
  open_co_wrt_tm (close_co_wrt_tm x a) u = tsub_co u x a.
Proof. intros; apply open_close_tm. Qed.
Lemma open_close_tm_co : forall x a u,
  open_tm_wrt_co (close_tm_wrt_co x a) u = csub_tm u x a.
Proof. intros; apply open_close_co. Qed.
Lemma open_close_co_co : forall x a u,
  open_co_wrt_co (close_co_wrt_co x a) u = csub_co u x a.
Proof. intros; apply open_close_co. Qed.

Lemma open_close_tm_tm_var : forall x a,
  open_tm_wrt_tm (close_tm_wrt_tm x a) (a_Var_f x) = a.
Proof. intros; rewrite open_close_tm_tm; apply tsub_id. Qed.
Lemma open_close_co_tm_var : forall x a,
  open_co_wrt_tm (close_co_wrt_tm x a) (a_Var_f x) = a.
Proof. intros; rewrite open_close_co_tm; apply tsub_id. Qed.
Lemma open_close_tm_co_var : forall x a,
  open_tm_wrt_co (close_tm_wrt_co x a) (g_Var_f x) = a.
Proof. intros; rewrite open_close_tm_co; apply csub_id. Qed.
Lemma open_close_co_co_var : forall x a,
  open_co_wrt_co (close_co_wrt_co x a) (g_Var_f x) = a.
Proof. intros; rewrite open_close_co_co; apply csub_id. Qed.

(** open injectivity *)
Lemma open_tm_tm_inj : forall x a b, x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm b ->
  open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x) -> a = b.
Proof.
  intros. rewrite <- (close_open_tm_tm x a), <- (close_open_tm_tm x b); auto. congruence.
Qed.
Lemma open_tm_co_inj : forall x a b, x `notin` fv_co_co_tm a -> x `notin` fv_co_co_tm b ->
  open_tm_wrt_co a (g_Var_f x) = open_tm_wrt_co b (g_Var_f x) -> a = b.
Proof.
  intros. rewrite <- (close_open_tm_co x a), <- (close_open_tm_co x b); auto. congruence.
Qed.

(* ---------------- J1 ---------------- *)

(** * Judgment infrastructure *)

Scheme ann_pw_mind := Induction for AnnPropWff Sort Prop
with ann_tpg_mind := Induction for AnnTyping Sort Prop
with ann_iso_mind := Induction for AnnIso Sort Prop
with ann_deq_mind := Induction for AnnDefEq Sort Prop
with ann_ctx_mind := Induction for AnnCtx Sort Prop.
Combined Scheme ann_mutind from ann_pw_mind, ann_tpg_mind, ann_iso_mind, ann_deq_mind, ann_ctx_mind.

(** fva corollaries *)
Lemma fva_open_tm_tm_lower : forall a u, fva_tm a [<=] fva_tm (open_tm_wrt_tm a u).
Proof. intros. pose proof (proj1 (fv_open_tm_lower u) a 0). unfold fva_tm, open_tm_wrt_tm. fsetdec. Qed.
Lemma fva_open_tm_co_lower : forall a u, fva_tm a [<=] fva_tm (open_tm_wrt_co a u).
Proof. intros. pose proof (proj1 (fv_open_co_lower u) a 0). unfold fva_tm, open_tm_wrt_co. fsetdec. Qed.
Lemma fva_open_co_tm_lower : forall a u, fva_co a [<=] fva_co (open_co_wrt_tm a u).
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_open_tm_lower u))) a 0). unfold fva_co, open_co_wrt_tm. fsetdec. Qed.
Lemma fva_open_co_co_lower : forall a u, fva_co a [<=] fva_co (open_co_wrt_co a u).
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_open_co_lower u))) a 0). unfold fva_co, open_co_wrt_co. fsetdec. Qed.
Lemma fva_open_tm_tm_upper : forall a u, fva_tm (open_tm_wrt_tm a u) [<=] fva_tm u \u fva_tm a.
Proof. intros. pose proof (proj1 (fv_open_tm_upper u) a 0). unfold fva_tm, open_tm_wrt_tm. fsetdec. Qed.
Lemma fva_open_tm_co_upper : forall a u, fva_tm (open_tm_wrt_co a u) [<=] fva_co u \u fva_tm a.
Proof. intros. pose proof (proj1 (fv_open_co_upper u) a 0). unfold fva_tm, fva_co, open_tm_wrt_co. fsetdec. Qed.
Lemma fva_open_co_tm_upper : forall a u, fva_co (open_co_wrt_tm a u) [<=] fva_tm u \u fva_co a.
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_open_tm_upper u))) a 0). unfold fva_co, fva_tm, open_co_wrt_tm. fsetdec. Qed.
Lemma fva_open_co_co_upper : forall a u, fva_co (open_co_wrt_co a u) [<=] fva_co u \u fva_co a.
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_open_co_upper u))) a 0). unfold fva_co, open_co_wrt_co. fsetdec. Qed.

(** fresh-atom tactics *)
Ltac gather_all :=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : tm => fva_tm x) in
  let D := gather_atoms_with (fun x : co => fva_co x) in
  let E := gather_atoms_with (fun x : context => dom x) in
  let F := gather_atoms_with (fun x : constraint => fva_constraint x) in
  constr:(A \u B \u C \u D \u E \u F).

Ltac notin_from H := clear - H; first [solve [destruct_notin; auto] | fsetdec].

Ltac spec_at x Fr :=
  repeat match goal with
  | H : forall y, y `notin` ?L -> _ |- _ =>
      let Hn := fresh "Hn" in
      assert (Hn : x `notin` L) by (notin_from Fr);
      specialize (H x Hn); clear Hn
  end.

Ltac spec_fresh x :=
  let L := gather_all in
  let Fr := fresh "Fr" in destruct (atom_fresh L) as [x Fr]; spec_at x Fr.

(** ** context regularity *)

Lemma ann_ctx_reg :
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G D g p q, AnnIso G D g p q -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G) /\
  (forall G, AnnCtx G -> True).
Proof. apply ann_mutind; intros; auto. Qed.

Lemma AnnTyping_ctx : forall G a A, AnnTyping G a A -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnPropWff_ctx : forall G phi, AnnPropWff G phi -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnIso_ctx : forall G D g p q, AnnIso G D g p q -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnDefEq_ctx : forall G D g a b, AnnDefEq G D g a b -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.

Lemma AnnCtx_uniq : forall G, AnnCtx G -> uniq G.
Proof. induction 1; auto. Qed.

#[export] Hint Resolve AnnTyping_ctx AnnPropWff_ctx AnnIso_ctx AnnDefEq_ctx AnnCtx_uniq : core.

(** ** local closure of judgments *)

Definition lcb_sort (s : sort) : bool :=
  match s with Tm A => lcb_tm 0 0 A | Co phi => lcb_constraint 0 0 phi end.

Definition fva_sort (s : sort) : atoms :=
  match s with Tm A => fva_tm A | Co phi => fva_constraint phi end.

Lemma binds_cons_inv : forall x y (s t : sort) G,
  binds x s (y ~ t ++ G) -> (x = y /\ s = t) \/ binds x s G.
Proof.
  intros. destruct H. inversion H; auto. auto.
Qed.

Lemma toplevel_inv : forall F a A, binds F (Ax a A) an_toplevel -> F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  intros. unfold an_toplevel in H. destruct H as [H|H]; inversion H; auto.
Qed.

Lemma toplevel_er_inv : forall F a A, binds F (Ax a A) toplevel ->
  F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros. unfold toplevel, erase_sig, an_toplevel in H. destruct H as [H|H]; inversion H; auto.
Qed.

Ltac lc_bind :=
  match goal with
  | H : lcb_tm 0 0 (open_tm_wrt_tm ?b _) = true |- lcb_tm 1 0 ?b = true =>
      apply (proj1 lcb_open_tm_inv) in H; exact H
  | H : lcb_tm 0 0 (open_tm_wrt_co ?b _) = true |- lcb_tm 0 1 ?b = true =>
      apply (proj1 lcb_open_co_inv) in H; exact H
  | H : lcb_co 0 0 (open_co_wrt_tm ?b _) = true |- lcb_co 1 0 ?b = true =>
      apply (proj1 (proj2 (proj2 lcb_open_tm_inv))) in H; exact H
  | H : lcb_co 0 0 (open_co_wrt_co ?b _) = true |- lcb_co 0 1 ?b = true =>
      apply (proj1 (proj2 (proj2 lcb_open_co_inv))) in H; exact H
  end.

Ltac lc_open :=
  match goal with
  | |- lcb_tm 0 0 (open_tm_wrt_tm _ _) = true => apply (proj1 lcb_open_tm); auto
  | |- lcb_tm 0 0 (open_tm_wrt_co _ _) = true => apply (proj1 lcb_open_co); auto
  | |- lcb_co 0 0 (open_co_wrt_tm _ _) = true => apply (proj1 (proj2 (proj2 lcb_open_tm))); auto
  | |- lcb_co 0 0 (open_co_wrt_co _ _) = true => apply (proj1 (proj2 (proj2 lcb_open_co))); auto
  end.

Lemma ann_lc :
  (forall G phi, AnnPropWff G phi -> lcb_constraint 0 0 phi = true) /\
  (forall G a A, AnnTyping G a A -> lcb_tm 0 0 a = true /\ lcb_tm 0 0 A = true) /\
  (forall G D g p q, AnnIso G D g p q ->
     lcb_co 0 0 g = true /\ lcb_constraint 0 0 p = true /\ lcb_constraint 0 0 q = true) /\
  (forall G D g a b, AnnDefEq G D g a b ->
     lcb_co 0 0 g = true /\ lcb_tm 0 0 a = true /\ lcb_tm 0 0 b = true) /\
  (forall G, AnnCtx G -> forall x s, binds x s G -> lcb_sort s = true).
Proof.
  apply ann_mutind; intros; try spec_fresh x; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; bsimpl; auto; try lc_bind; try lc_open.
  all: try match goal with H : binds _ _ _, H' : forall _ _, binds _ _ _ -> _ |- _ =>
           apply H' in H; simpl in H; bsimpl; auto end.
  all: try match goal with H : binds _ _ an_toplevel |- _ =>
           apply toplevel_inv in H; destruct H as (? & ? & ?); subst; reflexivity end.
  all: idtac.
  all: try (match goal with e : open_tm_wrt_tm ?b3 _ = _ |- lcb_tm 1 0 ?b3 = true =>
    apply (proj1 lcb_open_tm_inv _ 0 0 (a_Var_f x)); change (lcb_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x)) = true);
    rewrite e; lc_open; simpl; bsimpl; auto end).
  all: match goal with H : binds _ _ _ |- _ => destruct (binds_cons_inv _ _ _ _ _ H) as [[? ?]|?]; subst; simpl; eauto end.
Qed.


(** ** free variables of judgments are bound in the context *)

Lemma strip_tm_tm : forall b x (s : sort) (G : context), fva_tm (open_tm_wrt_tm b (a_Var_f x)) [<=] dom ((x ~ s) ++ G) ->
  x `notin` fva_tm b -> fva_tm b [<=] dom G.
Proof. intros. pose proof (fva_open_tm_tm_lower b (a_Var_f x)). simpl in *. fsetdec. Qed.
Lemma strip_tm_co : forall b x (s : sort) (G : context), fva_tm (open_tm_wrt_co b (g_Var_f x)) [<=] dom ((x ~ s) ++ G) ->
  x `notin` fva_tm b -> fva_tm b [<=] dom G.
Proof. intros. pose proof (fva_open_tm_co_lower b (g_Var_f x)). simpl in *. fsetdec. Qed.
Lemma strip_co_tm : forall b x (s : sort) (G : context), fva_co (open_co_wrt_tm b (a_Var_f x)) [<=] dom ((x ~ s) ++ G) ->
  x `notin` fva_co b -> fva_co b [<=] dom G.
Proof. intros. pose proof (fva_open_co_tm_lower b (a_Var_f x)). simpl in *. fsetdec. Qed.
Lemma strip_co_co : forall b x (s : sort) (G : context), fva_co (open_co_wrt_co b (g_Var_f x)) [<=] dom ((x ~ s) ++ G) ->
  x `notin` fva_co b -> fva_co b [<=] dom G.
Proof. intros. pose proof (fva_open_co_co_lower b (g_Var_f x)). simpl in *. fsetdec. Qed.

Ltac strip_fv Fr :=
  repeat match goal with
  | H : fva_tm (open_tm_wrt_tm ?b (a_Var_f ?x)) [<=] _ |- _ =>
      apply strip_tm_tm in H; [| notin_from Fr]
  | H : fva_tm (open_tm_wrt_co ?b (g_Var_f ?x)) [<=] _ |- _ =>
      apply strip_tm_co in H; [| notin_from Fr]
  | H : fva_co (open_co_wrt_tm ?b (a_Var_f ?x)) [<=] _ |- _ =>
      apply strip_co_tm in H; [| notin_from Fr]
  | H : fva_co (open_co_wrt_co ?b (g_Var_f ?x)) [<=] _ |- _ =>
      apply strip_co_co in H; [| notin_from Fr]
  end.

Lemma sub_union_l : forall s t u, s [<=] t -> s [<=] t \u u.
Proof. intros. fsetdec. Qed.
Lemma sub_union_r : forall s t u, s [<=] u -> s [<=] t \u u.
Proof. intros. fsetdec. Qed.
Lemma union_sub : forall s t u, s [<=] u -> t [<=] u -> s \u t [<=] u.
Proof. intros. fsetdec. Qed.
Lemma union_sub_inv : forall s t u, s \u t [<=] u -> s [<=] u /\ t [<=] u.
Proof. intros. split; fsetdec. Qed.
Lemma sub_trans : forall s t u, s [<=] t -> t [<=] u -> s [<=] u.
Proof. intros. fsetdec. Qed.
Lemma sub_refl : forall s, s [<=] s.
Proof. intros. fsetdec. Qed.
Lemma empty_sub : forall s, empty [<=] s.
Proof. intros. fsetdec. Qed.

Ltac sub_in := first [ apply sub_refl | apply sub_union_l; sub_in | apply sub_union_r; sub_in ].
Ltac sub_solve :=
  repeat match goal with H : _ \u _ [<=] _ |- _ => apply union_sub_inv in H; destruct H end;
  repeat (apply union_sub);
  try apply empty_sub;
  try match goal with H : ?t [<=] ?S |- ?s [<=] ?S => apply (sub_trans s t S); [sub_in | exact H] end.

Lemma fva_b3 : forall b3 b2 x u S, open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 u ->
  x `notin` fva_tm b3 -> fva_tm u [<=] add x S -> fva_tm b2 [<=] S -> fva_tm b3 [<=] S.
Proof.
  intros. pose proof (fva_open_tm_tm_lower b3 (a_Var_f x)). pose proof (fva_open_tm_tm_upper b2 u).
  rewrite H in H3. fsetdec.
Qed.

Lemma ann_fv :
  (forall G phi, AnnPropWff G phi -> fva_constraint phi [<=] dom G) /\
  (forall G a A, AnnTyping G a A -> fva_tm a [<=] dom G /\ fva_tm A [<=] dom G) /\
  (forall G D g p q, AnnIso G D g p q ->
     fva_co g [<=] dom G /\ fva_constraint p [<=] dom G /\ fva_constraint q [<=] dom G) /\
  (forall G D g a b, AnnDefEq G D g a b ->
     fva_co g [<=] dom G /\ fva_tm a [<=] dom G /\ fva_tm b [<=] dom G) /\
  (forall G, AnnCtx G -> forall x s, binds x s G -> fva_sort s [<=] dom G).
Proof.
  apply ann_mutind; intros;
  try (let x := fresh "x" in let L := gather_all in
       destruct (atom_fresh L) as [x Fr]; spec_at x Fr;
       repeat match goal with H : _ /\ _ |- _ => destruct H end;
       strip_fv Fr;
       try match goal with
       | e : open_tm_wrt_tm ?b3 (a_Var_f ?x) = open_tm_wrt_tm ?b2 (a_Conv _ (g_Sym ?g)) |- _ =>
           match goal with
           | _ : AnnTyping _ (a_Abs _ _ b2) _ |- _ =>
           match goal with _ : fva_co g [<=] ?S |- _ => assert (fva_tm b3 [<=] S) end;
             [ apply (fva_b3 b3 b2 x _ _ e);
               [ notin_from Fr
               | match goal with H : fva_co g [<=] _ |- _ => clear - H; unfold fva_tm, fva_co in *; simpl in *; fsetdec end
               | match goal with H : fva_tm (a_Abs _ _ b2) [<=] _ |- _ => clear - H; unfold fva_tm in *; simpl in *; fsetdec end ]
             | ]
           end
       end;
       clear Fr);
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try match goal with
  | H : binds _ _ an_toplevel |- _ =>
           apply toplevel_inv in H; destruct H as (? & ? & ?); subst
  end;
  try match goal with
  | H : binds ?x ?s ?G, H' : forall _ _, binds _ _ ?G -> _ |- _ =>
     pose proof (binds_In _ _ _ _ H); apply H' in H; simpl in H
  end.
  all: try match goal with H : binds _ _ nil |- _ => inversion H end.
  all: try match goal with H : binds _ _ (_ ~ _ ++ _), H' : forall _ _, binds _ _ _ -> _ |- _ =>
         destruct (binds_cons_inv _ _ _ _ _ H) as [[? ?]|Hb]; subst; [|apply H' in Hb] end.
  all: repeat split.
  all: try (eapply sub_trans; [apply fva_open_tm_tm_upper|]).
  all: try (eapply sub_trans; [apply fva_open_tm_co_upper|]).
  all: unfold fva_sort in *; unfold fva_tm, fva_co, fva_constraint in *; simpl in *.
  all: sub_solve.
  all: repeat match goal with s : sort |- _ => destruct s end; simpl in *; fsetdec.
Qed.
Lemma AnnTyping_fv : forall G a A, AnnTyping G a A -> fva_tm a [<=] dom G /\ fva_tm A [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma AnnPropWff_fv : forall G phi, AnnPropWff G phi -> fva_constraint phi [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma AnnDefEq_fv : forall G D g a b, AnnDefEq G D g a b ->
     fva_co g [<=] dom G /\ fva_tm a [<=] dom G /\ fva_tm b [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma AnnIso_fv : forall G D g p q, AnnIso G D g p q ->
     fva_co g [<=] dom G /\ fva_constraint p [<=] dom G /\ fva_constraint q [<=] dom G.
Proof. apply ann_fv. Qed.
Lemma AnnCtx_fv : forall G, AnnCtx G -> forall x s, binds x s G -> fva_sort s [<=] dom G.
Proof. apply ann_fv. Qed.

Lemma AnnTyping_lc : forall G a A, AnnTyping G a A -> lcb_tm 0 0 a = true /\ lcb_tm 0 0 A = true.
Proof. apply ann_lc. Qed.
Lemma AnnPropWff_lc : forall G phi, AnnPropWff G phi -> lcb_constraint 0 0 phi = true.
Proof. apply ann_lc. Qed.
Lemma AnnDefEq_lc : forall G D g a b, AnnDefEq G D g a b ->
     lcb_co 0 0 g = true /\ lcb_tm 0 0 a = true /\ lcb_tm 0 0 b = true.
Proof. apply ann_lc. Qed.
Lemma AnnIso_lc : forall G D g p q, AnnIso G D g p q ->
     lcb_co 0 0 g = true /\ lcb_constraint 0 0 p = true /\ lcb_constraint 0 0 q = true.
Proof. apply ann_lc. Qed.
Lemma AnnCtx_lc : forall G, AnnCtx G -> forall x s, binds x s G -> lcb_sort s = true.
Proof. apply ann_lc. Qed.

(* ---------------- J2 ---------------- *)

(** ** Flexibility in the set of available coercion assumptions *)

Ltac apply_fresh R := let L := gather_all in eapply (R L).

Ltac dflex_ih :=
  match goal with
  | IH : forall D', _ -> AnnDefEq ?G D' ?g _ _ |- AnnDefEq ?G _ ?g _ _ => eapply IH; eassumption
  | IH : forall D', _ -> AnnIso ?G D' ?g _ _ |- AnnIso ?G _ ?g _ _ => eapply IH; eassumption
  end.

Ltac dflex_binder :=
  match goal with
  | |- forall y, y `notin` _ -> AnnDefEq _ _ _ _ _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
      match goal with IH : forall x, x `notin` _ -> forall D', _ -> AnnDefEq _ D' _ _ _ |- _ =>
        eapply IH; [notin_from Hy | ];
        let c := fresh "c" in let phi := fresh "phi" in let Hb := fresh "Hb" in let Hc := fresh "Hc" in
        intros c phi Hb Hc; destruct (binds_cons_inv _ _ _ _ _ Hb) as [[? ?]|?];
        [subst; first [discriminate | exfalso; clear - Hy Hc; destruct_notin; contradiction] | eauto] end
  | |- forall y, y `notin` _ -> _ = _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
      match goal with E : forall x, x `notin` _ -> _ = _ |- _ => apply E; notin_from Hy end
  | |- forall y, y `notin` _ -> RhoCheck _ _ _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
      match goal with R : forall x, x `notin` _ -> RhoCheck _ _ _ |- _ => apply R; notin_from Hy end
  end.

Lemma ann_dflex :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p q, AnnIso G D g p q -> forall D',
      (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> AnnIso G D' g p q) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D',
      (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> AnnDefEq G D' g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto.
  all: try (econstructor; repeat first [eassumption | dflex_ih]; fail).
  - econstructor; eauto.
  - apply_fresh An_PiCong; first [dflex_binder | eassumption | dflex_ih].
  - apply_fresh An_AbsCong; first [dflex_binder | eassumption | dflex_ih].
  - apply_fresh An_CPiCong; first [dflex_binder | eassumption | dflex_ih].
  - apply_fresh An_CAbsCong; first [dflex_binder | eassumption | dflex_ih].
Qed.

Lemma AnnDefEq_dflex : forall G D g a b, AnnDefEq G D g a b -> forall D',
      (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> AnnDefEq G D' g a b.
Proof. apply ann_dflex. Qed.
Lemma AnnIso_dflex : forall G D g p q, AnnIso G D g p q -> forall D',
      (forall c phi, binds c (Co phi) G -> c `in` D -> c `in` D') -> AnnIso G D' g p q.
Proof. apply ann_dflex. Qed.

Lemma AnnDefEq_dom : forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (dom G) g a b.
Proof. intros. eapply AnnDefEq_dflex; [eassumption|]. intros. eapply binds_In; eauto. Qed.
Lemma AnnIso_dom : forall G D g p q, AnnIso G D g p q -> AnnIso G (dom G) g p q.
Proof. intros. eapply AnnIso_dflex; [eassumption|]. intros. eapply binds_In; eauto. Qed.
Lemma AnnDefEq_mono : forall G D g a b, AnnDefEq G D g a b -> forall D', D [<=] D' -> AnnDefEq G D' g a b.
Proof. intros. eapply AnnDefEq_dflex; eauto. Qed.
Lemma AnnIso_mono : forall G D g a b, AnnIso G D g a b -> forall D', D [<=] D' -> AnnIso G D' g a b.
Proof. intros. eapply AnnIso_dflex; eauto. Qed.

(** ** Inversion helpers *)

Lemma inv_Pi : forall G rho A B T, AnnTyping G (a_Pi rho A B) T ->
  T = a_Star /\ AnnTyping G A a_Star /\
  exists L, forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma inv_CPi : forall G phi B T, AnnTyping G (a_CPi phi B) T ->
  T = a_Star /\ AnnPropWff G phi /\
  exists L, forall c, c `notin` L -> AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma inv_CAbs : forall G phi a T, AnnTyping G (a_CAbs phi a) T -> AnnPropWff G phi.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma inv_Abs : forall G rho A a T, AnnTyping G (a_Abs rho A a) T -> AnnTyping G A a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

(** ** Weakening *)

Lemma dom_app_mid : forall (F E G : context), dom (F ++ G) [<=] dom (F ++ E ++ G).
Proof. intros. rewrite !dom_app. fsetdec. Qed.

Ltac weak_ih :=
  match goal with
  | IH : forall E F G, _ = F ++ G -> AnnCtx (F ++ E ++ G) -> _ |- _ =>
      eapply IH; [reflexivity | assumption]
  end.

Ltac weak_prem :=
  first [ weak_ih
        | eapply AnnDefEq_mono; [weak_ih | apply dom_app_mid]
        | eassumption
        | eapply binds_weaken; eassumption ].

Ltac weak_binder :=
  match goal with
  | |- forall y, y `notin` _ -> _ =>
      let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
      first
        [ match goal with
          | IH : forall x, x `notin` _ -> forall E F G, (x ~ ?s) ++ _ = F ++ G -> _ |- _ =>
              match goal with |- context [?E ++ ?G] =>
              match goal with |- context [y ~ ?s' ++ ?F ++ E ++ G] =>
                rewrite_env ((y ~ s' ++ F) ++ E ++ G);
                eapply IH; [notin_from Hy | reflexivity | ]
              end end
          end
        | match goal with E : forall x, x `notin` _ -> _ |- _ => apply E; notin_from Hy end ]
  end.

Lemma ann_weaken :
  (forall G0 phi, AnnPropWff G0 phi -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) ->
     AnnPropWff (F ++ E ++ G) phi) /\
  (forall G0 a A, AnnTyping G0 a A -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) ->
     AnnTyping (F ++ E ++ G) a A) /\
  (forall G0 D g p q, AnnIso G0 D g p q -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) ->
     AnnIso (F ++ E ++ G) D g p q) /\
  (forall G0 D g a b, AnnDefEq G0 D g a b -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) ->
     AnnDefEq (F ++ E ++ G) D g a b) /\
  (forall G0, AnnCtx G0 -> True).
Proof.
  apply ann_mutind; intros; subst; auto.
  all: try (econstructor; repeat weak_prem; fail).
  (* Pi *)
  - apply_fresh An_Pi; [weak_binder | weak_ih].
    simpl_env. econstructor; [assumption | weak_ih | notin_from Hy].
  (* Abs *)
  - apply_fresh An_Abs; [weak_ih | weak_binder | weak_binder].
    simpl_env. econstructor; [assumption | weak_ih | notin_from Hy].
  (* CPi *)
  - apply_fresh An_CPi; [weak_ih | weak_binder].
    simpl_env. econstructor; [assumption | weak_ih | notin_from Hy].
  (* CAbs *)
  - apply_fresh An_CAbs; [weak_ih | weak_binder].
    simpl_env. econstructor; [assumption | weak_ih | notin_from Hy].
  (* PiCong *)
  - match goal with |- AnnDefEq ?GG _ _ _ _ => assert (HA : AnnTyping GG (a_Pi rho A1 B1) a_Star) by weak_ih end.
    apply inv_Pi in HA. destruct HA as (_ & HA & _).
    apply_fresh An_PiCong; try weak_binder; try weak_prem.
    simpl_env. econstructor; [assumption | exact HA | notin_from Hy].
  (* AbsCong *)
  - apply_fresh An_AbsCong; try weak_binder; try weak_prem.
    simpl_env. econstructor; [assumption | weak_ih | notin_from Hy].
  (* CPiCong *)
  - match goal with |- AnnDefEq ?GG _ _ _ _ => assert (HA : AnnTyping GG (a_CPi phi1 B1) a_Star) by weak_ih end.
    apply inv_CPi in HA. destruct HA as (_ & HA & _).
    apply_fresh An_CPiCong; try weak_binder; try weak_prem.
    simpl_env. econstructor; [assumption | exact HA | notin_from Hy].
  (* CAbsCong *)
  - match goal with |- AnnDefEq ?GG _ _ _ _ => assert (HA : AnnTyping GG (a_CAbs phi1 a1) (a_CPi phi1 B1)) by weak_ih end.
    apply inv_CAbs in HA.
    apply_fresh An_CAbsCong; try weak_binder; try weak_prem.
    simpl_env. econstructor; [assumption | exact HA | notin_from Hy].
Qed.

Lemma AnnTyping_weaken : forall E G a A, AnnTyping G a A -> AnnCtx (E ++ G) -> AnnTyping (E ++ G) a A.
Proof. intros. eapply (proj1 (proj2 ann_weaken)) with (F := nil); eauto. Qed.
Lemma AnnPropWff_weaken : forall E G phi, AnnPropWff G phi -> AnnCtx (E ++ G) -> AnnPropWff (E ++ G) phi.
Proof. intros. eapply (proj1 ann_weaken) with (F := nil); eauto. Qed.
Lemma AnnDefEq_weaken : forall E G D g a b, AnnDefEq G D g a b -> AnnCtx (E ++ G) -> AnnDefEq (E ++ G) D g a b.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 ann_weaken)))) with (F := nil); eauto. Qed.
Lemma AnnIso_weaken : forall E G D g p q, AnnIso G D g p q -> AnnCtx (E ++ G) -> AnnIso (E ++ G) D g p q.
Proof. intros. eapply (proj1 (proj2 (proj2 ann_weaken))) with (F := nil); eauto. Qed.

Lemma AnnTyping_weaken_mid : forall F E G a A, AnnTyping (F ++ G) a A -> AnnCtx (F ++ E ++ G) ->
  AnnTyping (F ++ E ++ G) a A.
Proof. intros. eapply ann_weaken; eauto. Qed.
Lemma AnnDefEq_weaken_mid : forall F E G D g a b, AnnDefEq (F ++ G) D g a b -> AnnCtx (F ++ E ++ G) ->
  AnnDefEq (F ++ E ++ G) D g a b.
Proof. intros. eapply ann_weaken; eauto. Qed.

(** context lookups are well-formed *)
Lemma AnnCtx_binds_tm : forall G, AnnCtx G -> forall x A, binds x (Tm A) G -> AnnTyping G A a_Star.
Proof.
  induction 1; intros y B Hb.
  - inversion Hb.
  - destruct (binds_cons_inv _ _ _ _ _ Hb) as [[? Heq]|Hb'].
    + inversion Heq; subst. apply AnnTyping_weaken with (E := x ~ Tm A); auto. econstructor; eauto.
    + apply AnnTyping_weaken with (E := x ~ Tm A); eauto. econstructor; eauto.
  - destruct (binds_cons_inv _ _ _ _ _ Hb) as [[? Heq]|Hb']. discriminate.
    apply AnnTyping_weaken with (E := c ~ Co phi); eauto. econstructor; eauto.
Qed.

Lemma AnnCtx_binds_co : forall G, AnnCtx G -> forall x phi, binds x (Co phi) G -> AnnPropWff G phi.
Proof.
  induction 1; intros y B Hb.
  - inversion Hb.
  - destruct (binds_cons_inv _ _ _ _ _ Hb) as [[? Heq]|Hb']. discriminate.
    apply AnnPropWff_weaken with (E := x ~ Tm A); eauto. econstructor; eauto.
  - destruct (binds_cons_inv _ _ _ _ _ Hb) as [[? Heq]|Hb'].
    + inversion Heq; subst. apply AnnPropWff_weaken with (E := c ~ Co phi); auto. econstructor; eauto.
    + apply AnnPropWff_weaken with (E := c ~ Co phi); eauto. econstructor; eauto.
Qed.

Lemma AnnCtx_cons_inv_tm : forall x A G, AnnCtx (x ~ Tm A ++ G) -> AnnCtx G /\ AnnTyping G A a_Star /\ x `notin` dom G.
Proof. intros. inversion H; subst. auto. Qed.
Lemma AnnCtx_cons_inv_co : forall x phi G, AnnCtx (x ~ Co phi ++ G) -> AnnCtx G /\ AnnPropWff G phi /\ x `notin` dom G.
Proof. intros. inversion H; subst. auto. Qed.

(* ---------------- J3 ---------------- *)

(** * Substitution *)

Definition tsub_sort (s : tm) (x : atom) (S0 : sort) : sort :=
  match S0 with Tm A => Tm (tsub_tm s x A) | Co phi => Co (tsub_constraint s x phi) end.
Definition csub_sort (s : co) (x : atom) (S0 : sort) : sort :=
  match S0 with Tm A => Tm (csub_tm s x A) | Co phi => Co (csub_constraint s x phi) end.

(** ** rewriting lemmas *)

Lemma tsub_open_tm_tm : forall s x B u, lcb_tm 0 0 s = true ->
  tsub_tm s x (open_tm_wrt_tm B u) = open_tm_wrt_tm (tsub_tm s x B) (tsub_tm s x u).
Proof. intros. apply tsub_open_tm; auto. Qed.
Lemma tsub_open_tm_co : forall s x B u, lcb_tm 0 0 s = true ->
  tsub_tm s x (open_tm_wrt_co B u) = open_tm_wrt_co (tsub_tm s x B) (tsub_co s x u).
Proof. intros. apply tsub_open_co; auto. Qed.
Lemma tsub_open_co_tm : forall s x B u, lcb_tm 0 0 s = true ->
  tsub_co s x (open_co_wrt_tm B u) = open_co_wrt_tm (tsub_co s x B) (tsub_tm s x u).
Proof. intros. apply tsub_open_tm; auto. Qed.
Lemma tsub_open_co_co : forall s x B u, lcb_tm 0 0 s = true ->
  tsub_co s x (open_co_wrt_co B u) = open_co_wrt_co (tsub_co s x B) (tsub_co s x u).
Proof. intros. apply tsub_open_co; auto. Qed.

Lemma csub_open_tm_tm : forall s x B u, lcb_co 0 0 s = true ->
  csub_tm s x (open_tm_wrt_tm B u) = open_tm_wrt_tm (csub_tm s x B) (csub_tm s x u).
Proof. intros. apply csub_open_tm; auto. Qed.
Lemma csub_open_tm_co : forall s x B u, lcb_co 0 0 s = true ->
  csub_tm s x (open_tm_wrt_co B u) = open_tm_wrt_co (csub_tm s x B) (csub_co s x u).
Proof. intros. apply csub_open_co; auto. Qed.
Lemma csub_open_co_tm : forall s x B u, lcb_co 0 0 s = true ->
  csub_co s x (open_co_wrt_tm B u) = open_co_wrt_tm (csub_co s x B) (csub_tm s x u).
Proof. intros. apply csub_open_tm; auto. Qed.
Lemma csub_open_co_co : forall s x B u, lcb_co 0 0 s = true ->
  csub_co s x (open_co_wrt_co B u) = open_co_wrt_co (csub_co s x B) (csub_co s x u).
Proof. intros. apply csub_open_co; auto. Qed.

Lemma tsub_var_neq : forall s x y, x <> y -> tsub_tm s x (a_Var_f y) = a_Var_f y.
Proof. intros. simpl. destruct (x == y); congruence. Qed.
Lemma tsub_var_eq : forall s x, tsub_tm s x (a_Var_f x) = s.
Proof. intros. simpl. destruct (x == x); congruence. Qed.
Lemma csub_var_neq : forall s x y, x <> y -> csub_co s x (g_Var_f y) = g_Var_f y.
Proof. intros. simpl. destruct (x == y); congruence. Qed.
Lemma csub_var_eq : forall s x, csub_co s x (g_Var_f x) = s.
Proof. intros. simpl. destruct (x == x); congruence. Qed.

Lemma tsub_tm_fresh : forall s x a, x `notin` fva_tm a -> tsub_tm s x a = a.
Proof. intros. apply tsub_fresh. unfold fva_tm in H. fsetdec. Qed.
Lemma tsub_constraint_fresh : forall s x a, x `notin` fva_constraint a -> tsub_constraint s x a = a.
Proof. intros. apply tsub_fresh. unfold fva_constraint in H. fsetdec. Qed.
Lemma csub_tm_fresh : forall s x a, x `notin` fva_tm a -> csub_tm s x a = a.
Proof. intros. apply csub_fresh. unfold fva_tm in H. fsetdec. Qed.
Lemma csub_constraint_fresh : forall s x a, x `notin` fva_constraint a -> csub_constraint s x a = a.
Proof. intros. apply csub_fresh. unfold fva_constraint in H. fsetdec. Qed.

Lemma lc_tm_tsub : forall s x a, lc_tm s -> lc_tm a -> lc_tm (tsub_tm s x a).
Proof. intros. rewrite lc_tm_iff in *. apply lcb_tsub; auto. Qed.
Lemma lc_co_tsub : forall s x a, lc_tm s -> lc_co a -> lc_co (tsub_co s x a).
Proof. intros. rewrite lc_tm_iff, lc_co_iff in *. apply lcb_tsub; auto. Qed.
Lemma lc_constraint_tsub : forall s x a, lc_tm s -> lc_constraint a -> lc_constraint (tsub_constraint s x a).
Proof. intros. rewrite lc_tm_iff, lc_constraint_iff in *. apply lcb_tsub; auto. Qed.

(** ** values and beta under substitution *)

Scheme CV_mind := Induction for CoercedValue Sort Prop
  with V_mind := Induction for Value Sort Prop.
Combined Scheme value_mutind from CV_mind, V_mind.

Lemma value_tsub : forall s x, lc_tm s ->
  (forall a, CoercedValue a -> CoercedValue (tsub_tm s x a)) /\
  (forall a, Value a -> Value (tsub_tm s x a)).
Proof.
  intros s x Hs. assert (Hb : lcb_tm 0 0 s = true) by (apply lc_tm_iff; auto).
  apply value_mutind; intros; simpl.
  - apply CV; auto.
  - apply CC; auto. apply lc_co_tsub; auto.
  - constructor.
  - constructor. apply lc_tm_tsub; auto. apply (lc_tm_tsub s x (a_Pi rho A B)); auto.
  - constructor. apply lc_constraint_tsub; auto. apply (lc_tm_tsub s x (a_CPi phi B)); auto.
  - constructor. apply lc_tm_tsub; auto. apply (lc_tm_tsub s x (a_Abs Rel A a)); auto.
  - constructor. apply (lc_tm_tsub s x (a_UAbs Rel a)); auto.
  - apply (Value_UAbsIrrel (L \u {{x}})). intros y Hy.
    rewrite <- (tsub_var_neq s x y) by fsetdec. rewrite <- tsub_open_tm_tm by auto. apply H. fsetdec.
  - apply (Value_AbsIrrel (L \u {{x}})). apply lc_tm_tsub; auto. intros y Hy.
    rewrite <- (tsub_var_neq s x y) by fsetdec. rewrite <- tsub_open_tm_tm by auto. apply H. fsetdec.
  - constructor. apply lc_constraint_tsub; auto. apply (lc_tm_tsub s x (a_CAbs phi a)); auto.
  - constructor. apply (lc_tm_tsub s x (a_UCAbs a)); auto.
Qed.

Lemma fva_FixDef_er : fva_tm (erase_tm FixDef) [=] empty.
Proof. unfold fva_tm. simpl. fsetdec. Qed.
Lemma fva_FixTy : fva_tm FixTy [=] empty.
Proof. unfold fva_tm. simpl. fsetdec. Qed.

Lemma Beta_tsub : forall s x a b, lc_tm s -> Beta a b -> Beta (tsub_tm s x a) (tsub_tm s x b).
Proof.
  intros s x a b Hs H. assert (Hb : lcb_tm 0 0 s = true) by (apply lc_tm_iff; auto).
  destruct H.
  - simpl. rewrite tsub_open_tm_tm; auto. econstructor. apply lc_tm_tsub; auto.
    apply (proj2 (value_tsub s x Hs) (a_UAbs rho v)); auto.
  - simpl. rewrite tsub_open_tm_co; auto. simpl. econstructor.
    apply (lc_tm_tsub s x (a_UCAbs a')); auto.
  - apply toplevel_er_inv in H. destruct H as (? & ? & ?); subst.
    rewrite (tsub_tm_fresh s x (erase_tm FixDef)). simpl. econstructor.
    unfold toplevel, erase_sig, an_toplevel. simpl. left. reflexivity.
    rewrite fva_FixDef_er. fsetdec.
Qed.

Lemma RhoCheck_tsub : forall rho y s x b, y <> x -> y `notin` fva_tm s -> lcb_tm 0 0 s = true ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y))) ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (tsub_tm s x b) (a_Var_f y))).
Proof.
  intros. rewrite <- (tsub_var_neq s x y) by auto. rewrite <- tsub_open_tm_tm; auto.
  rewrite (proj1 (erase_tsub s x)).
  inversion H2; subst; [constructor; auto | constructor].
  pose proof (proj1 (fv_tsub (erase_tm s) x) (erase_tm (open_tm_wrt_tm b (a_Var_f y)))) as [H5 _].
  pose proof (proj1 fv_erase s). unfold fva_tm in H0. fsetdec.
Qed.

Lemma RhoCheck_csub : forall rho y s x b, lcb_co 0 0 s = true -> y `notin` fva_co s ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y))) ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (csub_tm s x b) (a_Var_f y))).
Proof.
  intros. replace (a_Var_f y) with (csub_tm s x (a_Var_f y)) by reflexivity.
  rewrite <- csub_open_tm_tm; auto.
  rewrite (proj1 (erase_csub s x)). auto.
Qed.

(** ** lookups *)

Lemma map_app_eq : forall (f : sort -> sort) (F G : context), map f (F ++ G) = map f F ++ map f G.
Proof. intros. induction F as [|[? ?] ?]; simpl; congruence. Qed.

Lemma dom_map_eq : forall (f : sort -> sort) (F : context), dom (map f F) = dom F.
Proof. intros. induction F as [|[? ?] ?]; simpl; congruence. Qed.

Lemma binds_map_sort : forall (f : sort -> sort) x s (F : context), binds x s F -> binds x (f s) (map f F).
Proof.
  intros. induction F as [|[y t] F]; simpl in *. inversion H.
  destruct H. inversion H; subst. left; auto. right; apply IHF; auto.
Qed.

Lemma binds_tsub_cases : forall a0 x A0 F G y s,
  binds y s (F ++ x ~ Tm A0 ++ G) -> uniq (F ++ x ~ Tm A0 ++ G) -> AnnCtx G ->
  (y = x /\ s = Tm A0) \/ (y <> x /\ binds y (tsub_sort a0 x s) (map (tsub_sort a0 x) F ++ G)).
Proof.
  intros. apply binds_app_1 in H. destruct H as [H|H].
  - right. split.
    + intro; subst. pose proof (fresh_app_r _ _ _ _ _ H0 H) as Hf. simpl in Hf. fsetdec.
    + apply binds_app_2. apply binds_map_sort; auto.
  - destruct (binds_cons_inv _ _ _ _ _ H) as [[? ?]|?]; subst; auto.
    right. assert (x `notin` dom G). { apply uniq_app_2 in H0. inversion H0; subst. auto. }
    split.
    + intro; subst. apply binds_In in H2. fsetdec.
    + apply binds_app_3. pose proof (AnnCtx_fv _ H1 _ _ H2).
      destruct s; simpl in *;
      [rewrite tsub_tm_fresh | rewrite tsub_constraint_fresh]; auto; fsetdec.
Qed.

Lemma binds_csub_cases : forall g0 c phi0 F G y s,
  binds y s (F ++ c ~ Co phi0 ++ G) -> uniq (F ++ c ~ Co phi0 ++ G) -> AnnCtx G ->
  (y = c /\ s = Co phi0) \/ (y <> c /\ binds y (csub_sort g0 c s) (map (csub_sort g0 c) F ++ G)).
Proof.
  intros. apply binds_app_1 in H. destruct H as [H|H].
  - right. split.
    + intro; subst. pose proof (fresh_app_r _ _ _ _ _ H0 H) as Hf. simpl in Hf. fsetdec.
    + apply binds_app_2. apply binds_map_sort; auto.
  - destruct (binds_cons_inv _ _ _ _ _ H) as [[? ?]|?]; subst; auto.
    right. assert (c `notin` dom G). { apply uniq_app_2 in H0. inversion H0; subst. auto. }
    split.
    + intro; subst. apply binds_In in H2. fsetdec.
    + apply binds_app_3. pose proof (AnnCtx_fv _ H1 _ _ H2).
      destruct s; simpl in *;
      [rewrite csub_tm_fresh | rewrite csub_constraint_fresh]; auto; fsetdec.
Qed.

(* ---------------- J4 ---------------- *)

Lemma neq_of_notin_singleton : forall x y, y `notin` {{x}} -> y <> x.
Proof. intros. fsetdec. Qed.

Lemma erase_tsub_tm : forall s x a, erase_tm (tsub_tm s x a) = tsub_tm (erase_tm s) x (erase_tm a).
Proof. intros. apply erase_tsub. Qed.
Lemma erase_csub_tm : forall s x a, erase_tm (csub_tm s x a) = erase_tm a.
Proof. intros. apply erase_csub. Qed.

Lemma lc_erase_of_lcb : forall a, lcb_tm 0 0 a = true -> lc_tm (erase_tm a).
Proof. intros. apply lc_tm_iff. apply lcb_erase. auto. Qed.

Ltac kill_if :=
  repeat match goal with
  | H : context [if ?t then _ else _] |- _ => destruct t; subst; try congruence
  | |- context [if ?t then _ else _] => destruct t; subst; try congruence
  end.

(** ** substitution of terms for term variables *)

Ltac ts_ih :=
  match goal with
  | IH : forall F x, _ = F ++ x ~ _ ++ _ -> _ |- _ => eapply IH; reflexivity
  end.

Ltac ts_body :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with |- context [map (tsub_sort ?a0 ?x) ?F] =>
    let Hxy := fresh "Hxy" in
    assert (Hxy : x <> y) by (apply not_eq_sym; apply neq_of_notin_singleton; notin_from Hy);
    match goal with
    | IH : forall z, z `notin` _ -> forall F0 x0, _ = F0 ++ x0 ~ _ ++ _ -> _ |- _ =>
      let IHy := fresh "IHy" in
      pose proof (IH y ltac:(notin_from Hy) (y ~ _ ++ F) x eq_refl) as IHy;
      rewrite ?tsub_open_tm_tm, ?tsub_open_tm_co, ?tsub_open_co_tm, ?tsub_open_co_co in IHy by auto;
      rewrite ?(tsub_var_neq _ _ _ Hxy) in IHy;
      simpl in IHy; exact IHy
    end
  end.

Ltac ts_eq :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with |- context [tsub_tm ?a0 ?x _] =>
    let Hxy := fresh "Hxy" in
    assert (Hxy : x <> y) by (apply not_eq_sym; apply neq_of_notin_singleton; notin_from Hy);
    match goal with
    | E : forall z, z `notin` _ -> _ = _ |- _ =>
      let Ey := fresh "Ey" in
      pose proof (f_equal (tsub_tm a0 x) (E y ltac:(notin_from Hy))) as Ey;
      rewrite ?tsub_open_tm_tm, ?tsub_open_tm_co in Ey by auto;
      simpl in Ey; kill_if; exact Ey
    end
  end.

Ltac ts_rho :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with |- context [tsub_tm ?a0 ?x _] =>
    match goal with
    | R : forall z, z `notin` _ -> RhoCheck _ _ _ |- _ =>
      apply RhoCheck_tsub;
      [ apply neq_of_notin_singleton; notin_from Hy | notin_from Hy | auto | apply R; notin_from Hy ]
    end
  end.

Ltac ts_prem :=
  first [ ts_ih
        | eapply AnnDefEq_dom; ts_ih
        | eapply AnnIso_dom; ts_ih
        | ts_body
        | ts_eq
        | ts_rho
        | rewrite !erase_tsub_tm; congruence ].

Lemma ann_tsubst : forall G a0 A0, AnnTyping G a0 A0 ->
  (forall G0 phi, AnnPropWff G0 phi -> forall F x, G0 = F ++ x ~ Tm A0 ++ G ->
     AnnPropWff (map (tsub_sort a0 x) F ++ G) (tsub_constraint a0 x phi)) /\
  (forall G0 b B, AnnTyping G0 b B -> forall F x, G0 = F ++ x ~ Tm A0 ++ G ->
     AnnTyping (map (tsub_sort a0 x) F ++ G) (tsub_tm a0 x b) (tsub_tm a0 x B)) /\
  (forall G0 D g p q, AnnIso G0 D g p q -> forall F x, G0 = F ++ x ~ Tm A0 ++ G ->
     AnnIso (map (tsub_sort a0 x) F ++ G) D (tsub_co a0 x g) (tsub_constraint a0 x p) (tsub_constraint a0 x q)) /\
  (forall G0 D g a b, AnnDefEq G0 D g a b -> forall F x, G0 = F ++ x ~ Tm A0 ++ G ->
     AnnDefEq (map (tsub_sort a0 x) F ++ G) D (tsub_co a0 x g) (tsub_tm a0 x a) (tsub_tm a0 x b)) /\
  (forall G0, AnnCtx G0 -> forall F x, G0 = F ++ x ~ Tm A0 ++ G -> AnnCtx (map (tsub_sort a0 x) F ++ G)).
Proof.
  intros G a0 A0 Ha.
  destruct (AnnTyping_lc _ _ _ Ha) as [Hlc HlcA].
  destruct (AnnTyping_fv _ _ _ Ha) as [Hfv HfvA].
  assert (HG : AnnCtx G) by eauto.
  apply ann_mutind; intros; subst.
  all: simpl.
  all: rewrite ?tsub_open_tm_tm, ?tsub_open_tm_co by auto.
  all: try (first [ apply_fresh An_Pi | apply_fresh An_Abs | apply_fresh An_CPi | apply_fresh An_CAbs
                  | apply_fresh An_PiCong | apply_fresh An_AbsCong | apply_fresh An_CPiCong
                  | apply_fresh An_CAbsCong | econstructor ]; ts_prem; fail).
  (* Var *)
  - match goal with Hb : binds _ _ _, Hc : AnnCtx _ |- _ =>
      destruct (binds_tsub_cases a0 _ A0 _ G _ _ Hb (AnnCtx_uniq _ Hc) HG) as [[? Heq]|[? Hb']] end.
    + subst. inversion Heq; subst. kill_if.
      match goal with Hc : AnnCtx (?FF ++ ?y ~ Tm _ ++ G) |- _ => pose proof (AnnCtx_uniq _ Hc) as Hu end.
      apply uniq_app_2 in Hu. inversion Hu; subst.
      rewrite tsub_tm_fresh by fsetdec.
      apply AnnTyping_weaken; auto.
    + kill_if. econstructor; auto.
  (* Fam *)
  - match goal with Hb : binds _ _ an_toplevel |- _ =>
      destruct (toplevel_inv _ _ _ Hb) as (? & ? & ?); subst end.
    rewrite tsub_tm_fresh by (rewrite fva_FixTy; fsetdec).
    econstructor; eauto.
  (* Assn *)
  - match goal with Hb : binds _ _ _, Hc : AnnCtx _ |- _ =>
      destruct (binds_tsub_cases a0 _ A0 _ G _ _ Hb (AnnCtx_uniq _ Hc) HG) as [[? Heq]|[? Hb']] end.
    + discriminate.
    + econstructor; eauto.
  (* Beta *)
  - econstructor; try ts_ih.
    + rewrite !erase_tsub_tm; congruence.
    + rewrite !erase_tsub_tm. apply Beta_tsub; auto. apply lc_erase_of_lcb; auto.
  (* Empty *)
  - destruct F; discriminate.
  (* ConsTm *)
  - destruct F as [|[z s] F]; simpl in *.
    + inversion H1; subst. auto.
    + inversion H1; subst. simpl. econstructor.
      * eapply H; reflexivity.
      * eapply H0; reflexivity.
      * rewrite dom_app, dom_map_eq. rewrite dom_app in n. simpl in n. fsetdec.
  (* ConsCo *)
  - destruct F as [|[z s] F]; simpl in *.
    + inversion H1.
    + inversion H1; subst. simpl. econstructor.
      * eapply H; reflexivity.
      * eapply H0; reflexivity.
      * rewrite dom_app, dom_map_eq. rewrite dom_app in n. simpl in n. fsetdec.
Qed.

Lemma AnnTyping_tsubst : forall G a0 A0 F x b B,
  AnnTyping (F ++ x ~ Tm A0 ++ G) b B -> AnnTyping G a0 A0 ->
  AnnTyping (map (tsub_sort a0 x) F ++ G) (tsub_tm a0 x b) (tsub_tm a0 x B).
Proof. intros. eapply (ann_tsubst _ _ _ H0); eauto. Qed.
Lemma AnnDefEq_tsubst : forall G a0 A0 F x D g a b,
  AnnDefEq (F ++ x ~ Tm A0 ++ G) D g a b -> AnnTyping G a0 A0 ->
  AnnDefEq (map (tsub_sort a0 x) F ++ G) D (tsub_co a0 x g) (tsub_tm a0 x a) (tsub_tm a0 x b).
Proof. intros. eapply (ann_tsubst _ _ _ H0); eauto. Qed.

(* ---------------- J5 ---------------- *)

(** ** substitution of coercions for coercion variables *)

Lemma dom_cond1 : forall (f : sort -> sort) F c (s : sort) G z,
  z `in` dom (F ++ c ~ s ++ G) -> z <> c -> z `in` dom (map f F ++ G).
Proof. intros. rewrite dom_app, dom_map_eq. rewrite dom_app in H. simpl in H. fsetdec. Qed.
Lemma dom_cond2 : forall (f : sort -> sort) F c (s : sort) G,
  c `in` dom (F ++ c ~ s ++ G) -> dom G [<=] dom (map f F ++ G).
Proof. intros. rewrite dom_app, dom_map_eq. fsetdec. Qed.

Ltac cs_ih :=
  match goal with
  | IH : forall F c, _ = F ++ c ~ _ ++ _ -> _ |- _ => eapply IH; reflexivity
  | IH : forall F c D', _ = F ++ c ~ _ ++ _ -> _ -> _ -> _ |- _ =>
      eapply IH; [reflexivity | eassumption | eassumption]
  | IH : forall F c D', _ = F ++ c ~ _ ++ _ -> _ -> _ -> _ |- _ =>
      eapply IH; [reflexivity | intros; eapply dom_cond1; eauto | intros; eapply dom_cond2; eauto]
  end.

Ltac cs_body :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with |- context [map (csub_sort ?g0 ?x) ?F] =>
    let Hxy := fresh "Hxy" in
    assert (Hxy : x <> y) by (apply not_eq_sym; apply neq_of_notin_singleton; notin_from Hy);
    first
    [ match goal with
      | IH : forall z, z `notin` _ -> forall F0 x0, _ = F0 ++ x0 ~ _ ++ _ -> _ |- _ =>
        let IHy := fresh "IHy" in
        pose proof (IH y ltac:(notin_from Hy) (y ~ _ ++ F) x eq_refl) as IHy;
        rewrite ?csub_open_tm_tm, ?csub_open_tm_co, ?csub_open_co_tm, ?csub_open_co_co in IHy by auto;
        rewrite ?(csub_var_neq _ _ _ Hxy) in IHy;
        simpl in IHy; exact IHy
      end
    | match goal with
      | IH : forall z, z `notin` _ -> forall F0 x0 D', _ = F0 ++ x0 ~ _ ++ _ -> _ -> _ -> _,
        H1 : forall z, z `in` ?D -> z <> x -> z `in` ?D', H2 : x `in` ?D -> _ |- _ =>
        let IHy := fresh "IHy" in
        pose proof (IH y ltac:(notin_from Hy) (y ~ _ ++ F) x _ eq_refl H1 H2) as IHy;
        rewrite ?csub_open_tm_tm, ?csub_open_tm_co, ?csub_open_co_tm, ?csub_open_co_co in IHy by auto;
        rewrite ?(csub_var_neq _ _ _ Hxy) in IHy;
        simpl in IHy; exact IHy
      end ]
  end.

Ltac cs_eq :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with |- context [csub_tm ?g0 ?x _] =>
    let Hxy := fresh "Hxy" in
    assert (Hxy : x <> y) by (apply not_eq_sym; apply neq_of_notin_singleton; notin_from Hy);
    match goal with
    | E : forall z, z `notin` _ -> _ = _ |- _ =>
      let Ey := fresh "Ey" in
      pose proof (f_equal (csub_tm g0 x) (E y ltac:(notin_from Hy))) as Ey;
      rewrite ?csub_open_tm_tm, ?csub_open_tm_co in Ey by auto;
      simpl in Ey; kill_if; exact Ey
    end
  end.

Ltac cs_rho :=
  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy;
  match goal with
  | R : forall z, z `notin` _ -> RhoCheck _ _ _ |- _ =>
    apply RhoCheck_csub; [ auto | notin_from Hy | apply R; notin_from Hy ]
  end.

Ltac cs_prem :=
  first [ cs_ih
        | eapply AnnDefEq_dom; cs_ih
        | eapply AnnIso_dom; cs_ih
        | cs_body
        | cs_eq
        | cs_rho
        | rewrite !erase_csub_tm; congruence ].

Lemma ann_csubst : forall G g0 a1 a2 A0, AnnDefEq G (dom G) g0 a1 a2 ->
  (forall G0 phi, AnnPropWff G0 phi -> forall F c, G0 = F ++ c ~ Co (Eq a1 a2 A0) ++ G ->
     AnnPropWff (map (csub_sort g0 c) F ++ G) (csub_constraint g0 c phi)) /\
  (forall G0 b B, AnnTyping G0 b B -> forall F c, G0 = F ++ c ~ Co (Eq a1 a2 A0) ++ G ->
     AnnTyping (map (csub_sort g0 c) F ++ G) (csub_tm g0 c b) (csub_tm g0 c B)) /\
  (forall G0 D g p q, AnnIso G0 D g p q -> forall F c D', G0 = F ++ c ~ Co (Eq a1 a2 A0) ++ G ->
     (forall z, z `in` D -> z <> c -> z `in` D') -> (c `in` D -> dom G [<=] D') ->
     AnnIso (map (csub_sort g0 c) F ++ G) D' (csub_co g0 c g) (csub_constraint g0 c p) (csub_constraint g0 c q)) /\
  (forall G0 D g a b, AnnDefEq G0 D g a b -> forall F c D', G0 = F ++ c ~ Co (Eq a1 a2 A0) ++ G ->
     (forall z, z `in` D -> z <> c -> z `in` D') -> (c `in` D -> dom G [<=] D') ->
     AnnDefEq (map (csub_sort g0 c) F ++ G) D' (csub_co g0 c g) (csub_tm g0 c a) (csub_tm g0 c b)) /\
  (forall G0, AnnCtx G0 -> forall F c, G0 = F ++ c ~ Co (Eq a1 a2 A0) ++ G -> AnnCtx (map (csub_sort g0 c) F ++ G)).
Proof.
  intros G g0 a1 a2 A0 Hg.
  destruct (AnnDefEq_lc _ _ _ _ _ Hg) as (Hlc & Hlc1 & Hlc2).
  destruct (AnnDefEq_fv _ _ _ _ _ Hg) as (Hfv & Hfv1 & Hfv2).
  assert (HG : AnnCtx G) by eauto.
  apply ann_mutind; intros; subst.
  all: simpl.
  all: rewrite ?csub_open_tm_tm, ?csub_open_tm_co by auto.
  all: try (first [ apply_fresh An_Pi | apply_fresh An_Abs | apply_fresh An_CPi | apply_fresh An_CAbs
                  | apply_fresh An_PiCong | apply_fresh An_AbsCong | apply_fresh An_CPiCong
                  | apply_fresh An_CAbsCong | econstructor ]; cs_prem; fail).
  (* Var *)
  - match goal with Hb : binds _ _ _, Hc : AnnCtx _ |- _ =>
      destruct (binds_csub_cases g0 _ _ _ G _ _ Hb (AnnCtx_uniq _ Hc) HG) as [[? Heq]|[? Hb']] end.
    + discriminate.
    + econstructor; eauto.
  (* Fam *)
  - match goal with Hb : binds _ _ an_toplevel |- _ =>
      destruct (toplevel_inv _ _ _ Hb) as (? & ? & ?); subst end.
    rewrite csub_tm_fresh by (rewrite fva_FixTy; fsetdec).
    econstructor; eauto.
  (* Assn *)
  - match goal with Hb : binds _ _ _, Hc : AnnCtx _ |- _ =>
      destruct (binds_csub_cases g0 _ _ _ G _ _ Hb (AnnCtx_uniq _ Hc) HG) as [[? Heq]|[? Hb']] end.
    + subst. inversion Heq; subst. kill_if.
      match goal with Hc : AnnCtx (?FF ++ ?y ~ Co _ ++ G) |- _ => pose proof (AnnCtx_uniq _ Hc) as Hu end.
      apply uniq_app_2 in Hu. inversion Hu; subst.
      rewrite !csub_tm_fresh by fsetdec.
      eapply AnnDefEq_mono. apply AnnDefEq_weaken; eauto. auto.
    + kill_if. econstructor; eauto.
  (* Empty *)
  - destruct F; discriminate.
  (* ConsTm *)
  - destruct F as [|[z s] F]; simpl in *.
    + inversion H1.
    + inversion H1; subst. simpl. econstructor.
      * eapply H; reflexivity.
      * eapply H0; reflexivity.
      * rewrite dom_app, dom_map_eq. rewrite dom_app in n. simpl in n. fsetdec.
  (* ConsCo *)
  - destruct F as [|[z s] F]; simpl in *.
    + inversion H1; subst. auto.
    + inversion H1; subst. simpl. econstructor.
      * eapply H; reflexivity.
      * eapply H0; reflexivity.
      * rewrite dom_app, dom_map_eq. rewrite dom_app in n. simpl in n. fsetdec.
Qed.

Lemma AnnTyping_csubst : forall G g0 a1 a2 A0 F c b B,
  AnnTyping (F ++ c ~ Co (Eq a1 a2 A0) ++ G) b B -> AnnDefEq G (dom G) g0 a1 a2 ->
  AnnTyping (map (csub_sort g0 c) F ++ G) (csub_tm g0 c b) (csub_tm g0 c B).
Proof. intros. eapply (ann_csubst _ _ _ _ A0 H0); eauto. Qed.
Lemma AnnDefEq_csubst : forall G g0 a1 a2 A0 F c D g a b,
  AnnDefEq (F ++ c ~ Co (Eq a1 a2 A0) ++ G) D g a b -> AnnDefEq G (dom G) g0 a1 a2 ->
  c `notin` D ->
  AnnDefEq (map (csub_sort g0 c) F ++ G) D (csub_co g0 c g) (csub_tm g0 c a) (csub_tm g0 c b).
Proof. intros. eapply (ann_csubst _ _ _ _ A0 H0); eauto. intros; fsetdec. Qed.

(* ---------------- J6 ---------------- *)

Lemma notin_fva_tm_tm : forall x a, x `notin` fva_tm a -> x `notin` fv_tm_tm_tm a.
Proof. unfold fva_tm. intros. fsetdec. Qed.
Lemma notin_fva_tm_co : forall x a, x `notin` fva_tm a -> x `notin` fv_co_co_tm a.
Proof. unfold fva_tm. intros. fsetdec. Qed.
Lemma notin_fva_co_tm : forall x a, x `notin` fva_co a -> x `notin` fv_tm_tm_co a.
Proof. unfold fva_co. intros. fsetdec. Qed.
Lemma notin_fva_co_co : forall x a, x `notin` fva_co a -> x `notin` fv_co_co_co a.
Proof. unfold fva_co. intros. fsetdec. Qed.
#[export] Hint Resolve notin_fva_tm_tm notin_fva_tm_co notin_fva_co_tm notin_fva_co_co : core.

Lemma tsub_intro_tm : forall s x a, x `notin` fv_tm_tm_tm a ->
  tsub_tm s x (open_tm_wrt_tm a (a_Var_f x)) = open_tm_wrt_tm a s.
Proof. intros. apply tsub_intro; auto. Qed.
Lemma tsub_intro_co : forall s x a, x `notin` fv_tm_tm_co a ->
  tsub_co s x (open_co_wrt_tm a (a_Var_f x)) = open_co_wrt_tm a s.
Proof. intros. apply tsub_intro; auto. Qed.
Lemma csub_intro_tm : forall s x a, x `notin` fv_co_co_tm a ->
  csub_tm s x (open_tm_wrt_co a (g_Var_f x)) = open_tm_wrt_co a s.
Proof. intros. apply csub_intro; auto. Qed.
Lemma csub_intro_co : forall s x a, x `notin` fv_co_co_co a ->
  csub_co s x (open_co_wrt_co a (g_Var_f x)) = open_co_wrt_co a s.
Proof. intros. apply csub_intro; auto. Qed.

(** ** Renaming *)

Lemma ctx_swap_tm : forall x y A G, AnnCtx (x ~ Tm A ++ G) -> y `notin` dom G -> x <> y ->
  AnnCtx (y ~ Tm A ++ G) /\ AnnCtx (x ~ Tm A ++ y ~ Tm A ++ G).
Proof.
  intros. apply AnnCtx_cons_inv_tm in H. destruct H as (? & ? & ?).
  assert (AnnCtx (y ~ Tm A ++ G)) by (econstructor; eauto).
  split; auto. econstructor; [assumption | apply AnnTyping_weaken; auto | simpl; fsetdec].
Qed.

Lemma ctx_swap_co : forall x y phi G, AnnCtx (x ~ Co phi ++ G) -> y `notin` dom G -> x <> y ->
  AnnCtx (y ~ Co phi ++ G) /\ AnnCtx (x ~ Co phi ++ y ~ Co phi ++ G).
Proof.
  intros. apply AnnCtx_cons_inv_co in H. destruct H as (? & ? & ?).
  assert (AnnCtx (y ~ Co phi ++ G)) by (econstructor; eauto).
  split; auto. econstructor; [assumption | apply AnnPropWff_weaken; auto | simpl; fsetdec].
Qed.

Lemma rename_tpg : forall x y A G b B,
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) ->
  x `notin` fv_tm_tm_tm b -> x `notin` fv_tm_tm_tm B -> y `notin` dom G ->
  AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y)).
Proof.
  intros. destruct (x == y). subst; auto.
  destruct (ctx_swap_tm x y A G) as [H3 H4]; eauto.
  pose proof (AnnTyping_weaken_mid (x ~ Tm A) (y ~ Tm A) G _ _ H H4) as H5.
  pose proof (AnnTyping_tsubst (y ~ Tm A ++ G) (a_Var_f y) A nil x _ _ H5) as H6.
  simpl in H6. rewrite !tsub_intro_tm in H6; auto. apply H6. econstructor; auto.
Qed.

Lemma rename_deq : forall x y A G D g a b,
  AnnDefEq (x ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f x)) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)) ->
  x `notin` fv_tm_tm_co g -> x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm b -> y `notin` dom G ->
  AnnDefEq (y ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f y)) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b (a_Var_f y)).
Proof.
  intros. destruct (x == y). subst; auto.
  destruct (ctx_swap_tm x y A G) as [H5 H6]; eauto.
  pose proof (AnnDefEq_weaken_mid (x ~ Tm A) (y ~ Tm A) G _ _ _ _ H H6) as H7.
  pose proof (AnnDefEq_tsubst (y ~ Tm A ++ G) (a_Var_f y) A nil x _ _ _ _ H7) as H8.
  simpl in H8. rewrite tsub_intro_co, !tsub_intro_tm in H8; auto. apply H8. econstructor; auto.
Qed.

Lemma rename_tpg_co : forall x y phi G b B,
  AnnTyping (x ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)) ->
  x `notin` fv_co_co_tm b -> x `notin` fv_co_co_tm B -> y `notin` dom G ->
  AnnTyping (y ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f y)) (open_tm_wrt_co B (g_Var_f y)).
Proof.
  intros. destruct (x == y). subst; auto.
  destruct (ctx_swap_co x y phi G) as [H3 H4]; eauto.
  pose proof (AnnTyping_weaken_mid (x ~ Co phi) (y ~ Co phi) G _ _ H H4) as H5.
  destruct phi as [a1 a2 A0].
  pose proof (AnnTyping_csubst (y ~ Co (Eq a1 a2 A0) ++ G) (g_Var_f y) a1 a2 A0 nil x _ _ H5) as H6.
  simpl in H6. rewrite !csub_intro_tm in H6; auto. apply H6.
  econstructor; eauto; simpl; fsetdec.
Qed.

Lemma rename_deq_co : forall x y phi G D g a b,
  AnnDefEq (x ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f x)) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)) ->
  x `notin` fv_co_co_co g -> x `notin` fv_co_co_tm a -> x `notin` fv_co_co_tm b -> y `notin` dom G ->
  x `notin` D ->
  AnnDefEq (y ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f y)) (open_tm_wrt_co a (g_Var_f y)) (open_tm_wrt_co b (g_Var_f y)).
Proof.
  intros. destruct (x == y). subst; auto.
  destruct (ctx_swap_co x y phi G) as [H5 H6]; eauto.
  pose proof (AnnDefEq_weaken_mid (x ~ Co phi) (y ~ Co phi) G _ _ _ _ H H6) as H7.
  destruct phi as [a1 a2 A0].
  pose proof (AnnDefEq_csubst (y ~ Co (Eq a1 a2 A0) ++ G) (g_Var_f y) a1 a2 A0 nil x _ _ _ _ H7) as H8.
  simpl in H8. rewrite csub_intro_co, !csub_intro_tm in H8; auto. apply H8.
  econstructor; eauto; simpl; fsetdec. auto.
Qed.

Lemma open_indep : forall x,
  (forall a k u, x `notin` fv_tm_tm_tm (open_tm_wrt_tm_rec k (a_Var_f x) a) ->
     open_tm_wrt_tm_rec k u a = open_tm_wrt_tm_rec k (a_Var_f x) a) /\
  (forall b k u, x `notin` fv_tm_tm_brs (open_brs_wrt_tm_rec k (a_Var_f x) b) ->
     open_brs_wrt_tm_rec k u b = open_brs_wrt_tm_rec k (a_Var_f x) b) /\
  (forall g k u, x `notin` fv_tm_tm_co (open_co_wrt_tm_rec k (a_Var_f x) g) ->
     open_co_wrt_tm_rec k u g = open_co_wrt_tm_rec k (a_Var_f x) g) /\
  (forall p k u, x `notin` fv_tm_tm_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) p) ->
     open_constraint_wrt_tm_rec k u p = open_constraint_wrt_tm_rec k (a_Var_f x) p).
Proof.
  intro x; apply syn_mutind; intros; simpl in *; destr_dec; simpl in *; try fsetdec; auto;
  f_equal; auto.
Qed.

Lemma rename_rho : forall rho x y a,
  RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  x `notin` fv_tm_tm_tm a -> y `notin` fv_tm_tm_tm a ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm a (a_Var_f y))).
Proof.
  intros. inversion H; subst; constructor; auto.
  match goal with H1 : x `notin` _ |- _ => rename H1 into Hx end.
  unfold open_tm_wrt_tm in *.
  rewrite (proj1 (erase_open_tm (a_Var_f y))). rewrite (proj1 (erase_open_tm (a_Var_f x))) in Hx.
  simpl in *.
  rewrite (proj1 (open_indep x)); auto.
  destruct (x == y). subst; auto.
  pose proof (proj1 (fv_open_tm_upper (a_Var_f x)) (erase_tm a) 0) as [Hu _].
  pose proof (proj1 fv_erase a).
  simpl in *. fsetdec.
Qed.

(* ---------------- J7 ---------------- *)

(** ** Uniqueness *)

Ltac uniq_use :=
  repeat match goal with
  | IH : forall A2, AnnTyping ?G ?a A2 -> ?A1 = A2, H : AnnTyping ?G ?a ?A |- _ =>
      lazymatch A with A1 => fail | _ => let E := fresh "E" in pose proof (IH _ H) as E; clear IH end
  | IH : forall D' a2 b2, AnnDefEq ?G D' ?g a2 b2 -> ?a1 = a2 /\ ?b1 = b2, H : AnnDefEq ?G _ ?g ?a ?b |- _ =>
      lazymatch constr:((a, b)) with (a1, b1) => fail | _ =>
        let E1 := fresh "E" in let E2 := fresh "E" in destruct (IH _ _ _ H) as [E1 E2]; clear IH end
  | IH : forall D' p2 q2, AnnIso ?G D' ?g p2 q2 -> ?p1 = p2 /\ ?q1 = q2, H : AnnIso ?G _ ?g ?p ?q |- _ =>
      lazymatch constr:((p, q)) with (p1, q1) => fail | _ =>
        let E1 := fresh "E" in let E2 := fresh "E" in destruct (IH _ _ _ H) as [E1 E2]; clear IH end
  end.

Ltac inj_open :=
  repeat match goal with
  | H : open_tm_wrt_tm ?B (a_Var_f ?x) = open_tm_wrt_tm ?B' (a_Var_f ?x) |- _ =>
      apply open_tm_tm_inj in H; [subst | auto | auto]
  | H : open_tm_wrt_co ?B (g_Var_f ?x) = open_tm_wrt_co ?B' (g_Var_f ?x) |- _ =>
      apply open_tm_co_inj in H; [subst | auto | auto]
  end.

Ltac eq_chain :=
  repeat match goal with
  | H1 : open_tm_wrt_tm ?B3 ?u = ?R, H2 : open_tm_wrt_tm ?B3' ?u = ?R |- _ =>
      lazymatch B3' with B3 => fail | _ =>
      assert (open_tm_wrt_tm B3 u = open_tm_wrt_tm B3' u) by congruence; clear H2 end
  | H1 : open_tm_wrt_co ?B3 ?u = ?R, H2 : open_tm_wrt_co ?B3' ?u = ?R |- _ =>
      lazymatch B3' with B3 => fail | _ =>
      assert (open_tm_wrt_co B3 u = open_tm_wrt_co B3' u) by congruence; clear H2 end
  end.

Ltac inj_ctor :=
  repeat match goal with
  | H : a_Pi _ _ _ = a_Pi _ _ _ |- _ => inversion H; subst; clear H
  | H : a_CPi _ _ = a_CPi _ _ |- _ => inversion H; subst; clear H
  | H : Eq _ _ _ = Eq _ _ _ |- _ => inversion H; subst; clear H
  | H : Tm _ = Tm _ |- _ => inversion H; subst; clear H
  | H : Co _ = Co _ |- _ => inversion H; subst; clear H
  end.

Lemma ann_unique :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A1, AnnTyping G a A1 -> forall A2, AnnTyping G a A2 -> A1 = A2) /\
  (forall G D g p1 q1, AnnIso G D g p1 q1 -> forall D' p2 q2, AnnIso G D' g p2 q2 -> p1 = p2 /\ q1 = q2) /\
  (forall G D g a1 b1, AnnDefEq G D g a1 b1 -> forall D' a2 b2, AnnDefEq G D' g a2 b2 -> a1 = a2 /\ b1 = b2) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto;
  match goal with H : _ |- _ => inversion H; subst; clear H end;
  uniq_use; subst; inj_ctor; auto.
  all: try (let x := fresh "x" in spec_fresh x; uniq_use; subst; inj_open; eq_chain; inj_open; subst; auto; fail).
  all: try match goal with H1 : binds _ _ ?G, H2 : binds _ _ ?G, Hc : AnnCtx ?G |- _ =>
         pose proof (binds_unique _ _ _ _ _ H1 H2 (AnnCtx_uniq _ Hc)); inj_ctor; auto end.
  all: try match goal with H1 : binds _ _ an_toplevel, H2 : binds _ _ an_toplevel |- _ =>
         apply toplevel_inv in H1; apply toplevel_inv in H2; intuition congruence end.
Qed.

Lemma AnnTyping_unique : forall G a A1 A2, AnnTyping G a A1 -> AnnTyping G a A2 -> A1 = A2.
Proof. intros. eapply (proj1 (proj2 ann_unique)); eassumption. Qed.
Lemma AnnDefEq_unique : forall G D D' g a1 b1 a2 b2, AnnDefEq G D g a1 b1 -> AnnDefEq G D' g a2 b2 ->
  a1 = a2 /\ b1 = b2.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 ann_unique)))); eassumption. Qed.
Lemma AnnIso_unique : forall G D D' g p1 q1 p2 q2, AnnIso G D g p1 q1 -> AnnIso G D' g p2 q2 ->
  p1 = p2 /\ q1 = q2.
Proof. intros. eapply (proj1 (proj2 (proj2 ann_unique))); eassumption. Qed.

(* ---------------- J8 ---------------- *)

(** ** Regularity *)

Lemma open_body_subst : forall G A B a x,
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star ->
  x `notin` fv_tm_tm_tm B -> AnnTyping G a A ->
  AnnTyping G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros. pose proof (AnnTyping_tsubst G a A nil x _ _ H H1). simpl in H2.
  rewrite tsub_intro_tm in H2; auto.
Qed.

Lemma open_body_csubst : forall G a b A1 B g c,
  AnnTyping (c ~ Co (Eq a b A1) ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star ->
  c `notin` fv_co_co_tm B -> AnnDefEq G (dom G) g a b ->
  AnnTyping G (open_tm_wrt_co B g) a_Star.
Proof.
  intros. pose proof (AnnTyping_csubst G g a b A1 nil c _ _ H H1). simpl in H2.
  rewrite csub_intro_tm in H2; auto.
Qed.

Lemma AnnTyping_regularity : forall G a A, AnnTyping G a A -> AnnTyping G A a_Star.
Proof.
  induction 1; try solve [econstructor; eauto | eauto using AnnCtx_binds_tm].
  all: match goal with
  | |- AnnTyping _ (open_tm_wrt_tm _ _) _ =>
    match goal with IH : AnnTyping _ (a_Pi _ _ _) a_Star |- _ =>
    destruct (inv_Pi _ _ _ _ _ IH) as (_ & _ & L & HL) end;
    let x := fresh "x" in spec_fresh x;
    eapply open_body_subst; eauto
  | |- AnnTyping _ (open_tm_wrt_co _ _) _ =>
    match goal with IH : AnnTyping _ (a_CPi _ _) a_Star |- _ =>
    destruct (inv_CPi _ _ _ _ IH) as (_ & _ & L & HL) end;
    let x := fresh "x" in spec_fresh x;
    eapply open_body_csubst; eauto
  | |- AnnTyping _ (a_Pi _ _ _) _ => apply_fresh An_Pi; eauto
  | |- AnnTyping _ (a_CPi _ _) _ => apply_fresh An_CPi; eauto
  | |- _ => rewrite <- (app_nil_r G); apply AnnTyping_weaken; auto; rewrite app_nil_r; auto
  end.
Qed.

Lemma refl_star : forall G D, AnnCtx G -> AnnDefEq G D (g_Refl a_Star) a_Star a_Star.
Proof. intros. eapply An_Refl. econstructor; eauto. Qed.

Lemma erase_coerce : forall G D a b A B, AnnTyping G a A -> AnnTyping G b B -> erase_tm A = erase_tm B ->
  AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B.
Proof.
  intros. eapply An_EraseEq; eauto using AnnTyping_regularity.
  apply refl_star; eauto.
Qed.

Lemma sym_star : forall G D g A B, AnnTyping G A a_Star -> AnnTyping G B a_Star -> AnnDefEq G D g A B ->
  AnnDefEq G D (g_Sym g) B A.
Proof.
  intros. eapply An_Sym; eauto. apply refl_star; eauto.
Qed.

Lemma trans_star : forall G D g1 g2 A B C, AnnTyping G A a_Star -> AnnTyping G B a_Star ->
  AnnDefEq G D g1 A B -> AnnDefEq G D g2 B C -> AnnDefEq G D (g_Trans g1 g2) A C.
Proof.
  intros. eapply An_Trans; eauto. apply refl_star; eauto.
Qed.

Definition deq_reg G a b := exists A B g', AnnTyping G a A /\ AnnTyping G b B /\ AnnDefEq G (dom G) g' A B.

Lemma notin_close_tm_tm : forall x a, x `notin` fv_tm_tm_tm (close_tm_wrt_tm x a).
Proof. intros. pose proof (proj1 (fv_close_tm x) a 0) as [H _]. unfold close_tm_wrt_tm. fsetdec. Qed.
Lemma notin_close_co_tm : forall x a, x `notin` fv_tm_tm_co (close_co_wrt_tm x a).
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_close_tm x))) a 0) as [H _]. unfold close_co_wrt_tm. fsetdec. Qed.
Lemma notin_close_tm_co : forall x a, x `notin` fv_co_co_tm (close_tm_wrt_co x a).
Proof. intros. pose proof (proj1 (fv_close_co x) a 0) as [_ H]. unfold close_tm_wrt_co. fsetdec. Qed.
Lemma notin_close_co_co : forall x a, x `notin` fv_co_co_co (close_co_wrt_co x a).
Proof. intros. pose proof (proj1 (proj2 (proj2 (fv_close_co x))) a 0) as [_ H]. unfold close_co_wrt_co. fsetdec. Qed.
#[export] Hint Resolve notin_close_tm_tm notin_close_co_tm notin_close_tm_co notin_close_co_co : core.

Lemma inv_Abs_full : forall G rho A a T, AnnTyping G (a_Abs rho A a) T ->
  exists L B, T = a_Pi rho A B /\ AnnTyping G A a_Star /\
    (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))).
Proof. intros. inversion H; subst. exists L, B. auto. Qed.

Lemma dflex_tm_cons : forall x A G D g a b, AnnDefEq (x ~ Tm A ++ G) D g a b ->
  AnnDefEq (x ~ Tm A ++ G) (dom G) g a b.
Proof.
  intros. eapply AnnDefEq_dflex; eauto. intros.
  destruct (binds_cons_inv _ _ _ _ _ H0) as [[? ?]|?]. discriminate. eapply binds_In; eauto.
Qed.

Lemma tsub_open_conv : forall y x B g, x `notin` fv_tm_tm_tm B -> x `notin` fv_tm_tm_co g ->
  tsub_tm (a_Var_f y) x (open_tm_wrt_tm B (a_Conv (a_Var_f x) g)) = open_tm_wrt_tm B (a_Conv (a_Var_f y) g).
Proof.
  intros. rewrite tsub_open_tm_tm by reflexivity. simpl.
  rewrite (proj1 (tsub_fresh _ _)) by auto. rewrite (proj1 (proj2 (proj2 (tsub_fresh _ _)))) by auto.
  destruct (x == x); congruence.
Qed.

Lemma absCong_reg : forall L G D rho g1 A1 b1 A2 b3 b2 B,
  AnnDefEq G D g1 A1 A2 ->
  (forall x, x `notin` L -> deq_reg (x ~ Tm A1 ++ G) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) ->
  (forall x, x `notin` L -> open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))) ->
  AnnTyping G A1 a_Star -> AnnTyping G A2 a_Star ->
  (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))) ->
  (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))) ->
  AnnTyping G (a_Abs rho A1 b2) B ->
  deq_reg G (a_Abs rho A1 b1) (a_Abs rho A2 b3).
Proof.
  intros L G D rho g1 A1 b1 A2 b3 b2 B Hg1 Hbody Heq HA1 HA2 Hr1 Hr3 Hb2.
  destruct (inv_Abs_full _ _ _ _ _ Hb2) as (L2 & B2 & ? & _ & Hb2x & Hr2). subst B.
  assert (HG : AnnCtx G) by eauto.
  destruct (atom_fresh (L \u L2 \u dom G \u fva_tm b1 \u fva_tm b2 \u fva_tm b3 \u fva_tm B2 \u fva_co g1
                         \u fva_tm A1 \u fva_tm A2)) as [x Fr].
  destruct (Hbody x ltac:(notin_from Fr)) as (T1 & T2 & h & HT1 & HT2 & Hh).
  assert (T2 = open_tm_wrt_tm B2 (a_Var_f x)) by (eapply AnnTyping_unique; eauto; apply Hb2x; notin_from Fr).
  subst T2.
  (* (a) *)
  assert (Ha : AnnTyping G (a_Abs rho A1 b1) (a_Pi rho A1 (close_tm_wrt_tm x T1))).
  { apply (An_Abs (L \u {{x}} \u dom G \u fva_tm b1)); [assumption | intros y Hy | intros y Hy].
    - eapply rename_tpg with (x := x); [ rewrite open_close_tm_tm_var; exact HT1 | auto | auto | notin_from Hy].
    - apply Hr1. notin_from Hy. }
  (* (b) *)
  assert (HxG : x `notin` dom G) by notin_from Fr.
  assert (Hc2 : AnnCtx (x ~ Tm A2 ++ G)) by (econstructor; eauto).
  assert (HA1' : AnnTyping (x ~ Tm A2 ++ G) A1 a_Star) by (apply AnnTyping_weaken; auto).
  assert (HA2' : AnnTyping (x ~ Tm A2 ++ G) A2 a_Star) by (apply AnnTyping_weaken; auto).
  assert (Hconv : AnnTyping (x ~ Tm A2 ++ G) (a_Conv (a_Var_f x) (g_Sym g1)) A1).
  { eapply An_Conv with (A := A2); [ | | exact HA1'].
    - econstructor; [auto | left; reflexivity].
    - apply sym_star; auto. eapply AnnDefEq_dom. apply AnnDefEq_weaken; auto. eapply AnnDefEq_dom; eauto. }
  destruct (atom_fresh (L2 \u {{x}} \u dom G \u fva_tm b2 \u fva_tm B2)) as [z Fz].
  assert (Hz : AnnTyping (z ~ Tm A1 ++ x ~ Tm A2 ++ G) (open_tm_wrt_tm b2 (a_Var_f z)) (open_tm_wrt_tm B2 (a_Var_f z))).
  { apply AnnTyping_weaken_mid with (F := z ~ Tm A1) (E := x ~ Tm A2) (G := G).
    - apply Hb2x. notin_from Fz.
    - econstructor; [auto | auto | ]. simpl. notin_from Fz. }
  pose proof (AnnTyping_tsubst (x ~ Tm A2 ++ G) _ _ nil z _ _ Hz Hconv) as Hs. simpl in Hs.
  rewrite !tsub_intro_tm in Hs by (apply notin_fva_tm_tm; notin_from Fz).
  rewrite <- Heq in Hs by notin_from Fr.
  set (X := open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))) in *.
  assert (Hb : AnnTyping G (a_Abs rho A2 b3) (a_Pi rho A2 (close_tm_wrt_tm x X))).
  { apply (An_Abs (L \u {{x}} \u dom G \u fva_tm b3)); [assumption | intros y Hy | intros y Hy].
    - eapply rename_tpg with (x := x); [ rewrite open_close_tm_tm_var; exact Hs | | auto | notin_from Hy].
      apply notin_fva_tm_tm; notin_from Fr.
    - apply Hr3. notin_from Hy. }
  (* (c) *)
  exists (a_Pi rho A1 (close_tm_wrt_tm x T1)), (a_Pi rho A2 (close_tm_wrt_tm x X)),
         (g_PiCong rho g1 (close_co_wrt_tm x h)).
  split; [exact Ha | split; [exact Hb | ]].
  apply (An_PiCong (L \u {{x}} \u dom G \u fva_tm B2 \u fva_co g1)) with (B2 := B2); [ | intros y Hy | intros y Hy | | | ].
  - eapply AnnDefEq_dom; eauto.
  - eapply rename_deq with (x := x); [ | auto | auto | | notin_from Hy].
    + rewrite open_close_co_tm_var, open_close_tm_tm_var. eapply dflex_tm_cons; eauto.
    + apply notin_fva_tm_tm; notin_from Fr.
  - unfold X. rewrite open_close_tm_tm. apply tsub_open_conv.
    apply notin_fva_tm_tm; notin_from Fr. simpl. apply notin_fva_co_tm; notin_from Fr.
  - eapply AnnTyping_regularity; eauto.
  - eapply AnnTyping_regularity; eauto.
  - eapply AnnTyping_regularity; eauto.
Qed.

Lemma inv_App : forall G b rho a T, AnnTyping G (a_App b rho a) T ->
  exists A B, T = open_tm_wrt_tm B a /\ AnnTyping G b (a_Pi rho A B) /\ AnnTyping G a A.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma inv_CApp : forall G a1 g T, AnnTyping G (a_CApp a1 g) T ->
  exists B a b A1, T = open_tm_wrt_co B g /\ AnnTyping G a1 (a_CPi (Eq a b A1) B) /\ AnnDefEq G (dom G) g a b.
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma inv_PropWff : forall G a b A, AnnPropWff G (Eq a b A) ->
  exists B, AnnTyping G a A /\ AnnTyping G b B /\ erase_tm A = erase_tm B.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma Pi_body_star : forall G rho A B T a, AnnTyping G (a_Pi rho A B) T -> AnnTyping G a A ->
  AnnTyping G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros. destruct (inv_Pi _ _ _ _ _ H) as (_ & _ & L & HL).
  let x := fresh "x" in spec_fresh x. eapply open_body_subst; eauto.
Qed.

Lemma CPi_body_star : forall G a b A1 B T g, AnnTyping G (a_CPi (Eq a b A1) B) T -> AnnDefEq G (dom G) g a b ->
  AnnTyping G (open_tm_wrt_co B g) a_Star.
Proof.
  intros. destruct (inv_CPi _ _ _ _ H) as (_ & _ & L & HL).
  let x := fresh "x" in spec_fresh x. eapply open_body_csubst; eauto.
Qed.

Lemma star_star : forall G, AnnCtx G -> AnnTyping G a_Star a_Star.
Proof. intros; constructor; auto. Qed.

Ltac reg_star :=
  match goal with |- deq_reg ?G _ _ =>
    exists a_Star, a_Star, (g_Refl a_Star); split; [|split; [| apply refl_star; eauto]] end.

Lemma ann_regularity :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p q, AnnIso G D g p q -> AnnPropWff G p /\ AnnPropWff G q) /\
  (forall G D g a b, AnnDefEq G D g a b -> deq_reg G a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; try exact I.
  (* PropCong *)
  - auto.
  (* CPiFst *)
  - destruct H as (T1 & T2 & g' & H1 & H2 & _).
    split; eapply inv_CPi; eauto.
  (* IsoSym *)
  - tauto.
  (* IsoConv *)
  - auto.
  (* Assn *)
  - pose proof (AnnCtx_binds_co _ a0 _ _ b0) as Hp.
    destruct (inv_PropWff _ _ _ _ Hp) as (B & Ha & Hb & He).
    exists A, B, (g_Refl2 A B (g_Refl a_Star)). split; auto. split; auto.
    eapply erase_coerce; eauto.
  (* Refl *)
  - exists A, A, (g_Refl A). split; auto. split; auto. econstructor. eapply AnnTyping_regularity; eauto.
  (* EraseEq *)
  - exists A, B, g. auto.
  (* Sym *)
  - exists A, B, (g_Sym g1). split; auto. split; auto.
    apply sym_star; eauto using AnnTyping_regularity.
  (* Trans *)
  - destruct H0 as (A1' & B & g' & Ha1 & Hb & Hg').
    assert (A1' = A1) by (eapply AnnTyping_unique; eauto). subst.
    exists A, B, (g_Trans g3 g'). split; auto. split; auto.
    eapply trans_star; eauto using AnnTyping_regularity.
  (* Beta *)
  - exists B0, B1, (g_Refl2 B0 B1 (g_Refl a_Star)). split; auto. split; auto.
    eapply erase_coerce; eauto.
  (* PiCong *)
  - reg_star; auto.
  (* AbsCong *)
  - eapply absCong_reg; eauto.
  (* AppCong *)
  - exists A, B, g3. auto.
  (* PiFst *)
  - destruct H as (T1 & T2 & h & HT1 & HT2 & Hh).
    destruct (inv_Pi _ _ _ _ _ HT1) as (_ & HA1 & _).
    destruct (inv_Pi _ _ _ _ _ HT2) as (_ & HA2 & _).
    reg_star; auto.
  (* PiSnd *)
  - destruct H as (T1 & T2 & h & HT1 & HT2 & Hh).
    reg_star; eapply Pi_body_star; eauto.
  (* CPiCong *)
  - reg_star; auto.
  (* CAbsCong *)
  - eexists; eexists; eexists; eauto.
  (* CAppCong *)
  - exists A, B, g4. auto.
  (* CPiSnd *)
  - destruct H as (T1 & T2 & h & HT1 & HT2 & Hh).
    reg_star; eapply CPi_body_star; eauto.
  (* Cast *)
  - destruct H0 as [_ Hq].
    destruct (inv_PropWff _ _ _ _ Hq) as (B' & Hb & Hb' & He).
    exists B, B', (g_Refl2 B B' (g_Refl a_Star)). split; auto. split; auto.
    eapply erase_coerce; eauto.
  (* IsoSnd *)
  - destruct H as [Hp Hq].
    destruct (inv_PropWff _ _ _ _ Hp) as (A' & Ha & _ & _).
    destruct (inv_PropWff _ _ _ _ Hq) as (B' & Hb & _ & _).
    reg_star; eapply AnnTyping_regularity; eauto.
Qed.

Lemma AnnDefEq_regularity : forall G D g a b, AnnDefEq G D g a b -> deq_reg G a b.
Proof. apply ann_regularity. Qed.
Lemma AnnIso_regularity : forall G D g p q, AnnIso G D g p q -> AnnPropWff G p /\ AnnPropWff G q.
Proof. apply ann_regularity. Qed.

(* ---------------- J9 ---------------- *)

(** * Type synthesis (with fuel) *)

Definition fresh_for (G : context) : atom := proj1_sig (atom_fresh (dom G)).
Lemma fresh_for_spec : forall G, fresh_for G `notin` dom G.
Proof. intros. unfold fresh_for. destruct (atom_fresh (dom G)); auto. Qed.

Fixpoint lookup_tm (x : atom) (G : context) : option tm :=
  match G with
  | nil => None
  | (y, Tm A) :: G' => if x == y then Some A else lookup_tm x G'
  | (y, Co _) :: G' => if x == y then None else lookup_tm x G'
  end.

Fixpoint lookup_co (x : atom) (G : context) : option constraint :=
  match G with
  | nil => None
  | (y, Co phi) :: G' => if x == y then Some phi else lookup_co x G'
  | (y, Tm _) :: G' => if x == y then None else lookup_co x G'
  end.

Lemma lookup_tm_binds : forall x G A, lookup_tm x G = Some A -> binds x (Tm A) G.
Proof.
  induction G as [|[y [B|phi]] G]; simpl; intros; try discriminate; destr_dec;
  try (inversion H; subst; left; reflexivity); try discriminate; right; apply IHG; auto.
Qed.

Lemma binds_lookup_tm : forall x G A, uniq G -> binds x (Tm A) G -> lookup_tm x G = Some A.
Proof.
  induction G as [|[y [B|phi]] G]; simpl; intros A Hu Hb; [inversion Hb| |];
  inversion Hu; subst; destruct Hb as [Hb|Hb]; try (inversion Hb; subst); destr_dec; auto;
  try congruence; try (subst; apply binds_In in Hb; contradiction).
Qed.

Lemma lookup_co_binds : forall x G phi, lookup_co x G = Some phi -> binds x (Co phi) G.
Proof.
  induction G as [|[y [B|psi]] G]; simpl; intros; try discriminate; destr_dec;
  try (inversion H; subst; left; reflexivity); try discriminate; right; apply IHG; auto.
Qed.

Lemma binds_lookup_co : forall x G phi, uniq G -> binds x (Co phi) G -> lookup_co x G = Some phi.
Proof.
  induction G as [|[y [B|psi]] G]; simpl; intros phi Hu Hb; [inversion Hb| |];
  inversion Hu; subst; destruct Hb as [Hb|Hb]; try (inversion Hb; subst); destr_dec; auto;
  try congruence; try (subst; apply binds_In in Hb; contradiction).
Qed.

Definition pi_cod (T : tm) : option (relflag * tm * tm) :=
  match T with a_Pi rho A B => Some (rho, A, B) | _ => None end.
Definition cpi_cod (T : tm) : option (constraint * tm) :=
  match T with a_CPi phi B => Some (phi, B) | _ => None end.

Fixpoint typeof (n : nat) (G : context) (a : tm) {struct n} : option tm :=
  match n with 0 => None | S n =>
  match a with
  | a_Star => Some a_Star
  | a_Var_f x => lookup_tm x G
  | a_Abs rho A b =>
      let x := fresh_for G in
      match typeof n (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) with
      | Some B => Some (a_Pi rho A (close_tm_wrt_tm x B))
      | None => None end
  | a_App b rho a =>
      match typeof n G b with
      | Some (a_Pi _ _ B) => Some (open_tm_wrt_tm B a)
      | _ => None end
  | a_Fam F => if F == Fix then Some FixTy else None
  | a_Pi _ _ _ => Some a_Star
  | a_Conv a g =>
      match endsof n G g with Some (_, B) => Some B | None => None end
  | a_CPi _ _ => Some a_Star
  | a_CAbs phi b =>
      let c := fresh_for G in
      match typeof n (c ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f c)) with
      | Some B => Some (a_CPi phi (close_tm_wrt_co c B))
      | None => None end
  | a_CApp a g =>
      match typeof n G a with
      | Some (a_CPi _ B) => Some (open_tm_wrt_co B g)
      | _ => None end
  | _ => None
  end end
with endsof (n : nat) (G : context) (g : co) {struct n} : option (tm * tm) :=
  match n with 0 => None | S n =>
  match g with
  | g_Var_f c => match lookup_co c G with Some (Eq a b _) => Some (a, b) | None => None end
  | g_Refl a => Some (a, a)
  | g_Refl2 a b _ => Some (a, b)
  | g_Beta a b => Some (a, b)
  | g_Sym g => match endsof n G g with Some (b, a) => Some (a, b) | None => None end
  | g_Trans g1 g2 =>
      match endsof n G g1, endsof n G g2 with
      | Some (a, _), Some (_, b) => Some (a, b)
      | _, _ => None end
  | g_PiCong rho g1 g2 =>
      match endsof n G g1 with
      | Some (A1, A2) =>
          let x := fresh_for G in
          match endsof n (x ~ Tm A1 ++ G) (open_co_wrt_tm g2 (a_Var_f x)) with
          | Some (B1, B2) =>
              Some (a_Pi rho A1 (close_tm_wrt_tm x B1),
                    a_Pi rho A2 (close_tm_wrt_tm x (open_tm_wrt_tm (close_tm_wrt_tm x B2)
                                                        (a_Conv (a_Var_f x) (g_Sym g1)))))
          | None => None end
      | None => None end
  | g_AbsCong rho g1 g2 =>
      match endsof n G g1 with
      | Some (A1, A2) =>
          let x := fresh_for G in
          match endsof n (x ~ Tm A1 ++ G) (open_co_wrt_tm g2 (a_Var_f x)) with
          | Some (b1, b2) =>
              Some (a_Abs rho A1 (close_tm_wrt_tm x b1),
                    a_Abs rho A2 (close_tm_wrt_tm x (open_tm_wrt_tm (close_tm_wrt_tm x b2)
                                                        (a_Conv (a_Var_f x) (g_Sym g1)))))
          | None => None end
      | None => None end
  | g_AppCong g1 rho g2 =>
      match endsof n G g1, endsof n G g2 with
      | Some (a1, b1), Some (a2, b2) => Some (a_App a1 rho a2, a_App b1 rho b2)
      | _, _ => None end
  | g_PiFst g =>
      match endsof n G g with
      | Some (a_Pi _ A1 _, a_Pi _ A2 _) => Some (A1, A2)
      | _ => None end
  | g_PiSnd g1 g2 =>
      match endsof n G g1, endsof n G g2 with
      | Some (a_Pi _ _ B1, a_Pi _ _ B2), Some (a1, a2) => Some (open_tm_wrt_tm B1 a1, open_tm_wrt_tm B2 a2)
      | _, _ => None end
  | g_CPiCong g1 g3 =>
      match isoends n G g1 with
      | Some (phi1, phi2) =>
          let c := fresh_for G in
          match endsof n (c ~ Co phi1 ++ G) (open_co_wrt_co g3 (g_Var_f c)) with
          | Some (B1, B2) =>
              Some (a_CPi phi1 (close_tm_wrt_co c B1),
                    a_CPi phi2 (close_tm_wrt_co c (open_tm_wrt_co (close_tm_wrt_co c B2)
                                                        (g_Cast (g_Var_f c) (g_Sym g1)))))
          | None => None end
      | None => None end
  | g_CAbsCong g1 g3 g4 =>
      match isoends n G g1 with
      | Some (phi1, phi2) =>
          let c := fresh_for G in
          match endsof n (c ~ Co phi1 ++ G) (open_co_wrt_co g3 (g_Var_f c)) with
          | Some (a1, a2) =>
              Some (a_CAbs phi1 (close_tm_wrt_co c a1),
                    a_CAbs phi2 (close_tm_wrt_co c (open_tm_wrt_co (close_tm_wrt_co c a2)
                                                        (g_Cast (g_Var_f c) (g_Sym g1)))))
          | None => None end
      | None => None end
  | g_CAppCong g g1 g2 =>
      match endsof n G g with
      | Some (a1, b1) => Some (a_CApp a1 g1, a_CApp b1 g2)
      | None => None end
  | g_CPiSnd g g1 g2 =>
      match endsof n G g with
      | Some (a_CPi _ B1, a_CPi _ B2) => Some (open_tm_wrt_co B1 g1, open_tm_wrt_co B2 g2)
      | _ => None end
  | g_Cast g1 g2 =>
      match isoends n G g2 with
      | Some (_, Eq b b' _) => Some (b, b')
      | None => None end
  | g_IsoSnd g =>
      match isoends n G g with
      | Some (Eq _ _ A, Eq _ _ B) => Some (A, B)
      | None => None end
  | _ => None
  end end
with isoends (n : nat) (G : context) (g : co) {struct n} : option (constraint * constraint) :=
  match n with 0 => None | S n =>
  match g with
  | g_EqCong g1 A g2 =>
      match endsof n G g1, endsof n G g2 with
      | Some (A1, A2), Some (B1, B2) => Some (Eq A1 B1 A, Eq A2 B2 A)
      | _, _ => None end
  | g_CPiFst g =>
      match endsof n G g with
      | Some (a_CPi phi1 _, a_CPi phi2 _) => Some (phi1, phi2)
      | _ => None end
  | g_Sym g => match isoends n G g with Some (p, q) => Some (q, p) | None => None end
  | g_IsoConv phi1 phi2 _ => Some (phi1, phi2)
  | _ => None
  end end.

(** ** spec *)

Lemma eq_rename_tm : forall B3 B2 g1 y x,
  open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  y `notin` fv_tm_tm_tm B3 -> y `notin` fv_tm_tm_tm B2 -> y `notin` fv_tm_tm_co g1 ->
  open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1)).
Proof.
  intros. apply (f_equal (tsub_tm (a_Var_f x) y)) in H.
  rewrite tsub_intro_tm in H by auto. rewrite tsub_open_conv in H by auto. auto.
Qed.

Lemma csub_open_cast : forall c' c B g, c `notin` fv_co_co_tm B -> c `notin` fv_co_co_co g ->
  csub_tm (g_Var_f c') c (open_tm_wrt_co B (g_Cast (g_Var_f c) g)) = open_tm_wrt_co B (g_Cast (g_Var_f c') g).
Proof.
  intros. rewrite csub_open_tm_co by reflexivity. simpl.
  rewrite (proj1 (csub_fresh _ _)) by auto. rewrite (proj1 (proj2 (proj2 (csub_fresh _ _)))) by auto.
  destruct (c == c); congruence.
Qed.

Lemma eq_rename_co : forall B3 B2 g1 y x,
  open_tm_wrt_co B3 (g_Var_f y) = open_tm_wrt_co B2 (g_Cast (g_Var_f y) (g_Sym g1)) ->
  y `notin` fv_co_co_tm B3 -> y `notin` fv_co_co_tm B2 -> y `notin` fv_co_co_co g1 ->
  open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 (g_Cast (g_Var_f x) (g_Sym g1)).
Proof.
  intros. apply (f_equal (csub_tm (g_Var_f x) y)) in H.
  rewrite csub_intro_tm in H by auto. rewrite csub_open_cast in H by auto. auto.
Qed.

Ltac size_tac :=
  simpl in *;
  repeat match goal with
  | |- context [size_tm (open_tm_wrt_tm _ (a_Var_f _))] => rewrite size_open_tm_tm
  | |- context [size_tm (open_tm_wrt_co _ (g_Var_f _))] => rewrite size_open_tm_co
  | |- context [size_co (open_co_wrt_tm _ (a_Var_f _))] => rewrite size_open_co_tm
  | |- context [size_co (open_co_wrt_co _ (g_Var_f _))] => rewrite size_open_co_co
  end; lia.

Ltac fvG H :=
  let h1 := fresh "Hfv" in
  first [ destruct (AnnTyping_fv _ _ _ H) as [h1 ?]
        | destruct (AnnDefEq_fv _ _ _ _ _ H) as (h1 & ? & ?) ].

Ltac use_IT IT := match goal with Ht : AnnTyping _ ?b _ |- context [typeof _ _ ?b] =>
  rewrite (IT _ _ _ Ht); [ | size_tac] end.
Ltac use_ID ID := match goal with Hd : AnnDefEq _ _ ?g _ _ |- context [endsof _ _ ?g] =>
  rewrite (ID _ _ _ _ _ Hd); [ | size_tac] end.
Ltac use_II II := match goal with Hd : AnnIso _ _ ?g _ _ |- context [isoends _ _ ?g] =>
  rewrite (II _ _ _ _ _ Hd); [ | size_tac] end.

Lemma typeof_spec : forall n,
  (forall G a A, AnnTyping G a A -> size_tm a <= n -> typeof n G a = Some A) /\
  (forall G D g a b, AnnDefEq G D g a b -> size_co g <= n -> endsof n G g = Some (a, b)) /\
  (forall G D g p q, AnnIso G D g p q -> size_co g <= n -> isoends n G g = Some (p, q)).
Proof.
  induction n.
  { pose proof size_pos as (P1 & _ & P3 & _).
    repeat split; intros; [specialize (P1 a) | specialize (P3 g) | specialize (P3 g)]; lia. }
  destruct IHn as (IT & ID & II).
  split; [|split].
  - intros G a A H Hs. pose proof H as H0. destruct H; simpl.
    + reflexivity.
    + apply binds_lookup_tm; auto.
    + reflexivity.
    + set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (AnnTyping_fv _ _ _ H0) as [_ HfB].
      destruct (atom_fresh (L \u fva_tm a \u fva_tm B \u dom G)) as [y Fy].
      rewrite (IT _ _ (open_tm_wrt_tm B (a_Var_f x))).
      * rewrite close_open_tm_tm; [reflexivity|]. apply notin_fva_tm_tm. unfold fva_tm in *. simpl in HfB. fsetdec.
      * eapply rename_tpg with (x := y); [apply H1; notin_from Fy | auto | auto | auto].
      * size_tac.
    + use_IT IT; reflexivity.
    + use_ID ID; reflexivity.
    + reflexivity.
    + set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (AnnTyping_fv _ _ _ H0) as [_ HfB].
      destruct (atom_fresh (L \u fva_tm a \u fva_tm B \u dom G)) as [y Fy].
      rewrite (IT _ _ (open_tm_wrt_co B (g_Var_f x))).
      * rewrite close_open_tm_co; [reflexivity|]. apply notin_fva_tm_co. unfold fva_tm in *. simpl in HfB. fsetdec.
      * eapply rename_tpg_co with (x := y); [apply H1; notin_from Fy | auto | auto | auto].
      * size_tac.
    + use_IT IT; reflexivity.
    + destruct (toplevel_inv _ _ _ H1) as (? & ? & ?); subst. destr_dec; congruence.
  - intros G D g t1 t2 H Hs. pose proof H as H0. destruct H; simpl.
    all: try (repeat use_ID ID; reflexivity).
    all: try (repeat use_II II; reflexivity).
    (* Assn *)
    + rewrite (binds_lookup_co c G (Eq a b A)); auto.
    (* PiCong *)
    + use_ID ID.
      set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (atom_fresh (L \u fva_co g2 \u fva_tm B1 \u fva_tm B2 \u fva_tm B3 \u fva_co g1 \u dom G)) as [y Fy].
      assert (Hbx : AnnDefEq ((x, Tm A1) :: G) D (open_co_wrt_tm g2 (a_Var_f x))
                      (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))).
      { eapply rename_deq with (x := y); [apply H1; notin_from Fy | auto | auto | auto | auto]. }
      simpl. rewrite (ID _ _ _ _ _ Hbx) by size_tac.
      destruct (AnnTyping_fv _ _ _ H3) as [F1 _]. destruct (AnnTyping_fv _ _ _ H4) as [F2 _].
      destruct (AnnTyping_fv _ _ _ H5) as [F3 _].
      unfold fva_tm in F1, F2, F3; simpl in F1, F2, F3.
      rewrite (close_open_tm_tm x B1) by fsetdec. rewrite (close_open_tm_tm x B2) by fsetdec.
      rewrite <- (eq_rename_tm B3 B2 g1 y x); [ | apply H2; notin_from Fy | auto | auto | auto].
      rewrite close_open_tm_tm by fsetdec. reflexivity.
    (* AbsCong *)
    + use_ID ID.
      set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (atom_fresh (L \u fva_co g2 \u fva_tm b1 \u fva_tm b2 \u fva_tm b3 \u fva_co g1 \u dom G)) as [y Fy].
      assert (Hbx : AnnDefEq ((x, Tm A1) :: G) D (open_co_wrt_tm g2 (a_Var_f x))
                      (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))).
      { eapply rename_deq with (x := y); [apply H1; notin_from Fy | auto | auto | auto | auto]. }
      simpl. rewrite (ID _ _ _ _ _ Hbx) by size_tac.
      destruct (AnnDefEq_fv _ _ _ _ _ H0) as (_ & F1 & F3). destruct (AnnTyping_fv _ _ _ H7) as [F2 _].
      unfold fva_tm in F1, F2, F3; simpl in F1, F2, F3.
      rewrite (close_open_tm_tm x b1) by fsetdec. rewrite (close_open_tm_tm x b2) by fsetdec.
      rewrite <- (eq_rename_tm b3 b2 g1 y x); [ | apply H2; notin_from Fy | auto | auto | auto].
      rewrite close_open_tm_tm by fsetdec. reflexivity.
    (* CPiCong *)
    + use_II II.
      set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (atom_fresh (L \u D \u fva_co g3 \u fva_tm B1 \u fva_tm B2 \u fva_tm B3 \u fva_co g1 \u dom G)) as [y Fy].
      assert (Hbx : AnnDefEq ((x, Co phi1) :: G) D (open_co_wrt_co g3 (g_Var_f x))
                      (open_tm_wrt_co B1 (g_Var_f x)) (open_tm_wrt_co B2 (g_Var_f x))).
      { eapply rename_deq_co with (x := y); [apply H1; notin_from Fy | auto | auto | auto | auto | notin_from Fy]. }
      simpl. rewrite (ID _ _ _ _ _ Hbx) by size_tac.
      destruct (AnnTyping_fv _ _ _ H3) as [F1 _]. destruct (AnnTyping_fv _ _ _ H5) as [F2 _].
      destruct (AnnTyping_fv _ _ _ H4) as [F3 _].
      unfold fva_tm in F1, F2, F3; simpl in F1, F2, F3.
      rewrite (close_open_tm_co x B1) by fsetdec. rewrite (close_open_tm_co x B2) by fsetdec.
      rewrite <- (eq_rename_co B3 B2 g1 y x); [ | apply H2; notin_from Fy | auto | auto | auto].
      rewrite close_open_tm_co by fsetdec. reflexivity.
    (* CAbsCong *)
    + use_II II.
      set (x := fresh_for G). pose proof (fresh_for_spec G) as Fx. fold x in Fx.
      destruct (atom_fresh (L \u D \u fva_co g3 \u fva_tm a1 \u fva_tm a2 \u fva_tm a3 \u fva_co g1 \u dom G)) as [y Fy].
      assert (Hbx : AnnDefEq ((x, Co phi1) :: G) D (open_co_wrt_co g3 (g_Var_f x))
                      (open_tm_wrt_co a1 (g_Var_f x)) (open_tm_wrt_co a2 (g_Var_f x))).
      { eapply rename_deq_co with (x := y); [apply H1; notin_from Fy | auto | auto | auto | auto | notin_from Fy]. }
      simpl. rewrite (ID _ _ _ _ _ Hbx) by size_tac.
      destruct (AnnTyping_fv _ _ _ H3) as [F1 _]. destruct (AnnTyping_fv _ _ _ H4) as [F2 _].
      destruct (AnnTyping_fv _ _ _ H5) as [F3 _].
      unfold fva_tm in F1, F2, F3; simpl in F1, F2, F3.
      rewrite (close_open_tm_co x a1) by fsetdec. rewrite (close_open_tm_co x a2) by fsetdec.
      rewrite <- (eq_rename_co a3 a2 g1 y x); [ | apply H2; notin_from Fy | auto | auto | auto].
      rewrite close_open_tm_co by fsetdec. reflexivity.
  - intros G D g t1 t2 H Hs. destruct H; simpl.
    all: repeat use_ID ID; repeat use_II II; reflexivity.
Qed.

Lemma typeof_correct : forall G a A, AnnTyping G a A -> typeof (size_tm a) G a = Some A.
Proof. intros. eapply typeof_spec; eauto. Qed.
Lemma endsof_correct : forall G D g a b, AnnDefEq G D g a b -> endsof (size_co g) G g = Some (a, b).
Proof. intros. eapply typeof_spec; eauto. Qed.

(* ---------------- J10 ---------------- *)

(** * Auxiliary decision procedures *)

Lemma value_rename : forall a x y, x `notin` fv_tm_tm_tm a ->
  Value (open_tm_wrt_tm a (a_Var_f x)) -> Value (open_tm_wrt_tm a (a_Var_f y)).
Proof.
  intros. rewrite <- (tsub_intro_tm (a_Var_f y) x a); auto.
  apply (proj2 (value_tsub (a_Var_f y) x ltac:(constructor))); auto.
Qed.

Lemma cvalue_rename : forall a x y, x `notin` fv_tm_tm_tm a ->
  CoercedValue (open_tm_wrt_tm a (a_Var_f x)) -> CoercedValue (open_tm_wrt_tm a (a_Var_f y)).
Proof.
  intros. rewrite <- (tsub_intro_tm (a_Var_f y) x a); auto.
  apply (proj1 (value_tsub (a_Var_f y) x ltac:(constructor))); auto.
Qed.

Lemma value_dec_aux : forall n,
  (forall a, size_tm a <= n -> {Value a} + {~ Value a}) *
  (forall a, size_tm a <= n -> {CoercedValue a} + {~ CoercedValue a}).
Proof.
  induction n.
  { split; intros a Hs; pose proof (proj1 size_pos a); lia. }
  destruct IHn as [IV ICV].
  assert (HV : forall a, size_tm a <= S n -> {Value a} + {~ Value a}).
  { intros a Hs. destruct a as [ | n0 | x0 | rho a1 a2 | rho a | a1 rho b | F | T | rho A B | a1 g | phi B | phi b | b | a1 g | | K | a1 brs ];
    try (right; intro H; inversion H; fail).
    - left; constructor.
    - destruct rho.
      + destruct (lc_tm_dec a1); [|right; intro H; inversion H; auto].
        destruct (lc_tm_dec (a_Abs Rel a1 a2)); [left; constructor; auto|right; intro H; inversion H; auto].
      + destruct (lc_tm_dec a1); [|right; intro H; inversion H; auto].
        destruct (atom_fresh (fva_tm a2)) as [x Fx].
        destruct (ICV (open_tm_wrt_tm a2 (a_Var_f x))) as [Hv|Hnv].
        { rewrite size_open_tm_tm. simpl in Hs. lia. }
        * left. apply (Value_AbsIrrel (fva_tm a2 \u {{x}})); auto.
          intros y Hy. eapply cvalue_rename; eauto.
        * right. intro H. inversion H; subst.
          destruct (atom_fresh (L \u fva_tm a2 \u {{x}})) as [y Fy].
          apply Hnv. eapply cvalue_rename with (x := y); [ | match goal with Hc : forall _, _ `notin` L -> _ |- _ => apply Hc end; notin_from Fy].
          apply notin_fva_tm_tm. notin_from Fy.
    - destruct rho.
      + destruct (lc_tm_dec (a_UAbs Rel a)); [left; constructor; auto|right; intro H; inversion H; auto].
      + destruct (atom_fresh (fva_tm a)) as [x Fx].
        destruct (IV (open_tm_wrt_tm a (a_Var_f x))) as [Hv|Hnv].
        { rewrite size_open_tm_tm. simpl in Hs. lia. }
        * left. apply (Value_UAbsIrrel (fva_tm a \u {{x}})); auto.
          intros y Hy. eapply value_rename; eauto.
        * right. intro H. inversion H; subst.
          destruct (atom_fresh (L \u fva_tm a \u {{x}})) as [y Fy].
          apply Hnv. eapply value_rename with (x := y); [ | match goal with Hc : forall _, _ `notin` L -> _ |- _ => apply Hc end; notin_from Fy].
          apply notin_fva_tm_tm. notin_from Fy.
    - destruct (lc_tm_dec A); [|right; intro H; inversion H; auto].
      destruct (lc_tm_dec (a_Pi rho A B)); [left; constructor; auto|right; intro H; inversion H; auto].
    - destruct (lc_constraint_dec phi); [|right; intro H; inversion H; auto].
      destruct (lc_tm_dec (a_CPi phi B)); [left; constructor; auto|right; intro H; inversion H; auto].
    - destruct (lc_constraint_dec phi); [|right; intro H; inversion H; auto].
      destruct (lc_tm_dec (a_CAbs phi b)); [left; constructor; auto|right; intro H; inversion H; auto].
    - destruct (lc_tm_dec (a_UCAbs b)); [left; constructor; auto|right; intro H; inversion H; auto]. }
  split; auto.
  intros a Hs. destruct a; try (destruct (HV _ Hs); [left; constructor; auto | right; intro H; inversion H; auto]; fail).
  destruct (lc_co_dec g) as [Hg|Hng];
    [| right; intro H; inversion H; subst; [match goal with Hv : Value (a_Conv _ _) |- _ => inversion Hv end | auto]].
  destruct (IV a ltac:(simpl in Hs; lia)) as [Hv|Hnv]; [left; apply CC; auto | ].
  right; intro H; inversion H; subst; [match goal with Hv : Value (a_Conv _ _) |- _ => inversion Hv end | auto].
Qed.

Lemma Value_dec : forall a, {Value a} + {~ Value a}.
Proof. intros. apply (fst (value_dec_aux (size_tm a))). auto. Qed.

Lemma Beta_dec : forall a b, {Beta a b} + {~ Beta a b}.
Proof.
  intros a b. destruct a; try (right; intro H; inversion H; fail).
  - (* App *)
    destruct a1; try (right; intro H; inversion H; fail).
    destruct (relflag_eq_dec rho0 rho); [subst|right; intro H; inversion H; subst; auto].
    destruct (lc_tm_dec a2); [|right; intro H; inversion H; subst; auto].
    destruct (Value_dec (a_UAbs rho a1)); [|right; intro H; inversion H; subst; auto].
    destruct (tm_eq_dec b (open_tm_wrt_tm a1 a2)); [subst; left; constructor; auto|right; intro H; inversion H; subst; auto].
  - (* Fam *)
    destruct (F == Fix); [subst|right; intro H; inversion H; subst; apply toplevel_er_inv in H1; intuition].
    destruct (tm_eq_dec b (erase_tm FixDef)); [subst|right; intro H; inversion H; subst; apply toplevel_er_inv in H1; intuition].
    left. econstructor. unfold toplevel, erase_sig, an_toplevel. simpl. left. reflexivity.
  - (* CApp *)
    destruct a; try (right; intro H; inversion H; fail).
    destruct g; try (right; intro H; inversion H; fail).
    destruct (lc_tm_dec (a_UCAbs a)); [|right; intro H; inversion H; subst; auto].
    destruct (tm_eq_dec b (open_tm_wrt_co a g_Triv)); [subst; left; constructor; auto|right; intro H; inversion H; subst; auto].
Qed.

Lemma RhoCheck_dec : forall rho x a, {RhoCheck rho x a} + {~ RhoCheck rho x a}.
Proof.
  intros. destruct rho. left; constructor; auto.
  destruct (AtomSetProperties.In_dec x (fv_tm_tm_tm a)).
  right; intro H; inversion H; auto. left; constructor; auto.
Qed.

(** ** The type of Fix *)

Lemma FixTy_typing : AnnTyping nil FixTy a_Star.
Proof.
  unfold FixTy.
  apply (An_Pi empty); [ | constructor; constructor].
  intros x _. unfold open_tm_wrt_tm. simpl.
  assert (C1 : AnnCtx (x ~ Tm a_Star)) by (econstructor; [constructor | constructor; constructor | simpl; fsetdec]).
  assert (Hx : AnnTyping (x ~ Tm a_Star) (a_Var_f x) a_Star) by (constructor; [auto | left; reflexivity]).
  assert (HP : AnnTyping (x ~ Tm a_Star) (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star).
  { apply (An_Pi {{x}}); [ | exact Hx].
    intros z Hz. unfold open_tm_wrt_tm. simpl.
    constructor; [econstructor; [exact C1 | exact Hx | simpl; fsetdec] | right; left; reflexivity]. }
  apply (An_Pi {{x}}); [ | exact HP].
  intros y Hy. unfold open_tm_wrt_tm. simpl.
  constructor; [econstructor; [exact C1 | exact HP | simpl; fsetdec] | right; left; reflexivity].
Qed.

(* ---------------- J11 ---------------- *)

(** * Helpers for the type checker *)

Lemma type_of_typeable : forall G a, (exists A, AnnTyping G a A) -> {A | AnnTyping G a A}.
Proof.
  intros G a H. destruct (typeof (size_tm a) G a) as [T|] eqn:E.
  - exists T. destruct H as [A HA]. rewrite (typeof_correct _ _ _ HA) in E. inversion E; subst; auto.
  - exfalso. destruct H as [A HA]. rewrite (typeof_correct _ _ _ HA) in E. discriminate.
Qed.

Lemma check_type : forall G a C, (exists A, AnnTyping G a A) -> {AnnTyping G a C} + {~ AnnTyping G a C}.
Proof.
  intros. destruct (type_of_typeable _ _ H) as [T HT].
  destruct (tm_eq_dec T C). subst; auto.
  right; intro. apply n. eapply AnnTyping_unique; eauto.
Qed.

Lemma typeable_l : forall G D g a b, AnnDefEq G D g a b -> exists A, AnnTyping G a A.
Proof. intros. destruct (AnnDefEq_regularity _ _ _ _ _ H) as (A & B & g' & ? & ? & ?). eauto. Qed.
Lemma typeable_r : forall G D g a b, AnnDefEq G D g a b -> exists A, AnnTyping G b A.
Proof. intros. destruct (AnnDefEq_regularity _ _ _ _ _ H) as (A & B & g' & ? & ? & ?). eauto. Qed.

Lemma app_typeable_dec : forall G a1 rho a2, (exists T, AnnTyping G a1 T) -> (exists T, AnnTyping G a2 T) ->
  {T | AnnTyping G (a_App a1 rho a2) T} + {forall T, ~ AnnTyping G (a_App a1 rho a2) T}.
Proof.
  intros. destruct (type_of_typeable _ _ H) as [T1 HT1]. destruct (type_of_typeable _ _ H0) as [T2 HT2].
  destruct T1 as [ | n0 | x0 | r0 A0 b0 | r0 b0 | a0 r0 b0 | F0 | T0 | rho0 T1_1 T1_2 | a0 g0 | phi0 B0 | phi0 b0 | b0 | a0 g0 | | K0 | a0 br0 ]; try (right; intros T HT; destruct (inv_App _ _ _ _ _ HT) as (A & B & _ & HA & _);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); discriminate).
  destruct (relflag_eq_dec rho0 rho); [subst|right; intros T HT; destruct (inv_App _ _ _ _ _ HT) as (A & B & _ & HA & _);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); congruence].
  destruct (tm_eq_dec T2 T1_1); [subst|right; intros T HT; destruct (inv_App _ _ _ _ _ HT) as (A & B & _ & HA & HB);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); inversion H1; subst;
                    pose proof (AnnTyping_unique _ _ _ _ HB HT2); congruence].
  left. eexists. econstructor; eauto.
Qed.

Lemma capp_typeable_dec : forall G D a1 g a b, (exists T, AnnTyping G a1 T) -> AnnDefEq G D g a b ->
  {T | AnnTyping G (a_CApp a1 g) T} + {forall T, ~ AnnTyping G (a_CApp a1 g) T}.
Proof.
  intros. destruct (type_of_typeable _ _ H) as [T1 HT1].
  destruct T1 as [ | n0 | x0 | r0 A0 b0 | r0 b0 | a0 r0 b0 | F0 | T0 | r0 A0 B0 | a0 g0 | phi B0 | phi0 b0 | b0 | a0 g0 | | K0 | a0 br0 ]; try (right; intros T HT; destruct (inv_CApp _ _ _ _ HT) as (B & a' & b' & A1 & _ & HA & _);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); discriminate).
  destruct phi as [a' b' A1].
  destruct (tm_eq_dec a' a); [subst|right; intros T HT; destruct (inv_CApp _ _ _ _ HT) as (B & a'' & b'' & A1' & _ & HA & Hg);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); inversion H1; subst;
                    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg H0); congruence].
  destruct (tm_eq_dec b' b); [subst|right; intros T HT; destruct (inv_CApp _ _ _ _ HT) as (B & a'' & b'' & A1' & _ & HA & Hg);
                    pose proof (AnnTyping_unique _ _ _ _ HA HT1); inversion H1; subst;
                    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg H0); congruence].
  left. eexists. econstructor; eauto. eapply AnnDefEq_dom; eauto.
Qed.

Lemma propwff_typeable_dec : forall G a b A, (exists T, AnnTyping G a T) -> (exists T, AnnTyping G b T) ->
  {AnnPropWff G (Eq a b A)} + {~ AnnPropWff G (Eq a b A)}.
Proof.
  intros. destruct (type_of_typeable _ _ H) as [T1 HT1]. destruct (type_of_typeable _ _ H0) as [T2 HT2].
  destruct (tm_eq_dec T1 A); [subst | right; intro Hp; destruct (inv_PropWff _ _ _ _ Hp) as (B & Ha & _);
     apply n; eapply AnnTyping_unique; eauto].
  destruct (tm_eq_dec (erase_tm A) (erase_tm T2)); [left; econstructor; eauto |].
  right; intro Hp; destruct (inv_PropWff _ _ _ _ Hp) as (B & _ & Hb & He).
  pose proof (AnnTyping_unique _ _ _ _ Hb HT2); subst; auto.
Qed.

Lemma appcong_exists : forall G D g1 a1 b1 g2 a2 b2 rho A B,
  AnnDefEq G D g1 a1 b1 -> AnnDefEq G D g2 a2 b2 ->
  AnnTyping G (a_App a1 rho a2) A -> AnnTyping G (a_App b1 rho b2) B ->
  exists g3, AnnDefEq G (dom G) g3 A B.
Proof.
  intros.
  destruct (AnnDefEq_regularity _ _ _ _ _ H) as (T1 & T2 & h & HT1 & HT2 & Hh).
  destruct (inv_App _ _ _ _ _ H1) as (A1' & B1' & ? & Ha1 & Ha2). subst A.
  destruct (inv_App _ _ _ _ _ H2) as (A2' & B2' & ? & Hb1 & Hb2). subst B.
  assert (T1 = a_Pi rho A1' B1') by (eapply AnnTyping_unique; eauto). subst.
  assert (T2 = a_Pi rho A2' B2') by (eapply AnnTyping_unique; eauto). subst.
  exists (g_PiSnd h g2). eapply An_PiSnd; eauto. eapply AnnDefEq_dom; eauto.
Qed.

Lemma cappcong_exists : forall G D g1 a1 b1 g2 a2 b2 g3 a3 b3 A B,
  AnnDefEq G D g1 a1 b1 -> AnnDefEq G (dom G) g2 a2 b2 -> AnnDefEq G (dom G) g3 a3 b3 ->
  AnnTyping G (a_CApp a1 g2) A -> AnnTyping G (a_CApp b1 g3) B ->
  exists g4, AnnDefEq G (dom G) g4 A B.
Proof.
  intros.
  destruct (AnnDefEq_regularity _ _ _ _ _ H) as (T1 & T2 & h & HT1 & HT2 & Hh).
  destruct (inv_CApp _ _ _ _ H2) as (B1' & a' & b' & A1' & ? & Ha1 & Hg2). subst A.
  destruct (inv_CApp _ _ _ _ H3) as (B2' & a'' & b'' & A2' & ? & Hb1 & Hg3). subst B.
  destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg2 H0). subst.
  destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg3 H1). subst.
  assert (T1 = a_CPi (Eq a2 b2 A1') B1') by (eapply AnnTyping_unique; eauto). subst.
  assert (T2 = a_CPi (Eq a3 b3 A2') B2') by (eapply AnnTyping_unique; eauto). subst.
  exists (g_CPiSnd h g2 g3). eapply An_CPiSnd; eauto.
Qed.

(** typing a body after substituting a converted variable *)
Lemma conv_body : forall L G D A1 A2 g1 b B y,
  AnnTyping G A1 a_Star -> AnnTyping G A2 a_Star -> AnnDefEq G D g1 A1 A2 ->
  (forall z, z `notin` L -> AnnTyping (z ~ Tm A1 ++ G) (open_tm_wrt_tm b (a_Var_f z)) (open_tm_wrt_tm B (a_Var_f z))) ->
  y `notin` dom G ->
  AnnTyping (y ~ Tm A2 ++ G) (open_tm_wrt_tm b (a_Conv (a_Var_f y) (g_Sym g1)))
                             (open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g1))).
Proof.
  intros L G D A1 A2 g1 b B y HA1 HA2 Hg1 Hb Hy.
  assert (HG : AnnCtx G) by eauto.
  assert (Hc2 : AnnCtx (y ~ Tm A2 ++ G)) by (econstructor; eauto).
  assert (HA1' : AnnTyping (y ~ Tm A2 ++ G) A1 a_Star) by (apply AnnTyping_weaken; auto).
  assert (HA2' : AnnTyping (y ~ Tm A2 ++ G) A2 a_Star) by (apply AnnTyping_weaken; auto).
  assert (Hconv : AnnTyping (y ~ Tm A2 ++ G) (a_Conv (a_Var_f y) (g_Sym g1)) A1).
  { eapply An_Conv with (A := A2); [ | | exact HA1'].
    - econstructor; [auto | left; reflexivity].
    - apply sym_star; auto. eapply AnnDefEq_dom. apply AnnDefEq_weaken; auto. eapply AnnDefEq_dom; eauto. }
  destruct (atom_fresh (L \u {{y}} \u dom G \u fva_tm b \u fva_tm B)) as [z Fz].
  assert (Hz : AnnTyping (z ~ Tm A1 ++ y ~ Tm A2 ++ G) (open_tm_wrt_tm b (a_Var_f z)) (open_tm_wrt_tm B (a_Var_f z))).
  { apply AnnTyping_weaken_mid with (F := z ~ Tm A1) (E := y ~ Tm A2) (G := G).
    - apply Hb. notin_from Fz.
    - econstructor; [auto | auto | ]. simpl. notin_from Fz. }
  pose proof (AnnTyping_tsubst (y ~ Tm A2 ++ G) _ _ nil z _ _ Hz Hconv) as Hs. simpl in Hs.
  rewrite !tsub_intro_tm in Hs by (apply notin_fva_tm_tm; notin_from Fz).
  exact Hs.
Qed.

Lemma cast_body : forall L G D phi1 phi2 g1 b B c,
  AnnIso G D g1 phi1 phi2 ->
  (forall z, z `notin` L -> AnnTyping (z ~ Co phi1 ++ G) (open_tm_wrt_co b (g_Var_f z)) (open_tm_wrt_co B (g_Var_f z))) ->
  c `notin` dom G ->
  AnnTyping (c ~ Co phi2 ++ G) (open_tm_wrt_co b (g_Cast (g_Var_f c) (g_Sym g1)))
                             (open_tm_wrt_co B (g_Cast (g_Var_f c) (g_Sym g1))).
Proof.
  intros L G D phi1 phi2 g1 b B c Hg1 Hb Hc.
  destruct (AnnIso_regularity _ _ _ _ _ Hg1) as [Hp1 Hp2].
  assert (HG : AnnCtx G) by eauto.
  assert (Hc2 : AnnCtx (c ~ Co phi2 ++ G)) by (econstructor; eauto).
  destruct phi1 as [a1 b1 A1]. destruct phi2 as [a2 b2 A2].
  assert (Hcast : AnnDefEq (c ~ Co (Eq a2 b2 A2) ++ G) (dom (c ~ Co (Eq a2 b2 A2) ++ G))
                    (g_Cast (g_Var_f c) (g_Sym g1)) a1 b1).
  { eapply An_Cast.
    - econstructor; [auto | left; reflexivity | simpl; fsetdec].
    - apply An_IsoSym. eapply AnnIso_dom. apply AnnIso_weaken; auto. eapply AnnIso_dom; eauto. }
  destruct (atom_fresh (L \u {{c}} \u dom G \u fva_tm b \u fva_tm B)) as [z Fz].
  assert (Hz : AnnTyping (z ~ Co (Eq a1 b1 A1) ++ c ~ Co (Eq a2 b2 A2) ++ G)
                 (open_tm_wrt_co b (g_Var_f z)) (open_tm_wrt_co B (g_Var_f z))).
  { apply AnnTyping_weaken_mid with (F := z ~ Co (Eq a1 b1 A1)) (E := c ~ Co (Eq a2 b2 A2)) (G := G).
    - apply Hb. notin_from Fz.
    - econstructor; [auto | apply AnnPropWff_weaken; auto | ]. simpl. notin_from Fz. }
  pose proof (AnnTyping_csubst (c ~ Co (Eq a2 b2 A2) ++ G) _ _ _ _ nil z _ _ Hz Hcast) as Hs. simpl in Hs.
  rewrite !csub_intro_tm in Hs by (apply notin_fva_tm_co; notin_from Fz).
  exact Hs.
Qed.

(* ---------------- J12 ---------------- *)

(** * The decision procedure *)

Definition TDec G a := ({A | AnnTyping G a A} + {forall A, ~ AnnTyping G a A})%type.
Definition DDec G D g := ({p : tm * tm | AnnDefEq G D g (fst p) (snd p)} + {forall a b, ~ AnnDefEq G D g a b})%type.
Definition IDec G D g := ({p : constraint * constraint | AnnIso G D g (fst p) (snd p)} + {forall p q, ~ AnnIso G D g p q})%type.
Definition PDec G phi := ({AnnPropWff G phi} + {~ AnnPropWff G phi})%type.

Record IHs (n : nat) : Type := mkIHs {
  ihT : forall G a, AnnCtx G -> size_tm a <= n -> TDec G a;
  ihD : forall G D g, AnnCtx G -> size_co g <= n -> DDec G D g;
  ihI : forall G D g, AnnCtx G -> size_co g <= n -> IDec G D g;
  ihP : forall G phi, AnnCtx G -> size_constraint phi <= n -> PDec G phi }.

Ltac nope := right; intros; intro; match goal with H : _ |- _ => inversion H; fail end.

(** ** typing *)

Lemma dec_Abs : forall n (ih : IHs n) G rho A b, AnnCtx G -> size_tm (a_Abs rho A b) <= S n ->
  TDec G (a_Abs rho A b).
Proof.
  intros n ih G rho A b HG Hs. simpl in Hs.
  destruct (ihT n ih G A HG ltac:(lia)) as [[TA HA]|HnA];
    [| right; intros T HT; apply inv_Abs in HT; eapply HnA; eauto].
  destruct (tm_eq_dec TA a_Star) as [->|Hne];
    [| right; intros T HT; apply inv_Abs in HT; apply Hne; eapply AnnTyping_unique; eauto].
  destruct (atom_fresh (dom G \u fva_tm b)) as [x Fx].
  assert (HG' : AnnCtx (x ~ Tm A ++ G)) by (econstructor; eauto; notin_from Fx).
  destruct (ihT n ih (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) HG' ltac:(rewrite size_open_tm_tm; lia))
    as [[Bx HB]|HnB].
  - destruct (RhoCheck_dec rho x (erase_tm (open_tm_wrt_tm b (a_Var_f x)))) as [Hr|Hnr].
    + left. exists (a_Pi rho A (close_tm_wrt_tm x Bx)).
      apply (An_Abs (dom G \u fva_tm b \u {{x}})); [assumption | intros y Hy | intros y Hy].
      * eapply rename_tpg with (x := x);
          [rewrite open_close_tm_tm_var; exact HB | apply notin_fva_tm_tm; notin_from Fx | auto | notin_from Hy].
      * eapply rename_rho with (x := x); [exact Hr | apply notin_fva_tm_tm; notin_from Fx | ].
        apply notin_fva_tm_tm; notin_from Hy.
    + right. intros T HT. destruct (inv_Abs_full _ _ _ _ _ HT) as (L & B & _ & _ & _ & Hr2).
      destruct (atom_fresh (L \u fva_tm b)) as [y Fy]. apply Hnr.
      eapply rename_rho with (x := y); [apply Hr2; notin_from Fy | | ];
        apply notin_fva_tm_tm; [notin_from Fy | notin_from Fx].
  - right. intros T HT. destruct (inv_Abs_full _ _ _ _ _ HT) as (L & B & _ & _ & Hb2 & _).
    destruct (atom_fresh (L \u fva_tm b \u fva_tm B \u dom G)) as [y Fy].
    apply (HnB (open_tm_wrt_tm B (a_Var_f x))).
    eapply rename_tpg with (x := y); [apply Hb2; notin_from Fy | | | notin_from Fx];
      apply notin_fva_tm_tm; notin_from Fy.
Qed.

Lemma dec_CAbs : forall n (ih : IHs n) G phi b, AnnCtx G -> size_tm (a_CAbs phi b) <= S n ->
  TDec G (a_CAbs phi b).
Proof.
  intros n ih G phi b HG Hs. simpl in Hs.
  destruct (ihP n ih G phi HG ltac:(lia)) as [Hp|Hnp];
    [| right; intros T HT; apply inv_CAbs in HT; auto].
  destruct (atom_fresh (dom G \u fva_tm b)) as [x Fx].
  assert (HG' : AnnCtx (x ~ Co phi ++ G)) by (econstructor; eauto; notin_from Fx).
  destruct (ihT n ih (x ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f x)) HG' ltac:(rewrite size_open_tm_co; lia))
    as [[Bx HB]|HnB].
  - left. exists (a_CPi phi (close_tm_wrt_co x Bx)).
    apply (An_CAbs (dom G \u fva_tm b \u {{x}})); [assumption | intros y Hy].
    eapply rename_tpg_co with (x := x);
      [rewrite open_close_tm_co_var; exact HB | apply notin_fva_tm_co; notin_from Fx | auto | notin_from Hy].
  - right. intros T HT. inversion HT; subst.
    destruct (atom_fresh (L \u fva_tm b \u fva_tm B \u dom G)) as [y Fy].
    apply (HnB (open_tm_wrt_co B (g_Var_f x))).
    eapply rename_tpg_co with (x := y); [ | | | notin_from Fx].
    + match goal with Hb : forall c, c `notin` L -> _ |- _ => apply Hb end. notin_from Fy.
    + apply notin_fva_tm_co; notin_from Fy.
    + apply notin_fva_tm_co; notin_from Fy.
Qed.

Lemma dec_Pi : forall n (ih : IHs n) G rho A B, AnnCtx G -> size_tm (a_Pi rho A B) <= S n ->
  TDec G (a_Pi rho A B).
Proof.
  intros n ih G rho A B HG Hs. simpl in Hs.
  destruct (ihT n ih G A HG ltac:(lia)) as [[TA HA]|HnA];
    [| right; intros T HT; destruct (inv_Pi _ _ _ _ _ HT) as (_ & HA & _); eapply HnA; eauto].
  destruct (tm_eq_dec TA a_Star) as [->|Hne];
    [| right; intros T HT; destruct (inv_Pi _ _ _ _ _ HT) as (_ & HA' & _);
       apply Hne; eapply AnnTyping_unique; eauto].
  destruct (atom_fresh (dom G \u fva_tm B)) as [x Fx].
  assert (HG' : AnnCtx (x ~ Tm A ++ G)) by (econstructor; eauto; notin_from Fx).
  destruct (ihT n ih (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) HG' ltac:(rewrite size_open_tm_tm; lia))
    as [[Bx HB]|HnB].
  - destruct (tm_eq_dec Bx a_Star) as [->|Hne].
    + left. exists a_Star.
      apply (An_Pi (dom G \u fva_tm B \u {{x}})); [intros y Hy | assumption].
      eapply rename_tpg with (x := x) (B := a_Star);
        [exact HB | apply notin_fva_tm_tm; notin_from Fx | simpl; auto | notin_from Hy].
    + right. intros T HT. destruct (inv_Pi _ _ _ _ _ HT) as (_ & _ & L & HL).
      destruct (atom_fresh (L \u fva_tm B \u dom G)) as [y Fy].
      apply Hne. eapply AnnTyping_unique; [exact HB | ].
      eapply rename_tpg with (x := y) (B := a_Star); [apply HL; notin_from Fy | | simpl; auto | notin_from Fx].
      apply notin_fva_tm_tm; notin_from Fy.
  - right. intros T HT. destruct (inv_Pi _ _ _ _ _ HT) as (_ & _ & L & HL).
    destruct (atom_fresh (L \u fva_tm B \u dom G)) as [y Fy].
    apply (HnB a_Star).
    eapply rename_tpg with (x := y) (B := a_Star); [apply HL; notin_from Fy | | simpl; auto | notin_from Fx].
    apply notin_fva_tm_tm; notin_from Fy.
Qed.

Lemma dec_CPi : forall n (ih : IHs n) G phi B, AnnCtx G -> size_tm (a_CPi phi B) <= S n ->
  TDec G (a_CPi phi B).
Proof.
  intros n ih G phi B HG Hs. simpl in Hs.
  destruct (ihP n ih G phi HG ltac:(lia)) as [Hp|Hnp];
    [| right; intros T HT; destruct (inv_CPi _ _ _ _ HT) as (_ & Hp & _); auto].
  destruct (atom_fresh (dom G \u fva_tm B)) as [x Fx].
  assert (HG' : AnnCtx (x ~ Co phi ++ G)) by (econstructor; eauto; notin_from Fx).
  destruct (ihT n ih (x ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f x)) HG' ltac:(rewrite size_open_tm_co; lia))
    as [[Bx HB]|HnB].
  - destruct (tm_eq_dec Bx a_Star) as [->|Hne].
    + left. exists a_Star.
      apply (An_CPi (dom G \u fva_tm B \u {{x}})); [assumption | intros y Hy].
      eapply rename_tpg_co with (x := x) (B := a_Star);
        [exact HB | apply notin_fva_tm_co; notin_from Fx | simpl; auto | notin_from Hy].
    + right. intros T HT. destruct (inv_CPi _ _ _ _ HT) as (_ & _ & L & HL).
      destruct (atom_fresh (L \u fva_tm B \u dom G)) as [y Fy].
      apply Hne. eapply AnnTyping_unique; [exact HB | ].
      eapply rename_tpg_co with (x := y) (B := a_Star); [apply HL; notin_from Fy | | simpl; auto | notin_from Fx].
      apply notin_fva_tm_co; notin_from Fy.
  - right. intros T HT. destruct (inv_CPi _ _ _ _ HT) as (_ & _ & L & HL).
    destruct (atom_fresh (L \u fva_tm B \u dom G)) as [y Fy].
    apply (HnB a_Star).
    eapply rename_tpg_co with (x := y) (B := a_Star); [apply HL; notin_from Fy | | simpl; auto | notin_from Fx].
    apply notin_fva_tm_co; notin_from Fy.
Qed.

Lemma dec_App : forall n (ih : IHs n) G b rho a, AnnCtx G -> size_tm (a_App b rho a) <= S n ->
  TDec G (a_App b rho a).
Proof.
  intros n ih G b rho a HG Hs. simpl in Hs.
  destruct (ihT n ih G b HG ltac:(lia)) as [[Tb Hb]|Hnb];
    [| right; intros T HT; destruct (inv_App _ _ _ _ _ HT) as (A & B & _ & H1 & _); eapply Hnb; eauto].
  destruct (ihT n ih G a HG ltac:(lia)) as [[Ta Ha]|Hna];
    [| right; intros T HT; destruct (inv_App _ _ _ _ _ HT) as (A & B & _ & _ & H2); eapply Hna; eauto].
  destruct (app_typeable_dec G b rho a (ex_intro _ _ Hb) (ex_intro _ _ Ha)) as [[T HT]|HnT];
    [left; exists T; exact HT | right; exact HnT].
Qed.

Lemma dec_Conv : forall n (ih : IHs n) G a g, AnnCtx G -> size_tm (a_Conv a g) <= S n ->
  TDec G (a_Conv a g).
Proof.
  intros n ih G a g HG Hs. simpl in Hs.
  destruct (ihT n ih G a HG ltac:(lia)) as [[Ta Ha]|Hna];
    [| right; intros T HT; inversion HT; subst; eapply Hna; eauto].
  destruct (ihD n ih G (dom G) g HG ltac:(lia)) as [[[A' B] Hg]|Hng];
    [| right; intros T HT; inversion HT; subst; eapply Hng; eauto].
  simpl in Hg.
  destruct (tm_eq_dec Ta A') as [<-|Hne];
    [| right; intros T HT; inversion HT; subst;
       match goal with H1 : AnnTyping G a ?A0, H2 : AnnDefEq G _ g ?A0 _ |- _ =>
         pose proof (AnnTyping_unique _ _ _ _ H1 Ha); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg); subst;
         auto end].
  destruct (check_type G B a_Star (typeable_r _ _ _ _ _ Hg)) as [HB|HnB].
  - left. exists B. econstructor; eauto.
  - right. intros T HT. inversion HT; subst.
    match goal with H2 : AnnDefEq G _ g _ T |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg); subst; auto end.
Qed.

Lemma dec_CApp : forall n (ih : IHs n) G a1 g, AnnCtx G -> size_tm (a_CApp a1 g) <= S n ->
  TDec G (a_CApp a1 g).
Proof.
  intros n ih G a1 g HG Hs. simpl in Hs.
  destruct (ihT n ih G a1 HG ltac:(lia)) as [[Ta Ha]|Hna];
    [| right; intros T HT; destruct (inv_CApp _ _ _ _ HT) as (B & a & b & A1 & _ & H1 & _); eapply Hna; eauto].
  destruct (ihD n ih G (dom G) g HG ltac:(lia)) as [[[a b] Hg]|Hng];
    [| right; intros T HT; destruct (inv_CApp _ _ _ _ HT) as (B & a & b & A1 & _ & _ & H2); eapply Hng; eauto].
  destruct (capp_typeable_dec G _ a1 g a b (ex_intro _ _ Ha) Hg) as [[T HT]|HnT];
    [left; exists T; exact HT | right; exact HnT].
Qed.

Lemma dec_tpg : forall n (ih : IHs n) G a, AnnCtx G -> size_tm a <= S n -> TDec G a.
Proof.
  intros n ih G a HG Hs.
  destruct a as [ | n0 | x | rho A b | rho b | b rho a | F | T | rho A B | a g | phi B | phi b | b | a1 g | | K | a brs ];
    try (nope; fail).
  - left. exists a_Star. constructor; auto.
  - destruct (lookup_tm x G) as [A|] eqn:E.
    + left. exists A. constructor; auto. apply lookup_tm_binds; auto.
    + right. intros A HA. inversion HA; subst. rewrite binds_lookup_tm with (A := A) in E; auto. discriminate.
  - eapply dec_Abs; eauto.
  - eapply dec_App; eauto.
  - destruct (F == Fix).
    + subst. left. exists FixTy. econstructor; eauto. left. reflexivity. apply FixTy_typing.
    + right. intros A HA. inversion HA; subst.
      match goal with Hb : binds _ _ an_toplevel |- _ => apply toplevel_inv in Hb; intuition end.
  - eapply dec_Pi; eauto.
  - eapply dec_Conv; eauto.
  - eapply dec_CPi; eauto.
  - eapply dec_CAbs; eauto.
  - eapply dec_CApp; eauto.
Qed.

Lemma dec_pw : forall n (ih : IHs n) G phi, AnnCtx G -> size_constraint phi <= S n -> PDec G phi.
Proof.
  intros n ih G [a b A] HG Hs. simpl in Hs.
  destruct (ihT n ih G a HG ltac:(lia)) as [[Ta Ha]|Hna];
    [| right; intro H; inversion H; subst; eapply Hna; eauto].
  destruct (ihT n ih G b HG ltac:(lia)) as [[Tb Hb]|Hnb];
    [| right; intro H; inversion H; subst; eapply Hnb; eauto].
  apply propwff_typeable_dec; eauto.
Qed.

(* ---------------- J13 ---------------- *)

(** ** instantiating cofinite premises at a given fresh variable *)

Lemma body_at_tm : forall L G A b B x,
  (forall z, z `notin` L -> AnnTyping (z ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f z)) (open_tm_wrt_tm B (a_Var_f z))) ->
  x `notin` dom G -> x `notin` fv_tm_tm_tm b -> x `notin` fv_tm_tm_tm B ->
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)).
Proof.
  intros. destruct (atom_fresh (L \u fva_tm b \u fva_tm B \u dom G)) as [z Fz].
  eapply rename_tpg with (x := z); [apply H; notin_from Fz | | | auto];
    apply notin_fva_tm_tm; notin_from Fz.
Qed.

Lemma body_at_co : forall L G phi b B x,
  (forall z, z `notin` L -> AnnTyping (z ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f z)) (open_tm_wrt_co B (g_Var_f z))) ->
  x `notin` dom G -> x `notin` fv_co_co_tm b -> x `notin` fv_co_co_tm B ->
  AnnTyping (x ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f x)) (open_tm_wrt_co B (g_Var_f x)).
Proof.
  intros. destruct (atom_fresh (L \u fva_tm b \u fva_tm B \u dom G)) as [z Fz].
  eapply rename_tpg_co with (x := z); [apply H; notin_from Fz | | | auto];
    apply notin_fva_tm_co; notin_from Fz.
Qed.

Lemma deq_body_at_tm : forall L G D A g a b x,
  (forall z, z `notin` L -> AnnDefEq (z ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f z))
                               (open_tm_wrt_tm a (a_Var_f z)) (open_tm_wrt_tm b (a_Var_f z))) ->
  x `notin` dom G -> x `notin` fv_tm_tm_co g -> x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm b ->
  AnnDefEq (x ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f x)) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm b (a_Var_f x)).
Proof.
  intros. destruct (atom_fresh (L \u fva_co g \u fva_tm a \u fva_tm b \u dom G)) as [z Fz].
  eapply rename_deq with (x := z); [apply H; notin_from Fz | | | | auto];
    first [apply notin_fva_tm_tm | apply notin_fva_co_tm]; notin_from Fz.
Qed.

Lemma deq_body_at_co : forall L G D phi g a b x,
  (forall z, z `notin` L -> AnnDefEq (z ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f z))
                               (open_tm_wrt_co a (g_Var_f z)) (open_tm_wrt_co b (g_Var_f z))) ->
  x `notin` dom G -> x `notin` fv_co_co_co g -> x `notin` fv_co_co_tm a -> x `notin` fv_co_co_tm b ->
  AnnDefEq (x ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f x)) (open_tm_wrt_co a (g_Var_f x)) (open_tm_wrt_co b (g_Var_f x)).
Proof.
  intros. destruct (atom_fresh (L \u D \u fva_co g \u fva_tm a \u fva_tm b \u dom G)) as [z Fz].
  eapply rename_deq_co with (x := z); [apply H; notin_from Fz | | | | auto | notin_from Fz];
    first [apply notin_fva_tm_co | apply notin_fva_co_co]; notin_from Fz.
Qed.

Lemma rho_at : forall L rho b x,
  (forall z, z `notin` L -> RhoCheck rho z (erase_tm (open_tm_wrt_tm b (a_Var_f z)))) ->
  x `notin` fv_tm_tm_tm b -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b (a_Var_f x))).
Proof.
  intros. destruct (atom_fresh (L \u fva_tm b)) as [z Fz].
  eapply rename_rho with (x := z); [apply H; notin_from Fz | | auto].
  apply notin_fva_tm_tm; notin_from Fz.
Qed.

Lemma tpg_fv_tm : forall G a A x, AnnTyping G a A -> x `notin` dom G -> x `notin` fv_tm_tm_tm a /\ x `notin` fv_tm_tm_tm A.
Proof. intros. destruct (AnnTyping_fv _ _ _ H). unfold fva_tm in *. split; fsetdec. Qed.
Lemma tpg_fv_co : forall G a A x, AnnTyping G a A -> x `notin` dom G -> x `notin` fv_co_co_tm a /\ x `notin` fv_co_co_tm A.
Proof. intros. destruct (AnnTyping_fv _ _ _ H). unfold fva_tm in *. split; fsetdec. Qed.
Lemma deq_fv_tm : forall G D g a b x, AnnDefEq G D g a b -> x `notin` dom G ->
  x `notin` fv_tm_tm_co g /\ x `notin` fv_tm_tm_tm a /\ x `notin` fv_tm_tm_tm b.
Proof. intros. destruct (AnnDefEq_fv _ _ _ _ _ H) as (? & ? & ?). unfold fva_tm, fva_co in *. repeat split; fsetdec. Qed.
Lemma deq_fv_co : forall G D g a b x, AnnDefEq G D g a b -> x `notin` dom G ->
  x `notin` fv_co_co_co g /\ x `notin` fv_co_co_tm a /\ x `notin` fv_co_co_tm b.
Proof. intros. destruct (AnnDefEq_fv _ _ _ _ _ H) as (? & ? & ?). unfold fva_tm, fva_co in *. repeat split; fsetdec. Qed.

Lemma ctx_cons_tm : forall G x A, AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G -> AnnCtx (x ~ Tm A ++ G).
Proof. intros; econstructor; eauto. Qed.
Lemma ctx_cons_co : forall G x phi, AnnCtx G -> AnnPropWff G phi -> x `notin` dom G -> AnnCtx (x ~ Co phi ++ G).
Proof. intros; econstructor; eauto. Qed.

(** typing of a body from a single instance *)
Lemma all_from_one_tm : forall G A b B x,
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) ->
  x `notin` fv_tm_tm_tm b -> x `notin` fv_tm_tm_tm B ->
  forall y, y `notin` dom G -> AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. eapply rename_tpg; eauto. Qed.

(* ---------------- J14 ---------------- *)

(** ** coercions: non-binding cases *)

Ltac inv_no Hn := right; intros ? ? Hd; inversion Hd; subst; eapply Hn; eauto.

Lemma dec_CVar : forall G D c, AnnCtx G -> DDec G D (g_Var_f c).
Proof.
  intros G D c HG.
  destruct (lookup_co c G) as [[a b A]|] eqn:E.
  - destruct (AtomSetProperties.In_dec c D) as [Hin|Hnin].
    + left. exists (a, b). simpl. econstructor; eauto. apply lookup_co_binds; eauto.
    + right. intros a' b' H. inversion H; subst. auto.
  - right. intros a' b' H. inversion H; subst.
    match goal with Hb : binds c (Co ?phi) G |- _ => rewrite (binds_lookup_co c G phi) in E; auto; discriminate end.
Qed.

Lemma inv_g_Beta : forall G D a1 a2 x y, AnnDefEq G D (g_Beta a1 a2) x y ->
  x = a1 /\ y = a2 /\ exists B0 B1, AnnTyping G a1 B0 /\ AnnTyping G a2 B1 /\ erase_tm B0 = erase_tm B1 /\
                                    Beta (erase_tm a1) (erase_tm a2).
Proof. intros. inversion H; subst. repeat split; eauto 10. Qed.

Lemma inv_g_Refl2 : forall G D a b g x y, AnnDefEq G D (g_Refl2 a b g) x y ->
  x = a /\ y = b /\ exists A B, AnnTyping G a A /\ AnnTyping G b B /\ erase_tm a = erase_tm b /\
                                AnnDefEq G (dom G) g A B.
Proof. intros. inversion H; subst. repeat split; eauto 10. Qed.

Lemma dec_Beta : forall n (ih : IHs n) G D a1 a2, AnnCtx G -> size_co (g_Beta a1 a2) <= S n -> DDec G D (g_Beta a1 a2).
Proof.
  intros n ih G D a1 a2 HG Hs. simpl in Hs.
  destruct (ihT n ih G a1 HG ltac:(lia)) as [[B0 H0]|Hn0];
    [| right; intros ? ? Hd; destruct (inv_g_Beta _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & ? & _); eapply Hn0; eauto].
  destruct (ihT n ih G a2 HG ltac:(lia)) as [[B1 H1]|Hn1];
    [| right; intros ? ? Hd; destruct (inv_g_Beta _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & _ & ? & _); eapply Hn1; eauto].
  destruct (tm_eq_dec (erase_tm B0) (erase_tm B1)) as [He|Hne].
  - destruct (Beta_dec (erase_tm a1) (erase_tm a2)) as [Hb|Hnb].
    + left. exists (a1, a2). simpl. econstructor; eauto.
    + right. intros ? ? Hd. destruct (inv_g_Beta _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & _ & _ & _ & ?); auto.
  - right. intros ? ? Hd. destruct (inv_g_Beta _ _ _ _ _ _ Hd) as (_ & _ & X & Y & Ha & Hb & He & _).
    apply Hne. rewrite <- (AnnTyping_unique _ _ _ _ Ha H0), <- (AnnTyping_unique _ _ _ _ Hb H1); auto.
Qed.

Lemma dec_Refl : forall n (ih : IHs n) G D a, AnnCtx G -> size_co (g_Refl a) <= S n -> DDec G D (g_Refl a).
Proof.
  intros n ih G D a HG Hs. simpl in Hs.
  destruct (ihT n ih G a HG ltac:(lia)) as [[A HA]|Hn]; [| right; intros ? ? Hd; inversion Hd; subst; eapply Hn; eauto].
  left. exists (a, a). simpl. econstructor; eauto.
Qed.

Lemma dec_Refl2 : forall n (ih : IHs n) G D a b g, AnnCtx G -> size_co (g_Refl2 a b g) <= S n ->
  DDec G D (g_Refl2 a b g).
Proof.
  intros n ih G D a b g HG Hs. simpl in Hs.
  destruct (ihT n ih G a HG ltac:(lia)) as [[A HA]|Hna];
    [| right; intros ? ? Hd; destruct (inv_g_Refl2 _ _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & ? & _); eapply Hna; eauto].
  destruct (ihT n ih G b HG ltac:(lia)) as [[B HB]|Hnb];
    [| right; intros ? ? Hd; destruct (inv_g_Refl2 _ _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & _ & ? & _); eapply Hnb; eauto].
  destruct (tm_eq_dec (erase_tm a) (erase_tm b)) as [He|Hne];
    [| right; intros ? ? Hd; destruct (inv_g_Refl2 _ _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & _ & _ & ? & _); auto].
  destruct (ihD n ih G (dom G) g HG ltac:(lia)) as [[[A' B'] Hg]|Hng];
    [| right; intros ? ? Hd; destruct (inv_g_Refl2 _ _ _ _ _ _ _ Hd) as (_ & _ & ? & ? & _ & _ & _ & ?); eapply Hng; eauto].
  simpl in Hg.
  assert (Hno : (A' <> A \/ B' <> B) -> forall x y, ~ AnnDefEq G D (g_Refl2 a b g) x y).
  { intros Hc ? ? Hd. destruct (inv_g_Refl2 _ _ _ _ _ _ _ Hd) as (_ & _ & X & Y & Ha & Hb & _ & Hg').
    pose proof (AnnTyping_unique _ _ _ _ Ha HA). pose proof (AnnTyping_unique _ _ _ _ Hb HB). subst.
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg' Hg). subst. tauto. }
  destruct (tm_eq_dec A' A) as [<-|Hne1]; [| right; apply Hno; auto].
  destruct (tm_eq_dec B' B) as [<-|Hne2]; [| right; apply Hno; auto].
  left. exists (a, b). simpl. econstructor; eauto.
Qed.

Lemma dec_Sym : forall n (ih : IHs n) G D g, AnnCtx G -> size_co (g_Sym g) <= S n -> DDec G D (g_Sym g).
Proof.
  intros n ih G D g HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[b a] Hg]|Hng]; [| inv_no Hng].
  simpl in Hg. left. exists (a, b). simpl.
  destruct (AnnDefEq_regularity _ _ _ _ _ Hg) as (B & A & g1 & HB & HA & Hg1).
  econstructor; eauto.
Qed.

Lemma dec_Trans : forall n (ih : IHs n) G D g1 g2, AnnCtx G -> size_co (g_Trans g1 g2) <= S n ->
  DDec G D (g_Trans g1 g2).
Proof.
  intros n ih G D g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[a a1] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihD n ih G D g2 HG ltac:(lia)) as [[[a1' b] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg1, Hg2.
  destruct (tm_eq_dec a1 a1') as [<-|Hne].
  - left. exists (a, b). simpl.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg1) as (A & A1 & g3 & HA & HA1 & Hg3).
    econstructor; eauto.
  - right; intros ? ? Hd; inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g1 _ ?m, H2 : AnnDefEq G D g2 ?m _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg2);
      subst; auto end.
Qed.

Lemma dec_AppCong : forall n (ih : IHs n) G D g1 rho g2, AnnCtx G -> size_co (g_AppCong g1 rho g2) <= S n ->
  DDec G D (g_AppCong g1 rho g2).
Proof.
  intros n ih G D g1 rho g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[a1 b1] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihD n ih G D g2 HG ltac:(lia)) as [[[a2 b2] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg1, Hg2.
  destruct (app_typeable_dec G a1 rho a2 (typeable_l _ _ _ _ _ Hg1) (typeable_l _ _ _ _ _ Hg2)) as [[A HA]|HnA].
  - destruct (app_typeable_dec G b1 rho b2 (typeable_r _ _ _ _ _ Hg1) (typeable_r _ _ _ _ _ Hg2)) as [[B HB]|HnB].
    + left. exists (a_App a1 rho a2, a_App b1 rho b2). simpl.
      destruct (appcong_exists _ _ _ _ _ _ _ _ _ _ _ Hg1 Hg2 HA HB) as [g3 Hg3].
      econstructor; eauto.
    + right; intros ? ? Hd; inversion Hd; subst.
      match goal with H1 : AnnDefEq G D g1 _ _, H2 : AnnDefEq G D g2 _ _ |- _ =>
        destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg2);
        subst end.
      eapply HnB; eauto.
  - right; intros ? ? Hd; inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g1 _ _, H2 : AnnDefEq G D g2 _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg2);
      subst end.
    eapply HnA; eauto.
Qed.

Lemma dec_PiFst : forall n (ih : IHs n) G D g, AnnCtx G -> size_co (g_PiFst g) <= S n -> DDec G D (g_PiFst g).
Proof.
  intros n ih G D g HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[T1 T2] Hg]|Hng]; [| inv_no Hng].
  simpl in Hg.
  assert (Hno : (forall rho A1 B1 A2 B2, T1 = a_Pi rho A1 B1 -> T2 = a_Pi rho A2 B2 -> False) ->
                forall a b, ~ AnnDefEq G D (g_PiFst g) a b).
  { intros Hc a b Hd. inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g _ _ |- _ => destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg) end.
    subst. eapply Hc; eauto. }
  destruct T1 as [ | | | | | | | | rho A1 B1 | | | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct T2 as [ | | | | | | | | rho' A2 B2 | | | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct (relflag_eq_dec rho rho') as [<-|Hne];
    [| right; apply Hno; intros; congruence].
  left. exists (A1, A2). simpl. econstructor; eauto.
Qed.

Lemma dec_PiSnd : forall n (ih : IHs n) G D g1 g2, AnnCtx G -> size_co (g_PiSnd g1 g2) <= S n ->
  DDec G D (g_PiSnd g1 g2).
Proof.
  intros n ih G D g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[T1 T2] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihD n ih G D g2 HG ltac:(lia)) as [[[a1 a2] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg1, Hg2.
  assert (Hno : (forall rho A1 B1 A2 B2, T1 = a_Pi rho A1 B1 -> T2 = a_Pi rho A2 B2 ->
                   AnnTyping G a1 A1 -> AnnTyping G a2 A2 -> False) ->
                forall a b, ~ AnnDefEq G D (g_PiSnd g1 g2) a b).
  { intros Hc a b Hd. inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g1 _ _, H2 : AnnDefEq G D g2 _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg2) end.
    subst. eapply Hc; eauto. }
  destruct T1 as [ | | | | | | | | rho A1 B1 | | | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct T2 as [ | | | | | | | | rho' A2 B2 | | | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct (relflag_eq_dec rho rho') as [<-|Hne];
    [| right; apply Hno; intros; congruence].
  destruct (check_type G a1 A1 (typeable_l _ _ _ _ _ Hg2)) as [HA1|HnA1];
    [| right; apply Hno; intros ? ? ? ? ? E1 E2 ? ?; inversion E1; subst; auto].
  destruct (check_type G a2 A2 (typeable_r _ _ _ _ _ Hg2)) as [HA2|HnA2];
    [| right; apply Hno; intros ? ? ? ? ? E1 E2 ? ?; inversion E2; subst; auto].
  left. exists (open_tm_wrt_tm B1 a1, open_tm_wrt_tm B2 a2). simpl. econstructor; eauto.
Qed.

Lemma dec_CAppCong : forall n (ih : IHs n) G D g g1 g2, AnnCtx G -> size_co (g_CAppCong g g1 g2) <= S n ->
  DDec G D (g_CAppCong g g1 g2).
Proof.
  intros n ih G D g g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[a1 b1] Hg]|Hng]; [| inv_no Hng].
  destruct (ihD n ih G (dom G) g1 HG ltac:(lia)) as [[[a2 b2] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihD n ih G (dom G) g2 HG ltac:(lia)) as [[[a3 b3] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg, Hg1, Hg2.
  destruct (capp_typeable_dec G _ a1 g1 a2 b2 (typeable_l _ _ _ _ _ Hg) Hg1) as [[A HA]|HnA].
  - destruct (capp_typeable_dec G _ b1 g2 a3 b3 (typeable_r _ _ _ _ _ Hg) Hg2) as [[B HB]|HnB].
    + left. exists (a_CApp a1 g1, a_CApp b1 g2). simpl.
      destruct (cappcong_exists _ _ _ _ _ _ _ _ _ _ _ _ _ Hg Hg1 Hg2 HA HB) as [g4 Hg4].
      econstructor; eauto.
    + right; intros ? ? Hd; inversion Hd; subst.
      match goal with H1 : AnnDefEq G D g _ _ |- _ =>
        destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg); subst end.
      eapply HnB; eauto.
  - right; intros ? ? Hd; inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg); subst end.
    eapply HnA; eauto.
Qed.

Lemma dec_CPiSnd : forall n (ih : IHs n) G D g g1 g2, AnnCtx G -> size_co (g_CPiSnd g g1 g2) <= S n ->
  DDec G D (g_CPiSnd g g1 g2).
Proof.
  intros n ih G D g g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[T1 T2] Hg]|Hng]; [| inv_no Hng].
  destruct (ihD n ih G (dom G) g1 HG ltac:(lia)) as [[[x1 x2] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihD n ih G (dom G) g2 HG ltac:(lia)) as [[[y1 y2] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg, Hg1, Hg2.
  assert (Hno : (forall a a' A B1 b b' B B2, T1 = a_CPi (Eq a a' A) B1 -> T2 = a_CPi (Eq b b' B) B2 ->
                   x1 = a -> x2 = a' -> y1 = b -> y2 = b' -> False) ->
                forall a b, ~ AnnDefEq G D (g_CPiSnd g g1 g2) a b).
  { intros Hc a b Hd. inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g _ _, H2 : AnnDefEq G _ g1 _ _, H3 : AnnDefEq G _ g2 _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg); destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg1);
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H3 Hg2) end.
    subst. eapply Hc; eauto. }
  destruct T1 as [ | | | | | | | | | | [a a' A] B1 | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct T2 as [ | | | | | | | | | | [b b' B] B2 | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct (tm_eq_dec x1 a); [subst|right; apply Hno; intros; congruence].
  destruct (tm_eq_dec x2 a'); [subst|right; apply Hno; intros; congruence].
  destruct (tm_eq_dec y1 b); [subst|right; apply Hno; intros; congruence].
  destruct (tm_eq_dec y2 b'); [subst|right; apply Hno; intros; congruence].
  left. exists (open_tm_wrt_co B1 g1, open_tm_wrt_co B2 g2). simpl. econstructor; eauto.
Qed.

Lemma dec_Cast : forall n (ih : IHs n) G D g1 g2, AnnCtx G -> size_co (g_Cast g1 g2) <= S n ->
  DDec G D (g_Cast g1 g2).
Proof.
  intros n ih G D g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[a a'] Hg1]|Hng1]; [| inv_no Hng1].
  destruct (ihI n ih G D g2 HG ltac:(lia)) as [[[[a0 a0' A] [b b' B]] Hg2]|Hng2]; [| inv_no Hng2].
  simpl in Hg1, Hg2.
  destruct (tm_eq_dec a0 a); [subst|].
  destruct (tm_eq_dec a0' a'); [subst|].
  - left. exists (b, b'). simpl. econstructor; eauto.
  - right; intros ? ? Hd; inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g1 _ _, H2 : AnnIso G D g2 _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnIso_unique _ _ _ _ _ _ _ _ H2 Hg2) end.
    subst. congruence.
  - right; intros ? ? Hd; inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g1 _ _, H2 : AnnIso G D g2 _ _ |- _ =>
      destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1); destruct (AnnIso_unique _ _ _ _ _ _ _ _ H2 Hg2) end.
    subst. congruence.
Qed.

Lemma dec_IsoSnd : forall n (ih : IHs n) G D g, AnnCtx G -> size_co (g_IsoSnd g) <= S n -> DDec G D (g_IsoSnd g).
Proof.
  intros n ih G D g HG Hs. simpl in Hs.
  destruct (ihI n ih G D g HG ltac:(lia)) as [[[[a a' A] [b b' B]] Hg]|Hng]; [| inv_no Hng].
  left. exists (A, B). simpl. econstructor; eauto.
Qed.

(* ---------------- J15 ---------------- *)

Lemma inv_g_PiCong : forall G D rho g1 g2 T1 T2, AnnDefEq G D (g_PiCong rho g1 g2) T1 T2 ->
  exists L A1 B1 A2 B3 B2, T1 = a_Pi rho A1 B1 /\ T2 = a_Pi rho A2 B3 /\ AnnDefEq G D g1 A1 A2 /\
   (forall x, x `notin` L -> AnnDefEq (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x))
                               (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x))) /\
   (forall x, x `notin` L -> open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))) /\
   AnnTyping G (a_Pi rho A1 B1) a_Star /\ AnnTyping G (a_Pi rho A1 B2) a_Star /\ AnnTyping G (a_Pi rho A2 B3) a_Star.
Proof. intros. inversion H; subst. exists L, A1, B1, A2, B3, B2. tauto. Qed.

Lemma inv_g_AbsCong : forall G D rho g1 g2 T1 T2, AnnDefEq G D (g_AbsCong rho g1 g2) T1 T2 ->
  exists L A1 b1 A2 b3 b2 B, T1 = a_Abs rho A1 b1 /\ T2 = a_Abs rho A2 b3 /\ AnnDefEq G D g1 A1 A2 /\
   (forall x, x `notin` L -> AnnDefEq (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x))
                               (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x))) /\
   (forall x, x `notin` L -> open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))) /\
   AnnTyping G A1 a_Star /\ AnnTyping G A2 a_Star /\
   (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b1 (a_Var_f x)))) /\
   (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))) /\
   AnnTyping G (a_Abs rho A1 b2) B.
Proof. intros. inversion H; subst. exists L, A1, b1, A2, b3, b2, B. tauto. Qed.

Lemma notin_Pi_tm : forall x rho A B, x `notin` fv_tm_tm_tm (a_Pi rho A B) -> x `notin` fv_tm_tm_tm B.
Proof. intros. simpl in H. fsetdec. Qed.
Lemma notin_Abs_tm : forall x rho A B, x `notin` fv_tm_tm_tm (a_Abs rho A B) -> x `notin` fv_tm_tm_tm B.
Proof. intros. simpl in H. fsetdec. Qed.

Lemma eq_close_conv : forall x y B2 g1, x `notin` fv_tm_tm_tm B2 -> x `notin` fv_tm_tm_co g1 ->
  open_tm_wrt_tm (close_tm_wrt_tm x (open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1)))) (a_Var_f y) =
  open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)).
Proof. intros. rewrite open_close_tm_tm. apply tsub_open_conv; auto. Qed.

Lemma dec_PiCong : forall n (ih : IHs n) G D rho g1 g2, AnnCtx G -> size_co (g_PiCong rho g1 g2) <= S n ->
  DDec G D (g_PiCong rho g1 g2).
Proof.
  intros n ih G D rho g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[A1 A2] Hg1]|Hng1];
    [| right; intros ? ? Hd; destruct (inv_g_PiCong _ _ _ _ _ _ _ Hd) as (? & ? & ? & ? & ? & ? & _ & _ & ? & _);
       eapply Hng1; eauto].
  simpl in Hg1.
  destruct (check_type G A1 a_Star (typeable_l _ _ _ _ _ Hg1)) as [HA1|HnA1];
    [| right; intros ? ? Hd; destruct (inv_g_PiCong _ _ _ _ _ _ _ Hd) as (L & A1' & B1' & A2' & B3' & B2' & _ & _ & Hg1' & _ & _ & HP1 & _ & _);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst;
       apply HnA1; eapply inv_Pi; eauto].
  destruct (check_type G A2 a_Star (typeable_r _ _ _ _ _ Hg1)) as [HA2|HnA2];
    [| right; intros ? ? Hd; destruct (inv_g_PiCong _ _ _ _ _ _ _ Hd) as (L & A1' & B1' & A2' & B3' & B2' & _ & _ & Hg1' & _ & _ & _ & _ & HP3);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst;
       apply HnA2; eapply inv_Pi; eauto].
  destruct (atom_fresh (dom G \u fva_co g1 \u fva_co g2)) as [x Fx].
  assert (HxG : x `notin` dom G) by notin_from Fx.
  pose proof (ctx_cons_tm G x A1 HG HA1 HxG) as HG'.
  (* the body, via the derivation *)
  assert (Hbody_of : forall T1 T2, AnnDefEq G D (g_PiCong rho g1 g2) T1 T2 ->
     exists B1' B2', T1 = a_Pi rho A1 B1' /\
       AnnDefEq (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm B1' (a_Var_f x)) (open_tm_wrt_tm B2' (a_Var_f x)) /\
       AnnTyping (x ~ Tm A1 ++ G) (open_tm_wrt_tm B1' (a_Var_f x)) a_Star /\
       AnnTyping (x ~ Tm A1 ++ G) (open_tm_wrt_tm B2' (a_Var_f x)) a_Star).
  { intros T1 T2 Hd. destruct (inv_g_PiCong _ _ _ _ _ _ _ Hd) as (L & A1' & B1' & A2' & B3' & B2' & -> & _ & Hg1' & Hb & _ & HP1 & HP2 & _).
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst.
    destruct (tpg_fv_tm _ _ _ x HP1 HxG) as [F1 _]. destruct (tpg_fv_tm _ _ _ x HP2 HxG) as [F2 _].
    apply notin_Pi_tm in F1. apply notin_Pi_tm in F2.
    exists B1', B2'. split; auto. split; [|split].
    - eapply deq_body_at_tm; eauto; apply notin_fva_co_tm; notin_from Fx.
    - destruct (inv_Pi _ _ _ _ _ HP1) as (_ & _ & L1 & HL1).
      eapply body_at_tm with (B := a_Star); eauto; simpl; auto.
    - destruct (inv_Pi _ _ _ _ _ HP2) as (_ & _ & L1 & HL1).
      eapply body_at_tm with (B := a_Star); eauto; simpl; auto. }
  destruct (ihD n ih (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x)) HG' ltac:(rewrite size_open_co_tm; lia))
    as [[[B1x B2x] Hb]|Hnb];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (? & ? & _ & Hb' & _); eapply Hnb; eauto].
  simpl in Hb.
  destruct (check_type _ B1x a_Star (typeable_l _ _ _ _ _ Hb)) as [HB1|HnB1];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (B1' & B2' & _ & Hb' & HT1 & _);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb); subst; auto].
  destruct (check_type _ B2x a_Star (typeable_r _ _ _ _ _ Hb)) as [HB2|HnB2];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (B1' & B2' & _ & Hb' & _ & HT2);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb); subst; auto].
  left. exists (a_Pi rho A1 (close_tm_wrt_tm x B1x),
                a_Pi rho A2 (close_tm_wrt_tm x (open_tm_wrt_tm (close_tm_wrt_tm x B2x) (a_Conv (a_Var_f x) (g_Sym g1))))).
  simpl.
  set (B1 := close_tm_wrt_tm x B1x) in *. set (B2 := close_tm_wrt_tm x B2x) in *.
  assert (E1 : open_tm_wrt_tm B1 (a_Var_f x) = B1x) by apply open_close_tm_tm_var.
  assert (E2 : open_tm_wrt_tm B2 (a_Var_f x) = B2x) by apply open_close_tm_tm_var.
  assert (N1 : x `notin` fv_tm_tm_tm B1) by apply notin_close_tm_tm.
  assert (N2 : x `notin` fv_tm_tm_tm B2) by apply notin_close_tm_tm.
  assert (Ng1 : x `notin` fv_tm_tm_co g1) by (apply notin_fva_co_tm; notin_from Fx).
  assert (Ng2 : x `notin` fv_tm_tm_co g2) by (apply notin_fva_co_tm; notin_from Fx).
  assert (HB1all : forall y, y `notin` dom G -> AnnTyping (y ~ Tm A1 ++ G) (open_tm_wrt_tm B1 (a_Var_f y)) a_Star).
  { intros. eapply rename_tpg with (x := x) (B := a_Star); [rewrite E1; exact HB1 | auto | simpl; auto | auto]. }
  assert (HB2all : forall y, y `notin` dom G -> AnnTyping (y ~ Tm A1 ++ G) (open_tm_wrt_tm B2 (a_Var_f y)) (open_tm_wrt_tm a_Star (a_Var_f y))).
  { intros. eapply rename_tpg with (x := x) (B := a_Star); [rewrite E2; exact HB2 | auto | simpl; auto | auto]. }
  apply (An_PiCong (dom G \u {{x}})) with (B2 := B2); [exact Hg1 | intros y Hy | intros y Hy | | | ].
  - eapply rename_deq with (x := x); [rewrite E1, E2; exact Hb | auto | auto | auto | notin_from Hy].
  - apply eq_close_conv; auto.
  - apply (An_Pi (dom G)); [intros y Hy; apply HB1all; auto | exact HA1].
  - apply (An_Pi (dom G)); [intros y Hy; apply HB2all; auto | exact HA1].
  - apply (An_Pi (dom G \u {{x}})); [intros y Hy | exact HA2].
    rewrite eq_close_conv by auto.
    pose proof (conv_body (dom G) G D A1 A2 g1 B2 a_Star y HA1 HA2 Hg1 HB2all ltac:(notin_from Hy)) as Hc.
    simpl in Hc. exact Hc.
Qed.

Lemma rho_close_conv : forall rho x b2 g1,
  RhoCheck rho x (erase_tm (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))) ->
  RhoCheck rho x (erase_tm (open_tm_wrt_tm (close_tm_wrt_tm x (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))) (a_Var_f x))).
Proof. intros. rewrite open_close_tm_tm_var. auto. Qed.

Lemma fv_close_conv : forall x b2 g1 y, y `notin` fv_tm_tm_tm b2 -> y `notin` fv_tm_tm_co g1 -> y <> x ->
  y `notin` fv_tm_tm_tm (close_tm_wrt_tm x (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)))).
Proof.
  intros. pose proof (proj1 (fv_close_tm x) (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))) 0) as [Hc _].
  pose proof (proj1 (fv_open_tm_upper (a_Conv (a_Var_f x) (g_Sym g1))) b2 0) as [Hu _].
  unfold close_tm_wrt_tm, open_tm_wrt_tm in *. simpl in *. fsetdec.
Qed.

Lemma dec_AbsCong : forall n (ih : IHs n) G D rho g1 g2, AnnCtx G -> size_co (g_AbsCong rho g1 g2) <= S n ->
  DDec G D (g_AbsCong rho g1 g2).
Proof.
  intros n ih G D rho g1 g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[A1 A2] Hg1]|Hng1];
    [| right; intros ? ? Hd; destruct (inv_g_AbsCong _ _ _ _ _ _ _ Hd) as (? & ? & ? & ? & ? & ? & ? & _ & _ & ? & _);
       eapply Hng1; eauto].
  simpl in Hg1.
  destruct (check_type G A1 a_Star (typeable_l _ _ _ _ _ Hg1)) as [HA1|HnA1];
    [| right; intros ? ? Hd; destruct (inv_g_AbsCong _ _ _ _ _ _ _ Hd) as (L & A1' & b1' & A2' & b3' & b2' & B' & _ & _ & Hg1' & _ & _ & HA1' & _);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst; auto].
  destruct (check_type G A2 a_Star (typeable_r _ _ _ _ _ Hg1)) as [HA2|HnA2];
    [| right; intros ? ? Hd; destruct (inv_g_AbsCong _ _ _ _ _ _ _ Hd) as (L & A1' & b1' & A2' & b3' & b2' & B' & _ & _ & Hg1' & _ & _ & _ & HA2' & _);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst; auto].
  destruct (atom_fresh (dom G \u fva_co g1 \u fva_co g2)) as [x Fx].
  assert (HxG : x `notin` dom G) by notin_from Fx.
  pose proof (ctx_cons_tm G x A1 HG HA1 HxG) as HG'.
  assert (Ng1 : x `notin` fv_tm_tm_co g1) by (apply notin_fva_co_tm; notin_from Fx).
  assert (Ng2 : x `notin` fv_tm_tm_co g2) by (apply notin_fva_co_tm; notin_from Fx).
  assert (Hbody_of : forall T1 T2, AnnDefEq G D (g_AbsCong rho g1 g2) T1 T2 ->
     exists b1' b2' b3' B', T1 = a_Abs rho A1 b1' /\ T2 = a_Abs rho A2 b3' /\
       AnnDefEq (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x)) (open_tm_wrt_tm b1' (a_Var_f x)) (open_tm_wrt_tm b2' (a_Var_f x)) /\
       x `notin` fv_tm_tm_tm b1' /\ x `notin` fv_tm_tm_tm b2' /\ x `notin` fv_tm_tm_tm b3' /\
       open_tm_wrt_tm b3' (a_Var_f x) = open_tm_wrt_tm b2' (a_Conv (a_Var_f x) (g_Sym g1)) /\
       RhoCheck rho x (erase_tm (open_tm_wrt_tm b1' (a_Var_f x))) /\
       RhoCheck rho x (erase_tm (open_tm_wrt_tm b3' (a_Var_f x))) /\
       AnnTyping G (a_Abs rho A1 b2') B').
  { intros T1 T2 Hd. pose proof Hd as Hd0.
    destruct (inv_g_AbsCong _ _ _ _ _ _ _ Hd) as (L & A1' & b1' & A2' & b3' & b2' & B' & -> & -> & Hg1' & Hb & He & _ & _ & Hr1 & Hr3 & HT2).
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst.
    destruct (deq_fv_tm _ _ _ _ _ x Hd0 HxG) as (_ & F1 & F3). simpl in F1, F3.
    destruct (tpg_fv_tm _ _ _ x HT2 HxG) as [F2 _]. simpl in F2.
    exists b1', b2', b3', B'. repeat split; auto; try fsetdec.
    - eapply deq_body_at_tm; eauto; fsetdec.
    - eapply eq_rename_tm with (y := proj1_sig (atom_fresh (L \u fva_tm b3' \u fva_tm b2' \u fva_co g1)));
        destruct (atom_fresh (L \u fva_tm b3' \u fva_tm b2' \u fva_co g1)) as [z Fz]; simpl;
        [apply He; notin_from Fz | apply notin_fva_tm_tm; notin_from Fz | apply notin_fva_tm_tm; notin_from Fz
        | apply notin_fva_co_tm; notin_from Fz].
    - eapply rho_at; eauto; fsetdec.
    - eapply rho_at; eauto; fsetdec. }
  destruct (ihD n ih (x ~ Tm A1 ++ G) D (open_co_wrt_tm g2 (a_Var_f x)) HG' ltac:(rewrite size_open_co_tm; lia))
    as [[[b1x b2x] Hb]|Hnb];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (? & ? & ? & ? & _ & _ & Hb' & _); eapply Hnb; eauto].
  simpl in Hb.
  set (b1 := close_tm_wrt_tm x b1x) in *. set (b2 := close_tm_wrt_tm x b2x) in *.
  assert (E1 : open_tm_wrt_tm b1 (a_Var_f x) = b1x) by apply open_close_tm_tm_var.
  assert (E2 : open_tm_wrt_tm b2 (a_Var_f x) = b2x) by apply open_close_tm_tm_var.
  assert (N1 : x `notin` fv_tm_tm_tm b1) by apply notin_close_tm_tm.
  assert (N2 : x `notin` fv_tm_tm_tm b2) by apply notin_close_tm_tm.
  (* uniqueness of the bodies from any derivation *)
  assert (Hsame : forall T1 T2, AnnDefEq G D (g_AbsCong rho g1 g2) T1 T2 ->
     exists b3' B', T1 = a_Abs rho A1 b1 /\ T2 = a_Abs rho A2 b3' /\
       open_tm_wrt_tm b3' (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1)) /\
       RhoCheck rho x (erase_tm b1x) /\
       RhoCheck rho x (erase_tm (open_tm_wrt_tm b3' (a_Var_f x))) /\
       AnnTyping G (a_Abs rho A1 b2) B').
  { intros T1 T2 Hd. destruct (Hbody_of _ _ Hd) as (b1' & b2' & b3' & B' & -> & -> & Hb' & F1 & F2 & F3 & He & Hr1 & Hr3 & HT).
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb) as [Q1 Q2].
    assert (Hq1 : b1' = b1) by (apply (open_tm_tm_inj x); auto; congruence).
    assert (Hq2 : b2' = b2) by (apply (open_tm_tm_inj x); auto; congruence).
    subst b1' b2'. exists b3', B'. repeat split; auto. rewrite <- Q1; auto. }
  destruct (RhoCheck_dec rho x (erase_tm b1x)) as [Hr1|Hnr1];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (? & ? & _ & _ & _ & ? & _); auto].
  destruct (RhoCheck_dec rho x (erase_tm (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))))) as [Hr3|Hnr3];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (b3' & ? & _ & _ & He & _ & Hr3' & _); rewrite He in Hr3'; auto].
  destruct (type_of_typeable _ b2x (typeable_r _ _ _ _ _ Hb)) as [T2x HT2x].
  destruct (RhoCheck_dec rho x (erase_tm b2x)) as [Hr2|Hnr2];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (b3' & B' & _ & _ & _ & _ & _ & HT);
       destruct (inv_Abs_full _ _ _ _ _ HT) as (L' & B'' & _ & _ & _ & Hr2'); apply Hnr2; rewrite <- E2;
       eapply rho_at; eauto].
  left. exists (a_Abs rho A1 b1,
                a_Abs rho A2 (close_tm_wrt_tm x (open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))))).
  simpl.
  apply (An_AbsCong (dom G \u {{x}} \u fva_tm b1 \u fva_tm b2 \u fva_co g1) G D rho g1 g2 A1 b1 A2 _ b2
                    (a_Pi rho A1 (close_tm_wrt_tm x T2x)));
    [exact Hg1 | intros y Hy | intros y Hy | exact HA1 | exact HA2 | intros y Hy | intros y Hy | ].
  - eapply rename_deq with (x := x); [rewrite E1, E2; exact Hb | auto | auto | auto | notin_from Hy].
  - apply eq_close_conv; auto.
  - eapply rename_rho with (x := x); [rewrite E1; exact Hr1 | auto | apply notin_fva_tm_tm; notin_from Hy].
  - eapply rename_rho with (x := x); [apply rho_close_conv; exact Hr3 | auto | ].
    apply fv_close_conv; [apply notin_fva_tm_tm; notin_from Hy | apply notin_fva_co_tm; notin_from Hy | ].
    apply not_eq_sym. apply neq_of_notin_singleton. notin_from Hy.
  - apply (An_Abs (dom G \u {{x}} \u fva_tm b2)); [exact HA1 | intros y Hy | intros y Hy].
    + eapply rename_tpg with (x := x); [rewrite E2, open_close_tm_tm_var; exact HT2x | auto | auto | notin_from Hy].
    + eapply rename_rho with (x := x); [rewrite E2; exact Hr2 | auto | apply notin_fva_tm_tm; notin_from Hy].
Qed.

(* ---------------- J16 ---------------- *)

Lemma inv_g_CPiCong : forall G D g1 g3 T1 T2, AnnDefEq G D (g_CPiCong g1 g3) T1 T2 ->
  exists L phi1 B1 phi2 B3 B2, T1 = a_CPi phi1 B1 /\ T2 = a_CPi phi2 B3 /\ AnnIso G D g1 phi1 phi2 /\
   (forall c, c `notin` L -> AnnDefEq (c ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f c))
                               (open_tm_wrt_co B1 (g_Var_f c)) (open_tm_wrt_co B2 (g_Var_f c))) /\
   (forall c, c `notin` L -> open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) /\
   AnnTyping G (a_CPi phi1 B1) a_Star /\ AnnTyping G (a_CPi phi2 B3) a_Star /\ AnnTyping G (a_CPi phi1 B2) a_Star.
Proof. intros. inversion H; subst. exists L, phi1, B1, phi2, B3, B2. tauto. Qed.

Lemma inv_g_CAbsCong : forall G D g1 g3 g4 T1 T2, AnnDefEq G D (g_CAbsCong g1 g3 g4) T1 T2 ->
  exists L phi1 a1 phi2 a3 a2 B1 B B2, T1 = a_CAbs phi1 a1 /\ T2 = a_CAbs phi2 a3 /\ AnnIso G D g1 phi1 phi2 /\
   (forall c, c `notin` L -> AnnDefEq (c ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f c))
                               (open_tm_wrt_co a1 (g_Var_f c)) (open_tm_wrt_co a2 (g_Var_f c))) /\
   (forall c, c `notin` L -> open_tm_wrt_co a3 (g_Var_f c) = open_tm_wrt_co a2 (g_Cast (g_Var_f c) (g_Sym g1))) /\
   AnnTyping G (a_CAbs phi1 a1) (a_CPi phi1 B1) /\ AnnTyping G (a_CAbs phi1 a2) B /\
   AnnTyping G (a_CAbs phi2 a3) (a_CPi phi2 B2) /\ AnnDefEq G (dom G) g4 (a_CPi phi1 B1) (a_CPi phi2 B2).
Proof. intros. inversion H; subst. exists L, phi1, a1, phi2, a3, a2, B1, B, B2. tauto. Qed.

Lemma notin_CPi_co : forall x phi B, x `notin` fv_co_co_tm (a_CPi phi B) -> x `notin` fv_co_co_tm B.
Proof. intros. simpl in H. fsetdec. Qed.
Lemma notin_CAbs_co : forall x phi B, x `notin` fv_co_co_tm (a_CAbs phi B) -> x `notin` fv_co_co_tm B.
Proof. intros. simpl in H. fsetdec. Qed.

Lemma eq_close_cast : forall c y B2 g1, c `notin` fv_co_co_tm B2 -> c `notin` fv_co_co_co g1 ->
  open_tm_wrt_co (close_tm_wrt_co c (open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1)))) (g_Var_f y) =
  open_tm_wrt_co B2 (g_Cast (g_Var_f y) (g_Sym g1)).
Proof. intros. rewrite open_close_tm_co. apply csub_open_cast; auto. Qed.

Lemma dec_CPiCong : forall n (ih : IHs n) G D g1 g3, AnnCtx G -> size_co (g_CPiCong g1 g3) <= S n ->
  DDec G D (g_CPiCong g1 g3).
Proof.
  intros n ih G D g1 g3 HG Hs. simpl in Hs.
  destruct (ihI n ih G D g1 HG ltac:(lia)) as [[[phi1 phi2] Hg1]|Hng1];
    [| right; intros ? ? Hd; destruct (inv_g_CPiCong _ _ _ _ _ _ Hd) as (? & ? & ? & ? & ? & ? & _ & _ & ? & _);
       eapply Hng1; eauto].
  simpl in Hg1. destruct (AnnIso_regularity _ _ _ _ _ Hg1) as [Hp1 Hp2].
  destruct (atom_fresh (dom G \u fva_co g1 \u fva_co g3 \u D)) as [x Fx].
  assert (HxG : x `notin` dom G) by notin_from Fx.
  assert (HxD : x `notin` D) by notin_from Fx.
  pose proof (ctx_cons_co G x phi1 HG Hp1 HxG) as HG'.
  assert (Ng1 : x `notin` fv_co_co_co g1) by (apply notin_fva_co_co; notin_from Fx).
  assert (Ng3 : x `notin` fv_co_co_co g3) by (apply notin_fva_co_co; notin_from Fx).
  assert (Hbody_of : forall T1 T2, AnnDefEq G D (g_CPiCong g1 g3) T1 T2 ->
     exists B1' B2', T1 = a_CPi phi1 B1' /\
       AnnDefEq (x ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co B1' (g_Var_f x)) (open_tm_wrt_co B2' (g_Var_f x)) /\
       AnnTyping (x ~ Co phi1 ++ G) (open_tm_wrt_co B1' (g_Var_f x)) a_Star /\
       AnnTyping (x ~ Co phi1 ++ G) (open_tm_wrt_co B2' (g_Var_f x)) a_Star).
  { intros T1 T2 Hd. destruct (inv_g_CPiCong _ _ _ _ _ _ Hd) as (L & phi1' & B1' & phi2' & B3' & B2' & -> & _ & Hg1' & Hb & _ & HP1 & _ & HP2).
    destruct (AnnIso_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst.
    destruct (tpg_fv_co _ _ _ x HP1 HxG) as [F1 _]. destruct (tpg_fv_co _ _ _ x HP2 HxG) as [F2 _].
    apply notin_CPi_co in F1. apply notin_CPi_co in F2.
    exists B1', B2'. split; auto. split; [|split].
    - eapply deq_body_at_co; eauto.
    - destruct (inv_CPi _ _ _ _ HP1) as (_ & _ & L1 & HL1).
      eapply body_at_co with (B := a_Star); eauto; simpl; auto.
    - destruct (inv_CPi _ _ _ _ HP2) as (_ & _ & L1 & HL1).
      eapply body_at_co with (B := a_Star); eauto; simpl; auto. }
  destruct (ihD n ih (x ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f x)) HG' ltac:(rewrite size_open_co_co; lia))
    as [[[B1x B2x] Hb]|Hnb];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (? & ? & _ & Hb' & _); eapply Hnb; eauto].
  simpl in Hb.
  destruct (check_type _ B1x a_Star (typeable_l _ _ _ _ _ Hb)) as [HB1|HnB1];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (B1' & B2' & _ & Hb' & HT1 & _);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb); subst; auto].
  destruct (check_type _ B2x a_Star (typeable_r _ _ _ _ _ Hb)) as [HB2|HnB2];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (B1' & B2' & _ & Hb' & _ & HT2);
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb); subst; auto].
  left. exists (a_CPi phi1 (close_tm_wrt_co x B1x),
                a_CPi phi2 (close_tm_wrt_co x (open_tm_wrt_co (close_tm_wrt_co x B2x) (g_Cast (g_Var_f x) (g_Sym g1))))).
  simpl.
  set (B1 := close_tm_wrt_co x B1x) in *. set (B2 := close_tm_wrt_co x B2x) in *.
  assert (E1 : open_tm_wrt_co B1 (g_Var_f x) = B1x) by apply open_close_tm_co_var.
  assert (E2 : open_tm_wrt_co B2 (g_Var_f x) = B2x) by apply open_close_tm_co_var.
  assert (N1 : x `notin` fv_co_co_tm B1) by apply notin_close_tm_co.
  assert (N2 : x `notin` fv_co_co_tm B2) by apply notin_close_tm_co.
  assert (HB1all : forall y, y `notin` dom G -> AnnTyping (y ~ Co phi1 ++ G) (open_tm_wrt_co B1 (g_Var_f y)) a_Star).
  { intros. eapply rename_tpg_co with (x := x) (B := a_Star); [rewrite E1; exact HB1 | auto | simpl; auto | auto]. }
  assert (HB2all : forall y, y `notin` dom G -> AnnTyping (y ~ Co phi1 ++ G) (open_tm_wrt_co B2 (g_Var_f y)) (open_tm_wrt_co a_Star (g_Var_f y))).
  { intros. eapply rename_tpg_co with (x := x) (B := a_Star); [rewrite E2; exact HB2 | auto | simpl; auto | auto]. }
  apply (An_CPiCong (dom G \u {{x}})) with (B2 := B2); [exact Hg1 | intros y Hy | intros y Hy | | | ].
  - eapply rename_deq_co with (x := x); [rewrite E1, E2; exact Hb | auto | auto | auto | notin_from Hy | auto].
  - apply eq_close_cast; auto.
  - apply (An_CPi (dom G)); [exact Hp1 | intros y Hy; apply HB1all; auto].
  - apply (An_CPi (dom G \u {{x}})); [exact Hp2 | intros y Hy].
    rewrite eq_close_cast by auto.
    pose proof (cast_body (dom G) G D phi1 phi2 g1 B2 a_Star y Hg1 HB2all ltac:(notin_from Hy)) as Hc.
    simpl in Hc. exact Hc.
  - apply (An_CPi (dom G)); [exact Hp1 | intros y Hy; apply HB2all; auto].
Qed.

Lemma fv_close_cast : forall x a2 g1 y, y `notin` fv_co_co_tm a2 -> y `notin` fv_co_co_co g1 -> y <> x ->
  y `notin` fv_co_co_tm (close_tm_wrt_co x (open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1)))).
Proof.
  intros. pose proof (proj1 (fv_close_co x) (open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))) 0) as [_ Hc].
  pose proof (proj1 (fv_open_co_upper (g_Cast (g_Var_f x) (g_Sym g1))) a2 0) as [_ Hu].
  unfold close_tm_wrt_co, open_tm_wrt_co in *. simpl in *. fsetdec.
Qed.

Lemma dec_CAbsCong : forall n (ih : IHs n) G D g1 g3 g4, AnnCtx G -> size_co (g_CAbsCong g1 g3 g4) <= S n ->
  DDec G D (g_CAbsCong g1 g3 g4).
Proof.
  intros n ih G D g1 g3 g4 HG Hs. simpl in Hs.
  destruct (ihI n ih G D g1 HG ltac:(lia)) as [[[phi1 phi2] Hg1]|Hng1];
    [| right; intros ? ? Hd; destruct (inv_g_CAbsCong _ _ _ _ _ _ _ Hd) as (? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & ? & _);
       eapply Hng1; eauto].
  simpl in Hg1. destruct (AnnIso_regularity _ _ _ _ _ Hg1) as [Hp1 Hp2].
  destruct (atom_fresh (dom G \u fva_co g1 \u fva_co g3 \u D)) as [x Fx].
  assert (HxG : x `notin` dom G) by notin_from Fx.
  assert (HxD : x `notin` D) by notin_from Fx.
  pose proof (ctx_cons_co G x phi1 HG Hp1 HxG) as HG'.
  assert (Ng1 : x `notin` fv_co_co_co g1) by (apply notin_fva_co_co; notin_from Fx).
  assert (Ng3 : x `notin` fv_co_co_co g3) by (apply notin_fva_co_co; notin_from Fx).
  assert (Hbody_of : forall T1 T2, AnnDefEq G D (g_CAbsCong g1 g3 g4) T1 T2 ->
     exists a1' a2' a3' B1' B2', T1 = a_CAbs phi1 a1' /\ T2 = a_CAbs phi2 a3' /\
       AnnDefEq (x ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f x)) (open_tm_wrt_co a1' (g_Var_f x)) (open_tm_wrt_co a2' (g_Var_f x)) /\
       x `notin` fv_co_co_tm a1' /\ x `notin` fv_co_co_tm a2' /\ x `notin` fv_co_co_tm a3' /\
       open_tm_wrt_co a3' (g_Var_f x) = open_tm_wrt_co a2' (g_Cast (g_Var_f x) (g_Sym g1)) /\
       AnnTyping G (a_CAbs phi1 a1') (a_CPi phi1 B1') /\
       AnnTyping G (a_CAbs phi2 a3') (a_CPi phi2 B2') /\
       AnnDefEq G (dom G) g4 (a_CPi phi1 B1') (a_CPi phi2 B2')).
  { intros T1 T2 Hd. destruct (inv_g_CAbsCong _ _ _ _ _ _ _ Hd) as (L & phi1' & a1' & phi2' & a3' & a2' & B1' & B' & B2' & -> & -> & Hg1' & Hb & He & HT1 & HT2 & HT3 & Hg4).
    destruct (AnnIso_unique _ _ _ _ _ _ _ _ Hg1' Hg1); subst.
    destruct (tpg_fv_co _ _ _ x HT1 HxG) as [F1 _]. destruct (tpg_fv_co _ _ _ x HT2 HxG) as [F2 _].
    destruct (tpg_fv_co _ _ _ x HT3 HxG) as [F3 _].
    apply notin_CAbs_co in F1. apply notin_CAbs_co in F2. apply notin_CAbs_co in F3.
    exists a1', a2', a3', B1', B2'. repeat split; auto.
    - eapply deq_body_at_co; eauto.
    - destruct (atom_fresh (L \u fva_tm a3' \u fva_tm a2' \u fva_co g1)) as [z Fz].
      eapply eq_rename_co with (y := z);
        [apply He; notin_from Fz | apply notin_fva_tm_co; notin_from Fz | apply notin_fva_tm_co; notin_from Fz
        | apply notin_fva_co_co; notin_from Fz]. }
  destruct (ihD n ih (x ~ Co phi1 ++ G) D (open_co_wrt_co g3 (g_Var_f x)) HG' ltac:(rewrite size_open_co_co; lia))
    as [[[a1x a2x] Hb]|Hnb];
    [| right; intros ? ? Hd; destruct (Hbody_of _ _ Hd) as (? & ? & ? & ? & ? & _ & _ & Hb' & _); eapply Hnb; eauto].
  simpl in Hb.
  set (a1 := close_tm_wrt_co x a1x) in *. set (a2 := close_tm_wrt_co x a2x) in *.
  assert (E1 : open_tm_wrt_co a1 (g_Var_f x) = a1x) by apply open_close_tm_co_var.
  assert (E2 : open_tm_wrt_co a2 (g_Var_f x) = a2x) by apply open_close_tm_co_var.
  assert (N1 : x `notin` fv_co_co_tm a1) by apply notin_close_tm_co.
  assert (N2 : x `notin` fv_co_co_tm a2) by apply notin_close_tm_co.
  destruct (type_of_typeable _ a1x (typeable_l _ _ _ _ _ Hb)) as [T1x HT1x].
  destruct (type_of_typeable _ a2x (typeable_r _ _ _ _ _ Hb)) as [T2x HT2x].
  set (B1 := close_tm_wrt_co x T1x) in *. set (B2' := close_tm_wrt_co x T2x) in *.
  assert (EB1 : open_tm_wrt_co B1 (g_Var_f x) = T1x) by apply open_close_tm_co_var.
  assert (EB2 : open_tm_wrt_co B2' (g_Var_f x) = T2x) by apply open_close_tm_co_var.
  assert (NB1 : x `notin` fv_co_co_tm B1) by apply notin_close_tm_co.
  assert (NB2 : x `notin` fv_co_co_tm B2') by apply notin_close_tm_co.
  assert (Ha1all : forall y, y `notin` dom G -> AnnTyping (y ~ Co phi1 ++ G) (open_tm_wrt_co a1 (g_Var_f y)) (open_tm_wrt_co B1 (g_Var_f y))).
  { intros. eapply rename_tpg_co with (x := x); [rewrite E1, EB1; exact HT1x | auto | auto | auto]. }
  assert (Ha2all : forall y, y `notin` dom G -> AnnTyping (y ~ Co phi1 ++ G) (open_tm_wrt_co a2 (g_Var_f y)) (open_tm_wrt_co B2' (g_Var_f y))).
  { intros. eapply rename_tpg_co with (x := x); [rewrite E2, EB2; exact HT2x | auto | auto | auto]. }
  assert (HT1 : AnnTyping G (a_CAbs phi1 a1) (a_CPi phi1 B1)).
  { apply (An_CAbs (dom G)); [exact Hp1 | intros y Hy; apply Ha1all; auto]. }
  assert (HT2 : AnnTyping G (a_CAbs phi1 a2) (a_CPi phi1 B2')).
  { apply (An_CAbs (dom G)); [exact Hp1 | intros y Hy; apply Ha2all; auto]. }
  set (a3 := close_tm_wrt_co x (open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1)))).
  set (B2 := close_tm_wrt_co x (open_tm_wrt_co B2' (g_Cast (g_Var_f x) (g_Sym g1)))).
  assert (E3 : open_tm_wrt_co a3 (g_Var_f x) = open_tm_wrt_co a2 (g_Cast (g_Var_f x) (g_Sym g1))) by apply open_close_tm_co_var.
  assert (N3 : x `notin` fv_co_co_tm a3) by apply notin_close_tm_co.
  assert (HT3 : AnnTyping G (a_CAbs phi2 a3) (a_CPi phi2 B2)).
  { apply (An_CAbs (dom G \u {{x}})); [exact Hp2 | intros y Hy].
    unfold a3, B2. rewrite !eq_close_cast by auto.
    eapply cast_body; eauto; notin_from Hy. }
  (* any derivation has these components *)
  assert (Hsame : forall T1 T2, AnnDefEq G D (g_CAbsCong g1 g3 g4) T1 T2 ->
     T1 = a_CAbs phi1 a1 /\ T2 = a_CAbs phi2 a3 /\ AnnDefEq G (dom G) g4 (a_CPi phi1 B1) (a_CPi phi2 B2)).
  { intros T1 T2 Hd. destruct (Hbody_of _ _ Hd) as (a1' & a2' & a3' & B1' & B2'' & -> & -> & Hb' & F1 & F2 & F3 & He & HT1' & HT3' & Hg4').
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hb' Hb) as [Q1 Q2].
    assert (Hq1 : a1' = a1) by (apply (open_tm_co_inj x); auto; congruence).
    assert (Hq2 : a2' = a2) by (apply (open_tm_co_inj x); auto; congruence).
    subst a1' a2'.
    assert (Hq3 : a3' = a3).
    { apply (open_tm_co_inj x); auto. rewrite E3. exact He. }
    subst a3'.
    pose proof (AnnTyping_unique _ _ _ _ HT1' HT1) as U1. injection U1 as U1. subst B1'.
    pose proof (AnnTyping_unique _ _ _ _ HT3' HT3) as U3. injection U3 as U3. subst B2''.
    auto. }
  destruct (ihD n ih G (dom G) g4 HG ltac:(lia)) as [[[U1 U2] Hg4]|Hng4];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (_ & _ & Hg4'); eapply Hng4; eauto].
  simpl in Hg4.
  destruct (tm_eq_dec U1 (a_CPi phi1 B1)) as [->|Hne1];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (_ & _ & Hg4');
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg4' Hg4); auto].
  destruct (tm_eq_dec U2 (a_CPi phi2 B2)) as [->|Hne2];
    [| right; intros ? ? Hd; destruct (Hsame _ _ Hd) as (_ & _ & Hg4');
       destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ Hg4' Hg4); auto].
  left. exists (a_CAbs phi1 a1, a_CAbs phi2 a3). simpl.
  apply (An_CAbsCong (dom G \u {{x}}) G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 (a_CPi phi1 B2') B2);
    [exact Hg1 | intros y Hy | intros y Hy | exact HT1 | exact HT2 | exact HT3 | exact Hg4].
  - eapply rename_deq_co with (x := x); [rewrite E1, E2; exact Hb | auto | auto | auto | notin_from Hy | auto].
  - unfold a3. apply eq_close_cast; auto.
Qed.

(* ---------------- J17 ---------------- *)

(** ** isomorphisms *)

Lemma inv_g_EqCong : forall G D g1 A g2 p q, AnnIso G D (g_EqCong g1 A g2) p q ->
  exists A1 B1 A2 B2, p = Eq A1 B1 A /\ q = Eq A2 B2 A /\ AnnDefEq G D g1 A1 A2 /\ AnnDefEq G D g2 B1 B2 /\
    AnnPropWff G (Eq A1 B1 A) /\ AnnPropWff G (Eq A2 B2 A).
Proof. intros. inversion H; subst. exists A1, B1, A2, B2. tauto. Qed.

Lemma dec_EqCong : forall n (ih : IHs n) G D g1 A g2, AnnCtx G -> size_co (g_EqCong g1 A g2) <= S n ->
  IDec G D (g_EqCong g1 A g2).
Proof.
  intros n ih G D g1 A g2 HG Hs. simpl in Hs.
  destruct (ihD n ih G D g1 HG ltac:(lia)) as [[[A1 A2] Hg1]|Hng1];
    [| right; intros ? ? Hd; destruct (inv_g_EqCong _ _ _ _ _ _ _ Hd) as (? & ? & ? & ? & _ & _ & ? & _); eapply Hng1; eauto].
  destruct (ihD n ih G D g2 HG ltac:(lia)) as [[[B1 B2] Hg2]|Hng2];
    [| right; intros ? ? Hd; destruct (inv_g_EqCong _ _ _ _ _ _ _ Hd) as (? & ? & ? & ? & _ & _ & _ & ? & _); eapply Hng2; eauto].
  simpl in Hg1, Hg2.
  assert (Hno : (~ AnnPropWff G (Eq A1 B1 A) \/ ~ AnnPropWff G (Eq A2 B2 A)) ->
                forall p q, ~ AnnIso G D (g_EqCong g1 A g2) p q).
  { intros Hc p q Hd. destruct (inv_g_EqCong _ _ _ _ _ _ _ Hd) as (A1' & B1' & A2' & B2' & _ & _ & H1 & H2 & H3 & H4).
    destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg1). destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H2 Hg2).
    subst. tauto. }
  destruct (propwff_typeable_dec G A1 B1 A (typeable_l _ _ _ _ _ Hg1) (typeable_l _ _ _ _ _ Hg2)) as [Hp1|Hnp1];
    [| right; apply Hno; auto].
  destruct (propwff_typeable_dec G A2 B2 A (typeable_r _ _ _ _ _ Hg1) (typeable_r _ _ _ _ _ Hg2)) as [Hp2|Hnp2];
    [| right; apply Hno; auto].
  left. exists (Eq A1 B1 A, Eq A2 B2 A). simpl. econstructor; eauto.
Qed.

Lemma dec_CPiFst : forall n (ih : IHs n) G D g, AnnCtx G -> size_co (g_CPiFst g) <= S n -> IDec G D (g_CPiFst g).
Proof.
  intros n ih G D g HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[T1 T2] Hg]|Hng];
    [| right; intros ? ? Hd; inversion Hd; subst; eapply Hng; eauto].
  simpl in Hg.
  assert (Hno : (forall phi1 A2 phi2 B2, T1 = a_CPi phi1 A2 -> T2 = a_CPi phi2 B2 -> False) ->
                forall p q, ~ AnnIso G D (g_CPiFst g) p q).
  { intros Hc p q Hd. inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g _ _ |- _ => destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg) end.
    subst. eapply Hc; eauto. }
  destruct T1 as [ | | | | | | | | | | phi1 A2 | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  destruct T2 as [ | | | | | | | | | | phi2 B2 | | | | | | ];
    try (right; apply Hno; intros; discriminate).
  left. exists (phi1, phi2). simpl. econstructor; eauto.
Qed.

Lemma dec_IsoSym : forall n (ih : IHs n) G D g, AnnCtx G -> size_co (g_Sym g) <= S n -> IDec G D (g_Sym g).
Proof.
  intros n ih G D g HG Hs. simpl in Hs.
  destruct (ihI n ih G D g HG ltac:(lia)) as [[[p q] Hg]|Hng];
    [| right; intros ? ? Hd; inversion Hd; subst; eapply Hng; eauto].
  left. exists (q, p). simpl. econstructor; eauto.
Qed.

Lemma dec_IsoConv : forall n (ih : IHs n) G D phi1 phi2 g, AnnCtx G -> size_co (g_IsoConv phi1 phi2 g) <= S n ->
  IDec G D (g_IsoConv phi1 phi2 g).
Proof.
  intros n ih G D [a1 a2 A] [a1' a2' B] g HG Hs. simpl in Hs.
  destruct (ihD n ih G D g HG ltac:(lia)) as [[[A' B'] Hg]|Hng];
    [| right; intros ? ? Hd; inversion Hd; subst; eapply Hng; eauto].
  simpl in Hg.
  assert (Hno : (A' <> A \/ B' <> B) -> forall p q, ~ AnnIso G D (g_IsoConv (Eq a1 a2 A) (Eq a1' a2' B) g) p q).
  { intros Hc p q Hd. inversion Hd; subst.
    match goal with H1 : AnnDefEq G D g _ _ |- _ => destruct (AnnDefEq_unique _ _ _ _ _ _ _ _ H1 Hg) end.
    subst. tauto. }
  destruct (tm_eq_dec A' A) as [->|Hne]; [| right; apply Hno; auto].
  destruct (tm_eq_dec B' B) as [->|Hne]; [| right; apply Hno; auto].
  destruct (ihP n ih G (Eq a1 a2 A) HG ltac:(simpl; lia)) as [Hp1|Hnp1];
    [| right; intros ? ? Hd; inversion Hd; subst; auto].
  destruct (ihP n ih G (Eq a1' a2' B) HG ltac:(simpl; lia)) as [Hp2|Hnp2];
    [| right; intros ? ? Hd; inversion Hd; subst; auto].
  destruct (tm_eq_dec (erase_tm a1) (erase_tm a1')) as [He1|Hne1];
    [| right; intros ? ? Hd; inversion Hd; subst; auto].
  destruct (tm_eq_dec (erase_tm a2) (erase_tm a2')) as [He2|Hne2];
    [| right; intros ? ? Hd; inversion Hd; subst; auto].
  left. exists (Eq a1 a2 A, Eq a1' a2' B). simpl. econstructor; eauto.
Qed.

Lemma dec_iso : forall n (ih : IHs n) G D g, AnnCtx G -> size_co g <= S n -> IDec G D g.
Proof.
  intros n ih G D g HG Hs.
  destruct g; try (right; intros ? ? Hd; inversion Hd; fail).
  all: first [ eapply dec_IsoSym; eauto | eapply dec_CPiFst; eauto | eapply dec_EqCong; eauto
             | eapply dec_IsoConv; eauto ].
Qed.

Lemma dec_deq : forall n (ih : IHs n) G D g, AnnCtx G -> size_co g <= S n -> DDec G D g.
Proof.
  intros n ih G D g HG Hs.
  destruct g; try (right; intros ? ? Hd; inversion Hd; fail).
  all: first [ apply dec_CVar; auto | eapply dec_Beta; eauto | eapply dec_Refl; eauto
             | eapply dec_Refl2; eauto | eapply dec_Sym; eauto | eapply dec_Trans; eauto
             | eapply dec_PiCong; eauto | eapply dec_AbsCong; eauto | eapply dec_AppCong; eauto
             | eapply dec_PiFst; eauto | eapply dec_PiSnd; eauto | eapply dec_CPiCong; eauto
             | eapply dec_CAbsCong; eauto | eapply dec_CAppCong; eauto | eapply dec_CPiSnd; eauto
             | eapply dec_Cast; eauto | eapply dec_IsoSnd; eauto ].
Qed.

Lemma dec_all : forall n, IHs n.
Proof.
  induction n.
  - pose proof size_pos as (P1 & _ & P3 & P4).
    constructor; intros; exfalso;
      [specialize (P1 a) | specialize (P3 g) | specialize (P3 g) | specialize (P4 phi)]; lia.
  - constructor; intros.
    + eapply dec_tpg; eauto.
    + eapply dec_deq; eauto.
    + eapply dec_iso; eauto.
    + eapply dec_pw; eauto.
Qed.

Theorem FC_typechecker : forall t : tm,
  { T : tm | AnnTyping nil t T } + { forall T, ~ AnnTyping nil t T }.
Proof.
  intros t. exact (ihT _ (dec_all (size_tm t)) nil t An_Empty (le_n _)).
Qed.
