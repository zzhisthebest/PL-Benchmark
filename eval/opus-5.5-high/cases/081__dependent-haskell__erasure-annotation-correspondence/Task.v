Require Import Language.
From Stdlib Require Import Arith Lia.
Set Warnings "-non-reference-hint-using".

(* ===== from Syn.v ===== *)

Scheme tm_ind' := Induction for tm Sort Prop
with brs_ind' := Induction for brs Sort Prop
with co_ind' := Induction for co Sort Prop
with constraint_ind' := Induction for constraint Sort Prop.
Combined Scheme syn_mutind from tm_ind', brs_ind', co_ind', constraint_ind'.

Fixpoint fv_co_co_brs  (t_:brs) {struct t_} : vars :=
  match t_ with
  | br_None => {}
  | (br_One x0 x1 x2) => (fv_co_co_tm x1) \u (fv_co_co_brs x2)
  end
with fv_co_co_tm  (t_:tm) {struct t_} : vars :=
  match t_ with
  | a_Star => {}
  | (a_Var_b x0) => {}
  | (a_Var_f x0) => {}
  | (a_Abs x0 x1 x2) => (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  | (a_UAbs x0 x1) => (fv_co_co_tm x1)
  | (a_App x0 x1 x2) => (fv_co_co_tm x0) \u (fv_co_co_tm x2)
  | (a_Fam x0) => {}
  | (a_Const x0) => {}
  | (a_Pi x0 x1 x2) => (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  | (a_Conv x0 x1) => (fv_co_co_tm x0) \u (fv_co_co_co x1)
  | (a_CPi x0 x1) => (fv_co_co_constraint x0) \u (fv_co_co_tm x1)
  | (a_CAbs x0 x1) => (fv_co_co_constraint x0) \u (fv_co_co_tm x1)
  | (a_UCAbs x0) => (fv_co_co_tm x0)
  | (a_CApp x0 x1) => (fv_co_co_tm x0) \u (fv_co_co_co x1)
  | a_Bullet => {}
  | (a_DataCon x0) => {}
  | (a_Case x0 x1) => (fv_co_co_tm x0) \u (fv_co_co_brs x1)
  end
with fv_co_co_constraint  (t_:constraint) {struct t_} : vars :=
  match t_ with
  | (Eq x0 x1 x2) => (fv_co_co_tm x0) \u (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  end
with fv_co_co_co  (t_:co) {struct t_} : vars :=
  match t_ with
  | g_Triv => {}
  | (g_Var_b x0) => {}
  | (g_Var_f x0) => {{x0}}
  | (g_Beta x0 x1) => (fv_co_co_tm x0) \u (fv_co_co_tm x1)
  | (g_Refl x0) => (fv_co_co_tm x0)
  | (g_Refl2 x0 x1 x2) => (fv_co_co_tm x0) \u (fv_co_co_tm x1) \u (fv_co_co_co x2)
  | (g_Sym x0) => (fv_co_co_co x0)
  | (g_Trans x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | (g_PiCong x0 x1 x2) => (fv_co_co_co x1) \u (fv_co_co_co x2)
  | (g_AbsCong x0 x1 x2) => (fv_co_co_co x1) \u (fv_co_co_co x2)
  | (g_AppCong x0 x1 x2) => (fv_co_co_co x0) \u (fv_co_co_co x2)
  | (g_PiFst x0) => (fv_co_co_co x0)
  | (g_CPiFst x0) => (fv_co_co_co x0)
  | (g_IsoSnd x0) => (fv_co_co_co x0)
  | (g_PiSnd x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | (g_CPiCong x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | (g_CAbsCong x0 x1 x2) => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | (g_CAppCong x0 x1 x2) => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | (g_CPiSnd x0 x1 x2) => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | (g_Cast x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | (g_EqCong x0 x1 x2) => (fv_co_co_co x0) \u (fv_co_co_tm x1) \u (fv_co_co_co x2)
  | (g_IsoConv x0 x1 x2) => (fv_co_co_constraint x0) \u (fv_co_co_constraint x1) \u (fv_co_co_co x2)
  | (g_Eta x0) => (fv_co_co_tm x0)
  | (g_Left x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | (g_Right x0 x1) => (fv_co_co_co x0) \u (fv_co_co_co x1)
  end
.

Fixpoint close_brs_wrt_tm_rec (k_:nat) (x_:tmvar) (t_:brs) {struct t_} : brs :=
  match t_ with
  | br_None => br_None
  | (br_One x0 x1 x2) => br_One x0 (close_tm_wrt_tm_rec k_ x_ x1) (close_brs_wrt_tm_rec k_ x_ x2)
  end
with close_tm_wrt_tm_rec (k_:nat) (x_:tmvar) (t_:tm) {struct t_} : tm :=
  match t_ with
  | a_Star => a_Star
  | (a_Var_b x0) => if (lt_dec x0 k_) then (a_Var_b x0) else (a_Var_b (S x0))
  | (a_Var_f x0) => if (x0 == x_) then (a_Var_b k_) else (a_Var_f x0)
  | (a_Abs x0 x1 x2) => a_Abs x0 (close_tm_wrt_tm_rec k_ x_ x1) (close_tm_wrt_tm_rec (S k_) x_ x2)
  | (a_UAbs x0 x1) => a_UAbs x0 (close_tm_wrt_tm_rec (S k_) x_ x1)
  | (a_App x0 x1 x2) => a_App (close_tm_wrt_tm_rec k_ x_ x0) x1 (close_tm_wrt_tm_rec k_ x_ x2)
  | (a_Fam x0) => a_Fam x0
  | (a_Const x0) => a_Const x0
  | (a_Pi x0 x1 x2) => a_Pi x0 (close_tm_wrt_tm_rec k_ x_ x1) (close_tm_wrt_tm_rec (S k_) x_ x2)
  | (a_Conv x0 x1) => a_Conv (close_tm_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (a_CPi x0 x1) => a_CPi (close_constraint_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1)
  | (a_CAbs x0 x1) => a_CAbs (close_constraint_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1)
  | (a_UCAbs x0) => a_UCAbs (close_tm_wrt_tm_rec k_ x_ x0)
  | (a_CApp x0 x1) => a_CApp (close_tm_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | a_Bullet => a_Bullet
  | (a_DataCon x0) => a_DataCon x0
  | (a_Case x0 x1) => a_Case (close_tm_wrt_tm_rec k_ x_ x0) (close_brs_wrt_tm_rec k_ x_ x1)
  end
with close_constraint_wrt_tm_rec (k_:nat) (x_:tmvar) (t_:constraint) {struct t_} : constraint :=
  match t_ with
  | (Eq x0 x1 x2) => Eq (close_tm_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1) (close_tm_wrt_tm_rec k_ x_ x2)
  end
with close_co_wrt_tm_rec (k_:nat) (x_:tmvar) (t_:co) {struct t_} : co :=
  match t_ with
  | g_Triv => g_Triv
  | (g_Var_b x0) => g_Var_b x0
  | (g_Var_f x0) => g_Var_f x0
  | (g_Beta x0 x1) => g_Beta (close_tm_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1)
  | (g_Refl x0) => g_Refl (close_tm_wrt_tm_rec k_ x_ x0)
  | (g_Refl2 x0 x1 x2) => g_Refl2 (close_tm_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_Sym x0) => g_Sym (close_co_wrt_tm_rec k_ x_ x0)
  | (g_Trans x0 x1) => g_Trans (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (g_PiCong x0 x1 x2) => g_PiCong x0 (close_co_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec (S k_) x_ x2)
  | (g_AbsCong x0 x1 x2) => g_AbsCong x0 (close_co_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec (S k_) x_ x2)
  | (g_AppCong x0 x1 x2) => g_AppCong (close_co_wrt_tm_rec k_ x_ x0) x1 (close_co_wrt_tm_rec k_ x_ x2)
  | (g_PiFst x0) => g_PiFst (close_co_wrt_tm_rec k_ x_ x0)
  | (g_CPiFst x0) => g_CPiFst (close_co_wrt_tm_rec k_ x_ x0)
  | (g_IsoSnd x0) => g_IsoSnd (close_co_wrt_tm_rec k_ x_ x0)
  | (g_PiSnd x0 x1) => g_PiSnd (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (g_CPiCong x0 x1) => g_CPiCong (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (g_CAbsCong x0 x1 x2) => g_CAbsCong (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_CAppCong x0 x1 x2) => g_CAppCong (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_CPiSnd x0 x1 x2) => g_CPiSnd (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_Cast x0 x1) => g_Cast (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (g_EqCong x0 x1 x2) => g_EqCong (close_co_wrt_tm_rec k_ x_ x0) (close_tm_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_IsoConv x0 x1 x2) => g_IsoConv (close_constraint_wrt_tm_rec k_ x_ x0) (close_constraint_wrt_tm_rec k_ x_ x1) (close_co_wrt_tm_rec k_ x_ x2)
  | (g_Eta x0) => g_Eta (close_tm_wrt_tm_rec k_ x_ x0)
  | (g_Left x0 x1) => g_Left (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  | (g_Right x0 x1) => g_Right (close_co_wrt_tm_rec k_ x_ x0) (close_co_wrt_tm_rec k_ x_ x1)
  end
.

Fixpoint close_brs_wrt_co_rec (k_:nat) (x_:covar) (t_:brs) {struct t_} : brs :=
  match t_ with
  | br_None => br_None
  | (br_One x0 x1 x2) => br_One x0 (close_tm_wrt_co_rec k_ x_ x1) (close_brs_wrt_co_rec k_ x_ x2)
  end
with close_tm_wrt_co_rec (k_:nat) (x_:covar) (t_:tm) {struct t_} : tm :=
  match t_ with
  | a_Star => a_Star
  | (a_Var_b x0) => a_Var_b x0
  | (a_Var_f x0) => a_Var_f x0
  | (a_Abs x0 x1 x2) => a_Abs x0 (close_tm_wrt_co_rec k_ x_ x1) (close_tm_wrt_co_rec k_ x_ x2)
  | (a_UAbs x0 x1) => a_UAbs x0 (close_tm_wrt_co_rec k_ x_ x1)
  | (a_App x0 x1 x2) => a_App (close_tm_wrt_co_rec k_ x_ x0) x1 (close_tm_wrt_co_rec k_ x_ x2)
  | (a_Fam x0) => a_Fam x0
  | (a_Const x0) => a_Const x0
  | (a_Pi x0 x1 x2) => a_Pi x0 (close_tm_wrt_co_rec k_ x_ x1) (close_tm_wrt_co_rec k_ x_ x2)
  | (a_Conv x0 x1) => a_Conv (close_tm_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | (a_CPi x0 x1) => a_CPi (close_constraint_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec (S k_) x_ x1)
  | (a_CAbs x0 x1) => a_CAbs (close_constraint_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec (S k_) x_ x1)
  | (a_UCAbs x0) => a_UCAbs (close_tm_wrt_co_rec (S k_) x_ x0)
  | (a_CApp x0 x1) => a_CApp (close_tm_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | a_Bullet => a_Bullet
  | (a_DataCon x0) => a_DataCon x0
  | (a_Case x0 x1) => a_Case (close_tm_wrt_co_rec k_ x_ x0) (close_brs_wrt_co_rec k_ x_ x1)
  end
with close_constraint_wrt_co_rec (k_:nat) (x_:covar) (t_:constraint) {struct t_} : constraint :=
  match t_ with
  | (Eq x0 x1 x2) => Eq (close_tm_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec k_ x_ x1) (close_tm_wrt_co_rec k_ x_ x2)
  end
with close_co_wrt_co_rec (k_:nat) (x_:covar) (t_:co) {struct t_} : co :=
  match t_ with
  | g_Triv => g_Triv
  | (g_Var_b x0) => if (lt_dec x0 k_) then (g_Var_b x0) else (g_Var_b (S x0))
  | (g_Var_f x0) => if (x0 == x_) then (g_Var_b k_) else (g_Var_f x0)
  | (g_Beta x0 x1) => g_Beta (close_tm_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec k_ x_ x1)
  | (g_Refl x0) => g_Refl (close_tm_wrt_co_rec k_ x_ x0)
  | (g_Refl2 x0 x1 x2) => g_Refl2 (close_tm_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_Sym x0) => g_Sym (close_co_wrt_co_rec k_ x_ x0)
  | (g_Trans x0 x1) => g_Trans (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | (g_PiCong x0 x1 x2) => g_PiCong x0 (close_co_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_AbsCong x0 x1 x2) => g_AbsCong x0 (close_co_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_AppCong x0 x1 x2) => g_AppCong (close_co_wrt_co_rec k_ x_ x0) x1 (close_co_wrt_co_rec k_ x_ x2)
  | (g_PiFst x0) => g_PiFst (close_co_wrt_co_rec k_ x_ x0)
  | (g_CPiFst x0) => g_CPiFst (close_co_wrt_co_rec k_ x_ x0)
  | (g_IsoSnd x0) => g_IsoSnd (close_co_wrt_co_rec k_ x_ x0)
  | (g_PiSnd x0 x1) => g_PiSnd (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | (g_CPiCong x0 x1) => g_CPiCong (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec (S k_) x_ x1)
  | (g_CAbsCong x0 x1 x2) => g_CAbsCong (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec (S k_) x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_CAppCong x0 x1 x2) => g_CAppCong (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_CPiSnd x0 x1 x2) => g_CPiSnd (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_Cast x0 x1) => g_Cast (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | (g_EqCong x0 x1 x2) => g_EqCong (close_co_wrt_co_rec k_ x_ x0) (close_tm_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_IsoConv x0 x1 x2) => g_IsoConv (close_constraint_wrt_co_rec k_ x_ x0) (close_constraint_wrt_co_rec k_ x_ x1) (close_co_wrt_co_rec k_ x_ x2)
  | (g_Eta x0) => g_Eta (close_tm_wrt_co_rec k_ x_ x0)
  | (g_Left x0 x1) => g_Left (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  | (g_Right x0 x1) => g_Right (close_co_wrt_co_rec k_ x_ x0) (close_co_wrt_co_rec k_ x_ x1)
  end
.

Fixpoint tm_subst_tm_brs (u_:tm) (x_:tmvar) (t_:brs) {struct t_} : brs :=
  match t_ with
  | br_None => br_None
  | (br_One x0 x1 x2) => br_One x0 (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_brs u_ x_ x2)
  end
with tm_subst_tm_tm (u_:tm) (x_:tmvar) (t_:tm) {struct t_} : tm :=
  match t_ with
  | a_Star => a_Star
  | (a_Var_b x0) => a_Var_b x0
  | (a_Var_f x0) => if (x0 == x_) then u_ else (a_Var_f x0)
  | (a_Abs x0 x1 x2) => a_Abs x0 (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_tm u_ x_ x2)
  | (a_UAbs x0 x1) => a_UAbs x0 (tm_subst_tm_tm u_ x_ x1)
  | (a_App x0 x1 x2) => a_App (tm_subst_tm_tm u_ x_ x0) x1 (tm_subst_tm_tm u_ x_ x2)
  | (a_Fam x0) => a_Fam x0
  | (a_Const x0) => a_Const x0
  | (a_Pi x0 x1 x2) => a_Pi x0 (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_tm u_ x_ x2)
  | (a_Conv x0 x1) => a_Conv (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (a_CPi x0 x1) => a_CPi (tm_subst_tm_constraint u_ x_ x0) (tm_subst_tm_tm u_ x_ x1)
  | (a_CAbs x0 x1) => a_CAbs (tm_subst_tm_constraint u_ x_ x0) (tm_subst_tm_tm u_ x_ x1)
  | (a_UCAbs x0) => a_UCAbs (tm_subst_tm_tm u_ x_ x0)
  | (a_CApp x0 x1) => a_CApp (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | a_Bullet => a_Bullet
  | (a_DataCon x0) => a_DataCon x0
  | (a_Case x0 x1) => a_Case (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_brs u_ x_ x1)
  end
with tm_subst_tm_constraint (u_:tm) (x_:tmvar) (t_:constraint) {struct t_} : constraint :=
  match t_ with
  | (Eq x0 x1 x2) => Eq (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_tm u_ x_ x2)
  end
with tm_subst_tm_co (u_:tm) (x_:tmvar) (t_:co) {struct t_} : co :=
  match t_ with
  | g_Triv => g_Triv
  | (g_Var_b x0) => g_Var_b x0
  | (g_Var_f x0) => g_Var_f x0
  | (g_Beta x0 x1) => g_Beta (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_tm u_ x_ x1)
  | (g_Refl x0) => g_Refl (tm_subst_tm_tm u_ x_ x0)
  | (g_Refl2 x0 x1 x2) => g_Refl2 (tm_subst_tm_tm u_ x_ x0) (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_Sym x0) => g_Sym (tm_subst_tm_co u_ x_ x0)
  | (g_Trans x0 x1) => g_Trans (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (g_PiCong x0 x1 x2) => g_PiCong x0 (tm_subst_tm_co u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_AbsCong x0 x1 x2) => g_AbsCong x0 (tm_subst_tm_co u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_AppCong x0 x1 x2) => g_AppCong (tm_subst_tm_co u_ x_ x0) x1 (tm_subst_tm_co u_ x_ x2)
  | (g_PiFst x0) => g_PiFst (tm_subst_tm_co u_ x_ x0)
  | (g_CPiFst x0) => g_CPiFst (tm_subst_tm_co u_ x_ x0)
  | (g_IsoSnd x0) => g_IsoSnd (tm_subst_tm_co u_ x_ x0)
  | (g_PiSnd x0 x1) => g_PiSnd (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (g_CPiCong x0 x1) => g_CPiCong (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (g_CAbsCong x0 x1 x2) => g_CAbsCong (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_CAppCong x0 x1 x2) => g_CAppCong (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_CPiSnd x0 x1 x2) => g_CPiSnd (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_Cast x0 x1) => g_Cast (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (g_EqCong x0 x1 x2) => g_EqCong (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_tm u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_IsoConv x0 x1 x2) => g_IsoConv (tm_subst_tm_constraint u_ x_ x0) (tm_subst_tm_constraint u_ x_ x1) (tm_subst_tm_co u_ x_ x2)
  | (g_Eta x0) => g_Eta (tm_subst_tm_tm u_ x_ x0)
  | (g_Left x0 x1) => g_Left (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  | (g_Right x0 x1) => g_Right (tm_subst_tm_co u_ x_ x0) (tm_subst_tm_co u_ x_ x1)
  end
.

Fixpoint co_subst_co_brs (u_:co) (x_:covar) (t_:brs) {struct t_} : brs :=
  match t_ with
  | br_None => br_None
  | (br_One x0 x1 x2) => br_One x0 (co_subst_co_tm u_ x_ x1) (co_subst_co_brs u_ x_ x2)
  end
with co_subst_co_tm (u_:co) (x_:covar) (t_:tm) {struct t_} : tm :=
  match t_ with
  | a_Star => a_Star
  | (a_Var_b x0) => a_Var_b x0
  | (a_Var_f x0) => a_Var_f x0
  | (a_Abs x0 x1 x2) => a_Abs x0 (co_subst_co_tm u_ x_ x1) (co_subst_co_tm u_ x_ x2)
  | (a_UAbs x0 x1) => a_UAbs x0 (co_subst_co_tm u_ x_ x1)
  | (a_App x0 x1 x2) => a_App (co_subst_co_tm u_ x_ x0) x1 (co_subst_co_tm u_ x_ x2)
  | (a_Fam x0) => a_Fam x0
  | (a_Const x0) => a_Const x0
  | (a_Pi x0 x1 x2) => a_Pi x0 (co_subst_co_tm u_ x_ x1) (co_subst_co_tm u_ x_ x2)
  | (a_Conv x0 x1) => a_Conv (co_subst_co_tm u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (a_CPi x0 x1) => a_CPi (co_subst_co_constraint u_ x_ x0) (co_subst_co_tm u_ x_ x1)
  | (a_CAbs x0 x1) => a_CAbs (co_subst_co_constraint u_ x_ x0) (co_subst_co_tm u_ x_ x1)
  | (a_UCAbs x0) => a_UCAbs (co_subst_co_tm u_ x_ x0)
  | (a_CApp x0 x1) => a_CApp (co_subst_co_tm u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | a_Bullet => a_Bullet
  | (a_DataCon x0) => a_DataCon x0
  | (a_Case x0 x1) => a_Case (co_subst_co_tm u_ x_ x0) (co_subst_co_brs u_ x_ x1)
  end
with co_subst_co_constraint (u_:co) (x_:covar) (t_:constraint) {struct t_} : constraint :=
  match t_ with
  | (Eq x0 x1 x2) => Eq (co_subst_co_tm u_ x_ x0) (co_subst_co_tm u_ x_ x1) (co_subst_co_tm u_ x_ x2)
  end
with co_subst_co_co (u_:co) (x_:covar) (t_:co) {struct t_} : co :=
  match t_ with
  | g_Triv => g_Triv
  | (g_Var_b x0) => g_Var_b x0
  | (g_Var_f x0) => if (x0 == x_) then u_ else (g_Var_f x0)
  | (g_Beta x0 x1) => g_Beta (co_subst_co_tm u_ x_ x0) (co_subst_co_tm u_ x_ x1)
  | (g_Refl x0) => g_Refl (co_subst_co_tm u_ x_ x0)
  | (g_Refl2 x0 x1 x2) => g_Refl2 (co_subst_co_tm u_ x_ x0) (co_subst_co_tm u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_Sym x0) => g_Sym (co_subst_co_co u_ x_ x0)
  | (g_Trans x0 x1) => g_Trans (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (g_PiCong x0 x1 x2) => g_PiCong x0 (co_subst_co_co u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_AbsCong x0 x1 x2) => g_AbsCong x0 (co_subst_co_co u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_AppCong x0 x1 x2) => g_AppCong (co_subst_co_co u_ x_ x0) x1 (co_subst_co_co u_ x_ x2)
  | (g_PiFst x0) => g_PiFst (co_subst_co_co u_ x_ x0)
  | (g_CPiFst x0) => g_CPiFst (co_subst_co_co u_ x_ x0)
  | (g_IsoSnd x0) => g_IsoSnd (co_subst_co_co u_ x_ x0)
  | (g_PiSnd x0 x1) => g_PiSnd (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (g_CPiCong x0 x1) => g_CPiCong (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (g_CAbsCong x0 x1 x2) => g_CAbsCong (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_CAppCong x0 x1 x2) => g_CAppCong (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_CPiSnd x0 x1 x2) => g_CPiSnd (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_Cast x0 x1) => g_Cast (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (g_EqCong x0 x1 x2) => g_EqCong (co_subst_co_co u_ x_ x0) (co_subst_co_tm u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_IsoConv x0 x1 x2) => g_IsoConv (co_subst_co_constraint u_ x_ x0) (co_subst_co_constraint u_ x_ x1) (co_subst_co_co u_ x_ x2)
  | (g_Eta x0) => g_Eta (co_subst_co_tm u_ x_ x0)
  | (g_Left x0 x1) => g_Left (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  | (g_Right x0 x1) => g_Right (co_subst_co_co u_ x_ x0) (co_subst_co_co u_ x_ x1)
  end
.

Fixpoint deg_tm_brs (k_:nat) (t_:brs) {struct t_} : Prop :=
  match t_ with
  | br_None => True
  | (br_One x0 x1 x2) => (deg_tm_tm k_ x1) /\ (deg_tm_brs k_ x2)
  end
with deg_tm_tm (k_:nat) (t_:tm) {struct t_} : Prop :=
  match t_ with
  | a_Star => True
  | (a_Var_b x0) => x0 < k_
  | (a_Var_f x0) => True
  | (a_Abs x0 x1 x2) => (deg_tm_tm k_ x1) /\ (deg_tm_tm (S k_) x2)
  | (a_UAbs x0 x1) => (deg_tm_tm (S k_) x1)
  | (a_App x0 x1 x2) => (deg_tm_tm k_ x0) /\ (deg_tm_tm k_ x2)
  | (a_Fam x0) => True
  | (a_Const x0) => True
  | (a_Pi x0 x1 x2) => (deg_tm_tm k_ x1) /\ (deg_tm_tm (S k_) x2)
  | (a_Conv x0 x1) => (deg_tm_tm k_ x0) /\ (deg_tm_co k_ x1)
  | (a_CPi x0 x1) => (deg_tm_constraint k_ x0) /\ (deg_tm_tm k_ x1)
  | (a_CAbs x0 x1) => (deg_tm_constraint k_ x0) /\ (deg_tm_tm k_ x1)
  | (a_UCAbs x0) => (deg_tm_tm k_ x0)
  | (a_CApp x0 x1) => (deg_tm_tm k_ x0) /\ (deg_tm_co k_ x1)
  | a_Bullet => True
  | (a_DataCon x0) => True
  | (a_Case x0 x1) => (deg_tm_tm k_ x0) /\ (deg_tm_brs k_ x1)
  end
with deg_tm_constraint (k_:nat) (t_:constraint) {struct t_} : Prop :=
  match t_ with
  | (Eq x0 x1 x2) => (deg_tm_tm k_ x0) /\ (deg_tm_tm k_ x1) /\ (deg_tm_tm k_ x2)
  end
with deg_tm_co (k_:nat) (t_:co) {struct t_} : Prop :=
  match t_ with
  | g_Triv => True
  | (g_Var_b x0) => True
  | (g_Var_f x0) => True
  | (g_Beta x0 x1) => (deg_tm_tm k_ x0) /\ (deg_tm_tm k_ x1)
  | (g_Refl x0) => (deg_tm_tm k_ x0)
  | (g_Refl2 x0 x1 x2) => (deg_tm_tm k_ x0) /\ (deg_tm_tm k_ x1) /\ (deg_tm_co k_ x2)
  | (g_Sym x0) => (deg_tm_co k_ x0)
  | (g_Trans x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  | (g_PiCong x0 x1 x2) => (deg_tm_co k_ x1) /\ (deg_tm_co (S k_) x2)
  | (g_AbsCong x0 x1 x2) => (deg_tm_co k_ x1) /\ (deg_tm_co (S k_) x2)
  | (g_AppCong x0 x1 x2) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x2)
  | (g_PiFst x0) => (deg_tm_co k_ x0)
  | (g_CPiFst x0) => (deg_tm_co k_ x0)
  | (g_IsoSnd x0) => (deg_tm_co k_ x0)
  | (g_PiSnd x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  | (g_CPiCong x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  | (g_CAbsCong x0 x1 x2) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1) /\ (deg_tm_co k_ x2)
  | (g_CAppCong x0 x1 x2) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1) /\ (deg_tm_co k_ x2)
  | (g_CPiSnd x0 x1 x2) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1) /\ (deg_tm_co k_ x2)
  | (g_Cast x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  | (g_EqCong x0 x1 x2) => (deg_tm_co k_ x0) /\ (deg_tm_tm k_ x1) /\ (deg_tm_co k_ x2)
  | (g_IsoConv x0 x1 x2) => (deg_tm_constraint k_ x0) /\ (deg_tm_constraint k_ x1) /\ (deg_tm_co k_ x2)
  | (g_Eta x0) => (deg_tm_tm k_ x0)
  | (g_Left x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  | (g_Right x0 x1) => (deg_tm_co k_ x0) /\ (deg_tm_co k_ x1)
  end
.

Fixpoint deg_co_brs (k_:nat) (t_:brs) {struct t_} : Prop :=
  match t_ with
  | br_None => True
  | (br_One x0 x1 x2) => (deg_co_tm k_ x1) /\ (deg_co_brs k_ x2)
  end
with deg_co_tm (k_:nat) (t_:tm) {struct t_} : Prop :=
  match t_ with
  | a_Star => True
  | (a_Var_b x0) => True
  | (a_Var_f x0) => True
  | (a_Abs x0 x1 x2) => (deg_co_tm k_ x1) /\ (deg_co_tm k_ x2)
  | (a_UAbs x0 x1) => (deg_co_tm k_ x1)
  | (a_App x0 x1 x2) => (deg_co_tm k_ x0) /\ (deg_co_tm k_ x2)
  | (a_Fam x0) => True
  | (a_Const x0) => True
  | (a_Pi x0 x1 x2) => (deg_co_tm k_ x1) /\ (deg_co_tm k_ x2)
  | (a_Conv x0 x1) => (deg_co_tm k_ x0) /\ (deg_co_co k_ x1)
  | (a_CPi x0 x1) => (deg_co_constraint k_ x0) /\ (deg_co_tm (S k_) x1)
  | (a_CAbs x0 x1) => (deg_co_constraint k_ x0) /\ (deg_co_tm (S k_) x1)
  | (a_UCAbs x0) => (deg_co_tm (S k_) x0)
  | (a_CApp x0 x1) => (deg_co_tm k_ x0) /\ (deg_co_co k_ x1)
  | a_Bullet => True
  | (a_DataCon x0) => True
  | (a_Case x0 x1) => (deg_co_tm k_ x0) /\ (deg_co_brs k_ x1)
  end
with deg_co_constraint (k_:nat) (t_:constraint) {struct t_} : Prop :=
  match t_ with
  | (Eq x0 x1 x2) => (deg_co_tm k_ x0) /\ (deg_co_tm k_ x1) /\ (deg_co_tm k_ x2)
  end
with deg_co_co (k_:nat) (t_:co) {struct t_} : Prop :=
  match t_ with
  | g_Triv => True
  | (g_Var_b x0) => x0 < k_
  | (g_Var_f x0) => True
  | (g_Beta x0 x1) => (deg_co_tm k_ x0) /\ (deg_co_tm k_ x1)
  | (g_Refl x0) => (deg_co_tm k_ x0)
  | (g_Refl2 x0 x1 x2) => (deg_co_tm k_ x0) /\ (deg_co_tm k_ x1) /\ (deg_co_co k_ x2)
  | (g_Sym x0) => (deg_co_co k_ x0)
  | (g_Trans x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1)
  | (g_PiCong x0 x1 x2) => (deg_co_co k_ x1) /\ (deg_co_co k_ x2)
  | (g_AbsCong x0 x1 x2) => (deg_co_co k_ x1) /\ (deg_co_co k_ x2)
  | (g_AppCong x0 x1 x2) => (deg_co_co k_ x0) /\ (deg_co_co k_ x2)
  | (g_PiFst x0) => (deg_co_co k_ x0)
  | (g_CPiFst x0) => (deg_co_co k_ x0)
  | (g_IsoSnd x0) => (deg_co_co k_ x0)
  | (g_PiSnd x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1)
  | (g_CPiCong x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co (S k_) x1)
  | (g_CAbsCong x0 x1 x2) => (deg_co_co k_ x0) /\ (deg_co_co (S k_) x1) /\ (deg_co_co k_ x2)
  | (g_CAppCong x0 x1 x2) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1) /\ (deg_co_co k_ x2)
  | (g_CPiSnd x0 x1 x2) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1) /\ (deg_co_co k_ x2)
  | (g_Cast x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1)
  | (g_EqCong x0 x1 x2) => (deg_co_co k_ x0) /\ (deg_co_tm k_ x1) /\ (deg_co_co k_ x2)
  | (g_IsoConv x0 x1 x2) => (deg_co_constraint k_ x0) /\ (deg_co_constraint k_ x1) /\ (deg_co_co k_ x2)
  | (g_Eta x0) => (deg_co_tm k_ x0)
  | (g_Left x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1)
  | (g_Right x0 x1) => (deg_co_co k_ x0) /\ (deg_co_co k_ x1)
  end
.

Fixpoint size_brs  (t_:brs) {struct t_} : nat :=
  match t_ with
  | br_None => 1
  | (br_One x0 x1 x2) => 1 + (size_tm x1) + (size_brs x2)
  end
with size_tm  (t_:tm) {struct t_} : nat :=
  match t_ with
  | a_Star => 1
  | (a_Var_b x0) => 1
  | (a_Var_f x0) => 1
  | (a_Abs x0 x1 x2) => 1 + (size_tm x1) + (size_tm x2)
  | (a_UAbs x0 x1) => 1 + (size_tm x1)
  | (a_App x0 x1 x2) => 1 + (size_tm x0) + (size_tm x2)
  | (a_Fam x0) => 1
  | (a_Const x0) => 1
  | (a_Pi x0 x1 x2) => 1 + (size_tm x1) + (size_tm x2)
  | (a_Conv x0 x1) => 1 + (size_tm x0) + (size_co x1)
  | (a_CPi x0 x1) => 1 + (size_constraint x0) + (size_tm x1)
  | (a_CAbs x0 x1) => 1 + (size_constraint x0) + (size_tm x1)
  | (a_UCAbs x0) => 1 + (size_tm x0)
  | (a_CApp x0 x1) => 1 + (size_tm x0) + (size_co x1)
  | a_Bullet => 1
  | (a_DataCon x0) => 1
  | (a_Case x0 x1) => 1 + (size_tm x0) + (size_brs x1)
  end
with size_constraint  (t_:constraint) {struct t_} : nat :=
  match t_ with
  | (Eq x0 x1 x2) => 1 + (size_tm x0) + (size_tm x1) + (size_tm x2)
  end
with size_co  (t_:co) {struct t_} : nat :=
  match t_ with
  | g_Triv => 1
  | (g_Var_b x0) => 1
  | (g_Var_f x0) => 1
  | (g_Beta x0 x1) => 1 + (size_tm x0) + (size_tm x1)
  | (g_Refl x0) => 1 + (size_tm x0)
  | (g_Refl2 x0 x1 x2) => 1 + (size_tm x0) + (size_tm x1) + (size_co x2)
  | (g_Sym x0) => 1 + (size_co x0)
  | (g_Trans x0 x1) => 1 + (size_co x0) + (size_co x1)
  | (g_PiCong x0 x1 x2) => 1 + (size_co x1) + (size_co x2)
  | (g_AbsCong x0 x1 x2) => 1 + (size_co x1) + (size_co x2)
  | (g_AppCong x0 x1 x2) => 1 + (size_co x0) + (size_co x2)
  | (g_PiFst x0) => 1 + (size_co x0)
  | (g_CPiFst x0) => 1 + (size_co x0)
  | (g_IsoSnd x0) => 1 + (size_co x0)
  | (g_PiSnd x0 x1) => 1 + (size_co x0) + (size_co x1)
  | (g_CPiCong x0 x1) => 1 + (size_co x0) + (size_co x1)
  | (g_CAbsCong x0 x1 x2) => 1 + (size_co x0) + (size_co x1) + (size_co x2)
  | (g_CAppCong x0 x1 x2) => 1 + (size_co x0) + (size_co x1) + (size_co x2)
  | (g_CPiSnd x0 x1 x2) => 1 + (size_co x0) + (size_co x1) + (size_co x2)
  | (g_Cast x0 x1) => 1 + (size_co x0) + (size_co x1)
  | (g_EqCong x0 x1 x2) => 1 + (size_co x0) + (size_tm x1) + (size_co x2)
  | (g_IsoConv x0 x1 x2) => 1 + (size_constraint x0) + (size_constraint x1) + (size_co x2)
  | (g_Eta x0) => 1 + (size_tm x0)
  | (g_Left x0 x1) => 1 + (size_co x0) + (size_co x1)
  | (g_Right x0 x1) => 1 + (size_co x0) + (size_co x1)
  end
.

Definition close_tm_wrt_tm x t := close_tm_wrt_tm_rec 0 x t.
Definition close_tm_wrt_co c t := close_tm_wrt_co_rec 0 c t.
Definition close_co_wrt_tm x t := close_co_wrt_tm_rec 0 x t.
Definition close_co_wrt_co c t := close_co_wrt_co_rec 0 c t.

(* ===== from SynL.v ===== *)

Arguments lt_eq_lt_dec : simpl never.
Arguments lt_dec : simpl never.
Ltac dsplit := repeat match goal with
  | [ H : _ /\ _ |- _ ] => destruct H
  | [ H : True |- _ ] => clear H
  | [ |- _ /\ _ ] => split
  | [ |- True ] => exact I
  end.

Ltac var_cases := repeat match goal with
  | [ |- context [lt_eq_lt_dec ?n ?k] ] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl
  | [ |- context [lt_dec ?n ?k] ] => destruct (lt_dec n k); simpl
  | [ |- context [ if ?e then _ else _ ] ] => destruct e; subst; simpl
  end.

Lemma deg_tm_mono :
 (forall t n m, deg_tm_tm n t -> n <= m -> deg_tm_tm m t) /\
 (forall t n m, deg_tm_brs n t -> n <= m -> deg_tm_brs m t) /\
 (forall t n m, deg_tm_co n t -> n <= m -> deg_tm_co m t) /\
 (forall t n m, deg_tm_constraint n t -> n <= m -> deg_tm_constraint m t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; eauto; try lia;
  match goal with [ H : forall n m, _ -> n <= m -> _ |- _ ] => eapply H; eauto; lia end.
Qed.

Lemma deg_co_mono :
 (forall t n m, deg_co_tm n t -> n <= m -> deg_co_tm m t) /\
 (forall t n m, deg_co_brs n t -> n <= m -> deg_co_brs m t) /\
 (forall t n m, deg_co_co n t -> n <= m -> deg_co_co m t) /\
 (forall t n m, deg_co_constraint n t -> n <= m -> deg_co_constraint m t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; eauto; try lia;
  match goal with [ H : forall n m, _ -> n <= m -> _ |- _ ] => eapply H; eauto; lia end.
Qed.

Lemma open_tm_deg :
 (forall t n k u, deg_tm_tm n t -> n <= k -> open_tm_wrt_tm_rec k u t = t) /\
 (forall t n k u, deg_tm_brs n t -> n <= k -> open_brs_wrt_tm_rec k u t = t) /\
 (forall t n k u, deg_tm_co n t -> n <= k -> open_co_wrt_tm_rec k u t = t) /\
 (forall t n k u, deg_tm_constraint n t -> n <= k -> open_constraint_wrt_tm_rec k u t = t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  f_equal; eauto;
  match goal with [ H : forall n k u, _ -> n <= k -> _ |- _ ] => eapply H; eauto; lia end.
Qed.

Lemma open_co_deg :
 (forall t n k u, deg_co_tm n t -> n <= k -> open_tm_wrt_co_rec k u t = t) /\
 (forall t n k u, deg_co_brs n t -> n <= k -> open_brs_wrt_co_rec k u t = t) /\
 (forall t n k u, deg_co_co n t -> n <= k -> open_co_wrt_co_rec k u t = t) /\
 (forall t n k u, deg_co_constraint n t -> n <= k -> open_constraint_wrt_co_rec k u t = t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  f_equal; eauto;
  match goal with [ H : forall n k u, _ -> n <= k -> _ |- _ ] => eapply H; eauto; lia end.
Qed.

Lemma deg_tm_open :
 (forall t n u, deg_tm_tm (S n) t -> deg_tm_tm n u -> deg_tm_tm n (open_tm_wrt_tm_rec n u t)) /\
 (forall t n u, deg_tm_brs (S n) t -> deg_tm_tm n u -> deg_tm_brs n (open_brs_wrt_tm_rec n u t)) /\
 (forall t n u, deg_tm_co (S n) t -> deg_tm_tm n u -> deg_tm_co n (open_co_wrt_tm_rec n u t)) /\
 (forall t n u, deg_tm_constraint (S n) t -> deg_tm_tm n u -> deg_tm_constraint n (open_constraint_wrt_tm_rec n u t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  eauto using (proj1 deg_tm_mono).
Qed.

Lemma deg_co_open_tm :
 (forall t m n u, deg_co_tm m t -> deg_co_tm m u -> deg_co_tm m (open_tm_wrt_tm_rec n u t)) /\
 (forall t m n u, deg_co_brs m t -> deg_co_tm m u -> deg_co_brs m (open_brs_wrt_tm_rec n u t)) /\
 (forall t m n u, deg_co_co m t -> deg_co_tm m u -> deg_co_co m (open_co_wrt_tm_rec n u t)) /\
 (forall t m n u, deg_co_constraint m t -> deg_co_tm m u -> deg_co_constraint m (open_constraint_wrt_tm_rec n u t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  eauto using (proj1 deg_co_mono).
Qed.

Lemma deg_co_open :
 (forall t n u, deg_co_tm (S n) t -> deg_co_co n u -> deg_co_tm n (open_tm_wrt_co_rec n u t)) /\
 (forall t n u, deg_co_brs (S n) t -> deg_co_co n u -> deg_co_brs n (open_brs_wrt_co_rec n u t)) /\
 (forall t n u, deg_co_co (S n) t -> deg_co_co n u -> deg_co_co n (open_co_wrt_co_rec n u t)) /\
 (forall t n u, deg_co_constraint (S n) t -> deg_co_co n u -> deg_co_constraint n (open_constraint_wrt_co_rec n u t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  eauto using (proj1 (proj2 (proj2 deg_co_mono))).
Qed.

Lemma deg_tm_open_co :
 (forall t m n u, deg_tm_tm m t -> deg_tm_co m u -> deg_tm_tm m (open_tm_wrt_co_rec n u t)) /\
 (forall t m n u, deg_tm_brs m t -> deg_tm_co m u -> deg_tm_brs m (open_brs_wrt_co_rec n u t)) /\
 (forall t m n u, deg_tm_co m t -> deg_tm_co m u -> deg_tm_co m (open_co_wrt_co_rec n u t)) /\
 (forall t m n u, deg_tm_constraint m t -> deg_tm_co m u -> deg_tm_constraint m (open_constraint_wrt_co_rec n u t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; try lia; auto;
  eauto using (proj1 (proj2 (proj2 deg_tm_mono))).
Qed.

Lemma deg_tm_open_rev :
 (forall t n u, deg_tm_tm n (open_tm_wrt_tm_rec n u t) -> deg_tm_tm (S n) t) /\
 (forall t n u, deg_tm_brs n (open_brs_wrt_tm_rec n u t) -> deg_tm_brs (S n) t) /\
 (forall t n u, deg_tm_co n (open_co_wrt_tm_rec n u t) -> deg_tm_co (S n) t) /\
 (forall t n u, deg_tm_constraint n (open_constraint_wrt_tm_rec n u t) -> deg_tm_constraint (S n) t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; auto;
  try (revert H; var_cases; simpl; intros; lia); eauto.
Qed.

Lemma deg_co_open_tm_rev :
 (forall t m n u, deg_co_tm m (open_tm_wrt_tm_rec n u t) -> deg_co_tm m t) /\
 (forall t m n u, deg_co_brs m (open_brs_wrt_tm_rec n u t) -> deg_co_brs m t) /\
 (forall t m n u, deg_co_co m (open_co_wrt_tm_rec n u t) -> deg_co_co m t) /\
 (forall t m n u, deg_co_constraint m (open_constraint_wrt_tm_rec n u t) -> deg_co_constraint m t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; auto; eauto.
Qed.

Lemma deg_co_open_rev :
 (forall t n u, deg_co_tm n (open_tm_wrt_co_rec n u t) -> deg_co_tm (S n) t) /\
 (forall t n u, deg_co_brs n (open_brs_wrt_co_rec n u t) -> deg_co_brs (S n) t) /\
 (forall t n u, deg_co_co n (open_co_wrt_co_rec n u t) -> deg_co_co (S n) t) /\
 (forall t n u, deg_co_constraint n (open_constraint_wrt_co_rec n u t) -> deg_co_constraint (S n) t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; auto;
  try (revert H; var_cases; simpl; intros; lia); eauto.
Qed.

Lemma deg_tm_open_co_rev :
 (forall t m n u, deg_tm_tm m (open_tm_wrt_co_rec n u t) -> deg_tm_tm m t) /\
 (forall t m n u, deg_tm_brs m (open_brs_wrt_co_rec n u t) -> deg_tm_brs m t) /\
 (forall t m n u, deg_tm_co m (open_co_wrt_co_rec n u t) -> deg_tm_co m t) /\
 (forall t m n u, deg_tm_constraint m (open_constraint_wrt_co_rec n u t) -> deg_tm_constraint m t).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; auto; eauto.
Qed.

Lemma size_open_tm :
 (forall t k x, size_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = size_tm t) /\
 (forall t k x, size_brs (open_brs_wrt_tm_rec k (a_Var_f x) t) = size_brs t) /\
 (forall t k x, size_co (open_co_wrt_tm_rec k (a_Var_f x) t) = size_co t) /\
 (forall t k x, size_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) t) = size_constraint t).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; auto.
Qed.

Lemma size_open_co :
 (forall t k x, size_tm (open_tm_wrt_co_rec k (g_Var_f x) t) = size_tm t) /\
 (forall t k x, size_brs (open_brs_wrt_co_rec k (g_Var_f x) t) = size_brs t) /\
 (forall t k x, size_co (open_co_wrt_co_rec k (g_Var_f x) t) = size_co t) /\
 (forall t k x, size_constraint (open_constraint_wrt_co_rec k (g_Var_f x) t) = size_constraint t).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; auto.
Qed.

Scheme lc_tm_ind' := Induction for lc_tm Sort Prop
with lc_brs_ind' := Induction for lc_brs Sort Prop
with lc_co_ind' := Induction for lc_co Sort Prop
with lc_constraint_ind' := Induction for lc_constraint Sort Prop.
Combined Scheme lc_mutind from lc_tm_ind', lc_brs_ind', lc_co_ind', lc_constraint_ind'.

Definition anyatom : atom := proj1_sig (atom_fresh empty).

Lemma lc_deg :
 (forall t, lc_tm t -> deg_tm_tm 0 t /\ deg_co_tm 0 t) /\
 (forall t, lc_brs t -> deg_tm_brs 0 t /\ deg_co_brs 0 t) /\
 (forall t, lc_co t -> deg_tm_co 0 t /\ deg_co_co 0 t) /\
 (forall t, lc_constraint t -> deg_tm_constraint 0 t /\ deg_co_constraint 0 t).
Proof.
  apply lc_mutind; intros; simpl in *; dsplit; auto;
  repeat match goal with
  | [ H : forall x, _ /\ _ |- _ ] => destruct (H anyatom); clear H
  end;
  eauto using (proj1 deg_tm_open_rev), (proj1 deg_co_open_tm_rev),
    (proj1 (proj2 (proj2 deg_tm_open_rev))), (proj1 (proj2 (proj2 deg_co_open_tm_rev))),
    (proj1 deg_co_open_rev), (proj1 deg_tm_open_co_rev),
    (proj1 (proj2 (proj2 deg_co_open_rev))), (proj1 (proj2 (proj2 deg_tm_open_co_rev))).
Qed.


Ltac unf := unfold open_tm_wrt_tm, open_tm_wrt_co, open_co_wrt_tm, open_co_wrt_co in *.

Lemma deg_lc_size : forall s,
 (forall t, size_tm t <= s -> deg_tm_tm 0 t -> deg_co_tm 0 t -> lc_tm t) /\
 (forall t, size_brs t <= s -> deg_tm_brs 0 t -> deg_co_brs 0 t -> lc_brs t) /\
 (forall t, size_co t <= s -> deg_tm_co 0 t -> deg_co_co 0 t -> lc_co t) /\
 (forall t, size_constraint t <= s -> deg_tm_constraint 0 t -> deg_co_constraint 0 t -> lc_constraint t).
Proof.
  induction s.
  - repeat split; intros t; destruct t; simpl; intros; lia.
  - destruct IHs as [IHt [IHb [IHc IHp]]].
    repeat split; intros t; destruct t; simpl; intros; dsplit; try lia; constructor.
    all: try (intro x).
    all: first [ apply IHt | apply IHb | apply IHc | apply IHp ].
    all: unf; try rewrite (proj1 size_open_tm); try rewrite (proj1 size_open_co);
    try rewrite (proj1 (proj2 (proj2 size_open_tm))); try rewrite (proj1 (proj2 (proj2 size_open_co)));
    try lia; auto.
    all: first [ apply (proj1 deg_tm_open) | apply (proj1 deg_co_open_tm)
          | apply (proj1 deg_co_open) | apply (proj1 deg_tm_open_co)
          | apply (proj1 (proj2 (proj2 deg_tm_open))) | apply (proj1 (proj2 (proj2 deg_co_open_tm)))
          | apply (proj1 (proj2 (proj2 deg_co_open))) | apply (proj1 (proj2 (proj2 deg_tm_open_co))) ];
    simpl; auto.
Qed.

Lemma deg_lc_tm : forall t, deg_tm_tm 0 t -> deg_co_tm 0 t -> lc_tm t.
Proof. intros. eapply (deg_lc_size (size_tm t)); eauto. Qed.
Lemma deg_lc_co : forall t, deg_tm_co 0 t -> deg_co_co 0 t -> lc_co t.
Proof. intros. eapply (deg_lc_size (size_co t)); eauto. Qed.
Lemma deg_lc_constraint : forall t, deg_tm_constraint 0 t -> deg_co_constraint 0 t -> lc_constraint t.
Proof. intros. eapply (deg_lc_size (size_constraint t)); eauto. Qed.
Lemma lc_deg_tm : forall t, lc_tm t -> deg_tm_tm 0 t /\ deg_co_tm 0 t.
Proof. apply lc_deg. Qed.
Lemma lc_deg_co : forall t, lc_co t -> deg_tm_co 0 t /\ deg_co_co 0 t.
Proof. apply lc_deg. Qed.
Lemma lc_deg_constraint : forall t, lc_constraint t -> deg_tm_constraint 0 t /\ deg_co_constraint 0 t.
Proof. apply lc_deg. Qed.

(* ===== from SynL2.v ===== *)

Ltac inst_k := repeat match goal with
  | [ H : forall (_:nat) (_:?T), _ , k : nat, u : ?T |- _ ] =>
      pose proof (H k u); pose proof (H (S k) u); clear H
  end.

Lemma fv_tm_open_lower :
 (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u t)) /\
 (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k u t)) /\
 (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k u t)) /\
 (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_tm_open_co_lower :
 (forall t k u, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k u t)) /\
 (forall t k u, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k u t)) /\
 (forall t k u, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k u t)) /\
 (forall t k u, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_co_open_lower :
 (forall t k u, fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_co_rec k u t)) /\
 (forall t k u, fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_co_rec k u t)) /\
 (forall t k u, fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_co_rec k u t)) /\
 (forall t k u, fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_co_rec k u t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_co_open_tm_lower :
 (forall t k u, fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_tm_rec k u t)) /\
 (forall t k u, fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_tm_rec k u t)) /\
 (forall t k u, fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_tm_rec k u t)) /\
 (forall t k u, fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_tm_rec k u t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_tm_open_upper :
 (forall t k u, fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_tm t) /\
 (forall t k u, fv_tm_tm_brs (open_brs_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_brs t) /\
 (forall t k u, fv_tm_tm_co (open_co_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_co t) /\
 (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_tm_tm_tm u \u fv_tm_tm_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_tm_open_co_upper :
 (forall t k u, fv_tm_tm_tm (open_tm_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_tm t) /\
 (forall t k u, fv_tm_tm_brs (open_brs_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_brs t) /\
 (forall t k u, fv_tm_tm_co (open_co_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_co t) /\
 (forall t k u, fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_tm_tm_co u \u fv_tm_tm_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_co_open_upper :
 (forall t k u, fv_co_co_tm (open_tm_wrt_co_rec k u t) [<=] fv_co_co_co u \u fv_co_co_tm t) /\
 (forall t k u, fv_co_co_brs (open_brs_wrt_co_rec k u t) [<=] fv_co_co_co u \u fv_co_co_brs t) /\
 (forall t k u, fv_co_co_co (open_co_wrt_co_rec k u t) [<=] fv_co_co_co u \u fv_co_co_co t) /\
 (forall t k u, fv_co_co_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_co_co_co u \u fv_co_co_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma fv_co_open_tm_upper :
 (forall t k u, fv_co_co_tm (open_tm_wrt_tm_rec k u t) [<=] fv_co_co_tm u \u fv_co_co_tm t) /\
 (forall t k u, fv_co_co_brs (open_brs_wrt_tm_rec k u t) [<=] fv_co_co_tm u \u fv_co_co_brs t) /\
 (forall t k u, fv_co_co_co (open_co_wrt_tm_rec k u t) [<=] fv_co_co_tm u \u fv_co_co_co t) /\
 (forall t k u, fv_co_co_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_co_co_tm u \u fv_co_co_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_k; fsetdec. Qed.

Lemma tm_subst_fresh :
 (forall t u x, x `notin` fv_tm_tm_tm t -> tm_subst_tm_tm u x t = t) /\
 (forall t u x, x `notin` fv_tm_tm_brs t -> tm_subst_tm_brs u x t = t) /\
 (forall t u x, x `notin` fv_tm_tm_co t -> tm_subst_tm_co u x t = t) /\
 (forall t u x, x `notin` fv_tm_tm_constraint t -> tm_subst_tm_constraint u x t = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; f_equal; eauto. Qed.

Lemma co_subst_fresh :
 (forall t u x, x `notin` fv_co_co_tm t -> co_subst_co_tm u x t = t) /\
 (forall t u x, x `notin` fv_co_co_brs t -> co_subst_co_brs u x t = t) /\
 (forall t u x, x `notin` fv_co_co_co t -> co_subst_co_co u x t = t) /\
 (forall t u x, x `notin` fv_co_co_constraint t -> co_subst_co_constraint u x t = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; f_equal; eauto. Qed.

Lemma tm_subst_open_tm :
 (forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_tm u x t)) /\
 (forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_brs u x (open_brs_wrt_tm_rec k v t) = open_brs_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_brs u x t)) /\
 (forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_tm_rec k v t) = open_co_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_co u x t)) /\
 (forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k v t) = open_constraint_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; f_equal; eauto.
  symmetry; eapply (proj1 open_tm_deg); eauto; lia.
Qed.

Lemma tm_subst_open_co :
 (forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_co_rec k v t) = open_tm_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_tm u x t)) /\
 (forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_brs u x (open_brs_wrt_co_rec k v t) = open_brs_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_brs u x t)) /\
 (forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_co_rec k v t) = open_co_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_co u x t)) /\
 (forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_constraint u x (open_constraint_wrt_co_rec k v t) = open_constraint_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; f_equal; eauto.
  symmetry; eapply (proj1 open_co_deg); eauto; lia.
Qed.

Lemma co_subst_open_tm :
 (forall t k v u x, deg_tm_co 0 u -> co_subst_co_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_tm u x t)) /\
 (forall t k v u x, deg_tm_co 0 u -> co_subst_co_brs u x (open_brs_wrt_tm_rec k v t) = open_brs_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_brs u x t)) /\
 (forall t k v u x, deg_tm_co 0 u -> co_subst_co_co u x (open_co_wrt_tm_rec k v t) = open_co_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_co u x t)) /\
 (forall t k v u x, deg_tm_co 0 u -> co_subst_co_constraint u x (open_constraint_wrt_tm_rec k v t) = open_constraint_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; f_equal; eauto.
  symmetry; eapply (proj1 (proj2 (proj2 open_tm_deg))); eauto; lia.
Qed.

Lemma co_subst_open_co :
 (forall t k v u x, deg_co_co 0 u -> co_subst_co_tm u x (open_tm_wrt_co_rec k v t) = open_tm_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_tm u x t)) /\
 (forall t k v u x, deg_co_co 0 u -> co_subst_co_brs u x (open_brs_wrt_co_rec k v t) = open_brs_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_brs u x t)) /\
 (forall t k v u x, deg_co_co 0 u -> co_subst_co_co u x (open_co_wrt_co_rec k v t) = open_co_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_co u x t)) /\
 (forall t k v u x, deg_co_co 0 u -> co_subst_co_constraint u x (open_constraint_wrt_co_rec k v t) = open_constraint_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; f_equal; eauto.
  symmetry; eapply (proj1 (proj2 (proj2 open_co_deg))); eauto; lia.
Qed.

Lemma tm_subst_intro :
 (forall t k u x, x `notin` fv_tm_tm_tm t -> open_tm_wrt_tm_rec k u t = tm_subst_tm_tm u x (open_tm_wrt_tm_rec k (a_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_tm_tm_brs t -> open_brs_wrt_tm_rec k u t = tm_subst_tm_brs u x (open_brs_wrt_tm_rec k (a_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_tm_tm_co t -> open_co_wrt_tm_rec k u t = tm_subst_tm_co u x (open_co_wrt_tm_rec k (a_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_tm_tm_constraint t -> open_constraint_wrt_tm_rec k u t = tm_subst_tm_constraint u x (open_constraint_wrt_tm_rec k (a_Var_f x) t)).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; f_equal; eauto. Qed.

Lemma co_subst_intro :
 (forall t k u x, x `notin` fv_co_co_tm t -> open_tm_wrt_co_rec k u t = co_subst_co_tm u x (open_tm_wrt_co_rec k (g_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_co_co_brs t -> open_brs_wrt_co_rec k u t = co_subst_co_brs u x (open_brs_wrt_co_rec k (g_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_co_co_co t -> open_co_wrt_co_rec k u t = co_subst_co_co u x (open_co_wrt_co_rec k (g_Var_f x) t)) /\
 (forall t k u x, x `notin` fv_co_co_constraint t -> open_constraint_wrt_co_rec k u t = co_subst_co_constraint u x (open_constraint_wrt_co_rec k (g_Var_f x) t)).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; f_equal; eauto. Qed.

Lemma close_open_tm :
 (forall t k x, x `notin` fv_tm_tm_tm t -> close_tm_wrt_tm_rec k x (open_tm_wrt_tm_rec k (a_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_tm_tm_brs t -> close_brs_wrt_tm_rec k x (open_brs_wrt_tm_rec k (a_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_tm_tm_co t -> close_co_wrt_tm_rec k x (open_co_wrt_tm_rec k (a_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_tm_tm_constraint t -> close_constraint_wrt_tm_rec k x (open_constraint_wrt_tm_rec k (a_Var_f x) t) = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; try lia; f_equal; eauto; lia. Qed.

Lemma close_open_co :
 (forall t k x, x `notin` fv_co_co_tm t -> close_tm_wrt_co_rec k x (open_tm_wrt_co_rec k (g_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_co_co_brs t -> close_brs_wrt_co_rec k x (open_brs_wrt_co_rec k (g_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_co_co_co t -> close_co_wrt_co_rec k x (open_co_wrt_co_rec k (g_Var_f x) t) = t) /\
 (forall t k x, x `notin` fv_co_co_constraint t -> close_constraint_wrt_co_rec k x (open_constraint_wrt_co_rec k (g_Var_f x) t) = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; try lia; f_equal; eauto; lia. Qed.

Lemma open_close_tm :
 (forall t k x, open_tm_wrt_tm_rec k (a_Var_f x) (close_tm_wrt_tm_rec k x t) = t) /\
 (forall t k x, open_brs_wrt_tm_rec k (a_Var_f x) (close_brs_wrt_tm_rec k x t) = t) /\
 (forall t k x, open_co_wrt_tm_rec k (a_Var_f x) (close_co_wrt_tm_rec k x t) = t) /\
 (forall t k x, open_constraint_wrt_tm_rec k (a_Var_f x) (close_constraint_wrt_tm_rec k x t) = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; try lia; f_equal; eauto; lia. Qed.

Lemma open_close_co :
 (forall t k x, open_tm_wrt_co_rec k (g_Var_f x) (close_tm_wrt_co_rec k x t) = t) /\
 (forall t k x, open_brs_wrt_co_rec k (g_Var_f x) (close_brs_wrt_co_rec k x t) = t) /\
 (forall t k x, open_co_wrt_co_rec k (g_Var_f x) (close_co_wrt_co_rec k x t) = t) /\
 (forall t k x, open_constraint_wrt_co_rec k (g_Var_f x) (close_constraint_wrt_co_rec k x t) = t).
Proof. apply syn_mutind; intros; simpl in *; var_cases; try fsetdec; try lia; f_equal; eauto; lia. Qed.

Lemma fv_close_tm :
 (forall t k x, fv_tm_tm_tm (close_tm_wrt_tm_rec k x t) [<=] remove x (fv_tm_tm_tm t)) /\
 (forall t k x, fv_tm_tm_brs (close_brs_wrt_tm_rec k x t) [<=] remove x (fv_tm_tm_brs t)) /\
 (forall t k x, fv_tm_tm_co (close_co_wrt_tm_rec k x t) [<=] remove x (fv_tm_tm_co t)) /\
 (forall t k x, fv_tm_tm_constraint (close_constraint_wrt_tm_rec k x t) [<=] remove x (fv_tm_tm_constraint t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; try fsetdec;
  repeat match goal with [ H : forall (_:nat) (_:?T), _, k : nat, x : ?T |- _ ] =>
     pose proof (H k x); pose proof (H (S k) x); clear H end; fsetdec.
Qed.

Lemma fv_close_co :
 (forall t k x, fv_co_co_tm (close_tm_wrt_co_rec k x t) [<=] remove x (fv_co_co_tm t)) /\
 (forall t k x, fv_co_co_brs (close_brs_wrt_co_rec k x t) [<=] remove x (fv_co_co_brs t)) /\
 (forall t k x, fv_co_co_co (close_co_wrt_co_rec k x t) [<=] remove x (fv_co_co_co t)) /\
 (forall t k x, fv_co_co_constraint (close_constraint_wrt_co_rec k x t) [<=] remove x (fv_co_co_constraint t)).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; try fsetdec;
  repeat match goal with [ H : forall (_:nat) (_:?T), _, k : nat, x : ?T |- _ ] =>
     pose proof (H k x); pose proof (H (S k) x); clear H end; fsetdec.
Qed.

Lemma fv_co_close_tm :
 (forall t k x, fv_co_co_tm (close_tm_wrt_tm_rec k x t) [=] fv_co_co_tm t) /\
 (forall t k x, fv_co_co_brs (close_brs_wrt_tm_rec k x t) [=] fv_co_co_brs t) /\
 (forall t k x, fv_co_co_co (close_co_wrt_tm_rec k x t) [=] fv_co_co_co t) /\
 (forall t k x, fv_co_co_constraint (close_constraint_wrt_tm_rec k x t) [=] fv_co_co_constraint t).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; try fsetdec;
  repeat match goal with [ H : forall (_:nat) (_:?T), _, k : nat, x : ?T |- _ ] =>
     pose proof (H k x); pose proof (H (S k) x); clear H end; fsetdec.
Qed.

Lemma fv_tm_close_co :
 (forall t k x, fv_tm_tm_tm (close_tm_wrt_co_rec k x t) [=] fv_tm_tm_tm t) /\
 (forall t k x, fv_tm_tm_brs (close_brs_wrt_co_rec k x t) [=] fv_tm_tm_brs t) /\
 (forall t k x, fv_tm_tm_co (close_co_wrt_co_rec k x t) [=] fv_tm_tm_co t) /\
 (forall t k x, fv_tm_tm_constraint (close_constraint_wrt_co_rec k x t) [=] fv_tm_tm_constraint t).
Proof.
  apply syn_mutind; intros; simpl in *; var_cases; try fsetdec;
  repeat match goal with [ H : forall (_:nat) (_:?T), _, k : nat, x : ?T |- _ ] =>
     pose proof (H k x); pose proof (H (S k) x); clear H end; fsetdec.
Qed.

(* ===== from SynL3.v ===== *)

Lemma deg_tm_subst_tm :
 (forall t n u x, deg_tm_tm n t -> deg_tm_tm 0 u -> deg_tm_tm n (tm_subst_tm_tm u x t)) /\
 (forall t n u x, deg_tm_brs n t -> deg_tm_tm 0 u -> deg_tm_brs n (tm_subst_tm_brs u x t)) /\
 (forall t n u x, deg_tm_co n t -> deg_tm_tm 0 u -> deg_tm_co n (tm_subst_tm_co u x t)) /\
 (forall t n u x, deg_tm_constraint n t -> deg_tm_tm 0 u -> deg_tm_constraint n (tm_subst_tm_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; simpl; auto;
  eapply (proj1 deg_tm_mono); eauto; lia.
Qed.

Lemma deg_co_subst_tm :
 (forall t n u x, deg_co_tm n t -> deg_co_tm 0 u -> deg_co_tm n (tm_subst_tm_tm u x t)) /\
 (forall t n u x, deg_co_brs n t -> deg_co_tm 0 u -> deg_co_brs n (tm_subst_tm_brs u x t)) /\
 (forall t n u x, deg_co_co n t -> deg_co_tm 0 u -> deg_co_co n (tm_subst_tm_co u x t)) /\
 (forall t n u x, deg_co_constraint n t -> deg_co_tm 0 u -> deg_co_constraint n (tm_subst_tm_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; simpl; auto;
  eapply (proj1 deg_co_mono); eauto; lia.
Qed.

Lemma deg_tm_subst_co :
 (forall t n u x, deg_tm_tm n t -> deg_tm_co 0 u -> deg_tm_tm n (co_subst_co_tm u x t)) /\
 (forall t n u x, deg_tm_brs n t -> deg_tm_co 0 u -> deg_tm_brs n (co_subst_co_brs u x t)) /\
 (forall t n u x, deg_tm_co n t -> deg_tm_co 0 u -> deg_tm_co n (co_subst_co_co u x t)) /\
 (forall t n u x, deg_tm_constraint n t -> deg_tm_co 0 u -> deg_tm_constraint n (co_subst_co_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; simpl; auto;
  eapply (proj1 (proj2 (proj2 deg_tm_mono))); eauto; lia.
Qed.

Lemma deg_co_subst_co :
 (forall t n u x, deg_co_tm n t -> deg_co_co 0 u -> deg_co_tm n (co_subst_co_tm u x t)) /\
 (forall t n u x, deg_co_brs n t -> deg_co_co 0 u -> deg_co_brs n (co_subst_co_brs u x t)) /\
 (forall t n u x, deg_co_co n t -> deg_co_co 0 u -> deg_co_co n (co_subst_co_co u x t)) /\
 (forall t n u x, deg_co_constraint n t -> deg_co_co 0 u -> deg_co_constraint n (co_subst_co_constraint u x t)).
Proof.
  apply syn_mutind; intros; simpl in *; dsplit; var_cases; simpl; auto;
  eapply (proj1 (proj2 (proj2 deg_co_mono))); eauto; lia.
Qed.

Ltac inst_ux := repeat match goal with
  | [ H : forall (_:?U) (_:?T), _ , u : ?U, x : ?T |- _ ] => pose proof (H u x); clear H
  end.

Lemma fv_tm_subst_tm :
 (forall t u x, fv_tm_tm_tm (tm_subst_tm_tm u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_tm t)) /\
 (forall t u x, fv_tm_tm_brs (tm_subst_tm_brs u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_brs t)) /\
 (forall t u x, fv_tm_tm_co (tm_subst_tm_co u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_co t)) /\
 (forall t u x, fv_tm_tm_constraint (tm_subst_tm_constraint u x t) [<=] fv_tm_tm_tm u \u remove x (fv_tm_tm_constraint t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_ux; fsetdec. Qed.

Lemma fv_co_subst_tm :
 (forall t u x, fv_co_co_tm (tm_subst_tm_tm u x t) [<=] fv_co_co_tm u \u fv_co_co_tm t) /\
 (forall t u x, fv_co_co_brs (tm_subst_tm_brs u x t) [<=] fv_co_co_tm u \u fv_co_co_brs t) /\
 (forall t u x, fv_co_co_co (tm_subst_tm_co u x t) [<=] fv_co_co_tm u \u fv_co_co_co t) /\
 (forall t u x, fv_co_co_constraint (tm_subst_tm_constraint u x t) [<=] fv_co_co_tm u \u fv_co_co_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_ux; fsetdec. Qed.

Lemma fv_tm_subst_co :
 (forall t u x, fv_tm_tm_tm (co_subst_co_tm u x t) [<=] fv_tm_tm_co u \u fv_tm_tm_tm t) /\
 (forall t u x, fv_tm_tm_brs (co_subst_co_brs u x t) [<=] fv_tm_tm_co u \u fv_tm_tm_brs t) /\
 (forall t u x, fv_tm_tm_co (co_subst_co_co u x t) [<=] fv_tm_tm_co u \u fv_tm_tm_co t) /\
 (forall t u x, fv_tm_tm_constraint (co_subst_co_constraint u x t) [<=] fv_tm_tm_co u \u fv_tm_tm_constraint t).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_ux; fsetdec. Qed.

Lemma fv_co_subst_co :
 (forall t u x, fv_co_co_tm (co_subst_co_tm u x t) [<=] fv_co_co_co u \u remove x (fv_co_co_tm t)) /\
 (forall t u x, fv_co_co_brs (co_subst_co_brs u x t) [<=] fv_co_co_co u \u remove x (fv_co_co_brs t)) /\
 (forall t u x, fv_co_co_co (co_subst_co_co u x t) [<=] fv_co_co_co u \u remove x (fv_co_co_co t)) /\
 (forall t u x, fv_co_co_constraint (co_subst_co_constraint u x t) [<=] fv_co_co_co u \u remove x (fv_co_co_constraint t)).
Proof. apply syn_mutind; intros; simpl; var_cases; inst_ux; fsetdec. Qed.

(* erasure *)
Ltac erase_tac := intros; simpl in *;
  repeat match goal with [ r : relflag |- _ ] => destruct r end;
  simpl in *; var_cases; simpl; first [solve [auto] | f_equal; auto].

Lemma erase_open_tm :
 (forall t k u, erase_tm (open_tm_wrt_tm_rec k u t) = open_tm_wrt_tm_rec k (erase_tm u) (erase_tm t)) /\
 (forall t k u, erase_brs (open_brs_wrt_tm_rec k u t) = open_brs_wrt_tm_rec k (erase_tm u) (erase_brs t)) /\
 (forall t : co, True) /\
 (forall t k u, erase_constraint (open_constraint_wrt_tm_rec k u t) = open_constraint_wrt_tm_rec k (erase_tm u) (erase_constraint t)).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_open_co :
 (forall t k u, erase_tm (open_tm_wrt_co_rec k u t) = erase_tm t) /\
 (forall t k u, erase_brs (open_brs_wrt_co_rec k u t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t k u, erase_constraint (open_constraint_wrt_co_rec k u t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma open_co_erase :
 (forall t k u, open_tm_wrt_co_rec k u (erase_tm t) = erase_tm t) /\
 (forall t k u, open_brs_wrt_co_rec k u (erase_brs t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t k u, open_constraint_wrt_co_rec k u (erase_constraint t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_subst_tm :
 (forall t u x, erase_tm (tm_subst_tm_tm u x t) = tm_subst_tm_tm (erase_tm u) x (erase_tm t)) /\
 (forall t u x, erase_brs (tm_subst_tm_brs u x t) = tm_subst_tm_brs (erase_tm u) x (erase_brs t)) /\
 (forall t : co, True) /\
 (forall t u x, erase_constraint (tm_subst_tm_constraint u x t) = tm_subst_tm_constraint (erase_tm u) x (erase_constraint t)).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_subst_co :
 (forall t u x, erase_tm (co_subst_co_tm u x t) = erase_tm t) /\
 (forall t u x, erase_brs (co_subst_co_brs u x t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t u x, erase_constraint (co_subst_co_constraint u x t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma co_subst_erase :
 (forall t u x, co_subst_co_tm u x (erase_tm t) = erase_tm t) /\
 (forall t u x, co_subst_co_brs u x (erase_brs t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t u x, co_subst_co_constraint u x (erase_constraint t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_close_tm :
 (forall t k x, erase_tm (close_tm_wrt_tm_rec k x t) = close_tm_wrt_tm_rec k x (erase_tm t)) /\
 (forall t k x, erase_brs (close_brs_wrt_tm_rec k x t) = close_brs_wrt_tm_rec k x (erase_brs t)) /\
 (forall t : co, True) /\
 (forall t k x, erase_constraint (close_constraint_wrt_tm_rec k x t) = close_constraint_wrt_tm_rec k x (erase_constraint t)).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_close_co :
 (forall t k x, erase_tm (close_tm_wrt_co_rec k x t) = erase_tm t) /\
 (forall t k x, erase_brs (close_brs_wrt_co_rec k x t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t k x, erase_constraint (close_constraint_wrt_co_rec k x t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma close_co_erase :
 (forall t k x, close_tm_wrt_co_rec k x (erase_tm t) = erase_tm t) /\
 (forall t k x, close_brs_wrt_co_rec k x (erase_brs t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t k x, close_constraint_wrt_co_rec k x (erase_constraint t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma erase_idem :
 (forall t, erase_tm (erase_tm t) = erase_tm t) /\
 (forall t, erase_brs (erase_brs t) = erase_brs t) /\
 (forall t : co, True) /\
 (forall t, erase_constraint (erase_constraint t) = erase_constraint t).
Proof. apply syn_mutind; erase_tac. Qed.

Lemma fv_erase :
 (forall t, fv_tm_tm_tm (erase_tm t) [<=] fv_tm_tm_tm t) /\
 (forall t, fv_tm_tm_brs (erase_brs t) [<=] fv_tm_tm_brs t) /\
 (forall t : co, True) /\
 (forall t, fv_tm_tm_constraint (erase_constraint t) [<=] fv_tm_tm_constraint t).
Proof.
  apply syn_mutind; intros; simpl in *;
  repeat match goal with [ r : relflag |- _ ] => destruct r end; simpl in *; fsetdec.
Qed.

Lemma fv_co_erase :
 (forall t, fv_co_co_tm (erase_tm t) [=] empty) /\
 (forall t, fv_co_co_brs (erase_brs t) [=] empty) /\
 (forall t : co, True) /\
 (forall t, fv_co_co_constraint (erase_constraint t) [=] empty).
Proof.
  apply syn_mutind; intros; simpl in *;
  repeat match goal with [ r : relflag |- _ ] => destruct r end; simpl in *; fsetdec.
Qed.

Lemma deg_tm_erase :
 (forall t n, deg_tm_tm n t -> deg_tm_tm n (erase_tm t)) /\
 (forall t n, deg_tm_brs n t -> deg_tm_brs n (erase_brs t)) /\
 (forall t : co, True) /\
 (forall t n, deg_tm_constraint n t -> deg_tm_constraint n (erase_constraint t)).
Proof.
  apply syn_mutind; intros; simpl in *;
  repeat match goal with [ r : relflag |- _ ] => destruct r end; simpl in *; dsplit; auto.
Qed.

Lemma deg_co_erase :
 (forall t n, deg_co_tm n (erase_tm t)) /\
 (forall t n, deg_co_brs n (erase_brs t)) /\
 (forall t : co, True) /\
 (forall t n, deg_co_constraint n (erase_constraint t)).
Proof.
  apply syn_mutind; intros; simpl in *;
  repeat match goal with [ r : relflag |- _ ] => destruct r end; simpl in *; dsplit; auto.
Qed.

Lemma lc_erase : forall t, lc_tm t -> lc_tm (erase_tm t).
Proof.
  intros. apply lc_deg_tm in H. destruct H. apply deg_lc_tm.
  apply deg_tm_erase; auto. apply deg_co_erase.
Qed.

(* ===== from SynL4.v ===== *)

Lemma lc_tm_subst_tm : forall t u x, lc_tm t -> lc_tm u -> lc_tm (tm_subst_tm_tm u x t).
Proof.
  intros. apply lc_deg_tm in H. apply lc_deg_tm in H0. dsplit.
  apply deg_lc_tm. apply deg_tm_subst_tm; auto. apply deg_co_subst_tm; auto.
Qed.
Lemma lc_co_subst_tm : forall t u x, lc_co t -> lc_tm u -> lc_co (tm_subst_tm_co u x t).
Proof.
  intros. apply lc_deg_co in H. apply lc_deg_tm in H0. dsplit.
  apply deg_lc_co. apply deg_tm_subst_tm; auto. apply deg_co_subst_tm; auto.
Qed.
Lemma lc_constraint_subst_tm : forall t u x, lc_constraint t -> lc_tm u -> lc_constraint (tm_subst_tm_constraint u x t).
Proof.
  intros. apply lc_deg_constraint in H. apply lc_deg_tm in H0. dsplit.
  apply deg_lc_constraint. apply deg_tm_subst_tm; auto. apply deg_co_subst_tm; auto.
Qed.
Lemma lc_tm_subst_co : forall t u x, lc_tm t -> lc_co u -> lc_tm (co_subst_co_tm u x t).
Proof.
  intros. apply lc_deg_tm in H. apply lc_deg_co in H0. dsplit.
  apply deg_lc_tm. apply deg_tm_subst_co; auto. apply deg_co_subst_co; auto.
Qed.
Lemma lc_co_subst_co : forall t u x, lc_co t -> lc_co u -> lc_co (co_subst_co_co u x t).
Proof.
  intros. apply lc_deg_co in H. apply lc_deg_co in H0. dsplit.
  apply deg_lc_co. apply deg_tm_subst_co; auto. apply deg_co_subst_co; auto.
Qed.
Lemma lc_constraint_subst_co : forall t u x, lc_constraint t -> lc_co u -> lc_constraint (co_subst_co_constraint u x t).
Proof.
  intros. apply lc_deg_constraint in H. apply lc_deg_co in H0. dsplit.
  apply deg_lc_constraint. apply deg_tm_subst_co; auto. apply deg_co_subst_co; auto.
Qed.

Scheme CoercedValue_ind' := Induction for CoercedValue Sort Prop
with Value_ind' := Induction for Value Sort Prop.
Combined Scheme value_mutind from CoercedValue_ind', Value_ind'.

Lemma tm_subst_var_open : forall t u x y, y <> x -> deg_tm_tm 0 u ->
  tm_subst_tm_tm u x (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (tm_subst_tm_tm u x t) (a_Var_f y).
Proof.
  intros. unf. rewrite (proj1 tm_subst_open_tm); auto. simpl.
  destruct (y == x); try congruence; auto.
Qed.

Lemma co_subst_var_open : forall t u x y, y <> x -> deg_co_co 0 u ->
  co_subst_co_tm u x (open_tm_wrt_co t (g_Var_f y)) = open_tm_wrt_co (co_subst_co_tm u x t) (g_Var_f y).
Proof.
  intros. unf. rewrite (proj1 co_subst_open_co); auto. simpl.
  destruct (y == x); try congruence; auto.
Qed.

Lemma co_subst_var_open_tm : forall t u x y, deg_tm_co 0 u ->
  co_subst_co_tm u x (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (co_subst_co_tm u x t) (a_Var_f y).
Proof.
  intros. unf. rewrite (proj1 co_subst_open_tm); auto.
Qed.

Lemma tm_subst_var_open_co : forall t u x y, deg_co_tm 0 u ->
  tm_subst_tm_tm u x (open_tm_wrt_co t (g_Var_f y)) = open_tm_wrt_co (tm_subst_tm_tm u x t) (g_Var_f y).
Proof.
  intros. unf. rewrite (proj1 tm_subst_open_co); auto.
Qed.

Lemma Value_subst_tm :
  (forall a, CoercedValue a -> forall u x, lc_tm u -> CoercedValue (tm_subst_tm_tm u x a)) /\
  (forall a, Value a -> forall u x, lc_tm u -> Value (tm_subst_tm_tm u x a)).
Proof.
  apply value_mutind; intros; simpl.
  all: try match goal with [ H : lc_tm ?u |- _ ] => pose proof (lc_deg_tm _ H) end; dsplit.
  all: try (econstructor; try (match goal with [H : lc_tm ?T, Hu : lc_tm ?u |- lc_tm _ ] => apply (lc_tm_subst_tm T u _ H Hu) end); eauto using lc_tm_subst_tm, lc_co_subst_tm, lc_constraint_subst_tm;
            fail).
  all: match goal with [ H : forall y, y `notin` ?L -> _ |- context [tm_subst_tm_tm _ ?x _] ] =>
    first [apply (Value_UAbsIrrel (L \u {{x}})) | apply (Value_AbsIrrel (L \u {{x}}))] end;
    eauto using lc_tm_subst_tm; intros y Fr; rewrite <- tm_subst_var_open; auto.
Qed.

Lemma Value_subst_co :
  (forall a, CoercedValue a -> forall u x, lc_co u -> CoercedValue (co_subst_co_tm u x a)) /\
  (forall a, Value a -> forall u x, lc_co u -> Value (co_subst_co_tm u x a)).
Proof.
  apply value_mutind; intros; simpl.
  all: try match goal with [ H : lc_co ?u |- _ ] => pose proof (lc_deg_co _ H) end; dsplit.
  all: try (econstructor; try (match goal with [H : lc_tm ?T, Hu : lc_co ?u |- lc_tm _ ] => apply (lc_tm_subst_co T u _ H Hu) end); eauto using lc_tm_subst_co, lc_co_subst_co, lc_constraint_subst_co;
            fail).
  all: match goal with [ H : forall y, y `notin` ?L -> _ |- _ ] =>
    first [apply (Value_UAbsIrrel L) | apply (Value_AbsIrrel L)] end;
    eauto using lc_tm_subst_co; intros y Fr; rewrite <- co_subst_var_open_tm; auto.
Qed.

Lemma toplevel_inv : forall F a A, binds F (Ax a A) toplevel -> F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros. unfold toplevel, an_toplevel in H. simpl in H. destruct H as [H|H]; inversion H; auto.
Qed.

Lemma an_toplevel_inv : forall F a A, binds F (Ax a A) an_toplevel -> F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  intros. unfold an_toplevel in H. destruct H as [H|H]; inversion H; auto.
Qed.

Lemma Beta_subst_tm : forall a b, Beta a b -> forall u x, lc_tm u -> Beta (tm_subst_tm_tm u x a) (tm_subst_tm_tm u x b).
Proof.
  intros a b H; destruct H; intros u x Hu; pose proof (lc_deg_tm _ Hu); dsplit; simpl.
  - unfold open_tm_wrt_tm. rewrite (proj1 tm_subst_open_tm); auto.
    apply Beta_AppAbs; eauto using lc_tm_subst_tm.
    apply (proj2 Value_subst_tm) with (x:=x) (u:=u) in H0; auto.
  - unfold open_tm_wrt_co. rewrite (proj1 tm_subst_open_co); auto. simpl.
    apply Beta_CAppCAbs. apply (lc_tm_subst_tm _ u x) in H; auto.
  - apply toplevel_inv in H as HH; dsplit; subst.
    rewrite (proj1 tm_subst_fresh). eapply Beta_Axiom; eauto. simpl. fsetdec.
Qed.

Lemma Beta_subst_co : forall a b, Beta a b -> forall u x, lc_co u -> Beta (co_subst_co_tm u x a) (co_subst_co_tm u x b).
Proof.
  intros a b H; destruct H; intros u x Hu; pose proof (lc_deg_co _ Hu); dsplit; simpl.
  - unfold open_tm_wrt_tm. rewrite (proj1 co_subst_open_tm); auto.
    apply Beta_AppAbs; eauto using lc_tm_subst_co.
    apply (proj2 Value_subst_co) with (x:=x) (u:=u) in H0; auto.
  - unfold open_tm_wrt_co. rewrite (proj1 co_subst_open_co); auto. simpl.
    apply Beta_CAppCAbs. apply (lc_tm_subst_co _ u x) in H; auto.
  - apply toplevel_inv in H as HH; dsplit; subst.
    rewrite (proj1 co_subst_fresh). eapply Beta_Axiom; eauto. simpl. fsetdec.
Qed.

(* ===== from Ann.v ===== *)

Ltac gather_atoms ::=
  let A := gather_atoms_with (fun x : atoms => x) in
  let B := gather_atoms_with (fun x : atom => singleton x) in
  let C := gather_atoms_with (fun x : context => dom x) in
  let D1 := gather_atoms_with (fun x : tm => fv_tm_tm_tm x) in
  let D2 := gather_atoms_with (fun x : tm => fv_co_co_tm x) in
  let E1 := gather_atoms_with (fun x : co => fv_tm_tm_co x) in
  let E2 := gather_atoms_with (fun x : co => fv_co_co_co x) in
  let F1 := gather_atoms_with (fun x : constraint => fv_tm_tm_constraint x) in
  let F2 := gather_atoms_with (fun x : constraint => fv_co_co_constraint x) in
  constr:(A \u B \u C \u D1 \u D2 \u E1 \u E2 \u F1 \u F2).

Scheme ann_typing_ind' := Induction for AnnTyping Sort Prop
with ann_propwff_ind' := Induction for AnnPropWff Sort Prop
with ann_iso_ind' := Induction for AnnIso Sort Prop
with ann_defeq_ind' := Induction for AnnDefEq Sort Prop
with ann_ctx_ind' := Induction for AnnCtx Sort Prop.
Combined Scheme ann_mutind from ann_typing_ind', ann_propwff_ind', ann_iso_ind', ann_defeq_ind', ann_ctx_ind'.

Lemma ann_ctx_reg :
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G) /\
  (forall G, AnnCtx G -> True).
Proof. apply ann_mutind; intros; auto. Qed.

Lemma AnnTyping_ctx : forall G a A, AnnTyping G a A -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnPropWff_ctx : forall G phi, AnnPropWff G phi -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnIso_ctx : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.
Lemma AnnDefEq_ctx : forall G D g a b, AnnDefEq G D g a b -> AnnCtx G.
Proof. apply ann_ctx_reg. Qed.


Lemma AnnCtx_uniq : forall G, AnnCtx G -> uniq G.
Proof. induction 1; auto. Qed.
#[export] Hint Resolve AnnCtx_uniq : core.

Ltac avail_binder :=
  match goal with [ H : forall y, y `notin` ?L -> forall D', _ -> _,
                    Hc : forall c, c `in` ?D -> c `in` dom ?G -> c `in` ?D' |- _ ] =>
    eapply H; [auto | intros c0 Hc1 Hc2; simpl in Hc2; apply Hc; auto; fsetdec] end.

Lemma ann_avail :
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnIso G D' g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnDefEq G D' g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto.
  all: try solve [econstructor; eauto 3].
  all: match goal with [ H : forall y, y `notin` ?L -> _, Hc : forall c, c `in` ?D -> _ -> _ |- _ ] =>
    first [ eapply (An_PiCong (L \u D)) | eapply (An_AbsCong (L \u D))
          | eapply (An_CPiCong (L \u D)) | eapply (An_CAbsCong (L \u D)) ] end.
  all: try (intros x Fr; avail_binder).
  all: eauto 3.
Qed.

Lemma AnnDefEq_avail : forall G D g a b, AnnDefEq G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnDefEq G D' g a b.
Proof. apply ann_avail. Qed.
Lemma AnnIso_avail : forall G D g a b, AnnIso G D g a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> AnnIso G D' g a b.
Proof. apply ann_avail. Qed.
Lemma AnnDefEq_dom : forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (dom G) g a b.
Proof. intros. eapply AnnDefEq_avail; eauto. Qed.

(* ===== from AnnW.v ===== *)

Ltac ann_cof S :=
  first [ eapply (An_Pi S) | eapply (An_Abs S) | eapply (An_CPi S) | eapply (An_CAbs S)
        | eapply (An_PiCong S) | eapply (An_AbsCong S)
        | eapply (An_CPiCong S) | eapply (An_CAbsCong S) ].

Ltac weak_binder :=
  match goal with
  | [ |- context [?x ~ ?s ++ ?F ++ ?E ++ ?G] ] =>
      rewrite_env ((x ~ s ++ F) ++ E ++ G);
      match goal with [ H : forall y, y `notin` _ -> forall E F G, _ -> _ -> _ |- _ ] => eapply H end;
      [ auto | simpl_env; reflexivity | simpl_env; econstructor; [auto | idtac | auto] ]
  end.

Lemma ann_weaken :
 (forall G0 a A, AnnTyping G0 a A -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) -> AnnTyping (F ++ E ++ G) a A) /\
 (forall G0 phi, AnnPropWff G0 phi -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) -> AnnPropWff (F ++ E ++ G) phi) /\
 (forall G0 D g p1 p2, AnnIso G0 D g p1 p2 -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) -> AnnIso (F ++ E ++ G) D g p1 p2) /\
 (forall G0 D g a b, AnnDefEq G0 D g a b -> forall E F G, G0 = F ++ G -> AnnCtx (F ++ E ++ G) -> AnnDefEq (F ++ E ++ G) D g a b) /\
 (forall G0, AnnCtx G0 -> True).
Proof.
  apply ann_mutind; intros; subst; auto.
  all: try solve [econstructor; eauto 3 using binds_weaken, AnnDefEq_dom].
  all: match goal with [ H : forall y, y `notin` ?L -> _ |- context [?F ++ ?E ++ ?G] ] =>
     ann_cof (L \u dom (F ++ E ++ G)) end.
  all: try (intros x Fr; weak_binder).
  all: eauto 3 using AnnDefEq_dom.
  all: try match goal with [ H : forall E F G, ?F0 ++ ?G0 = F ++ G -> AnnCtx (F ++ E ++ G) -> AnnTyping (F ++ E ++ G) ?T _,
                   H1 : AnnCtx (?F0 ++ ?E0 ++ ?G0) |- _ ] =>
            let HH := fresh in pose proof (H E0 F0 G0 eq_refl H1) as HH; inversion HH; subst; auto end.
Qed.

Lemma AnnTyping_weaken : forall G a A, AnnTyping G a A -> forall E, AnnCtx (E ++ G) -> AnnTyping (E ++ G) a A.
Proof. intros. eapply (proj1 ann_weaken) with (F := nil); simpl; eauto. Qed.
Lemma AnnPropWff_weaken : forall G phi, AnnPropWff G phi -> forall E, AnnCtx (E ++ G) -> AnnPropWff (E ++ G) phi.
Proof. intros. eapply (proj1 (proj2 ann_weaken)) with (F := nil); simpl; eauto. Qed.
Lemma AnnIso_weaken : forall G D g p1 p2, AnnIso G D g p1 p2 -> forall E, AnnCtx (E ++ G) -> AnnIso (E ++ G) D g p1 p2.
Proof. intros. eapply (proj1 (proj2 (proj2 ann_weaken))) with (F := nil); simpl; eauto. Qed.
Lemma AnnDefEq_weaken : forall G D g a b, AnnDefEq G D g a b -> forall E, AnnCtx (E ++ G) -> AnnDefEq (E ++ G) D g a b.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 ann_weaken)))) with (F := nil); simpl; eauto. Qed.

Lemma AnnCtx_strengthen : forall G1 G2, AnnCtx (G1 ++ G2) -> AnnCtx G2.
Proof.
  induction G1; intros; simpl in *; auto.
  inversion H; subst; eauto.
Qed.

Lemma AnnCtx_binds_tm : forall G, AnnCtx G -> forall y B, binds y (Tm B) G -> AnnTyping G B a_Star.
Proof.
  intros G H. induction H as [| G0 x0 A0 H IH HA Hx | G0 c0 phi0 H IH Hp Hc]; intros y B Hb; simpl in *.
  - inversion Hb.
  - eapply AnnTyping_weaken with (E := x0 ~ Tm A0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb; subst; auto | eauto].
  - eapply AnnTyping_weaken with (E := c0 ~ Co phi0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb | eauto].
Qed.

Lemma AnnCtx_binds_co : forall G, AnnCtx G -> forall d psi, binds d (Co psi) G -> AnnPropWff G psi.
Proof.
  intros G H. induction H as [| G0 x0 A0 H IH HA Hx | G0 c0 phi0 H IH Hp Hc]; intros y B Hb; simpl in *.
  - inversion Hb.
  - eapply AnnPropWff_weaken with (E := x0 ~ Tm A0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb | eauto].
  - eapply AnnPropWff_weaken with (E := c0 ~ Co phi0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb; subst; auto | eauto].
Qed.

(* ===== from AnnLc.v ===== *)

Definition lc_srt (s : sort) : Prop :=
  match s with Tm A => lc_tm A | Co phi => lc_constraint phi end.

Lemma lc_open_tm_any : forall B x u, lc_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof.
  intros. apply lc_deg_tm in H. apply lc_deg_tm in H0. dsplit. unf.
  apply deg_lc_tm.
  - apply (proj1 deg_tm_open); auto. eapply (proj1 deg_tm_open_rev); eauto.
  - apply (proj1 deg_co_open_tm); auto. eapply (proj1 deg_co_open_tm_rev); eauto.
Qed.
Lemma lc_open_co_any : forall B x u, lc_tm (open_tm_wrt_co B (g_Var_f x)) -> lc_co u -> lc_tm (open_tm_wrt_co B u).
Proof.
  intros. apply lc_deg_tm in H. apply lc_deg_co in H0. dsplit. unf.
  apply deg_lc_tm.
  - apply (proj1 deg_tm_open_co); auto. eapply (proj1 deg_tm_open_co_rev); eauto.
  - apply (proj1 deg_co_open); auto. eapply (proj1 deg_co_open_rev); eauto.
Qed.
Lemma lc_co_open_tm_any : forall B x u, lc_co (open_co_wrt_tm B (a_Var_f x)) -> lc_tm u -> lc_co (open_co_wrt_tm B u).
Proof.
  intros. apply lc_deg_co in H. apply lc_deg_tm in H0. dsplit. unf.
  apply deg_lc_co.
  - apply (proj1 (proj2 (proj2 deg_tm_open))); auto. eapply (proj1 (proj2 (proj2 deg_tm_open_rev))); eauto.
  - apply (proj1 (proj2 (proj2 deg_co_open_tm))); auto. eapply (proj1 (proj2 (proj2 deg_co_open_tm_rev))); eauto.
Qed.
Lemma lc_co_open_co_any : forall B x u, lc_co (open_co_wrt_co B (g_Var_f x)) -> lc_co u -> lc_co (open_co_wrt_co B u).
Proof.
  intros. apply lc_deg_co in H. apply lc_deg_co in H0. dsplit. unf.
  apply deg_lc_co.
  - apply (proj1 (proj2 (proj2 deg_tm_open_co))); auto. eapply (proj1 (proj2 (proj2 deg_tm_open_co_rev))); eauto.
  - apply (proj1 (proj2 (proj2 deg_co_open))); auto. eapply (proj1 (proj2 (proj2 deg_co_open_rev))); eauto.
Qed.

Lemma lc_Pi_open : forall rho A B u, lc_tm (a_Pi rho A B) -> lc_tm u -> lc_tm (open_tm_wrt_tm B u).
Proof. intros. inversion H; subst. eapply lc_open_tm_any; eauto. Unshelve. exact anyatom. Qed.
Lemma lc_Pi_dom : forall rho A B, lc_tm (a_Pi rho A B) -> lc_tm A.
Proof. intros. inversion H; auto. Qed.
Lemma lc_CPi_open : forall phi B u, lc_tm (a_CPi phi B) -> lc_co u -> lc_tm (open_tm_wrt_co B u).
Proof. intros. inversion H; subst. eapply lc_open_co_any; eauto. Unshelve. exact anyatom. Qed.
Lemma lc_CPi_phi : forall phi B, lc_tm (a_CPi phi B) -> lc_constraint phi.
Proof. intros. inversion H; auto. Qed.
Lemma lc_Eq_inv : forall a b A, lc_constraint (Eq a b A) -> lc_tm a /\ lc_tm b /\ lc_tm A.
Proof. intros. inversion H; auto. Qed.
Lemma lc_var : forall x, lc_tm (a_Var_f x).
Proof. constructor. Qed.
Lemma lc_cvar : forall x, lc_co (g_Var_f x).
Proof. constructor. Qed.

#[export] Hint Resolve lc_open_tm_any lc_open_co_any lc_co_open_tm_any lc_co_open_co_any
  lc_Pi_open lc_Pi_dom lc_CPi_open lc_CPi_phi lc_var lc_cvar : lc.
#[export] Hint Constructors lc_tm lc_co lc_constraint lc_brs : lc.

Ltac inst_fresh := repeat match goal with
  | [ H : forall x, x `notin` ?L -> _ |- _ ] =>
      let y := fresh "y" in pick fresh y for L; specialize (H y ltac:(assumption))
  end.

Ltac lc_inv := repeat match goal with
  | [ H : lc_constraint (Eq _ _ _) |- _ ] => apply lc_Eq_inv in H; dsplit
  | [ H : lc_srt (Tm _) |- _ ] => simpl in H
  | [ H : lc_srt (Co _) |- _ ] => simpl in H
  end.

Ltac lc_binder :=
  first [ apply lc_a_Pi | apply lc_a_Abs | apply lc_a_CPi | apply lc_a_CAbs | apply lc_g_PiCong
        | apply lc_g_AbsCong | apply lc_g_CPiCong | apply lc_g_CAbsCong ];
  try assumption; intros;
  first [ eapply lc_open_tm_any | eapply lc_open_co_any | eapply lc_co_open_tm_any | eapply lc_co_open_co_any ];
  [eassumption | constructor].

Lemma ann_lc :
 (forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A) /\
 (forall G phi, AnnPropWff G phi -> lc_constraint phi) /\
 (forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2) /\
 (forall G D g a b, AnnDefEq G D g a b -> lc_co g /\ lc_tm a /\ lc_tm b) /\
 (forall G, AnnCtx G -> forall x s, binds x s G -> lc_srt s).
Proof.
  apply ann_mutind; intros; inst_fresh; dsplit.
  all: try match goal with [ H : forall x s, binds x s ?G -> lc_srt s, H1 : binds _ _ ?G |- _ ] =>
                pose proof (H _ _ H1) end.
  all: lc_inv.
  all: try solve [ repeat split; eauto 4 with lc ].
  all: try solve [ lc_binder ].
  all: try match goal with [ H : _ = open_tm_wrt_tm ?b2 _ |- lc_tm (a_Abs _ _ ?b3) ] =>
     constructor; auto; intros; eapply lc_open_tm_any; [ rewrite H | ]; eauto with lc end.
  all: try match goal with [ H : binds _ _ nil |- _ ] => inversion H end.
  all: try match goal with [ H : binds _ _ (_ ++ _) |- _ ] => apply binds_app_1 in H; destruct H as [H|H];
     [ simpl in H; destruct H as [H|H]; [inversion H; subst; simpl; auto | inversion H] | eauto ] end.
  Unshelve. all: exact anyatom.
Qed.

Lemma AnnTyping_lc : forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A.
Proof. apply ann_lc. Qed.
Lemma AnnTyping_lc1 : forall G a A, AnnTyping G a A -> lc_tm a.
Proof. apply ann_lc. Qed.
Lemma AnnTyping_lc2 : forall G a A, AnnTyping G a A -> lc_tm A.
Proof. apply ann_lc. Qed.
Lemma AnnPropWff_lc : forall G phi, AnnPropWff G phi -> lc_constraint phi.
Proof. apply ann_lc. Qed.
Lemma AnnDefEq_lc : forall G D g a b, AnnDefEq G D g a b -> lc_co g /\ lc_tm a /\ lc_tm b.
Proof. apply ann_lc. Qed.
Lemma AnnDefEq_lc_co : forall G D g a b, AnnDefEq G D g a b -> lc_co g.
Proof. apply ann_lc. Qed.
Lemma AnnIso_lc : forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2.
Proof. apply ann_lc. Qed.
Lemma AnnCtx_lc : forall G, AnnCtx G -> forall x s, binds x s G -> lc_srt s.
Proof. apply ann_lc. Qed.

(* ===== from AnnFv.v ===== *)

Definition fvt (a : tm) := fv_tm_tm_tm a \u fv_co_co_tm a.
Definition fvg (g : co) := fv_tm_tm_co g \u fv_co_co_co g.
Definition fvp (p : constraint) := fv_tm_tm_constraint p \u fv_co_co_constraint p.
Definition fvs (s : sort) := match s with Tm A => fvt A | Co p => fvp p end.

Lemma notin_subset : forall x A B, A [<=] B -> x `notin` B -> x `notin` A.
Proof. intros. fsetdec. Qed.
Lemma notin_add_ne : forall x y S, x <> y -> x `notin` S -> x `notin` add y S.
Proof. intros. fsetdec. Qed.
Lemma notin_union' : forall x A B, x `notin` A -> x `notin` B -> x `notin` union A B.
Proof. intros. fsetdec. Qed.
Lemma notin_empty' : forall x, x `notin` empty.
Proof. intros. fsetdec. Qed.
Lemma notin_singleton' : forall x y, x <> y -> x `notin` singleton y.
Proof. intros. fsetdec. Qed.
Lemma notin_add_inv : forall x y S, x `notin` add y S -> x `notin` S /\ x <> y.
Proof. intros. split; fsetdec. Qed.
Lemma notin_union_inv : forall x A B, x `notin` union A B -> x `notin` A /\ x `notin` B.
Proof. intros. split; fsetdec. Qed.

Ltac notin_split := repeat match goal with
  | [ H : _ `notin` union _ _ |- _ ] => apply notin_union_inv in H; destruct H
  | [ H : _ `notin` add _ _ |- _ ] => apply notin_add_inv in H; destruct H
  end.

Ltac notin_lower :=
  first [ eapply notin_subset; [ apply (proj1 fv_tm_open_lower) | eassumption ]
        | eapply notin_subset; [ apply (proj1 fv_co_open_tm_lower) | eassumption ]
        | eapply notin_subset; [ apply (proj1 fv_tm_open_co_lower) | eassumption ]
        | eapply notin_subset; [ apply (proj1 fv_co_open_lower) | eassumption ]
        | eapply notin_subset; [ apply (proj1 (proj2 (proj2 fv_tm_open_lower))) | eassumption ]
        | eapply notin_subset; [ apply (proj1 (proj2 (proj2 fv_co_open_tm_lower))) | eassumption ]
        | eapply notin_subset; [ apply (proj1 (proj2 (proj2 fv_tm_open_co_lower))) | eassumption ]
        | eapply notin_subset; [ apply (proj1 (proj2 (proj2 fv_co_open_lower))) | eassumption ] ].

Ltac notin_solve :=
  repeat match goal with
  | [ |- _ `notin` union _ _ ] => apply notin_union'
  | [ |- _ `notin` empty ] => apply notin_empty'
  | [ |- _ `notin` singleton _ ] => apply notin_singleton'; auto
  | [ |- _ `notin` fv_tm_tm_tm (open_tm_wrt_tm_rec _ _ _) ] => eapply notin_subset; [apply (proj1 fv_tm_open_upper)|]
  | [ |- _ `notin` fv_co_co_tm (open_tm_wrt_tm_rec _ _ _) ] => eapply notin_subset; [apply (proj1 fv_co_open_tm_upper)|]
  | [ |- _ `notin` fv_tm_tm_tm (open_tm_wrt_co_rec _ _ _) ] => eapply notin_subset; [apply (proj1 fv_tm_open_co_upper)|]
  | [ |- _ `notin` fv_co_co_tm (open_tm_wrt_co_rec _ _ _) ] => eapply notin_subset; [apply (proj1 fv_co_open_upper)|]
  end;
  try assumption; try notin_lower.

Ltac inst_x :=
  repeat match goal with
  | [ H : forall y, y `notin` ?L -> forall x, x `notin` dom _ -> _, Hx : ?x `notin` dom _ |- _ ] =>
      let y := fresh "y" in pick fresh y for (L \u {{x}});
      specialize (H y ltac:(auto) x ltac:(simpl; apply notin_add_ne; auto))
  | [ H : forall x, x `notin` dom ?G -> _, Hx : ?x `notin` dom ?G |- _ ] => specialize (H x Hx)
  | [ H : forall x, x `notin` dom nil -> _, Hx : ?x `notin` dom _ |- _ ] => specialize (H x ltac:(simpl; apply notin_empty'))
  end.

Ltac clear_judg := repeat match goal with
  | [ H : AnnTyping _ _ _ |- _ ] => clear H
  | [ H : AnnPropWff _ _ |- _ ] => clear H
  | [ H : AnnIso _ _ _ _ _ |- _ ] => clear H
  | [ H : AnnDefEq _ _ _ _ _ |- _ ] => clear H
  | [ H : AnnCtx _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> AnnTyping _ _ _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> AnnDefEq _ _ _ _ _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> RhoCheck _ _ _ |- _ ] => clear H
  | [ H : Beta _ _ |- _ ] => clear H
  | [ H : erase_tm _ = erase_tm _ |- _ ] => clear H
  end.

Lemma ann_fv :
 (forall G a A, AnnTyping G a A -> forall x, x `notin` dom G -> x `notin` fvt a /\ x `notin` fvt A) /\
 (forall G phi, AnnPropWff G phi -> forall x, x `notin` dom G -> x `notin` fvp phi) /\
 (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall x, x `notin` dom G -> x `notin` fvg g /\ x `notin` fvp p1 /\ x `notin` fvp p2) /\
 (forall G D g a b, AnnDefEq G D g a b -> forall x, x `notin` dom G -> x `notin` fvg g /\ x `notin` fvt a /\ x `notin` fvt b) /\
 (forall G, AnnCtx G -> forall y s, binds y s G -> forall x, x `notin` dom G -> x `notin` fvs s).
Proof.
  apply ann_mutind; intros.
  all: try solve [ match goal with [ H : binds _ _ nil |- _ ] => inversion H end ].
  all: try match goal with [ Hb : binds ?y ?s ((?z ~ ?s0) ++ ?G), Hx : ?x `notin` dom ((?z ~ ?s0) ++ ?G) |- ?x `notin` fvs ?s ] =>
     simpl in Hx; apply notin_add_inv in Hx; destruct Hx;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ destruct Hb as [Hb|Hb]; [inversion Hb; subst; simpl;
         match goal with [ IH : forall x, x `notin` dom G -> _ |- _ ] =>
            first [apply (proj1 (IH x ltac:(auto))) | apply (IH x ltac:(auto))] end | inversion Hb]
     | match goal with [ IH : forall y s, binds y s G -> _ |- _ ] => eapply IH; eauto end ] end.
  all: clear_judg; inst_x; dsplit.
  all: try match goal with [ H : forall y s, binds y s ?G -> forall x, x `notin` dom ?G -> _,
                             H1 : binds _ _ ?G, Hx : ?x `notin` dom ?G |- _ ] =>
                pose proof (H _ _ H1 x Hx) end.
  all: simpl in *; unfold fvt, fvg, fvp, fvs in *; unf; simpl in *.
  all: notin_split.
  all: try match goal with [ H : binds ?c _ ?G, Hx : ?x `notin` dom ?G |- _ ] =>
          assert (x <> c) by (intro; subst; apply Hx; eapply binds_In; eauto) end.
  all: repeat split; notin_solve.
  all: try match goal with [ He : forall z, z `notin` ?L -> open_tm_wrt_tm_rec 0 (a_Var_f z) ?t = _, Hx : ?x `notin` _ |- ?x `notin` _ ?t ] =>
    let y := fresh "y" in pick fresh y for (L \u {{x}});
    first [ eapply notin_subset; [apply (proj1 fv_tm_open_lower) with (k:=0) (u:= a_Var_f y)|]
          | eapply notin_subset; [apply (proj1 fv_co_open_tm_lower) with (k:=0) (u:= a_Var_f y)|] ];
    rewrite (He y ltac:(auto)); notin_solve; simpl; notin_solve end.
  all: try match goal with [ H : _ = (_, _) \/ _ |- _ ] => destruct H as [H|H]; [inversion H; subst; simpl; unfold fvt, fvp; notin_solve | ] end.
Qed.

Lemma AnnTyping_fv : forall G a A, AnnTyping G a A -> forall x, x `notin` dom G ->
  x `notin` fv_tm_tm_tm a /\ x `notin` fv_co_co_tm a /\ x `notin` fv_tm_tm_tm A /\ x `notin` fv_co_co_tm A.
Proof. intros. eapply (proj1 ann_fv) in H; eauto. unfold fvt in *. dsplit; notin_split; auto. Qed.
Lemma AnnPropWff_fv : forall G phi, AnnPropWff G phi -> forall x, x `notin` dom G ->
  x `notin` fv_tm_tm_constraint phi /\ x `notin` fv_co_co_constraint phi.
Proof. intros. eapply (proj1 (proj2 ann_fv)) in H; eauto. unfold fvp in *. notin_split; split; auto. Qed.
Lemma AnnDefEq_fv : forall G D g a b, AnnDefEq G D g a b -> forall x, x `notin` dom G ->
  x `notin` fv_tm_tm_co g /\ x `notin` fv_co_co_co g /\
  x `notin` fv_tm_tm_tm a /\ x `notin` fv_co_co_tm a /\ x `notin` fv_tm_tm_tm b /\ x `notin` fv_co_co_tm b.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 ann_fv)))) in H; eauto. unfold fvt, fvg in *. dsplit; notin_split; auto. Qed.
Lemma AnnCtx_fv : forall G, AnnCtx G -> forall y s, binds y s G -> forall x, x `notin` dom G -> x `notin` fvs s.
Proof. apply ann_fv. Qed.

(* ===== from AnnSubst.v ===== *)

Definition tm_subst_tm_sort (a : tm) (x : tmvar) (s : sort) : sort :=
  match s with Tm A => Tm (tm_subst_tm_tm a x A) | Co p => Co (tm_subst_tm_constraint a x p) end.

Lemma ann_ctx_mid : forall F x s G, AnnCtx (F ++ x ~ s ++ G) -> AnnCtx G /\ x `notin` dom G.
Proof.
  intros. apply AnnCtx_strengthen in H. inversion H; subst; auto.
Qed.

Lemma ann_ctx_tail_fresh : forall F x s G, AnnCtx (F ++ x ~ s ++ G) ->
  forall y s', binds y s' G -> x `notin` fvs s'.
Proof.
  intros. apply ann_ctx_mid in H. destruct H. eapply AnnCtx_fv; eauto.
Qed.

Lemma tm_subst_sort_fresh : forall a x s, x `notin` fvs s -> tm_subst_tm_sort a x s = s.
Proof.
  destruct s; simpl; unfold fvt, fvp; intros; f_equal; notin_split.
  apply (proj1 tm_subst_fresh); auto.
  apply (proj2 (proj2 (proj2 tm_subst_fresh))); auto.
Qed.

Lemma ann_ctx_mid_tm : forall F x A G, AnnCtx (F ++ x ~ Tm A ++ G) -> x `notin` fv_tm_tm_tm A.
Proof.
  intros. apply AnnCtx_strengthen in H. inversion H; subst.
  eapply AnnTyping_fv in H4; eauto. dsplit; auto.
Qed.

Lemma ann_ctx_mid_co : forall F x phi G, AnnCtx (F ++ x ~ Co phi ++ G) -> x `notin` fv_co_co_constraint phi.
Proof.
  intros. apply AnnCtx_strengthen in H. inversion H; subst.
  eapply AnnPropWff_fv in H4; eauto. dsplit; auto.
Qed.

Lemma RhoCheck_subst : forall rho y t u x, RhoCheck rho y t -> y `notin` fv_tm_tm_tm u -> RhoCheck rho y (tm_subst_tm_tm u x t).
Proof.
  intros. destruct H; constructor; auto.
  pose proof (proj1 fv_tm_subst_tm A u x). fsetdec.
Qed.

Lemma erase_subst_open_var : forall b a x y, y <> x -> deg_tm_tm 0 (erase_tm a) ->
  erase_tm (open_tm_wrt_tm (tm_subst_tm_tm a x b) (a_Var_f y)) = tm_subst_tm_tm (erase_tm a) x (erase_tm (open_tm_wrt_tm b (a_Var_f y))).
Proof.
  intros. unf. rewrite (proj1 erase_open_tm). rewrite (proj1 erase_open_tm).
  rewrite (proj1 erase_subst_tm). rewrite (proj1 tm_subst_open_tm); auto. simpl.
  destruct (y == x); try congruence; auto.
Qed.

Lemma deg_of_lc_tm : forall a, lc_tm a -> deg_tm_tm 0 a.
Proof. intros. apply lc_deg_tm in H. tauto. Qed.
Lemma deg_co_of_lc_tm : forall a, lc_tm a -> deg_co_tm 0 a.
Proof. intros. apply lc_deg_tm in H. tauto. Qed.

Lemma FixTy_closed : fv_tm_tm_tm FixTy [=] empty /\ fv_co_co_tm FixTy [=] empty.
Proof. simpl. split; fsetdec. Qed.

Lemma R1 : forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_tm u x t).
Proof. intros; apply tm_subst_open_tm; auto. Qed.
Lemma R2 : forall t k v u x, deg_tm_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_tm_rec k v t) = open_co_wrt_tm_rec k (tm_subst_tm_tm u x v) (tm_subst_tm_co u x t).
Proof. intros; apply tm_subst_open_tm; auto. Qed.
Lemma R3 : forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_tm u x (open_tm_wrt_co_rec k v t) = open_tm_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_tm u x t).
Proof. intros; apply tm_subst_open_co; auto. Qed.
Lemma R4 : forall t k v u x, deg_co_tm 0 u -> tm_subst_tm_co u x (open_co_wrt_co_rec k v t) = open_co_wrt_co_rec k (tm_subst_tm_co u x v) (tm_subst_tm_co u x t).
Proof. intros; apply tm_subst_open_co; auto. Qed.

Lemma erase_subst_eq : forall A B a x, erase_tm A = erase_tm B -> erase_tm (tm_subst_tm_tm a x A) = erase_tm (tm_subst_tm_tm a x B).
Proof. intros. rewrite !(proj1 erase_subst_tm). congruence. Qed.

Lemma Beta_erase_subst : forall a1 a2 a x, Beta (erase_tm a1) (erase_tm a2) -> lc_tm (erase_tm a) ->
  Beta (erase_tm (tm_subst_tm_tm a x a1)) (erase_tm (tm_subst_tm_tm a x a2)).
Proof. intros. rewrite !(proj1 erase_subst_tm). apply Beta_subst_tm; auto. Qed.

Ltac rw_subst_open :=
  repeat first [ rewrite R1 by auto | rewrite R2 by auto | rewrite R3 by auto | rewrite R4 by auto ].
Ltac rw_subst_open_in H :=
  repeat first [ rewrite R1 in H by auto | rewrite R2 in H by auto | rewrite R3 in H by auto | rewrite R4 in H by auto ].

Ltac simpl_var_neq := repeat match goal with
  | [ H : context [ if ?e then _ else _ ] |- _ ] => destruct e; [ subst; exfalso; auto; fsetdec | ]
  | [ |- context [ if ?e then _ else _ ] ] => destruct e; [ subst; exfalso; auto; fsetdec | ]
  end.

Lemma RhoCheck_subst_open : forall rho y b a x, y <> x -> deg_tm_tm 0 (erase_tm a) -> y `notin` fv_tm_tm_tm a ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y))) ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (tm_subst_tm_tm a x b) (a_Var_f y))).
Proof.
  intros. rewrite erase_subst_open_var; auto. apply RhoCheck_subst; auto.
  pose proof (proj1 fv_erase a). fsetdec.
Qed.

Lemma subst_eq_open : forall B3 B2 g1 a x y, y <> x -> deg_tm_tm 0 a ->
  open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  open_tm_wrt_tm (tm_subst_tm_tm a x B3) (a_Var_f y) = open_tm_wrt_tm (tm_subst_tm_tm a x B2) (a_Conv (a_Var_f y) (g_Sym (tm_subst_tm_co a x g1))).
Proof.
  intros. apply f_equal with (f := tm_subst_tm_tm a x) in H1. unf. rewrite !R1 in H1; auto. simpl in H1.
  destruct (y == x); try congruence; auto.
Qed.

Lemma subst_eq_open_co : forall B3 B2 g1 a x c, deg_co_tm 0 a ->
  open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1)) ->
  open_tm_wrt_co (tm_subst_tm_tm a x B3) (g_Var_f c) = open_tm_wrt_co (tm_subst_tm_tm a x B2) (g_Cast (g_Var_f c) (g_Sym (tm_subst_tm_co a x g1))).
Proof.
  intros. apply f_equal with (f := tm_subst_tm_tm a x) in H0. unf. rewrite !R3 in H0; auto.
Qed.

Ltac use_IH := match goal with
  | [ H : forall F x A G a, _ = _ -> AnnTyping G a A -> _ |- _ ] => eapply H; [ reflexivity | eassumption ]
  end.

Ltac subst_binder :=
  intros y Fr;
  match goal with
  | [ |- context [ (map (tm_subst_tm_sort ?a ?x) ?F) ++ ?G ] ] =>
    match goal with
    | [ IH : forall z, z `notin` ?L -> forall F1 x1 A1 G1 a1, (z ~ ?s) ++ _ = _ -> _, Ha : AnnTyping G a ?A |- _ ] =>
        let HH := fresh in
        pose proof (IH y ltac:(fsetdec) (y ~ s ++ F) x A G a eq_refl Ha) as HH;
        simpl in HH; rw_subst_open_in HH; simpl in HH; simpl_var_neq; unf; exact HH
    end
  end.

Lemma ann_subst_tm :
 (forall G0 b B, AnnTyping G0 b B -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> AnnTyping G a A ->
     AnnTyping (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B)) /\
 (forall G0 phi, AnnPropWff G0 phi -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> AnnTyping G a A ->
     AnnPropWff (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_constraint a x phi)) /\
 (forall G0 D g p1 p2, AnnIso G0 D g p1 p2 -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> AnnTyping G a A ->
     AnnIso (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_co a x g) (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2)) /\
 (forall G0 D g b1 b2, AnnDefEq G0 D g b1 b2 -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> AnnTyping G a A ->
     AnnDefEq (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_co a x g) (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2)) /\
 (forall G0, AnnCtx G0 -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> AnnTyping G a A ->
     AnnCtx (map (tm_subst_tm_sort a x) F ++ G)).
Proof.
  apply ann_mutind; intros; subst.
  all: try match goal with [ Ha : AnnTyping ?G ?a ?A |- _ ] =>
     pose proof (AnnTyping_lc1 _ _ _ Ha) as Hlca;
     pose proof (deg_of_lc_tm _ Hlca); pose proof (deg_co_of_lc_tm _ Hlca);
     pose proof (lc_erase _ Hlca) as Hlcea; pose proof (deg_of_lc_tm _ Hlcea) end.
  all: unf; simpl; rw_subst_open.
  all: try solve [ econstructor; (try solve [use_IH]); (try solve [eapply AnnDefEq_dom; use_IH]);
                   eauto 3 using erase_subst_eq, Beta_erase_subst ].
  all: try match goal with [ H : forall z, z `notin` ?L -> _, Ha : AnnTyping ?G ?a _ |- context [ map (tm_subst_tm_sort ?a ?x) ?F ++ ?G ] ] =>
      ann_cof (L \u {{x}} \u dom F \u dom G \u fv_tm_tm_tm a) end.
  all: try subst_binder.
  all: try solve [ use_IH | eapply AnnDefEq_dom; use_IH ].
  (* side conditions under binders *)
  all: try (intros y Fr;
            first [ apply RhoCheck_subst_open | apply subst_eq_open | apply subst_eq_open_co ];
            try (intro; subst; fsetdec); try assumption; try fsetdec;
            match goal with H : forall z, z `notin` ?L -> _ |- _ => apply H; fsetdec end).
  (* contexts *)
  all: try match goal with [ H : nil = _ ++ _ ~ _ ++ _ |- _ ] => destruct F; inversion H end.
  all: try match goal with [ H : ?z ~ ?s ++ ?G1 = ?F ++ ?x ~ Tm ?A ++ ?G |- AnnCtx _ ] =>
     destruct F as [|[w s0] F]; simpl in H; inversion H; subst; simpl;
     try assumption; econstructor; [ use_IH | use_IH | ] end.
  all: try match goal with [ Hn : ~ ?w `in` dom (_ ++ _) |- ?w `notin` dom _ ] =>
     rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec end.
  (* Var *)
  all: try match goal with [ Hb : binds ?y (Tm ?B) (?F ++ ?x ~ Tm ?A ++ ?G), Hc : AnnCtx (?F ++ ?x ~ Tm ?A ++ ?G),
                             Ha : AnnTyping ?G ?a ?A |- AnnTyping _ (if _ then _ else _) _ ] =>
     assert (HC : AnnCtx (map (tm_subst_tm_sort a x) F ++ G)) by use_IH;
     match goal with |- context [if ?e then _ else _] => destruct e end;
     [ subst; assert (HE : Tm B = Tm A) by (eapply binds_mid_eq; eauto); inversion HE; subst;
       rewrite (proj1 tm_subst_fresh) by (eapply ann_ctx_mid_tm; eauto);
       apply AnnTyping_weaken; auto
     | apply An_Var; auto;
       apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ apply binds_app_2; apply binds_map with (f := tm_subst_tm_sort a x) in Hb; exact Hb
       | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
         [ destruct Hb as [Hb|Hb]; inversion Hb; subst; congruence
         | apply binds_app_3; rewrite (proj1 tm_subst_fresh); auto;
           pose proof (ann_ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvt in HF; notin_split; auto ] ] ] end.
  (* Assn *)
  all: try match goal with [ Hb : binds ?c (Co (Eq ?a1 ?b1 ?A1)) (?F ++ ?x ~ Tm ?A ++ ?G), Hc : AnnCtx (?F ++ ?x ~ Tm ?A ++ ?G),
                             Ha : AnnTyping ?G ?a ?A |- AnnDefEq _ _ (g_Var_f ?c) _ _ ] =>
     assert (HC : AnnCtx (map (tm_subst_tm_sort a x) F ++ G)) by use_IH;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ eapply (An_Assn _ _ _ _ _ (tm_subst_tm_tm a x A1)); [exact HC | | assumption]; apply binds_app_2; apply binds_map with (f := tm_subst_tm_sort a x) in Hb; exact Hb
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ destruct Hb as [Hb|Hb]; inversion Hb
       | pose proof (ann_ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvp in HF; simpl in HF; notin_split;
         rewrite !(proj1 tm_subst_fresh) by auto; eapply An_Assn; [exact HC | apply binds_app_3; eassumption | assumption ] ] ] end.
  (* Fam *)
  all: try match goal with [ Hb : binds ?F (Ax ?a0 ?A0) an_toplevel |- AnnTyping _ (a_Fam ?F) _ ] =>
     apply an_toplevel_inv in Hb; dsplit; subst;
     rewrite (proj1 tm_subst_fresh) by (simpl; fsetdec);
     eapply An_Fam; [ use_IH | unfold an_toplevel; simpl; auto | auto ] end.
Qed.

Lemma AnnTyping_tm_subst : forall x A G b B a, AnnTyping (x ~ Tm A ++ G) b B -> AnnTyping G a A ->
  AnnTyping G (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B).
Proof. intros. pose proof (proj1 ann_subst_tm _ _ _ H nil x A G a eq_refl H0). simpl in *. auto. Qed.
Lemma AnnDefEq_tm_subst : forall x A G D g b1 b2 a, AnnDefEq (x ~ Tm A ++ G) D g b1 b2 -> AnnTyping G a A ->
  AnnDefEq G D (tm_subst_tm_co a x g) (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2).
Proof. intros. pose proof (proj1 (proj2 (proj2 (proj2 ann_subst_tm))) _ _ _ _ _ H nil x A G a eq_refl H0). simpl in *. auto. Qed.
Lemma AnnTyping_tm_subst_mid : forall F x A G b B a, AnnTyping (F ++ x ~ Tm A ++ G) b B -> AnnTyping G a A ->
  AnnTyping (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B).
Proof. intros. eapply (proj1 ann_subst_tm); eauto. Qed.
Lemma AnnDefEq_tm_subst_mid : forall F x A G D g b1 b2 a, AnnDefEq (F ++ x ~ Tm A ++ G) D g b1 b2 -> AnnTyping G a A ->
  AnnDefEq (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_co a x g) (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2).
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 ann_subst_tm)))); eauto. Qed.

(* ===== from AnnCoSubst.v ===== *)

Definition co_subst_co_sort (g : co) (c : covar) (s : sort) : sort :=
  match s with Tm A => Tm (co_subst_co_tm g c A) | Co p => Co (co_subst_co_constraint g c p) end.

Lemma S1 : forall t k v u x, deg_tm_co 0 u -> co_subst_co_tm u x (open_tm_wrt_tm_rec k v t) = open_tm_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_tm u x t).
Proof. intros; apply co_subst_open_tm; auto. Qed.
Lemma S2 : forall t k v u x, deg_tm_co 0 u -> co_subst_co_co u x (open_co_wrt_tm_rec k v t) = open_co_wrt_tm_rec k (co_subst_co_tm u x v) (co_subst_co_co u x t).
Proof. intros; apply co_subst_open_tm; auto. Qed.
Lemma S3 : forall t k v u x, deg_co_co 0 u -> co_subst_co_tm u x (open_tm_wrt_co_rec k v t) = open_tm_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_tm u x t).
Proof. intros; apply co_subst_open_co; auto. Qed.
Lemma S4 : forall t k v u x, deg_co_co 0 u -> co_subst_co_co u x (open_co_wrt_co_rec k v t) = open_co_wrt_co_rec k (co_subst_co_co u x v) (co_subst_co_co u x t).
Proof. intros; apply co_subst_open_co; auto. Qed.

Ltac rw_csubst_open :=
  repeat first [ rewrite S1 by auto | rewrite S2 by auto | rewrite S3 by auto | rewrite S4 by auto ].
Ltac rw_csubst_open_in H :=
  repeat first [ rewrite S1 in H by auto | rewrite S2 in H by auto | rewrite S3 in H by auto | rewrite S4 in H by auto ].

Lemma erase_csubst_eq : forall A B g c, erase_tm A = erase_tm B -> erase_tm (co_subst_co_tm g c A) = erase_tm (co_subst_co_tm g c B).
Proof. intros. rewrite !(proj1 erase_subst_co). auto. Qed.
Lemma Beta_erase_csubst : forall a1 a2 g c, Beta (erase_tm a1) (erase_tm a2) ->
  Beta (erase_tm (co_subst_co_tm g c a1)) (erase_tm (co_subst_co_tm g c a2)).
Proof. intros. rewrite !(proj1 erase_subst_co). auto. Qed.
Lemma RhoCheck_csubst_open : forall rho y b g c, deg_tm_co 0 g ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y))) ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (co_subst_co_tm g c b) (a_Var_f y))).
Proof.
  intros. unf. rewrite <- (proj1 erase_subst_co) with (u := g) (x := c) in H0. rewrite S1 in H0; auto.
Qed.
Lemma csubst_eq_open : forall B3 B2 g1 g c y, deg_tm_co 0 g ->
  open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  open_tm_wrt_tm (co_subst_co_tm g c B3) (a_Var_f y) = open_tm_wrt_tm (co_subst_co_tm g c B2) (a_Conv (a_Var_f y) (g_Sym (co_subst_co_co g c g1))).
Proof.
  intros. apply f_equal with (f := co_subst_co_tm g c) in H0. unf. rewrite !S1 in H0; auto.
Qed.
Lemma csubst_eq_open_co : forall B3 B2 g1 g c d, d <> c -> deg_co_co 0 g ->
  open_tm_wrt_co B3 (g_Var_f d) = open_tm_wrt_co B2 (g_Cast (g_Var_f d) (g_Sym g1)) ->
  open_tm_wrt_co (co_subst_co_tm g c B3) (g_Var_f d) = open_tm_wrt_co (co_subst_co_tm g c B2) (g_Cast (g_Var_f d) (g_Sym (co_subst_co_co g c g1))).
Proof.
  intros. apply f_equal with (f := co_subst_co_tm g c) in H1. unf. rewrite !S3 in H1; auto. simpl in H1.
  destruct (d == c); try congruence; auto.
Qed.

Lemma co_subst_sort_fresh : forall g c s, c `notin` fvs s -> co_subst_co_sort g c s = s.
Proof.
  destruct s; simpl; unfold fvt, fvp; intros; f_equal; notin_split.
  apply (proj1 co_subst_fresh); auto.
  apply (proj2 (proj2 (proj2 co_subst_fresh))); auto.
Qed.

Lemma dom_sub_tail : forall (F : context) c s G, dom G [<=] dom (F ++ c ~ s ++ G).
Proof. intros. rewrite !dom_app. simpl. fsetdec. Qed.

Ltac use_IHc := match goal with
  | [ H : forall F c a1 a2 A1 G g, _ = _ -> AnnDefEq G (dom G) g a1 a2 -> _ |- _ ] =>
      eapply H; [ reflexivity | eassumption | try solve [intros; apply dom_sub_tail | assumption] .. ]
  end.

Ltac csubst_binder :=
  intros y Fr;
  match goal with
  | [ |- context [ (map (co_subst_co_sort ?g ?c) ?F) ++ ?G ] ] =>
    match goal with
    | [ IH : forall z, z `notin` ?L -> forall F1 c1 a1 a2 A1 G1 g1, (z ~ ?s) ++ _ = _ -> _,
        Hg : AnnDefEq G (dom G) g ?a1 ?a2 |- _ ] =>
        let HH := fresh in
        pose proof (IH y ltac:(fsetdec) (y ~ s ++ F) c a1 a2 _ G g eq_refl Hg) as HH;
        try specialize (HH ltac:(assumption));
        simpl in HH; rw_csubst_open_in HH; simpl in HH; simpl_var_neq; unf; exact HH
    end
  end.


Lemma ann_subst_co :
 (forall G0 b B, AnnTyping G0 b B -> forall F c a1 a2 A1 G g, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> AnnDefEq G (dom G) g a1 a2 ->
     AnnTyping (map (co_subst_co_sort g c) F ++ G) (co_subst_co_tm g c b) (co_subst_co_tm g c B)) /\
 (forall G0 phi, AnnPropWff G0 phi -> forall F c a1 a2 A1 G g, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> AnnDefEq G (dom G) g a1 a2 ->
     AnnPropWff (map (co_subst_co_sort g c) F ++ G) (co_subst_co_constraint g c phi)) /\
 (forall G0 D h p1 p2, AnnIso G0 D h p1 p2 -> forall F c a1 a2 A1 G g, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> AnnDefEq G (dom G) g a1 a2 ->
     (c `in` D -> dom G [<=] D) ->
     AnnIso (map (co_subst_co_sort g c) F ++ G) D (co_subst_co_co g c h) (co_subst_co_constraint g c p1) (co_subst_co_constraint g c p2)) /\
 (forall G0 D h b1 b2, AnnDefEq G0 D h b1 b2 -> forall F c a1 a2 A1 G g, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> AnnDefEq G (dom G) g a1 a2 ->
     (c `in` D -> dom G [<=] D) ->
     AnnDefEq (map (co_subst_co_sort g c) F ++ G) D (co_subst_co_co g c h) (co_subst_co_tm g c b1) (co_subst_co_tm g c b2)) /\
 (forall G0, AnnCtx G0 -> forall F c a1 a2 A1 G g, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> AnnDefEq G (dom G) g a1 a2 ->
     AnnCtx (map (co_subst_co_sort g c) F ++ G)).
Proof.
  apply ann_mutind; intros; subst.
  all: try match goal with [ Hg : AnnDefEq ?G (dom ?G) ?g ?a1 ?a2 |- _ ] =>
     pose proof (AnnDefEq_lc_co _ _ _ _ _ Hg) as Hlcg;
     pose proof (lc_deg_co _ Hlcg); dsplit end.
  all: unf; simpl; rw_csubst_open.
  all: try solve [ econstructor; (try solve [use_IHc]); (try solve [eapply AnnDefEq_dom; use_IHc]);
                   eauto 3 using erase_csubst_eq, Beta_erase_csubst ].
  all: try match goal with [ H : forall z, z `notin` ?L -> _, Hg : AnnDefEq ?G _ ?g _ _ |- context [ map (co_subst_co_sort ?g ?c) ?F ++ ?G ] ] =>
      ann_cof (L \u {{c}} \u dom F \u dom G) end.
  all: try csubst_binder.
  all: try solve [ use_IHc | eapply AnnDefEq_dom; use_IHc ].
  all: try (intros y Fr;
            first [ apply RhoCheck_csubst_open | apply csubst_eq_open | apply csubst_eq_open_co ];
            try (intro; subst; fsetdec); try assumption; try fsetdec;
            match goal with H : forall z, z `notin` ?L -> _ |- _ => apply H; fsetdec end).
  (* contexts *)
  all: try match goal with [ H : nil = _ ++ _ ~ _ ++ _ |- _ ] => destruct F; inversion H end.
  all: try match goal with [ H : ?z ~ ?s ++ ?G1 = ?F ++ ?x ~ Co ?A ++ ?G |- AnnCtx _ ] =>
     destruct F as [|[w s0] F]; simpl in H; inversion H; subst; simpl;
     try assumption; econstructor; [ use_IHc | use_IHc | ] end.
  all: try match goal with [ Hn : ~ ?w `in` dom (_ ++ _) |- ?w `notin` dom _ ] =>
     rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec end.
  (* Var *)
  all: try match goal with [ Hb : binds ?y (Tm ?B) (?F ++ ?c ~ Co ?phi ++ ?G), Hc : AnnCtx (?F ++ ?c ~ Co ?phi ++ ?G),
                             Hg : AnnDefEq ?G _ ?g _ _ |- AnnTyping _ (a_Var_f _) _ ] =>
     assert (HC : AnnCtx (map (co_subst_co_sort g c) F ++ G)) by use_IHc;
     apply An_Var; auto;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ apply binds_app_2; apply binds_map with (f := co_subst_co_sort g c) in Hb; exact Hb
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ destruct Hb as [Hb|Hb]; inversion Hb
       | apply binds_app_3; rewrite (proj1 co_subst_fresh); auto;
         pose proof (ann_ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvt in HF; notin_split; auto ] ] end.
  (* Fam *)
  all: try match goal with [ Hb : binds ?F (Ax ?a0 ?A0) an_toplevel |- AnnTyping _ (a_Fam ?F) _ ] =>
     apply an_toplevel_inv in Hb; dsplit; subst;
     rewrite (proj1 co_subst_fresh) by (simpl; fsetdec);
     eapply An_Fam; [ use_IHc | unfold an_toplevel; simpl; auto | auto ] end.
  (* Assn *)
  all: try match goal with [ Hb : binds ?d (Co (Eq ?a ?b ?A)) (?F ++ ?c ~ Co (Eq ?a1 ?a2 ?A1) ++ ?G),
                             Hc : AnnCtx (?F ++ ?c ~ Co _ ++ ?G), Hg : AnnDefEq ?G (dom ?G) ?g ?a1 ?a2,
                             Hsub : ?c `in` ?D -> dom ?G [<=] ?D |- AnnDefEq _ ?D (if _ then _ else _) _ _ ] =>
     assert (HC : AnnCtx (map (co_subst_co_sort g c) F ++ G)) by use_IHc;
     match goal with |- context [if ?e then _ else _] => destruct e end;
     [ subst; assert (HE : Co (Eq a b A) = Co (Eq a1 a2 A1)) by (eapply binds_mid_eq; eauto); inversion HE; subst;
       pose proof (ann_ctx_mid_co _ _ _ _ Hc) as HF; simpl in HF; notin_split;
       rewrite !(proj1 co_subst_fresh) by auto;
       eapply AnnDefEq_avail; [ apply AnnDefEq_weaken; eauto | intros; apply Hsub; auto ]
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ eapply (An_Assn _ _ _ _ _ (co_subst_co_tm g c A)); [exact HC | | assumption]; apply binds_app_2;
         apply binds_map with (f := co_subst_co_sort g c) in Hb; exact Hb
       | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
         [ destruct Hb as [Hb|Hb]; inversion Hb; subst; congruence
         | pose proof (ann_ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvp in HF; simpl in HF; notin_split;
           rewrite !(proj1 co_subst_fresh) by auto; eapply An_Assn; [exact HC | apply binds_app_3; eassumption | assumption ] ] ] ] end.
Qed.

Lemma AnnTyping_co_subst : forall c a1 a2 A1 G b B g, AnnTyping (c ~ Co (Eq a1 a2 A1) ++ G) b B -> AnnDefEq G (dom G) g a1 a2 ->
  AnnTyping G (co_subst_co_tm g c b) (co_subst_co_tm g c B).
Proof. intros. pose proof (proj1 ann_subst_co _ _ _ H nil c a1 a2 A1 G g eq_refl H0). simpl in *. auto. Qed.
Lemma AnnTyping_co_subst_mid : forall F c a1 a2 A1 G b B g, AnnTyping (F ++ c ~ Co (Eq a1 a2 A1) ++ G) b B -> AnnDefEq G (dom G) g a1 a2 ->
  AnnTyping (map (co_subst_co_sort g c) F ++ G) (co_subst_co_tm g c b) (co_subst_co_tm g c B).
Proof. intros. eapply (proj1 ann_subst_co); eauto. Qed.
Lemma AnnDefEq_co_subst : forall c a1 a2 A1 G D h b1 b2 g, AnnDefEq (c ~ Co (Eq a1 a2 A1) ++ G) D h b1 b2 -> AnnDefEq G (dom G) g a1 a2 ->
  (c `in` D -> dom G [<=] D) -> AnnDefEq G D (co_subst_co_co g c h) (co_subst_co_tm g c b1) (co_subst_co_tm g c b2).
Proof. intros. pose proof (proj1 (proj2 (proj2 (proj2 ann_subst_co))) _ _ _ _ _ H nil c a1 a2 A1 G g eq_refl H0 H1). simpl in *. auto. Qed.

(* ===== from AnnReg.v ===== *)

Lemma open_tm_inj : forall x B1 B2, x `notin` fv_tm_tm_tm B1 -> x `notin` fv_tm_tm_tm B2 ->
  open_tm_wrt_tm B1 (a_Var_f x) = open_tm_wrt_tm B2 (a_Var_f x) -> B1 = B2.
Proof.
  intros. unf. rewrite <- (proj1 close_open_tm B1 0 x); auto. rewrite <- (proj1 close_open_tm B2 0 x); auto.
  congruence.
Qed.
Lemma open_co_inj : forall x B1 B2, x `notin` fv_co_co_tm B1 -> x `notin` fv_co_co_tm B2 ->
  open_tm_wrt_co B1 (g_Var_f x) = open_tm_wrt_co B2 (g_Var_f x) -> B1 = B2.
Proof.
  intros. unf. rewrite <- (proj1 close_open_co B1 0 x); auto. rewrite <- (proj1 close_open_co B2 0 x); auto.
  congruence.
Qed.

Lemma open_subst_intro : forall B a x, x `notin` fv_tm_tm_tm B ->
  open_tm_wrt_tm B a = tm_subst_tm_tm a x (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. unf. apply (proj1 tm_subst_intro); auto. Qed.
Lemma open_co_subst_intro : forall B g c, c `notin` fv_co_co_tm B ->
  open_tm_wrt_co B g = co_subst_co_tm g c (open_tm_wrt_co B (g_Var_f c)).
Proof. intros. unf. apply (proj1 co_subst_intro); auto. Qed.

Lemma AnnTyping_regularity : forall G a A, AnnTyping G a A -> AnnTyping G A a_Star.
Proof.
  induction 1; eauto.
  all: try solve [eapply AnnCtx_binds_tm; eauto].
  all: try solve [apply An_Star; eapply AnnTyping_ctx; eauto].
  all: try solve [apply An_Star; eapply AnnPropWff_ctx; eauto].
  all: try solve [apply (An_Pi L); auto].
  all: try solve [apply (An_CPi L); auto].
  all: try solve [apply An_Star; auto].
  - match goal with [ H : AnnTyping _ (a_Pi _ _ _) _ |- _ ] => inversion H; subst end.
    pick fresh x for (L \u fv_tm_tm_tm B).
    rewrite (open_subst_intro B a x); auto.
    replace a_Star with (tm_subst_tm_tm a x a_Star) by reflexivity.
    eapply AnnTyping_tm_subst; eauto.
  - match goal with [ H : AnnTyping _ (a_CPi _ _) _ |- _ ] => inversion H; subst end.
    pick fresh c for (L \u fv_co_co_tm B).
    rewrite (open_co_subst_intro B g c); auto.
    replace a_Star with (co_subst_co_tm g c a_Star) by reflexivity.
    eapply AnnTyping_co_subst; eauto.
  - rewrite <- (app_nil_r G). apply AnnTyping_weaken; auto. rewrite app_nil_r; auto.
Qed.

Ltac inj_open :=
  match goal with
  | [ |- ?B = ?B0 ] =>
      match goal with
      | [ H1 : open_tm_wrt_tm B (a_Var_f ?x) = open_tm_wrt_tm B0 (a_Var_f ?x) |- _ ] =>
          eapply open_tm_inj with (x := x); auto
      | [ H1 : open_tm_wrt_co B (g_Var_f ?x) = open_tm_wrt_co B0 (g_Var_f ?x) |- _ ] =>
          eapply open_co_inj with (x := x); auto
      end
  end.

Lemma ann_unique :
 (forall G a A1, AnnTyping G a A1 -> forall A2, AnnTyping G a A2 -> A1 = A2) /\
 (forall G phi, AnnPropWff G phi -> True) /\
 (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D2 q1 q2, AnnIso G D2 g q1 q2 -> p1 = q1 /\ p2 = q2) /\
 (forall G D g a b, AnnDefEq G D g a b -> forall D2 a2 b2, AnnDefEq G D2 g a2 b2 -> a = a2 /\ b = b2) /\
 (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto.
  all: match goal with [ H : _ |- _ ] => inversion H; subst; clear H end.
  all: repeat match goal with
    | [ IH : forall A2, AnnTyping ?G ?b A2 -> ?T = A2, H : AnnTyping ?G ?b ?T2 |- _ ] =>
        tryif constr_eq T T2 then fail else (apply IH in H; subst)
    | [ IH : forall D2 a2 b2, AnnDefEq ?G D2 ?g a2 b2 -> ?a = a2 /\ ?b = b2, H : AnnDefEq ?G _ ?g ?a2 ?b2 |- _ ] =>
        tryif (constr_eq a a2; constr_eq b b2) then fail else (apply IH in H; destruct H; subst)
    | [ IH : forall D2 q1 q2, AnnIso ?G D2 ?g q1 q2 -> ?a = q1 /\ ?b = q2, H : AnnIso ?G _ ?g ?a2 ?b2 |- _ ] =>
        tryif (constr_eq a a2; constr_eq b b2) then fail else (apply IH in H; destruct H; subst)
    | [ H : ?C _ = ?C _ |- _ ] => injection H; clear H; intros; subst
    | [ H : ?C _ _ = ?C _ _ |- _ ] => injection H; clear H; intros; subst
    | [ H : ?C _ _ _ = ?C _ _ _ |- _ ] => injection H; clear H; intros; subst
    end.
  all: try solve [ split; auto ].
  all: try match goal with [ H1 : binds ?x ?s1 ?G, H2 : binds ?x ?s2 ?G, Hc : AnnCtx ?G |- _ ] =>
       let HH := fresh in assert (HH : s1 = s2) by (eapply binds_unique; eauto); inversion HH; subst; auto end.
  all: try match goal with [ H1 : binds ?F (Ax _ ?A1) an_toplevel, H2 : binds ?F (Ax _ ?A2) an_toplevel |- _ ] =>
       apply an_toplevel_inv in H1; apply an_toplevel_inv in H2; dsplit; subst; auto end.
  all: try split; f_equal.
  all: try (let x := fresh "x" in pick fresh x;
    repeat match goal with
    | [ IH : forall y, y `notin` ?L1 -> forall A2, AnnTyping _ _ A2 -> _, H : forall y, y `notin` ?L2 -> AnnTyping _ _ _ |- _ ] =>
        pose proof (IH x ltac:(auto) _ (H x ltac:(auto))); clear IH H
    | [ IH : forall y, y `notin` ?L1 -> forall D2 a2 b2, AnnDefEq _ D2 _ a2 b2 -> _, H : forall y, y `notin` ?L2 -> AnnDefEq _ _ _ _ _ |- _ ] =>
        pose proof (IH x ltac:(auto) _ _ _ (H x ltac:(auto))); clear IH H
    | [ E : forall y, y `notin` ?L -> open_tm_wrt_tm _ (a_Var_f y) = _ |- _ ] => pose proof (E x ltac:(auto)); clear E
    | [ E : forall y, y `notin` ?L -> open_tm_wrt_co _ (g_Var_f y) = _ |- _ ] => pose proof (E x ltac:(auto)); clear E
    end; dsplit;
    repeat match goal with
    | [ H : open_tm_wrt_tm ?B (a_Var_f ?x) = open_tm_wrt_tm ?B0 (a_Var_f ?x) |- _ ] =>
        tryif constr_eq B B0 then clear H else (assert (B = B0) by (eapply open_tm_inj; eauto); clear H; subst)
    | [ H : open_tm_wrt_co ?B (g_Var_f ?x) = open_tm_wrt_co ?B0 (g_Var_f ?x) |- _ ] =>
        tryif constr_eq B B0 then clear H else (assert (B = B0) by (eapply open_co_inj; eauto); clear H; subst)
    end;
    try reflexivity;
    match goal with
    | [ |- ?B = ?B0 ] =>
      first [ inj_open
            | assert (open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm B0 (a_Var_f x)) by congruence; inj_open
            | assert (open_tm_wrt_co B (g_Var_f x) = open_tm_wrt_co B0 (g_Var_f x)) by congruence; inj_open ]
    end).
Qed.

Lemma AnnTyping_unique : forall G a A1, AnnTyping G a A1 -> forall A2, AnnTyping G a A2 -> A1 = A2.
Proof. apply ann_unique. Qed.

(* ===== from AnnReg2.v ===== *)

Lemma open_co_subst_intro_tm : forall g u x, x `notin` fv_tm_tm_co g ->
  open_co_wrt_tm g u = tm_subst_tm_co u x (open_co_wrt_tm g (a_Var_f x)).
Proof. intros. unf. apply (proj1 (proj2 (proj2 tm_subst_intro))); auto. Qed.
Lemma open_co_subst_intro_co : forall g u x, x `notin` fv_co_co_co g ->
  open_co_wrt_co g u = co_subst_co_co u x (open_co_wrt_co g (g_Var_f x)).
Proof. intros. unf. apply (proj1 (proj2 (proj2 co_subst_intro))); auto. Qed.

Lemma ann_ctx_two_tm : forall x A G y, AnnCtx (x ~ Tm A ++ G) -> y `notin` dom G -> y <> x ->
  AnnCtx (x ~ Tm A ++ y ~ Tm A ++ G).
Proof.
  intros. inversion H; subst.
  assert (AnnCtx (y ~ Tm A ++ G)) by (constructor; auto).
  constructor; [auto | apply AnnTyping_weaken; auto | simpl; fsetdec].
Qed.

Lemma ann_ctx_two_co : forall x phi G y, AnnCtx (x ~ Co phi ++ G) -> y `notin` dom G -> y <> x ->
  AnnCtx (x ~ Co phi ++ y ~ Co phi ++ G).
Proof.
  intros. inversion H; subst.
  assert (AnnCtx (y ~ Co phi ++ G)) by (constructor; auto).
  constructor; [auto | apply AnnPropWff_weaken; auto | simpl; fsetdec].
Qed.

Lemma AnnTyping_rename_tm : forall x A G b T,
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm T (a_Var_f x)) ->
  x `notin` fv_tm_tm_tm b -> x `notin` fv_tm_tm_tm T ->
  forall y, y `notin` dom G ->
  AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f y)) (open_tm_wrt_tm T (a_Var_f y)).
Proof.
  intros. destruct (y == x). subst; auto.
  pose proof (AnnTyping_ctx _ _ _ H) as HC.
  pose proof (ann_ctx_two_tm _ _ _ _ HC H2 n) as HC2.
  pose proof (proj1 ann_weaken _ _ _ H (y ~ Tm A) (x ~ Tm A) G eq_refl HC2) as HW.
  inversion HC2; subst.
  pose proof (AnnTyping_tm_subst x A (y ~ Tm A ++ G) _ _ (a_Var_f y) HW) as HS.
  rewrite <- !open_subst_intro in HS; auto.
  apply HS. constructor; auto.
Qed.

Lemma AnnDefEq_rename_tm : forall x A G D g b1 b2,
  AnnDefEq (x ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f x)) (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) ->
  x `notin` fv_tm_tm_co g -> x `notin` fv_tm_tm_tm b1 -> x `notin` fv_tm_tm_tm b2 ->
  forall y, y `notin` dom G ->
  AnnDefEq (y ~ Tm A ++ G) D (open_co_wrt_tm g (a_Var_f y)) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm b2 (a_Var_f y)).
Proof.
  intros. destruct (y == x). subst; auto.
  pose proof (AnnDefEq_ctx _ _ _ _ _ H) as HC.
  pose proof (ann_ctx_two_tm _ _ _ _ HC H3 n) as HC2.
  pose proof (proj1 (proj2 (proj2 (proj2 ann_weaken))) _ _ _ _ _ H (y ~ Tm A) (x ~ Tm A) G eq_refl HC2) as HW.
  inversion HC2; subst.
  pose proof (AnnDefEq_tm_subst x A (y ~ Tm A ++ G) _ _ _ _ (a_Var_f y) HW) as HS.
  rewrite <- !open_subst_intro in HS; auto. rewrite <- open_co_subst_intro_tm in HS; auto.
  apply HS. constructor; auto.
Qed.

Lemma AnnTyping_rename_co : forall c phi G b T,
  AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co T (g_Var_f c)) ->
  c `notin` fv_co_co_tm b -> c `notin` fv_co_co_tm T ->
  forall d, d `notin` dom G ->
  AnnTyping (d ~ Co phi ++ G) (open_tm_wrt_co b (g_Var_f d)) (open_tm_wrt_co T (g_Var_f d)).
Proof.
  intros. destruct (d == c). subst; auto.
  pose proof (AnnTyping_ctx _ _ _ H) as HC.
  pose proof (ann_ctx_two_co _ _ _ _ HC H2 n) as HC2.
  pose proof (proj1 ann_weaken _ _ _ H (d ~ Co phi) (c ~ Co phi) G eq_refl HC2) as HW.
  inversion HC2; subst. destruct phi as [a1 a2 A1].
  pose proof (AnnTyping_co_subst c a1 a2 A1 (d ~ Co (Eq a1 a2 A1) ++ G) _ _ (g_Var_f d) HW) as HS.
  rewrite <- !open_co_subst_intro in HS; auto.
  apply HS. eapply An_Assn; eauto. simpl. fsetdec.
Qed.

Lemma AnnDefEq_rename_co : forall c phi G D g b1 b2,
  AnnDefEq (c ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f c)) (open_tm_wrt_co b1 (g_Var_f c)) (open_tm_wrt_co b2 (g_Var_f c)) ->
  c `notin` fv_co_co_co g -> c `notin` fv_co_co_tm b1 -> c `notin` fv_co_co_tm b2 -> c `notin` D ->
  forall d, d `notin` dom G ->
  AnnDefEq (d ~ Co phi ++ G) D (open_co_wrt_co g (g_Var_f d)) (open_tm_wrt_co b1 (g_Var_f d)) (open_tm_wrt_co b2 (g_Var_f d)).
Proof.
  intros. destruct (d == c). subst; auto.
  pose proof (AnnDefEq_ctx _ _ _ _ _ H) as HC.
  pose proof (ann_ctx_two_co _ _ _ _ HC H4 n) as HC2.
  pose proof (proj1 (proj2 (proj2 (proj2 ann_weaken))) _ _ _ _ _ H (d ~ Co phi) (c ~ Co phi) G eq_refl HC2) as HW.
  inversion HC2; subst. destruct phi as [a1 a2 A1].
  pose proof (AnnDefEq_co_subst c a1 a2 A1 (d ~ Co (Eq a1 a2 A1) ++ G) _ _ _ _ (g_Var_f d) HW) as HS.
  rewrite <- !open_co_subst_intro in HS; auto. rewrite <- open_co_subst_intro_co in HS; auto.
  apply HS.
  - eapply An_Assn; eauto. simpl. fsetdec.
  - intros. fsetdec.
Qed.

(* ===== from AnnReg3.v ===== *)

Lemma ann_abs_one : forall x A G b T rho L,
  x `notin` fv_tm_tm_tm b \u dom G ->
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) T -> AnnTyping G A a_Star ->
  (forall y, y `notin` L -> RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y)))) ->
  AnnTyping G (a_Abs rho A b) (a_Pi rho A (close_tm_wrt_tm x T)).
Proof.
  intros. apply (An_Abs (L \u dom G \u {{x}})); auto; intros y Fr.
  eapply AnnTyping_rename_tm with (x := x); auto.
  - unfold close_tm_wrt_tm; unf; rewrite (proj1 open_close_tm); auto.
  - pose proof (proj1 fv_close_tm T 0 x). unfold close_tm_wrt_tm. fsetdec.
Qed.

Lemma ann_abs_rhs : forall G D g1 A1 A2 rho b2 b3 B L,
  AnnDefEq G D g1 A1 A2 -> AnnTyping G A1 a_Star -> AnnTyping G A2 a_Star ->
  AnnTyping G (a_Abs rho A1 b2) B ->
  (forall x, x `notin` L -> open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))) ->
  (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))) ->
  exists B', AnnTyping G (a_Abs rho A2 b3) B'.
Proof.
  intros. inversion H2; subst.
  pick fresh y0 for (L \u L0 \u dom G \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B0).
  pick fresh x1 for (L \u L0 \u dom G \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B0 \u {{y0}}).
  assert (HC0 : AnnCtx G) by eauto using AnnTyping_ctx.
  assert (HC1 : AnnCtx (y0 ~ Tm A2 ++ G)) by (constructor; auto).
  assert (HC2 : AnnCtx (x1 ~ Tm A1 ++ y0 ~ Tm A2 ++ G)).
  { constructor; auto; try (apply AnnTyping_weaken; auto); simpl; fsetdec. }
  pose proof (proj1 ann_weaken _ _ _ (H11 x1 ltac:(auto)) (y0 ~ Tm A2) (x1 ~ Tm A1) G eq_refl HC2) as HW.
  assert (HV : AnnTyping (y0 ~ Tm A2 ++ G) (a_Conv (a_Var_f y0) (g_Sym g1)) A1).
  { eapply An_Conv.
    - constructor; auto.
    - eapply An_Sym with (B := a_Star) (A := a_Star).
      + apply AnnTyping_weaken; auto.
      + apply AnnTyping_weaken; auto.
      + apply An_Refl with (A := a_Star). constructor; auto.
      + apply AnnDefEq_weaken; auto. eapply AnnDefEq_avail; eauto. intros; simpl; fsetdec.
    - apply AnnTyping_weaken; auto. }
  pose proof (AnnTyping_tm_subst _ _ _ _ _ _ HW HV) as HS.
  rewrite <- open_subst_intro in HS; auto.
  rewrite <- H3 in HS; auto.
  eexists. eapply ann_abs_one with (x := y0); eauto.
Qed.

Lemma ann_reg :
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnPropWff G p1 /\ AnnPropWff G p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> (exists A, AnnTyping G a A) /\ (exists B, AnnTyping G b B)) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply ann_mutind; intros; auto; dsplit.
  all: repeat match goal with H : exists _, _ |- _ => destruct H end.
  all: try solve [ eexists; eauto ].
  all: try solve [ eauto ].
  all: try match goal with [ H : AnnTyping ?G (a_CPi ?phi _) _ |- AnnPropWff ?G ?phi ] => inversion H; subst; auto end.
  all: try match goal with [ H : AnnTyping ?G (a_Pi _ ?A _) _ |- exists _, AnnTyping ?G ?A _ ] => inversion H; subst; eauto end.
  all: try match goal with [ Hb : binds ?c (Co (Eq ?a ?b ?A)) ?G, Hc : AnnCtx ?G |- exists _, AnnTyping ?G _ _ ] =>
     let HH := fresh in pose proof (AnnCtx_binds_co _ Hc _ _ Hb) as HH; inversion HH; subst; eauto end.
  all: try match goal with [ H : AnnPropWff ?G (Eq ?a ?b ?A) |- exists _, AnnTyping ?G ?b _ ] => inversion H; subst; eauto end.
  all: try match goal with [ H : AnnPropWff ?G (Eq ?a ?b ?A) |- exists _, AnnTyping ?G ?a _ ] => inversion H; subst; eauto end.
  all: try match goal with [ H : AnnPropWff ?G (Eq ?a ?b ?A) |- exists _, AnnTyping ?G ?A _ ] =>
     inversion H; subst; eexists; eapply AnnTyping_regularity; eauto end.
  (* AbsCong *)
  all: try solve [ eapply ann_abs_rhs; eauto ].
  all: try match goal with [ H : forall x, x `notin` ?L -> (exists A, AnnTyping _ (open_tm_wrt_tm ?b1 (a_Var_f x)) A) /\ _
                             |- exists _, AnnTyping ?G (a_Abs _ _ ?b1) _ ] =>
     let x := fresh "x" in pick fresh x for (L \u fv_tm_tm_tm b1 \u dom G);
     destruct (H x ltac:(fsetdec)) as [[T HT] _];
     eexists; eapply (ann_abs_one x); [fsetdec | eauto | eauto | eassumption] end.
  (* PiSnd *)
  all: try match goal with [ H : AnnTyping ?G (a_Pi _ ?A ?B) _, Ha : AnnTyping ?G ?a ?A |- exists _, AnnTyping ?G (open_tm_wrt_tm ?B ?a) _ ] =>
     inversion H; subst;
     let x := fresh "x" in pick fresh x for (L \u fv_tm_tm_tm B);
     rewrite (open_subst_intro B a x); auto;
     eexists; eapply AnnTyping_tm_subst; eauto end.
  (* CPiSnd *)
  all: try match goal with [ H : AnnTyping ?G (a_CPi (Eq _ _ _) ?B) _, Hg : AnnDefEq ?G (dom ?G) ?g _ _ |- exists _, AnnTyping ?G (open_tm_wrt_co ?B ?g) _ ] =>
     inversion H; subst;
     let x := fresh "c" in pick fresh x for (L \u fv_co_co_tm B);
     rewrite (open_co_subst_intro B g x); auto;
     eexists; eapply AnnTyping_co_subst; eauto end.
Qed.

Lemma AnnDefEq_regularity : forall G D g a b, AnnDefEq G D g a b -> (exists A, AnnTyping G a A) /\ (exists B, AnnTyping G b B).
Proof. apply ann_reg. Qed.
Lemma AnnIso_regularity : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnPropWff G p1 /\ AnnPropWff G p2.
Proof. apply ann_reg. Qed.

(* ===== from Imp.v ===== *)

Scheme typing_ind' := Induction for Typing Sort Prop
with propwff_ind' := Induction for PropWff Sort Prop
with iso_ind' := Induction for Iso Sort Prop
with defeq_ind' := Induction for DefEq Sort Prop
with ctx_ind' := Induction for Ctx Sort Prop.
Combined Scheme imp_mutind from typing_ind', propwff_ind', iso_ind', defeq_ind', ctx_ind'.

Lemma imp_ctx_reg :
  (forall G a A, Typing G a A -> Ctx G) /\
  (forall G phi, PropWff G phi -> Ctx G) /\
  (forall G D p1 p2, Iso G D p1 p2 -> Ctx G) /\
  (forall G D a b A, DefEq G D a b A -> Ctx G) /\
  (forall G, Ctx G -> True).
Proof. apply imp_mutind; intros; auto. Qed.

Lemma Typing_ctx : forall G a A, Typing G a A -> Ctx G.
Proof. apply imp_ctx_reg. Qed.
Lemma PropWff_ctx : forall G phi, PropWff G phi -> Ctx G.
Proof. apply imp_ctx_reg. Qed.
Lemma Iso_ctx : forall G D p1 p2, Iso G D p1 p2 -> Ctx G.
Proof. apply imp_ctx_reg. Qed.
Lemma DefEq_ctx : forall G D a b A, DefEq G D a b A -> Ctx G.
Proof. apply imp_ctx_reg. Qed.

Lemma Ctx_uniq : forall G, Ctx G -> uniq G.
Proof. induction 1; auto. Qed.
#[export] Hint Resolve Ctx_uniq : core.

Ltac imp_avail_binder :=
  match goal with [ H : forall y, y `notin` ?L -> forall D', _ -> _,
                    Hc : forall c, c `in` ?D -> c `in` dom ?G -> c `in` ?D' |- _ ] =>
    eapply H; [auto | intros c0 Hc1 Hc2; simpl in Hc2; apply Hc; auto; fsetdec] end.

Lemma imp_avail :
  (forall G a A, Typing G a A -> True) /\
  (forall G phi, PropWff G phi -> True) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> Iso G D' p1 p2) /\
  (forall G D a b A, DefEq G D a b A -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> DefEq G D' a b A) /\
  (forall G, Ctx G -> True).
Proof.
  apply imp_mutind; intros; auto.
  all: try solve [econstructor; eauto 3].
  all: match goal with [ H : forall y, y `notin` ?L -> _, Hc : forall c, c `in` ?D -> _ -> _ |- _ ] =>
    first [ eapply (E_PiCong (L \u D)) | eapply (E_AbsCong (L \u D))
          | eapply (E_CPiCong (L \u D)) | eapply (E_CAbsCong (L \u D)) ] end.
  all: try (intros x Fr; imp_avail_binder).
  all: eauto 3.
Qed.

Lemma DefEq_avail : forall G D a b A, DefEq G D a b A -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> DefEq G D' a b A.
Proof. apply imp_avail. Qed.
Lemma Iso_avail : forall G D a b, Iso G D a b -> forall D', (forall c, c `in` D -> c `in` dom G -> c `in` D') -> Iso G D' a b.
Proof. apply imp_avail. Qed.
Lemma DefEq_dom : forall G D a b A, DefEq G D a b A -> DefEq G (dom G) a b A.
Proof. intros. eapply DefEq_avail; eauto. Qed.

(* ===== from ImpW.v ===== *)

Ltac imp_cof S :=
  first [ eapply (E_Pi S) | eapply (E_Abs S) | eapply (E_CPi S) | eapply (E_CAbs S)
        | eapply (E_PiCong S) | eapply (E_AbsCong S)
        | eapply (E_CPiCong S) | eapply (E_CAbsCong S) ].

Ltac iweak_binder :=
  match goal with
  | [ |- context [?x ~ ?s ++ ?F ++ ?E ++ ?G] ] =>
      rewrite_env ((x ~ s ++ F) ++ E ++ G);
      match goal with [ H : forall y, y `notin` _ -> forall E F G, _ -> _ -> _ |- _ ] => eapply H end;
      [ auto | simpl_env; reflexivity | simpl_env; econstructor; [auto | idtac | auto] ]
  end.

Lemma imp_weaken :
 (forall G0 a A, Typing G0 a A -> forall E F G, G0 = F ++ G -> Ctx (F ++ E ++ G) -> Typing (F ++ E ++ G) a A) /\
 (forall G0 phi, PropWff G0 phi -> forall E F G, G0 = F ++ G -> Ctx (F ++ E ++ G) -> PropWff (F ++ E ++ G) phi) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall E F G, G0 = F ++ G -> Ctx (F ++ E ++ G) -> Iso (F ++ E ++ G) D p1 p2) /\
 (forall G0 D a b A, DefEq G0 D a b A -> forall E F G, G0 = F ++ G -> Ctx (F ++ E ++ G) -> DefEq (F ++ E ++ G) D a b A) /\
 (forall G0, Ctx G0 -> True).
Proof.
  apply imp_mutind; intros; subst; auto.
  all: try solve [econstructor; eauto 3 using binds_weaken, DefEq_dom].
  all: match goal with [ H : forall y, y `notin` ?L -> _ |- context [?F ++ ?E ++ ?G] ] =>
     imp_cof (L \u dom (F ++ E ++ G)) end.
  all: try (intros x Fr; iweak_binder).
  all: eauto 3 using DefEq_dom.
Qed.

Lemma Typing_weaken : forall G a A, Typing G a A -> forall E, Ctx (E ++ G) -> Typing (E ++ G) a A.
Proof. intros. eapply (proj1 imp_weaken) with (F := nil); simpl; eauto. Qed.
Lemma PropWff_weaken : forall G phi, PropWff G phi -> forall E, Ctx (E ++ G) -> PropWff (E ++ G) phi.
Proof. intros. eapply (proj1 (proj2 imp_weaken)) with (F := nil); simpl; eauto. Qed.
Lemma DefEq_weaken : forall G D a b A, DefEq G D a b A -> forall E, Ctx (E ++ G) -> DefEq (E ++ G) D a b A.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 imp_weaken)))) with (F := nil); simpl; eauto. Qed.

Lemma Ctx_strengthen : forall G1 G2, Ctx (G1 ++ G2) -> Ctx G2.
Proof.
  induction G1; intros; simpl in *; auto.
  inversion H; subst; eauto.
Qed.

Lemma Ctx_binds_tm : forall G, Ctx G -> forall y B, binds y (Tm B) G -> Typing G B a_Star.
Proof.
  intros G H. induction H as [| G0 x0 A0 H IH HA Hx | G0 c0 phi0 H IH Hp Hc]; intros y B Hb; simpl in *.
  - inversion Hb.
  - eapply Typing_weaken with (E := x0 ~ Tm A0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb; subst; auto | eauto].
  - eapply Typing_weaken with (E := c0 ~ Co phi0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb | eauto].
Qed.

Lemma Ctx_binds_co : forall G, Ctx G -> forall d psi, binds d (Co psi) G -> PropWff G psi.
Proof.
  intros G H. induction H as [| G0 x0 A0 H IH HA Hx | G0 c0 phi0 H IH Hp Hc]; intros y B Hb; simpl in *.
  - inversion Hb.
  - eapply PropWff_weaken with (E := x0 ~ Tm A0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb | eauto].
  - eapply PropWff_weaken with (E := c0 ~ Co phi0); [|econstructor; eauto].
    destruct Hb as [Hb|Hb]; [inversion Hb; subst; auto | eauto].
Qed.

(* ===== from ImpLc.v ===== *)

Lemma imp_lc :
 (forall G a A, Typing G a A -> lc_tm a /\ lc_tm A) /\
 (forall G phi, PropWff G phi -> lc_constraint phi) /\
 (forall G D p1 p2, Iso G D p1 p2 -> lc_constraint p1 /\ lc_constraint p2) /\
 (forall G D a b A, DefEq G D a b A -> lc_tm a /\ lc_tm b /\ lc_tm A) /\
 (forall G, Ctx G -> forall x s, binds x s G -> lc_srt s).
Proof.
  apply imp_mutind; intros; inst_fresh; dsplit.
  all: try match goal with [ H : forall x s, binds x s ?G -> lc_srt s, H1 : binds _ _ ?G |- _ ] =>
                pose proof (H _ _ H1) end.
  all: lc_inv.
  all: try solve [ repeat split; eauto 4 with lc ].
  all: try solve [ lc_binder ].
  all: try match goal with [ H : binds _ _ nil |- _ ] => inversion H end.
  all: try match goal with [ H : binds _ _ (_ ++ _) |- _ ] => apply binds_app_1 in H; destruct H as [H|H];
     [ simpl in H; destruct H as [H|H]; [inversion H; subst; simpl; auto | inversion H] | eauto ] end.
  all: try match goal with [ H : lc_tm (a_CPi _ ?B) |- lc_tm (open_tm_wrt_co ?B g_Triv) ] => eapply lc_CPi_open; eauto with lc end.
  Unshelve. all: exact anyatom.
Qed.

Lemma Typing_lc1 : forall G a A, Typing G a A -> lc_tm a.
Proof. apply imp_lc. Qed.
Lemma Typing_lc2 : forall G a A, Typing G a A -> lc_tm A.
Proof. apply imp_lc. Qed.
Lemma Ctx_lc : forall G, Ctx G -> forall x s, binds x s G -> lc_srt s.
Proof. apply imp_lc. Qed.

(* ===== from ImpFv.v ===== *)

Ltac clear_ijudg := repeat match goal with
  | [ H : Typing _ _ _ |- _ ] => clear H
  | [ H : PropWff _ _ |- _ ] => clear H
  | [ H : Iso _ _ _ _ |- _ ] => clear H
  | [ H : DefEq _ _ _ _ _ |- _ ] => clear H
  | [ H : Ctx _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> Typing _ _ _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> DefEq _ _ _ _ _ |- _ ] => clear H
  | [ H : forall x, x `notin` _ -> RhoCheck _ _ _ |- _ ] => clear H
  | [ H : Beta _ _ |- _ ] => clear H
  end.

Lemma imp_fv :
 (forall G a A, Typing G a A -> forall x, x `notin` dom G -> x `notin` fvt a /\ x `notin` fvt A) /\
 (forall G phi, PropWff G phi -> forall x, x `notin` dom G -> x `notin` fvp phi) /\
 (forall G D p1 p2, Iso G D p1 p2 -> forall x, x `notin` dom G -> x `notin` fvp p1 /\ x `notin` fvp p2) /\
 (forall G D a b A, DefEq G D a b A -> forall x, x `notin` dom G -> x `notin` fvt a /\ x `notin` fvt b /\ x `notin` fvt A) /\
 (forall G, Ctx G -> forall y s, binds y s G -> forall x, x `notin` dom G -> x `notin` fvs s).
Proof.
  apply imp_mutind; intros.
  all: try solve [ match goal with [ H : binds _ _ nil |- _ ] => inversion H end ].
  all: try match goal with [ Hb : binds ?y ?s ((?z ~ ?s0) ++ ?G), Hx : ?x `notin` dom ((?z ~ ?s0) ++ ?G) |- ?x `notin` fvs ?s ] =>
     simpl in Hx; apply notin_add_inv in Hx; destruct Hx;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ destruct Hb as [Hb|Hb]; [inversion Hb; subst; simpl;
         match goal with [ IH : forall x, x `notin` dom G -> _ |- _ ] =>
            first [apply (proj1 (IH x ltac:(auto))) | apply (IH x ltac:(auto))] end | inversion Hb]
     | match goal with [ IH : forall y s, binds y s G -> _ |- _ ] => eapply IH; eauto end ] end.
  all: clear_ijudg; inst_x; dsplit.
  all: try match goal with [ H : forall y s, binds y s ?G -> forall x, x `notin` dom ?G -> _,
                             H1 : binds _ _ ?G, Hx : ?x `notin` dom ?G |- _ ] =>
                pose proof (H _ _ H1 x Hx) end.
  all: simpl in *; unfold fvt, fvg, fvp, fvs in *; unf; simpl in *.
  all: notin_split.
  all: try match goal with [ H : binds ?c _ ?G, Hx : ?x `notin` dom ?G |- _ ] =>
          assert (x <> c) by (intro; subst; apply Hx; eapply binds_In; eauto) end.
  all: repeat split; notin_solve.
  all: simpl; apply notin_empty'.
Qed.

Lemma Typing_fv : forall G a A, Typing G a A -> forall x, x `notin` dom G ->
  x `notin` fv_tm_tm_tm a /\ x `notin` fv_co_co_tm a /\ x `notin` fv_tm_tm_tm A /\ x `notin` fv_co_co_tm A.
Proof. intros. eapply (proj1 imp_fv) in H; eauto. unfold fvt in *. dsplit; notin_split; auto. Qed.
Lemma PropWff_fv : forall G phi, PropWff G phi -> forall x, x `notin` dom G ->
  x `notin` fv_tm_tm_constraint phi /\ x `notin` fv_co_co_constraint phi.
Proof. intros. eapply (proj1 (proj2 imp_fv)) in H; eauto. unfold fvp in *. notin_split; split; auto. Qed.
Lemma Ctx_fv : forall G, Ctx G -> forall y s, binds y s G -> forall x, x `notin` dom G -> x `notin` fvs s.
Proof. apply imp_fv. Qed.

(* ===== from ImpSubst.v ===== *)


Lemma ctx_mid : forall F x s G, Ctx (F ++ x ~ s ++ G) -> Ctx G /\ x `notin` dom G.
Proof. intros. apply Ctx_strengthen in H. inversion H; subst; auto. Qed.
Lemma ctx_tail_fresh : forall F x s G, Ctx (F ++ x ~ s ++ G) -> forall y s', binds y s' G -> x `notin` fvs s'.
Proof. intros. apply ctx_mid in H. destruct H. eapply Ctx_fv; eauto. Qed.
Lemma ctx_mid_tm : forall F x A G, Ctx (F ++ x ~ Tm A ++ G) -> x `notin` fv_tm_tm_tm A.
Proof. intros. apply Ctx_strengthen in H. inversion H; subst. eapply Typing_fv in H4; eauto. dsplit; auto. Qed.
Lemma ctx_mid_co : forall F x phi G, Ctx (F ++ x ~ Co phi ++ G) -> x `notin` fv_co_co_constraint phi.
Proof. intros. apply Ctx_strengthen in H. inversion H; subst. eapply PropWff_fv in H4; eauto. dsplit; auto. Qed.

Lemma RhoCheck_subst_open_imp : forall rho y b a x, y <> x -> deg_tm_tm 0 a -> y `notin` fv_tm_tm_tm a ->
  RhoCheck rho y (open_tm_wrt_tm b (a_Var_f y)) ->
  RhoCheck rho y (open_tm_wrt_tm (tm_subst_tm_tm a x b) (a_Var_f y)).
Proof.
  intros. rewrite <- tm_subst_var_open; auto. apply RhoCheck_subst; auto.
Qed.

Lemma Beta_subst_lc : forall a1 a2 a x, Beta a1 a2 -> lc_tm a -> Beta (tm_subst_tm_tm a x a1) (tm_subst_tm_tm a x a2).
Proof. intros. apply Beta_subst_tm; auto. Qed.

Ltac use_IHi := match goal with
  | [ H : forall F x A G a, _ = _ -> Typing G a A -> _ |- _ ] => eapply H; [ reflexivity | eassumption ]
  end.

Ltac isubst_binder :=
  intros y Fr;
  match goal with
  | [ |- context [ (map (tm_subst_tm_sort ?a ?x) ?F) ++ ?G ] ] =>
    match goal with
    | [ IH : forall z, z `notin` ?L -> forall F1 x1 A1 G1 a1, (z ~ ?s) ++ _ = _ -> _, Ha : Typing G a ?A |- _ ] =>
        let HH := fresh in
        pose proof (IH y ltac:(fsetdec) (y ~ s ++ F) x A G a eq_refl Ha) as HH;
        simpl in HH; rw_subst_open_in HH; simpl in HH; simpl_var_neq; unf; exact HH
    end
  end.

Lemma imp_subst_tm :
 (forall G0 b B, Typing G0 b B -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> Typing G a A ->
     Typing (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B)) /\
 (forall G0 phi, PropWff G0 phi -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> Typing G a A ->
     PropWff (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_constraint a x phi)) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> Typing G a A ->
     Iso (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2)) /\
 (forall G0 D b1 b2 B, DefEq G0 D b1 b2 B -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> Typing G a A ->
     DefEq (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2) (tm_subst_tm_tm a x B)) /\
 (forall G0, Ctx G0 -> forall F x A G a, G0 = F ++ x ~ Tm A ++ G -> Typing G a A ->
     Ctx (map (tm_subst_tm_sort a x) F ++ G)).
Proof.
  apply imp_mutind; intros; subst.
  all: try match goal with [ Ha : Typing ?G ?a ?A |- _ ] =>
     pose proof (Typing_lc1 _ _ _ Ha) as Hlca;
     pose proof (deg_of_lc_tm _ Hlca); pose proof (deg_co_of_lc_tm _ Hlca) end.
  all: unf; simpl; rw_subst_open; simpl.
  all: try solve [ econstructor; (try solve [use_IHi]); (try solve [eapply DefEq_dom; use_IHi]);
                   eauto 3 using Beta_subst_lc ].
  all: try match goal with [ H : forall z, z `notin` ?L -> _, Ha : Typing ?G ?a _ |- context [ map (tm_subst_tm_sort ?a ?x) ?F ++ ?G ] ] =>
      imp_cof (L \u {{x}} \u dom F \u dom G \u fv_tm_tm_tm a) end.
  all: try isubst_binder.
  all: try solve [ use_IHi | eapply DefEq_dom; use_IHi ].
  all: try (intros y Fr; apply RhoCheck_subst_open_imp;
            try (intro; subst; fsetdec); try assumption; try fsetdec;
            match goal with H : forall z, z `notin` ?L -> _ |- _ => apply H; fsetdec end).
  all: try match goal with [ H : nil = _ ++ _ ~ _ ++ _ |- _ ] => destruct F; inversion H end.
  all: try match goal with [ H : ?z ~ ?s ++ ?G1 = ?F ++ ?x ~ Tm ?A ++ ?G |- Ctx _ ] =>
     destruct F as [|[w s0] F]; simpl in H; inversion H; subst; simpl;
     try assumption; econstructor; [ use_IHi | use_IHi | ] end.
  all: try match goal with [ Hn : ~ ?w `in` dom (_ ++ _) |- ?w `notin` dom _ ] =>
     rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec end.
  (* Var *)
  all: try match goal with [ Hb : binds ?y (Tm ?B) (?F ++ ?x ~ Tm ?A ++ ?G), Hc : Ctx (?F ++ ?x ~ Tm ?A ++ ?G),
                             Ha : Typing ?G ?a ?A |- Typing _ (if _ then _ else _) _ ] =>
     assert (HC : Ctx (map (tm_subst_tm_sort a x) F ++ G)) by use_IHi;
     match goal with |- context [if ?e then _ else _] => destruct e end;
     [ subst; assert (HE : Tm B = Tm A) by (eapply binds_mid_eq; eauto); inversion HE; subst;
       rewrite (proj1 tm_subst_fresh) by (eapply ctx_mid_tm; eauto);
       apply Typing_weaken; auto
     | apply E_Var; auto;
       apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ apply binds_app_2; apply binds_map with (f := tm_subst_tm_sort a x) in Hb; exact Hb
       | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
         [ destruct Hb as [Hb|Hb]; inversion Hb; subst; congruence
         | apply binds_app_3; rewrite (proj1 tm_subst_fresh); auto;
           pose proof (ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvt in HF; notin_split; auto ] ] ] end.
  (* Assn *)
  all: try match goal with [ Hb : binds ?c (Co (Eq ?a1 ?b1 ?A1)) (?F ++ ?x ~ Tm ?A ++ ?G), Hc : Ctx (?F ++ ?x ~ Tm ?A ++ ?G),
                             Ha : Typing ?G ?a ?A |- DefEq _ _ _ _ _ ] =>
     assert (HC : Ctx (map (tm_subst_tm_sort a x) F ++ G)) by use_IHi;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ eapply E_Assn; [exact HC | | eassumption]; apply binds_app_2; apply binds_map with (f := tm_subst_tm_sort a x) in Hb; exact Hb
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ destruct Hb as [Hb|Hb]; inversion Hb
       | pose proof (ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvp in HF; simpl in HF; notin_split;
         rewrite !(proj1 tm_subst_fresh) by auto; eapply E_Assn; [exact HC | apply binds_app_3; eassumption | assumption ] ] ] end.
  (* Fam *)
  all: try match goal with [ Hb : binds ?F (Ax ?a0 ?A0) toplevel |- Typing _ (a_Fam ?F) _ ] =>
     pose proof Hb as Hb2; apply toplevel_inv in Hb2; dsplit; subst;
     rewrite (proj1 tm_subst_fresh) by (simpl; fsetdec);
     eapply E_Fam; [ use_IHi | eassumption | auto ] end.
Qed.

Lemma Typing_tm_subst : forall x A G b B a, Typing (x ~ Tm A ++ G) b B -> Typing G a A ->
  Typing G (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B).
Proof. intros. pose proof (proj1 imp_subst_tm _ _ _ H nil x A G a eq_refl H0). simpl in *. auto. Qed.

(* ===== from ImpCoSubst.v ===== *)
Section ImpCoSubstSec.

Lemma RhoCheck_csubst_imp : forall rho y b g c, deg_tm_co 0 g -> fv_tm_tm_co g [=] empty ->
  RhoCheck rho y (open_tm_wrt_tm b (a_Var_f y)) ->
  RhoCheck rho y (open_tm_wrt_tm (co_subst_co_tm g c b) (a_Var_f y)).
Proof.
  intros. unf.
  assert (E : co_subst_co_tm g c (open_tm_wrt_tm_rec 0 (a_Var_f y) b) = open_tm_wrt_tm_rec 0 (a_Var_f y) (co_subst_co_tm g c b)) by (rewrite S1; auto).
  rewrite <- E. inversion H1; subst; constructor; auto.
  pose proof (proj1 fv_tm_subst_co (open_tm_wrt_tm_rec 0 (a_Var_f y) b) g c). fsetdec.
Qed.

Lemma Beta_csubst_lc : forall a1 a2 g c, Beta a1 a2 -> lc_co g -> Beta (co_subst_co_tm g c a1) (co_subst_co_tm g c a2).
Proof. intros. apply Beta_subst_co; auto. Qed.

Lemma lc_triv : lc_co g_Triv.
Proof. constructor. Qed.
Lemma deg_tm_triv : deg_tm_co 0 g_Triv.
Proof. simpl; auto. Qed.
Lemma deg_co_triv : deg_co_co 0 g_Triv.
Proof. simpl; auto. Qed.
Lemma fv_triv : fv_tm_tm_co g_Triv [=] empty.
Proof. simpl. fsetdec. Qed.
#[local] Hint Resolve lc_triv deg_tm_triv deg_co_triv fv_triv : core.

Ltac use_IHic := match goal with
  | [ H : forall F c a1 a2 A1 G, _ = _ -> DefEq G (dom G) a1 a2 A1 -> _ |- _ ] =>
      eapply H; [ reflexivity | eassumption | try solve [intros; apply dom_sub_tail | assumption] .. ]
  end.

Ltac icsubst_binder :=
  intros y Fr;
  match goal with
  | [ |- context [ (map (co_subst_co_sort ?g ?c) ?F) ++ ?G ] ] =>
    match goal with
    | [ IH : forall z, z `notin` ?L -> forall F1 c1 a1 a2 A1 G1, (z ~ ?s) ++ _ = _ -> _,
        Hg : DefEq G (dom G) ?a1 ?a2 ?A1 |- _ ] =>
        let HH := fresh in
        pose proof (IH y ltac:(fsetdec) (y ~ s ++ F) c a1 a2 A1 G eq_refl Hg) as HH;
        try specialize (HH ltac:(assumption));
        simpl in HH; rw_csubst_open_in HH; simpl in HH; simpl_var_neq; unf; exact HH
    end
  end.

Lemma imp_subst_co :
 (forall G0 b B, Typing G0 b B -> forall F c a1 a2 A1 G, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> DefEq G (dom G) a1 a2 A1 ->
     Typing (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_tm g_Triv c b) (co_subst_co_tm g_Triv c B)) /\
 (forall G0 phi, PropWff G0 phi -> forall F c a1 a2 A1 G, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> DefEq G (dom G) a1 a2 A1 ->
     PropWff (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_constraint g_Triv c phi)) /\
 (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall F c a1 a2 A1 G, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> DefEq G (dom G) a1 a2 A1 ->
     (c `in` D -> dom G [<=] D) ->
     Iso (map (co_subst_co_sort g_Triv c) F ++ G) D (co_subst_co_constraint g_Triv c p1) (co_subst_co_constraint g_Triv c p2)) /\
 (forall G0 D b1 b2 B, DefEq G0 D b1 b2 B -> forall F c a1 a2 A1 G, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> DefEq G (dom G) a1 a2 A1 ->
     (c `in` D -> dom G [<=] D) ->
     DefEq (map (co_subst_co_sort g_Triv c) F ++ G) D (co_subst_co_tm g_Triv c b1) (co_subst_co_tm g_Triv c b2) (co_subst_co_tm g_Triv c B)) /\
 (forall G0, Ctx G0 -> forall F c a1 a2 A1 G, G0 = F ++ c ~ Co (Eq a1 a2 A1) ++ G -> DefEq G (dom G) a1 a2 A1 ->
     Ctx (map (co_subst_co_sort g_Triv c) F ++ G)).
Proof.
  apply imp_mutind; intros; subst.
  all: unf; simpl; rw_csubst_open; simpl.
  all: try solve [ econstructor; (try solve [use_IHic]); (try solve [eapply DefEq_dom; use_IHic]);
                   eauto 3 using Beta_csubst_lc ].
  all: try match goal with [ H : forall z, z `notin` ?L -> _, Hg : DefEq ?G _ _ _ _ |- context [ map (co_subst_co_sort _ ?c) ?F ++ ?G ] ] =>
      imp_cof (L \u {{c}} \u dom F \u dom G) end.
  all: try icsubst_binder.
  all: try solve [ use_IHic | eapply DefEq_dom; use_IHic ].
  all: try (intros y Fr; apply RhoCheck_csubst_imp; auto;
            match goal with H : forall z, z `notin` ?L -> _ |- _ => apply H; fsetdec end).
  all: try match goal with [ H : nil = _ ++ _ ~ _ ++ _ |- _ ] => destruct F; inversion H end.
  all: try match goal with [ H : ?z ~ ?s ++ ?G1 = ?F ++ ?x ~ Co ?A ++ ?G |- Ctx _ ] =>
     destruct F as [|[w s0] F]; simpl in H; inversion H; subst; simpl;
     try assumption; econstructor; [ use_IHic | use_IHic | ] end.
  all: try match goal with [ Hn : ~ ?w `in` dom (_ ++ _) |- ?w `notin` dom _ ] =>
     rewrite dom_app in *; rewrite dom_map; simpl in *; fsetdec end.
  (* Var *)
  all: try match goal with [ Hb : binds ?y (Tm ?B) (?F ++ ?c ~ Co ?phi ++ ?G), Hc : Ctx (?F ++ ?c ~ Co ?phi ++ ?G),
                             Hg : DefEq ?G _ _ _ _ |- Typing _ (a_Var_f _) _ ] =>
     assert (HC : Ctx (map (co_subst_co_sort g_Triv c) F ++ G)) by use_IHic;
     apply E_Var; auto;
     apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
     [ apply binds_app_2; apply binds_map with (f := co_subst_co_sort g_Triv c) in Hb; exact Hb
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ destruct Hb as [Hb|Hb]; inversion Hb
       | apply binds_app_3; rewrite (proj1 co_subst_fresh); auto;
         pose proof (ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvt in HF; notin_split; auto ] ] end.
  (* Fam *)
  all: try match goal with [ Hb : binds ?F (Ax ?a0 ?A0) toplevel |- Typing _ (a_Fam ?F) _ ] =>
     pose proof Hb as Hb2; apply toplevel_inv in Hb2; dsplit; subst;
     rewrite (proj1 co_subst_fresh) by (simpl; fsetdec);
     eapply E_Fam; [ use_IHic | eassumption | auto ] end.
  (* Assn *)
  all: try match goal with [ Hb : binds ?d (Co (Eq ?a ?b ?A)) (?F ++ ?c ~ Co (Eq ?a1 ?a2 ?A1) ++ ?G),
                             Hc : Ctx (?F ++ ?c ~ Co _ ++ ?G), Hg : DefEq ?G (dom ?G) ?a1 ?a2 ?A1,
                             Hsub : ?c `in` ?D -> dom ?G [<=] ?D, Hd : ?d `in` ?D |- DefEq _ ?D _ _ _ ] =>
     assert (HC : Ctx (map (co_subst_co_sort g_Triv c) F ++ G)) by use_IHic;
     destruct (d == c);
     [ subst; assert (HE : Co (Eq a b A) = Co (Eq a1 a2 A1)) by (eapply binds_mid_eq; eauto); inversion HE; subst;
       pose proof (ctx_mid_co _ _ _ _ Hc) as HF; simpl in HF; notin_split;
       rewrite !(proj1 co_subst_fresh) by auto;
       eapply DefEq_avail; [ apply DefEq_weaken; eauto | intros; apply Hsub; auto ]
     | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
       [ eapply E_Assn; [exact HC | | eassumption ]; apply binds_app_2;
         apply binds_map with (f := co_subst_co_sort g_Triv c) in Hb; exact Hb
       | apply binds_app_1 in Hb; destruct Hb as [Hb|Hb];
         [ destruct Hb as [Hb|Hb]; inversion Hb; subst; congruence
         | pose proof (ctx_tail_fresh _ _ _ _ Hc _ _ Hb) as HF; simpl in HF; unfold fvp in HF; simpl in HF; notin_split;
           rewrite !(proj1 co_subst_fresh) by auto; eapply E_Assn; [exact HC | apply binds_app_3; eassumption | assumption ] ] ] ] end.
Qed.

Lemma Typing_co_subst : forall c a1 a2 A1 G b B, Typing (c ~ Co (Eq a1 a2 A1) ++ G) b B -> DefEq G (dom G) a1 a2 A1 ->
  Typing G (co_subst_co_tm g_Triv c b) (co_subst_co_tm g_Triv c B).
Proof. intros. pose proof (proj1 imp_subst_co _ _ _ H nil c a1 a2 A1 G eq_refl H0). simpl in *. auto. Qed.

End ImpCoSubstSec.

(* ===== from ImpReg.v ===== *)

Lemma Typing_Pi_inv : forall G T S, Typing G T S -> forall rho A B, T = a_Pi rho A B ->
  Typing G A a_Star /\ exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  induction 1; intros; try discriminate; eauto.
  all: match goal with [ H : _ = _ |- _ ] => inversion H; subst; split; eauto end.
Qed.

Lemma Typing_CPi_inv : forall G T S, Typing G T S -> forall phi B, T = a_CPi phi B ->
  PropWff G phi /\ exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  induction 1; intros; try discriminate; eauto.
  all: match goal with [ H : _ = _ |- _ ] => inversion H; subst; split; eauto end.
Qed.

Lemma Typing_regularity : forall G a A, Typing G a A -> Typing G A a_Star.
Proof.
  induction 1; eauto.
  all: try solve [eapply Ctx_binds_tm; eauto].
  all: try solve [apply E_Star; auto].
  all: try solve [apply E_Star; eapply Typing_ctx; eauto].
  all: try solve [apply E_Star; eapply PropWff_ctx; eauto].
  all: try solve [apply (E_Pi L); auto].
  all: try solve [apply (E_CPi L); auto].
  - edestruct (Typing_Pi_inv _ _ _ IHTyping1) as [HA [L HB]]; eauto.
    pick fresh x for (L \u fv_tm_tm_tm B).
    rewrite (open_subst_intro B a x); auto.
    replace a_Star with (tm_subst_tm_tm a x a_Star) by reflexivity.
    eapply Typing_tm_subst; eauto.
  - edestruct (Typing_Pi_inv _ _ _ IHTyping1) as [HA [L HB]]; eauto.
    pick fresh x for (L \u fv_tm_tm_tm B).
    rewrite (open_subst_intro B a x); auto.
    replace a_Star with (tm_subst_tm_tm a x a_Star) by reflexivity.
    eapply Typing_tm_subst; eauto.
  - edestruct (Typing_CPi_inv _ _ _ IHTyping) as [HA [L HB]]; eauto.
    pick fresh c for (L \u fv_co_co_tm B1).
    rewrite (open_co_subst_intro B1 g_Triv c); auto.
    replace a_Star with (co_subst_co_tm g_Triv c a_Star) by reflexivity.
    eapply Typing_co_subst; eauto.
  - rewrite <- (app_nil_r G). apply Typing_weaken; auto. rewrite app_nil_r; auto.
Qed.

Lemma Iso_sym : forall G D p1 p2, Iso G D p1 p2 -> Iso G D p2 p1.
Proof.
  intros. destruct H.
  - apply E_PropCong; apply E_Sym; auto.
  - apply E_IsoConv; auto. apply E_Sym; auto.
  - eapply E_CPiFst. apply E_Sym; eauto.
Qed.

(* ===== from Main1.v ===== *)

Lemma dom_erase : forall G, dom (erase_context G) = dom G.
Proof. induction G as [|[x s] G]; simpl; auto. unfold erase_context in *. simpl. rewrite IHG. auto. Qed.

Lemma erase_open_eq : forall b u, erase_tm (open_tm_wrt_tm b u) = open_tm_wrt_tm (erase_tm b) (erase_tm u).
Proof. intros. unf. apply erase_open_tm. Qed.
Lemma erase_open_co_eq : forall b g, erase_tm (open_tm_wrt_co b g) = erase_tm b.
Proof. intros. unf. apply erase_open_co. Qed.
Lemma open_co_erase_eq : forall b g, open_tm_wrt_co (erase_tm b) g = erase_tm b.
Proof. intros. unf. apply open_co_erase. Qed.

Lemma erase_ctx_tm : forall x A G, erase_context (x ~ Tm A ++ G) = x ~ Tm (erase_tm A) ++ erase_context G.
Proof. reflexivity. Qed.
Lemma erase_ctx_co : forall c phi G, erase_context (c ~ Co phi ++ G) = c ~ Co (erase_constraint phi) ++ erase_context G.
Proof. reflexivity. Qed.

Lemma erase_binds : forall G c t, binds c t G -> binds c (erase_sort t) (erase_context G).
Proof. intros. unfold erase_context. apply binds_map. auto. Qed.

Lemma toplevel_binds : forall F a A, binds F (Ax a A) an_toplevel -> binds F (Ax (erase_tm a) (erase_tm A)) toplevel.
Proof. intros. unfold toplevel, erase_sig. apply binds_map with (f := erase_csort) in H. auto. Qed.

Ltac erw := repeat first [ rewrite erase_open_eq in * | rewrite erase_open_co_eq in * | rewrite open_co_erase_eq in *
                          | rewrite erase_ctx_tm in * | rewrite erase_ctx_co in * | rewrite dom_erase in * ].

Lemma erase_mutual' :
  (forall G a A, AnnTyping G a A ->
          Typing (erase_context G) (erase_tm a) (erase_tm A) /\
          (forall b rho c, a = a_App b rho c -> forall C, AnnTyping G c C -> Typing (erase_context G) (erase_tm c) (erase_tm C))) /\
  (forall G phi, AnnPropWff G phi ->
          PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D
              (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b,
      AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G)).
Proof.
  apply ann_mutind.
  - (* Star *) intros G HC IHC. split; [simpl; apply E_Star; auto | intros; discriminate].
  - (* Var *) intros G x A HC IHC Hb. split; [simpl; apply E_Var; auto; apply (erase_binds _ _ _ Hb) | intros; discriminate].
  - (* Pi *) intros L G rho A B HB IHB HA [IHA _]. split; [|intros; discriminate]. simpl.
    apply (E_Pi L); auto. intros x Fr. destruct (IHB x Fr) as [IH _]. erw. exact IH.
  - (* Abs *) intros L G rho A a B HA [IHA _] Hb IHb Hrho. split; [|intros; discriminate]. simpl.
    apply (E_Abs L); auto.
    + intros x Fr. destruct (IHb x Fr) as [IH _]. erw. exact IH.
    + intros x Fr. pose proof (Hrho x Fr) as HH. erw. exact HH.
  - (* App *) intros G b rho a B A Hb [IHb _] Ha [IHa _]. split.
    + destruct rho; simpl in *; erw.
      * eapply E_App; eauto.
      * eapply E_IApp; eauto.
    + intros b' rho' c Heq C HC. inversion Heq; subst.
      assert (C = A) by (eapply AnnTyping_unique; eauto). subst. auto.
  - (* Conv *) intros G a g B A Ha [IHa _] Hg IHg HB [IHB _]. split; [|intros; discriminate]. simpl.
    eapply E_Conv; eauto. rewrite dom_erase. apply (IHg a_Star). eapply AnnTyping_regularity; eauto.
  - (* CPi *) intros L G phi B Hphi IHphi HB IHB. split; [|intros; discriminate]. simpl.
    apply (E_CPi L); auto. intros c Fr. destruct (IHB c Fr) as [IH _]. erw. exact IH.
  - (* CAbs *) intros L G phi a B Hphi IHphi Ha IHa. split; [|intros; discriminate]. simpl.
    apply (E_CAbs L); auto. intros c Fr. destruct (IHa c Fr) as [IH _]. erw. exact IH.
  - (* CApp *) intros G a1 g B a b A1 Ha1 [IHa1 _] Hg IHg. split; [|intros; discriminate]. simpl.
    simpl in *. erw. rewrite <- (open_co_erase_eq B g_Triv).
    eapply E_CApp. exact IHa1. rewrite dom_erase. apply IHg.
    pose proof (AnnTyping_regularity _ _ _ Ha1) as HR. inversion HR; subst.
    match goal with [ H : AnnPropWff _ (Eq _ _ _) |- _ ] => inversion H; subst; auto end.
  - (* Fam *) intros G F A a HC IHC Hb HA [IHA _]. split; [|intros; discriminate]. simpl.
    simpl in *. eapply E_Fam; [auto | apply toplevel_binds; eauto | exact IHA].
  - (* Wff *) intros G a b A B Ha [IHa _] Hb [IHb _] Heq. simpl.
    apply E_Wff; auto. rewrite Heq; auto. eapply Typing_regularity; eauto.
  - (* PropCong *) intros G D g1 A g2 A1 B1 A2 B2 Hg1 IHg1 Hg2 IHg2 Hw1 IHw1 Hw2 IHw2. simpl.
    inversion Hw1; subst. apply E_PropCong; auto.
    match goal with [ H : erase_tm ?A = erase_tm ?B |- _ ] => rewrite H; auto end.
  - (* CPiFst *) intros G D g phi1 phi2 A2 B2 Hg IHg.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg) as [[T HT] _].
    inversion HT; subst. eapply E_CPiFst. apply (IHg a_Star HT).
  - (* IsoSym *) intros G D g phi2 phi1 Hg IHg. apply Iso_sym; auto.
  - (* IsoConv *) intros G D a1 a2 A a1' a2' B g Hg IHg Hw1 IHw1 Hw2 IHw2 Heq1 Heq2. simpl in *.
    rewrite <- Heq1, <- Heq2 in *. apply E_IsoConv; auto.
    apply (IHg a_Star). inversion Hw1; subst. eapply AnnTyping_regularity; eauto.
  - (* Assn *) intros G D c a b A HC IHC Hb Hc A' Ha'.
    pose proof (AnnCtx_binds_co _ HC _ _ Hb) as HW. inversion HW; subst.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst.
    eapply E_Assn; eauto. apply (erase_binds _ _ _ Hb).
  - (* Refl *) intros G D a A Ha [IHa _] A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst. apply E_Refl; auto.
  - (* EraseEq *) intros G D a b g A B Ha [IHa _] Hb [IHb _] Heq Hg IHg A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst. rewrite <- Heq. apply E_Refl; auto.
  - (* Sym *) intros G D g a b B A g1 Hb [IHb _] Ha [IHa _] Hg1 IHg1 Hg IHg A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst.
    eapply E_EqConv. apply E_Sym. apply (IHg B Hb).
    rewrite dom_erase. apply (IHg1 a_Star). eapply AnnTyping_regularity; eauto.
  - (* Trans *) intros G D g1 g2 a b a1 A A1 g3 Hg1 IHg1 Hg2 IHg2 Ha [IHa _] Ha1 [IHa1 _] Hg3 IHg3 A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst.
    eapply E_Trans. apply (IHg1 A' Ha).
    eapply E_EqConv. apply (IHg2 A1 Ha1).
    rewrite dom_erase. apply E_Sym. apply (IHg3 a_Star). eapply AnnTyping_regularity; eauto.
  - (* Beta *) intros G D a1 a2 B0 B1 Ha1 [IHa1 _] Ha2 [IHa2 _] Heq Hbeta A' Ha'.
    assert (B0 = A') by (eapply AnnTyping_unique; eauto). subst.
    apply E_Beta; auto. rewrite Heq; auto.
  - (* PiCong *) intros L G D rho g1 g2 A1 B1 A2 B3 B2 Hg1 IHg1 Hg2 IHg2 Heq HT1 [IHT1 _] HT2 [IHT2 _] HT3 [IHT3 _] A' Ha'.
    inversion Ha'; subst. simpl in *.
    apply (E_PiCong (L \u L0)); auto.
    + apply (IHg1 a_Star); auto.
    + intros x Fr. pose proof (IHg2 x ltac:(fsetdec) a_Star (H4 x ltac:(fsetdec))) as IH.
      pose proof (f_equal erase_tm (Heq x ltac:(fsetdec))) as HE. erw. simpl in HE. rewrite HE. simpl in IH. exact IH.
    + exact (proj1 (Typing_Pi_inv _ _ _ IHT1 _ _ _ eq_refl)).
  - (* AbsCong *) intros L G D rho g1 g2 A1 b1 A2 b3 b2 B Hg1 IHg1 Hg2 IHg2 Heq HA1 [IHA1 _] HA2 [IHA2 _] Hr1 Hr3 HAbs [IHAbs _] A' Ha'.
    inversion Ha'; subst. simpl in *.
    apply (E_AbsCong (L \u L0)); auto.
    + intros x Fr. match goal with [ H : forall y, y `notin` L0 -> AnnTyping _ (open_tm_wrt_tm b1 _) _ |- _ ] =>
        pose proof (IHg2 x ltac:(fsetdec) _ (H x ltac:(fsetdec))) as IH end.
      pose proof (f_equal erase_tm (Heq x ltac:(fsetdec))) as HE. erw. simpl in HE. rewrite HE. simpl in IH. exact IH.
    + intros x Fr. pose proof (Hr1 x ltac:(fsetdec)) as HH. erw. exact HH.
    + intros x Fr. pose proof (Hr3 x ltac:(fsetdec)) as HH. erw. exact HH.
  - (* AppCong *) intros G D g1 rho g2 a1 a2 b1 b2 A B g3 Hg1 IHg1 Hg2 IHg2 HT1 [IHT1 IHT1'] HT2 [IHT2 _] Hg3 IHg3 A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst.
    inversion HT1; subst.
    destruct rho; simpl in *; erw.
    + eapply E_AppCong; [ match goal with [ H : AnnTyping G a1 _ |- _ ] => apply (IHg1 _ H) end | match goal with [ H : AnnTyping G a2 _ |- _ ] => apply (IHg2 _ H) end ].
    + eapply E_IAppCong; [ match goal with [ H : AnnTyping G a1 _ |- _ ] => apply (IHg1 _ H) end | match goal with [ H : AnnTyping G a2 _ |- _ ] => eapply (IHT1' _ _ _ eq_refl _ H) end ].
  - (* PiFst *) intros G D g A1 A2 rho B1 B2 Hg IHg A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg) as [[T HT] _].
    inversion HT; subst.
    assert (a_Star = A') by (eapply AnnTyping_unique; eauto). subst.
    eapply E_PiFst. apply (IHg a_Star HT).
  - (* PiSnd *) intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 Hg1 IHg1 Hg2 IHg2 Ha1 [IHa1 _] Ha2 [IHa2 _] A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg1) as [[T HT] _].
    inversion HT; subst.
    assert (HS : AnnTyping G (open_tm_wrt_tm B1 a1) a_Star).
    { pick fresh x for (L \u fv_tm_tm_tm B1).
      rewrite (open_subst_intro B1 a1 x); auto.
      replace a_Star with (tm_subst_tm_tm a1 x a_Star) by reflexivity.
      eapply AnnTyping_tm_subst; eauto. }
    assert (a_Star = A') by (eapply AnnTyping_unique; eauto). subst.
    erw. eapply E_PiSnd. apply (IHg1 a_Star HT). apply (IHg2 A1 Ha1).
  - (* CPiCong *) intros L G D g1 g3 phi1 B1 phi2 B3 B2 Hg1 IHg1 Hg3 IHg3 Heq HT1 [IHT1 _] HT3 [IHT3 _] HT2 [IHT2 _] A' Ha'.
    inversion Ha'; subst. simpl in *.
    apply (E_CPiCong (L \u L0)); auto.
    + intros c Fr. match goal with [ H : forall y, y `notin` L0 -> AnnTyping _ (open_tm_wrt_co B1 _) _ |- _ ] =>
        pose proof (IHg3 c ltac:(fsetdec) a_Star (H c ltac:(fsetdec))) as IH end.
      erw. pose proof (f_equal erase_tm (Heq c ltac:(fsetdec))) as HE. erw. rewrite HE. simpl in IH. exact IH.
    + exact (proj1 (Typing_CPi_inv _ _ _ IHT1 _ _ eq_refl)).
  - (* CAbsCong *) intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 Hg1 IHg1 Hg3 IHg3 Heq HT1 [IHT1 _] HT2 [IHT2 _] HT3 [IHT3 _] Hg4 IHg4 A' Ha'.
    assert (a_CPi phi1 B1 = A') by (eapply AnnTyping_unique; eauto). subst.
    inversion HT1; subst. simpl in *.
    apply (E_CAbsCong (L \u L0)); auto.
    + intros c Fr. match goal with [ H : forall y, y `notin` L0 -> AnnTyping _ (open_tm_wrt_co a1 _) _ |- _ ] =>
        pose proof (IHg3 c ltac:(fsetdec) _ (H c ltac:(fsetdec))) as IH end.
      erw. pose proof (f_equal erase_tm (Heq c ltac:(fsetdec))) as HE. erw. rewrite HE. exact IH.
    + pose proof (Typing_regularity _ _ _ IHT1) as HR. exact (proj1 (Typing_CPi_inv _ _ _ HR _ _ eq_refl)).
  - (* CAppCong *) intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 Hg1 IHg1 Hg2 IHg2 Hg3 IHg3 HT1 [IHT1 _] HT2 [IHT2 _] Hg4 IHg4 A' Ha'.
    assert (A = A') by (eapply AnnTyping_unique; eauto). subst.
    inversion HT1; subst. simpl in *. erw.
    rewrite <- (open_co_erase_eq B0 g_Triv).
    match goal with [ H : AnnDefEq G (dom G) g2 ?a ?b |- _ ] =>
      destruct (proj1 (proj2 (proj2 (proj2 ann_unique))) _ _ _ _ _ Hg2 _ _ _ H); subst end.
    eapply E_CAppCong.
    { match goal with [ H : AnnTyping G a1 (a_CPi _ _) |- _ ] => apply (IHg1 _ H) end. }
    rewrite dom_erase.
    match goal with [ H : AnnTyping G a1 (a_CPi (Eq _ _ ?A1) _) |- _ ] =>
      apply (IHg2 A1); pose proof (AnnTyping_regularity _ _ _ H) as HR end.
    inversion HR; subst.
    match goal with [ H : AnnPropWff _ (Eq _ _ _) |- _ ] => inversion H; subst; auto end.
  - (* CPiSnd *) intros G D g1 g2 g3 B1 B2 a a' A b b' B Hg1 IHg1 Hg2 IHg2 Hg3 IHg3 A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg1) as [[T1 HT1] [T2 HT2]].
    inversion HT1; subst. inversion HT2; subst.
    match goal with [ H : AnnPropWff G (Eq a a' A) |- _ ] => inversion H; subst end.
    match goal with [ H : AnnPropWff G (Eq b b' B) |- _ ] => inversion H; subst end.
    assert (HS : AnnTyping G (open_tm_wrt_co B1 g2) a_Star).
    { pick fresh c for (L \u fv_co_co_tm B1).
      rewrite (open_co_subst_intro B1 g2 c); auto.
      replace a_Star with (co_subst_co_tm g2 c a_Star) by reflexivity.
      eapply AnnTyping_co_subst; eauto. }
    assert (a_Star = A') by (eapply AnnTyping_unique; eauto). subst.
    erw. rewrite <- (open_co_erase_eq B1 g_Triv). rewrite <- (open_co_erase_eq B2 g_Triv).
    eapply E_CPiSnd. apply (IHg1 a_Star HT1).
    rewrite dom_erase. apply IHg2; auto.
    rewrite dom_erase. apply IHg3; auto.
  - (* Cast *) intros G D g1 g2 b b' a a' A B Hg1 IHg1 Hg2 IHg2 A' Ha'.
    destruct (AnnIso_regularity _ _ _ _ _ Hg2) as [HW1 HW2].
    inversion HW1; subst. inversion HW2; subst.
    assert (B = A') by (eapply AnnTyping_unique; eauto). subst.
    eapply E_Cast. apply IHg1; eauto. simpl in IHg2. eauto.
  - (* IsoSnd *) intros G D g A B a a' b b' Hg IHg A' Ha'.
    destruct (AnnIso_regularity _ _ _ _ _ Hg) as [HW1 HW2].
    inversion HW1; subst.
    assert (a_Star = A') by (eapply AnnTyping_unique; eauto; eapply AnnTyping_regularity; eauto). subst.
    simpl in IHg. eapply E_IsoSnd; eauto.
  - (* Empty *) simpl. apply E_Empty.
  - (* ConsTm *) intros G x A HC IHC HA [IHA _] Hx. rewrite erase_ctx_tm. apply E_ConsTm; auto. rewrite dom_erase; auto.
  - (* ConsCo *) intros G c phi HC IHC Hphi IHphi Hc. rewrite erase_ctx_co. apply E_ConsCo; auto. rewrite dom_erase; auto.
Qed.

Theorem erase_mutual :
  (forall G a A, AnnTyping G a A ->
          Typing (erase_context G) (erase_tm a) (erase_tm A)) /\
  (forall G phi, AnnPropWff G phi ->
          PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D
              (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b,
      AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G) /\
    forall c t, binds c t G -> binds c (erase_sort t) (erase_context G)).
Proof.
  destruct erase_mutual' as [HT [HP [HI [HE HC]]]].
  repeat split; intros.
  - apply HT; auto.
  - apply HP; auto.
  - eapply HI; eauto.
  - eapply HE; eauto.
  - apply HC; auto.
  - apply erase_binds; auto.
Qed.

(* ===== from AnnHelp.v ===== *)

Lemma EE_types : forall G D A B, AnnTyping G A a_Star -> AnnTyping G B a_Star -> erase_tm A = erase_tm B ->
  AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B.
Proof.
  intros. eapply An_EraseEq; eauto. apply An_Refl with (A := a_Star). apply An_Star. eapply AnnTyping_ctx; eauto.
Qed.

Lemma EE : forall G D a A b B, AnnTyping G a A -> AnnTyping G b B -> erase_tm a = erase_tm b -> erase_tm A = erase_tm B ->
  exists g, AnnDefEq G D g a b.
Proof.
  intros. eexists. eapply An_EraseEq; eauto. apply EE_types; eauto using AnnTyping_regularity.
Qed.

Lemma TRANS_h : forall G D g1 g2 a b c A B h, AnnDefEq G D g1 a b -> AnnDefEq G D g2 b c ->
  AnnTyping G a A -> AnnTyping G b B -> AnnDefEq G (dom G) h A B -> exists g, AnnDefEq G D g a c.
Proof. intros. eexists. eapply An_Trans; eauto. Qed.

Lemma TRANS : forall G D g1 g2 a b c A B, AnnDefEq G D g1 a b -> AnnDefEq G D g2 b c ->
  AnnTyping G a A -> AnnTyping G b B -> erase_tm A = erase_tm B -> exists g, AnnDefEq G D g a c.
Proof.
  intros. eapply TRANS_h; eauto. apply EE_types; eauto using AnnTyping_regularity.
Qed.

Lemma cvt : forall G a A B, AnnTyping G a A -> AnnTyping G B a_Star -> erase_tm A = erase_tm B ->
  exists a', erase_tm a' = erase_tm a /\ AnnTyping G a' B.
Proof.
  intros. exists (a_Conv a (g_Refl2 A B (g_Refl a_Star))). split; auto.
  eapply An_Conv; eauto. apply EE_types; eauto using AnnTyping_regularity.
Qed.

Lemma toStar : forall G A S, AnnTyping G A S -> erase_tm S = a_Star ->
  exists A', erase_tm A' = erase_tm A /\ AnnTyping G A' a_Star.
Proof.
  intros. eapply cvt; eauto. apply An_Star. eapply AnnTyping_ctx; eauto.
Qed.

Lemma CHAIN : forall G D g a b S a' A' b' B', AnnDefEq G D g a b -> AnnTyping G a S -> AnnTyping G b S ->
  AnnTyping G a' A' -> AnnTyping G b' B' -> erase_tm a' = erase_tm a -> erase_tm b' = erase_tm b ->
  erase_tm A' = erase_tm S -> erase_tm B' = erase_tm S -> exists g', AnnDefEq G D g' a' b'.
Proof.
  intros.
  destruct (EE G D a' A' a S) as [k1 Hk1]; auto.
  destruct (TRANS _ _ _ _ _ _ _ _ _ Hk1 H H2 H0) as [k2 Hk2]; auto.
  destruct (EE G D b S b' B') as [k3 Hk3]; auto.
  eapply TRANS; eauto.
Qed.

Lemma FIN2 : forall G D g a0 b0 A0 B0 h, AnnDefEq G D g a0 b0 -> AnnTyping G a0 A0 -> AnnTyping G b0 B0 ->
  AnnDefEq G (dom G) h A0 B0 ->
  exists g' b1, erase_tm b1 = erase_tm b0 /\ AnnDefEq G D g' a0 b1 /\ AnnTyping G b1 A0.
Proof.
  intros.
  assert (HA0 : AnnTyping G A0 a_Star) by eauto using AnnTyping_regularity.
  assert (HB0 : AnnTyping G B0 a_Star) by eauto using AnnTyping_regularity.
  assert (HS : AnnDefEq G (dom G) (g_Sym h) B0 A0).
  { eapply An_Sym with (B := a_Star) (A := a_Star); eauto.
    apply An_Refl with (A := a_Star). apply An_Star. eapply AnnTyping_ctx; eauto. }
  exists (g_Trans g (g_Refl2 b0 (a_Conv b0 (g_Sym h)) (g_Sym h))), (a_Conv b0 (g_Sym h)).
  split; auto. split.
  - eapply An_Trans; eauto. eapply An_EraseEq; eauto. eapply An_Conv; eauto.
  - eapply An_Conv; eauto.
Qed.

Lemma FIN : forall G D g a0 b0 A0 B0, AnnDefEq G D g a0 b0 -> AnnTyping G a0 A0 -> AnnTyping G b0 B0 ->
  erase_tm A0 = erase_tm B0 ->
  exists g' b1, erase_tm b1 = erase_tm b0 /\ AnnDefEq G D g' a0 b1 /\ AnnTyping G b1 A0.
Proof.
  intros. eapply FIN2; eauto. apply EE_types; eauto using AnnTyping_regularity.
Qed.

Lemma CONV2 : forall G D g a0 b0 T T' k, AnnDefEq G D g a0 b0 -> AnnTyping G a0 T -> AnnTyping G b0 T ->
  AnnDefEq G (dom G) k T T' -> AnnTyping G T' a_Star ->
  exists g' a1 b1, erase_tm a1 = erase_tm a0 /\ erase_tm b1 = erase_tm b0 /\ AnnDefEq G D g' a1 b1 /\ AnnTyping G a1 T' /\ AnnTyping G b1 T'.
Proof.
  intros.
  assert (HT : AnnTyping G T a_Star) by eauto using AnnTyping_regularity.
  assert (HS : AnnDefEq G (dom G) (g_Sym k) T' T).
  { eapply An_Sym with (B := a_Star) (A := a_Star); eauto.
    apply An_Refl with (A := a_Star). apply An_Star. eapply AnnTyping_ctx; eauto. }
  assert (Ha1 : AnnTyping G (a_Conv a0 k) T') by (eapply An_Conv; eauto).
  assert (Hb1 : AnnTyping G (a_Conv b0 k) T') by (eapply An_Conv; eauto).
  assert (HE1 : AnnDefEq G D (g_Refl2 (a_Conv a0 k) a0 (g_Sym k)) (a_Conv a0 k) a0) by (eapply An_EraseEq; eauto).
  assert (HE2 : AnnDefEq G D (g_Refl2 b0 (a_Conv b0 k) k) b0 (a_Conv b0 k)) by (eapply An_EraseEq; eauto).
  destruct (TRANS_h _ _ _ _ _ _ _ _ _ _ HE1 H Ha1 H0 HS) as [g1 Hg1].
  destruct (TRANS_h _ _ _ _ _ _ _ _ _ _ Hg1 HE2 Ha1 H1 HS) as [g2 Hg2].
  exists g2, (a_Conv a0 k), (a_Conv b0 k). repeat split; auto.
Qed.

Lemma strip_pi : forall T G S, AnnTyping G T S -> forall rho A B, erase_tm T = a_Pi rho A B ->
  exists A1 B1, AnnTyping G (a_Pi rho A1 B1) a_Star /\ erase_tm A1 = A /\ erase_tm B1 = B.
Proof.
  induction T; intros G S HT rho0 A0 B0 He; simpl in He; try discriminate.
  - destruct rho; discriminate.
  - inversion He; subst. inversion HT; subst. eauto.
  - inversion HT; subst. eauto.
Qed.

Lemma strip_cpi : forall T G S, AnnTyping G T S -> forall phi B, erase_tm T = a_CPi phi B ->
  exists phi1 B1, AnnTyping G (a_CPi phi1 B1) a_Star /\ erase_constraint phi1 = phi /\ erase_tm B1 = B.
Proof.
  induction T; intros G S HT phi0 B0 He; simpl in He; try discriminate.
  - destruct rho; discriminate.
  - inversion HT; subst. eauto.
  - inversion He; subst. inversion HT; subst. eauto.
Qed.

Lemma close_erase_tm : forall T0 B x, erase_tm T0 = open_tm_wrt_tm B (a_Var_f x) -> x `notin` fv_tm_tm_tm B ->
  erase_tm (close_tm_wrt_tm x T0) = B.
Proof.
  intros. unfold close_tm_wrt_tm. rewrite (proj1 erase_close_tm). rewrite H. unf.
  apply (proj1 close_open_tm); auto.
Qed.

Lemma close_erase_co : forall T0 B c, erase_tm T0 = open_tm_wrt_co B (g_Var_f c) -> c `notin` fv_co_co_tm B ->
  erase_tm (close_tm_wrt_co c T0) = B.
Proof.
  intros. unfold close_tm_wrt_co. rewrite (proj1 erase_close_co).
  rewrite <- (proj1 close_open_co B 0 c); auto. unf. rewrite <- H. rewrite (proj1 close_co_erase). auto.
Qed.

Lemma erase_co_body : forall T0 B c, erase_tm T0 = open_tm_wrt_co B (g_Var_f c) -> c `notin` fv_co_co_tm B ->
  erase_tm T0 = B.
Proof.
  intros. rewrite <- (close_erase_co T0 B c); auto. unfold close_tm_wrt_co. rewrite (proj1 erase_close_co). auto.
Qed.

Lemma open_close_var : forall T x, open_tm_wrt_tm (close_tm_wrt_tm x T) (a_Var_f x) = T.
Proof. intros. unfold close_tm_wrt_tm. unf. apply (proj1 open_close_tm). Qed.
Lemma open_close_cvar : forall T c, open_tm_wrt_co (close_tm_wrt_co c T) (g_Var_f c) = T.
Proof. intros. unfold close_tm_wrt_co. unf. apply (proj1 open_close_co). Qed.
Lemma open_close_var_co : forall g x, open_co_wrt_tm (close_co_wrt_tm x g) (a_Var_f x) = g.
Proof. intros. unfold close_co_wrt_tm. unf. apply (proj1 (proj2 (proj2 open_close_tm))). Qed.
Lemma open_close_cvar_co : forall g c, open_co_wrt_co (close_co_wrt_co c g) (g_Var_f c) = g.
Proof. intros. unfold close_co_wrt_co. unf. apply (proj1 (proj2 (proj2 open_close_co))). Qed.

Lemma fv_close_var : forall T x, x `notin` fv_tm_tm_tm (close_tm_wrt_tm x T).
Proof. intros. pose proof (proj1 fv_close_tm T 0 x). unfold close_tm_wrt_tm. fsetdec. Qed.
Lemma fv_close_cvar : forall T c, c `notin` fv_co_co_tm (close_tm_wrt_co c T).
Proof. intros. pose proof (proj1 fv_close_co T 0 c). unfold close_tm_wrt_co. fsetdec. Qed.
Lemma fv_close_var_co : forall g x, x `notin` fv_tm_tm_co (close_co_wrt_tm x g).
Proof. intros. pose proof (proj1 (proj2 (proj2 fv_close_tm)) g 0 x). unfold close_co_wrt_tm. fsetdec. Qed.
Lemma fv_close_cvar_co : forall g c, c `notin` fv_co_co_co (close_co_wrt_co c g).
Proof. intros. pose proof (proj1 (proj2 (proj2 fv_close_co)) g 0 c). unfold close_co_wrt_co. fsetdec. Qed.

(* ===== from AnnHelp2.v ===== *)

Lemma conv_body : forall G D g1 A1 A2 B T L y,
  AnnDefEq G D g1 A1 A2 -> AnnTyping G A1 a_Star -> AnnTyping G A2 a_Star ->
  (forall x, x `notin` L -> AnnTyping (x ~ Tm A1 ++ G) (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm T (a_Var_f x))) ->
  y `notin` dom G ->
  AnnTyping (y ~ Tm A2 ++ G) (open_tm_wrt_tm B (a_Conv (a_Var_f y) (g_Sym g1))) (open_tm_wrt_tm T (a_Conv (a_Var_f y) (g_Sym g1))).
Proof.
  intros.
  pick fresh x1 for (L \u dom G \u fv_tm_tm_tm B \u fv_tm_tm_tm T \u {{y}}).
  assert (HC0 : AnnCtx G) by eauto using AnnTyping_ctx.
  assert (HC1 : AnnCtx (y ~ Tm A2 ++ G)) by (constructor; auto).
  assert (HC2 : AnnCtx (x1 ~ Tm A1 ++ y ~ Tm A2 ++ G)).
  { constructor; auto; try (apply AnnTyping_weaken; auto); simpl; fsetdec. }
  pose proof (proj1 ann_weaken _ _ _ (H2 x1 ltac:(fsetdec)) (y ~ Tm A2) (x1 ~ Tm A1) G eq_refl HC2) as HW.
  assert (HV : AnnTyping (y ~ Tm A2 ++ G) (a_Conv (a_Var_f y) (g_Sym g1)) A1).
  { eapply An_Conv.
    - constructor; auto.
    - eapply An_Sym with (B := a_Star) (A := a_Star).
      + apply AnnTyping_weaken; auto.
      + apply AnnTyping_weaken; auto.
      + apply An_Refl with (A := a_Star). constructor; auto.
      + apply AnnDefEq_weaken; auto. eapply AnnDefEq_avail; eauto. intros; simpl; fsetdec.
    - apply AnnTyping_weaken; auto. }
  pose proof (AnnTyping_tm_subst _ _ _ _ _ _ HW HV) as HS.
  rewrite <- !open_subst_intro in HS; auto; fsetdec.
Qed.

Lemma conv_body_co : forall G D g1 a b A a' b' A' B T L d,
  AnnIso G D g1 (Eq a b A) (Eq a' b' A') -> AnnPropWff G (Eq a b A) -> AnnPropWff G (Eq a' b' A') ->
  (forall c, c `notin` L -> AnnTyping (c ~ Co (Eq a b A) ++ G) (open_tm_wrt_co B (g_Var_f c)) (open_tm_wrt_co T (g_Var_f c))) ->
  d `notin` dom G ->
  AnnTyping (d ~ Co (Eq a' b' A') ++ G) (open_tm_wrt_co B (g_Cast (g_Var_f d) (g_Sym g1))) (open_tm_wrt_co T (g_Cast (g_Var_f d) (g_Sym g1))).
Proof.
  intros.
  pick fresh c1 for (L \u dom G \u fv_co_co_tm B \u fv_co_co_tm T \u {{d}}).
  assert (HC0 : AnnCtx G) by eauto using AnnPropWff_ctx.
  assert (HC1 : AnnCtx (d ~ Co (Eq a' b' A') ++ G)) by (constructor; auto).
  assert (HC2 : AnnCtx (c1 ~ Co (Eq a b A) ++ d ~ Co (Eq a' b' A') ++ G)).
  { constructor; auto; try (apply AnnPropWff_weaken; auto); simpl; fsetdec. }
  pose proof (proj1 ann_weaken _ _ _ (H2 c1 ltac:(fsetdec)) (d ~ Co (Eq a' b' A')) (c1 ~ Co (Eq a b A)) G eq_refl HC2) as HW.
  assert (HV : AnnDefEq (d ~ Co (Eq a' b' A') ++ G) (dom (d ~ Co (Eq a' b' A') ++ G)) (g_Cast (g_Var_f d) (g_Sym g1)) a b).
  { eapply An_Cast.
    - eapply An_Assn; eauto. simpl; fsetdec.
    - apply An_IsoSym. eapply AnnIso_avail. apply AnnIso_weaken; eauto. intros; auto. }
  pose proof (AnnTyping_co_subst _ _ _ _ _ _ _ _ HW HV) as HS.
  rewrite <- !open_co_subst_intro in HS; auto; fsetdec.
Qed.

Lemma open_close_conv : forall B2 g1 y0 y, y0 `notin` fv_tm_tm_tm B2 -> y0 `notin` fv_tm_tm_co g1 ->
  open_tm_wrt_tm (close_tm_wrt_tm y0 (open_tm_wrt_tm B2 (a_Conv (a_Var_f y0) (g_Sym g1)))) (a_Var_f y) =
  open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)).
Proof.
  intros.
  rewrite (open_subst_intro _ _ y0); [| apply fv_close_var].
  rewrite open_close_var. unf. rewrite R1; simpl; auto.
  rewrite (proj1 tm_subst_fresh); auto. rewrite (proj1 (proj2 (proj2 tm_subst_fresh))); auto.
  match goal with |- context [if ?e then _ else _] => destruct e; try congruence end.
Qed.

Lemma open_close_cast : forall B2 g1 d0 d, d0 `notin` fv_co_co_tm B2 -> d0 `notin` fv_co_co_co g1 ->
  open_tm_wrt_co (close_tm_wrt_co d0 (open_tm_wrt_co B2 (g_Cast (g_Var_f d0) (g_Sym g1)))) (g_Var_f d) =
  open_tm_wrt_co B2 (g_Cast (g_Var_f d) (g_Sym g1)).
Proof.
  intros.
  rewrite (open_co_subst_intro _ _ d0); [| apply fv_close_cvar].
  rewrite open_close_cvar. unf. rewrite S3; simpl; auto.
  rewrite (proj1 co_subst_fresh); auto. rewrite (proj1 (proj2 (proj2 co_subst_fresh))); auto.
  match goal with |- context [if ?e then _ else _] => destruct e; try congruence end.
Qed.

Lemma erase_close_conv : forall B2 g1 y0, y0 `notin` fv_tm_tm_tm B2 ->
  erase_tm (close_tm_wrt_tm y0 (open_tm_wrt_tm B2 (a_Conv (a_Var_f y0) (g_Sym g1)))) = erase_tm B2.
Proof.
  intros. unfold close_tm_wrt_tm. rewrite (proj1 erase_close_tm). unf. rewrite (proj1 erase_open_tm). simpl.
  apply (proj1 close_open_tm). pose proof (proj1 fv_erase B2). fsetdec.
Qed.

Lemma erase_close_cast : forall B2 g1 d0,
  erase_tm (close_tm_wrt_co d0 (open_tm_wrt_co B2 (g_Cast (g_Var_f d0) (g_Sym g1)))) = erase_tm B2.
Proof.
  intros. unfold close_tm_wrt_co. rewrite (proj1 erase_close_co). unf. rewrite (proj1 erase_open_co). auto.
Qed.

Lemma erase_ctx_binds_inv : forall G0 x s, binds x s (erase_context G0) -> exists s0, binds x s0 G0 /\ erase_sort s0 = s.
Proof.
  induction G0 as [|[y s1] G0]; intros; simpl in *.
  - inversion H.
  - destruct H as [H|H].
    + inversion H; subst. exists s1; auto.
    + destruct (IHG0 _ _ H) as [s0 [H1 H2]]. exists s0; auto.
Qed.

Lemma FixTy_typing : AnnTyping nil FixTy a_Star.
Proof.
  unfold FixTy. apply (An_Pi empty); [| apply An_Star; constructor].
  intros x Fr.
  change (open_tm_wrt_tm (a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (a_Var_f x))
    with (a_Pi Rel (a_Pi Rel (a_Var_f x) (a_Var_f x)) (a_Var_f x)).
  assert (HC : AnnCtx (x ~ Tm a_Star ++ nil)).
  { apply An_ConsTm; [constructor | apply An_Star; constructor | simpl; fsetdec]. }
  assert (HX : AnnTyping (x ~ Tm a_Star ++ nil) (a_Var_f x) a_Star).
  { apply An_Var; auto; simpl; auto. }
  assert (HP : AnnTyping (x ~ Tm a_Star ++ nil) (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star).
  { apply (An_Pi {{x}}); auto. intros z Fz.
    change (open_tm_wrt_tm (a_Var_f x) (a_Var_f z)) with (a_Var_f x).
    apply An_Var; [ apply An_ConsTm; [auto | auto | simpl; fsetdec] | simpl; auto ]. }
  apply (An_Pi {{x}}); auto. intros z Fz.
  change (open_tm_wrt_tm (a_Var_f x) (a_Var_f z)) with (a_Var_f x).
  apply An_Var; [ apply An_ConsTm; [auto | auto | simpl; fsetdec] | simpl; auto ].
Qed.

(* ===== from AnnHelp3.v ===== *)

Lemma close_body : forall x A G b T, AnnTyping (x ~ Tm A ++ G) b T -> forall y, y `notin` dom G ->
  AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm (close_tm_wrt_tm x b) (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x T) (a_Var_f y)).
Proof.
  intros. eapply AnnTyping_rename_tm with (x := x); auto; try apply fv_close_var.
  rewrite !open_close_var; auto.
Qed.

Lemma close_body_star : forall x A G b, AnnTyping (x ~ Tm A ++ G) b a_Star -> forall y, y `notin` dom G ->
  AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm (close_tm_wrt_tm x b) (a_Var_f y)) a_Star.
Proof. intros. apply (close_body x A G b a_Star H y H0). Qed.

Lemma close_body_defeq : forall x A G D g b1 b2, AnnDefEq (x ~ Tm A ++ G) D g b1 b2 -> forall y, y `notin` dom G ->
  AnnDefEq (y ~ Tm A ++ G) D (open_co_wrt_tm (close_co_wrt_tm x g) (a_Var_f y))
    (open_tm_wrt_tm (close_tm_wrt_tm x b1) (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x b2) (a_Var_f y)).
Proof.
  intros. eapply AnnDefEq_rename_tm with (x := x); auto; try apply fv_close_var; try apply fv_close_var_co.
  rewrite !open_close_var, open_close_var_co; auto.
Qed.

Lemma close_body_co : forall c phi G b T, AnnTyping (c ~ Co phi ++ G) b T -> forall d, d `notin` dom G ->
  AnnTyping (d ~ Co phi ++ G) (open_tm_wrt_co (close_tm_wrt_co c b) (g_Var_f d)) (open_tm_wrt_co (close_tm_wrt_co c T) (g_Var_f d)).
Proof.
  intros. eapply AnnTyping_rename_co with (c := c); auto; try apply fv_close_cvar.
  rewrite !open_close_cvar; auto.
Qed.

Lemma close_body_co_star : forall c phi G b, AnnTyping (c ~ Co phi ++ G) b a_Star -> forall d, d `notin` dom G ->
  AnnTyping (d ~ Co phi ++ G) (open_tm_wrt_co (close_tm_wrt_co c b) (g_Var_f d)) a_Star.
Proof. intros. apply (close_body_co c phi G b a_Star H d H0). Qed.

Lemma close_body_defeq_co : forall c phi G D g b1 b2, AnnDefEq (c ~ Co phi ++ G) D g b1 b2 -> c `notin` D ->
  forall d, d `notin` dom G ->
  AnnDefEq (d ~ Co phi ++ G) D (open_co_wrt_co (close_co_wrt_co c g) (g_Var_f d))
    (open_tm_wrt_co (close_tm_wrt_co c b1) (g_Var_f d)) (open_tm_wrt_co (close_tm_wrt_co c b2) (g_Var_f d)).
Proof.
  intros. eapply AnnDefEq_rename_co with (c := c); auto; try apply fv_close_cvar; try apply fv_close_cvar_co.
  rewrite !open_close_cvar, open_close_cvar_co; auto.
Qed.

(* ===== from Main2.v ===== *)

Lemma erase_ctx_eq_tm : forall x A1 A G0 G, erase_tm A1 = A -> erase_context G0 = G ->
  erase_context (x ~ Tm A1 ++ G0) = x ~ Tm A ++ G.
Proof. intros. subst. reflexivity. Qed.
Lemma erase_ctx_eq_co : forall c p1 p G0 G, erase_constraint p1 = p -> erase_context G0 = G ->
  erase_context (c ~ Co p1 ++ G0) = c ~ Co p ++ G.
Proof. intros. subst. reflexivity. Qed.

Lemma ctx_ext_tm : forall G x A, AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G -> AnnCtx (x ~ Tm A ++ G).
Proof. intros. constructor; auto. Qed.
Lemma ctx_ext_co : forall G c p, AnnCtx G -> AnnPropWff G p -> c `notin` dom G -> AnnCtx (c ~ Co p ++ G).
Proof. intros. constructor; auto. Qed.

Lemma star_reg : forall G a A, AnnTyping G a A -> AnnTyping G a_Star a_Star.
Proof. intros. apply An_Star. eapply AnnTyping_ctx; eauto. Qed.

Ltac reg := repeat match goal with
  | [ H : AnnTyping ?G ?a ?A |- _ ] =>
      lazymatch goal with [ _ : AnnTyping G A a_Star |- _ ] => fail | _ =>
        tryif constr_eq A a_Star then fail else pose proof (AnnTyping_regularity _ _ _ H) end
  end.

Lemma pi_open_star : forall G rho A B a, AnnTyping G (a_Pi rho A B) a_Star -> AnnTyping G a A -> AnnTyping G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros. inversion H; subst.
  pick fresh x for (L \u fv_tm_tm_tm B).
  rewrite (open_subst_intro B a x); auto.
  replace a_Star with (tm_subst_tm_tm a x a_Star) by reflexivity.
  eapply AnnTyping_tm_subst; eauto.
Qed.

Lemma cpi_open_star : forall G a b A B g, AnnTyping G (a_CPi (Eq a b A) B) a_Star -> AnnDefEq G (dom G) g a b ->
  AnnTyping G (open_tm_wrt_co B g) a_Star.
Proof.
  intros. inversion H; subst.
  pick fresh c for (L \u fv_co_co_tm B).
  rewrite (open_co_subst_intro B g c); auto.
  replace a_Star with (co_subst_co_tm g c a_Star) by reflexivity.
  eapply AnnTyping_co_subst; eauto.
Qed.

Theorem annotation_mutual :
  (forall G a A, Typing G a A ->
     forall G0, erase_context G0 = G -> AnnCtx G0 ->
     exists a0 A0,
         (erase_tm a0) = a /\
         (erase_tm A0) = A /\
         AnnTyping G0 a0 A0) /\
  (forall G phi, PropWff G phi ->
     forall G0, erase_context G0 = G -> AnnCtx G0 ->
     exists phi0,
          erase_constraint phi0 = phi /\
          AnnPropWff G0 phi0) /\
  (forall G D p1 p2, Iso G D p1 p2 ->
     forall G0, erase_context G0 = G -> AnnCtx G0 ->
     exists g0 p1' p2',
       (erase_constraint p1') = p1 /\
       (erase_constraint p2') = p2 /\
       AnnIso G0 D g0 p1' p2') /\
  (forall G D a b A, DefEq G D a b A ->
     forall G0, erase_context G0 = G -> AnnCtx G0 ->
     exists g a0 b0 A0,
       (erase_tm a0) = a /\
       (erase_tm b0) = b /\
       (erase_tm A0) = A /\
       AnnDefEq G0 D g a0 b0 /\ AnnTyping G0 a0 A0 /\ AnnTyping G0 b0 A0) /\
  (forall G, Ctx G -> True).
Proof.
  apply imp_mutind.
  - (* Star *) intros G HC _ G0 HE HC0. exists a_Star, a_Star. repeat split; auto. apply An_Star; auto.
  - (* Var *) intros G x A HC _ Hb G0 HE HC0. subst G.
    destruct (erase_ctx_binds_inv _ _ _ Hb) as [s0 [Hb0 Hs]].
    destruct s0; simpl in Hs; inversion Hs; subst.
    exists (a_Var_f x), A0. repeat split; auto. apply An_Var; auto.
  - (* Pi *) intros L G rho A B HB IHB HA IHA G0 HE HC0. subst G.
    destruct (IHA G0 eq_refl HC0) as [A0 [S0 [HeA [HeS HA0]]]].
    destruct (toStar _ _ _ HA0 HeS) as [A1 [HeA1 HA1]].
    pick fresh x for (L \u dom G0 \u fv_tm_tm_tm B).
    destruct (IHB x ltac:(fsetdec) (x ~ Tm A1 ++ G0)) as [B0 [S1 [HeB [HeS1 HB0]]]].
    { apply erase_ctx_eq_tm; auto. congruence. }
    { apply ctx_ext_tm; auto. }
    destruct (toStar _ _ _ HB0 HeS1) as [B1 [HeB1 HB1]].
    exists (a_Pi rho A1 (close_tm_wrt_tm x B1)), a_Star. split; [|split; auto].
    + simpl. f_equal. congruence. apply close_erase_tm; auto. congruence.
    + apply (An_Pi (dom G0)); auto. intros y Fy. apply close_body_star; auto.
  - (* Abs *) intros L G rho a A B Hb IHb HA IHA Hrho G0 HE HC0. subst G.
    destruct (IHA G0 eq_refl HC0) as [A0 [S0 [HeA [HeS HA0]]]].
    destruct (toStar _ _ _ HA0 HeS) as [A1 [HeA1 HA1]].
    pick fresh x for (L \u dom G0 \u fv_tm_tm_tm B \u fv_tm_tm_tm a).
    destruct (IHb x ltac:(fsetdec) (x ~ Tm A1 ++ G0)) as [b0 [T0 [Heb [HeT Hb0]]]].
    { apply erase_ctx_eq_tm; auto. congruence. }
    { apply ctx_ext_tm; auto. }
    exists (a_Abs rho A1 (close_tm_wrt_tm x b0)), (a_Pi rho A1 (close_tm_wrt_tm x T0)).
    split; [|split].
    + simpl. f_equal. apply close_erase_tm; auto.
    + simpl. f_equal. congruence. apply close_erase_tm; auto.
    + apply (An_Abs (L \u dom G0)); auto.
      * intros y Fy. apply close_body; auto.
      * intros y Fy. rewrite erase_open_eq. rewrite (close_erase_tm b0 a x); auto; simpl; apply Hrho; auto.
  - (* App *) intros G b a B A Hb IHb Ha IHa G0 HE HC0. subst G.
    destruct (IHb G0 eq_refl HC0) as [b0 [T0 [Heb [HeT Hb0]]]].
    pose proof (AnnTyping_regularity _ _ _ Hb0) as HT0.
    destruct (strip_pi _ _ _ HT0 _ _ _ HeT) as [A1 [B1 [HP [HeA1 HeB1]]]].
    destruct (cvt _ _ _ _ Hb0 HP) as [b1 [Heb1 Hb1]]. { simpl. congruence. }
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    assert (HA1s : AnnTyping G0 A1 a_Star) by (inversion HP; auto).
    destruct (cvt _ _ _ _ Ha0 HA1s) as [a1 [Hea1 Ha1]]. { congruence. }
    exists (a_App b1 Rel a1), (open_tm_wrt_tm B1 a1). split; [|split].
    + simpl. congruence.
    + rewrite erase_open_eq. congruence.
    + eapply An_App; eauto.
  - (* IApp *) intros G b B a A Hb IHb Ha IHa G0 HE HC0. subst G.
    destruct (IHb G0 eq_refl HC0) as [b0 [T0 [Heb [HeT Hb0]]]].
    pose proof (AnnTyping_regularity _ _ _ Hb0) as HT0.
    destruct (strip_pi _ _ _ HT0 _ _ _ HeT) as [A1 [B1 [HP [HeA1 HeB1]]]].
    destruct (cvt _ _ _ _ Hb0 HP) as [b1 [Heb1 Hb1]]. { simpl. congruence. }
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    assert (HA1s : AnnTyping G0 A1 a_Star) by (inversion HP; auto).
    destruct (cvt _ _ _ _ Ha0 HA1s) as [a1 [Hea1 Ha1]]. { congruence. }
    exists (a_App b1 Irrel a1), (open_tm_wrt_tm B1 a1). split; [|split].
    + simpl. congruence.
    + rewrite erase_open_eq. congruence.
    + eapply An_App; eauto.
  - (* Conv *) intros G a B A Ha IHa Hd IHd HB IHB G0 HE HC0. subst G.
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    destruct (IHd G0 eq_refl HC0) as [g [A' [B' [S [HeA' [HeB' [HeS [Hg [HA' HB']]]]]]]]].
    destruct (IHB G0 eq_refl HC0) as [B0 [S0 [HeB [HeS0 HB0]]]].
    destruct (toStar _ _ _ HB0 HeS0) as [B1 [HeB1 HB1]].
    rewrite dom_erase in Hg.
    destruct (CHAIN _ _ _ _ _ _ A0 a_Star B1 a_Star Hg HA' HB') as [gg Hgg]; auto.
    { eapply AnnTyping_regularity; eauto. }
    all: try congruence.
    exists (a_Conv a0 gg), B1. repeat split; auto; try congruence.
    eapply An_Conv; eauto.
  - (* CPi *) intros L G phi B HB IHB Hphi IHphi G0 HE HC0. subst G.
    destruct (IHphi G0 eq_refl HC0) as [phi0 [Hephi Hphi0]].
    pick fresh c for (L \u dom G0 \u fv_co_co_tm B).
    destruct (IHB c ltac:(fsetdec) (c ~ Co phi0 ++ G0)) as [B0 [S1 [HeB [HeS1 HB0]]]].
    { apply erase_ctx_eq_co; auto. }
    { apply ctx_ext_co; auto. }
    destruct (toStar _ _ _ HB0 HeS1) as [B1 [HeB1 HB1]].
    exists (a_CPi phi0 (close_tm_wrt_co c B1)), a_Star. split; [|split; auto].
    + simpl. f_equal. auto. apply close_erase_co; auto. congruence.
    + apply (An_CPi (dom G0)); auto. intros d Fd. apply close_body_co_star; auto.
  - (* CAbs *) intros L G a phi B Ha IHa Hphi IHphi G0 HE HC0. subst G.
    destruct (IHphi G0 eq_refl HC0) as [phi0 [Hephi Hphi0]].
    pick fresh c for (L \u dom G0 \u fv_co_co_tm B \u fv_co_co_tm a).
    destruct (IHa c ltac:(fsetdec) (c ~ Co phi0 ++ G0)) as [a0 [T0 [Hea [HeT Ha0]]]].
    { apply erase_ctx_eq_co; auto. }
    { apply ctx_ext_co; auto. }
    exists (a_CAbs phi0 (close_tm_wrt_co c a0)), (a_CPi phi0 (close_tm_wrt_co c T0)).
    split; [|split].
    + simpl. f_equal. apply close_erase_co; auto.
    + simpl. f_equal. auto. apply close_erase_co; auto.
    + apply (An_CAbs (dom G0)); auto. intros d Fd. apply close_body_co; auto.
  - (* CApp *) intros G a1 B1 a b A Ha1 IHa1 Hd IHd G0 HE HC0. subst G.
    destruct (IHa1 G0 eq_refl HC0) as [a10 [T0 [Hea1 [HeT Ha10]]]].
    pose proof (AnnTyping_regularity _ _ _ Ha10) as HT0.
    destruct (strip_cpi _ _ _ HT0 _ _ HeT) as [phi1 [B1' [HC [Hephi HeB1]]]].
    destruct (cvt _ _ _ _ Ha10 HC) as [a11 [Hea11 Ha11]]. { simpl. congruence. }
    destruct phi1 as [x y X]. simpl in Hephi. inversion Hephi; subst.
    inversion HC; subst.
    match goal with [ H : AnnPropWff G0 (Eq x y X) |- _ ] => inversion H; subst end.
    destruct (IHd G0 eq_refl HC0) as [g [a'' [b'' [A'' [Hea'' [Heb'' [HeA'' [Hg [Ha'' Hb'']]]]]]]]].
    rewrite dom_erase in Hg.
    destruct (CHAIN _ _ _ _ _ _ x X y B Hg Ha'' Hb'') as [h Hh]; auto; try congruence.
    exists (a_CApp a11 h), (open_tm_wrt_co B1' h). split; [|split].
    + simpl. congruence.
    + rewrite erase_open_co_eq. rewrite open_co_erase_eq. auto.
    + eapply An_CApp; eauto.
  - (* Fam *) intros G F A a HC _ Hb HA IHA G0 HE HC0.
    apply toplevel_inv in Hb. destruct Hb as [? [? ?]]; subst.
    exists (a_Fam Fix), FixTy. repeat split; auto.
    apply An_Fam with (a := FixDef); auto. unfold an_toplevel; simpl; auto. apply FixTy_typing.
  - (* Wff *) intros G a b A Ha IHa Hb IHb HA IHA G0 HE HC0. subst G.
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    destruct (IHb G0 eq_refl HC0) as [b0 [B0 [Heb [HeB Hb0]]]].
    exists (Eq a0 b0 A0). split. simpl. congruence. eapply An_Wff; eauto. congruence.
  - (* PropCong *) intros G D A1 B1 A A2 B2 H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g1 [A1' [A2' [T1 [He1 [He2 [HeT1 [Hg1 [HA1 HA2]]]]]]]]].
    destruct (IH2 G0 eq_refl HC0) as [g2 [B1' [B2' [T2 [He3 [He4 [HeT2 [Hg2 [HB1 HB2]]]]]]]]].
    exists (g_EqCong g1 T1 g2), (Eq A1' B1' T1), (Eq A2' B2' T1). split; [|split].
    + simpl. congruence.
    + simpl. congruence.
    + eapply An_PropCong; eauto; eapply An_Wff; eauto; congruence.
  - (* IsoConv *) intros G D A1 A2 A B Hd IHd Hw1 IHw1 Hw2 IHw2 G0 HE HC0. subst G.
    destruct (IHd G0 eq_refl HC0) as [g [A' [B' [S [HeA' [HeB' [HeS [Hg [HA' HB']]]]]]]]].
    destruct (IHw1 G0 eq_refl HC0) as [[x1 x2 X1] [He1 Hw1']].
    destruct (IHw2 G0 eq_refl HC0) as [[y1 y2 Y1] [He2 Hw2']].
    simpl in He1, He2. inversion He1 as [[Ex1 Ex2 EX1]]. inversion He2 as [[Ey1 Ey2 EY1]].
    assert (Hx1 : exists T, AnnTyping G0 x1 T /\ T = X1) by (inversion Hw1'; eauto).
    destruct Hx1 as [T1 [HT1 ET1]]. subst T1.
    assert (Hy1 : exists T, AnnTyping G0 y1 T /\ T = Y1) by (inversion Hw2'; eauto).
    destruct Hy1 as [T2 [HT2 ET2]]. subst T2.
    assert (HX1 : AnnTyping G0 X1 a_Star) by (eapply AnnTyping_regularity; eauto).
    assert (HY1 : AnnTyping G0 Y1 a_Star) by (eapply AnnTyping_regularity; eauto).
    assert (Hc : exists gg, AnnDefEq G0 D gg X1 Y1).
    { eapply (CHAIN _ _ _ _ _ _ X1 a_Star Y1 a_Star Hg HA' HB' HX1 HY1); simpl; congruence. }
    destruct Hc as [gg Hgg].
    exists (g_IsoConv (Eq x1 x2 X1) (Eq y1 y2 Y1) gg), (Eq x1 x2 X1), (Eq y1 y2 Y1).
    split; [|split].
    + simpl. congruence.
    + simpl. congruence.
    + eapply An_IsoConv; eauto; congruence.
  - (* CPiFst *) intros G D phi1 phi2 B1 B2 Hd IHd G0 HE HC0. subst G.
    destruct (IHd G0 eq_refl HC0) as [g [T1 [T2 [S [HeT1 [HeT2 [HeS [Hg [HT1 HT2]]]]]]]]].
    destruct (strip_cpi _ _ _ HT1 _ _ HeT1) as [phi1' [B1' [HC1 [Hephi1 HeB1]]]].
    destruct (strip_cpi _ _ _ HT2 _ _ HeT2) as [phi2' [B2' [HC2 [Hephi2 HeB2]]]].
    destruct (CHAIN _ _ _ _ _ _ _ a_Star _ a_Star Hg HT1 HT2 HC1 HC2) as [gg Hgg]; try (simpl; congruence).
    exists (g_CPiFst gg), phi1', phi2'. repeat split; auto. eapply An_CPiFst; eauto.
  - (* Assn *) intros G D a b A c HC _ Hb Hc G0 HE HC0. subst G.
    destruct (erase_ctx_binds_inv _ _ _ Hb) as [s0 [Hb0 Hs]].
    destruct s0 as [|phi0]; simpl in Hs; inversion Hs as [Hs']. destruct phi0 as [a' b' A'].
    simpl in Hs'. inversion Hs' as [[Ea Eb EA]].
    pose proof (AnnCtx_binds_co _ HC0 _ _ Hb0) as HW.
    inversion HW as [? ? ? ? Bx Hax Hbx HABx]; subst.
    assert (Hg : AnnDefEq G0 D (g_Var_f c) a' b') by (eapply An_Assn; eauto).
    destruct (FIN _ _ _ _ _ _ _ Hg Hax Hbx HABx) as [g' [b1 [Heb1 [Hg' Hb1]]]].
    exists g', a', b1, A'. repeat split; auto; try congruence.
  - (* Refl *) intros G D a A Ha IHa G0 HE HC0. subst G.
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    exists (g_Refl a0), a0, a0, A0. repeat split; auto. eapply An_Refl; eauto.
  - (* Sym *) intros G D a b A Hd IHd G0 HE HC0. subst G.
    destruct (IHd G0 eq_refl HC0) as [g [y [x [T [Hey [Hex [HeT [Hg [Hy Hx]]]]]]]]].
    exists (g_Sym g), x, y, T. repeat split; auto.
    eapply An_Sym with (B := T) (A := T); eauto.
    apply An_Refl with (A := a_Star). eapply AnnTyping_regularity; eauto.
  - (* Trans *) intros G D a b A a1 H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g1 [x [y [T1 [Hex [Hey [HeT1 [Hg1 [Hx Hy]]]]]]]]].
    destruct (IH2 G0 eq_refl HC0) as [g2 [y' [z [T2 [Hey' [Hez [HeT2 [Hg2 [Hy' Hz]]]]]]]]].
    destruct (EE G0 D y T1 y' T2) as [k Hk]; auto; try congruence.
    destruct (TRANS _ _ _ _ _ _ _ _ _ Hg1 Hk Hx Hy eq_refl) as [k1 Hk1].
    destruct (TRANS _ _ _ _ _ _ _ _ _ Hk1 Hg2 Hx Hy') as [k2 Hk2]. { congruence. }
    destruct (FIN _ _ _ _ _ _ _ Hk2 Hx Hz) as [g' [z' [Hez' [Hg' Hz']]]]. { congruence. }
    exists g', x, z', T1. repeat split; auto; try congruence.
  - (* Beta *) intros G D a1 a2 B Ha1 IH1 Ha2 IH2 Hb G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [x [X [Hex [HeX Hx]]]].
    destruct (IH2 G0 eq_refl HC0) as [y [Y [Hey [HeY Hy]]]].
    assert (Hg : AnnDefEq G0 D (g_Beta x y) x y).
    { eapply An_Beta; eauto. congruence. rewrite Hex, Hey. auto. }
    destruct (FIN _ _ _ _ _ _ _ Hg Hx Hy) as [g' [y1 [Hey1 [Hg' Hy1]]]]. { congruence. }
    exists g', x, y1, X. repeat split; auto; try congruence.
  - (* PiCong *) intros L G D rho A1 B1 A2 B2 HdA IHA Hbody IHbody HA1 IHA1 HP1 IHP1 HP2 IHP2 G0 HE HC0. subst G.
    destruct (IHA G0 eq_refl HC0) as [g1 [A1' [A2' [S [HeA1' [HeA2' [HeS [Hg1 [HA1' HA2']]]]]]]]].
    destruct (toStar _ _ _ HA1' HeS) as [A1s [HeA1s HA1s]].
    destruct (toStar _ _ _ HA2' HeS) as [A2s [HeA2s HA2s]].
    assert (Hg1s : exists g, AnnDefEq G0 D g A1s A2s)
      by (eapply (CHAIN _ _ _ _ _ _ A1s a_Star A2s a_Star Hg1 HA1' HA2' HA1s HA2s); simpl; congruence).
    destruct Hg1s as [g1s Hg1s].
    pick fresh x for (L \u dom G0 \u fv_tm_tm_tm B1 \u fv_tm_tm_tm B2 \u D).
    destruct (IHbody x ltac:(fsetdec) (x ~ Tm A1s ++ G0)) as [g2x [B1x [B2x [Sx [HeB1x [HeB2x [HeSx [Hg2x [HB1x HB2x]]]]]]]]].
    { apply erase_ctx_eq_tm; auto. congruence. }
    { apply ctx_ext_tm; auto. }
    destruct (toStar _ _ _ HB1x HeSx) as [B1s [HeB1s HB1s]].
    destruct (toStar _ _ _ HB2x HeSx) as [B2s [HeB2s HB2s]].
    assert (Hg2s : exists g, AnnDefEq (x ~ Tm A1s ++ G0) D g B1s B2s)
      by (eapply (CHAIN _ _ _ _ _ _ B1s a_Star B2s a_Star Hg2x HB1x HB2x HB1s HB2s); simpl; congruence).
    destruct Hg2s as [g2s Hg2s].
    pick fresh y0 for (fv_tm_tm_tm (close_tm_wrt_tm x B2s) \u fv_tm_tm_co g1s).
    assert (HB1' : forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A1s ++ G0) (open_tm_wrt_tm (close_tm_wrt_tm x B1s) (a_Var_f y)) a_Star)
      by (intros; apply close_body_star; auto).
    assert (HB2' : forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A1s ++ G0) (open_tm_wrt_tm (close_tm_wrt_tm x B2s) (a_Var_f y)) a_Star)
      by (intros; apply close_body_star; auto).
    assert (HP1' : AnnTyping G0 (a_Pi rho A1s (close_tm_wrt_tm x B1s)) a_Star) by (apply (An_Pi (dom G0)); auto).
    assert (HP2' : AnnTyping G0 (a_Pi rho A1s (close_tm_wrt_tm x B2s)) a_Star) by (apply (An_Pi (dom G0)); auto).
    assert (HP3' : AnnTyping G0 (a_Pi rho A2s (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x B2s) (a_Conv (a_Var_f y0) (g_Sym g1s))))) a_Star).
    { apply (An_Pi (dom G0)); auto. intros y Fy. rewrite open_close_conv; [|fsetdec|fsetdec].
      apply (conv_body G0 D g1s A1s A2s (close_tm_wrt_tm x B2s) a_Star (dom G0) y); auto. }
    assert (Hcong : AnnDefEq G0 D (g_PiCong rho g1s (close_co_wrt_tm x g2s))
                      (a_Pi rho A1s (close_tm_wrt_tm x B1s))
                      (a_Pi rho A2s (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x B2s) (a_Conv (a_Var_f y0) (g_Sym g1s)))))).
    { apply (An_PiCong (dom G0) G0 D rho g1s (close_co_wrt_tm x g2s) A1s (close_tm_wrt_tm x B1s) A2s _ (close_tm_wrt_tm x B2s)); auto.
      - intros y Fy. apply close_body_defeq; auto.
      - intros y Fy. apply open_close_conv; fsetdec. }
    eexists _, _, _, a_Star. split; [|split; [|split; [|split; [|split]]]]; eauto.
    + simpl. f_equal; [congruence | apply close_erase_tm; [congruence | fsetdec]].
    + simpl. f_equal; [congruence |]. rewrite erase_close_conv; [|fsetdec]. apply close_erase_tm; [congruence | fsetdec].
  - (* AbsCong *) intros L G D rho b1 b2 A1 B Hbody IHbody HA1 IHA1 Hr1 Hr2 G0 HE HC0. subst G.
    destruct (IHA1 G0 eq_refl HC0) as [A1' [S [HeA1' [HeS HA1']]]].
    destruct (toStar _ _ _ HA1' HeS) as [A1s [HeA1s HA1s]].
    pick fresh x for (L \u dom G0 \u fv_tm_tm_tm b1 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B \u D).
    destruct (IHbody x ltac:(fsetdec) (x ~ Tm A1s ++ G0)) as [g2x [b1x [b2x [Tx [Heb1x [Heb2x [HeTx [Hg2x [Hb1x Hb2x]]]]]]]]].
    { apply erase_ctx_eq_tm; auto. congruence. }
    { apply ctx_ext_tm; auto. }
    assert (Hg1 : AnnDefEq G0 D (g_Refl A1s) A1s A1s) by (eapply An_Refl; eauto).
    pick fresh y0 for (fv_tm_tm_tm (close_tm_wrt_tm x b2x) \u fv_tm_tm_tm (close_tm_wrt_tm x Tx) \u fv_tm_tm_co (g_Refl A1s)).
    assert (Hb1' : forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A1s ++ G0) (open_tm_wrt_tm (close_tm_wrt_tm x b1x) (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x Tx) (a_Var_f y)))
      by (intros; apply close_body; auto).
    assert (Hb2' : forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A1s ++ G0) (open_tm_wrt_tm (close_tm_wrt_tm x b2x) (a_Var_f y)) (open_tm_wrt_tm (close_tm_wrt_tm x Tx) (a_Var_f y)))
      by (intros; apply close_body; auto).
    assert (Ee1 : erase_tm (close_tm_wrt_tm x b1x) = b1) by (apply close_erase_tm; auto).
    assert (Ee2 : erase_tm (close_tm_wrt_tm x b2x) = b2) by (apply close_erase_tm; auto).
    assert (EeT : erase_tm (close_tm_wrt_tm x Tx) = B) by (apply close_erase_tm; auto).
    assert (Rho1 : forall y, y `notin` L -> RhoCheck rho y (erase_tm (open_tm_wrt_tm (close_tm_wrt_tm x b1x) (a_Var_f y))))
      by (intros; rewrite erase_open_eq, Ee1; simpl; auto).
    assert (Rho2 : forall y, y `notin` L -> RhoCheck rho y (erase_tm (open_tm_wrt_tm (close_tm_wrt_tm x b2x) (a_Var_f y))))
      by (intros; rewrite erase_open_eq, Ee2; simpl; auto).
    assert (Rho3 : forall y, y `notin` L -> RhoCheck rho y (erase_tm (open_tm_wrt_tm
                (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x b2x) (a_Conv (a_Var_f y0) (g_Sym (g_Refl A1s))))) (a_Var_f y)))).
    { intros. rewrite open_close_conv; [|fsetdec|fsetdec]. rewrite erase_open_eq, Ee2. simpl. auto. }
    assert (HAbs1 : AnnTyping G0 (a_Abs rho A1s (close_tm_wrt_tm x b1x)) (a_Pi rho A1s (close_tm_wrt_tm x Tx)))
      by (apply (An_Abs (L \u dom G0)); auto).
    assert (HAbs2 : AnnTyping G0 (a_Abs rho A1s (close_tm_wrt_tm x b2x)) (a_Pi rho A1s (close_tm_wrt_tm x Tx)))
      by (apply (An_Abs (L \u dom G0)); auto).
    assert (HAbs3 : AnnTyping G0 (a_Abs rho A1s (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x b2x) (a_Conv (a_Var_f y0) (g_Sym (g_Refl A1s))))))
                      (a_Pi rho A1s (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x Tx) (a_Conv (a_Var_f y0) (g_Sym (g_Refl A1s))))))).
    { apply (An_Abs (L \u dom G0)); auto. intros y Fy.
      rewrite !open_close_conv; try fsetdec.
      apply (conv_body G0 D (g_Refl A1s) A1s A1s _ _ (dom G0) y); auto. }
    assert (Hcong : AnnDefEq G0 D (g_AbsCong rho (g_Refl A1s) (close_co_wrt_tm x g2x))
                      (a_Abs rho A1s (close_tm_wrt_tm x b1x))
                      (a_Abs rho A1s (close_tm_wrt_tm y0 (open_tm_wrt_tm (close_tm_wrt_tm x b2x) (a_Conv (a_Var_f y0) (g_Sym (g_Refl A1s))))))).
    { apply (An_AbsCong (L \u dom G0) G0 D rho (g_Refl A1s) (close_co_wrt_tm x g2x) A1s (close_tm_wrt_tm x b1x) A1s _ (close_tm_wrt_tm x b2x) (a_Pi rho A1s (close_tm_wrt_tm x Tx))); auto.
      - intros y Fy. apply close_body_defeq; auto.
      - intros y Fy. apply open_close_conv; fsetdec. }
    destruct (FIN _ _ _ _ _ _ _ Hcong HAbs1 HAbs3) as [g' [z [Hez [Hg' Hz]]]].
    { simpl. f_equal. rewrite erase_close_conv; auto; fsetdec. }
    exists g', (a_Abs rho A1s (close_tm_wrt_tm x b1x)), z, (a_Pi rho A1s (close_tm_wrt_tm x Tx)).
    repeat split; auto.
    + simpl. congruence.
    + rewrite Hez. simpl. rewrite erase_close_conv; [|fsetdec]. congruence.
    + simpl. congruence.
  - (* AppCong *) intros G D a1 a2 b1 b2 B A H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g1 [x1 [y1 [T1 [Hex1 [Hey1 [HeT1 [Hg1 [Hx1 Hy1]]]]]]]]].
    pose proof (AnnTyping_regularity _ _ _ Hx1) as HT1.
    destruct (strip_pi _ _ _ HT1 _ _ _ HeT1) as [A1 [B1 [HP [HeA1 HeB1]]]].
    assert (Hk : AnnDefEq G0 (dom G0) _ T1 (a_Pi Rel A1 B1)) by (apply EE_types; auto; simpl; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg1 Hx1 Hy1 Hk HP) as [g1' [x1' [y1' [Hex1' [Hey1' [Hg1' [Hx1' Hy1']]]]]]].
    assert (HA1s : AnnTyping G0 A1 a_Star) by (inversion HP; auto).
    destruct (IH2 G0 eq_refl HC0) as [g2 [x2 [y2 [T2 [Hex2 [Hey2 [HeT2 [Hg2 [Hx2 Hy2]]]]]]]]].
    assert (Hk2 : AnnDefEq G0 (dom G0) _ T2 A1) by (apply EE_types; eauto using AnnTyping_regularity; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg2 Hx2 Hy2 Hk2 HA1s) as [g2' [x2' [y2' [Hex2' [Hey2' [Hg2' [Hx2' Hy2']]]]]]].
    assert (Hh : AnnDefEq G0 (dom G0) (g_PiSnd (g_Refl (a_Pi Rel A1 B1)) g2') (open_tm_wrt_tm B1 x2') (open_tm_wrt_tm B1 y2')).
    { eapply An_PiSnd; eauto. eapply An_Refl; eauto. eapply AnnDefEq_dom; eauto. }
    assert (Happ1 : AnnTyping G0 (a_App x1' Rel x2') (open_tm_wrt_tm B1 x2')) by (eapply An_App; eauto).
    assert (Happ2 : AnnTyping G0 (a_App y1' Rel y2') (open_tm_wrt_tm B1 y2')) by (eapply An_App; eauto).
    assert (Hcong : AnnDefEq G0 D (g_AppCong g1' Rel g2') (a_App x1' Rel x2') (a_App y1' Rel y2')) by (eapply An_AppCong; eauto).
    destruct (FIN2 _ _ _ _ _ _ _ _ Hcong Happ1 Happ2 Hh) as [g' [z [Hez [Hg' Hz]]]].
    exists g', (a_App x1' Rel x2'), z, (open_tm_wrt_tm B1 x2'). repeat split; auto.
    + simpl. congruence.
    + rewrite Hez. simpl. congruence.
    + rewrite erase_open_eq. congruence.
  - (* IAppCong *) intros G D a1 b1 B a A H1 IH1 Ha IHa G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g1 [x1 [y1 [T1 [Hex1 [Hey1 [HeT1 [Hg1 [Hx1 Hy1]]]]]]]]].
    pose proof (AnnTyping_regularity _ _ _ Hx1) as HT1.
    destruct (strip_pi _ _ _ HT1 _ _ _ HeT1) as [A1 [B1 [HP [HeA1 HeB1]]]].
    assert (Hk : AnnDefEq G0 (dom G0) _ T1 (a_Pi Irrel A1 B1)) by (apply EE_types; auto; simpl; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg1 Hx1 Hy1 Hk HP) as [g1' [x1' [y1' [Hex1' [Hey1' [Hg1' [Hx1' Hy1']]]]]]].
    assert (HA1s : AnnTyping G0 A1 a_Star) by (inversion HP; auto).
    destruct (IHa G0 eq_refl HC0) as [a0 [A0 [Hea [HeA Ha0]]]].
    destruct (cvt _ _ _ _ Ha0 HA1s) as [a' [Hea' Ha']]. { congruence. }
    assert (Happ1 : AnnTyping G0 (a_App x1' Irrel a') (open_tm_wrt_tm B1 a')) by (eapply An_App; eauto).
    assert (Happ2 : AnnTyping G0 (a_App y1' Irrel a') (open_tm_wrt_tm B1 a')) by (eapply An_App; eauto).
    exists (g_AppCong g1' Irrel (g_Refl a')), (a_App x1' Irrel a'), (a_App y1' Irrel a'), (open_tm_wrt_tm B1 a').
    repeat split; auto.
    + simpl. congruence.
    + simpl. congruence.
    + rewrite erase_open_eq. congruence.
    + eapply An_AppCong; eauto. eapply An_Refl; eauto. eapply An_Refl; eauto using AnnTyping_regularity.
  - (* PiFst *) intros G D A1 A2 rho B1 B2 H IH G0 HE HC0. subst G.
    destruct (IH G0 eq_refl HC0) as [g [T1 [T2 [S [HeT1 [HeT2 [HeS [Hg [HT1 HT2]]]]]]]]].
    destruct (strip_pi _ _ _ HT1 _ _ _ HeT1) as [A1' [B1' [HP1 [HeA1 HeB1]]]].
    destruct (strip_pi _ _ _ HT2 _ _ _ HeT2) as [A2' [B2' [HP2 [HeA2 HeB2]]]].
    destruct (CHAIN _ _ _ _ _ _ _ a_Star _ a_Star Hg HT1 HT2 HP1 HP2) as [gg Hgg]; try (simpl; congruence).
    exists (g_PiFst gg), A1', A2', a_Star. repeat split; auto.
    + eapply An_PiFst; eauto.
    + inversion HP1; auto.
    + inversion HP2; auto.
  - (* PiSnd *) intros G D B1 a1 B2 a2 rho A1 A2 H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g [T1 [T2 [S [HeT1 [HeT2 [HeS [Hg [HT1 HT2]]]]]]]]].
    destruct (strip_pi _ _ _ HT1 _ _ _ HeT1) as [A1' [B1' [HP1 [HeA1 HeB1]]]].
    destruct (strip_pi _ _ _ HT2 _ _ _ HeT2) as [A2' [B2' [HP2 [HeA2 HeB2]]]].
    destruct (CHAIN _ _ _ _ _ _ _ a_Star _ a_Star Hg HT1 HT2 HP1 HP2) as [gg Hgg]; try (simpl; congruence).
    assert (HA1' : AnnTyping G0 A1' a_Star) by (inversion HP1; auto).
    assert (HA2' : AnnTyping G0 A2' a_Star) by (inversion HP2; auto).
    destruct (IH2 G0 eq_refl HC0) as [g2 [x [y [T [Hex [Hey [HeT [Hg2 [Hx Hy]]]]]]]]].
    assert (Hk : AnnDefEq G0 (dom G0) _ T A1') by (apply EE_types; eauto using AnnTyping_regularity; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg2 Hx Hy Hk HA1') as [g2' [x' [y' [Hex' [Hey' [Hg2' [Hx' Hy']]]]]]].
    assert (Hf : AnnDefEq G0 (dom G0) (g_PiFst gg) A1' A2') by (eapply An_PiFst; eapply AnnDefEq_dom; eauto).
    assert (Hy'' : AnnTyping G0 (a_Conv y' (g_PiFst gg)) A2') by (eapply An_Conv; eauto).
    assert (Hk3 : AnnDefEq G0 D (g_Refl2 y' (a_Conv y' (g_PiFst gg)) (g_PiFst gg)) y' (a_Conv y' (g_PiFst gg)))
      by (eapply An_EraseEq; eauto).
    destruct (TRANS _ _ _ _ _ _ _ _ _ Hg2' Hk3 Hx' Hy' eq_refl) as [g2'' Hg2''].
    exists (g_PiSnd gg g2''), (open_tm_wrt_tm B1' x'), (open_tm_wrt_tm B2' (a_Conv y' (g_PiFst gg))), a_Star.
    repeat split; auto.
    + rewrite erase_open_eq. congruence.
    + rewrite erase_open_eq. simpl. congruence.
    + eapply An_PiSnd; eauto.
    + eapply pi_open_star; eauto.
    + eapply pi_open_star; eauto.
  - (* CPiCong *) intros L G D phi1 A phi2 B Hiso IHiso Hbody IHbody Hw IHw HT1 IHT1 HT2 IHT2 G0 HE HC0. subst G.
    destruct (IHiso G0 eq_refl HC0) as [g1 [p1' [p2' [Hep1 [Hep2 Hg1]]]]].
    destruct (AnnIso_regularity _ _ _ _ _ Hg1) as [Hw1 Hw2].
    destruct p1' as [x1 y1 X1]. destruct p2' as [x2 y2 X2].
    pick fresh c for (L \u dom G0 \u D \u fv_co_co_tm A \u fv_co_co_tm B).
    destruct (IHbody c ltac:(fsetdec) (c ~ Co (Eq x1 y1 X1) ++ G0)) as [g3c [Ac [Bc [Sc [HeAc [HeBc [HeSc [Hg3c [HAc HBc]]]]]]]]].
    { apply erase_ctx_eq_co; auto. }
    { apply ctx_ext_co; auto. }
    destruct (toStar _ _ _ HAc HeSc) as [Acs [HeAcs HAcs]].
    destruct (toStar _ _ _ HBc HeSc) as [Bcs [HeBcs HBcs]].
    assert (Hg3s : exists g, AnnDefEq (c ~ Co (Eq x1 y1 X1) ++ G0) D g Acs Bcs)
      by (eapply (CHAIN _ _ _ _ _ _ Acs a_Star Bcs a_Star Hg3c HAc HBc HAcs HBcs); simpl; congruence).
    destruct Hg3s as [g3s Hg3s].
    pick fresh d0 for (fv_co_co_tm (close_tm_wrt_co c Bcs) \u fv_co_co_co g1).
    assert (HA' : forall d, d `notin` dom G0 -> AnnTyping (d ~ Co (Eq x1 y1 X1) ++ G0) (open_tm_wrt_co (close_tm_wrt_co c Acs) (g_Var_f d)) a_Star)
      by (intros; apply close_body_co_star; auto).
    assert (HB2' : forall d, d `notin` dom G0 -> AnnTyping (d ~ Co (Eq x1 y1 X1) ++ G0) (open_tm_wrt_co (close_tm_wrt_co c Bcs) (g_Var_f d)) a_Star)
      by (intros; apply close_body_co_star; auto).
    assert (HC1 : AnnTyping G0 (a_CPi (Eq x1 y1 X1) (close_tm_wrt_co c Acs)) a_Star) by (apply (An_CPi (dom G0)); auto).
    assert (HC3 : AnnTyping G0 (a_CPi (Eq x1 y1 X1) (close_tm_wrt_co c Bcs)) a_Star) by (apply (An_CPi (dom G0)); auto).
    assert (HC2 : AnnTyping G0 (a_CPi (Eq x2 y2 X2) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c Bcs) (g_Cast (g_Var_f d0) (g_Sym g1))))) a_Star).
    { apply (An_CPi (dom G0)); auto. intros d Fd. rewrite open_close_cast; [|fsetdec|fsetdec].
      apply (conv_body_co G0 D g1 x1 y1 X1 x2 y2 X2 (close_tm_wrt_co c Bcs) a_Star (dom G0) d); auto. }
    assert (Hcong : AnnDefEq G0 D (g_CPiCong g1 (close_co_wrt_co c g3s))
                      (a_CPi (Eq x1 y1 X1) (close_tm_wrt_co c Acs))
                      (a_CPi (Eq x2 y2 X2) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c Bcs) (g_Cast (g_Var_f d0) (g_Sym g1)))))).
    { apply (An_CPiCong (dom G0) G0 D g1 (close_co_wrt_co c g3s) (Eq x1 y1 X1) (close_tm_wrt_co c Acs) (Eq x2 y2 X2) _ (close_tm_wrt_co c Bcs)); auto.
      - intros d Fd. apply close_body_defeq_co; auto.
      - intros d Fd. apply open_close_cast; fsetdec. }
    eexists _, _, _, a_Star. split; [|split; [|split; [|split; [|split]]]]; eauto.
    + simpl in *. f_equal; [auto | apply close_erase_co; [congruence | fsetdec]].
    + simpl in *. f_equal; [auto |]. rewrite erase_close_cast. unfold close_tm_wrt_co. rewrite (proj1 erase_close_co).
      apply (erase_co_body _ _ c); [congruence | fsetdec].
  - (* CAbsCong *) intros L G D a b phi1 B Hbody IHbody Hw IHw G0 HE HC0. subst G.
    destruct (IHw G0 eq_refl HC0) as [p1' [Hep1 Hw1]].
    destruct p1' as [x y X].
    assert (Hxy : exists Y, AnnTyping G0 x X /\ AnnTyping G0 y Y) by (inversion Hw1; eauto).
    destruct Hxy as [Y [Hx Hy]].
    assert (Hg1 : AnnIso G0 D (g_EqCong (g_Refl x) X (g_Refl y)) (Eq x y X) (Eq x y X))
      by (eapply An_PropCong; eauto; eapply An_Refl; eauto).
    pick fresh c for (L \u dom G0 \u D \u fv_co_co_tm a \u fv_co_co_tm b \u fv_co_co_tm B).
    destruct (IHbody c ltac:(fsetdec) (c ~ Co (Eq x y X) ++ G0)) as [g3c [ac [bc [Tc [Heac [Hebc [HeTc [Hg3c [Hac Hbc]]]]]]]]].
    { apply erase_ctx_eq_co; auto. }
    { apply ctx_ext_co; auto. }
    pick fresh d0 for (fv_co_co_tm (close_tm_wrt_co c bc) \u fv_co_co_tm (close_tm_wrt_co c Tc) \u fv_co_co_co (g_EqCong (g_Refl x) X (g_Refl y))).
    assert (Ha1' : forall d, d `notin` dom G0 -> AnnTyping (d ~ Co (Eq x y X) ++ G0) (open_tm_wrt_co (close_tm_wrt_co c ac) (g_Var_f d)) (open_tm_wrt_co (close_tm_wrt_co c Tc) (g_Var_f d)))
      by (intros; apply close_body_co; auto).
    assert (Ha2' : forall d, d `notin` dom G0 -> AnnTyping (d ~ Co (Eq x y X) ++ G0) (open_tm_wrt_co (close_tm_wrt_co c bc) (g_Var_f d)) (open_tm_wrt_co (close_tm_wrt_co c Tc) (g_Var_f d)))
      by (intros; apply close_body_co; auto).
    assert (HT1 : AnnTyping G0 (a_CAbs (Eq x y X) (close_tm_wrt_co c ac)) (a_CPi (Eq x y X) (close_tm_wrt_co c Tc)))
      by (apply (An_CAbs (dom G0)); auto).
    assert (HT2 : AnnTyping G0 (a_CAbs (Eq x y X) (close_tm_wrt_co c bc)) (a_CPi (Eq x y X) (close_tm_wrt_co c Tc)))
      by (apply (An_CAbs (dom G0)); auto).
    assert (HT3 : AnnTyping G0 (a_CAbs (Eq x y X) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c bc) (g_Cast (g_Var_f d0) (g_Sym (g_EqCong (g_Refl x) X (g_Refl y)))))))
                    (a_CPi (Eq x y X) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c Tc) (g_Cast (g_Var_f d0) (g_Sym (g_EqCong (g_Refl x) X (g_Refl y)))))))).
    { apply (An_CAbs (dom G0)); auto. intros d Fd. rewrite !open_close_cast; try fsetdec.
      apply (conv_body_co G0 D _ x y X x y X _ _ (dom G0) d); auto. }
    assert (HE4 : erase_tm (a_CPi (Eq x y X) (close_tm_wrt_co c Tc)) =
                  erase_tm (a_CPi (Eq x y X) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c Tc) (g_Cast (g_Var_f d0) (g_Sym (g_EqCong (g_Refl x) X (g_Refl y)))))))).
    { simpl. f_equal. rewrite erase_close_cast. auto. }
    pose proof (EE_types G0 (dom G0) _ _ (AnnTyping_regularity _ _ _ HT1) (AnnTyping_regularity _ _ _ HT3) HE4) as Hg4.
    assert (Hcong : exists gg, AnnDefEq G0 D gg
                      (a_CAbs (Eq x y X) (close_tm_wrt_co c ac))
                      (a_CAbs (Eq x y X) (close_tm_wrt_co d0 (open_tm_wrt_co (close_tm_wrt_co c bc) (g_Cast (g_Var_f d0) (g_Sym (g_EqCong (g_Refl x) X (g_Refl y)))))))).
    { eexists. eapply (An_CAbsCong (dom G0) G0 D _ (close_co_wrt_co c g3c) _ (Eq x y X) (close_tm_wrt_co c ac) (Eq x y X) _ (close_tm_wrt_co c bc)); eauto.
      - intros d Fd. apply close_body_defeq_co; auto.
      - intros d Fd. apply open_close_cast; fsetdec. }
    destruct Hcong as [gg Hcong].
    destruct (FIN _ _ _ _ _ _ _ Hcong HT1 HT3 HE4) as [g' [z [Hez [Hg' Hz]]]].
    exists g', (a_CAbs (Eq x y X) (close_tm_wrt_co c ac)), z, (a_CPi (Eq x y X) (close_tm_wrt_co c Tc)).
    repeat split; auto.
    + simpl. f_equal. apply close_erase_co; [auto | fsetdec].
    + rewrite Hez. simpl. f_equal. rewrite erase_close_cast. apply close_erase_co; [auto | fsetdec].
    + simpl in *. f_equal; [auto | apply close_erase_co; [auto | fsetdec]].
  - (* CAppCong *) intros G D a1 b1 B a b A H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g1 [x1 [y1 [T1 [Hex1 [Hey1 [HeT1 [Hg1 [Hx1 Hy1]]]]]]]]].
    pose proof (AnnTyping_regularity _ _ _ Hx1) as HT1.
    destruct (strip_cpi _ _ _ HT1 _ _ HeT1) as [phi' [B' [HC [Hephi HeB']]]].
    assert (Hk : AnnDefEq G0 (dom G0) _ T1 (a_CPi phi' B')) by (apply EE_types; auto; simpl; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg1 Hx1 Hy1 Hk HC) as [g1' [x1' [y1' [Hex1' [Hey1' [Hg1' [Hx1' Hy1']]]]]]].
    destruct phi' as [x y X]. simpl in Hephi. inversion Hephi as [[Ex Ey EX]].
    assert (Hxy : exists Y, AnnTyping G0 x X /\ AnnTyping G0 y Y /\ erase_tm X = erase_tm Y)
      by (inversion HC; subst; match goal with [ H : AnnPropWff _ _ |- _ ] => inversion H; subst; eauto end).
    destruct Hxy as [Y [Hx [Hy HXY]]].
    destruct (IH2 G0 eq_refl HC0) as [g [a'' [b'' [A'' [Hea'' [Heb'' [HeA'' [Hg [Ha'' Hb'']]]]]]]]].
    rewrite dom_erase in Hg.
    destruct (CHAIN _ _ _ _ _ _ x X y Y Hg Ha'' Hb'') as [h Hh]; auto; try congruence.
    exists (g_CAppCong g1' h h), (a_CApp x1' h), (a_CApp y1' h), (open_tm_wrt_co B' h).
    repeat split; auto.
    + simpl. congruence.
    + simpl. congruence.
    + rewrite erase_open_co_eq. rewrite <- HeB'. rewrite open_co_erase_eq. auto.
    + apply (An_CAppCong G0 D g1' h h x1' y1' x y x y (open_tm_wrt_co B' h) (open_tm_wrt_co B' h) (g_Refl (open_tm_wrt_co B' h))); auto; try (eapply An_CApp; eauto).
      eapply An_Refl. eapply AnnTyping_regularity. eapply An_CApp; eauto.
    + eapply An_CApp; eauto.
    + eapply An_CApp; eauto.
  - (* CPiSnd *) intros G D B1 B2 a1 a2 A a1' a2' A' H1 IH1 H2 IH2 H3 IH3 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g [T1 [T2 [S [HeT1 [HeT2 [HeS [Hg [HT1 HT2]]]]]]]]].
    destruct (strip_cpi _ _ _ HT1 _ _ HeT1) as [phi1 [B1' [HC1 [Hephi1 HeB1]]]].
    destruct (strip_cpi _ _ _ HT2 _ _ HeT2) as [phi2 [B2' [HC2 [Hephi2 HeB2]]]].
    destruct (CHAIN _ _ _ _ _ _ _ a_Star _ a_Star Hg HT1 HT2 HC1 HC2) as [gg Hgg]; try (simpl; congruence).
    destruct phi1 as [x1 x2 X]. destruct phi2 as [y1 y2 Y].
    simpl in Hephi1, Hephi2. inversion Hephi1. inversion Hephi2.
    assert (Hx : exists X2, AnnTyping G0 x1 X /\ AnnTyping G0 x2 X2 /\ erase_tm X = erase_tm X2)
      by (inversion HC1; subst; match goal with [ H : AnnPropWff _ _ |- _ ] => inversion H; subst; eauto end).
    destruct Hx as [X2 [Hx1 [Hx2 HX2]]].
    assert (Hy : exists Y2, AnnTyping G0 y1 Y /\ AnnTyping G0 y2 Y2 /\ erase_tm Y = erase_tm Y2)
      by (inversion HC2; subst; match goal with [ H : AnnPropWff _ _ |- _ ] => inversion H; subst; eauto end).
    destruct Hy as [Y2 [Hy1 [Hy2 HY2]]].
    destruct (IH2 G0 eq_refl HC0) as [h2 [p [q [P [Hep [Heq [HeP [Hh2 [Hp Hq]]]]]]]]].
    rewrite dom_erase in Hh2.
    destruct (CHAIN _ _ _ _ _ _ x1 X x2 X2 Hh2 Hp Hq) as [k2 Hk2]; auto; try congruence.
    destruct (IH3 G0 eq_refl HC0) as [h3 [p' [q' [P' [Hep' [Heq' [HeP' [Hh3 [Hp' Hq']]]]]]]]].
    rewrite dom_erase in Hh3.
    destruct (CHAIN _ _ _ _ _ _ y1 Y y2 Y2 Hh3 Hp' Hq') as [k3 Hk3]; auto; try congruence.
    exists (g_CPiSnd gg k2 k3), (open_tm_wrt_co B1' k2), (open_tm_wrt_co B2' k3), a_Star.
    repeat split; auto.
    + rewrite erase_open_co_eq. rewrite <- HeB1. rewrite open_co_erase_eq. auto.
    + rewrite erase_open_co_eq. rewrite <- HeB2. rewrite open_co_erase_eq. auto.
    + eapply An_CPiSnd; eauto.
    + eapply cpi_open_star; eauto.
    + eapply cpi_open_star; eauto.
  - (* Cast *) intros G D a' b' A' a b A H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g [x0 [y0 [T [Hex0 [Hey0 [HeT [Hg [Hx0 Hy0]]]]]]]]].
    destruct (IH2 G0 eq_refl HC0) as [g2 [p1 [p2 [Hep1 [Hep2 Hg2]]]]].
    destruct p1 as [x y X]. destruct p2 as [x' y' X'].
    simpl in Hep1, Hep2. inversion Hep1. inversion Hep2.
    destruct (AnnIso_regularity _ _ _ _ _ Hg2) as [Hw1 Hw2].
    inversion Hw1 as [? ? ? ? Y1 Hx Hy HXY1]; subst.
    inversion Hw2 as [? ? ? ? Y2 Hx' Hy' HXY2]; subst.
    destruct (CHAIN _ _ _ _ _ _ x X y Y1 Hg Hx0 Hy0 Hx Hy) as [g' Hg']; auto; try congruence.
    assert (Hc : AnnDefEq G0 D (g_Cast g' g2) x' y') by (eapply An_Cast; eauto).
    destruct (FIN _ _ _ _ _ _ _ Hc Hx' Hy' HXY2) as [g'' [z [Hez [Hg'' Hz]]]].
    exists g'', x', z, X'. repeat split; auto; try congruence.
  - (* EqConv *) intros G D a b B A H1 IH1 H2 IH2 G0 HE HC0. subst G.
    destruct (IH1 G0 eq_refl HC0) as [g [x0 [y0 [T [Hex0 [Hey0 [HeT [Hg [Hx0 Hy0]]]]]]]]].
    destruct (IH2 G0 eq_refl HC0) as [h [T1 [T2 [S [HeT1 [HeT2 [HeS [Hh [HT1 HT2]]]]]]]]].
    rewrite dom_erase in Hh.
    destruct (toStar _ _ _ HT2 HeS) as [T2s [HeT2s HT2s]].
    assert (HT : AnnTyping G0 T a_Star) by (eapply AnnTyping_regularity; eauto).
    destruct (CHAIN _ _ _ _ _ _ T a_Star T2s a_Star Hh HT1 HT2 HT HT2s) as [k Hk]; try (simpl; congruence).
    destruct (CONV2 _ _ _ _ _ _ _ _ Hg Hx0 Hy0 Hk HT2s) as [g' [a1 [b1 [Hea1 [Heb1 [Hg' [Ha1 Hb1]]]]]]].
    exists g', a1, b1, T2s. repeat split; auto; try congruence.
  - (* IsoSnd *) intros G D A A' a b a' b' H IH G0 HE HC0. subst G.
    destruct (IH G0 eq_refl HC0) as [g [p1 [p2 [Hep1 [Hep2 Hg]]]]].
    destruct p1 as [x y X]. destruct p2 as [x' y' X'].
    simpl in Hep1, Hep2. inversion Hep1. inversion Hep2.
    destruct (AnnIso_regularity _ _ _ _ _ Hg) as [Hw1 Hw2].
    inversion Hw1 as [? ? ? ? Y1 Hx Hy HXY1]; subst.
    inversion Hw2 as [? ? ? ? Y2 Hx' Hy' HXY2]; subst.
    exists (g_IsoSnd g), X, X', a_Star. repeat split; auto.
    + eapply An_IsoSnd; eauto.
    + eapply AnnTyping_regularity; eauto.
    + eapply AnnTyping_regularity; eauto.
  - auto.
  - auto.
  - auto.
Qed.

