Require Import Language.

(* ===== module Defs ===== *)
(** generated definitions *)

Fixpoint tm_subst_tm_tm (a5:tm) (x5:tmvar) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | a_Var_b x0 => (a_Var_b x0)
  | a_Var_f x0 => (if x5 == x0 then a5 else (a_Var_f x0))
  | a_Abs x0 x1 x2 => (a_Abs x0 (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_tm a5 x5 x2))
  | a_UAbs x0 x1 => (a_UAbs x0 (tm_subst_tm_tm a5 x5 x1))
  | a_App x0 x1 x2 => (a_App (tm_subst_tm_tm a5 x5 x0) x1 (tm_subst_tm_tm a5 x5 x2))
  | a_Fam x0 => (a_Fam x0)
  | a_Const x0 => (a_Const x0)
  | a_Pi x0 x1 x2 => (a_Pi x0 (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_tm a5 x5 x2))
  | a_Conv x0 x1 => (a_Conv (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | a_CPi x0 x1 => (a_CPi (tm_subst_tm_constraint a5 x5 x0) (tm_subst_tm_tm a5 x5 x1))
  | a_CAbs x0 x1 => (a_CAbs (tm_subst_tm_constraint a5 x5 x0) (tm_subst_tm_tm a5 x5 x1))
  | a_UCAbs x0 => (a_UCAbs (tm_subst_tm_tm a5 x5 x0))
  | a_CApp x0 x1 => (a_CApp (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | a_Bullet => a_Bullet
  | a_DataCon x0 => (a_DataCon x0)
  | a_Case x0 x1 => (a_Case (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_brs a5 x5 x1))
  end
with tm_subst_tm_brs (a5:tm) (x5:tmvar) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | br_One x0 x1 x2 => (br_One x0 (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_brs a5 x5 x2))
  end
with tm_subst_tm_co (a5:tm) (x5:tmvar) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | g_Var_b x0 => (g_Var_b x0)
  | g_Var_f x0 => (g_Var_f x0)
  | g_Beta x0 x1 => (g_Beta (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_tm a5 x5 x1))
  | g_Refl x0 => (g_Refl (tm_subst_tm_tm a5 x5 x0))
  | g_Refl2 x0 x1 x2 => (g_Refl2 (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_Sym x0 => (g_Sym (tm_subst_tm_co a5 x5 x0))
  | g_Trans x0 x1 => (g_Trans (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | g_PiCong x0 x1 x2 => (g_PiCong x0 (tm_subst_tm_co a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_AbsCong x0 x1 x2 => (g_AbsCong x0 (tm_subst_tm_co a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_AppCong x0 x1 x2 => (g_AppCong (tm_subst_tm_co a5 x5 x0) x1 (tm_subst_tm_co a5 x5 x2))
  | g_PiFst x0 => (g_PiFst (tm_subst_tm_co a5 x5 x0))
  | g_CPiFst x0 => (g_CPiFst (tm_subst_tm_co a5 x5 x0))
  | g_IsoSnd x0 => (g_IsoSnd (tm_subst_tm_co a5 x5 x0))
  | g_PiSnd x0 x1 => (g_PiSnd (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | g_CPiCong x0 x1 => (g_CPiCong (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | g_CAbsCong x0 x1 x2 => (g_CAbsCong (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_CAppCong x0 x1 x2 => (g_CAppCong (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_CPiSnd x0 x1 x2 => (g_CPiSnd (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_Cast x0 x1 => (g_Cast (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | g_EqCong x0 x1 x2 => (g_EqCong (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_IsoConv x0 x1 x2 => (g_IsoConv (tm_subst_tm_constraint a5 x5 x0) (tm_subst_tm_constraint a5 x5 x1) (tm_subst_tm_co a5 x5 x2))
  | g_Eta x0 => (g_Eta (tm_subst_tm_tm a5 x5 x0))
  | g_Left x0 x1 => (g_Left (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  | g_Right x0 x1 => (g_Right (tm_subst_tm_co a5 x5 x0) (tm_subst_tm_co a5 x5 x1))
  end
with tm_subst_tm_constraint (a5:tm) (x5:tmvar) (t:constraint) {struct t} : constraint :=
  match t with
  | Eq x0 x1 x2 => (Eq (tm_subst_tm_tm a5 x5 x0) (tm_subst_tm_tm a5 x5 x1) (tm_subst_tm_tm a5 x5 x2))
  end
.

Fixpoint co_subst_co_tm (g5:co) (c5:covar) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | a_Var_b x0 => (a_Var_b x0)
  | a_Var_f x0 => (a_Var_f x0)
  | a_Abs x0 x1 x2 => (a_Abs x0 (co_subst_co_tm g5 c5 x1) (co_subst_co_tm g5 c5 x2))
  | a_UAbs x0 x1 => (a_UAbs x0 (co_subst_co_tm g5 c5 x1))
  | a_App x0 x1 x2 => (a_App (co_subst_co_tm g5 c5 x0) x1 (co_subst_co_tm g5 c5 x2))
  | a_Fam x0 => (a_Fam x0)
  | a_Const x0 => (a_Const x0)
  | a_Pi x0 x1 x2 => (a_Pi x0 (co_subst_co_tm g5 c5 x1) (co_subst_co_tm g5 c5 x2))
  | a_Conv x0 x1 => (a_Conv (co_subst_co_tm g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | a_CPi x0 x1 => (a_CPi (co_subst_co_constraint g5 c5 x0) (co_subst_co_tm g5 c5 x1))
  | a_CAbs x0 x1 => (a_CAbs (co_subst_co_constraint g5 c5 x0) (co_subst_co_tm g5 c5 x1))
  | a_UCAbs x0 => (a_UCAbs (co_subst_co_tm g5 c5 x0))
  | a_CApp x0 x1 => (a_CApp (co_subst_co_tm g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | a_Bullet => a_Bullet
  | a_DataCon x0 => (a_DataCon x0)
  | a_Case x0 x1 => (a_Case (co_subst_co_tm g5 c5 x0) (co_subst_co_brs g5 c5 x1))
  end
with co_subst_co_brs (g5:co) (c5:covar) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | br_One x0 x1 x2 => (br_One x0 (co_subst_co_tm g5 c5 x1) (co_subst_co_brs g5 c5 x2))
  end
with co_subst_co_co (g5:co) (c5:covar) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | g_Var_b x0 => (g_Var_b x0)
  | g_Var_f x0 => (if c5 == x0 then g5 else (g_Var_f x0))
  | g_Beta x0 x1 => (g_Beta (co_subst_co_tm g5 c5 x0) (co_subst_co_tm g5 c5 x1))
  | g_Refl x0 => (g_Refl (co_subst_co_tm g5 c5 x0))
  | g_Refl2 x0 x1 x2 => (g_Refl2 (co_subst_co_tm g5 c5 x0) (co_subst_co_tm g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_Sym x0 => (g_Sym (co_subst_co_co g5 c5 x0))
  | g_Trans x0 x1 => (g_Trans (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | g_PiCong x0 x1 x2 => (g_PiCong x0 (co_subst_co_co g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_AbsCong x0 x1 x2 => (g_AbsCong x0 (co_subst_co_co g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_AppCong x0 x1 x2 => (g_AppCong (co_subst_co_co g5 c5 x0) x1 (co_subst_co_co g5 c5 x2))
  | g_PiFst x0 => (g_PiFst (co_subst_co_co g5 c5 x0))
  | g_CPiFst x0 => (g_CPiFst (co_subst_co_co g5 c5 x0))
  | g_IsoSnd x0 => (g_IsoSnd (co_subst_co_co g5 c5 x0))
  | g_PiSnd x0 x1 => (g_PiSnd (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | g_CPiCong x0 x1 => (g_CPiCong (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | g_CAbsCong x0 x1 x2 => (g_CAbsCong (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_CAppCong x0 x1 x2 => (g_CAppCong (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_CPiSnd x0 x1 x2 => (g_CPiSnd (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_Cast x0 x1 => (g_Cast (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | g_EqCong x0 x1 x2 => (g_EqCong (co_subst_co_co g5 c5 x0) (co_subst_co_tm g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_IsoConv x0 x1 x2 => (g_IsoConv (co_subst_co_constraint g5 c5 x0) (co_subst_co_constraint g5 c5 x1) (co_subst_co_co g5 c5 x2))
  | g_Eta x0 => (g_Eta (co_subst_co_tm g5 c5 x0))
  | g_Left x0 x1 => (g_Left (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  | g_Right x0 x1 => (g_Right (co_subst_co_co g5 c5 x0) (co_subst_co_co g5 c5 x1))
  end
with co_subst_co_constraint (g5:co) (c5:covar) (t:constraint) {struct t} : constraint :=
  match t with
  | Eq x0 x1 x2 => (Eq (co_subst_co_tm g5 c5 x0) (co_subst_co_tm g5 c5 x1) (co_subst_co_tm g5 c5 x2))
  end
.

Fixpoint fv_co_co_tm  (t:tm) {struct t} : vars :=
  match t with
  | a_Star => {}
  | a_Var_b x0 => {}
  | a_Var_f x0 => {}
  | a_Abs x0 x1 x2 => (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  | a_UAbs x0 x1 => (fv_co_co_tm x1)
  | a_App x0 x1 x2 => (fv_co_co_tm x0) \u (fv_co_co_tm x2)
  | a_Fam x0 => {}
  | a_Const x0 => {}
  | a_Pi x0 x1 x2 => (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  | a_Conv x0 x1 => (fv_co_co_tm x0) \u (fv_co_co_co x1)
  | a_CPi x0 x1 => (fv_co_co_constraint x0) \u (fv_co_co_tm x1)
  | a_CAbs x0 x1 => (fv_co_co_constraint x0) \u (fv_co_co_tm x1)
  | a_UCAbs x0 => (fv_co_co_tm x0)
  | a_CApp x0 x1 => (fv_co_co_tm x0) \u (fv_co_co_co x1)
  | a_Bullet => {}
  | a_DataCon x0 => {}
  | a_Case x0 x1 => (fv_co_co_tm x0) \u (fv_co_co_brs x1)
  end
with fv_co_co_brs  (t:brs) {struct t} : vars :=
  match t with
  | br_None => {}
  | br_One x0 x1 x2 => (fv_co_co_tm x1) \u (fv_co_co_brs x2)
  end
with fv_co_co_co  (t:co) {struct t} : vars :=
  match t with
  | g_Triv => {}
  | g_Var_b x0 => {}
  | g_Var_f x0 => {{x0}}
  | g_Beta x0 x1 => (fv_co_co_tm x0) \u (fv_co_co_tm x1)
  | g_Refl x0 => (fv_co_co_tm x0)
  | g_Refl2 x0 x1 x2 => (fv_co_co_tm x0) \u (fv_co_co_tm x1) \u (fv_co_co_co x2)
  | g_Sym x0 => (fv_co_co_co x0)
  | g_Trans x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | g_PiCong x0 x1 x2 => (fv_co_co_co x1) \u (fv_co_co_co x2)
  | g_AbsCong x0 x1 x2 => (fv_co_co_co x1) \u (fv_co_co_co x2)
  | g_AppCong x0 x1 x2 => (fv_co_co_co x0) \u (fv_co_co_co x2)
  | g_PiFst x0 => (fv_co_co_co x0)
  | g_CPiFst x0 => (fv_co_co_co x0)
  | g_IsoSnd x0 => (fv_co_co_co x0)
  | g_PiSnd x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | g_CPiCong x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | g_CAbsCong x0 x1 x2 => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | g_CAppCong x0 x1 x2 => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | g_CPiSnd x0 x1 x2 => (fv_co_co_co x0) \u (fv_co_co_co x1) \u (fv_co_co_co x2)
  | g_Cast x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | g_EqCong x0 x1 x2 => (fv_co_co_co x0) \u (fv_co_co_tm x1) \u (fv_co_co_co x2)
  | g_IsoConv x0 x1 x2 => (fv_co_co_constraint x0) \u (fv_co_co_constraint x1) \u (fv_co_co_co x2)
  | g_Eta x0 => (fv_co_co_tm x0)
  | g_Left x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  | g_Right x0 x1 => (fv_co_co_co x0) \u (fv_co_co_co x1)
  end
with fv_co_co_constraint  (t:constraint) {struct t} : vars :=
  match t with
  | Eq x0 x1 x2 => (fv_co_co_tm x0) \u (fv_co_co_tm x1) \u (fv_co_co_tm x2)
  end
.


(* ===== module Infra1 ===== *)
From Stdlib Require Import Lia.

(** mutual induction schemes *)
Scheme tm_ind' := Induction for tm Sort Prop
  with brs_ind' := Induction for brs Sort Prop
  with co_ind' := Induction for co Sort Prop
  with constraint_ind' := Induction for constraint Sort Prop.
Combined Scheme tm_mutind from tm_ind', brs_ind', co_ind', constraint_ind'.

Scheme AnnTyping_ind' := Induction for AnnTyping Sort Prop
  with AnnPropWff_ind' := Induction for AnnPropWff Sort Prop
  with AnnIso_ind' := Induction for AnnIso Sort Prop
  with AnnDefEq_ind' := Induction for AnnDefEq Sort Prop
  with AnnCtx_ind' := Induction for AnnCtx Sort Prop.
Combined Scheme Ann_mutind from AnnTyping_ind', AnnPropWff_ind', AnnIso_ind', AnnDefEq_ind', AnnCtx_ind'.

Scheme Typing_ind' := Induction for Typing Sort Prop
  with PropWff_ind' := Induction for PropWff Sort Prop
  with Iso_ind' := Induction for Iso Sort Prop
  with DefEq_ind' := Induction for DefEq Sort Prop
  with Ctx_ind' := Induction for Ctx Sort Prop.
Combined Scheme Typing_mutind from Typing_ind', PropWff_ind', Iso_ind', DefEq_ind', Ctx_ind'.

(** substitution on sorts and contexts *)
Definition tm_subst_tm_sort (a:tm) (x:tmvar) (s:sort) : sort :=
  match s with
  | Tm A => Tm (tm_subst_tm_tm a x A)
  | Co phi => Co (tm_subst_tm_constraint a x phi)
  end.
Definition co_subst_co_sort (g:co) (c:covar) (s:sort) : sort :=
  match s with
  | Tm A => Tm (co_subst_co_tm g c A)
  | Co phi => Co (co_subst_co_constraint g c phi)
  end.
(** ------------------------------------------------------------------ *)
(** * Auxiliary: degree predicates (bounded bound-variable indices) *)
(** [dgr_tm n m t]: the term t only has tm-bound indices < n and co-bound indices < m *)
Inductive dgr_tm (n m:nat) : tm -> Prop :=
 | dgr_a_Star : dgr_tm n m a_Star
 | dgr_a_Var_b : forall j, j < n -> dgr_tm n m (a_Var_b j)
 | dgr_a_Var_f : forall x, dgr_tm n m (a_Var_f x)
 | dgr_a_Abs : forall rho A b, dgr_tm n m A -> dgr_tm (S n) m b -> dgr_tm n m (a_Abs rho A b)
 | dgr_a_UAbs : forall rho b, dgr_tm (S n) m b -> dgr_tm n m (a_UAbs rho b)
 | dgr_a_App : forall a rho b, dgr_tm n m a -> dgr_tm n m b -> dgr_tm n m (a_App a rho b)
 | dgr_a_Fam : forall F, dgr_tm n m (a_Fam F)
 | dgr_a_Const : forall T, dgr_tm n m (a_Const T)
 | dgr_a_Pi : forall rho A B, dgr_tm n m A -> dgr_tm (S n) m B -> dgr_tm n m (a_Pi rho A B)
 | dgr_a_Conv : forall a g, dgr_tm n m a -> dgr_co n m g -> dgr_tm n m (a_Conv a g)
 | dgr_a_CPi : forall phi B, dgr_constraint n m phi -> dgr_tm n (S m) B -> dgr_tm n m (a_CPi phi B)
 | dgr_a_CAbs : forall phi b, dgr_constraint n m phi -> dgr_tm n (S m) b -> dgr_tm n m (a_CAbs phi b)
 | dgr_a_UCAbs : forall b, dgr_tm n (S m) b -> dgr_tm n m (a_UCAbs b)
 | dgr_a_CApp : forall a g, dgr_tm n m a -> dgr_co n m g -> dgr_tm n m (a_CApp a g)
 | dgr_a_Bullet : dgr_tm n m a_Bullet
 | dgr_a_DataCon : forall K, dgr_tm n m (a_DataCon K)
 | dgr_a_Case : forall a b, dgr_tm n m a -> dgr_brs n m b -> dgr_tm n m (a_Case a b)
with dgr_brs (n m:nat) : brs -> Prop :=
 | dgr_br_None : dgr_brs n m br_None
 | dgr_br_One : forall K a b, dgr_tm n m a -> dgr_brs n m b -> dgr_brs n m (br_One K a b)
with dgr_co (n m:nat) : co -> Prop :=
 | dgr_g_Triv : dgr_co n m g_Triv
 | dgr_g_Var_b : forall j, j < m -> dgr_co n m (g_Var_b j)
 | dgr_g_Var_f : forall c, dgr_co n m (g_Var_f c)
 | dgr_g_Beta : forall a b, dgr_tm n m a -> dgr_tm n m b -> dgr_co n m (g_Beta a b)
 | dgr_g_Refl : forall a, dgr_tm n m a -> dgr_co n m (g_Refl a)
 | dgr_g_Refl2 : forall a b g, dgr_tm n m a -> dgr_tm n m b -> dgr_co n m g -> dgr_co n m (g_Refl2 a b g)
 | dgr_g_Sym : forall g, dgr_co n m g -> dgr_co n m (g_Sym g)
 | dgr_g_Trans : forall g1 g2, dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_Trans g1 g2)
 | dgr_g_PiCong : forall rho g1 g2, dgr_co n m g1 -> dgr_co (S n) m g2 -> dgr_co n m (g_PiCong rho g1 g2)
 | dgr_g_AbsCong : forall rho g1 g2, dgr_co n m g1 -> dgr_co (S n) m g2 -> dgr_co n m (g_AbsCong rho g1 g2)
 | dgr_g_AppCong : forall g1 rho g2, dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_AppCong g1 rho g2)
 | dgr_g_PiFst : forall g, dgr_co n m g -> dgr_co n m (g_PiFst g)
 | dgr_g_CPiFst : forall g, dgr_co n m g -> dgr_co n m (g_CPiFst g)
 | dgr_g_IsoSnd : forall g, dgr_co n m g -> dgr_co n m (g_IsoSnd g)
 | dgr_g_PiSnd : forall g1 g2, dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_PiSnd g1 g2)
 | dgr_g_CPiCong : forall g1 g3, dgr_co n m g1 -> dgr_co n (S m) g3 -> dgr_co n m (g_CPiCong g1 g3)
 | dgr_g_CAbsCong : forall g1 g3 g4, dgr_co n m g1 -> dgr_co n (S m) g3 -> dgr_co n m g4 -> dgr_co n m (g_CAbsCong g1 g3 g4)
 | dgr_g_CAppCong : forall g g1 g2, dgr_co n m g -> dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_CAppCong g g1 g2)
 | dgr_g_CPiSnd : forall g g1 g2, dgr_co n m g -> dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_CPiSnd g g1 g2)
 | dgr_g_Cast : forall g1 g2, dgr_co n m g1 -> dgr_co n m g2 -> dgr_co n m (g_Cast g1 g2)
 | dgr_g_EqCong : forall g1 A g2, dgr_co n m g1 -> dgr_tm n m A -> dgr_co n m g2 -> dgr_co n m (g_EqCong g1 A g2)
 | dgr_g_IsoConv : forall p1 p2 g, dgr_constraint n m p1 -> dgr_constraint n m p2 -> dgr_co n m g -> dgr_co n m (g_IsoConv p1 p2 g)
 | dgr_g_Eta : forall a, dgr_tm n m a -> dgr_co n m (g_Eta a)
 | dgr_g_Left : forall g g', dgr_co n m g -> dgr_co n m g' -> dgr_co n m (g_Left g g')
 | dgr_g_Right : forall g g', dgr_co n m g -> dgr_co n m g' -> dgr_co n m (g_Right g g')
with dgr_constraint (n m:nat) : constraint -> Prop :=
 | dgr_Eq : forall a b A, dgr_tm n m a -> dgr_tm n m b -> dgr_tm n m A -> dgr_constraint n m (Eq a b A).

Scheme dgr_tm_ind' := Induction for dgr_tm Sort Prop
  with dgr_brs_ind' := Induction for dgr_brs Sort Prop
  with dgr_co_ind' := Induction for dgr_co Sort Prop
  with dgr_constraint_ind' := Induction for dgr_constraint Sort Prop.
Combined Scheme dgr_mutind from dgr_tm_ind', dgr_brs_ind', dgr_co_ind', dgr_constraint_ind'.

Scheme lc_tm_ind' := Induction for lc_tm Sort Prop
  with lc_brs_ind' := Induction for lc_brs Sort Prop
  with lc_co_ind' := Induction for lc_co Sort Prop
  with lc_constraint_ind' := Induction for lc_constraint Sort Prop.
Combined Scheme lc_mutind from lc_tm_ind', lc_brs_ind', lc_co_ind', lc_constraint_ind'.

Hint Constructors dgr_tm dgr_brs dgr_co dgr_constraint : infra1.
Hint Constructors lc_tm lc_brs lc_co lc_constraint : infra1.
Hint Extern 1 (_ <= _) => lia : infra1.
Hint Extern 1 (_ < _) => lia : infra1.

(** sizes (used for well-founded induction) *)
Fixpoint sz_co (g_5:co) : nat :=
  match g_5 with
  | g_Triv => S (0)
  | (g_Var_b nat) => S (0)
  | (g_Var_f c) => S (0)
  | (g_Beta a b) => S ((sz_tm a) + (sz_tm b))
  | (g_Refl a) => S ((sz_tm a))
  | (g_Refl2 a b g) => S ((sz_tm a) + (sz_tm b) + (sz_co g))
  | (g_Sym g) => S ((sz_co g))
  | (g_Trans g1 g2) => S ((sz_co g1) + (sz_co g2))
  | (g_PiCong rho g1 g2) => S ((sz_co g1) + (sz_co g2))
  | (g_AbsCong rho g1 g2) => S ((sz_co g1) + (sz_co g2))
  | (g_AppCong g1 rho g2) => S ((sz_co g1) + (sz_co g2))
  | (g_PiFst g) => S ((sz_co g))
  | (g_CPiFst g) => S ((sz_co g))
  | (g_IsoSnd g) => S ((sz_co g))
  | (g_PiSnd g1 g2) => S ((sz_co g1) + (sz_co g2))
  | (g_CPiCong g1 g3) => S ((sz_co g1) + (sz_co g3))
  | (g_CAbsCong g1 g3 g4) => S ((sz_co g1) + (sz_co g3) + (sz_co g4))
  | (g_CAppCong g g1 g2) => S ((sz_co g) + (sz_co g1) + (sz_co g2))
  | (g_CPiSnd g g1 g2) => S ((sz_co g) + (sz_co g1) + (sz_co g2))
  | (g_Cast g1 g2) => S ((sz_co g1) + (sz_co g2))
  | (g_EqCong g1 A g2) => S ((sz_co g1) + (sz_tm A) + (sz_co g2))
  | (g_IsoConv phi1 phi2 g) => S ((sz_constraint phi1) + (sz_constraint phi2) + (sz_co g))
  | (g_Eta a) => S ((sz_tm a))
  | (g_Left g g') => S ((sz_co g) + (sz_co g'))
  | (g_Right g g') => S ((sz_co g) + (sz_co g'))
end
with sz_brs (brs_6:brs) : nat :=
  match brs_6 with
  | br_None => S (0)
  | (br_One K a brs5) => S ((sz_tm a) + (sz_brs brs5))
end
with sz_tm (a5:tm) : nat :=
  match a5 with
  | a_Star => S (0)
  | (a_Var_b nat) => S (0)
  | (a_Var_f x) => S (0)
  | (a_Abs rho A b) => S ((sz_tm A) + (sz_tm b))
  | (a_UAbs rho b) => S ((sz_tm b))
  | (a_App a rho b) => S ((sz_tm a) + (sz_tm b))
  | (a_Fam F) => S (0)
  | (a_Const T) => S (0)
  | (a_Pi rho A B) => S ((sz_tm A) + (sz_tm B))
  | (a_Conv a g) => S ((sz_tm a) + (sz_co g))
  | (a_CPi phi B) => S ((sz_constraint phi) + (sz_tm B))
  | (a_CAbs phi b) => S ((sz_constraint phi) + (sz_tm b))
  | (a_UCAbs b) => S ((sz_tm b))
  | (a_CApp a g) => S ((sz_tm a) + (sz_co g))
  | a_Bullet => S (0)
  | (a_DataCon K) => S (0)
  | (a_Case a brs5) => S ((sz_tm a) + (sz_brs brs5))
end
with sz_constraint (phi5:constraint) : nat :=
  match phi5 with
  | (Eq a b A) => S ((sz_tm a) + (sz_tm b) + (sz_tm A))
end.

(** closing functions: replace a free variable by the bound index k (shifting up the other indices >= k) *)
Fixpoint close_brs_wrt_tm_rec (k:nat) (z:tmvar) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (close_tm_wrt_tm_rec k z a) (close_brs_wrt_tm_rec k z brs5)
end
with close_tm_wrt_tm_rec (k:nat) (z:tmvar) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | (a_Var_b nat) => if lt_dec nat k then a_Var_b nat else a_Var_b (S nat)
  | (a_Var_f x) => if z == x then a_Var_b k else a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (close_tm_wrt_tm_rec k z A) (close_tm_wrt_tm_rec (S k) z b)
  | (a_UAbs rho b) => a_UAbs rho (close_tm_wrt_tm_rec (S k) z b)
  | (a_App a rho b) => a_App (close_tm_wrt_tm_rec k z a) rho (close_tm_wrt_tm_rec k z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (close_tm_wrt_tm_rec k z A) (close_tm_wrt_tm_rec (S k) z B)
  | (a_Conv a g) => a_Conv (close_tm_wrt_tm_rec k z a) (close_co_wrt_tm_rec k z g)
  | (a_CPi phi B) => a_CPi (close_constraint_wrt_tm_rec k z phi) (close_tm_wrt_tm_rec k z B)
  | (a_CAbs phi b) => a_CAbs (close_constraint_wrt_tm_rec k z phi) (close_tm_wrt_tm_rec k z b)
  | (a_UCAbs b) => a_UCAbs (close_tm_wrt_tm_rec k z b)
  | (a_CApp a g) => a_CApp (close_tm_wrt_tm_rec k z a) (close_co_wrt_tm_rec k z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (close_tm_wrt_tm_rec k z a) (close_brs_wrt_tm_rec k z brs5)
end
with close_constraint_wrt_tm_rec (k:nat) (z:tmvar) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (close_tm_wrt_tm_rec k z a) (close_tm_wrt_tm_rec k z b) (close_tm_wrt_tm_rec k z A)
end
with close_co_wrt_tm_rec (k:nat) (z:tmvar) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (close_tm_wrt_tm_rec k z a) (close_tm_wrt_tm_rec k z b)
  | (g_Refl a) => g_Refl (close_tm_wrt_tm_rec k z a)
  | (g_Refl2 a b g) => g_Refl2 (close_tm_wrt_tm_rec k z a) (close_tm_wrt_tm_rec k z b) (close_co_wrt_tm_rec k z g)
  | (g_Sym g) => g_Sym (close_co_wrt_tm_rec k z g)
  | (g_Trans g1 g2) => g_Trans (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec (S k) z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec (S k) z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (close_co_wrt_tm_rec k z g1) rho (close_co_wrt_tm_rec k z g2)
  | (g_PiFst g) => g_PiFst (close_co_wrt_tm_rec k z g)
  | (g_CPiFst g) => g_CPiFst (close_co_wrt_tm_rec k z g)
  | (g_IsoSnd g) => g_IsoSnd (close_co_wrt_tm_rec k z g)
  | (g_PiSnd g1 g2) => g_PiSnd (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g3) (close_co_wrt_tm_rec k z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (close_co_wrt_tm_rec k z g) (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (close_co_wrt_tm_rec k z g) (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g2)
  | (g_Cast g1 g2) => g_Cast (close_co_wrt_tm_rec k z g1) (close_co_wrt_tm_rec k z g2)
  | (g_EqCong g1 A g2) => g_EqCong (close_co_wrt_tm_rec k z g1) (close_tm_wrt_tm_rec k z A) (close_co_wrt_tm_rec k z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (close_constraint_wrt_tm_rec k z phi1) (close_constraint_wrt_tm_rec k z phi2) (close_co_wrt_tm_rec k z g)
  | (g_Eta a) => g_Eta (close_tm_wrt_tm_rec k z a)
  | (g_Left g g') => g_Left (close_co_wrt_tm_rec k z g) (close_co_wrt_tm_rec k z g')
  | (g_Right g g') => g_Right (close_co_wrt_tm_rec k z g) (close_co_wrt_tm_rec k z g')
end.

Fixpoint close_brs_wrt_co_rec (k:nat) (z:covar) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (close_tm_wrt_co_rec k z a) (close_brs_wrt_co_rec k z brs5)
end
with close_tm_wrt_co_rec (k:nat) (z:covar) (a5:tm) {struct a5}: tm :=
  match a5 with
  | a_Star => a_Star
  | (a_Var_b nat) => a_Var_b nat
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (close_tm_wrt_co_rec k z A) (close_tm_wrt_co_rec k z b)
  | (a_UAbs rho b) => a_UAbs rho (close_tm_wrt_co_rec k z b)
  | (a_App a rho b) => a_App (close_tm_wrt_co_rec k z a) rho (close_tm_wrt_co_rec k z b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (close_tm_wrt_co_rec k z A) (close_tm_wrt_co_rec k z B)
  | (a_Conv a g) => a_Conv (close_tm_wrt_co_rec k z a) (close_co_wrt_co_rec k z g)
  | (a_CPi phi B) => a_CPi (close_constraint_wrt_co_rec k z phi) (close_tm_wrt_co_rec (S k) z B)
  | (a_CAbs phi b) => a_CAbs (close_constraint_wrt_co_rec k z phi) (close_tm_wrt_co_rec (S k) z b)
  | (a_UCAbs b) => a_UCAbs (close_tm_wrt_co_rec (S k) z b)
  | (a_CApp a g) => a_CApp (close_tm_wrt_co_rec k z a) (close_co_wrt_co_rec k z g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (close_tm_wrt_co_rec k z a) (close_brs_wrt_co_rec k z brs5)
end
with close_constraint_wrt_co_rec (k:nat) (z:covar) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (close_tm_wrt_co_rec k z a) (close_tm_wrt_co_rec k z b) (close_tm_wrt_co_rec k z A)
end
with close_co_wrt_co_rec (k:nat) (z:covar) (g__6:co) {struct g__6}: co :=
  match g__6 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => if lt_dec nat k then g_Var_b nat else g_Var_b (S nat)
  | (g_Var_f c) => if z == c then g_Var_b k else g_Var_f c
  | (g_Beta a b) => g_Beta (close_tm_wrt_co_rec k z a) (close_tm_wrt_co_rec k z b)
  | (g_Refl a) => g_Refl (close_tm_wrt_co_rec k z a)
  | (g_Refl2 a b g) => g_Refl2 (close_tm_wrt_co_rec k z a) (close_tm_wrt_co_rec k z b) (close_co_wrt_co_rec k z g)
  | (g_Sym g) => g_Sym (close_co_wrt_co_rec k z g)
  | (g_Trans g1 g2) => g_Trans (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_AppCong g1 rho g2) => g_AppCong (close_co_wrt_co_rec k z g1) rho (close_co_wrt_co_rec k z g2)
  | (g_PiFst g) => g_PiFst (close_co_wrt_co_rec k z g)
  | (g_CPiFst g) => g_CPiFst (close_co_wrt_co_rec k z g)
  | (g_IsoSnd g) => g_IsoSnd (close_co_wrt_co_rec k z g)
  | (g_PiSnd g1 g2) => g_PiSnd (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_CPiCong g1 g3) => g_CPiCong (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec (S k) z g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec (S k) z g3) (close_co_wrt_co_rec k z g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (close_co_wrt_co_rec k z g) (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (close_co_wrt_co_rec k z g) (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_Cast g1 g2) => g_Cast (close_co_wrt_co_rec k z g1) (close_co_wrt_co_rec k z g2)
  | (g_EqCong g1 A g2) => g_EqCong (close_co_wrt_co_rec k z g1) (close_tm_wrt_co_rec k z A) (close_co_wrt_co_rec k z g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (close_constraint_wrt_co_rec k z phi1) (close_constraint_wrt_co_rec k z phi2) (close_co_wrt_co_rec k z g)
  | (g_Eta a) => g_Eta (close_tm_wrt_co_rec k z a)
  | (g_Left g g') => g_Left (close_co_wrt_co_rec k z g) (close_co_wrt_co_rec k z g')
  | (g_Right g g') => g_Right (close_co_wrt_co_rec k z g) (close_co_wrt_co_rec k z g')
end.


Hint Extern 1 (@eq nat _ _) => lia : infra1.

Ltac infra1_varb :=
  match goal with |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?] end.

(** ------------------------------------------------------------------ *)
(** ** Monotonicity of degrees *)
Lemma dgr_mono_mut :
  forall n m,
  (forall t, dgr_tm n m t -> forall n' m', n <= n' -> m <= m' -> dgr_tm n' m' t) /\
  (forall t, dgr_brs n m t -> forall n' m', n <= n' -> m <= m' -> dgr_brs n' m' t) /\
  (forall t, dgr_co n m t -> forall n' m', n <= n' -> m <= m' -> dgr_co n' m' t) /\
  (forall t, dgr_constraint n m t -> forall n' m', n <= n' -> m <= m' -> dgr_constraint n' m' t).
Proof.
  apply dgr_mutind; intros; constructor; eauto with infra1.
Qed.

Lemma dgr_tm_mono : forall n m t, dgr_tm n m t -> forall n' m', n <= n' -> m <= m' -> dgr_tm n' m' t.
Proof. intros n m t; exact (proj1 (dgr_mono_mut n m) t). Qed.
Lemma dgr_brs_mono : forall n m t, dgr_brs n m t -> forall n' m', n <= n' -> m <= m' -> dgr_brs n' m' t.
Proof. intros n m t; exact (proj1 (proj2 (dgr_mono_mut n m)) t). Qed.
Lemma dgr_co_mono : forall n m t, dgr_co n m t -> forall n' m', n <= n' -> m <= m' -> dgr_co n' m' t.
Proof. intros n m t; exact (proj1 (proj2 (proj2 (dgr_mono_mut n m))) t). Qed.
Lemma dgr_constraint_mono : forall n m t, dgr_constraint n m t -> forall n' m', n <= n' -> m <= m' -> dgr_constraint n' m' t.
Proof. intros n m t; exact (proj2 (proj2 (proj2 (dgr_mono_mut n m))) t). Qed.
Hint Resolve dgr_tm_mono dgr_brs_mono dgr_co_mono dgr_constraint_mono : infra1.

(** ------------------------------------------------------------------ *)
(** ** Opening above the degree is the identity *)
Lemma open_wrt_tm_rec_dgr_mut :
  forall n m,
  (forall t, dgr_tm n m t -> forall k u, n <= k -> open_tm_wrt_tm_rec k u t = t) /\
  (forall t, dgr_brs n m t -> forall k u, n <= k -> open_brs_wrt_tm_rec k u t = t) /\
  (forall t, dgr_co n m t -> forall k u, n <= k -> open_co_wrt_tm_rec k u t = t) /\
  (forall t, dgr_constraint n m t -> forall k u, n <= k -> open_constraint_wrt_tm_rec k u t = t).
Proof.
  apply dgr_mutind; intros; simpl; try infra1_varb;
    first [ reflexivity | (exfalso; lia) | (f_equal; eauto with infra1) ].
Qed.

Lemma open_wrt_co_rec_dgr_mut :
  forall n m,
  (forall t, dgr_tm n m t -> forall k u, m <= k -> open_tm_wrt_co_rec k u t = t) /\
  (forall t, dgr_brs n m t -> forall k u, m <= k -> open_brs_wrt_co_rec k u t = t) /\
  (forall t, dgr_co n m t -> forall k u, m <= k -> open_co_wrt_co_rec k u t = t) /\
  (forall t, dgr_constraint n m t -> forall k u, m <= k -> open_constraint_wrt_co_rec k u t = t).
Proof.
  apply dgr_mutind; intros; simpl; try infra1_varb;
    first [ reflexivity | (exfalso; lia) | (f_equal; eauto with infra1) ].
Qed.

(** ------------------------------------------------------------------ *)
(** ** Opening lowers the degree *)
Lemma dgr_open_wrt_tm_rec_mut :
  forall n m,
  (forall t, dgr_tm n m t -> forall k u, n = S k -> dgr_tm k m u -> dgr_tm k m (open_tm_wrt_tm_rec k u t)) /\
  (forall t, dgr_brs n m t -> forall k u, n = S k -> dgr_tm k m u -> dgr_brs k m (open_brs_wrt_tm_rec k u t)) /\
  (forall t, dgr_co n m t -> forall k u, n = S k -> dgr_tm k m u -> dgr_co k m (open_co_wrt_tm_rec k u t)) /\
  (forall t, dgr_constraint n m t -> forall k u, n = S k -> dgr_tm k m u -> dgr_constraint k m (open_constraint_wrt_tm_rec k u t)).
Proof.
  apply dgr_mutind; intros; simpl; try infra1_varb; try (exfalso; lia);
    try (constructor; eauto 8 with infra1; fail); eauto 8 with infra1.
Qed.

Lemma dgr_open_wrt_co_rec_mut :
  forall n m,
  (forall t, dgr_tm n m t -> forall k u, m = S k -> dgr_co n k u -> dgr_tm n k (open_tm_wrt_co_rec k u t)) /\
  (forall t, dgr_brs n m t -> forall k u, m = S k -> dgr_co n k u -> dgr_brs n k (open_brs_wrt_co_rec k u t)) /\
  (forall t, dgr_co n m t -> forall k u, m = S k -> dgr_co n k u -> dgr_co n k (open_co_wrt_co_rec k u t)) /\
  (forall t, dgr_constraint n m t -> forall k u, m = S k -> dgr_co n k u -> dgr_constraint n k (open_constraint_wrt_co_rec k u t)).
Proof.
  apply dgr_mutind; intros; simpl; try infra1_varb; try (exfalso; lia);
    try (constructor; eauto 8 with infra1; fail); eauto 8 with infra1.
Qed.

(** ------------------------------------------------------------------ *)
(** ** Opening by a variable: the degree of the body is one more *)
Ltac infra1_varb_h :=
  match goal with H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?] end.

Ltac infra1_inv :=
  match goal with
  | H : dgr_tm _ _ ?t |- _ => tryif is_var t then fail else (inversion H; subst; clear H)
  | H : dgr_brs _ _ ?t |- _ => tryif is_var t then fail else (inversion H; subst; clear H)
  | H : dgr_co _ _ ?t |- _ => tryif is_var t then fail else (inversion H; subst; clear H)
  | H : dgr_constraint _ _ ?t |- _ => tryif is_var t then fail else (inversion H; subst; clear H)
  end.

Lemma dgr_open_var_tm_inv_mut :
  (forall t n m k x, dgr_tm n m (open_tm_wrt_tm_rec k (a_Var_f x) t) -> k <= n -> dgr_tm (S n) m t) /\
  (forall t n m k x, dgr_brs n m (open_brs_wrt_tm_rec k (a_Var_f x) t) -> k <= n -> dgr_brs (S n) m t) /\
  (forall t n m k x, dgr_co n m (open_co_wrt_tm_rec k (a_Var_f x) t) -> k <= n -> dgr_co (S n) m t) /\
  (forall t n m k x, dgr_constraint n m (open_constraint_wrt_tm_rec k (a_Var_f x) t) -> k <= n -> dgr_constraint (S n) m t).
Proof.
  apply tm_mutind; intros; simpl in *; try infra1_varb_h; infra1_inv;
    constructor; try lia; eauto with infra1.
Qed.

Lemma dgr_open_var_co_inv_mut :
  (forall t n m k x, dgr_tm n m (open_tm_wrt_co_rec k (g_Var_f x) t) -> k <= m -> dgr_tm n (S m) t) /\
  (forall t n m k x, dgr_brs n m (open_brs_wrt_co_rec k (g_Var_f x) t) -> k <= m -> dgr_brs n (S m) t) /\
  (forall t n m k x, dgr_co n m (open_co_wrt_co_rec k (g_Var_f x) t) -> k <= m -> dgr_co n (S m) t) /\
  (forall t n m k x, dgr_constraint n m (open_constraint_wrt_co_rec k (g_Var_f x) t) -> k <= m -> dgr_constraint n (S m) t).
Proof.
  apply tm_mutind; intros; simpl in *; try infra1_varb_h; infra1_inv;
    constructor; try lia; eauto with infra1.
Qed.

(** ------------------------------------------------------------------ *)
(** ** Opening by a variable preserves size *)
Ltac infra1_rw_ihs := repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H end.

Lemma sz_open_wrt_tm_rec_var_mut :
  (forall t k x, sz_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_brs (open_brs_wrt_tm_rec k (a_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_co (open_co_wrt_tm_rec k (a_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) t) = sz_constraint t).
Proof.
  apply tm_mutind; intros; simpl; try infra1_varb; simpl; infra1_rw_ihs; reflexivity.
Qed.

Lemma sz_open_wrt_co_rec_var_mut :
  (forall t k x, sz_tm (open_tm_wrt_co_rec k (g_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_brs (open_brs_wrt_co_rec k (g_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_co (open_co_wrt_co_rec k (g_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_constraint (open_constraint_wrt_co_rec k (g_Var_f x) t) = sz_constraint t).
Proof.
  apply tm_mutind; intros; simpl; try infra1_varb; simpl; infra1_rw_ihs; reflexivity.
Qed.

Lemma sz_tm_open_tm_wrt_tm_var : forall b x, sz_tm (open_tm_wrt_tm b (a_Var_f x)) = sz_tm b.
Proof. intros; exact (proj1 sz_open_wrt_tm_rec_var_mut b 0 x). Qed.
Lemma sz_co_open_co_wrt_tm_var : forall b x, sz_co (open_co_wrt_tm b (a_Var_f x)) = sz_co b.
Proof. intros; exact (proj1 (proj2 (proj2 sz_open_wrt_tm_rec_var_mut)) b 0 x). Qed.
Lemma sz_tm_open_tm_wrt_co_var : forall b x, sz_tm (open_tm_wrt_co b (g_Var_f x)) = sz_tm b.
Proof. intros; exact (proj1 sz_open_wrt_co_rec_var_mut b 0 x). Qed.
Lemma sz_co_open_co_wrt_co_var : forall b x, sz_co (open_co_wrt_co b (g_Var_f x)) = sz_co b.
Proof. intros; exact (proj1 (proj2 (proj2 sz_open_wrt_co_rec_var_mut)) b 0 x). Qed.
Hint Rewrite sz_tm_open_tm_wrt_tm_var sz_co_open_co_wrt_tm_var sz_tm_open_tm_wrt_co_var sz_co_open_co_wrt_co_var : infra1_sz.

(** ------------------------------------------------------------------ *)
(** ** Corollaries at degree 0 *)
Lemma dgr_tm_open_tm_wrt_tm0 : forall b u, dgr_tm 1 0 b -> dgr_tm 0 0 u -> dgr_tm 0 0 (open_tm_wrt_tm b u).
Proof. intros; exact (proj1 (dgr_open_wrt_tm_rec_mut 1 0) b H 0 u eq_refl H0). Qed.
Lemma dgr_tm_open_tm_wrt_co0 : forall b u, dgr_tm 0 1 b -> dgr_co 0 0 u -> dgr_tm 0 0 (open_tm_wrt_co b u).
Proof. intros; exact (proj1 (dgr_open_wrt_co_rec_mut 0 1) b H 0 u eq_refl H0). Qed.
Lemma dgr_co_open_co_wrt_tm0 : forall b u, dgr_co 1 0 b -> dgr_tm 0 0 u -> dgr_co 0 0 (open_co_wrt_tm b u).
Proof. intros; exact (proj1 (proj2 (proj2 (dgr_open_wrt_tm_rec_mut 1 0))) b H 0 u eq_refl H0). Qed.
Lemma dgr_co_open_co_wrt_co0 : forall b u, dgr_co 0 1 b -> dgr_co 0 0 u -> dgr_co 0 0 (open_co_wrt_co b u).
Proof. intros; exact (proj1 (proj2 (proj2 (dgr_open_wrt_co_rec_mut 0 1))) b H 0 u eq_refl H0). Qed.
Lemma dgr_tm_open_tm_wrt_tm0_inv : forall b x, dgr_tm 0 0 (open_tm_wrt_tm b (a_Var_f x)) -> dgr_tm 1 0 b.
Proof. intros; exact (proj1 dgr_open_var_tm_inv_mut b 0 0 0 x H (le_n 0)). Qed.
Lemma dgr_tm_open_tm_wrt_co0_inv : forall b x, dgr_tm 0 0 (open_tm_wrt_co b (g_Var_f x)) -> dgr_tm 0 1 b.
Proof. intros; exact (proj1 dgr_open_var_co_inv_mut b 0 0 0 x H (le_n 0)). Qed.
Lemma dgr_co_open_co_wrt_tm0_inv : forall b x, dgr_co 0 0 (open_co_wrt_tm b (a_Var_f x)) -> dgr_co 1 0 b.
Proof. intros; exact (proj1 (proj2 (proj2 dgr_open_var_tm_inv_mut)) b 0 0 0 x H (le_n 0)). Qed.
Lemma dgr_co_open_co_wrt_co0_inv : forall b x, dgr_co 0 0 (open_co_wrt_co b (g_Var_f x)) -> dgr_co 0 1 b.
Proof. intros; exact (proj1 (proj2 (proj2 dgr_open_var_co_inv_mut)) b 0 0 0 x H (le_n 0)). Qed.

(** ------------------------------------------------------------------ *)
(** ** lc implies degree 0 *)
Definition infra1_atom : atom := proj1_sig (atom_fresh empty).

Lemma lc_dgr_mut :
  (forall t, lc_tm t -> dgr_tm 0 0 t) /\
  (forall t, lc_brs t -> dgr_brs 0 0 t) /\
  (forall t, lc_co t -> dgr_co 0 0 t) /\
  (forall t, lc_constraint t -> dgr_constraint 0 0 t).
Proof.
  apply lc_mutind; intros; constructor; auto;
    first [ apply (dgr_tm_open_tm_wrt_tm0_inv _ infra1_atom); eauto
          | apply (dgr_tm_open_tm_wrt_co0_inv _ infra1_atom); eauto
          | apply (dgr_co_open_co_wrt_tm0_inv _ infra1_atom); eauto
          | apply (dgr_co_open_co_wrt_co0_inv _ infra1_atom); eauto ].
Qed.
Lemma lc_tm_dgr : forall t, lc_tm t -> dgr_tm 0 0 t. Proof. exact (proj1 lc_dgr_mut). Qed.
Lemma lc_brs_dgr : forall t, lc_brs t -> dgr_brs 0 0 t. Proof. exact (proj1 (proj2 lc_dgr_mut)). Qed.
Lemma lc_co_dgr : forall t, lc_co t -> dgr_co 0 0 t. Proof. exact (proj1 (proj2 (proj2 lc_dgr_mut))). Qed.
Lemma lc_constraint_dgr : forall t, lc_constraint t -> dgr_constraint 0 0 t. Proof. exact (proj2 (proj2 (proj2 lc_dgr_mut))). Qed.

(** ------------------------------------------------------------------ *)
(** ** degree 0 implies lc (by induction on size) *)
Lemma dgr_lc_sz_mut : forall s,
  (forall t, sz_tm t < s -> dgr_tm 0 0 t -> lc_tm t) /\
  (forall t, sz_brs t < s -> dgr_brs 0 0 t -> lc_brs t) /\
  (forall t, sz_co t < s -> dgr_co 0 0 t -> lc_co t) /\
  (forall t, sz_constraint t < s -> dgr_constraint 0 0 t -> lc_constraint t).
Proof.
  induction s as [|s IH].
  - repeat split; intros; lia.
  - destruct IH as [IHt [IHb [IHg IHp]]].
    repeat split; intros t Hs Hd; destruct t; inversion Hd; subst; simpl in Hs;
      try (exfalso; lia; fail);
      constructor.
    all: try (first [ apply IHt | apply IHb | apply IHg | apply IHp ]; [ lia | assumption ]; fail).
    all: intro x;
      first [ apply IHt | apply IHb | apply IHg | apply IHp ];
      [ autorewrite with infra1_sz; lia
      | first [ apply dgr_tm_open_tm_wrt_tm0 | apply dgr_tm_open_tm_wrt_co0
              | apply dgr_co_open_co_wrt_tm0 | apply dgr_co_open_co_wrt_co0 ]; auto with infra1 ].
Qed.
Lemma dgr_tm_lc : forall t, dgr_tm 0 0 t -> lc_tm t.
Proof. intros t H; exact (proj1 (dgr_lc_sz_mut (S (sz_tm t))) t (le_n _) H). Qed.
Lemma dgr_brs_lc : forall t, dgr_brs 0 0 t -> lc_brs t.
Proof. intros t H; exact (proj1 (proj2 (dgr_lc_sz_mut (S (sz_brs t)))) t (le_n _) H). Qed.
Lemma dgr_co_lc : forall t, dgr_co 0 0 t -> lc_co t.
Proof. intros t H; exact (proj1 (proj2 (proj2 (dgr_lc_sz_mut (S (sz_co t))))) t (le_n _) H). Qed.
Lemma dgr_constraint_lc : forall t, dgr_constraint 0 0 t -> lc_constraint t.
Proof. intros t H; exact (proj2 (proj2 (proj2 (dgr_lc_sz_mut (S (sz_constraint t)))))  t (le_n _) H). Qed.

(** ------------------------------------------------------------------ *)
(** ** Opening an lc term is the identity (all sorts) *)
Lemma open_tm_wrt_tm_rec_lc : forall t, lc_tm t -> forall k u, open_tm_wrt_tm_rec k u t = t.
Proof. intros t H k u; exact (proj1 (open_wrt_tm_rec_dgr_mut 0 0) t (lc_tm_dgr _ H) k u (Nat.le_0_l k)). Qed.
Lemma open_tm_wrt_co_rec_lc : forall t, lc_tm t -> forall k u, open_tm_wrt_co_rec k u t = t.
Proof. intros t H k u; exact (proj1 (open_wrt_co_rec_dgr_mut 0 0) t (lc_tm_dgr _ H) k u (Nat.le_0_l k)). Qed.
Lemma open_co_wrt_tm_rec_lc : forall t, lc_co t -> forall k u, open_co_wrt_tm_rec k u t = t.
Proof. intros t H k u; exact (proj1 (proj2 (proj2 (open_wrt_tm_rec_dgr_mut 0 0))) t (lc_co_dgr _ H) k u (Nat.le_0_l k)). Qed.
Lemma open_co_wrt_co_rec_lc : forall t, lc_co t -> forall k u, open_co_wrt_co_rec k u t = t.
Proof. intros t H k u; exact (proj1 (proj2 (proj2 (open_wrt_co_rec_dgr_mut 0 0))) t (lc_co_dgr _ H) k u (Nat.le_0_l k)). Qed.

(** ------------------------------------------------------------------ *)
(** ** Substitution commutes with opening, generalized *)
Lemma tm_subst_open_wrt_tm_rec_mut : forall a x, lc_tm a ->
  (forall t k c, tm_subst_tm_tm a x (open_tm_wrt_tm_rec k c t) = open_tm_wrt_tm_rec k (tm_subst_tm_tm a x c) (tm_subst_tm_tm a x t)) /\
  (forall t k c, tm_subst_tm_brs a x (open_brs_wrt_tm_rec k c t) = open_brs_wrt_tm_rec k (tm_subst_tm_tm a x c) (tm_subst_tm_brs a x t)) /\
  (forall t k c, tm_subst_tm_co a x (open_co_wrt_tm_rec k c t) = open_co_wrt_tm_rec k (tm_subst_tm_tm a x c) (tm_subst_tm_co a x t)) /\
  (forall t k c, tm_subst_tm_constraint a x (open_constraint_wrt_tm_rec k c t) = open_constraint_wrt_tm_rec k (tm_subst_tm_tm a x c) (tm_subst_tm_constraint a x t)).
Proof.
  intros a x Ha. apply tm_mutind; intros; simpl; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity
          | (symmetry; apply open_tm_wrt_tm_rec_lc; assumption)
          | (f_equal; auto) ].
Qed.

Lemma tm_subst_open_wrt_co_rec_mut : forall a x, lc_tm a ->
  (forall t k c, tm_subst_tm_tm a x (open_tm_wrt_co_rec k c t) = open_tm_wrt_co_rec k (tm_subst_tm_co a x c) (tm_subst_tm_tm a x t)) /\
  (forall t k c, tm_subst_tm_brs a x (open_brs_wrt_co_rec k c t) = open_brs_wrt_co_rec k (tm_subst_tm_co a x c) (tm_subst_tm_brs a x t)) /\
  (forall t k c, tm_subst_tm_co a x (open_co_wrt_co_rec k c t) = open_co_wrt_co_rec k (tm_subst_tm_co a x c) (tm_subst_tm_co a x t)) /\
  (forall t k c, tm_subst_tm_constraint a x (open_constraint_wrt_co_rec k c t) = open_constraint_wrt_co_rec k (tm_subst_tm_co a x c) (tm_subst_tm_constraint a x t)).
Proof.
  intros a x Ha. apply tm_mutind; intros; simpl; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity
          | (symmetry; apply open_tm_wrt_co_rec_lc; assumption)
          | (f_equal; auto) ].
Qed.

Lemma co_subst_open_wrt_tm_rec_mut : forall g c, lc_co g ->
  (forall t k a, co_subst_co_tm g c (open_tm_wrt_tm_rec k a t) = open_tm_wrt_tm_rec k (co_subst_co_tm g c a) (co_subst_co_tm g c t)) /\
  (forall t k a, co_subst_co_brs g c (open_brs_wrt_tm_rec k a t) = open_brs_wrt_tm_rec k (co_subst_co_tm g c a) (co_subst_co_brs g c t)) /\
  (forall t k a, co_subst_co_co g c (open_co_wrt_tm_rec k a t) = open_co_wrt_tm_rec k (co_subst_co_tm g c a) (co_subst_co_co g c t)) /\
  (forall t k a, co_subst_co_constraint g c (open_constraint_wrt_tm_rec k a t) = open_constraint_wrt_tm_rec k (co_subst_co_tm g c a) (co_subst_co_constraint g c t)).
Proof.
  intros g c Hg. apply tm_mutind; intros; simpl; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity
          | (symmetry; apply open_co_wrt_tm_rec_lc; assumption)
          | (f_equal; auto) ].
Qed.

Lemma co_subst_open_wrt_co_rec_mut : forall g c, lc_co g ->
  (forall t k h, co_subst_co_tm g c (open_tm_wrt_co_rec k h t) = open_tm_wrt_co_rec k (co_subst_co_co g c h) (co_subst_co_tm g c t)) /\
  (forall t k h, co_subst_co_brs g c (open_brs_wrt_co_rec k h t) = open_brs_wrt_co_rec k (co_subst_co_co g c h) (co_subst_co_brs g c t)) /\
  (forall t k h, co_subst_co_co g c (open_co_wrt_co_rec k h t) = open_co_wrt_co_rec k (co_subst_co_co g c h) (co_subst_co_co g c t)) /\
  (forall t k h, co_subst_co_constraint g c (open_constraint_wrt_co_rec k h t) = open_constraint_wrt_co_rec k (co_subst_co_co g c h) (co_subst_co_constraint g c t)).
Proof.
  intros g c Hg. apply tm_mutind; intros; simpl; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity
          | (symmetry; apply open_co_wrt_co_rec_lc; assumption)
          | (f_equal; auto) ].
Qed.

(** ------------------------------------------------------------------ *)
(** ** Substitution introduction, generalized *)
Lemma tm_subst_intro_rec_mut : forall x a,
  (forall t k, x `notin` fv_tm_tm_tm t -> open_tm_wrt_tm_rec k a t = tm_subst_tm_tm a x (open_tm_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t k, x `notin` fv_tm_tm_brs t -> open_brs_wrt_tm_rec k a t = tm_subst_tm_brs a x (open_brs_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t k, x `notin` fv_tm_tm_co t -> open_co_wrt_tm_rec k a t = tm_subst_tm_co a x (open_co_wrt_tm_rec k (a_Var_f x) t)) /\
  (forall t k, x `notin` fv_tm_tm_constraint t -> open_constraint_wrt_tm_rec k a t = tm_subst_tm_constraint a x (open_constraint_wrt_tm_rec k (a_Var_f x) t)).
Proof.
  intros x a. apply tm_mutind; intros; simpl in *; destruct_notin; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    first [ reflexivity | congruence | (exfalso; fsetdec) | (f_equal; auto) ].
Qed.

Lemma co_subst_intro_rec_mut : forall c g,
  (forall t k, c `notin` fv_co_co_tm t -> open_tm_wrt_co_rec k g t = co_subst_co_tm g c (open_tm_wrt_co_rec k (g_Var_f c) t)) /\
  (forall t k, c `notin` fv_co_co_brs t -> open_brs_wrt_co_rec k g t = co_subst_co_brs g c (open_brs_wrt_co_rec k (g_Var_f c) t)) /\
  (forall t k, c `notin` fv_co_co_co t -> open_co_wrt_co_rec k g t = co_subst_co_co g c (open_co_wrt_co_rec k (g_Var_f c) t)) /\
  (forall t k, c `notin` fv_co_co_constraint t -> open_constraint_wrt_co_rec k g t = co_subst_co_constraint g c (open_constraint_wrt_co_rec k (g_Var_f c) t)).
Proof.
  intros c g. apply tm_mutind; intros; simpl in *; destruct_notin; try infra1_varb; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    first [ reflexivity | congruence | (exfalso; fsetdec) | (f_equal; auto) ].
Qed.

(** ------------------------------------------------------------------ *)
(** ** Free variables of openings, generalized *)
Ltac infra1_fv_ihs k :=
  repeat match goal with
         | H : forall k0, _ |- _ => 
           let H1 := fresh in pose proof (H k) as H1;
           let H2 := fresh in pose proof (H (S k)) as H2; clear H
         end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma fv_tm_open_wrt_tm_rec_mut : forall u,
  (forall t k, fv_tm_tm_tm (open_tm_wrt_tm_rec k u t) [<=] fv_tm_tm_tm t \u fv_tm_tm_tm u /\ fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k u t)) /\
  (forall t k, fv_tm_tm_brs (open_brs_wrt_tm_rec k u t) [<=] fv_tm_tm_brs t \u fv_tm_tm_tm u /\ fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k, fv_tm_tm_co (open_co_wrt_tm_rec k u t) [<=] fv_tm_tm_co t \u fv_tm_tm_tm u /\ fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k u t)) /\
  (forall t k, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_tm u /\ fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k u t)).
Proof.
  intros u. apply tm_mutind; intros; simpl; try infra1_varb; simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

Lemma fv_co_open_wrt_tm_rec_mut : forall u,
  (forall t k, fv_co_co_tm (open_tm_wrt_tm_rec k u t) [<=] fv_co_co_tm t \u fv_co_co_tm u /\ fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_tm_rec k u t)) /\
  (forall t k, fv_co_co_brs (open_brs_wrt_tm_rec k u t) [<=] fv_co_co_brs t \u fv_co_co_tm u /\ fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_tm_rec k u t)) /\
  (forall t k, fv_co_co_co (open_co_wrt_tm_rec k u t) [<=] fv_co_co_co t \u fv_co_co_tm u /\ fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_tm_rec k u t)) /\
  (forall t k, fv_co_co_constraint (open_constraint_wrt_tm_rec k u t) [<=] fv_co_co_constraint t \u fv_co_co_tm u /\ fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_tm_rec k u t)).
Proof.
  intros u. apply tm_mutind; intros; simpl; try infra1_varb; simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

Lemma fv_tm_open_wrt_co_rec_mut : forall u,
  (forall t k, fv_tm_tm_tm (open_tm_wrt_co_rec k u t) [<=] fv_tm_tm_tm t \u fv_tm_tm_co u /\ fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k u t)) /\
  (forall t k, fv_tm_tm_brs (open_brs_wrt_co_rec k u t) [<=] fv_tm_tm_brs t \u fv_tm_tm_co u /\ fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k u t)) /\
  (forall t k, fv_tm_tm_co (open_co_wrt_co_rec k u t) [<=] fv_tm_tm_co t \u fv_tm_tm_co u /\ fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k u t)) /\
  (forall t k, fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_co u /\ fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k u t)).
Proof.
  intros u. apply tm_mutind; intros; simpl; try infra1_varb; simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

Lemma fv_co_open_wrt_co_rec_mut : forall u,
  (forall t k, fv_co_co_tm (open_tm_wrt_co_rec k u t) [<=] fv_co_co_tm t \u fv_co_co_co u /\ fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_co_rec k u t)) /\
  (forall t k, fv_co_co_brs (open_brs_wrt_co_rec k u t) [<=] fv_co_co_brs t \u fv_co_co_co u /\ fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_co_rec k u t)) /\
  (forall t k, fv_co_co_co (open_co_wrt_co_rec k u t) [<=] fv_co_co_co t \u fv_co_co_co u /\ fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_co_rec k u t)) /\
  (forall t k, fv_co_co_constraint (open_constraint_wrt_co_rec k u t) [<=] fv_co_co_constraint t \u fv_co_co_co u /\ fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_co_rec k u t)).
Proof.
  intros u. apply tm_mutind; intros; simpl; try infra1_varb; simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

(** ------------------------------------------------------------------ *)
(** ** Free variables of substitutions, generalized *)
Ltac infra1_fv_subst_tac :=
  intros; simpl;
  try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
  subst; simpl;
  repeat match goal with H : _ [<=] _ |- _ => revert H end;
  intros; fsetdec.

Lemma fv_tm_tm_subst_mut : forall a x,
  (forall t, fv_tm_tm_tm (tm_subst_tm_tm a x t) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_tm t)) /\
  (forall t, fv_tm_tm_brs (tm_subst_tm_brs a x t) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_brs t)) /\
  (forall t, fv_tm_tm_co (tm_subst_tm_co a x t) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_co t)) /\
  (forall t, fv_tm_tm_constraint (tm_subst_tm_constraint a x t) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_constraint t)).
Proof.
  intros a x. apply tm_mutind; infra1_fv_subst_tac.
Qed.

Lemma fv_co_tm_subst_mut : forall a x,
  (forall t, fv_co_co_tm (tm_subst_tm_tm a x t) [<=] fv_co_co_tm a \u fv_co_co_tm t) /\
  (forall t, fv_co_co_brs (tm_subst_tm_brs a x t) [<=] fv_co_co_tm a \u fv_co_co_brs t) /\
  (forall t, fv_co_co_co (tm_subst_tm_co a x t) [<=] fv_co_co_tm a \u fv_co_co_co t) /\
  (forall t, fv_co_co_constraint (tm_subst_tm_constraint a x t) [<=] fv_co_co_tm a \u fv_co_co_constraint t).
Proof.
  intros a x. apply tm_mutind; infra1_fv_subst_tac.
Qed.

Lemma fv_tm_co_subst_mut : forall g c,
  (forall t, fv_tm_tm_tm (co_subst_co_tm g c t) [<=] fv_tm_tm_co g \u fv_tm_tm_tm t) /\
  (forall t, fv_tm_tm_brs (co_subst_co_brs g c t) [<=] fv_tm_tm_co g \u fv_tm_tm_brs t) /\
  (forall t, fv_tm_tm_co (co_subst_co_co g c t) [<=] fv_tm_tm_co g \u fv_tm_tm_co t) /\
  (forall t, fv_tm_tm_constraint (co_subst_co_constraint g c t) [<=] fv_tm_tm_co g \u fv_tm_tm_constraint t).
Proof.
  intros g c. apply tm_mutind; infra1_fv_subst_tac.
Qed.

Lemma fv_co_co_subst_mut : forall g c,
  (forall t, fv_co_co_tm (co_subst_co_tm g c t) [<=] fv_co_co_co g \u remove c (fv_co_co_tm t)) /\
  (forall t, fv_co_co_brs (co_subst_co_brs g c t) [<=] fv_co_co_co g \u remove c (fv_co_co_brs t)) /\
  (forall t, fv_co_co_co (co_subst_co_co g c t) [<=] fv_co_co_co g \u remove c (fv_co_co_co t)) /\
  (forall t, fv_co_co_constraint (co_subst_co_constraint g c t) [<=] fv_co_co_co g \u remove c (fv_co_co_constraint t)).
Proof.
  intros g c. apply tm_mutind; infra1_fv_subst_tac.
Qed.

(** ------------------------------------------------------------------ *)
(** ** Substitution preserves degrees *)
Lemma dgr_tm_subst_mut : forall n m,
  (forall t, dgr_tm n m t -> forall a x, dgr_tm n m a -> dgr_tm n m (tm_subst_tm_tm a x t)) /\
  (forall t, dgr_brs n m t -> forall a x, dgr_tm n m a -> dgr_brs n m (tm_subst_tm_brs a x t)) /\
  (forall t, dgr_co n m t -> forall a x, dgr_tm n m a -> dgr_co n m (tm_subst_tm_co a x t)) /\
  (forall t, dgr_constraint n m t -> forall a x, dgr_tm n m a -> dgr_constraint n m (tm_subst_tm_constraint a x t)).
Proof.
  apply dgr_mutind; intros; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    try (constructor; eauto 8 with infra1; fail); eauto 8 with infra1.
Qed.

Lemma dgr_co_subst_mut : forall n m,
  (forall t, dgr_tm n m t -> forall g c, dgr_co n m g -> dgr_tm n m (co_subst_co_tm g c t)) /\
  (forall t, dgr_brs n m t -> forall g c, dgr_co n m g -> dgr_brs n m (co_subst_co_brs g c t)) /\
  (forall t, dgr_co n m t -> forall g c, dgr_co n m g -> dgr_co n m (co_subst_co_co g c t)) /\
  (forall t, dgr_constraint n m t -> forall g c, dgr_co n m g -> dgr_constraint n m (co_subst_co_constraint g c t)).
Proof.
  apply dgr_mutind; intros; simpl;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    try (constructor; eauto 8 with infra1; fail); eauto 8 with infra1.
Qed.

(** ------------------------------------------------------------------ *)
(** ** Closing: properties of the close functions *)
Lemma close_wrt_tm_rec_fv_mut : forall z,
  (forall t k, fv_tm_tm_tm (close_tm_wrt_tm_rec k z t) [<=] remove z (fv_tm_tm_tm t) /\ fv_co_co_tm (close_tm_wrt_tm_rec k z t) [<=] fv_co_co_tm t) /\
  (forall t k, fv_tm_tm_brs (close_brs_wrt_tm_rec k z t) [<=] remove z (fv_tm_tm_brs t) /\ fv_co_co_brs (close_brs_wrt_tm_rec k z t) [<=] fv_co_co_brs t) /\
  (forall t k, fv_tm_tm_co (close_co_wrt_tm_rec k z t) [<=] remove z (fv_tm_tm_co t) /\ fv_co_co_co (close_co_wrt_tm_rec k z t) [<=] fv_co_co_co t) /\
  (forall t k, fv_tm_tm_constraint (close_constraint_wrt_tm_rec k z t) [<=] remove z (fv_tm_tm_constraint t) /\ fv_co_co_constraint (close_constraint_wrt_tm_rec k z t) [<=] fv_co_co_constraint t).
Proof.
  intros z. apply tm_mutind; intros; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

Lemma close_wrt_co_rec_fv_mut : forall z,
  (forall t k, fv_tm_tm_tm (close_tm_wrt_co_rec k z t) [<=] fv_tm_tm_tm t /\ fv_co_co_tm (close_tm_wrt_co_rec k z t) [<=] remove z (fv_co_co_tm t)) /\
  (forall t k, fv_tm_tm_brs (close_brs_wrt_co_rec k z t) [<=] fv_tm_tm_brs t /\ fv_co_co_brs (close_brs_wrt_co_rec k z t) [<=] remove z (fv_co_co_brs t)) /\
  (forall t k, fv_tm_tm_co (close_co_wrt_co_rec k z t) [<=] fv_tm_tm_co t /\ fv_co_co_co (close_co_wrt_co_rec k z t) [<=] remove z (fv_co_co_co t)) /\
  (forall t k, fv_tm_tm_constraint (close_constraint_wrt_co_rec k z t) [<=] fv_tm_tm_constraint t /\ fv_co_co_constraint (close_constraint_wrt_co_rec k z t) [<=] remove z (fv_co_co_constraint t)).
Proof.
  intros z. apply tm_mutind; intros; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl; try (split; fsetdec; fail);
    infra1_fv_ihs k; split; fsetdec.
Qed.

Lemma open_close_wrt_tm_rec_mut : forall z n m,
  (forall t, dgr_tm n m t -> forall k, n <= k -> open_tm_wrt_tm_rec k (a_Var_f z) (close_tm_wrt_tm_rec k z t) = t) /\
  (forall t, dgr_brs n m t -> forall k, n <= k -> open_brs_wrt_tm_rec k (a_Var_f z) (close_brs_wrt_tm_rec k z t) = t) /\
  (forall t, dgr_co n m t -> forall k, n <= k -> open_co_wrt_tm_rec k (a_Var_f z) (close_co_wrt_tm_rec k z t) = t) /\
  (forall t, dgr_constraint n m t -> forall k, n <= k -> open_constraint_wrt_tm_rec k (a_Var_f z) (close_constraint_wrt_tm_rec k z t) = t).
Proof.
  intros z. apply dgr_mutind; intros; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl; try infra1_varb;
    first [ reflexivity | (exfalso; lia) | congruence | (f_equal; eauto with infra1) ].
Qed.

Lemma open_close_wrt_co_rec_mut : forall z n m,
  (forall t, dgr_tm n m t -> forall k, m <= k -> open_tm_wrt_co_rec k (g_Var_f z) (close_tm_wrt_co_rec k z t) = t) /\
  (forall t, dgr_brs n m t -> forall k, m <= k -> open_brs_wrt_co_rec k (g_Var_f z) (close_brs_wrt_co_rec k z t) = t) /\
  (forall t, dgr_co n m t -> forall k, m <= k -> open_co_wrt_co_rec k (g_Var_f z) (close_co_wrt_co_rec k z t) = t) /\
  (forall t, dgr_constraint n m t -> forall k, m <= k -> open_constraint_wrt_co_rec k (g_Var_f z) (close_constraint_wrt_co_rec k z t) = t).
Proof.
  intros z. apply dgr_mutind; intros; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl; try infra1_varb;
    first [ reflexivity | (exfalso; lia) | congruence | (f_equal; eauto with infra1) ].
Qed.

Lemma close_open_wrt_tm_rec_mut : forall z,
  (forall t k, z `notin` fv_tm_tm_tm t -> close_tm_wrt_tm_rec k z (open_tm_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_tm_tm_brs t -> close_brs_wrt_tm_rec k z (open_brs_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_tm_tm_co t -> close_co_wrt_tm_rec k z (open_co_wrt_tm_rec k (a_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_tm_tm_constraint t -> close_constraint_wrt_tm_rec k z (open_constraint_wrt_tm_rec k (a_Var_f z) t) = t).
Proof.
  intros z. apply tm_mutind; intros; simpl in *; destruct_notin; try infra1_varb; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity | (exfalso; lia) | congruence | (exfalso; fsetdec) | (f_equal; lia) | (f_equal; auto) ].
Qed.

Lemma close_open_wrt_co_rec_mut : forall z,
  (forall t k, z `notin` fv_co_co_tm t -> close_tm_wrt_co_rec k z (open_tm_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_co_co_brs t -> close_brs_wrt_co_rec k z (open_brs_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_co_co_co t -> close_co_wrt_co_rec k z (open_co_wrt_co_rec k (g_Var_f z) t) = t) /\
  (forall t k, z `notin` fv_co_co_constraint t -> close_constraint_wrt_co_rec k z (open_constraint_wrt_co_rec k (g_Var_f z) t) = t).
Proof.
  intros z. apply tm_mutind; intros; simpl in *; destruct_notin; try infra1_varb; simpl;
    repeat (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    simpl;
    first [ reflexivity | (exfalso; lia) | congruence | (exfalso; fsetdec) | (f_equal; lia) | (f_equal; auto) ].
Qed.
(** ------------------------------------------------------------------ *)
(** * Substitution: freshness *)
Lemma infra1_fresh_eq_mut : forall a x,
  (forall b, x `notin` fv_tm_tm_tm b -> tm_subst_tm_tm a x b = b) /\
  (forall b, x `notin` fv_tm_tm_brs b -> tm_subst_tm_brs a x b = b) /\
  (forall b, x `notin` fv_tm_tm_co b -> tm_subst_tm_co a x b = b) /\
  (forall b, x `notin` fv_tm_tm_constraint b -> tm_subst_tm_constraint a x b = b).
Proof.
  intros a x. apply tm_mutind; intros; simpl in *; destruct_notin;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    first [ reflexivity | (exfalso; fsetdec) | (f_equal; auto) ].
Qed.
Lemma infra1_co_fresh_eq_mut : forall g c,
  (forall b, c `notin` fv_co_co_tm b -> co_subst_co_tm g c b = b) /\
  (forall b, c `notin` fv_co_co_brs b -> co_subst_co_brs g c b = b) /\
  (forall b, c `notin` fv_co_co_co b -> co_subst_co_co g c b = b) /\
  (forall b, c `notin` fv_co_co_constraint b -> co_subst_co_constraint g c b = b).
Proof.
  intros a x. apply tm_mutind; intros; simpl in *; destruct_notin;
    try (match goal with |- context [if ?c0 then _ else _] => destruct c0 end);
    first [ reflexivity | (exfalso; fsetdec) | (f_equal; auto) ].
Qed.

Lemma tm_subst_tm_tm_fresh_eq : forall a x b, x `notin` fv_tm_tm_tm b -> tm_subst_tm_tm a x b = b.
Proof. intros a x b; exact (proj1 (infra1_fresh_eq_mut a x) b). Qed.
Lemma tm_subst_tm_co_fresh_eq : forall a x g, x `notin` fv_tm_tm_co g -> tm_subst_tm_co a x g = g.
Proof. intros a x b; exact (proj1 (proj2 (proj2 (infra1_fresh_eq_mut a x))) b). Qed.
Lemma tm_subst_tm_constraint_fresh_eq : forall a x p, x `notin` fv_tm_tm_constraint p -> tm_subst_tm_constraint a x p = p.
Proof. intros a x b; exact (proj2 (proj2 (proj2 (infra1_fresh_eq_mut a x))) b). Qed.
Lemma co_subst_co_tm_fresh_eq : forall g c b, c `notin` fv_co_co_tm b -> co_subst_co_tm g c b = b.
Proof. intros a x b; exact (proj1 (infra1_co_fresh_eq_mut a x) b). Qed.
Lemma co_subst_co_co_fresh_eq : forall g c h, c `notin` fv_co_co_co h -> co_subst_co_co g c h = h.
Proof. intros a x b; exact (proj1 (proj2 (proj2 (infra1_co_fresh_eq_mut a x))) b). Qed.
Lemma co_subst_co_constraint_fresh_eq : forall g c p, c `notin` fv_co_co_constraint p -> co_subst_co_constraint g c p = p.
Proof. intros a x b; exact (proj2 (proj2 (proj2 (infra1_co_fresh_eq_mut a x))) b). Qed.

(** ------------------------------------------------------------------ *)
(** * Substitution commutes with opening (substituend locally closed) *)
Lemma tm_subst_tm_tm_open_tm_wrt_tm : forall a x b c, lc_tm a ->
  tm_subst_tm_tm a x (open_tm_wrt_tm b c) = open_tm_wrt_tm (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x c).
Proof. intros; exact (proj1 (tm_subst_open_wrt_tm_rec_mut a x H) b 0 c). Qed.
Lemma tm_subst_tm_tm_open_tm_wrt_co : forall a x b g, lc_tm a ->
  tm_subst_tm_tm a x (open_tm_wrt_co b g) = open_tm_wrt_co (tm_subst_tm_tm a x b) (tm_subst_tm_co a x g).
Proof. intros; exact (proj1 (tm_subst_open_wrt_co_rec_mut a x H) b 0 g). Qed.
Lemma tm_subst_tm_co_open_co_wrt_tm : forall a x g c, lc_tm a ->
  tm_subst_tm_co a x (open_co_wrt_tm g c) = open_co_wrt_tm (tm_subst_tm_co a x g) (tm_subst_tm_tm a x c).
Proof. intros; exact (proj1 (proj2 (proj2 (tm_subst_open_wrt_tm_rec_mut a x H))) g 0 c). Qed.
Lemma tm_subst_tm_co_open_co_wrt_co : forall a x g h, lc_tm a ->
  tm_subst_tm_co a x (open_co_wrt_co g h) = open_co_wrt_co (tm_subst_tm_co a x g) (tm_subst_tm_co a x h).
Proof. intros; exact (proj1 (proj2 (proj2 (tm_subst_open_wrt_co_rec_mut a x H))) g 0 h). Qed.
Lemma co_subst_co_tm_open_tm_wrt_tm : forall g c b a, lc_co g ->
  co_subst_co_tm g c (open_tm_wrt_tm b a) = open_tm_wrt_tm (co_subst_co_tm g c b) (co_subst_co_tm g c a).
Proof. intros; exact (proj1 (co_subst_open_wrt_tm_rec_mut g c H) b 0 a). Qed.
Lemma co_subst_co_tm_open_tm_wrt_co : forall g c b h, lc_co g ->
  co_subst_co_tm g c (open_tm_wrt_co b h) = open_tm_wrt_co (co_subst_co_tm g c b) (co_subst_co_co g c h).
Proof. intros; exact (proj1 (co_subst_open_wrt_co_rec_mut g c H) b 0 h). Qed.
Lemma co_subst_co_co_open_co_wrt_tm : forall g c h a, lc_co g ->
  co_subst_co_co g c (open_co_wrt_tm h a) = open_co_wrt_tm (co_subst_co_co g c h) (co_subst_co_tm g c a).
Proof. intros; exact (proj1 (proj2 (proj2 (co_subst_open_wrt_tm_rec_mut g c H))) h 0 a). Qed.
Lemma co_subst_co_co_open_co_wrt_co : forall g c h k, lc_co g ->
  co_subst_co_co g c (open_co_wrt_co h k) = open_co_wrt_co (co_subst_co_co g c h) (co_subst_co_co g c k).
Proof. intros; exact (proj1 (proj2 (proj2 (co_subst_open_wrt_co_rec_mut g c H))) h 0 k). Qed.

(** substitution of a variable for a variable commutes with opening by a variable (no lc needed
    is NOT claimed; use the lemmas above, with lc of a_Var_f) -- see subst_intro for the main use *)

(** ------------------------------------------------------------------ *)
(** * Substitution introduction: open by term = subst of open by fresh variable *)
Lemma tm_subst_tm_tm_intro : forall x b a, x `notin` fv_tm_tm_tm b -> lc_tm a ->
  open_tm_wrt_tm b a = tm_subst_tm_tm a x (open_tm_wrt_tm b (a_Var_f x)).
Proof. intros x b a H _; exact (proj1 (tm_subst_intro_rec_mut x a) b 0 H). Qed.
Lemma tm_subst_tm_co_intro : forall x g a, x `notin` fv_tm_tm_co g -> lc_tm a ->
  open_co_wrt_tm g a = tm_subst_tm_co a x (open_co_wrt_tm g (a_Var_f x)).
Proof. intros x b a H _; exact (proj1 (proj2 (proj2 (tm_subst_intro_rec_mut x a))) b 0 H). Qed.
Lemma co_subst_co_tm_intro : forall c b g, c `notin` fv_co_co_tm b -> lc_co g ->
  open_tm_wrt_co b g = co_subst_co_tm g c (open_tm_wrt_co b (g_Var_f c)).
Proof. intros x b a H _; exact (proj1 (co_subst_intro_rec_mut x a) b 0 H). Qed.
Lemma co_subst_co_co_intro : forall c h g, c `notin` fv_co_co_co h -> lc_co g ->
  open_co_wrt_co h g = co_subst_co_co g c (open_co_wrt_co h (g_Var_f c)).
Proof. intros x b a H _; exact (proj1 (proj2 (proj2 (co_subst_intro_rec_mut x a))) b 0 H). Qed.

(** ------------------------------------------------------------------ *)
(** * Free variables of substitutions / openings / erasure *)
Lemma fv_tm_tm_tm_tm_subst_tm_tm_tm_upper : forall a x b,
  fv_tm_tm_tm (tm_subst_tm_tm a x b) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_tm b).
Proof. intros a x b; exact (proj1 (fv_tm_tm_subst_mut a x) b). Qed.
Lemma fv_co_co_tm_tm_subst_tm_tm_tm_upper : forall a x b,
  fv_co_co_tm (tm_subst_tm_tm a x b) [<=] fv_co_co_tm a \u fv_co_co_tm b.
Proof. intros a x b; exact (proj1 (fv_co_tm_subst_mut a x) b). Qed.
Lemma fv_tm_tm_tm_co_subst_co_co_tm_upper : forall g c b,
  fv_tm_tm_tm (co_subst_co_tm g c b) [<=] fv_tm_tm_co g \u fv_tm_tm_tm b.
Proof. intros a x b; exact (proj1 (fv_tm_co_subst_mut a x) b). Qed.
Lemma fv_co_co_tm_co_subst_co_co_tm_upper : forall g c b,
  fv_co_co_tm (co_subst_co_tm g c b) [<=] fv_co_co_co g \u remove c (fv_co_co_tm b).
Proof. intros a x b; exact (proj1 (fv_co_co_subst_mut a x) b). Qed.
Lemma fv_tm_tm_tm_open_tm_wrt_tm_upper : forall b a, fv_tm_tm_tm (open_tm_wrt_tm b a) [<=] fv_tm_tm_tm b \u fv_tm_tm_tm a.
Proof. intros b a; exact (proj1 (proj1 (fv_tm_open_wrt_tm_rec_mut a) b 0)). Qed.
Lemma fv_tm_tm_tm_open_tm_wrt_tm_lower : forall b a, fv_tm_tm_tm b [<=] fv_tm_tm_tm (open_tm_wrt_tm b a).
Proof. intros b a; exact (proj2 (proj1 (fv_tm_open_wrt_tm_rec_mut a) b 0)). Qed.
Lemma fv_co_co_tm_open_tm_wrt_tm_upper : forall b a, fv_co_co_tm (open_tm_wrt_tm b a) [<=] fv_co_co_tm b \u fv_co_co_tm a.
Proof. intros b a; exact (proj1 (proj1 (fv_co_open_wrt_tm_rec_mut a) b 0)). Qed.
Lemma fv_co_co_tm_open_tm_wrt_tm_lower : forall b a, fv_co_co_tm b [<=] fv_co_co_tm (open_tm_wrt_tm b a).
Proof. intros b a; exact (proj2 (proj1 (fv_co_open_wrt_tm_rec_mut a) b 0)). Qed.
Lemma fv_tm_tm_tm_open_tm_wrt_co_upper : forall b g, fv_tm_tm_tm (open_tm_wrt_co b g) [<=] fv_tm_tm_tm b \u fv_tm_tm_co g.
Proof. intros b a; exact (proj1 (proj1 (fv_tm_open_wrt_co_rec_mut a) b 0)). Qed.
Lemma fv_tm_tm_tm_open_tm_wrt_co_lower : forall b g, fv_tm_tm_tm b [<=] fv_tm_tm_tm (open_tm_wrt_co b g).
Proof. intros b a; exact (proj2 (proj1 (fv_tm_open_wrt_co_rec_mut a) b 0)). Qed.
Lemma fv_co_co_tm_open_tm_wrt_co_upper : forall b g, fv_co_co_tm (open_tm_wrt_co b g) [<=] fv_co_co_tm b \u fv_co_co_co g.
Proof. intros b a; exact (proj1 (proj1 (fv_co_open_wrt_co_rec_mut a) b 0)). Qed.
Lemma fv_co_co_tm_open_tm_wrt_co_lower : forall b g, fv_co_co_tm b [<=] fv_co_co_tm (open_tm_wrt_co b g).
Proof. intros b a; exact (proj2 (proj1 (fv_co_open_wrt_co_rec_mut a) b 0)). Qed.

(** ------------------------------------------------------------------ *)
(** * Local closure *)
Lemma lc_tm_subst_tm_tm : forall a x b, lc_tm a -> lc_tm b -> lc_tm (tm_subst_tm_tm a x b).
Proof.
  intros; apply dgr_tm_lc; apply (proj1 (dgr_tm_subst_mut 0 0)); apply lc_tm_dgr; auto.
Qed.
Lemma lc_co_subst_tm_co : forall a x g, lc_tm a -> lc_co g -> lc_co (tm_subst_tm_co a x g).
Proof.
  intros; apply dgr_co_lc; apply (proj1 (proj2 (proj2 (dgr_tm_subst_mut 0 0)))); auto using lc_co_dgr, lc_tm_dgr.
Qed.
Lemma lc_constraint_subst_tm_constraint : forall a x p, lc_tm a -> lc_constraint p -> lc_constraint (tm_subst_tm_constraint a x p).
Proof.
  intros; apply dgr_constraint_lc; apply (proj2 (proj2 (proj2 (dgr_tm_subst_mut 0 0)))); auto using lc_constraint_dgr, lc_tm_dgr.
Qed.
Lemma lc_tm_subst_co_tm : forall g c b, lc_co g -> lc_tm b -> lc_tm (co_subst_co_tm g c b).
Proof.
  intros; apply dgr_tm_lc; apply (proj1 (dgr_co_subst_mut 0 0)); auto using lc_tm_dgr, lc_co_dgr.
Qed.
Lemma lc_co_subst_co_co : forall g c h, lc_co g -> lc_co h -> lc_co (co_subst_co_co g c h).
Proof.
  intros; apply dgr_co_lc; apply (proj1 (proj2 (proj2 (dgr_co_subst_mut 0 0)))); auto using lc_co_dgr.
Qed.
Lemma lc_constraint_subst_co_constraint : forall g c p, lc_co g -> lc_constraint p -> lc_constraint (co_subst_co_constraint g c p).
Proof.
  intros; apply dgr_constraint_lc; apply (proj2 (proj2 (proj2 (dgr_co_subst_mut 0 0)))); auto using lc_constraint_dgr, lc_co_dgr.
Qed.
(** the "_exists" forms of the binding constructors: one fresh variable suffices *)
Lemma lc_a_Abs_exists : forall x rho A b, x `notin` fv_tm_tm_tm b -> lc_tm A -> lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm (a_Abs rho A b).
Proof.
  intros; apply dgr_tm_lc; constructor; auto using lc_tm_dgr.
  eapply dgr_tm_open_tm_wrt_tm0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_a_UAbs_exists : forall x rho b, x `notin` fv_tm_tm_tm b -> lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm (a_UAbs rho b).
Proof.
  intros; apply dgr_tm_lc; constructor.
  eapply dgr_tm_open_tm_wrt_tm0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_a_Pi_exists : forall x rho A B, x `notin` fv_tm_tm_tm B -> lc_tm A -> lc_tm (open_tm_wrt_tm B (a_Var_f x)) -> lc_tm (a_Pi rho A B).
Proof.
  intros; apply dgr_tm_lc; constructor; auto using lc_tm_dgr.
  eapply dgr_tm_open_tm_wrt_tm0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_a_CPi_exists : forall c phi B, c `notin` fv_co_co_tm B -> lc_constraint phi -> lc_tm (open_tm_wrt_co B (g_Var_f c)) -> lc_tm (a_CPi phi B).
Proof.
  intros; apply dgr_tm_lc; constructor; auto using lc_constraint_dgr.
  eapply dgr_tm_open_tm_wrt_co0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_a_CAbs_exists : forall c phi b, c `notin` fv_co_co_tm b -> lc_constraint phi -> lc_tm (open_tm_wrt_co b (g_Var_f c)) -> lc_tm (a_CAbs phi b).
Proof.
  intros; apply dgr_tm_lc; constructor; auto using lc_constraint_dgr.
  eapply dgr_tm_open_tm_wrt_co0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_a_UCAbs_exists : forall c b, c `notin` fv_co_co_tm b -> lc_tm (open_tm_wrt_co b (g_Var_f c)) -> lc_tm (a_UCAbs b).
Proof.
  intros; apply dgr_tm_lc; constructor.
  eapply dgr_tm_open_tm_wrt_co0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_g_PiCong_exists : forall x rho g1 g2, x `notin` fv_tm_tm_co g2 -> lc_co g1 -> lc_co (open_co_wrt_tm g2 (a_Var_f x)) -> lc_co (g_PiCong rho g1 g2).
Proof.
  intros; apply dgr_co_lc; constructor; auto using lc_co_dgr.
  eapply dgr_co_open_co_wrt_tm0_inv; apply lc_co_dgr; eauto.
Qed.
Lemma lc_g_AbsCong_exists : forall x rho g1 g2, x `notin` fv_tm_tm_co g2 -> lc_co g1 -> lc_co (open_co_wrt_tm g2 (a_Var_f x)) -> lc_co (g_AbsCong rho g1 g2).
Proof.
  intros; apply dgr_co_lc; constructor; auto using lc_co_dgr.
  eapply dgr_co_open_co_wrt_tm0_inv; apply lc_co_dgr; eauto.
Qed.
Lemma lc_g_CPiCong_exists : forall c g1 g3, c `notin` fv_co_co_co g3 -> lc_co g1 -> lc_co (open_co_wrt_co g3 (g_Var_f c)) -> lc_co (g_CPiCong g1 g3).
Proof.
  intros; apply dgr_co_lc; constructor; auto using lc_co_dgr.
  eapply dgr_co_open_co_wrt_co0_inv; apply lc_co_dgr; eauto.
Qed.
Lemma lc_g_CAbsCong_exists : forall c g1 g3 g4, c `notin` fv_co_co_co g3 -> lc_co g1 -> lc_co (open_co_wrt_co g3 (g_Var_f c)) -> lc_co g4 -> lc_co (g_CAbsCong g1 g3 g4).
Proof.
  intros; apply dgr_co_lc; constructor; auto using lc_co_dgr.
  eapply dgr_co_open_co_wrt_co0_inv; apply lc_co_dgr; eauto.
Qed.
(** opening a body whose fresh-variable opening is lc with an lc term gives an lc term *)
Lemma lc_open_tm_wrt_tm : forall x b a, x `notin` fv_tm_tm_tm b -> lc_tm (open_tm_wrt_tm b (a_Var_f x)) -> lc_tm a -> lc_tm (open_tm_wrt_tm b a).
Proof.
  intros; apply dgr_tm_lc; apply dgr_tm_open_tm_wrt_tm0; auto using lc_tm_dgr.
  eapply dgr_tm_open_tm_wrt_tm0_inv; apply lc_tm_dgr; eauto.
Qed.
Lemma lc_open_tm_wrt_co : forall c b g, c `notin` fv_co_co_tm b -> lc_tm (open_tm_wrt_co b (g_Var_f c)) -> lc_co g -> lc_tm (open_tm_wrt_co b g).
Proof.
  intros; apply dgr_tm_lc; apply dgr_tm_open_tm_wrt_co0; auto using lc_co_dgr.
  eapply dgr_tm_open_tm_wrt_co0_inv; apply lc_tm_dgr; eauto.
Qed.
(** an lc term has no loose bound variables: opening it is the identity *)
Lemma open_tm_wrt_tm_lc : forall a b, lc_tm a -> open_tm_wrt_tm a b = a.
Proof. intros; apply open_tm_wrt_tm_rec_lc; auto. Qed.
Lemma open_tm_wrt_co_lc : forall a g, lc_tm a -> open_tm_wrt_co a g = a.
Proof. intros; apply open_tm_wrt_co_rec_lc; auto. Qed.

(** ------------------------------------------------------------------ *)
(** * Closing: abstracting a variable out of a locally closed term *)
Lemma tm_close_tm_exists : forall x t, lc_tm t ->
  exists b, open_tm_wrt_tm b (a_Var_f x) = t /\ x `notin` fv_tm_tm_tm b /\
            fv_tm_tm_tm b [<=] fv_tm_tm_tm t /\ fv_co_co_tm b [<=] fv_co_co_tm t.
Proof.
  intros x t H. exists (close_tm_wrt_tm_rec 0 x t).
  pose proof (proj1 (close_wrt_tm_rec_fv_mut x) t 0) as [F1 F2].
  repeat split.
  - exact (proj1 (open_close_wrt_tm_rec_mut x 0 0) t (lc_tm_dgr _ H) 0 (le_n 0)).
  - intro Hin. apply F1 in Hin. fsetdec.
  - intros y Hy. apply F1 in Hy. fsetdec.
  - exact F2.
Qed.
Lemma tm_close_co_exists : forall x t, lc_co t ->
  exists b, open_co_wrt_tm b (a_Var_f x) = t /\ x `notin` fv_tm_tm_co b /\
            fv_tm_tm_co b [<=] fv_tm_tm_co t /\ fv_co_co_co b [<=] fv_co_co_co t.
Proof.
  intros x t H. exists (close_co_wrt_tm_rec 0 x t).
  pose proof (proj1 (proj2 (proj2 (close_wrt_tm_rec_fv_mut x))) t 0) as [F1 F2].
  repeat split.
  - exact (proj1 (proj2 (proj2 (open_close_wrt_tm_rec_mut x 0 0))) t (lc_co_dgr _ H) 0 (le_n 0)).
  - intro Hin. apply F1 in Hin. fsetdec.
  - intros y Hy. apply F1 in Hy. fsetdec.
  - exact F2.
Qed.
Lemma co_close_tm_exists : forall c t, lc_tm t ->
  exists b, open_tm_wrt_co b (g_Var_f c) = t /\ c `notin` fv_co_co_tm b /\
            fv_tm_tm_tm b [<=] fv_tm_tm_tm t /\ fv_co_co_tm b [<=] fv_co_co_tm t.
Proof.
  intros x t H. exists (close_tm_wrt_co_rec 0 x t).
  pose proof (proj1 (close_wrt_co_rec_fv_mut x) t 0) as [F1 F2].
  repeat split.
  - exact (proj1 (open_close_wrt_co_rec_mut x 0 0) t (lc_tm_dgr _ H) 0 (le_n 0)).
  - intro Hin. apply F2 in Hin. fsetdec.
  - exact F1.
  - intros y Hy. apply F2 in Hy. fsetdec.
Qed.
Lemma co_close_co_exists : forall c t, lc_co t ->
  exists b, open_co_wrt_co b (g_Var_f c) = t /\ c `notin` fv_co_co_co b /\
            fv_tm_tm_co b [<=] fv_tm_tm_co t /\ fv_co_co_co b [<=] fv_co_co_co t.
Proof.
  intros x t H. exists (close_co_wrt_co_rec 0 x t).
  pose proof (proj1 (proj2 (proj2 (close_wrt_co_rec_fv_mut x))) t 0) as [F1 F2].
  repeat split.
  - exact (proj1 (proj2 (proj2 (open_close_wrt_co_rec_mut x 0 0))) t (lc_co_dgr _ H) 0 (le_n 0)).
  - intro Hin. apply F2 in Hin. fsetdec.
  - exact F1.
  - intros y Hy. apply F2 in Hy. fsetdec.
Qed.
(** injectivity of opening by a fresh variable *)
Lemma open_tm_wrt_tm_inj : forall a b x, x `notin` fv_tm_tm_tm a -> x `notin` fv_tm_tm_tm b ->
  open_tm_wrt_tm a (a_Var_f x) = open_tm_wrt_tm b (a_Var_f x) -> a = b.
Proof.
  intros a b x Ha Hb H.
  rewrite <- (proj1 (close_open_wrt_tm_rec_mut x) a 0 Ha).
  rewrite <- (proj1 (close_open_wrt_tm_rec_mut x) b 0 Hb).
  unfold open_tm_wrt_tm in H. rewrite H. reflexivity.
Qed.
Lemma open_tm_wrt_co_inj : forall a b c, c `notin` fv_co_co_tm a -> c `notin` fv_co_co_tm b ->
  open_tm_wrt_co a (g_Var_f c) = open_tm_wrt_co b (g_Var_f c) -> a = b.
Proof.
  intros a b x Ha Hb H.
  rewrite <- (proj1 (close_open_wrt_co_rec_mut x) a 0 Ha).
  rewrite <- (proj1 (close_open_wrt_co_rec_mut x) b 0 Hb).
  unfold open_tm_wrt_co in H. rewrite H. reflexivity.
Qed.


(* ===== module Infra2 ===== *)

(** ------------------------------------------------------------------ *)
(** * Erasure: auxiliary lemmas *)
Ltac Infra2_rew :=
  repeat match goal with
  | H : forall _ _ _, _ = _ |- _ => rewrite H
  | H : forall _ _, _ = _ |- _ => rewrite H
  | H : forall _, _ = _ |- _ => rewrite H
  end.

Ltac Infra2_ind :=
  intros; simpl;
  repeat (match goal with
    | |- context[lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]
    | |- context[?x == ?y] => destruct (x == y)
    | rho : relflag |- _ => destruct rho
    end);
  simpl; Infra2_rew; auto.

Lemma Infra2_erase_open_rec_tm :
  (forall a k b, erase_tm (open_tm_wrt_tm_rec k b a) = open_tm_wrt_tm_rec k (erase_tm b) (erase_tm a)) /\
  (forall a k b, erase_brs (open_brs_wrt_tm_rec k b a) = open_brs_wrt_tm_rec k (erase_tm b) (erase_brs a)) /\
  (forall (g:co), True) /\
  (forall a k b, erase_constraint (open_constraint_wrt_tm_rec k b a) = open_constraint_wrt_tm_rec k (erase_tm b) (erase_constraint a)).
Proof.
  apply tm_mutind; Infra2_ind.
Qed.

Lemma Infra2_erase_open_rec_co :
  (forall a k g, erase_tm (open_tm_wrt_co_rec k g a) = erase_tm a) /\
  (forall a k g, erase_brs (open_brs_wrt_co_rec k g a) = erase_brs a) /\
  (forall (g:co), True) /\
  (forall a k g, erase_constraint (open_constraint_wrt_co_rec k g a) = erase_constraint a).
Proof.
  apply tm_mutind; Infra2_ind.
Qed.

Lemma Infra2_open_rec_co_erase :
  (forall a k g, open_tm_wrt_co_rec k g (erase_tm a) = erase_tm a) /\
  (forall a k g, open_brs_wrt_co_rec k g (erase_brs a) = erase_brs a) /\
  (forall (g:co), True) /\
  (forall a k g, open_constraint_wrt_co_rec k g (erase_constraint a) = erase_constraint a).
Proof.
  apply tm_mutind; Infra2_ind.
Qed.

Lemma Infra2_erase_subst_tm :
  (forall a x b, erase_tm (tm_subst_tm_tm b x a) = tm_subst_tm_tm (erase_tm b) x (erase_tm a)) /\
  (forall a x b, erase_brs (tm_subst_tm_brs b x a) = tm_subst_tm_brs (erase_tm b) x (erase_brs a)) /\
  (forall (g:co), True) /\
  (forall a x b, erase_constraint (tm_subst_tm_constraint b x a) = tm_subst_tm_constraint (erase_tm b) x (erase_constraint a)).
Proof.
  apply tm_mutind; Infra2_ind.
Qed.

Lemma Infra2_erase_subst_co :
  (forall a c g, erase_tm (co_subst_co_tm g c a) = erase_tm a) /\
  (forall a c g, erase_brs (co_subst_co_brs g c a) = erase_brs a) /\
  (forall (g:co), True) /\
  (forall a c g, erase_constraint (co_subst_co_constraint g c a) = erase_constraint a).
Proof.
  apply tm_mutind; Infra2_ind.
Qed.

Lemma Infra2_fv_tm_erase :
  (forall a, fv_tm_tm_tm (erase_tm a) [<=] fv_tm_tm_tm a) /\
  (forall a, fv_tm_tm_brs (erase_brs a) [<=] fv_tm_tm_brs a) /\
  (forall (g:co), True) /\
  (forall a, fv_tm_tm_constraint (erase_constraint a) [<=] fv_tm_tm_constraint a).
Proof.
  apply tm_mutind; intros; simpl; auto; try fsetdec.
  - destruct rho; simpl; fsetdec.
Qed.

Lemma Infra2_fv_co_erase :
  (forall a, fv_co_co_tm (erase_tm a) [=] {}) /\
  (forall a, fv_co_co_brs (erase_brs a) [=] {}) /\
  (forall (g:co), True) /\
  (forall a, fv_co_co_constraint (erase_constraint a) [=] {}).
Proof.
  apply tm_mutind; intros; simpl; auto; try fsetdec.
  - destruct rho; simpl; fsetdec.
Qed.

Lemma fv_tm_tm_tm_erase_tm : forall a, fv_tm_tm_tm (erase_tm a) [<=] fv_tm_tm_tm a.
Proof. apply Infra2_fv_tm_erase. Qed.
Lemma fv_tm_tm_constraint_erase_constraint : forall p, fv_tm_tm_constraint (erase_constraint p) [<=] fv_tm_tm_constraint p.
Proof. apply Infra2_fv_tm_erase. Qed.
Lemma fv_co_co_tm_erase_tm : forall a, fv_co_co_tm (erase_tm a) [=] {}.
Proof. apply Infra2_fv_co_erase. Qed.
(** ------------------------------------------------------------------ *)
(** * Erasure *)
Lemma erase_tm_open_tm_wrt_tm : forall b a, erase_tm (open_tm_wrt_tm b a) = open_tm_wrt_tm (erase_tm b) (erase_tm a).
Proof. intros. apply Infra2_erase_open_rec_tm. Qed.
Lemma erase_tm_open_tm_wrt_co : forall b g, erase_tm (open_tm_wrt_co b g) = erase_tm b.
Proof. intros. apply Infra2_erase_open_rec_co. Qed.
(** erased terms have no loose coercion binders *)
Lemma open_tm_wrt_co_erase_tm : forall b g, open_tm_wrt_co (erase_tm b) g = erase_tm b.
Proof. intros. apply Infra2_open_rec_co_erase. Qed.
Lemma erase_tm_tm_subst_tm_tm : forall a x b, erase_tm (tm_subst_tm_tm a x b) = tm_subst_tm_tm (erase_tm a) x (erase_tm b).
Proof. intros. apply Infra2_erase_subst_tm. Qed.
Lemma erase_tm_co_subst_co_tm : forall g c b, erase_tm (co_subst_co_tm g c b) = erase_tm b.
Proof. intros. apply Infra2_erase_subst_co. Qed.
Lemma erase_constraint_tm_subst_tm_constraint : forall a x p, erase_constraint (tm_subst_tm_constraint a x p) = tm_subst_tm_constraint (erase_tm a) x (erase_constraint p).
Proof. intros. apply Infra2_erase_subst_tm. Qed.
Lemma erase_constraint_co_subst_co_constraint : forall g c p, erase_constraint (co_subst_co_constraint g c p) = erase_constraint p.
Proof. intros. apply Infra2_erase_subst_co. Qed.

Lemma Infra2_erase_open_var : forall b x, erase_tm (open_tm_wrt_tm b (a_Var_f x)) = open_tm_wrt_tm (erase_tm b) (a_Var_f x).
Proof. intros. apply (erase_tm_open_tm_wrt_tm b (a_Var_f x)). Qed.

Lemma Infra2_erase_open_cvar : forall b c, lc_tm (erase_tm (open_tm_wrt_co b (g_Var_f c))) -> lc_tm (open_tm_wrt_co (erase_tm b) (g_Var_f c)).
Proof. intros. rewrite open_tm_wrt_co_erase_tm. rewrite erase_tm_open_tm_wrt_co in H. auto. Qed.

Scheme Infra2_lc_constraint_ind := Induction for lc_constraint Sort Prop
  with Infra2_lc_co_ind := Induction for lc_co Sort Prop
  with Infra2_lc_brs_ind := Induction for lc_brs Sort Prop
  with Infra2_lc_tm_ind := Induction for lc_tm Sort Prop.
Combined Scheme Infra2_lc_mutind from Infra2_lc_constraint_ind, Infra2_lc_co_ind, Infra2_lc_brs_ind, Infra2_lc_tm_ind.

Lemma Infra2_lc_erase :
  (forall p, lc_constraint p -> lc_constraint (erase_constraint p)) /\
  (forall g, lc_co g -> True) /\
  (forall b, lc_brs b -> True) /\
  (forall a, lc_tm a -> lc_tm (erase_tm a)).
Proof.
  apply Infra2_lc_mutind; intros; simpl; try solve [constructor]; try assumption; auto.
  - constructor; auto.
  - apply lc_a_UAbs. intros x. rewrite <- Infra2_erase_open_var. auto.
  - apply lc_a_UAbs. intros x. rewrite <- Infra2_erase_open_var. auto.
  - destruct rho; simpl; apply lc_a_App; auto. apply lc_a_Bullet.
  - apply lc_a_Pi; auto. intros x. rewrite <- Infra2_erase_open_var. auto.
  - apply lc_a_CPi; auto. intros c. apply Infra2_erase_open_cvar. auto.
  - apply lc_a_UCAbs. intros c. apply Infra2_erase_open_cvar. auto.
  - apply lc_a_UCAbs. intros c. apply Infra2_erase_open_cvar. auto.
  - apply lc_a_CApp; auto. apply lc_g_Triv.
Qed.
Lemma lc_tm_erase_tm : forall a, lc_tm a -> lc_tm (erase_tm a).
Proof. apply Infra2_lc_erase. Qed.
Lemma lc_constraint_erase_constraint : forall p, lc_constraint p -> lc_constraint (erase_constraint p).
Proof. apply Infra2_lc_erase. Qed.

(** ------------------------------------------------------------------ *)
(** * Erased contexts *)
Lemma dom_erase_context : forall G, dom (erase_context G) = dom G.
Proof.
  unfold erase_context. induction G as [|[x s] G IH]; simpl; auto. rewrite IH. reflexivity.
Qed.
Lemma erase_context_app : forall F G, erase_context (F ++ G) = erase_context F ++ erase_context G.
Proof. intros. unfold erase_context. apply map_app. Qed.
Lemma binds_erase_context : forall x s G, binds x s G -> binds x (erase_sort s) (erase_context G).
Proof. intros. unfold erase_context. apply binds_map_2. auto. Qed.
Lemma binds_erase_context_inv : forall x s' G, binds x s' (erase_context G) -> exists s, binds x s G /\ erase_sort s = s'.
Proof.
  intros x s' G. induction G as [|[y s0] G IH]; intros H.
  - inversion H.
  - unfold binds in H. simpl in H. destruct H as [H|H].
    + inversion H; subst. exists s0. split; [left; reflexivity | reflexivity].
    + destruct IH as [s [? ?]]; auto. exists s. split; [right; auto | auto].
Qed.
Lemma uniq_erase_context : forall G, uniq G -> uniq (erase_context G).
Proof. intros. unfold erase_context. apply uniq_map_2. auto. Qed.

(** ------------------------------------------------------------------ *)
(** * The toplevel signature *)
Lemma binds_an_toplevel : forall F a A, binds F (Ax a A) an_toplevel -> F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  intros F a A H. unfold an_toplevel in H. apply binds_one_iff in H. destruct H as [H1 H2].
  inversion H2; subst. auto.
Qed.
Lemma binds_toplevel : forall F a A, binds F (Ax a A) toplevel -> F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros F a A H. unfold toplevel, erase_sig, an_toplevel in H. simpl in H.
  apply binds_one_iff in H. destruct H as [H1 H2].
  inversion H2; subst. auto.
Qed.
Lemma binds_an_toplevel_toplevel : forall F a A, binds F (Ax a A) an_toplevel -> binds F (Ax (erase_tm a) (erase_tm A)) toplevel.
Proof.
  intros F a A H. apply binds_an_toplevel in H. destruct H as [? [? ?]]; subst.
  unfold toplevel, erase_sig, an_toplevel. simpl. apply binds_one; auto.
Qed.

Lemma Infra2_lc_FixDef : lc_tm FixDef.
Proof.
  unfold FixDef.
  repeat (simpl; first [ apply lc_a_Star | apply lc_a_Fam | apply lc_a_App
                | apply lc_a_Abs | apply lc_a_Pi | apply lc_a_Var_f | intro ]).
Qed.
Lemma Infra2_lc_FixTy : lc_tm FixTy.
Proof.
  unfold FixTy.
  repeat (simpl; first [ apply lc_a_Star | apply lc_a_Fam | apply lc_a_App
                | apply lc_a_Abs | apply lc_a_Pi | apply lc_a_Var_f | intro ]).
Qed.

Lemma Infra2_fv_FixDef : forall x, x `notin` fv_tm_tm_tm FixDef.
Proof. intros. unfold FixDef. simpl. fsetdec. Qed.
Lemma Infra2_fv_FixTy : forall x, x `notin` fv_tm_tm_tm FixTy.
Proof. intros. unfold FixTy. simpl. fsetdec. Qed.
Lemma Infra2_fvco_FixTy : forall x, x `notin` fv_co_co_tm FixTy.
Proof. intros. unfold FixTy. simpl. fsetdec. Qed.

Lemma toplevel_closed : forall F a A, binds F (Ax a A) toplevel ->
  lc_tm a /\ lc_tm A /\ (forall x, x `notin` fv_tm_tm_tm a) /\ (forall x, x `notin` fv_tm_tm_tm A).
Proof.
  intros F a A H. apply binds_toplevel in H. destruct H as [_ [? ?]]; subst.
  repeat split.
  - apply lc_tm_erase_tm. apply Infra2_lc_FixDef.
  - apply lc_tm_erase_tm. apply Infra2_lc_FixTy.
  - intros x H. apply fv_tm_tm_tm_erase_tm in H. eapply Infra2_fv_FixDef; eauto.
  - intros x H. apply fv_tm_tm_tm_erase_tm in H. eapply Infra2_fv_FixTy; eauto.
Qed.
Lemma an_toplevel_closed : forall F a A, binds F (Ax a A) an_toplevel ->
  lc_tm a /\ lc_tm A /\ (forall x, x `notin` fv_tm_tm_tm a) /\ (forall x, x `notin` fv_tm_tm_tm A) /\
  (forall c, c `notin` fv_co_co_tm A).
Proof.
  intros F a A H. apply binds_an_toplevel in H. destruct H as [_ [? ?]]; subst.
  repeat split.
  - apply Infra2_lc_FixDef.
  - apply Infra2_lc_FixTy.
  - apply Infra2_fv_FixDef.
  - apply Infra2_fv_FixTy.
  - apply Infra2_fvco_FixTy.
Qed.

(** ------------------------------------------------------------------ *)
(** * Value / CoercedValue are locally closed *)
Scheme Infra2_Value_ind := Induction for Value Sort Prop
  with Infra2_CoercedValue_ind := Induction for CoercedValue Sort Prop.
Combined Scheme Infra2_Value_mutind from Infra2_Value_ind, Infra2_CoercedValue_ind.

Lemma Infra2_Value_lc :
  (forall a, Value a -> lc_tm a) /\ (forall a, CoercedValue a -> lc_tm a).
Proof.
  apply Infra2_Value_mutind; intros; auto.
  - apply lc_a_Star.
  - pick fresh x for (L \u fv_tm_tm_tm a). eapply lc_a_UAbs_exists with (x := x); [fsetdec|apply H; fsetdec].
  - pick fresh x for (L \u fv_tm_tm_tm a). eapply lc_a_Abs_exists with (x := x); [fsetdec|auto|apply H; fsetdec].
  - apply lc_a_Conv; auto.
Qed.
Lemma Value_lc_tm : forall a, Value a -> lc_tm a.
Proof. apply Infra2_Value_lc. Qed.
Lemma CoercedValue_lc_tm : forall a, CoercedValue a -> lc_tm a.
Proof. apply Infra2_Value_lc. Qed.

Lemma Beta_lc : forall a b, Beta a b -> lc_tm a /\ lc_tm b.
Proof.
  intros a b H. destruct H.
  - pose proof (Value_lc_tm _ H0) as Hl. split.
    + apply lc_a_App; auto.
    + inversion Hl; subst. pick fresh x for (fv_tm_tm_tm v).
      eapply lc_open_tm_wrt_tm with (x := x); auto.
  - split.
    + apply lc_a_CApp; auto. apply lc_g_Triv.
    + inversion H; subst. pick fresh c for (fv_co_co_tm a').
      eapply lc_open_tm_wrt_co with (c := c); auto. apply lc_g_Triv.
  - apply toplevel_closed in H. destruct H as [? _]. split; auto. apply lc_a_Fam.
Qed.

(** ------------------------------------------------------------------ *)
(** * Value / CoercedValue are stable under substitution *)
Lemma Infra2_subst_open_var : forall t x y b, lc_tm t -> y <> x ->
  open_tm_wrt_tm (tm_subst_tm_tm t x b) (a_Var_f y) = tm_subst_tm_tm t x (open_tm_wrt_tm b (a_Var_f y)).
Proof.
  intros. rewrite tm_subst_tm_tm_open_tm_wrt_tm; auto. simpl. destruct (x == y); [congruence|reflexivity].
Qed.

Lemma Infra2_Value_subst : forall t x,  lc_tm t ->
  (forall a, Value a -> Value (tm_subst_tm_tm t x a)) /\ (forall a, CoercedValue a -> CoercedValue (tm_subst_tm_tm t x a)).
Proof.
  intros t x Ht. apply Infra2_Value_mutind; intros; simpl.
  - apply Value_Star.
  - apply Value_Pi; auto using lc_tm_subst_tm_tm.
    apply (lc_tm_subst_tm_tm t x) in l0; auto.
  - apply Value_CPi; auto using lc_constraint_subst_tm_constraint.
    apply (lc_tm_subst_tm_tm t x) in l0; auto.
  - apply Value_AbsRel; auto using lc_tm_subst_tm_tm.
    apply (lc_tm_subst_tm_tm t x) in l0; auto.
  - apply Value_UAbsRel; auto.
    apply (lc_tm_subst_tm_tm t x) in l; auto.
  - apply (Value_UAbsIrrel (L \u {{x}})). intros y Hy.
    rewrite Infra2_subst_open_var; auto.
  - apply (Value_AbsIrrel (L \u {{x}})); auto using lc_tm_subst_tm_tm.
    intros y Hy. rewrite Infra2_subst_open_var; auto.
  - apply Value_CAbs; auto using lc_constraint_subst_tm_constraint.
    apply (lc_tm_subst_tm_tm t x) in l0; auto.
  - apply Value_UCAbs; auto.
    apply (lc_tm_subst_tm_tm t x) in l; auto.
  - apply CV; auto.
  - apply CC; auto using lc_co_subst_tm_co.
Qed.

Lemma Beta_tm_subst : forall a b t x, Beta a b -> lc_tm t -> Beta (tm_subst_tm_tm t x a) (tm_subst_tm_tm t x b).
Proof.
  intros a b t x H Ht. destruct H.
  - simpl. rewrite tm_subst_tm_tm_open_tm_wrt_tm; auto.
    apply Beta_AppAbs; auto using lc_tm_subst_tm_tm.
    apply (proj1 (Infra2_Value_subst t x Ht)) in H0. simpl in H0. auto.
  - simpl. rewrite tm_subst_tm_tm_open_tm_wrt_co; auto using lc_g_Triv. simpl.
    apply Beta_CAppCAbs.
    apply (lc_tm_subst_tm_tm t x) in H; auto.
  - simpl. pose proof H as H'. apply toplevel_closed in H'. destruct H' as [? [? [Hf ?]]].
    rewrite tm_subst_tm_tm_fresh_eq with (b := a) by auto.
    eapply Beta_Axiom; eauto.
Qed.

(* ===== module Infra3 ===== *)

(** Extra syntactic lemmas discovered while writing the meta-theory. *)

(** Generic mutual lemmas on the _rec openings: lower and upper bounds on free variables. *)
Ltac Infra3_open_tac :=
  intros; simpl;
  repeat match goal with
  | |- context [lt_eq_lt_dec ?n ?k] => destruct (lt_eq_lt_dec n k) as [[?|?]|?]; simpl
  end;
  repeat match goal with
  | H : forall (k_:nat) (a_:_), _ |- _ =>
      let H1 := fresh "IH" in let H2 := fresh "IH" in
      pose proof (H k_ a_) as H1; pose proof (H (S k_) a_) as H2; clear H
  end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  split; try fsetdec.

Lemma Infra3_open_wrt_tm_rec_fv_tm_mut :
  (forall t k_ a_, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k_ a_ t) /\
                 fv_tm_tm_tm (open_tm_wrt_tm_rec k_ a_ t) [<=] fv_tm_tm_tm t \u fv_tm_tm_tm a_) /\
  (forall t k_ a_, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k_ a_ t) /\
                 fv_tm_tm_brs (open_brs_wrt_tm_rec k_ a_ t) [<=] fv_tm_tm_brs t \u fv_tm_tm_tm a_) /\
  (forall t k_ a_, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k_ a_ t) /\
                 fv_tm_tm_co (open_co_wrt_tm_rec k_ a_ t) [<=] fv_tm_tm_co t \u fv_tm_tm_tm a_) /\
  (forall t k_ a_, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k_ a_ t) /\
                 fv_tm_tm_constraint (open_constraint_wrt_tm_rec k_ a_ t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_tm a_).
Proof.
  apply tm_mutind; Infra3_open_tac.
Qed.

Lemma Infra3_open_wrt_tm_rec_fv_co_mut :
  (forall t k_ a_, fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_tm_rec k_ a_ t) /\
                 fv_co_co_tm (open_tm_wrt_tm_rec k_ a_ t) [<=] fv_co_co_tm t \u fv_co_co_tm a_) /\
  (forall t k_ a_, fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_tm_rec k_ a_ t) /\
                 fv_co_co_brs (open_brs_wrt_tm_rec k_ a_ t) [<=] fv_co_co_brs t \u fv_co_co_tm a_) /\
  (forall t k_ a_, fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_tm_rec k_ a_ t) /\
                 fv_co_co_co (open_co_wrt_tm_rec k_ a_ t) [<=] fv_co_co_co t \u fv_co_co_tm a_) /\
  (forall t k_ a_, fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_tm_rec k_ a_ t) /\
                 fv_co_co_constraint (open_constraint_wrt_tm_rec k_ a_ t) [<=] fv_co_co_constraint t \u fv_co_co_tm a_).
Proof.
  apply tm_mutind; Infra3_open_tac.
Qed.

Lemma Infra3_open_wrt_co_rec_fv_tm_mut :
  (forall t k_ a_, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k_ a_ t) /\
                 fv_tm_tm_tm (open_tm_wrt_co_rec k_ a_ t) [<=] fv_tm_tm_tm t \u fv_tm_tm_co a_) /\
  (forall t k_ a_, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k_ a_ t) /\
                 fv_tm_tm_brs (open_brs_wrt_co_rec k_ a_ t) [<=] fv_tm_tm_brs t \u fv_tm_tm_co a_) /\
  (forall t k_ a_, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k_ a_ t) /\
                 fv_tm_tm_co (open_co_wrt_co_rec k_ a_ t) [<=] fv_tm_tm_co t \u fv_tm_tm_co a_) /\
  (forall t k_ a_, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k_ a_ t) /\
                 fv_tm_tm_constraint (open_constraint_wrt_co_rec k_ a_ t) [<=] fv_tm_tm_constraint t \u fv_tm_tm_co a_).
Proof.
  apply tm_mutind; Infra3_open_tac.
Qed.

Lemma Infra3_open_wrt_co_rec_fv_co_mut :
  (forall t k_ a_, fv_co_co_tm t [<=] fv_co_co_tm (open_tm_wrt_co_rec k_ a_ t) /\
                 fv_co_co_tm (open_tm_wrt_co_rec k_ a_ t) [<=] fv_co_co_tm t \u fv_co_co_co a_) /\
  (forall t k_ a_, fv_co_co_brs t [<=] fv_co_co_brs (open_brs_wrt_co_rec k_ a_ t) /\
                 fv_co_co_brs (open_brs_wrt_co_rec k_ a_ t) [<=] fv_co_co_brs t \u fv_co_co_co a_) /\
  (forall t k_ a_, fv_co_co_co t [<=] fv_co_co_co (open_co_wrt_co_rec k_ a_ t) /\
                 fv_co_co_co (open_co_wrt_co_rec k_ a_ t) [<=] fv_co_co_co t \u fv_co_co_co a_) /\
  (forall t k_ a_, fv_co_co_constraint t [<=] fv_co_co_constraint (open_constraint_wrt_co_rec k_ a_ t) /\
                 fv_co_co_constraint (open_constraint_wrt_co_rec k_ a_ t) [<=] fv_co_co_constraint t \u fv_co_co_co a_).
Proof.
  apply tm_mutind; Infra3_open_tac.
Qed.

Lemma fv_tm_tm_co_open_co_wrt_tm_lower : forall g a, fv_tm_tm_co g [<=] fv_tm_tm_co (open_co_wrt_tm g a).
Proof. intros g a. destruct Infra3_open_wrt_tm_rec_fv_tm_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_co_co_co_open_co_wrt_tm_lower : forall g a, fv_co_co_co g [<=] fv_co_co_co (open_co_wrt_tm g a).
Proof. intros g a. destruct Infra3_open_wrt_tm_rec_fv_co_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_tm_tm_co_open_co_wrt_co_lower : forall g h, fv_tm_tm_co g [<=] fv_tm_tm_co (open_co_wrt_co g h).
Proof. intros g a. destruct Infra3_open_wrt_co_rec_fv_tm_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_co_co_co_open_co_wrt_co_lower : forall g h, fv_co_co_co g [<=] fv_co_co_co (open_co_wrt_co g h).
Proof. intros g a. destruct Infra3_open_wrt_co_rec_fv_co_mut as (_&_&H&_). apply (H g 0 a). Qed.
(** upper bounds for openings of coercions by a variable *)
Lemma fv_tm_tm_co_open_co_wrt_tm_upper : forall g a, fv_tm_tm_co (open_co_wrt_tm g a) [<=] fv_tm_tm_co g \u fv_tm_tm_tm a.
Proof. intros g a. destruct Infra3_open_wrt_tm_rec_fv_tm_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_co_co_co_open_co_wrt_tm_upper : forall g a, fv_co_co_co (open_co_wrt_tm g a) [<=] fv_co_co_co g \u fv_co_co_tm a.
Proof. intros g a. destruct Infra3_open_wrt_tm_rec_fv_co_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_tm_tm_co_open_co_wrt_co_upper : forall g h, fv_tm_tm_co (open_co_wrt_co g h) [<=] fv_tm_tm_co g \u fv_tm_tm_co h.
Proof. intros g a. destruct Infra3_open_wrt_co_rec_fv_tm_mut as (_&_&H&_). apply (H g 0 a). Qed.
Lemma fv_co_co_co_open_co_wrt_co_upper : forall g h, fv_co_co_co (open_co_wrt_co g h) [<=] fv_co_co_co g \u fv_co_co_co h.
Proof. intros g a. destruct Infra3_open_wrt_co_rec_fv_co_mut as (_&_&H&_). apply (H g 0 a). Qed.
(** fv of subst of constraint/co (same shapes as for tm) *)

Lemma Infra3_tm_subst_tm_fv_tm_mut :
  (forall t a_ x_, fv_tm_tm_tm (tm_subst_tm_tm a_ x_ t) [<=] fv_tm_tm_tm a_ \u remove x_ (fv_tm_tm_tm t)) /\
  (forall t a_ x_, fv_tm_tm_brs (tm_subst_tm_brs a_ x_ t) [<=] fv_tm_tm_tm a_ \u remove x_ (fv_tm_tm_brs t)) /\
  (forall t a_ x_, fv_tm_tm_co (tm_subst_tm_co a_ x_ t) [<=] fv_tm_tm_tm a_ \u remove x_ (fv_tm_tm_co t)) /\
  (forall t a_ x_, fv_tm_tm_constraint (tm_subst_tm_constraint a_ x_ t) [<=] fv_tm_tm_tm a_ \u remove x_ (fv_tm_tm_constraint t)).
Proof.
  apply tm_mutind; intros; simpl;
  repeat match goal with
  | |- context [?x == ?y] => destruct (x == y); simpl
  end;
  repeat match goal with
  | H : forall (a_:tm) (x_:_), _ |- _ => let H1 := fresh "IH" in pose proof (H a_ x_) as H1; clear H
  end;
  fsetdec.
Qed.

Lemma Infra3_tm_subst_tm_fv_co_mut :
  (forall t a_ x_, fv_co_co_tm (tm_subst_tm_tm a_ x_ t) [<=] fv_co_co_tm a_ \u fv_co_co_tm t) /\
  (forall t a_ x_, fv_co_co_brs (tm_subst_tm_brs a_ x_ t) [<=] fv_co_co_tm a_ \u fv_co_co_brs t) /\
  (forall t a_ x_, fv_co_co_co (tm_subst_tm_co a_ x_ t) [<=] fv_co_co_tm a_ \u fv_co_co_co t) /\
  (forall t a_ x_, fv_co_co_constraint (tm_subst_tm_constraint a_ x_ t) [<=] fv_co_co_tm a_ \u fv_co_co_constraint t).
Proof.
  apply tm_mutind; intros; simpl;
  repeat match goal with
  | |- context [?x == ?y] => destruct (x == y); simpl
  end;
  repeat match goal with
  | H : forall (a_:tm) (x_:_), _ |- _ => let H1 := fresh "IH" in pose proof (H a_ x_) as H1; clear H
  end;
  fsetdec.
Qed.

Lemma fv_tm_tm_co_tm_subst_tm_co_upper : forall a x g,
  fv_tm_tm_co (tm_subst_tm_co a x g) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_co g).
Proof. intros. destruct Infra3_tm_subst_tm_fv_tm_mut as (_&_&H&_). apply H. Qed.
Lemma fv_co_co_co_tm_subst_tm_co_upper : forall a x g,
  fv_co_co_co (tm_subst_tm_co a x g) [<=] fv_co_co_tm a \u fv_co_co_co g.
Proof. intros. destruct Infra3_tm_subst_tm_fv_co_mut as (_&_&H&_). apply H. Qed.
Lemma fv_tm_tm_constraint_tm_subst_tm_constraint_upper : forall a x p,
  fv_tm_tm_constraint (tm_subst_tm_constraint a x p) [<=] fv_tm_tm_tm a \u remove x (fv_tm_tm_constraint p).
Proof. intros. destruct Infra3_tm_subst_tm_fv_tm_mut as (_&_&_&H). apply H. Qed.
Lemma fv_co_co_constraint_tm_subst_tm_constraint_upper : forall a x p,
  fv_co_co_constraint (tm_subst_tm_constraint a x p) [<=] fv_co_co_tm a \u fv_co_co_constraint p.
Proof. intros. destruct Infra3_tm_subst_tm_fv_co_mut as (_&_&_&H). apply H. Qed.

Lemma Infra3_notin_union : forall (y:atom) A B, y `notin` A \u B -> y `notin` A /\ y `notin` B.
Proof. intros; split; fsetdec. Qed.

(** "subst of a fresh variable is identity" in the other direction: renaming x to y then y to x *)
Lemma Infra3_var_case : forall (x y x0:tmvar), y `notin` singleton x0 ->
  tm_subst_tm_tm (a_Var_f x) y (if x == x0 then a_Var_f y else a_Var_f x0) = a_Var_f x0.
Proof.
  intros x y x0 H. destruct (x == x0).
  - simpl. destruct (y == y). subst; reflexivity. congruence.
  - simpl. destruct (y == x0). exfalso; fsetdec. reflexivity.
Qed.

Lemma Infra3_rename_mut : forall x y,
  (forall t, y `notin` fv_tm_tm_tm t ->
     tm_subst_tm_tm (a_Var_f x) y (tm_subst_tm_tm (a_Var_f y) x t) = t) /\
  (forall t, y `notin` fv_tm_tm_brs t ->
     tm_subst_tm_brs (a_Var_f x) y (tm_subst_tm_brs (a_Var_f y) x t) = t) /\
  (forall t, y `notin` fv_tm_tm_co t ->
     tm_subst_tm_co (a_Var_f x) y (tm_subst_tm_co (a_Var_f y) x t) = t) /\
  (forall t, y `notin` fv_tm_tm_constraint t ->
     tm_subst_tm_constraint (a_Var_f x) y (tm_subst_tm_constraint (a_Var_f y) x t) = t).
Proof.
  intros x y.
  apply tm_mutind; intros; simpl in *;
  first
  [ (apply Infra3_var_case; assumption)
  | (repeat match goal with
     | H : _ `notin` (_ \u _) |- _ => apply Infra3_notin_union in H; destruct H
     end;
     try reflexivity;
     f_equal; auto) ].
Qed.

Lemma tm_subst_tm_tm_tm_subst_tm_tm_rename : forall x y t, y `notin` fv_tm_tm_tm t ->
  tm_subst_tm_tm (a_Var_f x) y (tm_subst_tm_tm (a_Var_f y) x t) = t.
Proof. intros x y t. destruct (Infra3_rename_mut x y) as (H&_). apply H. Qed.

(** double substitution (substitution lemma for substitution).
    NOTE: the statement below (as given in the spec) is FALSE without the extra hypothesis
    [x2 `notin` fv_tm_tm_tm a1]: take a1 = a_Var_f x2, a2 = a_Star, t = a_Var_f x1 (x1 <> x2):
    LHS = a_Var_f x2, RHS = a_Star.  The corrected version is proven below as
    [Infra3_tm_subst_tm_tm_tm_subst_tm_tm_fresh] (neither lc_tm a1 nor x1 notin fv a2 is needed). *)
Lemma Infra3_var_comm : forall a1 a2 (x1 x2 x0:tmvar), x1 <> x2 -> x2 `notin` fv_tm_tm_tm a1 ->
  tm_subst_tm_tm a1 x1 (if x2 == x0 then a2 else a_Var_f x0) =
  tm_subst_tm_tm (tm_subst_tm_tm a1 x1 a2) x2 (if x1 == x0 then a1 else a_Var_f x0).
Proof.
  intros a1 a2 x1 x2 x0 Hne Hfr.
  destruct (x2 == x0) as [E2|N2]; destruct (x1 == x0) as [E1|N1].
  - exfalso; apply Hne; congruence.
  - simpl. destruct (x2 == x0). reflexivity. congruence.
  - simpl. destruct (x1 == x0). rewrite tm_subst_tm_tm_fresh_eq; auto. congruence.
  - simpl. destruct (x1 == x0). congruence. destruct (x2 == x0). congruence. reflexivity.
Qed.

Lemma Infra3_tm_subst_tm_tm_tm_subst_tm_tm_mut : forall a1 a2 x1 x2, x1 <> x2 -> x2 `notin` fv_tm_tm_tm a1 ->
  (forall t, tm_subst_tm_tm a1 x1 (tm_subst_tm_tm a2 x2 t) = tm_subst_tm_tm (tm_subst_tm_tm a1 x1 a2) x2 (tm_subst_tm_tm a1 x1 t)) /\
  (forall t, tm_subst_tm_brs a1 x1 (tm_subst_tm_brs a2 x2 t) = tm_subst_tm_brs (tm_subst_tm_tm a1 x1 a2) x2 (tm_subst_tm_brs a1 x1 t)) /\
  (forall t, tm_subst_tm_co a1 x1 (tm_subst_tm_co a2 x2 t) = tm_subst_tm_co (tm_subst_tm_tm a1 x1 a2) x2 (tm_subst_tm_co a1 x1 t)) /\
  (forall t, tm_subst_tm_constraint a1 x1 (tm_subst_tm_constraint a2 x2 t) = tm_subst_tm_constraint (tm_subst_tm_tm a1 x1 a2) x2 (tm_subst_tm_constraint a1 x1 t)).
Proof.
  intros a1 a2 x1 x2 Hne Hfr.
  apply tm_mutind; intros; simpl;
  first
  [ (apply Infra3_var_comm; assumption)
  | (f_equal; auto) ].
Qed.

Lemma Infra3_tm_subst_tm_tm_tm_subst_tm_tm_fresh : forall a1 a2 x1 x2 t, x1 <> x2 -> x2 `notin` fv_tm_tm_tm a1 ->
  tm_subst_tm_tm a1 x1 (tm_subst_tm_tm a2 x2 t) = tm_subst_tm_tm (tm_subst_tm_tm a1 x1 a2) x2 (tm_subst_tm_tm a1 x1 t).
Proof. intros. destruct (Infra3_tm_subst_tm_tm_tm_subst_tm_tm_mut a1 a2 x1 x2) as (HH&_); auto. Qed.

(** substituting a variable by itself is the identity *)
Lemma Infra3_tm_subst_self_mut : forall x,
  (forall t, tm_subst_tm_tm (a_Var_f x) x t = t) /\
  (forall t, tm_subst_tm_brs (a_Var_f x) x t = t) /\
  (forall t, tm_subst_tm_co (a_Var_f x) x t = t) /\
  (forall t, tm_subst_tm_constraint (a_Var_f x) x t = t).
Proof.
  intros x.
  apply tm_mutind; intros; simpl;
  first
  [ (destruct (x == x0); [subst; reflexivity | reflexivity])
  | (f_equal; auto) ].
Qed.

Lemma Infra3_co_subst_self_mut : forall c,
  (forall t, co_subst_co_tm (g_Var_f c) c t = t) /\
  (forall t, co_subst_co_brs (g_Var_f c) c t = t) /\
  (forall t, co_subst_co_co (g_Var_f c) c t = t) /\
  (forall t, co_subst_co_constraint (g_Var_f c) c t = t).
Proof.
  intros c.
  apply tm_mutind; intros; simpl;
  first
  [ (destruct (c == c0); [subst; reflexivity | reflexivity])
  | (f_equal; auto) ].
Qed.

Lemma tm_subst_tm_tm_self : forall x t, tm_subst_tm_tm (a_Var_f x) x t = t.
Proof. intros x t. destruct (Infra3_tm_subst_self_mut x) as (H&_). apply H. Qed.
Lemma tm_subst_tm_co_self : forall x g, tm_subst_tm_co (a_Var_f x) x g = g.
Proof. intros x t. destruct (Infra3_tm_subst_self_mut x) as (_&_&H&_). apply H. Qed.
Lemma tm_subst_tm_constraint_self : forall x p, tm_subst_tm_constraint (a_Var_f x) x p = p.
Proof. intros x t. destruct (Infra3_tm_subst_self_mut x) as (_&_&_&H). apply H. Qed.
Lemma co_subst_co_tm_self : forall c t, co_subst_co_tm (g_Var_f c) c t = t.
Proof. intros x t. destruct (Infra3_co_subst_self_mut x) as (H&_). apply H. Qed.
Lemma co_subst_co_co_self : forall c g, co_subst_co_co (g_Var_f c) c g = g.
Proof. intros x t. destruct (Infra3_co_subst_self_mut x) as (_&_&H&_). apply H. Qed.
Lemma co_subst_co_constraint_self : forall c p, co_subst_co_constraint (g_Var_f c) c p = p.
Proof. intros x t. destruct (Infra3_co_subst_self_mut x) as (_&_&_&H). apply H. Qed.

(* ===== module AnnWeak ===== *)

(** * Basic structural properties of the annotated system: contexts, scope, local closure,
    available-props monotonicity/normalization, weakening. *)

(** ** Well-formed contexts *)
Lemma AnnWeak_AnnCtx_mut :
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G) /\
  (forall G, AnnCtx G -> AnnCtx G).
Proof.
  apply Ann_mutind; intros; eauto using An_Empty, An_ConsTm, An_ConsCo.
Qed.

Lemma AnnTyping_AnnCtx : forall G a A, AnnTyping G a A -> AnnCtx G.
Proof. apply AnnWeak_AnnCtx_mut. Qed.
Lemma AnnPropWff_AnnCtx : forall G phi, AnnPropWff G phi -> AnnCtx G.
Proof. apply AnnWeak_AnnCtx_mut. Qed.
Lemma AnnIso_AnnCtx : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx G.
Proof. apply AnnWeak_AnnCtx_mut. Qed.
Lemma AnnDefEq_AnnCtx : forall G D g a b, AnnDefEq G D g a b -> AnnCtx G.
Proof. apply AnnWeak_AnnCtx_mut. Qed.
Lemma AnnCtx_uniq : forall G, AnnCtx G -> uniq G.
Proof.
  intros G H. induction H.
  - apply uniq_nil.
  - change (uniq ((x, Tm A) :: G)). apply uniq_cons; auto.
  - change (uniq ((c, Co phi) :: G)). apply uniq_cons; auto.
Qed.

(** ** Monotonicity and normalization of the set of available coercion variables *)
Lemma AnnWeak_D_mono_mut :
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D', D [<=] D' -> AnnIso G D' g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D', D [<=] D' -> AnnDefEq G D' g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply Ann_mutind; intros; try exact I.
  all: first
    [ eapply An_PiCong with (L := L)
    | eapply An_AbsCong with (L := L)
    | eapply An_CPiCong with (L := L)
    | eapply An_CAbsCong with (L := L)
    | econstructor ].
  all: try (intros; eauto; fail).
  all: eauto.
  all: try (intros x Hx; eapply H; eauto).
Qed.

Lemma AnnDefEq_D_mono : forall G D g a b, AnnDefEq G D g a b -> forall D', D [<=] D' -> AnnDefEq G D' g a b.
Proof. apply AnnWeak_D_mono_mut. Qed.
Lemma AnnIso_D_mono : forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D', D [<=] D' -> AnnIso G D' g p1 p2.
Proof. apply AnnWeak_D_mono_mut. Qed.

Lemma AnnWeak_DefEq_dom_inter : forall G g a b,
  AnnDefEq G (AtomSetImpl.inter (dom G) (dom G)) g a b -> AnnDefEq G (dom G) g a b.
Proof. intros. eapply AnnDefEq_D_mono; eauto. fsetdec. Qed.

Ltac aw_notin := match goal with Hx : ?x `notin` ?A \u ?B |- _ =>
  let H1 := fresh "Hn" in let H2 := fresh "Hn" in
  assert (H1 : x `notin` A) by fsetdec; assert (H2 : x `notin` B) by fsetdec; clear Hx end.

Lemma AnnWeak_D_norm_mut :
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnIso G (AtomSetImpl.inter D (dom G)) g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (AtomSetImpl.inter D (dom G)) g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply Ann_mutind; intros; try exact I.
  all: first
    [ eapply An_PiCong with (L := L \u D)
    | eapply An_AbsCong with (L := L \u D)
    | eapply An_CPiCong with (L := L \u D)
    | eapply An_CAbsCong with (L := L \u D)
    | econstructor ].
  all: try (intros; eauto using AnnWeak_DefEq_dom_inter; fail).
  all: try (apply binds_In in H; fsetdec).
  all: try (intros x Hx; repeat aw_notin;
        match goal with |- AnnDefEq (?y ~ ?s ++ ?G) (AtomSetImpl.inter ?D (dom ?G)) _ _ _ =>
          eapply AnnDefEq_D_mono with (D := AtomSetImpl.inter D (dom (y ~ s ++ G))); [ eauto | simpl; fsetdec ] end).
  all: eauto using AnnWeak_DefEq_dom_inter.
Qed.

Lemma AnnDefEq_D_norm : forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (AtomSetImpl.inter D (dom G)) g a b.
Proof. apply AnnWeak_D_norm_mut. Qed.
Lemma AnnIso_D_norm : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnIso G (AtomSetImpl.inter D (dom G)) g p1 p2.
Proof. apply AnnWeak_D_norm_mut. Qed.
Lemma AnnDefEq_D_dom : forall G D g a b, AnnDefEq G D g a b -> AnnDefEq G (dom G) g a b.
Proof.
  intros. eapply AnnDefEq_D_mono; [ apply AnnDefEq_D_norm; eauto | fsetdec ].
Qed.
Lemma AnnIso_D_dom : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnIso G (dom G) g p1 p2.
Proof.
  intros. eapply AnnIso_D_mono; [ apply AnnIso_D_norm; eauto | fsetdec ].
Qed.

(** ** Local closure of well-annotated things *)
Lemma AnnWeak_lc_Pi_open : forall rho A B a, lc_tm (a_Pi rho A B) -> lc_tm a -> lc_tm (open_tm_wrt_tm B a).
Proof.
  intros rho A B a H Ha. inversion H; subst.
  pick fresh x for (fv_tm_tm_tm B). apply lc_open_tm_wrt_tm with (x := x); auto.
Qed.
Lemma AnnWeak_lc_CPi_open : forall phi B g, lc_tm (a_CPi phi B) -> lc_co g -> lc_tm (open_tm_wrt_co B g).
Proof.
  intros phi B g H Hg. inversion H; subst.
  pick fresh x for (fv_co_co_tm B). apply lc_open_tm_wrt_co with (c := x); auto.
Qed.
Lemma AnnWeak_lc_Pi_inv : forall rho A B, lc_tm (a_Pi rho A B) -> lc_tm A.
Proof. intros. inversion H; auto. Qed.
Lemma AnnWeak_lc_CPi_inv : forall phi B, lc_tm (a_CPi phi B) -> lc_constraint phi.
Proof. intros. inversion H; auto. Qed.
Lemma AnnWeak_lc_Eq_inv : forall a b A, lc_constraint (Eq a b A) -> lc_tm a /\ lc_tm b /\ lc_tm A.
Proof. intros. inversion H; auto. Qed.

Ltac AnnWeak_sp3 := refine (conj _ (conj _ _)).

Lemma AnnWeak_lc_mut :
  (forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A) /\
  (forall G phi, AnnPropWff G phi -> lc_constraint phi) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> lc_co g /\ lc_tm a /\ lc_tm b) /\
  (forall G, AnnCtx G ->
    (forall x A, binds x (Tm A) G -> lc_tm A) /\ (forall c phi, binds c (Co phi) G -> lc_constraint phi)).
Proof.
  apply Ann_mutind; intros.
  - (* An_Star *) split; constructor.
  - (* An_Var *) split; [ constructor | eapply (proj1 H); eauto ].
  - (* An_Pi *)
    split; [ | constructor ].
    pick fresh x for (L \u fv_tm_tm_tm B).
    apply lc_a_Pi_exists with (x := x); auto.
    + apply H0.
    + apply (proj1 (H x ltac:(auto))).
  - (* An_Abs *)
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_tm_tm_tm B).
    destruct (H0 x ltac:(auto)) as [Ha HB].
    split.
    + apply lc_a_Abs_exists with (x := x); auto. apply H.
    + apply lc_a_Pi_exists with (x := x); auto. apply H.
  - (* An_App *)
    destruct H as [Hb HP]. destruct H0 as [Ha HA].
    split; [ constructor; auto | eapply AnnWeak_lc_Pi_open; eauto ].
  - (* An_Conv *)
    destruct H as [Ha _]. destruct H0 as [Hg [_ HB]]. destruct H1 as [HB' _].
    split; [ constructor; auto | auto ].
  - (* An_CPi *)
    split; [ | constructor ].
    pick fresh c for (L \u fv_co_co_tm B).
    apply lc_a_CPi_exists with (c := c); auto.
    apply (proj1 (H0 c ltac:(auto))).
  - (* An_CAbs *)
    pick fresh c for (L \u fv_co_co_tm a \u fv_co_co_tm B).
    destruct (H0 c ltac:(auto)) as [Ha HB].
    split.
    + apply lc_a_CAbs_exists with (c := c); auto.
    + apply lc_a_CPi_exists with (c := c); auto.
  - (* An_CApp *)
    destruct H as [Ha HC]. destruct H0 as [Hg _].
    split; [ constructor; auto | eapply AnnWeak_lc_CPi_open; eauto ].
  - (* An_Fam *)
    split; [ constructor | apply H0 ].
  - (* An_Wff *)
    destruct H as [? ?]. destruct H0 as [? ?]. constructor; auto.
  - (* An_PropCong *)
    destruct H as [Hg1 [HA1 HA2]]. destruct H0 as [Hg2 [HB1 HB2]].
    destruct (AnnWeak_lc_Eq_inv _ _ _ H1) as [_ [_ HA]].
    AnnWeak_sp3; auto. constructor; auto.
  - (* An_CPiFst *)
    destruct H as [Hg [HC1 HC2]].
    AnnWeak_sp3; auto.
    + constructor; auto.
    + eapply AnnWeak_lc_CPi_inv; eauto.
    + eapply AnnWeak_lc_CPi_inv; eauto.
  - (* An_IsoSym *)
    destruct H as [? [? ?]]. AnnWeak_sp3; auto. constructor; auto.
  - (* An_IsoConv *)
    destruct H as [Hg [? ?]]. AnnWeak_sp3; auto. constructor; auto.
  - (* An_Assn *)
    destruct H as [_ H]. split; [ constructor | ].
    apply H in b0. apply AnnWeak_lc_Eq_inv in b0. tauto.
  - (* An_Refl *)
    destruct H as [? ?]. AnnWeak_sp3; auto. constructor; auto.
  - (* An_EraseEq *)
    destruct H as [? ?]. destruct H0 as [? ?]. destruct H1 as [? [? ?]].
    AnnWeak_sp3; auto. constructor; auto.
  - (* An_Sym *)
    destruct H2 as [? [? ?]]. AnnWeak_sp3; auto. constructor; auto.
  - (* An_Trans *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    AnnWeak_sp3; auto. constructor; auto.
  - (* An_Beta *)
    destruct H as [? ?]. destruct H0 as [? ?]. AnnWeak_sp3; auto. constructor; auto.
  - (* An_PiCong *)
    destruct H as [Hg1 [HA1 HA2]].
    destruct H1 as [HP1 _]. destruct H3 as [HP3 _].
    AnnWeak_sp3; auto.
    + pick fresh x for (L \u fv_tm_tm_co g2).
      apply lc_g_PiCong_exists with (x := x); auto. apply (proj1 (H0 x ltac:(auto))).
  - (* An_AbsCong *)
    destruct H as [Hg1 [HA1 HA2]].
    destruct H1 as [HA1' _]. destruct H2 as [HA2' _].
    AnnWeak_sp3; auto.
    + pick fresh x for (L \u fv_tm_tm_co g2).
      apply lc_g_AbsCong_exists with (x := x); auto. apply (proj1 (H0 x ltac:(auto))).
    + pick fresh x for (L \u fv_tm_tm_tm b1).
      apply lc_a_Abs_exists with (x := x); auto.
      apply (proj1 (proj2 (H0 x ltac:(auto)))).
    + pick fresh x for (L \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b2).
      apply lc_a_Abs_exists with (x := x); auto.
      rewrite (e x ltac:(auto)).
      apply lc_open_tm_wrt_tm with (x := x).
      * auto.
      * apply (proj2 (proj2 (H0 x ltac:(auto)))).
      * constructor; [ constructor | constructor; auto ].
  - (* An_AppCong *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. destruct H1 as [? ?]. destruct H2 as [? ?].
    AnnWeak_sp3; auto. constructor; auto.
  - (* An_PiFst *)
    destruct H as [? [? ?]]. AnnWeak_sp3; auto. constructor; auto.
    + eapply AnnWeak_lc_Pi_inv; eauto.
    + eapply AnnWeak_lc_Pi_inv; eauto.
  - (* An_PiSnd *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. destruct H1 as [? ?]. destruct H2 as [? ?].
    AnnWeak_sp3; auto.
    + constructor; auto.
    + eapply AnnWeak_lc_Pi_open; eauto.
    + eapply AnnWeak_lc_Pi_open; eauto.
  - (* An_CPiCong *)
    destruct H as [? [? ?]]. destruct H1 as [? ?]. destruct H2 as [? ?]. destruct H3 as [? ?].
    AnnWeak_sp3; auto.
    pick fresh c for (L \u fv_co_co_co g3).
    apply lc_g_CPiCong_exists with (c := c); auto. apply (proj1 (H0 c ltac:(auto))).
  - (* An_CAbsCong *)
    destruct H as [? [? ?]]. destruct H1 as [? ?]. destruct H2 as [? ?]. destruct H3 as [? ?].
    destruct H4 as [? [? ?]].
    AnnWeak_sp3; auto.
    pick fresh c for (L \u fv_co_co_co g3).
    apply lc_g_CAbsCong_exists with (c := c); auto. apply (proj1 (H0 c ltac:(auto))).
  - (* An_CAppCong *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. destruct H1 as [? [? ?]].
    destruct H2 as [? ?]. destruct H3 as [? ?].
    AnnWeak_sp3; auto. constructor; auto.
  - (* An_CPiSnd *)
    destruct H as [? [HC1 HC2]]. destruct H0 as [? [? ?]]. destruct H1 as [? [? ?]].
    AnnWeak_sp3; auto.
    + constructor; auto.
    + eapply AnnWeak_lc_CPi_open; eauto.
    + eapply AnnWeak_lc_CPi_open; eauto.
  - (* An_Cast *)
    destruct H as [? [? ?]]. destruct H0 as [? [? HE]].
    apply AnnWeak_lc_Eq_inv in HE. AnnWeak_sp3; try tauto. constructor; auto.
  - (* An_IsoSnd *)
    destruct H as [? [HE1 HE2]].
    apply AnnWeak_lc_Eq_inv in HE1. apply AnnWeak_lc_Eq_inv in HE2.
    AnnWeak_sp3; try tauto. constructor; auto.
  - (* An_Empty *)
    split; intros y B Hb; exfalso; revert Hb; apply binds_nil_iff; trivial.
  - (* An_ConsTm *)
    destruct H as [H1 H2]. destruct H0 as [HA _].
    split; intros y B Hb.
    + apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb]; [ inversion Hb; subst; auto | eapply H1; eauto ].
    + apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb]; [ congruence | eapply H2; eauto ].
  - (* An_ConsCo *)
    destruct H as [H1 H2].
    split; intros y B Hb.
    + apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb]; [ congruence | eapply H1; eauto ].
    + apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb]; [ inversion Hb; subst; auto | eapply H2; eauto ].
Qed.

Lemma AnnTyping_lc : forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A.
Proof. apply AnnWeak_lc_mut. Qed.
Lemma AnnPropWff_lc : forall G phi, AnnPropWff G phi -> lc_constraint phi.
Proof. apply AnnWeak_lc_mut. Qed.
Lemma AnnIso_lc : forall G D g p1 p2, AnnIso G D g p1 p2 -> lc_co g /\ lc_constraint p1 /\ lc_constraint p2.
Proof. apply AnnWeak_lc_mut. Qed.
Lemma AnnDefEq_lc : forall G D g a b, AnnDefEq G D g a b -> lc_co g /\ lc_tm a /\ lc_tm b.
Proof. apply AnnWeak_lc_mut. Qed.
Lemma AnnCtx_lc : forall G, AnnCtx G ->
  (forall x A, binds x (Tm A) G -> lc_tm A) /\ (forall c phi, binds c (Co phi) G -> lc_constraint phi).
Proof. apply AnnWeak_lc_mut. Qed.

(** ** Scope: free variables of well-annotated things are in the domain of the context *)
Ltac aw_sc_destr :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Lemma AnnWeak_strip : forall S S' (G : context) x, S [<=] S' -> S' [<=] add x (dom G) -> x `notin` S -> S [<=] dom G.
Proof. intros. fsetdec. Qed.

Ltac aw_strip x s l h Fr :=
  pose proof (AnnWeak_strip _ _ _ x l h ltac:(clear - Fr; fsetdec)) as s.

Ltac aw_fsd :=
  repeat match goal with
  | H : ?T |- _ =>
    lazymatch T with
    | _ [<=] _ => fail
    | _ `notin` _ => fail
    | _ `in` _ => fail
    | _ [=] _ => fail
    | _ => clear H
    end
  end;
  fsetdec.

Ltac aw_sc_simple :=
  intros; aw_sc_destr; simpl in *; repeat split; aw_fsd.

Lemma AnnWeak_scope_mut :
  (forall G a A, AnnTyping G a A ->
    fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
  (forall G phi, AnnPropWff G phi ->
    fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
    fv_tm_tm_co g [<=] dom G /\ fv_co_co_co g [<=] dom G /\
    fv_tm_tm_constraint p1 [<=] dom G /\ fv_co_co_constraint p1 [<=] dom G /\
    fv_tm_tm_constraint p2 [<=] dom G /\ fv_co_co_constraint p2 [<=] dom G) /\
  (forall G D g a b, AnnDefEq G D g a b ->
    fv_tm_tm_co g [<=] dom G /\ fv_co_co_co g [<=] dom G /\
    fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\
    fv_tm_tm_tm b [<=] dom G /\ fv_co_co_tm b [<=] dom G) /\
  (forall G, AnnCtx G ->
    (forall x A, binds x (Tm A) G -> fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
    (forall c phi, binds c (Co phi) G -> fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G)).
Proof.
  apply Ann_mutind.
  - (* An_Star *) aw_sc_simple.
  - (* An_Var *)
    intros G x A HC IH b. destruct IH as [IH _]. destruct (IH _ _ b). apply binds_In in b.
    simpl. repeat split; try fsetdec. 
  - (* An_Pi *)
    intros L G rho A B H IH HA IHA. aw_sc_destr.
    pick fresh x for (L \u fv_tm_tm_tm B \u fv_co_co_tm B \u dom G).
    destruct (IH x ltac:(auto)) as [h1 [h2 _]].
    aw_strip x s1 (fv_tm_tm_tm_open_tm_wrt_tm_lower B (a_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_tm_open_tm_wrt_tm_lower B (a_Var_f x)) h2 Fr.
    clear h1 h2 Fr IH. simpl. repeat split; aw_fsd.
  - (* An_Abs *)
    intros L G rho A a B HA IHA H IH HR. aw_sc_destr.
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_co_co_tm a \u fv_tm_tm_tm B \u fv_co_co_tm B \u dom G).
    destruct (IH x ltac:(auto)) as [h1 [h2 [h3 h4]]].
    aw_strip x s1 (fv_tm_tm_tm_open_tm_wrt_tm_lower a (a_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_tm_open_tm_wrt_tm_lower a (a_Var_f x)) h2 Fr.
    aw_strip x s3 (fv_tm_tm_tm_open_tm_wrt_tm_lower B (a_Var_f x)) h3 Fr.
    aw_strip x s4 (fv_co_co_tm_open_tm_wrt_tm_lower B (a_Var_f x)) h4 Fr.
    clear h1 h2 h3 h4 Fr IH. simpl. repeat split; aw_fsd.
  - (* An_App *)
    intros G b rho a B A Hb IHb Ha IHa. aw_sc_destr.
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B a).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B a).
    simpl in *. repeat split; aw_fsd.
  - (* An_Conv *) aw_sc_simple.
  - (* An_CPi *)
    intros L G phi B Hp IHp H IH. aw_sc_destr.
    pick fresh x for (L \u fv_tm_tm_tm B \u fv_co_co_tm B \u dom G).
    destruct (IH x ltac:(auto)) as [h1 [h2 _]].
    aw_strip x s1 (fv_tm_tm_tm_open_tm_wrt_co_lower B (g_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_tm_open_tm_wrt_co_lower B (g_Var_f x)) h2 Fr.
    clear h1 h2 Fr IH. simpl. repeat split; aw_fsd.
  - (* An_CAbs *)
    intros L G phi a B Hp IHp H IH. aw_sc_destr.
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_co_co_tm a \u fv_tm_tm_tm B \u fv_co_co_tm B \u dom G).
    destruct (IH x ltac:(auto)) as [h1 [h2 [h3 h4]]].
    aw_strip x s1 (fv_tm_tm_tm_open_tm_wrt_co_lower a (g_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_tm_open_tm_wrt_co_lower a (g_Var_f x)) h2 Fr.
    aw_strip x s3 (fv_tm_tm_tm_open_tm_wrt_co_lower B (g_Var_f x)) h3 Fr.
    aw_strip x s4 (fv_co_co_tm_open_tm_wrt_co_lower B (g_Var_f x)) h4 Fr.
    clear h1 h2 h3 h4 Fr IH. simpl. repeat split; aw_fsd.
  - (* An_CApp *)
    intros G a1 g B a b A1 H IH Hg IHg. aw_sc_destr.
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B g).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B g).
    simpl in *. repeat split; aw_fsd.
  - (* An_Fam *)
    intros G F A a HC IHC b H IH. aw_sc_destr.
    simpl in *. repeat split; aw_fsd.
  - (* An_Wff *) aw_sc_simple.
  - (* An_PropCong *) aw_sc_simple.
  - (* An_CPiFst *) aw_sc_simple.
  - (* An_IsoSym *) aw_sc_simple.
  - (* An_IsoConv *) aw_sc_simple.
  - (* An_Assn *)
    intros G D c a b A HC IHC b0 Hin. destruct IHC as [_ IHC]. destruct (IHC _ _ b0) as [h1 h2].
    apply binds_In in b0. simpl in *. repeat split; aw_fsd.
  - (* An_Refl *) aw_sc_simple.
  - (* An_EraseEq *) aw_sc_simple.
  - (* An_Sym *) aw_sc_simple.
  - (* An_Trans *) aw_sc_simple.
  - (* An_Beta *) aw_sc_simple.
  - (* An_PiCong *)
    intros L G D rho g1 g2 A1 B1 A2 B3 B2 Hg IHg Hc IHc e H1 IH1 H2 IH2 H3 IH3. aw_sc_destr.
    pick fresh x for (L \u dom G \u fv_tm_tm_co g2 \u fv_co_co_co g2).
    destruct (IHc x ltac:(auto)) as [h1 [h2 _]].
    aw_strip x s1 (fv_tm_tm_co_open_co_wrt_tm_lower g2 (a_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_co_open_co_wrt_tm_lower g2 (a_Var_f x)) h2 Fr.
    clear h1 h2 Fr IHc. simpl in *. repeat split; aw_fsd.
  - (* An_AbsCong *)
    intros L G D rho g1 g2 A1 b1 A2 b3 b2 B Hg IHg Hc IHc e HA1 IHA1 HA2 IHA2 R1 R3 Hb2 IHb2. aw_sc_destr.
    pick fresh x for (L \u dom G \u fv_tm_tm_co g2 \u fv_co_co_co g2 \u fv_tm_tm_tm b1 \u fv_co_co_tm b1
                        \u fv_tm_tm_tm b3 \u fv_co_co_tm b3).
    destruct (IHc x ltac:(auto)) as [h1 [h2 [h3 [h4 _]]]].
    aw_strip x s1 (fv_tm_tm_co_open_co_wrt_tm_lower g2 (a_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_co_open_co_wrt_tm_lower g2 (a_Var_f x)) h2 Fr.
    aw_strip x s3 (fv_tm_tm_tm_open_tm_wrt_tm_lower b1 (a_Var_f x)) h3 Fr.
    aw_strip x s4 (fv_co_co_tm_open_tm_wrt_tm_lower b1 (a_Var_f x)) h4 Fr.
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_lower b3 (a_Var_f x)) as l3.
    pose proof (fv_co_co_tm_open_tm_wrt_tm_lower b3 (a_Var_f x)) as l4.
    rewrite (e x ltac:(auto)) in l3, l4.
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper b2 (a_Conv (a_Var_f x) (g_Sym g1))) as u3.
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper b2 (a_Conv (a_Var_f x) (g_Sym g1))) as u4.
    simpl in l3, l4, u3, u4.
    assert (t3 : fv_tm_tm_tm b3 [<=] union (fv_tm_tm_tm b2) (add x (fv_tm_tm_co g1))) by (clear - l3 u3; fsetdec).
    assert (t4 : fv_co_co_tm b3 [<=] union (fv_co_co_tm b2) (fv_co_co_co g1)) by (clear - l4 u4; fsetdec).
    assert (n3 : x `notin` fv_tm_tm_tm b3) by (clear - Fr; fsetdec).
    assert (n4 : x `notin` fv_co_co_tm b3) by (clear - Fr; fsetdec).
    clear h1 h2 h3 h4 Fr IHc l3 l4 u3 u4. simpl in *. repeat split; aw_fsd.
  - (* An_AppCong *) aw_sc_simple.
  - (* An_PiFst *) aw_sc_simple.
  - (* An_PiSnd *)
    intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 H1 IH1 H2 IH2 H3 IH3 H4 IH4. aw_sc_destr.
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B1 a1).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B1 a1).
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B2 a2).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B2 a2).
    simpl in *. repeat split; aw_fsd.
  - (* An_CPiCong *)
    intros L G D g1 g3 phi1 B1 phi2 B3 B2 Hg IHg Hc IHc e H1 IH1 H2 IH2 H3 IH3. aw_sc_destr.
    pick fresh x for (L \u dom G \u fv_tm_tm_co g3 \u fv_co_co_co g3).
    destruct (IHc x ltac:(auto)) as [h1 [h2 _]].
    aw_strip x s1 (fv_tm_tm_co_open_co_wrt_co_lower g3 (g_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_co_open_co_wrt_co_lower g3 (g_Var_f x)) h2 Fr.
    clear h1 h2 Fr IHc. simpl in *. repeat split; aw_fsd.
  - (* An_CAbsCong *)
    intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 Hg IHg Hc IHc e H1 IH1 H2 IH2 H3 IH3 H4 IH4. aw_sc_destr.
    pick fresh x for (L \u dom G \u fv_tm_tm_co g3 \u fv_co_co_co g3).
    destruct (IHc x ltac:(auto)) as [h1 [h2 _]].
    aw_strip x s1 (fv_tm_tm_co_open_co_wrt_co_lower g3 (g_Var_f x)) h1 Fr.
    aw_strip x s2 (fv_co_co_co_open_co_wrt_co_lower g3 (g_Var_f x)) h2 Fr.
    clear h1 h2 Fr IHc. simpl in *. repeat split; aw_fsd.
  - (* An_CAppCong *) aw_sc_simple.
  - (* An_CPiSnd *)
    intros G D g1 g2 g3 B1 B2 a a' A b b' B H1 IH1 H2 IH2 H3 IH3. aw_sc_destr.
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B1 g2).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B1 g2).
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B2 g3).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B2 g3).
    simpl in *. repeat split; aw_fsd.
  - (* An_Cast *) aw_sc_simple.
  - (* An_IsoSnd *) aw_sc_simple.
  - (* An_Empty *)
    split; intros y B Hb; exfalso; revert Hb; apply binds_nil_iff; trivial.
  - (* An_ConsTm *)
    intros G x A HC IHC HA IHA Hx. destruct IHC as [H1 H2]. aw_sc_destr.
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[? Hb] | Hb].
    + inversion Hb; subst. simpl. split; fsetdec.
    + destruct (H1 _ _ Hb). simpl. split; fsetdec.
    + congruence.
    + destruct (H2 _ _ Hb). simpl. split; fsetdec.
  - (* An_ConsCo *)
    intros G c phi HC IHC HA IHA Hx. destruct IHC as [H1 H2]. aw_sc_destr.
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[? Hb] | Hb].
    + congruence.
    + destruct (H1 _ _ Hb). simpl. split; fsetdec.
    + inversion Hb; subst. simpl. split; fsetdec.
    + destruct (H2 _ _ Hb). simpl. split; fsetdec.
Qed.

Lemma AnnTyping_scope : forall G a A, AnnTyping G a A ->
  fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G.
Proof. apply AnnWeak_scope_mut. Qed.
Lemma AnnPropWff_scope : forall G phi, AnnPropWff G phi ->
  fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G.
Proof. apply AnnWeak_scope_mut. Qed.
Lemma AnnIso_scope : forall G D g p1 p2, AnnIso G D g p1 p2 ->
  fv_tm_tm_co g [<=] dom G /\ fv_co_co_co g [<=] dom G /\
  fv_tm_tm_constraint p1 [<=] dom G /\ fv_co_co_constraint p1 [<=] dom G /\
  fv_tm_tm_constraint p2 [<=] dom G /\ fv_co_co_constraint p2 [<=] dom G.
Proof. apply AnnWeak_scope_mut. Qed.
Lemma AnnDefEq_scope : forall G D g a b, AnnDefEq G D g a b ->
  fv_tm_tm_co g [<=] dom G /\ fv_co_co_co g [<=] dom G /\
  fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\
  fv_tm_tm_tm b [<=] dom G /\ fv_co_co_tm b [<=] dom G.
Proof. apply AnnWeak_scope_mut. Qed.
(** entries of a well-formed context are well-scoped w.r.t. the whole context *)
Lemma AnnCtx_scope : forall G, AnnCtx G ->
  (forall x A, binds x (Tm A) G -> fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
  (forall c phi, binds c (Co phi) G -> fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G).
Proof. apply AnnWeak_scope_mut. Qed.

(** ** Weakening *)
Lemma AnnWeak_ext_Tm : forall G x A, AnnTyping G A a_Star -> x `notin` dom G -> AnnCtx (x ~ Tm A ++ G).
Proof. intros. apply An_ConsTm; auto. eapply AnnTyping_AnnCtx; eauto. Qed.
Lemma AnnWeak_ext_Co : forall G c phi, AnnPropWff G phi -> c `notin` dom G -> AnnCtx (c ~ Co phi ++ G).
Proof. intros. apply An_ConsCo; auto. eapply AnnPropWff_AnnCtx; eauto. Qed.

Definition AnnWeak_incl (G G' : context) : Prop := forall x s, binds x s G -> binds x s G'.

Lemma AnnWeak_incl_cons : forall G G' x s, AnnWeak_incl G G' -> AnnWeak_incl (x ~ s ++ G) (x ~ s ++ G').
Proof.
  intros G G' x s H y t Hb. apply binds_cons_iff in Hb. apply binds_cons_iff.
  destruct Hb as [? | Hb]; [ left; auto | right; apply H; auto ].
Qed.
Lemma AnnWeak_incl_dom : forall G G', AnnWeak_incl G G' -> dom G [<=] dom G'.
Proof.
  intros G G' H y Hy. destruct (binds_In_inv _ _ _ Hy) as [a Hb].
  eapply binds_In. apply H. eauto.
Qed.
Lemma AnnWeak_DefEq_dom : forall G G' g a b,
  AnnDefEq G' (dom G) g a b -> AnnWeak_incl G G' -> AnnDefEq G' (dom G') g a b.
Proof. intros. eapply AnnDefEq_D_mono; eauto. apply AnnWeak_incl_dom; auto. Qed.

Lemma AnnWeak_inv_Pi : forall G rho A B, AnnTyping G (a_Pi rho A B) a_Star -> AnnTyping G A a_Star.
Proof. intros. inversion H; subst; auto. Qed.
Lemma AnnWeak_inv_CPi : forall G phi B, AnnTyping G (a_CPi phi B) a_Star -> AnnPropWff G phi.
Proof. intros. inversion H; subst; auto. Qed.
Lemma AnnWeak_inv_CAbs : forall G phi a B, AnnTyping G (a_CAbs phi a) (a_CPi phi B) -> AnnPropWff G phi.
Proof. intros. inversion H; subst; auto. Qed.

Hint Extern 2 (binds _ _ _) => match goal with H : AnnWeak_incl _ _ |- _ => eapply H end : annweak.
Hint Resolve AnnWeak_inv_Pi AnnWeak_inv_CPi AnnWeak_inv_CAbs AnnWeak_incl_cons AnnWeak_DefEq_dom AnnWeak_ext_Tm AnnWeak_ext_Co : annweak.

Lemma AnnWeak_weaken_mut :
  (forall G a A, AnnTyping G a A -> forall G', AnnCtx G' -> AnnWeak_incl G G' -> AnnTyping G' a A) /\
  (forall G phi, AnnPropWff G phi -> forall G', AnnCtx G' -> AnnWeak_incl G G' -> AnnPropWff G' phi) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall G', AnnCtx G' -> AnnWeak_incl G G' -> AnnIso G' D g p1 p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall G', AnnCtx G' -> AnnWeak_incl G G' -> AnnDefEq G' D g a b) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply Ann_mutind; intros; try exact I.
  all: first
    [ eapply An_Pi with (L := L \u dom G')
    | eapply An_Abs with (L := L \u dom G')
    | eapply An_CPi with (L := L \u dom G')
    | eapply An_CAbs with (L := L \u dom G')
    | eapply An_PiCong with (L := L \u dom G')
    | eapply An_AbsCong with (L := L \u dom G')
    | eapply An_CPiCong with (L := L \u dom G')
    | eapply An_CAbsCong with (L := L \u dom G')
    | econstructor ].
  all: try (intros x Hx; repeat aw_notin; eauto 8 with annweak).
  all: eauto 8 with annweak.
Qed.

Lemma AnnWeak_incl_weaken : forall F G E, AnnWeak_incl (F ++ G) (F ++ E ++ G).
Proof.
  intros F G E x s Hb. apply binds_app_iff in Hb. apply binds_app_iff.
  destruct Hb as [Hb | Hb]; [ left; auto | right ].
  apply binds_app_iff. right; auto.
Qed.

Lemma AnnTyping_weaken : forall F G E a A, AnnTyping (F ++ G) a A -> AnnCtx (F ++ E ++ G) -> AnnTyping (F ++ E ++ G) a A.
Proof.
  intros. apply (proj1 AnnWeak_weaken_mut) with (G := F ++ G); auto using AnnWeak_incl_weaken.
Qed.
Lemma AnnPropWff_weaken : forall F G E phi, AnnPropWff (F ++ G) phi -> AnnCtx (F ++ E ++ G) -> AnnPropWff (F ++ E ++ G) phi.
Proof.
  intros. apply (proj1 (proj2 AnnWeak_weaken_mut)) with (G := F ++ G); auto using AnnWeak_incl_weaken.
Qed.
Lemma AnnIso_weaken : forall F G E D g p1 p2, AnnIso (F ++ G) D g p1 p2 -> AnnCtx (F ++ E ++ G) -> AnnIso (F ++ E ++ G) D g p1 p2.
Proof.
  intros. apply (proj1 (proj2 (proj2 AnnWeak_weaken_mut))) with (G := F ++ G); auto using AnnWeak_incl_weaken.
Qed.
Lemma AnnDefEq_weaken : forall F G E D g a b, AnnDefEq (F ++ G) D g a b -> AnnCtx (F ++ E ++ G) -> AnnDefEq (F ++ E ++ G) D g a b.
Proof.
  intros. apply (proj1 (proj2 (proj2 (proj2 AnnWeak_weaken_mut)))) with (G := F ++ G); auto using AnnWeak_incl_weaken.
Qed.
(** weakening at the head *)
Lemma AnnTyping_weaken_head : forall E G a A, AnnTyping G a A -> AnnCtx (E ++ G) -> AnnTyping (E ++ G) a A.
Proof. intros. apply (AnnTyping_weaken nil G E); auto. Qed.
Lemma AnnPropWff_weaken_head : forall E G phi, AnnPropWff G phi -> AnnCtx (E ++ G) -> AnnPropWff (E ++ G) phi.
Proof. intros. apply (AnnPropWff_weaken nil G E); auto. Qed.
Lemma AnnIso_weaken_head : forall E G D g p1 p2, AnnIso G D g p1 p2 -> AnnCtx (E ++ G) -> AnnIso (E ++ G) D g p1 p2.
Proof. intros. apply (AnnIso_weaken nil G E); auto. Qed.
Lemma AnnDefEq_weaken_head : forall E G D g a b, AnnDefEq G D g a b -> AnnCtx (E ++ G) -> AnnDefEq (E ++ G) D g a b.
Proof. intros. apply (AnnDefEq_weaken nil G E); auto. Qed.

(** ** Lookups in well-formed contexts *)
Lemma AnnCtx_binds_Tm : forall G x A, AnnCtx G -> binds x (Tm A) G -> AnnTyping G A a_Star.
Proof.
  intros G x A H. induction H; intros Hb.
  - exfalso. revert Hb. apply binds_nil_iff; trivial.
  - apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb].
    + inversion Hb; subst.
      apply (AnnTyping_weaken_head (x0 ~ Tm A0) G); [ auto | apply An_ConsTm; auto ].
    + apply (AnnTyping_weaken_head (x0 ~ Tm A0) G); [ eapply IHAnnCtx; eauto | apply An_ConsTm; auto ].
  - apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb].
    + congruence.
    + apply (AnnTyping_weaken_head (c ~ Co phi) G); [ eapply IHAnnCtx; eauto | apply An_ConsCo; auto ].
Qed.
Lemma AnnCtx_binds_Co : forall G c phi, AnnCtx G -> binds c (Co phi) G -> AnnPropWff G phi.
Proof.
  intros G c phi H. induction H; intros Hb.
  - exfalso. revert Hb. apply binds_nil_iff; trivial.
  - apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb].
    + congruence.
    + apply (AnnPropWff_weaken_head (x ~ Tm A) G); [ eapply IHAnnCtx; eauto | apply An_ConsTm; auto ].
  - apply binds_cons_iff in Hb. destruct Hb as [[? Hb] | Hb].
    + inversion Hb; subst.
      apply (AnnPropWff_weaken_head (c0 ~ Co phi0) G); [ auto | apply An_ConsCo; auto ].
    + apply (AnnPropWff_weaken_head (c0 ~ Co phi0) G); [ eapply IHAnnCtx; eauto | apply An_ConsCo; auto ].
Qed.
(** extending a well-formed context *)
Lemma AnnCtx_extend_Tm : forall G x A, AnnTyping G A a_Star -> x `notin` dom G -> AnnCtx (x ~ Tm A ++ G).
Proof. apply AnnWeak_ext_Tm. Qed.
Lemma AnnCtx_extend_Co : forall G c phi, AnnPropWff G phi -> c `notin` dom G -> AnnCtx (c ~ Co phi ++ G).
Proof. apply AnnWeak_ext_Co. Qed.

(* ===== module AnnSubstTm ===== *)

(** * Substitution for the annotated system *)

(** ** helper lemmas *)

Lemma AnnSubstTm_var_neq : forall a x y, x <> y -> tm_subst_tm_tm a y (a_Var_f x) = a_Var_f x.
Proof. intros; simpl; destruct (y == x); congruence. Qed.

Lemma AnnSubstTm_var_eq : forall a x, tm_subst_tm_tm a x (a_Var_f x) = a.
Proof. intros; simpl; destruct (x == x); congruence. Qed.

Lemma AnnSubstTm_open_tm : forall a y B x, lc_tm a -> x <> y ->
  tm_subst_tm_tm a y (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (tm_subst_tm_tm a y B) (a_Var_f x).
Proof. intros. rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto. rewrite AnnSubstTm_var_neq by auto. reflexivity. Qed.


Lemma AnnSubstTm_open_co_tm : forall a y g x, lc_tm a -> x <> y ->
  tm_subst_tm_co a y (open_co_wrt_tm g (a_Var_f x)) = open_co_wrt_tm (tm_subst_tm_co a y g) (a_Var_f x).
Proof. intros. rewrite tm_subst_tm_co_open_co_wrt_tm by auto. rewrite AnnSubstTm_var_neq by auto. reflexivity. Qed.

Lemma AnnSubstTm_open_tm_co : forall a y B c, lc_tm a ->
  tm_subst_tm_tm a y (open_tm_wrt_co B (g_Var_f c)) = open_tm_wrt_co (tm_subst_tm_tm a y B) (g_Var_f c).
Proof. intros. rewrite tm_subst_tm_tm_open_tm_wrt_co by auto. reflexivity. Qed.

Lemma AnnSubstTm_open_co_co : forall a y g c, lc_tm a ->
  tm_subst_tm_co a y (open_co_wrt_co g (g_Var_f c)) = open_co_wrt_co (tm_subst_tm_co a y g) (g_Var_f c).
Proof. intros. rewrite tm_subst_tm_co_open_co_wrt_co by auto. reflexivity. Qed.

Lemma AnnSubstTm_RhoCheck : forall rho x s y t, RhoCheck rho x t -> x `notin` fv_tm_tm_tm s -> 
  RhoCheck rho x (tm_subst_tm_tm s y t).
Proof.
  intros. inversion H; subst; constructor; auto.
  pose proof (fv_tm_tm_tm_tm_subst_tm_tm_tm_upper s y t). 
  assert (x `notin` remove y (fv_tm_tm_tm t)) by fsetdec. fsetdec.
Qed.

Lemma AnnSubstTm_RhoCheck_erase : forall rho x s y t, 
  RhoCheck rho x (erase_tm (open_tm_wrt_tm t (a_Var_f x))) -> lc_tm s -> x `notin` fv_tm_tm_tm s -> x <> y ->
  RhoCheck rho x (erase_tm (open_tm_wrt_tm (tm_subst_tm_tm s y t) (a_Var_f x))).
Proof.
  intros. rewrite <- AnnSubstTm_open_tm by auto. rewrite erase_tm_tm_subst_tm_tm.
  apply AnnSubstTm_RhoCheck; auto.
  pose proof (fv_tm_tm_tm_erase_tm s). fsetdec.
Qed.

Lemma AnnSubstTm_binds : forall F x A G0 y s a,
  uniq (F ++ x ~ Tm A ++ G0) -> AnnCtx G0 -> binds y s (F ++ x ~ Tm A ++ G0) ->
  (y <> x /\ binds y (tm_subst_tm_sort a x s) (map (tm_subst_tm_sort a x) F ++ G0)) \/ (y = x /\ s = Tm A).
Proof.
  intros F x A G0 y s a Hu Hc Hb.
  assert (Hu' := Hu). apply uniq_app_iff in Hu' as [Hu1 [Hu2 Hd]].
  apply uniq_app_iff in Hu2 as [Hu2 [Hu3 Hd2]].
  unfold disjoint in *. simpl_env in *.
  apply binds_app_1 in Hb as [Hb | Hb].
  - left. split.
    + intro; subst. apply binds_In in Hb. fsetdec.
    + apply binds_app_l. apply binds_map with (f := tm_subst_tm_sort a x) in Hb. auto.
  - apply binds_app_1 in Hb as [Hb | Hb].
    + apply binds_one_iff in Hb as [? ?]. right; auto.
    + left. assert (y <> x) by (intro; subst; apply binds_In in Hb; fsetdec).
      split; auto. apply binds_app_r.
      destruct (AnnCtx_scope _ Hc) as [Hs1 Hs2].
      destruct s as [B | phi]; simpl.
      * destruct (Hs1 _ _ Hb) as [Hf _]. rewrite tm_subst_tm_tm_fresh_eq; auto.
        intro. apply Hf in H0. fsetdec.
      * destruct (Hs2 _ _ Hb) as [Hf _]. rewrite tm_subst_tm_constraint_fresh_eq; auto.
        intro. apply Hf in H0. fsetdec.
Qed.

Lemma AnnSubstTm_conv_var : forall a x y g, y <> x ->
  tm_subst_tm_tm a x (a_Conv (a_Var_f y) g) = a_Conv (a_Var_f y) (tm_subst_tm_co a x g).
Proof. intros. simpl. destruct (x == y); [congruence | reflexivity]. Qed.

Lemma AnnSubstTm_eq_tm : forall a x B2 B3 g1 y, lc_tm a -> y <> x ->
  open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  open_tm_wrt_tm (tm_subst_tm_tm a x B3) (a_Var_f y) =
  open_tm_wrt_tm (tm_subst_tm_tm a x B2) (a_Conv (a_Var_f y) (g_Sym (tm_subst_tm_co a x g1))).
Proof.
  intros. apply (f_equal (tm_subst_tm_tm a x)) in H1.
  rewrite !tm_subst_tm_tm_open_tm_wrt_tm in H1 by auto.
  rewrite AnnSubstTm_var_neq in H1 by auto. rewrite AnnSubstTm_conv_var in H1 by auto. exact H1.
Qed.

Lemma AnnSubstTm_eq_co : forall a x B2 B3 g1 c, lc_tm a ->
  open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1)) ->
  open_tm_wrt_co (tm_subst_tm_tm a x B3) (g_Var_f c) =
  open_tm_wrt_co (tm_subst_tm_tm a x B2) (g_Cast (g_Var_f c) (g_Sym (tm_subst_tm_co a x g1))).
Proof.
  intros. apply (f_equal (tm_subst_tm_tm a x)) in H0.
  rewrite !tm_subst_tm_tm_open_tm_wrt_co in H0 by auto. exact H0.
Qed.
Ltac AnnSubstTm_spec_all Hty := repeat match goal with
 | IH : forall (F0 : list (atom * sort)) (x0 : atom) (A0 : tm) (G1 : list (atom * sort)) (a : tm), _ = F0 ++ x0 ~ Tm A0 ++ G1 -> AnnTyping G1 a A0 -> _ |- _ => specialize (IH _ _ _ _ _ eq_refl Hty)
end.

Lemma AnnSubstTm_main :
 (forall G b B, AnnTyping G b B -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> AnnTyping G0 a A ->
   AnnTyping (map (tm_subst_tm_sort a x) F ++ G0) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B)) /\
 (forall G phi, AnnPropWff G phi -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> AnnTyping G0 a A ->
   AnnPropWff (map (tm_subst_tm_sort a x) F ++ G0) (tm_subst_tm_constraint a x phi)) /\
 (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> AnnTyping G0 a A ->
   AnnIso (map (tm_subst_tm_sort a x) F ++ G0) D (tm_subst_tm_co a x g) (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2)) /\
 (forall G D g b1 b2, AnnDefEq G D g b1 b2 -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> AnnTyping G0 a A ->
   AnnDefEq (map (tm_subst_tm_sort a x) F ++ G0) D (tm_subst_tm_co a x g) (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2)) /\
 (forall G, AnnCtx G -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> AnnTyping G0 a A ->
   AnnCtx (map (tm_subst_tm_sort a x) F ++ G0)).
Proof.
  apply Ann_mutind.
  - (* Star *) intros G Hc IH F x A G0 a E Hty. subst G. constructor. eapply IH; eauto.
  - (* Var *) intros G y A' Hc IH Hb F x A G0 a E Hty. subst G.
    pose proof (IH _ _ _ _ _ eq_refl Hty) as Hc'.
    pose proof (AnnTyping_AnnCtx _ _ _ Hty) as Hc0.
    pose proof (AnnCtx_uniq _ Hc) as Hu.
    destruct (AnnSubstTm_binds F x A G0 y _ a Hu Hc0 Hb) as [[Hne Hb'] | [Hy Hs]].
    + rewrite AnnSubstTm_var_neq by auto. apply An_Var; auto.
    + inversion Hs; subst. rewrite AnnSubstTm_var_eq.
      assert (Hscope := AnnTyping_scope _ _ _ Hty).
      apply uniq_app_iff in Hu as [_ [Hu _]]. apply uniq_app_iff in Hu as [_ [_ Hd]].
      unfold disjoint in Hd. simpl_env in Hd.
      rewrite tm_subst_tm_tm_fresh_eq.
      * apply AnnTyping_weaken_head; auto.
      * destruct Hscope as [_ [_ [Hf _]]]. intro. apply Hf in H. fsetdec.
  - (* Pi *) intros L G rho A B H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH0 _ _ _ _ _ eq_refl Hty). pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl. eapply An_Pi with (L := L \u {{x}}).
    + intros y Hy. assert (y <> x) by fsetdec.
      specialize (IH y ltac:(fsetdec) ([(y, Tm A)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_tm in IH by auto. exact IH.
    + exact IH0.
  - (* Abs *) intros L G rho A a0 B H IH H0 IH0 H1 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    pose proof (AnnTyping_scope _ _ _ Hty) as [Hsc _].
    simpl. eapply An_Abs with (L := L \u {{x}} \u dom G0).
    + exact IH.
    + intros y Hy. assert (y <> x) by fsetdec.
      specialize (IH0 y ltac:(fsetdec) ([(y, Tm A)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_tm in IH0 by auto. rewrite AnnSubstTm_open_tm in IH0 by auto. exact IH0.
    + intros y Hy. assert (y <> x) by fsetdec.
      apply AnnSubstTm_RhoCheck_erase; auto.
  - (* App *) intros G b rho a0 B A H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). specialize (IH0 _ _ _ _ _ eq_refl Hty).
    pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply An_App; eauto.
  - (* Conv *) intros G a0 g B A H IH H0 IH0 H1 IH1 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). specialize (IH0 _ _ _ _ _ eq_refl Hty).
    specialize (IH1 _ _ _ _ _ eq_refl Hty).
    simpl in *. eapply An_Conv; eauto using AnnDefEq_D_dom.
  - (* CPi *) intros L G phi B H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl. eapply An_CPi with (L := L).
    + exact IH.
    + intros c Hc.
      specialize (IH0 c Hc ([(c, Co phi)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_tm_co in IH0 by auto. exact IH0.
  - (* CAbs *) intros L G phi a0 B H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl. eapply An_CAbs with (L := L).
    + exact IH.
    + intros c Hc.
      specialize (IH0 c Hc ([(c, Co phi)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_tm_co in IH0 by auto. rewrite AnnSubstTm_open_tm_co in IH0 by auto. exact IH0.
  - (* CApp *) intros G a1 g B a0 b A1 H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). specialize (IH0 _ _ _ _ _ eq_refl Hty).
    pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. rewrite tm_subst_tm_tm_open_tm_wrt_co by auto.
    eapply An_CApp; eauto using AnnDefEq_D_dom.
  - (* Fam *) intros G Fam A a0 Hc IH Hb H0 IH0 F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty).
    pose proof (AnnTyping_scope _ _ _ H0) as [Hs _]. simpl in Hs.
    simpl. rewrite (tm_subst_tm_tm_fresh_eq a x A) by fsetdec.
    eapply An_Fam; eauto.
  - (* Wff *) intros G a0 b A B H IH H0 IH0 e F x A0 G0 a E Hty. subst G.
    specialize (IH _ _ _ _ _ eq_refl Hty). specialize (IH0 _ _ _ _ _ eq_refl Hty).
    simpl. eapply An_Wff; eauto. rewrite !erase_tm_tm_subst_tm_tm. rewrite e. reflexivity.
  - (* PropCong *) intros G D g1 A g2 A1 B1 A2 B2 H IH H0 IH0 H1 IH1 H2 IH2 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_PropCong; eauto.
  - (* CPiFst *) intros G D g phi1 phi2 A2 B2 H IH F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_CPiFst; eauto.
  - (* IsoSym *) intros G D g phi2 phi1 H IH F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_IsoSym; eauto.
  - (* IsoConv *) intros G D a1 a2 A a1' a2' B g H IH H0 IH0 H1 IH1 e1 e2 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_IsoConv; eauto; rewrite !erase_tm_tm_subst_tm_tm; [rewrite e1 | rewrite e2]; reflexivity.
  - (* Assn *) intros G D c a0 b A Hc IH Hb Hin F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_AnnCtx _ _ _ Hty) as Hc0.
    pose proof (AnnCtx_uniq _ Hc) as Hu.
    destruct (AnnSubstTm_binds F x A0 G0 c _ a Hu Hc0 Hb) as [[Hne Hb'] | [Hy Hs]].
    + simpl in *. eapply An_Assn; eauto.
    + discriminate.
  - (* Refl *) intros G D a0 A H IH F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_Refl; eauto.
  - (* EraseEq *) intros G D a0 b g A B H IH H0 IH0 e H1 IH1 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_EraseEq; eauto using AnnDefEq_D_dom.
    rewrite !erase_tm_tm_subst_tm_tm. rewrite e. reflexivity.
  - (* Sym *) intros G D g a0 b B A g1 H IH H0 IH0 H1 IH1 H2 IH2 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_Sym; eauto using AnnDefEq_D_dom.
  - (* Trans *) intros G D g1 g2 a0 b a1 A A1 g3 H IH H0 IH0 H1 IH1 H2 IH2 H3 IH3 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_Trans; eauto using AnnDefEq_D_dom.
  - (* Beta *) intros G D a1 a2 B0 B1 H IH H0 IH0 e Hb F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. eapply An_Beta; eauto.
    + rewrite !erase_tm_tm_subst_tm_tm. rewrite e. reflexivity.
    + rewrite !erase_tm_tm_subst_tm_tm. apply Beta_tm_subst; auto using lc_tm_erase_tm.
  - (* PiCong *) intros L G D rho g1 g2 A1 B1 A2 B3 B2 H IH H0 IH0 H1 H2 IH2 H3 IH3 H4 IH4 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. eapply An_PiCong with (L := L \u {{x}}) (B2 := tm_subst_tm_tm a x B2); eauto.
    + intros y Hy. assert (y <> x) by fsetdec.
      specialize (IH0 y ltac:(fsetdec) ([(y, Tm A1)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_co_tm in IH0 by auto.
      repeat rewrite AnnSubstTm_open_tm in IH0 by auto. exact IH0.
    + intros y Hy. assert (y <> x) by fsetdec.
      apply AnnSubstTm_eq_tm; auto.
  - (* AbsCong *) intros L G D rho g1 g2 A1 b1 A2 b3 b2 B H IH H0 IH0 H1 H2 IH2 H3 IH3 H4 H5 H6 IH6 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    pose proof (AnnTyping_scope _ _ _ Hty) as [Hsc _].
    simpl in *. eapply An_AbsCong with (L := L \u {{x}} \u dom G0) (b2 := tm_subst_tm_tm a x b2) (B := tm_subst_tm_tm a x B); eauto.
    + intros y Hy. assert (y <> x) by fsetdec.
      specialize (IH0 y ltac:(fsetdec) ([(y, Tm A1)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_co_tm in IH0 by auto.
      repeat rewrite AnnSubstTm_open_tm in IH0 by auto. exact IH0.
    + intros y Hy. assert (y <> x) by fsetdec.
      apply AnnSubstTm_eq_tm; auto.
    + intros y Hy. assert (y <> x) by fsetdec.
      apply AnnSubstTm_RhoCheck_erase; auto; try (apply H4; fsetdec); try fsetdec.
    + intros y Hy. assert (y <> x) by fsetdec.
      apply AnnSubstTm_RhoCheck_erase; auto; try (apply H5; fsetdec); try fsetdec.
  - (* AppCong *) intros G D g1 rho g2 a1 a2 b1 b2 A B g3 H IH H0 IH0 H1 IH1 H2 IH2 H3 IH3 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_AppCong; eauto using AnnDefEq_D_dom.
  - (* PiFst *) intros G D g A1 A2 rho B1 B2 H IH F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_PiFst; eauto.
  - (* PiSnd *) intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 H IH H0 IH0 H1 IH1 H2 IH2 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. rewrite !tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply An_PiSnd; eauto.
  - (* CPiCong *) intros L G D g1 g3 phi1 B1 phi2 B3 B2 H IH H0 IH0 H1 H2 IH2 H3 IH3 H4 IH4 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. eapply An_CPiCong with (L := L) (B2 := tm_subst_tm_tm a x B2); eauto.
    + intros c Hc.
      specialize (IH0 c Hc ([(c, Co phi1)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_co_co in IH0 by auto.
      repeat rewrite AnnSubstTm_open_tm_co in IH0 by auto. exact IH0.
    + intros c Hc. apply AnnSubstTm_eq_co; auto.
  - (* CAbsCong *) intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 H IH H0 IH0 H1 H2 IH2 H3 IH3 H4 IH4 H5 IH5 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. eapply An_CAbsCong with (L := L) (a2 := tm_subst_tm_tm a x a2) (B1 := tm_subst_tm_tm a x B1) (B := tm_subst_tm_tm a x B) (B2 := tm_subst_tm_tm a x B2); eauto using AnnDefEq_D_dom.
    + intros c Hc.
      specialize (IH0 c Hc ([(c, Co phi1)] ++ F) x A0 G0 a eq_refl Hty).
      rewrite AnnSubstTm_open_co_co in IH0 by auto.
      repeat rewrite AnnSubstTm_open_tm_co in IH0 by auto. exact IH0.
    + intros c Hc. apply AnnSubstTm_eq_co; auto.
  - (* CAppCong *) intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 H IH H0 IH0 H1 IH1 H2 IH2 H3 IH3 H4 IH4 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_CAppCong; eauto using AnnDefEq_D_dom.
  - (* CPiSnd *) intros G D g1 g2 g3 B1 B2 a0 a' A b b' B H IH H0 IH0 H1 IH1 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. pose proof (AnnTyping_lc _ _ _ Hty) as [Hlc _].
    simpl in *. rewrite !tm_subst_tm_tm_open_tm_wrt_co by auto.
    eapply An_CPiSnd; eauto using AnnDefEq_D_dom.
  - (* Cast *) intros G D g1 g2 b b' a0 a' A B H IH H0 IH0 F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_Cast; eauto.
  - (* IsoSnd *) intros G D g A B a0 a' b b' H IH F x A0 G0 a E Hty. subst G.
    AnnSubstTm_spec_all Hty. simpl in *. eapply An_IsoSnd; eauto.
  - (* Empty *) intros F x A G0 a E Hty. destruct F; simpl in E; discriminate.
  - (* ConsTm *) intros G y A' Hc IHc Ht IHt Hn F x A G0 a E Hty.
    destruct F as [|[y' s] F'].
    + simpl in E. inversion E; subst. simpl. exact (AnnTyping_AnnCtx _ _ _ Hty).
    + simpl in E. inversion E; subst.
      specialize (IHc _ _ _ _ _ eq_refl Hty). specialize (IHt _ _ _ _ _ eq_refl Hty).
      simpl. apply An_ConsTm; auto.
  - (* ConsCo *) intros G y phi Hc IHc Ht IHt Hn F x A G0 a E Hty.
    destruct F as [|[y' s] F'].
    + simpl in E. inversion E.
    + simpl in E. inversion E; subst.
      specialize (IHc _ _ _ _ _ eq_refl Hty). specialize (IHt _ _ _ _ _ eq_refl Hty).
      simpl. apply An_ConsCo; auto.
Qed.

(** ** substitution of a term for a term variable *)
Lemma AnnTyping_tm_subst : forall F x A G a b B,
  AnnTyping (F ++ x ~ Tm A ++ G) b B -> AnnTyping G a A ->
  AnnTyping (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B).
Proof. intros. destruct AnnSubstTm_main as [H1 _]. eapply H1; eauto. Qed.
Lemma AnnPropWff_tm_subst : forall F x A G a phi,
  AnnPropWff (F ++ x ~ Tm A ++ G) phi -> AnnTyping G a A ->
  AnnPropWff (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_constraint a x phi).
Proof. intros. destruct AnnSubstTm_main as [_ [H1 _]]. eapply H1; eauto. Qed.
Lemma AnnIso_tm_subst : forall F x A G a D g p1 p2,
  AnnIso (F ++ x ~ Tm A ++ G) D g p1 p2 -> AnnTyping G a A ->
  AnnIso (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_co a x g) (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2).
Proof. intros. destruct AnnSubstTm_main as [_ [_ [H1 _]]]. eapply H1; eauto. Qed.
Lemma AnnDefEq_tm_subst : forall F x A G a D g b1 b2,
  AnnDefEq (F ++ x ~ Tm A ++ G) D g b1 b2 -> AnnTyping G a A ->
  AnnDefEq (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_co a x g) (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2).
Proof. intros. destruct AnnSubstTm_main as [_ [_ [_ [H1 _]]]]. eapply H1; eauto. Qed.
Lemma AnnCtx_tm_subst : forall F x A G a,
  AnnCtx (F ++ x ~ Tm A ++ G) -> AnnTyping G a A -> AnnCtx (map (tm_subst_tm_sort a x) F ++ G).
Proof. intros. destruct AnnSubstTm_main as [_ [_ [_ [_ H1]]]]. eapply H1; eauto. Qed.

(** ** renaming of binders (corollaries) *)
Lemma AnnSubstTm_rename_prep : forall G x y A, AnnCtx (x ~ Tm A ++ G) -> y `notin` dom G -> x <> y ->
  AnnCtx (x ~ Tm A ++ y ~ Tm A ++ G) /\ AnnTyping (y ~ Tm A ++ G) (a_Var_f y) A.
Proof.
  intros G x y A Hc Hy Hne.
  inversion Hc as [|G' x' A' Hc' Ht Hn|]; subst.
  pose proof (AnnCtx_extend_Tm G y A Ht Hy) as Hcy.
  split.
  - apply AnnCtx_extend_Tm.
    + apply AnnTyping_weaken_head; auto.
    + simpl_env. fsetdec.
  - apply An_Var; auto.
Qed.

Lemma AnnTyping_rename_tm : forall G x y A t T,
  AnnTyping (x ~ Tm A ++ G) t T -> y `notin` dom G ->
  AnnTyping (y ~ Tm A ++ G) (tm_subst_tm_tm (a_Var_f y) x t) (tm_subst_tm_tm (a_Var_f y) x T).
Proof.
  intros G x y A t T H Hy.
  destruct (x == y).
  - subst. rewrite !tm_subst_tm_tm_self. exact H.
  - pose proof (AnnTyping_AnnCtx _ _ _ H) as Hc.
    destruct (AnnSubstTm_rename_prep G x y A Hc Hy n) as [Hc2 Hv].
    assert (AnnTyping (x ~ Tm A ++ y ~ Tm A ++ G) t T).
    { apply (AnnTyping_weaken (x ~ Tm A) G (y ~ Tm A)); auto. }
    apply (AnnTyping_tm_subst nil x A (y ~ Tm A ++ G) (a_Var_f y) t T); auto.
Qed.
Lemma AnnPropWff_rename_tm : forall G x y A phi,
  AnnPropWff (x ~ Tm A ++ G) phi -> y `notin` dom G ->
  AnnPropWff (y ~ Tm A ++ G) (tm_subst_tm_constraint (a_Var_f y) x phi).
Proof.
  intros G x y A phi H Hy.
  destruct (x == y).
  - subst. rewrite tm_subst_tm_constraint_self. exact H.
  - pose proof (AnnPropWff_AnnCtx _ _ H) as Hc.
    destruct (AnnSubstTm_rename_prep G x y A Hc Hy n) as [Hc2 Hv].
    assert (AnnPropWff (x ~ Tm A ++ y ~ Tm A ++ G) phi).
    { apply (AnnPropWff_weaken (x ~ Tm A) G (y ~ Tm A)); auto. }
    apply (AnnPropWff_tm_subst nil x A (y ~ Tm A ++ G) (a_Var_f y) phi); auto.
Qed.
Lemma AnnDefEq_rename_tm : forall G x y A D g u v,
  AnnDefEq (x ~ Tm A ++ G) D g u v -> y `notin` dom G ->
  AnnDefEq (y ~ Tm A ++ G) D (tm_subst_tm_co (a_Var_f y) x g) (tm_subst_tm_tm (a_Var_f y) x u) (tm_subst_tm_tm (a_Var_f y) x v).
Proof.
  intros G x y A D g u v H Hy.
  destruct (x == y).
  - subst. rewrite tm_subst_tm_co_self, !tm_subst_tm_tm_self. exact H.
  - pose proof (AnnDefEq_AnnCtx _ _ _ _ _ H) as Hc.
    destruct (AnnSubstTm_rename_prep G x y A Hc Hy n) as [Hc2 Hv].
    assert (AnnDefEq (x ~ Tm A ++ y ~ Tm A ++ G) D g u v).
    { apply (AnnDefEq_weaken (x ~ Tm A) G (y ~ Tm A)); auto. }
    apply (AnnDefEq_tm_subst nil x A (y ~ Tm A ++ G) (a_Var_f y) D g u v); auto.
Qed.
Lemma AnnIso_rename_tm : forall G x y A D g p1 p2,
  AnnIso (x ~ Tm A ++ G) D g p1 p2 -> y `notin` dom G ->
  AnnIso (y ~ Tm A ++ G) D (tm_subst_tm_co (a_Var_f y) x g) (tm_subst_tm_constraint (a_Var_f y) x p1) (tm_subst_tm_constraint (a_Var_f y) x p2).
Proof.
  intros G x y A D g p1 p2 H Hy.
  destruct (x == y).
  - subst. rewrite tm_subst_tm_co_self, !tm_subst_tm_constraint_self. exact H.
  - pose proof (AnnIso_AnnCtx _ _ _ _ _ H) as Hc.
    destruct (AnnSubstTm_rename_prep G x y A Hc Hy n) as [Hc2 Hv].
    assert (AnnIso (x ~ Tm A ++ y ~ Tm A ++ G) D g p1 p2).
    { apply (AnnIso_weaken (x ~ Tm A) G (y ~ Tm A)); auto. }
    apply (AnnIso_tm_subst nil x A (y ~ Tm A ++ G) (a_Var_f y) D g p1 p2); auto.
Qed.

(* ===== module AnnSubstCo ===== *)

(** ** helpers for the substitution of a coercion for a coercion variable *)
Lemma AnnSubstCo_dom1 : forall (f:sort->sort) F c s G, remove c (dom (F ++ c ~ s ++ G)) [<=] dom (map f F ++ G).
Proof. intros. rewrite !dom_app, dom_map. simpl. fsetdec. Qed.
Lemma AnnSubstCo_dom2 : forall (f:sort->sort) F G E, E [<=] dom G -> E [<=] dom (map f F ++ G).
Proof. intros. rewrite !dom_app, dom_map. fsetdec. Qed.
Lemma AnnSubstCo_uniq_notin : forall (F G:context) c s, uniq (F ++ c ~ s ++ G) -> c `notin` dom G.
Proof. intros F G c s H. apply uniq_app_iff in H as [_ [H _]]. inversion H; subst. auto. Qed.
Lemma AnnSubstCo_binds_inv : forall (F G:context) c s x s', binds x s' (F ++ c ~ s ++ G) -> uniq (F ++ c ~ s ++ G) ->
 (binds x s' F /\ x <> c) \/ (x = c /\ s' = s) \/ (binds x s' G /\ x <> c).
Proof.
 intros F G c s x s' Hb Hu.
 pose proof (AnnSubstCo_uniq_notin _ _ _ _ Hu) as Hn.
 apply uniq_app_iff in Hu as [_ [_ Hd]]. unfold disjoint in Hd. rewrite dom_app in Hd. simpl in Hd.
 apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
 - left. split; auto. intro; subst. apply binds_In in Hb. fsetdec.
 - apply binds_cons_iff in Hb. destruct Hb as [[? ?]|Hb]; [right; left; auto|].
   right; right. split; auto. intro; subst. apply binds_In in Hb. fsetdec.
Qed.

(** entries of the well-formed context G are unaffected by substituting for a variable not in G *)
Lemma AnnSubstCo_sort_fresh : forall G, AnnCtx G -> forall x s, binds x s G -> forall g c, c `notin` dom G ->
  co_subst_co_sort g c s = s.
Proof.
  intros G HG x s Hb g c Hc.
  destruct (AnnCtx_scope _ HG) as [H1 H2].
  destruct s as [A|phi]; simpl.
  - destruct (H1 _ _ Hb) as [_ H]. rewrite co_subst_co_tm_fresh_eq; [reflexivity|fsetdec].
  - destruct (H2 _ _ Hb) as [_ H]. rewrite co_subst_co_constraint_fresh_eq; [reflexivity|fsetdec].
Qed.

Lemma AnnSubstCo_open_tm_tm : forall g c, lc_co g -> forall B x,
  co_subst_co_tm g c (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (co_subst_co_tm g c B) (a_Var_f x).
Proof. intros. rewrite co_subst_co_tm_open_tm_wrt_tm; auto. Qed.
Lemma AnnSubstCo_open_co_tm : forall g c, lc_co g -> forall B x,
  co_subst_co_co g c (open_co_wrt_tm B (a_Var_f x)) = open_co_wrt_tm (co_subst_co_co g c B) (a_Var_f x).
Proof. intros. rewrite co_subst_co_co_open_co_wrt_tm; auto. Qed.
Lemma AnnSubstCo_co_var : forall g c c0, c0 <> c -> co_subst_co_co g c (g_Var_f c0) = g_Var_f c0.
Proof. intros. simpl. destruct (c == c0); [congruence|reflexivity]. Qed.
Lemma AnnSubstCo_co_self : forall g c, co_subst_co_co g c (g_Var_f c) = g.
Proof. intros. simpl. destruct (c == c); [reflexivity|congruence]. Qed.
Lemma AnnSubstCo_open_tm_co : forall g c, lc_co g -> forall B c0, c0 <> c ->
  co_subst_co_tm g c (open_tm_wrt_co B (g_Var_f c0)) = open_tm_wrt_co (co_subst_co_tm g c B) (g_Var_f c0).
Proof. intros. rewrite co_subst_co_tm_open_tm_wrt_co, AnnSubstCo_co_var; auto. Qed.
Lemma AnnSubstCo_open_co_co : forall g c, lc_co g -> forall B c0, c0 <> c ->
  co_subst_co_co g c (open_co_wrt_co B (g_Var_f c0)) = open_co_wrt_co (co_subst_co_co g c B) (g_Var_f c0).
Proof. intros. rewrite co_subst_co_co_open_co_wrt_co, AnnSubstCo_co_var; auto. Qed.

Ltac AnnSubstCo_rw H :=
  repeat first
   [ rewrite AnnSubstCo_open_tm_tm in H by assumption
   | rewrite AnnSubstCo_open_co_tm in H by assumption
   | rewrite AnnSubstCo_open_tm_co in H by assumption
   | rewrite AnnSubstCo_open_co_co in H by assumption ].

Lemma AnnSubstCo_eq_tm : forall g c, lc_co g -> forall B3 B2 g1 x,
  open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1)) ->
  open_tm_wrt_tm (co_subst_co_tm g c B3) (a_Var_f x) =
  open_tm_wrt_tm (co_subst_co_tm g c B2) (a_Conv (a_Var_f x) (g_Sym (co_subst_co_co g c g1))).
Proof.
  intros g c Hlc B3 B2 g1 x H.
  apply (f_equal (co_subst_co_tm g c)) in H.
  rewrite !co_subst_co_tm_open_tm_wrt_tm in H by assumption. exact H.
Qed.
Lemma AnnSubstCo_eq_co : forall g c, lc_co g -> forall B3 B2 g1 c0, c0 <> c ->
  open_tm_wrt_co B3 (g_Var_f c0) = open_tm_wrt_co B2 (g_Cast (g_Var_f c0) (g_Sym g1)) ->
  open_tm_wrt_co (co_subst_co_tm g c B3) (g_Var_f c0) =
  open_tm_wrt_co (co_subst_co_tm g c B2) (g_Cast (g_Var_f c0) (g_Sym (co_subst_co_co g c g1))).
Proof.
  intros g c Hlc B3 B2 g1 c0 Hne H.
  apply (f_equal (co_subst_co_tm g c)) in H.
  rewrite !co_subst_co_tm_open_tm_wrt_co in H by assumption.
  change (co_subst_co_co g c (g_Cast (g_Var_f c0) (g_Sym g1))) with
    (g_Cast (co_subst_co_co g c (g_Var_f c0)) (g_Sym (co_subst_co_co g c g1))) in H.
  rewrite AnnSubstCo_co_var in H by assumption. exact H.
Qed.

Ltac AnnSubstCo_simp := simpl co_subst_co_tm; simpl co_subst_co_co; simpl co_subst_co_constraint.
Ltac AnnSubstCo_domIH IH F G g c Hg :=
  specialize (IH F eq_refl (dom G) Hg (fun _ H => H) (dom (map (co_subst_co_sort g c) F ++ G))
    (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ (fun _ H => H))).
Ltac AnnSubstCo_fin := first [ solve [eauto using AnnSubstCo_dom1, AnnSubstCo_dom2]
                             | solve [rewrite ?erase_tm_co_subst_co_tm; assumption] ].

Lemma AnnSubstCo_mut : forall c a b A G g, AnnDefEq G (dom G) g a b ->
 (forall G0 t T, AnnTyping G0 t T -> forall F, G0 = F ++ c ~ Co (Eq a b A) ++ G ->
    AnnTyping (map (co_subst_co_sort g c) F ++ G) (co_subst_co_tm g c t) (co_subst_co_tm g c T)) /\
 (forall G0 phi, AnnPropWff G0 phi -> forall F, G0 = F ++ c ~ Co (Eq a b A) ++ G ->
    AnnPropWff (map (co_subst_co_sort g c) F ++ G) (co_subst_co_constraint g c phi)) /\
 (forall G0 D h p1 p2, AnnIso G0 D h p1 p2 -> forall F, G0 = F ++ c ~ Co (Eq a b A) ++ G ->
    forall E, AnnDefEq G E g a b -> E [<=] dom G -> forall D'', remove c D [<=] D'' -> (c `in` D -> E [<=] D'') ->
    AnnIso (map (co_subst_co_sort g c) F ++ G) D'' (co_subst_co_co g c h) (co_subst_co_constraint g c p1) (co_subst_co_constraint g c p2)) /\
 (forall G0 D h u v, AnnDefEq G0 D h u v -> forall F, G0 = F ++ c ~ Co (Eq a b A) ++ G ->
    forall E, AnnDefEq G E g a b -> E [<=] dom G -> forall D'', remove c D [<=] D'' -> (c `in` D -> E [<=] D'') ->
    AnnDefEq (map (co_subst_co_sort g c) F ++ G) D'' (co_subst_co_co g c h) (co_subst_co_tm g c u) (co_subst_co_tm g c v)) /\
 (forall G0, AnnCtx G0 -> forall F, G0 = F ++ c ~ Co (Eq a b A) ++ G ->
    AnnCtx (map (co_subst_co_sort g c) F ++ G)).
Proof.
  intros c a b A G g Hg.
  assert (Hlc : lc_co g) by (apply AnnDefEq_lc in Hg; tauto).
  assert (HGctx : AnnCtx G) by (eapply AnnDefEq_AnnCtx; eauto).
  apply Ann_mutind.
  (* ---------- AnnTyping ---------- *)
  - (* An_Star *)
    intros G0 hc IHc F Heq. subst G0. AnnSubstCo_simp. apply An_Star. apply IHc; reflexivity.
  - (* An_Var *)
    intros G0 x0 A0 hc IHc hb F Heq. subst G0.
    pose proof (AnnCtx_uniq _ hc) as Hu.
    destruct (AnnSubstCo_binds_inv _ _ _ _ _ _ hb Hu) as [[Hb Hne]|[[Hx Hs]|[Hb Hne]]].
    + AnnSubstCo_simp. apply An_Var; [apply IHc; reflexivity|].
      apply binds_app_iff; left. exact (binds_map _ _ (co_subst_co_sort g c) _ _ _ Hb).
    + discriminate.
    + pose proof (AnnSubstCo_sort_fresh _ HGctx _ _ Hb g c (AnnSubstCo_uniq_notin _ _ _ _ Hu)) as Hf.
      simpl in Hf. injection Hf as Hf. rewrite Hf.
      AnnSubstCo_simp. apply An_Var; [apply IHc; reflexivity|].
      apply binds_app_iff; right. exact Hb.
  - (* An_Pi *)
    intros L G0 rho A0 B0 hB IHB hA IHA F Heq. subst G0. AnnSubstCo_simp.
    apply An_Pi with (L := L \u {{c}}).
    + intros x Hx. specialize (IHB x ltac:(fsetdec) (x ~ Tm A0 ++ F) eq_refl).
      AnnSubstCo_rw IHB. exact IHB.
    + apply IHA; reflexivity.
  - (* An_Abs *)
    intros L G0 rho A0 a0 B0 hA IHA hb IHb hr F Heq. subst G0. AnnSubstCo_simp.
    apply An_Abs with (L := L \u {{c}}).
    + apply IHA; reflexivity.
    + intros x Hx. specialize (IHb x ltac:(fsetdec) (x ~ Tm A0 ++ F) eq_refl).
      AnnSubstCo_rw IHb. exact IHb.
    + intros x Hx. specialize (hr x ltac:(fsetdec)).
      rewrite <- (AnnSubstCo_open_tm_tm g c Hlc a0 x), erase_tm_co_subst_co_tm. exact hr.
  - (* An_App *)
    intros G0 b0 rho a0 B0 A0 h1 IH1 h2 IH2 F Heq. subst G0.
    rewrite co_subst_co_tm_open_tm_wrt_tm by assumption. AnnSubstCo_simp.
    eapply An_App; [apply IH1 | apply IH2]; reflexivity.
  - (* An_Conv *)
    intros G0 a0 g0 B0 A0 h1 IH1 h2 IH2 h3 IH3 F Heq. subst G0. 
    apply An_Conv with (A := co_subst_co_tm g c A0).
    + apply IH1; reflexivity.
    + AnnSubstCo_domIH IH2 F G g c Hg. exact IH2.
    + apply IH3; reflexivity.
  - (* An_CPi *)
    intros L G0 phi B0 hp IHp hB IHB F Heq. subst G0. AnnSubstCo_simp.
    apply An_CPi with (L := L \u {{c}}).
    + apply IHp; reflexivity.
    + intros x Hx. assert (Hne : x <> c) by fsetdec.
      specialize (IHB x ltac:(fsetdec) (x ~ Co phi ++ F) eq_refl).
      AnnSubstCo_rw IHB. exact IHB.
  - (* An_CAbs *)
    intros L G0 phi a0 B0 hp IHp hB IHB F Heq. subst G0. AnnSubstCo_simp.
    apply An_CAbs with (L := L \u {{c}}).
    + apply IHp; reflexivity.
    + intros x Hx. assert (Hne : x <> c) by fsetdec.
      specialize (IHB x ltac:(fsetdec) (x ~ Co phi ++ F) eq_refl).
      AnnSubstCo_rw IHB. exact IHB.
  - (* An_CApp *)
    intros G0 a1 g0 B0 a0 b0 A1 h1 IH1 h2 IH2 F Heq. subst G0.
    rewrite co_subst_co_tm_open_tm_wrt_co by assumption. AnnSubstCo_simp.
    AnnSubstCo_domIH IH2 F G g c Hg.
    eapply An_CApp; [apply IH1; reflexivity | exact IH2].
  - (* An_Fam *)
    intros G0 Fm A0 a0 hc IHc hb hA IHA F Heq. subst G0.
    destruct (an_toplevel_closed _ _ _ hb) as (_ & _ & _ & _ & Hcl).
    rewrite (co_subst_co_tm_fresh_eq g c A0) by apply Hcl.
    AnnSubstCo_simp. eapply An_Fam; [apply IHc; reflexivity | exact hb | exact hA].
  (* ---------- AnnPropWff ---------- *)
  - (* An_Wff *)
    intros G0 a0 b0 A0 B0 h1 IH1 h2 IH2 he F Heq. subst G0. AnnSubstCo_simp.
    apply An_Wff with (B := co_subst_co_tm g c B0).
    + apply IH1; reflexivity.
    + apply IH2; reflexivity.
    + rewrite !erase_tm_co_subst_co_tm. exact he.
  (* ---------- AnnIso ---------- *)
  - (* An_PropCong *)
    intros G0 D g1 A0 g2 A1 B1 A2 B2 h1 IH1 h2 IH2 h3 IH3 h4 IH4 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. apply An_PropCong.
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd D'' HD1 HD2).
    + apply (IH3 F eq_refl).
    + apply (IH4 F eq_refl).
  - (* An_CPiFst *)
    intros G0 D g0 phi1 phi2 A2 B2 h IH F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. eapply An_CPiFst. exact (IH F eq_refl E HE HEd D'' HD1 HD2).
  - (* An_IsoSym *)
    intros G0 D g0 phi2 phi1 h IH F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. apply An_IsoSym. exact (IH F eq_refl E HE HEd D'' HD1 HD2).
  - (* An_IsoConv *)
    intros G0 D a1 a2 A0 a1' a2' B0 g0 h1 IH1 h2 IH2 h3 IH3 e1 e2 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. apply An_IsoConv.
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + apply (IH2 F eq_refl).
    + apply (IH3 F eq_refl).
    + rewrite !erase_tm_co_subst_co_tm. exact e1.
    + rewrite !erase_tm_co_subst_co_tm. exact e2.
  (* ---------- AnnDefEq ---------- *)
  - (* An_Assn *)
    intros G0 D c0 a0 b0 A0 hc IHc hb hin F Heq E HE HEd D'' HD1 HD2. subst G0.
    pose proof (AnnCtx_uniq _ hc) as Hu.
    pose proof (AnnSubstCo_uniq_notin _ _ _ _ Hu) as Hcn.
    destruct (AnnSubstCo_binds_inv _ _ _ _ _ _ hb Hu) as [[Hb Hne]|[[Hx Hs]|[Hb Hne]]].
    + rewrite AnnSubstCo_co_var by assumption. AnnSubstCo_simp.
      apply An_Assn with (A := co_subst_co_tm g c A0); [apply IHc; reflexivity | | ].
      * apply binds_app_iff; left. exact (binds_map _ _ (co_subst_co_sort g c) _ _ _ Hb).
      * apply HD1. fsetdec.
    + subst c0. injection Hs as H1 H2 H3. subst a0 b0 A0.
      rewrite AnnSubstCo_co_self.
      destruct (AnnDefEq_scope _ _ _ _ _ Hg) as (_ & _ & _ & Ha & _ & Hb2).
      rewrite !co_subst_co_tm_fresh_eq by fsetdec.
      apply AnnDefEq_D_mono with (D := E); [|apply HD2; exact hin].
      apply AnnDefEq_weaken_head; [exact HE | apply IHc; reflexivity].
    + pose proof (AnnSubstCo_sort_fresh _ HGctx _ _ Hb g c Hcn) as Hf.
      simpl in Hf. injection Hf as H1 H2 H3. rewrite H1, H2.
      rewrite AnnSubstCo_co_var by assumption. 
      apply An_Assn with (A := A0).
      * apply IHc; reflexivity.
      * apply binds_app_iff; right. exact Hb.
      * apply HD1. fsetdec.
  - (* An_Refl *)
    intros G0 D a0 A0 h IH F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. eapply An_Refl. apply IH; reflexivity.
  - (* An_EraseEq *)
    intros G0 D a0 b0 g0 A0 B0 h1 IH1 h2 IH2 he h3 IH3 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_EraseEq with (A := co_subst_co_tm g c A0) (B := co_subst_co_tm g c B0).
    + apply IH1; reflexivity.
    + apply IH2; reflexivity.
    + rewrite !erase_tm_co_subst_co_tm. exact he.
    + exact (IH3 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_Sym *)
    intros G0 D g0 a0 b0 B0 A0 g1 h1 IH1 h2 IH2 h3 IH3 h4 IH4 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_Sym with (B := co_subst_co_tm g c B0) (A := co_subst_co_tm g c A0) (g1 := co_subst_co_co g c g1).
    + apply IH1; reflexivity.
    + apply IH2; reflexivity.
    + exact (IH3 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
    + exact (IH4 F eq_refl E HE HEd D'' HD1 HD2).
  - (* An_Trans *)
    intros G0 D g1 g2 a0 b0 a1 A0 A1 g3 h1 IH1 h2 IH2 h3 IH3 h4 IH4 h5 IH5 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_Trans with (a1 := co_subst_co_tm g c a1) (A := co_subst_co_tm g c A0) (A1 := co_subst_co_tm g c A1) (g3 := co_subst_co_co g c g3).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd D'' HD1 HD2).
    + apply IH3; reflexivity.
    + apply IH4; reflexivity.
    + exact (IH5 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_Beta *)
    intros G0 D a1 a2 B0 B1 h1 IH1 h2 IH2 he hb F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_Beta with (B0 := co_subst_co_tm g c B0) (B1 := co_subst_co_tm g c B1).
    + apply IH1; reflexivity.
    + apply IH2; reflexivity.
    + rewrite !erase_tm_co_subst_co_tm. exact he.
    + rewrite !erase_tm_co_subst_co_tm. exact hb.
  - (* An_PiCong *)
    intros L G0 D rho g1 g2 A1 B1 A2 B3 B2 h1 IH1 h2 IH2 h3 h4 IH4 h5 IH5 h6 IH6 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_PiCong with (L := L \u {{c}}) (B2 := co_subst_co_tm g c B2).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + intros x Hx. specialize (IH2 x ltac:(fsetdec) (x ~ Tm A1 ++ F) eq_refl E HE HEd D'' HD1 HD2).
      AnnSubstCo_rw IH2. exact IH2.
    + intros x Hx. apply AnnSubstCo_eq_tm; [exact Hlc|]. apply h3. fsetdec.
    + apply (IH4 F eq_refl).
    + apply (IH5 F eq_refl).
    + apply (IH6 F eq_refl).
  - (* An_AbsCong *)
    intros L G0 D rho g1 g2 A1 b1 A2 b3 b2 B0 h1 IH1 h2 IH2 h3 h4 IH4 h5 IH5 h6 h7 h8 IH8 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_AbsCong with (L := L \u {{c}}) (b2 := co_subst_co_tm g c b2) (B := co_subst_co_tm g c B0).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + intros x Hx. specialize (IH2 x ltac:(fsetdec) (x ~ Tm A1 ++ F) eq_refl E HE HEd D'' HD1 HD2).
      AnnSubstCo_rw IH2. exact IH2.
    + intros x Hx. apply AnnSubstCo_eq_tm; [exact Hlc|]. apply h3. fsetdec.
    + apply (IH4 F eq_refl).
    + apply (IH5 F eq_refl).
    + intros x Hx. specialize (h6 x ltac:(fsetdec)).
      rewrite <- (AnnSubstCo_open_tm_tm g c Hlc b1 x), erase_tm_co_subst_co_tm. exact h6.
    + intros x Hx. specialize (h7 x ltac:(fsetdec)).
      rewrite <- (AnnSubstCo_open_tm_tm g c Hlc b3 x), erase_tm_co_subst_co_tm. exact h7.
    + apply (IH8 F eq_refl).
  - (* An_AppCong *)
    intros G0 D g1 rho g2 a1 a2 b1 b2 A0 B0 g3 h1 IH1 h2 IH2 h3 IH3 h4 IH4 h5 IH5 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_AppCong with (A := co_subst_co_tm g c A0) (B := co_subst_co_tm g c B0) (g3 := co_subst_co_co g c g3).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd D'' HD1 HD2).
    + apply (IH3 F eq_refl).
    + apply (IH4 F eq_refl).
    + exact (IH5 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_PiFst *)
    intros G0 D g0 A1 A2 rho B1 B2 h IH F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. eapply An_PiFst. exact (IH F eq_refl E HE HEd D'' HD1 HD2).
  - (* An_PiSnd *)
    intros G0 D g1 g2 B1 a1 B2 a2 rho A1 A2 h1 IH1 h2 IH2 h3 IH3 h4 IH4 F Heq E HE HEd D'' HD1 HD2. subst G0.
    rewrite !co_subst_co_tm_open_tm_wrt_tm by assumption. AnnSubstCo_simp.
    eapply An_PiSnd; [exact (IH1 F eq_refl E HE HEd D'' HD1 HD2) | exact (IH2 F eq_refl E HE HEd D'' HD1 HD2) | apply (IH3 F eq_refl) | apply (IH4 F eq_refl)].
  - (* An_CPiCong *)
    intros L G0 D g1 g3 phi1 B1 phi2 B3 B2 h1 IH1 h2 IH2 h3 h4 IH4 h5 IH5 h6 IH6 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_CPiCong with (L := L \u {{c}}) (B2 := co_subst_co_tm g c B2).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + intros x Hx. assert (Hne : x <> c) by fsetdec.
      specialize (IH2 x ltac:(fsetdec) (x ~ Co phi1 ++ F) eq_refl E HE HEd D'' HD1 HD2).
      AnnSubstCo_rw IH2. exact IH2.
    + intros x Hx. assert (Hne : x <> c) by fsetdec. apply AnnSubstCo_eq_co; [exact Hlc|exact Hne|]. apply h3. fsetdec.
    + apply (IH4 F eq_refl).
    + apply (IH5 F eq_refl).
    + apply (IH6 F eq_refl).
  - (* An_CAbsCong *)
    intros L G0 D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B0 B2 h1 IH1 h2 IH2 h3 h4 IH4 h5 IH5 h6 IH6 h7 IH7 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_CAbsCong with (L := L \u {{c}}) (a2 := co_subst_co_tm g c a2) (B1 := co_subst_co_tm g c B1)
       (B := co_subst_co_tm g c B0) (B2 := co_subst_co_tm g c B2).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + intros x Hx. assert (Hne : x <> c) by fsetdec.
      specialize (IH2 x ltac:(fsetdec) (x ~ Co phi1 ++ F) eq_refl E HE HEd D'' HD1 HD2).
      AnnSubstCo_rw IH2. exact IH2.
    + intros x Hx. assert (Hne : x <> c) by fsetdec. apply AnnSubstCo_eq_co; [exact Hlc|exact Hne|]. apply h3. fsetdec.
    + apply (IH4 F eq_refl).
    + apply (IH5 F eq_refl).
    + apply (IH6 F eq_refl).
    + exact (IH7 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_CAppCong *)
    intros G0 D g1 g2 g3 a1 b1 a2 b2 a3 b3 A0 B0 g4 h1 IH1 h2 IH2 h3 IH3 h4 IH4 h5 IH5 h6 IH6 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_CAppCong with (a2 := co_subst_co_tm g c a2) (b2 := co_subst_co_tm g c b2)
       (a3 := co_subst_co_tm g c a3) (b3 := co_subst_co_tm g c b3)
       (A := co_subst_co_tm g c A0) (B := co_subst_co_tm g c B0) (g4 := co_subst_co_co g c g4).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
    + exact (IH3 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
    + apply (IH4 F eq_refl).
    + apply (IH5 F eq_refl).
    + exact (IH6 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_CPiSnd *)
    intros G0 D g1 g2 g3 B1 B2 a0 a' A0 b0 b' B0 h1 IH1 h2 IH2 h3 IH3 F Heq E HE HEd D'' HD1 HD2. subst G0.
    rewrite !co_subst_co_tm_open_tm_wrt_co by assumption. AnnSubstCo_simp.
    apply An_CPiSnd with (a := co_subst_co_tm g c a0) (a' := co_subst_co_tm g c a') (A := co_subst_co_tm g c A0)
       (b := co_subst_co_tm g c b0) (b' := co_subst_co_tm g c b') (B := co_subst_co_tm g c B0).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
    + exact (IH3 F eq_refl E HE HEd _ (AnnSubstCo_dom1 _ _ _ _ _) (fun _ => AnnSubstCo_dom2 _ _ _ _ HEd)).
  - (* An_Cast *)
    intros G0 D g1 g2 b0 b' a0 a' A0 B0 h1 IH1 h2 IH2 F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp.
    apply An_Cast with (a := co_subst_co_tm g c a0) (a' := co_subst_co_tm g c a') (A := co_subst_co_tm g c A0) (B := co_subst_co_tm g c B0).
    + exact (IH1 F eq_refl E HE HEd D'' HD1 HD2).
    + exact (IH2 F eq_refl E HE HEd D'' HD1 HD2).
  - (* An_IsoSnd *)
    intros G0 D g0 A0 B0 a0 a' b0 b' h IH F Heq E HE HEd D'' HD1 HD2. subst G0.
    AnnSubstCo_simp. 
    apply An_IsoSnd with (a := co_subst_co_tm g c a0) (a' := co_subst_co_tm g c a') (b := co_subst_co_tm g c b0) (b' := co_subst_co_tm g c b').
    exact (IH F eq_refl E HE HEd D'' HD1 HD2).
  (* ---------- AnnCtx ---------- *)
  - (* An_Empty *)
    intros F Heq. destruct F; discriminate.
  - (* An_ConsTm *)
    intros G0 x0 A0 hc IHc hA IHA hn F Heq.
    destruct F as [|[y s] F'].
    + simpl in Heq. discriminate.
    + simpl in Heq. injection Heq as Hy Hs Hr. subst y s G0. simpl.
      apply An_ConsTm.
      * apply IHc; reflexivity.
      * apply IHA; reflexivity.
      * rewrite dom_app, dom_map. rewrite dom_app in hn. simpl in hn. fsetdec.
  - (* An_ConsCo *)
    intros G0 c0 phi hc IHc hp IHp hn F Heq.
    destruct F as [|[y s] F'].
    + simpl in Heq. injection Heq as Hy Hs Hr. subst. simpl. exact hc.
    + simpl in Heq. injection Heq as Hy Hs Hr. subst y s G0. simpl.
      apply An_ConsCo.
      * apply IHc; reflexivity.
      * apply IHp; reflexivity.
      * rewrite dom_app, dom_map. rewrite dom_app in hn. simpl in hn. fsetdec.
Qed.

(** ** substitution of a coercion for a coercion variable *)
Lemma AnnTyping_co_subst : forall F c a b A G g t T,
  AnnTyping (F ++ c ~ Co (Eq a b A) ++ G) t T -> AnnDefEq G (dom G) g a b ->
  AnnTyping (map (co_subst_co_sort g c) F ++ G) (co_subst_co_tm g c t) (co_subst_co_tm g c T).
Proof.
  intros F c a b A G g t T H Hg.
  exact ((proj1 (AnnSubstCo_mut c a b A G g Hg)) _ _ _ H F eq_refl).
Qed.
Lemma AnnPropWff_co_subst : forall F c a b A G g phi,
  AnnPropWff (F ++ c ~ Co (Eq a b A) ++ G) phi -> AnnDefEq G (dom G) g a b ->
  AnnPropWff (map (co_subst_co_sort g c) F ++ G) (co_subst_co_constraint g c phi).
Proof.
  intros F c a b A G g phi H Hg.
  exact ((proj1 (proj2 (AnnSubstCo_mut c a b A G g Hg))) _ _ H F eq_refl).
Qed.
(** the available-props set after substitution: D'' must contain D minus c, and must contain E when c is in D;
    E is a set for which the substituted coercion g is valid. *)
Lemma AnnIso_co_subst : forall F c a b A G g D h p1 p2 D'',
  AnnIso (F ++ c ~ Co (Eq a b A) ++ G) D h p1 p2 -> AnnDefEq G (dom G) g a b ->
  forall E, AnnDefEq G E g a b -> E [<=] dom G ->
  remove c D [<=] D'' -> (c `in` D -> E [<=] D'') ->
  AnnIso (map (co_subst_co_sort g c) F ++ G) D'' (co_subst_co_co g c h) (co_subst_co_constraint g c p1) (co_subst_co_constraint g c p2).
Proof.
  intros F c a b A G g D h p1 p2 D'' H Hg E HE HEd HD1 HD2.
  exact ((proj1 (proj2 (proj2 (AnnSubstCo_mut c a b A G g Hg)))) _ _ _ _ _ H F eq_refl E HE HEd D'' HD1 HD2).
Qed.
Lemma AnnDefEq_co_subst : forall F c a b A G g D h u v D'',
  AnnDefEq (F ++ c ~ Co (Eq a b A) ++ G) D h u v -> AnnDefEq G (dom G) g a b ->
  forall E, AnnDefEq G E g a b -> E [<=] dom G ->
  remove c D [<=] D'' -> (c `in` D -> E [<=] D'') ->
  AnnDefEq (map (co_subst_co_sort g c) F ++ G) D'' (co_subst_co_co g c h) (co_subst_co_tm g c u) (co_subst_co_tm g c v).
Proof.
  intros F c a b A G g D h u v D'' H Hg E HE HEd HD1 HD2.
  exact ((proj1 (proj2 (proj2 (proj2 (AnnSubstCo_mut c a b A G g Hg))))) _ _ _ _ _ H F eq_refl E HE HEd D'' HD1 HD2).
Qed.
Lemma AnnCtx_co_subst : forall F c a b A G g,
  AnnCtx (F ++ c ~ Co (Eq a b A) ++ G) -> AnnDefEq G (dom G) g a b ->
  AnnCtx (map (co_subst_co_sort g c) F ++ G).
Proof.
  intros F c a b A G g H Hg.
  exact ((proj2 (proj2 (proj2 (proj2 (AnnSubstCo_mut c a b A G g Hg))))) _ H F eq_refl).
Qed.

(** ** helpers for renaming *)
Lemma AnnSubstCo_ctx_inv : forall G c phi, AnnCtx (c ~ Co phi ++ G) ->
  AnnCtx G /\ AnnPropWff G phi /\ c `notin` dom G.
Proof.
  intros G c phi H. change (AnnCtx ((c, Co phi) :: G)) in H. inversion H; subst. auto.
Qed.

Lemma AnnSubstCo_rename_ctx : forall G c c' phi, AnnCtx (c ~ Co phi ++ G) -> c' `notin` dom G -> c <> c' ->
  AnnCtx (c ~ Co phi ++ c' ~ Co phi ++ G) /\ AnnCtx (c' ~ Co phi ++ G).
Proof.
  intros G c c' phi H Hn Hne.
  destruct (AnnSubstCo_ctx_inv _ _ _ H) as (HG & Hp & Hc).
  assert (H1 : AnnCtx (c' ~ Co phi ++ G)) by (apply AnnCtx_extend_Co; assumption).
  split; [|exact H1].
  apply AnnCtx_extend_Co; [|simpl; fsetdec].
  apply AnnPropWff_weaken_head; assumption.
Qed.

Lemma AnnSubstCo_var_defeq : forall G c' a b A E, AnnCtx (c' ~ Co (Eq a b A) ++ G) -> c' `in` E ->
  AnnDefEq (c' ~ Co (Eq a b A) ++ G) E (g_Var_f c') a b.
Proof.
  intros. eapply An_Assn; [eassumption| |eassumption].
  apply binds_cons_iff. left. split; reflexivity.
Qed.

Lemma AnnTyping_rename_co : forall G c c' phi t T,
  AnnTyping (c ~ Co phi ++ G) t T -> c' `notin` dom G ->
  AnnTyping (c' ~ Co phi ++ G) (co_subst_co_tm (g_Var_f c') c t) (co_subst_co_tm (g_Var_f c') c T).
Proof.
  intros G c c' phi t T H Hn.
  destruct (c == c') as [->|Hne].
  - rewrite !co_subst_co_tm_self. exact H.
  - destruct phi as [a b A].
    destruct (AnnSubstCo_rename_ctx _ _ _ _ (AnnTyping_AnnCtx _ _ _ H) Hn Hne) as [HC2 HC1].
    assert (Hw : AnnTyping (c ~ Co (Eq a b A) ++ c' ~ Co (Eq a b A) ++ G) t T)
      by (apply (AnnTyping_weaken (c ~ Co (Eq a b A)) G (c' ~ Co (Eq a b A))); assumption).
    assert (Hin : c' `in` dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    exact (AnnTyping_co_subst nil c a b A (c' ~ Co (Eq a b A) ++ G) (g_Var_f c') t T Hw
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin)).
Qed.
Lemma AnnPropWff_rename_co : forall G c c' phi psi,
  AnnPropWff (c ~ Co phi ++ G) psi -> c' `notin` dom G ->
  AnnPropWff (c' ~ Co phi ++ G) (co_subst_co_constraint (g_Var_f c') c psi).
Proof.
  intros G c c' phi psi H Hn.
  destruct (c == c') as [->|Hne].
  - rewrite co_subst_co_constraint_self. exact H.
  - destruct phi as [a b A].
    destruct (AnnSubstCo_rename_ctx _ _ _ _ (AnnPropWff_AnnCtx _ _ H) Hn Hne) as [HC2 HC1].
    assert (Hw : AnnPropWff (c ~ Co (Eq a b A) ++ c' ~ Co (Eq a b A) ++ G) psi)
      by (apply (AnnPropWff_weaken (c ~ Co (Eq a b A)) G (c' ~ Co (Eq a b A))); assumption).
    assert (Hin : c' `in` dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    exact (AnnPropWff_co_subst nil c a b A (c' ~ Co (Eq a b A) ++ G) (g_Var_f c') psi Hw
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin)).
Qed.
Lemma AnnDefEq_rename_co : forall G c c' phi D g u v,
  AnnDefEq (c ~ Co phi ++ G) D g u v -> c' `notin` dom G ->
  forall D'', remove c D [<=] D'' -> (c `in` D -> c' `in` D'') ->
  AnnDefEq (c' ~ Co phi ++ G) D'' (co_subst_co_co (g_Var_f c') c g) (co_subst_co_tm (g_Var_f c') c u) (co_subst_co_tm (g_Var_f c') c v).
Proof.
  intros G c c' phi D g u v H Hn D'' HD1 HD2.
  destruct (c == c') as [->|Hne].
  - rewrite co_subst_co_co_self, !co_subst_co_tm_self.
    eapply AnnDefEq_D_mono; [exact H|].
    intros x Hx. destruct (x == c'); [subst; apply HD2; exact Hx|apply HD1; fsetdec].
  - destruct phi as [a b A].
    destruct (AnnSubstCo_rename_ctx _ _ _ _ (AnnDefEq_AnnCtx _ _ _ _ _ H) Hn Hne) as [HC2 HC1].
    assert (Hw : AnnDefEq (c ~ Co (Eq a b A) ++ c' ~ Co (Eq a b A) ++ G) D g u v)
      by (apply (AnnDefEq_weaken (c ~ Co (Eq a b A)) G (c' ~ Co (Eq a b A))); assumption).
    assert (Hin : c' `in` dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    assert (Hin2 : c' `in` singleton c') by fsetdec.
    assert (Hsub : singleton c' [<=] dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    assert (Hsub2 : c `in` D -> singleton c' [<=] D'') by (intros Hc; pose proof (HD2 Hc); fsetdec).
    exact (AnnDefEq_co_subst nil c a b A (c' ~ Co (Eq a b A) ++ G) (g_Var_f c') D g u v D'' Hw
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin) (singleton c')
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin2) Hsub HD1 Hsub2).
Qed.
Lemma AnnIso_rename_co : forall G c c' phi D g p1 p2,
  AnnIso (c ~ Co phi ++ G) D g p1 p2 -> c' `notin` dom G ->
  forall D'', remove c D [<=] D'' -> (c `in` D -> c' `in` D'') ->
  AnnIso (c' ~ Co phi ++ G) D'' (co_subst_co_co (g_Var_f c') c g) (co_subst_co_constraint (g_Var_f c') c p1) (co_subst_co_constraint (g_Var_f c') c p2).
Proof.
  intros G c c' phi D g p1 p2 H Hn D'' HD1 HD2.
  destruct (c == c') as [->|Hne].
  - rewrite co_subst_co_co_self, !co_subst_co_constraint_self.
    eapply AnnIso_D_mono; [exact H|].
    intros x Hx. destruct (x == c'); [subst; apply HD2; exact Hx|apply HD1; fsetdec].
  - destruct phi as [a b A].
    destruct (AnnSubstCo_rename_ctx _ _ _ _ (AnnIso_AnnCtx _ _ _ _ _ H) Hn Hne) as [HC2 HC1].
    assert (Hw : AnnIso (c ~ Co (Eq a b A) ++ c' ~ Co (Eq a b A) ++ G) D g p1 p2)
      by (apply (AnnIso_weaken (c ~ Co (Eq a b A)) G (c' ~ Co (Eq a b A))); assumption).
    assert (Hin : c' `in` dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    assert (Hin2 : c' `in` singleton c') by fsetdec.
    assert (Hsub : singleton c' [<=] dom (c' ~ Co (Eq a b A) ++ G)) by (simpl; fsetdec).
    assert (Hsub2 : c `in` D -> singleton c' [<=] D'') by (intros Hc; pose proof (HD2 Hc); fsetdec).
    exact (AnnIso_co_subst nil c a b A (c' ~ Co (Eq a b A) ++ G) (g_Var_f c') D g p1 p2 D'' Hw
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin) (singleton c')
             (AnnSubstCo_var_defeq _ _ _ _ _ _ HC1 Hin2) Hsub HD1 Hsub2).
Qed.

(* ===== module AnnClose ===== *)

(** ** Closing lemmas: from a derivation for ONE variable to a family of derivations for all fresh variables *)
(** Terms/types in a term-variable binder. t' T' are the "bodies": open t' x = t. *)
Lemma AnnTyping_close_tm : forall G x A t T,
  AnnTyping (x ~ Tm A ++ G) t T ->
  exists t' T', open_tm_wrt_tm t' (a_Var_f x) = t /\ open_tm_wrt_tm T' (a_Var_f x) = T /\
    x `notin` fv_tm_tm_tm t' /\ x `notin` fv_tm_tm_tm T' /\
    (forall y, y `notin` dom G -> AnnTyping (y ~ Tm A ++ G) (open_tm_wrt_tm t' (a_Var_f y)) (open_tm_wrt_tm T' (a_Var_f y))).
Proof.
  intros G x A t T H.
  destruct (AnnTyping_lc _ _ _ H) as [Lt LT].
  destruct (tm_close_tm_exists x t Lt) as [t' [E1 [F1 _]]].
  destruct (tm_close_tm_exists x T LT) as [T' [E2 [F2 _]]].
  exists t', T'. repeat split; auto.
  intros y Hy.
  pose proof (AnnTyping_rename_tm _ _ y _ _ _ H Hy) as H1.
  rewrite <- E1, <- E2 in H1.
  rewrite <- tm_subst_tm_tm_intro in H1 by first [assumption | constructor].
  rewrite <- tm_subst_tm_tm_intro in H1 by first [assumption | constructor].
  exact H1.
Qed.

Lemma AnnTyping_close_co : forall G c phi t T,
  AnnTyping (c ~ Co phi ++ G) t T ->
  exists t' T', open_tm_wrt_co t' (g_Var_f c) = t /\ open_tm_wrt_co T' (g_Var_f c) = T /\
    c `notin` fv_co_co_tm t' /\ c `notin` fv_co_co_tm T' /\
    (forall c', c' `notin` dom G -> AnnTyping (c' ~ Co phi ++ G) (open_tm_wrt_co t' (g_Var_f c')) (open_tm_wrt_co T' (g_Var_f c'))).
Proof.
  intros G c phi t T H.
  destruct (AnnTyping_lc _ _ _ H) as [Lt LT].
  destruct (co_close_tm_exists c t Lt) as [t' [E1 [F1 _]]].
  destruct (co_close_tm_exists c T LT) as [T' [E2 [F2 _]]].
  exists t', T'. repeat split; auto.
  intros y Hy.
  pose proof (AnnTyping_rename_co _ _ y _ _ _ H Hy) as H1.
  rewrite <- E1, <- E2 in H1.
  rewrite <- co_subst_co_tm_intro in H1 by first [assumption | constructor].
  rewrite <- co_subst_co_tm_intro in H1 by first [assumption | constructor].
  exact H1.
Qed.

(** DefEq: coercion g' and endpoints u' v' *)
Lemma AnnDefEq_close_tm : forall G x A D g u v,
  AnnDefEq (x ~ Tm A ++ G) D g u v ->
  exists g' u' v', open_co_wrt_tm g' (a_Var_f x) = g /\ open_tm_wrt_tm u' (a_Var_f x) = u /\ open_tm_wrt_tm v' (a_Var_f x) = v /\
    x `notin` fv_tm_tm_co g' /\ x `notin` fv_tm_tm_tm u' /\ x `notin` fv_tm_tm_tm v' /\
    (forall y, y `notin` dom G -> AnnDefEq (y ~ Tm A ++ G) D (open_co_wrt_tm g' (a_Var_f y)) (open_tm_wrt_tm u' (a_Var_f y)) (open_tm_wrt_tm v' (a_Var_f y))).
Proof.
  intros G x A D g u v H.
  destruct (AnnDefEq_lc _ _ _ _ _ H) as [Lg [Lu Lv]].
  destruct (tm_close_co_exists x g Lg) as [g' [E0 [F0 _]]].
  destruct (tm_close_tm_exists x u Lu) as [u' [E1 [F1 _]]].
  destruct (tm_close_tm_exists x v Lv) as [v' [E2 [F2 _]]].
  exists g', u', v'. repeat split; auto.
  intros y Hy.
  pose proof (AnnDefEq_rename_tm _ _ y _ _ _ _ _ H Hy) as H1.
  rewrite <- E0, <- E1, <- E2 in H1.
  rewrite <- tm_subst_tm_co_intro in H1 by first [assumption | constructor].
  rewrite <- tm_subst_tm_tm_intro in H1 by first [assumption | constructor].
  rewrite <- tm_subst_tm_tm_intro in H1 by first [assumption | constructor].
  exact H1.
Qed.

Lemma AnnDefEq_close_co : forall G c phi D g u v,
  AnnDefEq (c ~ Co phi ++ G) D g u v ->
  exists g' u' v', open_co_wrt_co g' (g_Var_f c) = g /\ open_tm_wrt_co u' (g_Var_f c) = u /\ open_tm_wrt_co v' (g_Var_f c) = v /\
    c `notin` fv_co_co_co g' /\ c `notin` fv_co_co_tm u' /\ c `notin` fv_co_co_tm v' /\
    (forall c', c' `notin` dom G -> 
       forall D'', remove c D [<=] D'' -> (c `in` D -> c' `in` D'') ->
       AnnDefEq (c' ~ Co phi ++ G) D'' (open_co_wrt_co g' (g_Var_f c')) (open_tm_wrt_co u' (g_Var_f c')) (open_tm_wrt_co v' (g_Var_f c'))).
Proof.
  intros G c phi D g u v H.
  destruct (AnnDefEq_lc _ _ _ _ _ H) as [Lg [Lu Lv]].
  destruct (co_close_co_exists c g Lg) as [g' [E0 [F0 _]]].
  destruct (co_close_tm_exists c u Lu) as [u' [E1 [F1 _]]].
  destruct (co_close_tm_exists c v Lv) as [v' [E2 [F2 _]]].
  exists g', u', v'. repeat split; auto.
  intros y Hy D'' S1 S2.
  pose proof (AnnDefEq_rename_co _ _ y _ _ _ _ _ H Hy D'' S1 S2) as H1.
  rewrite <- E0, <- E1, <- E2 in H1.
  rewrite <- co_subst_co_co_intro in H1 by first [assumption | constructor].
  rewrite <- co_subst_co_tm_intro in H1 by first [assumption | constructor].
  rewrite <- co_subst_co_tm_intro in H1 by first [assumption | constructor].
  exact H1.
Qed.

(* ===== module AnnUniq ===== *)

(** * Uniqueness of types and of coercion endpoints in the annotated system *)

Lemma AnnUniq_open_tm : forall L (B B0:tm),
  (forall x, x \notin L -> open_tm_wrt_tm B (a_Var_f x) = open_tm_wrt_tm B0 (a_Var_f x)) -> B = B0.
Proof.
  intros L B B0 H.
  pick fresh x for (L \u fv_tm_tm_tm B \u fv_tm_tm_tm B0).
  apply open_tm_wrt_tm_inj with (x := x); [ fsetdec | fsetdec | apply H; fsetdec ].
Qed.

Lemma AnnUniq_open_co : forall L (B B0:tm),
  (forall c, c \notin L -> open_tm_wrt_co B (g_Var_f c) = open_tm_wrt_co B0 (g_Var_f c)) -> B = B0.
Proof.
  intros L B B0 H.
  pick fresh x for (L \u fv_co_co_tm B \u fv_co_co_tm B0).
  apply open_tm_wrt_co_inj with (c := x); [ fsetdec | fsetdec | apply H; fsetdec ].
Qed.

Lemma AnnUniq_all : (forall G a A, AnnTyping G a A -> forall A', AnnTyping G a A' -> A = A') /\
 (forall G phi, AnnPropWff G phi -> True) /\
 (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D' p1' p2', AnnIso G D' g p1' p2' -> p1 = p1' /\ p2 = p2') /\
 (forall G D g a b, AnnDefEq G D g a b -> forall D' a' b', AnnDefEq G D' g a' b' -> a = a' /\ b = b') /\
 (forall G, AnnCtx G -> True).
Proof.
  apply Ann_mutind; try (intros; exact I).
  - intros G Hc _ A' H'. inversion H'; subst. reflexivity.
  - intros G x A Hc _ Hb A' H'. inversion H'; subst. 
    match goal with Hb2 : binds x (Tm ?A0) G |- _ => assert (Tm A = Tm A0) by (eapply binds_unique; eauto using AnnCtx_uniq); congruence end.
  - intros L G rho A B HB IHB HA IHA A' H'. inversion H'; subst. reflexivity.
  - intros L G rho A a B HA IHA Hb IHb Hr A' H'. inversion H'; subst.
    assert (B = B0) as ->. { apply (AnnUniq_open_tm (L \u L0)); intros x Hx. apply IHb; [fsetdec|]. apply H5; fsetdec. }
    reflexivity.
  - intros G b rho a B A Hb IHb Ha IHa A' H'. inversion H'; subst. 
    pose proof (IHb _ H4) as EE; inversion EE; subst. reflexivity.
  - intros G a g B A Ha IHa Hg IHg HB IHB A' H'. inversion H'; subst. 
    destruct (IHg _ _ _ H3) as [_ ?]; auto.
  - intros L G phi B Hp _ HB IHB A' H'. inversion H'; subst. reflexivity.
  - intros L G phi a B Hp _ Hb IHb A' H'. inversion H'; subst.
    assert (B = B0) as ->. { apply (AnnUniq_open_co (L \u L0)); intros x Hx. apply IHb; [fsetdec|]. apply H4; fsetdec. }
    reflexivity.
  - intros G a1 g B a b A1 Ha IHa Hg IHg A' H'. inversion H'; subst.
    pose proof (IHa _ H2) as EE; inversion EE; subst. reflexivity.
  - intros G F A a Hc _ Hb HA IHA A' H'. inversion H'; subst.
    destruct (binds_an_toplevel _ _ _ Hb) as (_&_&E1); destruct (binds_an_toplevel _ _ _ H1) as (_&_&E2); congruence.
  - intros G D g1 A g2 A1 B1 A2 B2 H1 IH1 H2 IH2 _ _ _ _ D' p1' p2' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H4) as [E1 E2]; destruct (IH2 _ _ _ H7) as [E3 E4]; subst; split; reflexivity.
  - intros G D g phi1 phi2 A2 B2 H IH D' p1' p2' H'. inversion H'; subst.
    destruct (IH _ _ _ H3) as [E1 E2]; inversion E1; inversion E2; subst; split; reflexivity.
  - intros G D g phi2 phi1 H IH D' p1' p2' H'. inversion H'; subst.
    destruct (IH _ _ _ H3) as [E1 E2]; subst; split; reflexivity.
  - intros G D a1 a2 A a1' a2' B g H IH _ _ _ _ _ _ D' p1' p2' H'. inversion H'; subst.
    split; reflexivity.
  - intros G D c a b A Hc _ Hb Hi D' a' b' H'. inversion H'; subst.
    assert (Co (Eq a b A) = Co (Eq a' b' A0)) by (eapply binds_unique; eauto using AnnCtx_uniq).
    inversion H; subst; split; reflexivity.
  - intros G D a A Ha _ D' a' b' H'. inversion H'; subst.
    split; reflexivity.
  - intros G D a b g A B Ha _ Hb _ He Hg _ D' a' b' H'. inversion H'; subst.
    split; reflexivity.
  - intros G D g a b B A g1 Hb _ Ha _ Hg1 _ Hg IHg D' a' b' H'. inversion H'; subst.
    destruct (IHg _ _ _ H5) as [E1 E2]; subst; split; reflexivity.
  - intros G D g1 g2 a b a1 A A1 g3 H1 IH1 H2 IH2 _ _ _ _ _ _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H3) as [E1 E2]; destruct (IH2 _ _ _ H4) as [E3 E4]; split; congruence.
  - intros G D a1 a2 B0 B1 _ _ _ _ _ _ D' a' b' H'. inversion H'; subst.
    split; reflexivity.
  - intros L G D rho g1 g2 A1 B1 A2 B3 B2 H1 IH1 H2 IH2 H3 T1 _ T2 _ T3 _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H5) as [E1 E2]; subst.
    assert (EB : B1 = B0 /\ B2 = B5).
    { split; apply (AnnUniq_open_tm (L \u L0)); intros x Hx;
      destruct (IH2 x ltac:(fsetdec) _ _ _ (H6 x ltac:(fsetdec))) as [F1 F2]; assumption. }
    destruct EB as [E3 E4]; subst.
    assert (B3 = B4) as ->.
    { apply (AnnUniq_open_tm (L \u L0)); intros x Hx. rewrite H3 by fsetdec. rewrite H7 by fsetdec. reflexivity. }
    split; reflexivity.
  - intros L G D rho g1 g2 A1 b1 A2 b3 b2 B H1 IH1 H2 IH2 H3 T1 _ T2 _ R1 R2 T3 _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H5) as [E1 E2]; subst.
    assert (EB : b1 = b0 /\ b2 = b5).
    { split; apply (AnnUniq_open_tm (L \u L0)); intros x Hx;
      destruct (IH2 x ltac:(fsetdec) _ _ _ (H6 x ltac:(fsetdec))) as [F1 F2]; assumption. }
    destruct EB as [E3 E4]; subst.
    assert (b3 = b4) as ->.
    { apply (AnnUniq_open_tm (L \u L0)); intros x Hx. rewrite H3 by fsetdec. rewrite H7 by fsetdec. reflexivity. }
    split; reflexivity.
  - intros G D g1 rho g2 a1 a2 b1 b2 A B g3 H1 IH1 H2 IH2 _ _ _ _ _ _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H4) as [E1 E2]; destruct (IH2 _ _ _ H5) as [E3 E4]; subst; split; reflexivity.
  - intros G D g A1 A2 rho B1 B2 H IH D' a' b' H'. inversion H'; subst.
    destruct (IH _ _ _ H3) as [E1 E2]; inversion E1; inversion E2; subst; split; reflexivity.
  - intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 H1 IH1 H2 IH2 _ _ _ _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H3) as [E1 E2]; inversion E1; inversion E2; subst.
    destruct (IH2 _ _ _ H4) as [E3 E4]; subst; split; reflexivity.
  - intros L G D g1 g3 phi1 B1 phi2 B3 B2 H1 IH1 H2 IH2 H3 T1 _ T2 _ T3 _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H4) as [E1 E2]; subst.
    assert (EB : B1 = B0 /\ B2 = B5).
    { split; apply (AnnUniq_open_co (L \u L0)); intros x Hx;
      destruct (IH2 x ltac:(fsetdec) _ _ _ (H5 x ltac:(fsetdec))) as [F1 F2]; assumption. }
    destruct EB as [E3 E4]; subst.
    assert (B3 = B4) as ->.
    { apply (AnnUniq_open_co (L \u L0)); intros x Hx. rewrite H3 by fsetdec. rewrite H6 by fsetdec. reflexivity. }
    split; reflexivity.
  - intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 H1 IH1 H2 IH2 H3 T1 _ T2 _ T3 _ H4 IH4 D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H6) as [E1 E2]; subst.
    assert (EB : a1 = a0 /\ a2 = a5).
    { split; apply (AnnUniq_open_co (L \u L0)); intros x Hx;
      destruct (IH2 x ltac:(fsetdec) _ _ _ (H7 x ltac:(fsetdec))) as [F1 F2]; assumption. }
    destruct EB as [E3 E4]; subst.
    assert (a3 = a4) as ->.
    { apply (AnnUniq_open_co (L \u L0)); intros x Hx. rewrite H3 by fsetdec. rewrite H8 by fsetdec. reflexivity. }
    split; reflexivity.
  - intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 H1 IH1 H2 IH2 H3 IH3 T1 _ T2 _ H4 _ D' a' b' H'. inversion H'; subst.
    destruct (IH1 _ _ _ H6) as [E1 E2]; destruct (IH2 _ _ _ H7) as [E3 E4]; destruct (IH3 _ _ _ H8) as [E5 E6]; subst; split; reflexivity.
  - intros G D g1 g2 g3 B1 B2 a a' A b b' B H1 IH1 H2 IH2 H3 IH3 D' a0 b0 H'. inversion H'; subst.
    destruct (IH1 _ _ _ H7) as [E1 E2]; inversion E1; inversion E2; subst; split; reflexivity.
  - intros G D g1 g2 b b' a a' A B H1 IH1 H2 IH2 D' a0 b0 H'. inversion H'; subst.
    destruct (IH2 _ _ _ H8) as [E1 E2]; inversion E2; subst; split; reflexivity.
  - intros G D g A B a a' b b' H IH D' a0 b0 H'. inversion H'; subst.
    destruct (IH _ _ _ H3) as [E1 E2]; inversion E1; inversion E2; subst; split; reflexivity.
Qed.

Lemma AnnTyping_unique : forall G a A, AnnTyping G a A -> forall A', AnnTyping G a A' -> A = A'.
Proof. intros. eapply (proj1 AnnUniq_all); eauto. Qed.
Lemma AnnDefEq_unique : forall G D g a b, AnnDefEq G D g a b ->
  forall D' a' b', AnnDefEq G D' g a' b' -> a = a' /\ b = b'.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 AnnUniq_all)))); eauto. Qed.
Lemma AnnIso_unique : forall G D g p1 p2, AnnIso G D g p1 p2 ->
  forall D' p1' p2', AnnIso G D' g p1' p2' -> p1 = p1' /\ p2 = p2'.
Proof. intros. eapply (proj1 (proj2 (proj2 AnnUniq_all))); eauto. Qed.

(* ===== module AnnReg ===== *)

(** * Regularity for the annotated system *)

(** inversion principles for Pi / CPi / wff (derived) *)
Lemma AnnTyping_Pi_inv : forall G rho A B T, AnnTyping G (a_Pi rho A B) T ->
  T = a_Star /\ AnnTyping G A a_Star /\
  exists L, forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  intros G rho A B T H. inversion H; subst.
  split; [reflexivity|]. split; [assumption|]. eauto.
Qed.
Lemma AnnTyping_CPi_inv : forall G phi B T, AnnTyping G (a_CPi phi B) T ->
  T = a_Star /\ AnnPropWff G phi /\
  exists L, forall c, c `notin` L -> AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G phi B T H. inversion H; subst.
  split; [reflexivity|]. split; [assumption|]. eauto.
Qed.
Lemma AnnPropWff_inv : forall G a b A, AnnPropWff G (Eq a b A) ->
  exists B, AnnTyping G a A /\ AnnTyping G b B /\ erase_tm A = erase_tm B.
Proof.
  intros G a b A H. inversion H; subst. eauto.
Qed.
(** the type of an application / coercion application unfolds *)
Lemma AnnTyping_App_inv : forall G b rho a T, AnnTyping G (a_App b rho a) T ->
  exists A B, AnnTyping G b (a_Pi rho A B) /\ AnnTyping G a A /\ T = open_tm_wrt_tm B a.
Proof.
  intros G b rho a T H. inversion H; subst. eauto.
Qed.
Lemma AnnTyping_CApp_inv : forall G a1 g T, AnnTyping G (a_CApp a1 g) T ->
  exists a b A B, AnnTyping G a1 (a_CPi (Eq a b A) B) /\ AnnDefEq G (dom G) g a b /\ T = open_tm_wrt_co B g.
Proof.
  intros G a1 g T H. inversion H; subst. eauto 10.
Qed.
Lemma AnnTyping_Abs_inv : forall G rho A a T, AnnTyping G (a_Abs rho A a) T ->
  exists B L, T = a_Pi rho A B /\ AnnTyping G A a_Star /\
   (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
   (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))).
Proof.
  intros G rho A a T H. inversion H; subst. eauto 10.
Qed.
Lemma AnnTyping_CAbs_inv : forall G phi a T, AnnTyping G (a_CAbs phi a) T ->
  exists B L, T = a_CPi phi B /\ AnnPropWff G phi /\
   (forall c, c `notin` L -> AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))).
Proof.
  intros G phi a T H. inversion H; subst. eauto 10.
Qed.
Lemma AnnTyping_Conv_inv : forall G a g T, AnnTyping G (a_Conv a g) T ->
  exists A, AnnTyping G a A /\ AnnDefEq G (dom G) g A T /\ AnnTyping G T a_Star.
Proof.
  intros G a g T H. inversion H; subst. eauto.
Qed.
Lemma AnnTyping_Star_inv : forall G T, AnnTyping G a_Star T -> T = a_Star.
Proof.
  intros G T H. inversion H; subst. reflexivity.
Qed.

(** opening a Pi/CPi body with a well-typed argument stays star-typed *)
Lemma AnnTyping_Pi_open : forall G rho A B a T, AnnTyping G (a_Pi rho A B) T -> AnnTyping G a A ->
  AnnTyping G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros G rho A B a T H Ha.
  destruct (AnnTyping_Pi_inv _ _ _ _ _ H) as [_ [HA [L HL]]].
  pick fresh x for (L \u fv_tm_tm_tm B \u dom G).
  assert (HB := HL x ltac:(auto)).
  pose proof (AnnTyping_tm_subst nil x A G a _ _ HB Ha) as H1.
  simpl in H1.
  rewrite <- tm_subst_tm_tm_intro in H1; auto.
  apply (AnnTyping_lc _ _ _ Ha).
Qed.
Lemma AnnTyping_CPi_open : forall G a b A B g T, AnnTyping G (a_CPi (Eq a b A) B) T -> AnnDefEq G (dom G) g a b ->
  AnnTyping G (open_tm_wrt_co B g) a_Star.
Proof.
  intros G a b A B g T H Hg.
  destruct (AnnTyping_CPi_inv _ _ _ _ H) as [_ [HA [L HL]]].
  pick fresh x for (L \u fv_co_co_tm B \u dom G).
  assert (HB := HL x ltac:(auto)).
  pose proof (AnnTyping_co_subst nil x a b A G g _ _ HB Hg) as H1.
  simpl in H1.
  rewrite <- co_subst_co_tm_intro in H1; auto.
  apply (AnnDefEq_lc _ _ _ _ _ Hg).
Qed.

Lemma AnnReg_typing_mut :
  (forall G a A, AnnTyping G a A -> AnnTyping G A a_Star) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> True) /\
  (forall G D g a b, AnnDefEq G D g a b -> True) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply (Ann_mutind (fun G a A _ => AnnTyping G A a_Star) (fun G phi _ => True)
    (fun G D g p1 p2 _ => True) (fun G D g a b _ => True) (fun G _ => True)).
  all: try (intros; exact I).
  all: cbv beta.
  - (* Star *) intros G HG _. apply An_Star; auto.
  - (* Var *) intros G x A HG _ Hb. eapply AnnCtx_binds_Tm; eauto.
  - (* Pi *) intros L G rho A B Hb _ HA _. apply An_Star. eapply AnnTyping_AnnCtx; eauto.
  - (* Abs *) intros L G rho A a B HA IHA Hb IHb Hr. cbv beta in *.
    eapply An_Pi; eauto.
  - (* App *) intros G b rho a B A Hb IHb Ha IHa.
    eapply AnnTyping_Pi_open; eauto.
  - (* Conv *) intros G a g B A Ha IHa Hg _ HB IHB. exact HB.
  - (* CPi *) intros L G phi B Hphi _ Hb _. apply An_Star. eapply AnnPropWff_AnnCtx; eauto.
  - (* CAbs *) intros L G phi a B Hphi _ Hb IHb. cbv beta in *.
    eapply An_CPi; eauto.
  - (* CApp *) intros G a1 g B a b A1 Ha IHa Hg _.
    eapply AnnTyping_CPi_open; eauto.
  - (* Fam *) intros G F A a HG _ Hb HA IHA.
    apply AnnTyping_weaken_head with (E := G) (G := nil) in HA.
    + rewrite app_nil_r in HA. exact HA.
    + rewrite app_nil_r. exact HG.
Qed.

Lemma AnnTyping_regularity : forall G a A, AnnTyping G a A -> AnnTyping G A a_Star.
Proof.
  exact (proj1 AnnReg_typing_mut).
Qed.

(** building an abstraction typing from a typing of the body at one fresh variable *)
Lemma AnnReg_Abs_exists : forall G rho A b L x T,
  AnnTyping G A a_Star -> x `notin` dom G -> x `notin` fv_tm_tm_tm b ->
  AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm b (a_Var_f x)) T ->
  (forall y, y `notin` L -> RhoCheck rho y (erase_tm (open_tm_wrt_tm b (a_Var_f y)))) ->
  exists T', AnnTyping G (a_Abs rho A b) T'.
Proof.
  intros G rho A b L x T HA Hx1 Hx2 HT Hr.
  destruct (AnnTyping_close_tm _ _ _ _ _ HT) as [t' [T' [E1 [E2 [F1 [F2 Hy]]]]]].
  assert (t' = b) by (eapply open_tm_wrt_tm_inj; [exact F1 | exact Hx2 | exact E1]). subst t'.
  exists (a_Pi rho A T').
  eapply An_Abs with (L := L \u dom G).
  - exact HA.
  - intros y Hy'. apply Hy. auto.
  - intros y Hy'. apply Hr. auto.
Qed.

Lemma AnnReg_AbsCong_rhs : forall G D g1 A1 A2 b2 b3 rho B L,
  AnnDefEq G D g1 A1 A2 -> AnnTyping G A1 a_Star -> AnnTyping G A2 a_Star ->
  (forall x, x `notin` L -> open_tm_wrt_tm b3 (a_Var_f x) = open_tm_wrt_tm b2 (a_Conv (a_Var_f x) (g_Sym g1))) ->
  (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))) ->
  AnnTyping G (a_Abs rho A1 b2) B ->
  exists T', AnnTyping G (a_Abs rho A2 b3) T'.
Proof.
  intros G D g1 A1 A2 b2 b3 rho B L Hg HA1 HA2 Heq Hrho Hb2.
  destruct (AnnTyping_Abs_inv _ _ _ _ _ Hb2) as [B' [L' [_ [_ [Hbody _]]]]].
  pick fresh y for (L \u L' \u dom G \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B').
  pick fresh x for (L \u L' \u dom G \u {{y}} \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B').
  set (G' := y ~ Tm A2 ++ G).
  assert (HG : AnnCtx G) by (eapply AnnTyping_AnnCtx; eauto).
  assert (HG' : AnnCtx G') by (apply AnnCtx_extend_Tm; auto).
  assert (HA1' : AnnTyping G' A1 a_Star) by (apply AnnTyping_weaken_head; auto).
  assert (HA2' : AnnTyping G' A2 a_Star) by (apply AnnTyping_weaken_head; auto).
  assert (HG'' : AnnCtx (x ~ Tm A1 ++ G')) by (apply AnnCtx_extend_Tm; auto).
  pose proof (Hbody x ltac:(auto)) as Hbx.
  assert (Hbx' : AnnTyping (x ~ Tm A1 ++ y ~ Tm A2 ++ G) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))).
  { apply (AnnTyping_weaken (x ~ Tm A1) G (y ~ Tm A2)); auto. }
  assert (Hg' : AnnDefEq G' (dom G') g1 A1 A2).
  { apply (AnnDefEq_D_dom G' D). apply AnnDefEq_weaken_head; auto. }
  assert (Hconv : AnnTyping G' (a_Conv (a_Var_f y) (g_Sym g1)) A1).
  { eapply An_Conv with (A := A2).
    - apply An_Var; auto. unfold G'. auto.
    - eapply An_Sym with (B := a_Star) (A := a_Star) (g1 := g_Refl a_Star); auto.
      apply An_Refl with (A := a_Star). apply An_Star; auto.
    - exact HA1'. }
  pose proof (AnnTyping_lc _ _ _ Hconv) as [Hlc _].
  pose proof (AnnTyping_tm_subst nil x A1 G' _ _ _ Hbx' Hconv) as Hs.
  simpl in Hs.
  rewrite <- tm_subst_tm_tm_intro in Hs; auto.
  rewrite <- tm_subst_tm_tm_intro in Hs; auto.
  rewrite <- Heq in Hs; [| auto].
  eapply AnnReg_Abs_exists with (x := y) (L := L); eauto.
Qed.

Lemma AnnReg_Iso_DefEq_mut :
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnPropWff G p1 /\ AnnPropWff G p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> (exists A, AnnTyping G a A) /\ (exists B, AnnTyping G b B)) /\
  (forall G, AnnCtx G -> True).
Proof.
  apply (Ann_mutind (fun G a A _ => True) (fun G phi _ => True)
    (fun G D g p1 p2 _ => AnnPropWff G p1 /\ AnnPropWff G p2)
    (fun G D g a b _ => (exists A, AnnTyping G a A) /\ (exists B, AnnTyping G b B))
    (fun G _ => True)).
  all: try (intros; exact I).
  all: intros; cbv beta in *.
  all: try (split; eexists; eassumption).
  all: try (split; assumption).
  - (* CPiFst *)
    destruct H as [[T1 HT1] [T2 HT2]].
    apply AnnTyping_CPi_inv in HT1 as [_ [? _]].
    apply AnnTyping_CPi_inv in HT2 as [_ [? _]]. auto.
  - (* IsoSym *) tauto.
  - (* Assn *)
    pose proof (AnnCtx_binds_Co _ _ _ a0 b0) as Hw.
    apply AnnPropWff_inv in Hw as [B [? [? _]]]. split; eauto.
  - (* Trans *)
    destruct H as [Ha _]. destruct H0 as [_ Hb]. tauto.
  - (* AbsCong *)
    split.
    + pick fresh x for (L \u dom G \u fv_tm_tm_tm b1).
      destruct (H0 x ltac:(auto)) as [[T HT] _].
      eapply AnnReg_Abs_exists with (L := L) (x := x); eauto.
    + eapply AnnReg_AbsCong_rhs; eauto.
  - (* PiFst *)
    destruct H as [[T1 HT1] [T2 HT2]].
    apply AnnTyping_Pi_inv in HT1 as [_ [? _]].
    apply AnnTyping_Pi_inv in HT2 as [_ [? _]]. eauto.
  - (* PiSnd *)
    destruct H as [[T1 HT1] [T2 HT2]].
    split; eexists; eapply AnnTyping_Pi_open; eauto.
  - (* CPiSnd *)
    destruct H as [[T1 HT1] [T2 HT2]].
    split; eexists; eapply AnnTyping_CPi_open; eauto.
  - (* Cast *)
    destruct H0 as [_ Hw]. 
    apply AnnPropWff_inv in Hw as [B' [? [? _]]]. eauto.
  - (* IsoSnd *)
    destruct H as [Hw1 Hw2].
    apply AnnPropWff_inv in Hw1 as [B1 [Hw1 _]].
    apply AnnPropWff_inv in Hw2 as [B2 [Hw2 _]].
    split; eexists; eapply AnnTyping_regularity; eauto.
Qed.

Lemma AnnIso_regularity : forall G D g p1 p2, AnnIso G D g p1 p2 -> AnnPropWff G p1 /\ AnnPropWff G p2.
Proof.
  exact (proj1 (proj2 (proj2 AnnReg_Iso_DefEq_mut))).
Qed.
Lemma AnnDefEq_regularity : forall G D g a b, AnnDefEq G D g a b ->
  (exists A, AnnTyping G a A) /\ (exists B, AnnTyping G b B).
Proof.
  exact (proj1 (proj2 (proj2 (proj2 AnnReg_Iso_DefEq_mut)))).
Qed.

(* ===== module AnnTools ===== *)

(** * Conversion toolkit for building annotations *)

Lemma AnnTools_tyeq : forall G D A B, AnnTyping G A a_Star -> AnnTyping G B a_Star ->
  erase_tm A = erase_tm B -> AnnDefEq G D (g_Refl2 A B (g_Refl a_Star)) A B.
Proof.
  intros G D A B HA HB He.
  assert (HC : AnnCtx G) by (eapply AnnTyping_AnnCtx; eauto).
  eapply An_EraseEq with (A := a_Star) (B := a_Star); eauto.
  eapply An_Refl. apply An_Star. auto.
Qed.

Lemma AnnTools_erase_tm_inj : forall b' b x, x `notin` fv_tm_tm_tm b' -> x `notin` fv_tm_tm_tm b ->
  erase_tm (open_tm_wrt_tm b' (a_Var_f x)) = open_tm_wrt_tm b (a_Var_f x) -> erase_tm b' = b.
Proof.
  intros b' b x H1 H2 H3.
  rewrite erase_tm_open_tm_wrt_tm in H3. simpl in H3.
  apply open_tm_wrt_tm_inj with (x := x); auto.
  pose proof (fv_tm_tm_tm_erase_tm b'). fsetdec.
Qed.

Lemma AnnTools_erase_co_inj : forall b' b c, c `notin` fv_co_co_tm b ->
  erase_tm (open_tm_wrt_co b' (g_Var_f c)) = open_tm_wrt_co b (g_Var_f c) -> erase_tm b' = b.
Proof.
  intros b' b c H2 H3.
  rewrite erase_tm_open_tm_wrt_co in H3.
  apply open_tm_wrt_co_inj with (c := c); auto.
  - pose proof (fv_co_co_tm_erase_tm b'). fsetdec.
  - rewrite open_tm_wrt_co_erase_tm. auto.
Qed.

(** retype a term along an erasure-equal type *)
Lemma ann_conv : forall G a A B, AnnTyping G a A -> AnnTyping G B a_Star -> erase_tm A = erase_tm B ->
  exists a', erase_tm a' = erase_tm a /\ AnnTyping G a' B.
Proof.
  intros G a A B Ha HB He.
  exists (a_Conv a (g_Refl2 A B (g_Refl a_Star))). split; [reflexivity|].
  eapply An_Conv; eauto.
  apply AnnTools_tyeq; auto.
  eapply AnnTyping_regularity; eauto.
Qed.
(** coercion between erasure-equal, well-typed terms (types are erasure-equal too) *)
Lemma ann_refl2 : forall G D a b A B, AnnTyping G a A -> AnnTyping G b B ->
  erase_tm a = erase_tm b -> erase_tm A = erase_tm B -> exists g, AnnDefEq G D g a b.
Proof.
  intros G D a b A B Ha Hb He HAB.
  exists (g_Refl2 a b (g_Refl2 A B (g_Refl a_Star))).
  eapply An_EraseEq; eauto.
  apply AnnTools_tyeq; auto; eapply AnnTyping_regularity; eauto.
Qed.
Lemma ann_align2 : forall G D g a b A a' b' A' B',
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b A -> AnnTyping G a' A' -> AnnTyping G b' B' ->
  erase_tm a = erase_tm a' -> erase_tm b = erase_tm b' -> erase_tm A = erase_tm A' -> erase_tm A = erase_tm B' ->
  exists g', AnnDefEq G D g' a' b'.
Proof.
  intros G D g a b A a' b' A' B' Hg Ha Hb Ha' Hb' E1 E2 E3 E4.
  assert (HA : AnnTyping G A a_Star) by (eapply AnnTyping_regularity; eauto).
  assert (HA' : AnnTyping G A' a_Star) by (eapply AnnTyping_regularity; eauto).
  destruct (ann_refl2 G D a' a A' A Ha' Ha (eq_sym E1) (eq_sym E3)) as [g1 H1].
  destruct (ann_refl2 G D b b' A B' Hb Hb' E2 E4) as [g2 H2].
  exists (g_Trans g1 (g_Trans g g2)).
  eapply An_Trans with (a1 := a) (A := A') (A1 := A) (g3 := g_Refl2 A' A (g_Refl a_Star)); eauto.
  - eapply An_Trans with (a1 := b) (A := A) (A1 := A) (g3 := g_Refl2 A A (g_Refl a_Star)); eauto.
    apply AnnTools_tyeq; auto.
  - apply AnnTools_tyeq; auto.
Qed.
(** change the endpoints of a coercion for erasure-equal ones *)
Lemma ann_align : forall G D g a b A a' b' A',
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b A -> AnnTyping G a' A' -> AnnTyping G b' A' ->
  erase_tm a = erase_tm a' -> erase_tm b = erase_tm b' -> erase_tm A = erase_tm A' ->
  exists g', AnnDefEq G D g' a' b'.
Proof.
  intros. eapply ann_align2; eauto.
Qed.
(** retype both endpoints of a coercion at a given erasure-equal type *)
Lemma ann_retype_defeq : forall G D g a b A C,
  AnnDefEq G D g a b -> AnnTyping G a A -> AnnTyping G b A -> AnnTyping G C a_Star -> erase_tm A = erase_tm C ->
  exists g' a' b', erase_tm a' = erase_tm a /\ erase_tm b' = erase_tm b /\
    AnnDefEq G D g' a' b' /\ AnnTyping G a' C /\ AnnTyping G b' C.
Proof.
  intros G D g a b A C Hg Ha Hb HC He.
  destruct (ann_conv G a A C Ha HC He) as [a' [E1 H1]].
  destruct (ann_conv G b A C Hb HC He) as [b' [E2 H2]].
  destruct (ann_align G D g a b A a' b' C Hg Ha Hb H1 H2 (eq_sym E1) (eq_sym E2) He) as [g' Hg'].
  exists g', a', b'. auto.
Qed.
(** shapes of types up to erasure *)
Lemma ann_pi_shape : forall G P T rho X Y, AnnTyping G P T -> erase_tm P = a_Pi rho X Y ->
  exists A1 B1, erase_tm A1 = X /\ erase_tm B1 = Y /\ AnnTyping G (a_Pi rho A1 B1) a_Star.
Proof.
  intros G P T rho X Y H. revert rho X Y.
  induction H; intros rho0 X Y He; simpl in He; try discriminate.
  - injection He as E1 E2 E3. subst.
    exists A, B. repeat split; auto. eapply An_Pi; eauto.
  - destruct rho; discriminate.
  - eauto.
Qed.
Lemma ann_cpi_shape : forall G P T phi Y, AnnTyping G P T -> erase_tm P = a_CPi phi Y ->
  exists phi1 B1, erase_constraint phi1 = phi /\ erase_tm B1 = Y /\ AnnTyping G (a_CPi phi1 B1) a_Star.
Proof.
  intros G P T phi Y H. revert phi Y.
  induction H; intros phi0 Y He; simpl in He; try discriminate.
  - destruct rho; discriminate.
  - eauto.
  - injection He as E1 E2. subst.
    exists phi, B. repeat split; auto. eapply An_CPi; eauto.
Qed.
(** the equality (a_Pi ...) obtained by shape has the same erasure as P *)

(** ** binders: from one fresh instance to a single body that works for all fresh variables *)
Lemma ann_bind_tm : forall G0 A0 b B L,
  AnnTyping G0 A0 a_Star ->
  (forall x, x `notin` L -> exists b0 B0, erase_tm b0 = open_tm_wrt_tm b (a_Var_f x) /\
       erase_tm B0 = open_tm_wrt_tm B (a_Var_f x) /\ AnnTyping (x ~ Tm A0 ++ G0) b0 B0) ->
  exists b1 B1, erase_tm b1 = b /\ erase_tm B1 = B /\
    (forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm B1 (a_Var_f y))).
Proof.
  intros G0 A0 b B L HA H.
  pick fresh x for (L \u dom G0 \u fv_tm_tm_tm b \u fv_tm_tm_tm B).
  destruct (H x) as [b0 [B0 [E1 [E2 Ht]]]]; [fsetdec|].
  destruct (AnnTyping_close_tm _ _ _ _ _ Ht) as [b' [B' [O1 [O2 [N1 [N2 Hy]]]]]].
  subst b0 B0.
  exists b', B'. repeat split; auto.
  - eapply AnnTools_erase_tm_inj; eauto.
  - eapply AnnTools_erase_tm_inj; eauto.
Qed.
Lemma ann_bind_co : forall G0 phi0 b B L,
  AnnPropWff G0 phi0 ->
  (forall c, c `notin` L -> exists b0 B0, erase_tm b0 = open_tm_wrt_co b (g_Var_f c) /\
       erase_tm B0 = open_tm_wrt_co B (g_Var_f c) /\ AnnTyping (c ~ Co phi0 ++ G0) b0 B0) ->
  exists b1 B1, erase_tm b1 = b /\ erase_tm B1 = B /\
    (forall c, c `notin` dom G0 -> AnnTyping (c ~ Co phi0 ++ G0) (open_tm_wrt_co b1 (g_Var_f c)) (open_tm_wrt_co B1 (g_Var_f c))).
Proof.
  intros G0 phi0 b B L HA H.
  pick fresh x for (L \u dom G0 \u fv_co_co_tm b \u fv_co_co_tm B).
  destruct (H x) as [b0 [B0 [E1 [E2 Ht]]]]; [fsetdec|].
  destruct (AnnTyping_close_co _ _ _ _ _ Ht) as [b' [B' [O1 [O2 [N1 [N2 Hy]]]]]].
  subst b0 B0.
  exists b', B'. repeat split; auto.
  - eapply AnnTools_erase_co_inj; eauto.
  - eapply AnnTools_erase_co_inj; eauto.
Qed.
(** DefEq binder (term variable). The family of coercions is given by a body g1 opened by variables. *)
Lemma ann_bind_defeq_tm : forall G0 A0 D u v T L,
  AnnTyping G0 A0 a_Star ->
  (forall x, x `notin` L -> exists g u0 v0 T0,
       erase_tm u0 = open_tm_wrt_tm u (a_Var_f x) /\ erase_tm v0 = open_tm_wrt_tm v (a_Var_f x) /\
       erase_tm T0 = open_tm_wrt_tm T (a_Var_f x) /\
       AnnDefEq (x ~ Tm A0 ++ G0) D g u0 v0 /\ AnnTyping (x ~ Tm A0 ++ G0) u0 T0 /\ AnnTyping (x ~ Tm A0 ++ G0) v0 T0) ->
  exists g1 u1 v1 T1, erase_tm u1 = u /\ erase_tm v1 = v /\ erase_tm T1 = T /\
    (forall y, y `notin` dom G0 ->
       AnnDefEq (y ~ Tm A0 ++ G0) D (open_co_wrt_tm g1 (a_Var_f y)) (open_tm_wrt_tm u1 (a_Var_f y)) (open_tm_wrt_tm v1 (a_Var_f y)) /\
       AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm u1 (a_Var_f y)) (open_tm_wrt_tm T1 (a_Var_f y)) /\
       AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm v1 (a_Var_f y)) (open_tm_wrt_tm T1 (a_Var_f y))).
Proof.
  intros G0 A0 D u v T L HA H.
  pick fresh x for (L \u dom G0 \u fv_tm_tm_tm u \u fv_tm_tm_tm v \u fv_tm_tm_tm T).
  destruct (H x) as [g [u0 [v0 [T0 [E1 [E2 [E3 [Hd [Hu Hv]]]]]]]]]; [fsetdec|].
  destruct (AnnDefEq_close_tm _ _ _ _ _ _ _ Hd) as [g' [u' [v' [Og [Ou [Ov [Ng [Nu [Nv Hy]]]]]]]]].
  destruct (AnnTyping_close_tm _ _ _ _ _ Hu) as [u'' [T' [Ou' [OT' [Nu' [NT' Hyu]]]]]].
  destruct (AnnTyping_close_tm _ _ _ _ _ Hv) as [v'' [T'' [Ov' [OT'' [Nv' [NT'' Hyv]]]]]].
  assert (Hu1 : u'' = u') by (apply open_tm_wrt_tm_inj with (x := x); auto; congruence).
  assert (Hv1 : v'' = v') by (apply open_tm_wrt_tm_inj with (x := x); auto; congruence).
  assert (HT1 : T'' = T') by (apply open_tm_wrt_tm_inj with (x := x); auto; congruence).
  subst u'' v'' T''. subst u0 v0 T0.
  exists g', u', v', T'. repeat split; auto.
  - eapply AnnTools_erase_tm_inj; eauto.
  - eapply AnnTools_erase_tm_inj; eauto.
  - eapply AnnTools_erase_tm_inj; eauto.
Qed.
Lemma ann_bind_defeq_co : forall G0 phi0 D u v T L,
  AnnPropWff G0 phi0 ->
  (forall c, c `notin` L -> exists g u0 v0 T0,
       erase_tm u0 = open_tm_wrt_co u (g_Var_f c) /\ erase_tm v0 = open_tm_wrt_co v (g_Var_f c) /\
       erase_tm T0 = open_tm_wrt_co T (g_Var_f c) /\
       AnnDefEq (c ~ Co phi0 ++ G0) D g u0 v0 /\ AnnTyping (c ~ Co phi0 ++ G0) u0 T0 /\ AnnTyping (c ~ Co phi0 ++ G0) v0 T0) ->
  exists g1 u1 v1 T1, erase_tm u1 = u /\ erase_tm v1 = v /\ erase_tm T1 = T /\
    (forall c, c `notin` dom G0 ->
       AnnDefEq (c ~ Co phi0 ++ G0) D (open_co_wrt_co g1 (g_Var_f c)) (open_tm_wrt_co u1 (g_Var_f c)) (open_tm_wrt_co v1 (g_Var_f c)) /\
       AnnTyping (c ~ Co phi0 ++ G0) (open_tm_wrt_co u1 (g_Var_f c)) (open_tm_wrt_co T1 (g_Var_f c)) /\
       AnnTyping (c ~ Co phi0 ++ G0) (open_tm_wrt_co v1 (g_Var_f c)) (open_tm_wrt_co T1 (g_Var_f c))).
Proof.
  intros G0 phi0 D u v T L HA H.
  pick fresh x for (L \u dom G0 \u D \u fv_co_co_tm u \u fv_co_co_tm v \u fv_co_co_tm T).
  destruct (H x) as [g [u0 [v0 [T0 [E1 [E2 [E3 [Hd [Hu Hv]]]]]]]]]; [fsetdec|].
  destruct (AnnDefEq_close_co _ _ _ _ _ _ _ Hd) as [g' [u' [v' [Og [Ou [Ov [Ng [Nu [Nv Hy]]]]]]]]].
  destruct (AnnTyping_close_co _ _ _ _ _ Hu) as [u'' [T' [Ou' [OT' [Nu' [NT' Hyu]]]]]].
  destruct (AnnTyping_close_co _ _ _ _ _ Hv) as [v'' [T'' [Ov' [OT'' [Nv' [NT'' Hyv]]]]]].
  assert (Hu1 : u'' = u') by (apply open_tm_wrt_co_inj with (c := x); auto; congruence).
  assert (Hv1 : v'' = v') by (apply open_tm_wrt_co_inj with (c := x); auto; congruence).
  assert (HT1 : T'' = T') by (apply open_tm_wrt_co_inj with (c := x); auto; congruence).
  subst u'' v'' T''. subst u0 v0 T0.
  exists g', u', v', T'. repeat split; auto.
  - eapply AnnTools_erase_co_inj; eauto.
  - eapply AnnTools_erase_co_inj; eauto.
  - eapply AnnTools_erase_co_inj; eauto.
  - apply Hy with (D'' := D); try assumption.
    + fsetdec.
    + intros Hin. exfalso. fsetdec.
Qed.

(* ===== module ErWeak ===== *)

(** * Basic structural properties of the erased (implicit) system *)

Lemma ErWeak_Ctx_mut :
  (forall G a A, Typing G a A -> Ctx G) /\
  (forall G phi, PropWff G phi -> Ctx G) /\
  (forall G D p1 p2, Iso G D p1 p2 -> Ctx G) /\
  (forall G D a b A, DefEq G D a b A -> Ctx G) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; auto.
Qed.

Lemma Typing_Ctx : forall G a A, Typing G a A -> Ctx G.
Proof. intros. destruct ErWeak_Ctx_mut as [H1 _]. eauto. Qed.
Lemma PropWff_Ctx : forall G phi, PropWff G phi -> Ctx G.
Proof. intros. destruct ErWeak_Ctx_mut as [_ [H1 _]]. eauto. Qed.
Lemma Iso_Ctx : forall G D p1 p2, Iso G D p1 p2 -> Ctx G.
Proof. intros. destruct ErWeak_Ctx_mut as [_ [_ [H1 _]]]. eauto. Qed.
Lemma DefEq_Ctx : forall G D a b A, DefEq G D a b A -> Ctx G.
Proof. intros. destruct ErWeak_Ctx_mut as [_ [_ [_ [H1 _]]]]. eauto. Qed.
Lemma Ctx_uniq : forall G, Ctx G -> uniq G.
Proof.
  induction 1; simpl_env; auto using uniq_push.
Qed.

Lemma Ctx_extend_Tm : forall G x A, Typing G A a_Star -> x `notin` dom G -> Ctx (x ~ Tm A ++ G).
Proof. intros. eapply E_ConsTm; eauto using Typing_Ctx. Qed.
Lemma Ctx_extend_Co : forall G c phi, PropWff G phi -> c `notin` dom G -> Ctx (c ~ Co phi ++ G).
Proof. intros. eapply E_ConsCo; eauto using PropWff_Ctx. Qed.

(** monotonicity and normalization of the available set *)
Lemma ErWeak_mono_mut :
  (forall G a A, Typing G a A -> True) /\
  (forall G phi, PropWff G phi -> True) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall D', D [<=] D' -> Iso G D' p1 p2) /\
  (forall G D a b A, DefEq G D a b A -> forall D', D [<=] D' -> DefEq G D' a b A) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; auto.
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  - eapply E_Assn; eauto.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Beta; eauto.
  - eapply E_PiCong with (L := L); eauto.
  - eapply E_AbsCong with (L := L); eauto.
  - eapply E_AppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - eapply E_CPiCong with (L := L); eauto.
  - eapply E_CAbsCong with (L := L); eauto.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
Qed.

Lemma DefEq_D_mono : forall G D a b A, DefEq G D a b A -> forall D', D [<=] D' -> DefEq G D' a b A.
Proof. intros. destruct ErWeak_mono_mut as [_ [_ [_ [H1 _]]]]. eauto. Qed.
Lemma Iso_D_mono : forall G D p1 p2, Iso G D p1 p2 -> forall D', D [<=] D' -> Iso G D' p1 p2.
Proof. intros. destruct ErWeak_mono_mut as [_ [_ [H1 _]]]. eauto. Qed.

Ltac ErWeak_ih := match goal with h : forall x, x `notin` _ -> DefEq _ (AtomSetImpl.inter _ _) _ _ _ |- _ => apply h end.

Lemma ErWeak_norm_mut :
  (forall G a A, Typing G a A -> True) /\
  (forall G phi, PropWff G phi -> True) /\
  (forall G D p1 p2, Iso G D p1 p2 -> Iso G (AtomSetImpl.inter D (dom G)) p1 p2) /\
  (forall G D a b A, DefEq G D a b A -> DefEq G (AtomSetImpl.inter D (dom G)) a b A) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; auto.
  - eapply E_PropCong; eauto.
  - eapply E_IsoConv; eauto.
  - eapply E_CPiFst; eauto.
  - eapply E_Assn; eauto.
  - eapply E_Refl; eauto.
  - eapply E_Sym; eauto.
  - eapply E_Trans; eauto.
  - eapply E_Beta; eauto.
  - eapply E_PiCong with (L := L \u D); eauto.
    intros x Hx.
    eapply DefEq_D_mono; [ErWeak_ih; fsetdec|].
    simpl_env. fsetdec.
  - eapply E_AbsCong with (L := L \u D); eauto.
    intros x Hx.
    eapply DefEq_D_mono; [ErWeak_ih; fsetdec|].
    simpl_env. fsetdec.
  - eapply E_AppCong; eauto.
  - eapply E_IAppCong; eauto.
  - eapply E_PiFst; eauto.
  - eapply E_PiSnd; eauto.
  - eapply E_CPiCong with (L := L \u D); eauto.
    intros x Hx.
    eapply DefEq_D_mono; [ErWeak_ih; fsetdec|].
    simpl_env. fsetdec.
  - eapply E_CAbsCong with (L := L \u D); eauto.
    intros x Hx.
    eapply DefEq_D_mono; [ErWeak_ih; fsetdec|].
    simpl_env. fsetdec.
  - eapply E_CAppCong; eauto.
  - eapply E_CPiSnd; eauto.
  - eapply E_Cast; eauto.
  - eapply E_EqConv; eauto.
  - eapply E_IsoSnd; eauto.
Qed.

Lemma DefEq_D_norm : forall G D a b A, DefEq G D a b A -> DefEq G (AtomSetImpl.inter D (dom G)) a b A.
Proof. intros. destruct ErWeak_norm_mut as [_ [_ [_ [H1 _]]]]. eauto. Qed.
Lemma Iso_D_norm : forall G D p1 p2, Iso G D p1 p2 -> Iso G (AtomSetImpl.inter D (dom G)) p1 p2.
Proof. intros. destruct ErWeak_norm_mut as [_ [_ [H1 _]]]. eauto. Qed.
Lemma DefEq_D_dom : forall G D a b A, DefEq G D a b A -> DefEq G (dom G) a b A.
Proof. intros. eapply DefEq_D_mono; [apply DefEq_D_norm; eauto|]. fsetdec. Qed.
Lemma Iso_D_dom : forall G D p1 p2, Iso G D p1 p2 -> Iso G (dom G) p1 p2.
Proof. intros. eapply Iso_D_mono; [apply Iso_D_norm; eauto|]. fsetdec. Qed.

(** local closure *)
Lemma ErWeak_lc_Pi_inv : forall rho A B, lc_tm (a_Pi rho A B) -> lc_tm A /\ (forall x, lc_tm (open_tm_wrt_tm B (a_Var_f x))).
Proof. intros. inversion H; subst; auto. Qed.
Lemma ErWeak_lc_CPi_inv : forall phi B, lc_tm (a_CPi phi B) -> lc_constraint phi /\ (forall c, lc_tm (open_tm_wrt_co B (g_Var_f c))).
Proof. intros. inversion H; subst; auto. Qed.
Lemma ErWeak_lc_Pi_open : forall rho A B a, lc_tm (a_Pi rho A B) -> lc_tm a -> lc_tm (open_tm_wrt_tm B a).
Proof.
  intros. apply ErWeak_lc_Pi_inv in H as [H1 H2].
  pick fresh x for (fv_tm_tm_tm B).
  eapply lc_open_tm_wrt_tm with (x := x); eauto.
Qed.
Lemma ErWeak_lc_CPi_open : forall phi B g, lc_tm (a_CPi phi B) -> lc_co g -> lc_tm (open_tm_wrt_co B g).
Proof.
  intros. apply ErWeak_lc_CPi_inv in H as [H1 H2].
  pick fresh x for (fv_co_co_tm B).
  eapply lc_open_tm_wrt_co with (c := x); eauto.
Qed.
Lemma ErWeak_lc_Eq_inv : forall a b A, lc_constraint (Eq a b A) -> lc_tm a /\ lc_tm b /\ lc_tm A.
Proof. intros. inversion H; subst; auto. Qed.

Lemma ErWeak_binds_cons : forall x s y t (G : context), binds x s ((y ~ t) ++ G) -> (x = y /\ s = t) \/ binds x s G.
Proof. intros. simpl_env in H. apply binds_cons_1 in H. auto. Qed.

Lemma ErWeak_lc_mut :
  (forall G a A, Typing G a A -> lc_tm a /\ lc_tm A) /\
  (forall G phi, PropWff G phi -> lc_constraint phi) /\
  (forall G D p1 p2, Iso G D p1 p2 -> lc_constraint p1 /\ lc_constraint p2) /\
  (forall G D a b A, DefEq G D a b A -> lc_tm a /\ lc_tm b /\ lc_tm A) /\
  (forall G, Ctx G ->
     (forall x A, binds x (Tm A) G -> lc_tm A) /\ (forall c phi, binds c (Co phi) G -> lc_constraint phi)).
Proof.
  apply Typing_mutind; intros.
  - (* E_Star *) split; constructor.
  - (* E_Var *) split; [constructor | destruct H as [H _]; eauto].
  - (* E_Pi *)
    pick fresh x for (L \u fv_tm_tm_tm B).
    destruct (H x) as [Hx _]; [fsetdec|].
    destruct H0.
    split; [eapply lc_a_Pi_exists with (x := x); eauto | constructor].
  - (* E_Abs *)
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_tm_tm_tm B).
    destruct (H x) as [Hx Hy]; [fsetdec|].
    destruct H0 as [H0 _].
    split.
    + eapply lc_a_UAbs_exists with (x := x); eauto.
    + eapply lc_a_Pi_exists with (x := x); eauto.
  - (* E_App *)
    destruct H as [? ?]. destruct H0 as [? ?].
    split; [constructor; auto | eapply ErWeak_lc_Pi_open; eauto].
  - (* E_IApp *)
    destruct H as [? ?]. destruct H0 as [? ?].
    split; [constructor; auto; constructor | eapply ErWeak_lc_Pi_open; eauto].
  - (* E_Conv *)
    destruct H as [? ?]. destruct H1 as [? ?].
    split; auto.
  - (* E_CPi *)
    pick fresh x for (L \u fv_co_co_tm B).
    destruct (H x) as [Hx _]; [fsetdec|].
    split; [eapply lc_a_CPi_exists with (c := x); eauto | constructor].
  - (* E_CAbs *)
    pick fresh x for (L \u fv_co_co_tm a \u fv_co_co_tm B).
    destruct (H x) as [Hx Hy]; [fsetdec|].
    split.
    + eapply lc_a_UCAbs_exists with (c := x); eauto.
    + eapply lc_a_CPi_exists with (c := x); eauto.
  - (* E_CApp *)
    destruct H as [? ?]. destruct H0 as [? [? ?]].
    split; [constructor; auto; constructor | eapply ErWeak_lc_CPi_open; eauto; constructor].
  - (* E_Fam *)
    destruct (toplevel_closed _ _ _ b) as [? [? ?]].
    split; [constructor | auto].
  - (* E_Wff *)
    destruct H as [? ?]. destruct H0 as [? ?]. constructor; auto.
  - (* E_PropCong *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    split; constructor; auto.
  - (* E_IsoConv *)
    split; auto.
  - (* E_CPiFst *)
    destruct H as [? [? ?]].
    apply ErWeak_lc_CPi_inv in H. apply ErWeak_lc_CPi_inv in H0.
    tauto.
  - (* E_Assn *)
    destruct H as [_ H]. apply H in b0. apply ErWeak_lc_Eq_inv in b0. auto.
  - (* E_Refl *)
    destruct H; auto.
  - (* E_Sym *)
    destruct H as [? [? ?]]. auto.
  - (* E_Trans *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]]. auto.
  - (* E_Beta *)
    destruct H as [? ?]. destruct H0 as [? ?]. auto.
  - (* E_PiCong *)
    destruct H1 as [? ?]. destruct H2 as [? ?]. destruct H3 as [? ?].
    destruct H as [? [? ?]].
    auto.
  - (* E_AbsCong *)
    pick fresh x for (L \u fv_tm_tm_tm b1 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm B).
    destruct (H x) as [Hx1 [Hx2 Hx3]]; [fsetdec|].
    destruct H0 as [H0 _].
    repeat split.
    + eapply lc_a_UAbs_exists with (x := x); eauto.
    + eapply lc_a_UAbs_exists with (x := x); eauto.
    + eapply lc_a_Pi_exists with (x := x); eauto.
  - (* E_AppCong *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    repeat split; try (constructor; auto).
    eapply ErWeak_lc_Pi_open; eauto.
  - (* E_IAppCong *)
    destruct H as [? [? ?]]. destruct H0 as [? ?].
    repeat split; try (constructor; auto; constructor).
    eapply ErWeak_lc_Pi_open; eauto.
  - (* E_PiFst *)
    destruct H as [? [? ?]].
    apply ErWeak_lc_Pi_inv in H. apply ErWeak_lc_Pi_inv in H0.
    repeat split; tauto || constructor.
  - (* E_PiSnd *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    repeat split; try constructor; eapply ErWeak_lc_Pi_open; eauto.
  - (* E_CPiCong *)
    destruct H as [? ?]. destruct H2 as [? ?]. destruct H3 as [? ?].
    repeat split; auto; constructor.
  - (* E_CAbsCong *)
    pick fresh x for (L \u fv_co_co_tm a \u fv_co_co_tm b \u fv_co_co_tm B).
    destruct (H x) as [Hx1 [Hx2 Hx3]]; [fsetdec|].
    repeat split.
    + eapply lc_a_UCAbs_exists with (c := x); eauto.
    + eapply lc_a_UCAbs_exists with (c := x); eauto.
    + eapply lc_a_CPi_exists with (c := x); eauto.
  - (* E_CAppCong *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    repeat split; try (constructor; auto; constructor).
    eapply ErWeak_lc_CPi_open; eauto. constructor.
  - (* E_CPiSnd *)
    destruct H as [? [? ?]].
    repeat split; try constructor; eapply ErWeak_lc_CPi_open; eauto; constructor.
  - (* E_Cast *)
    destruct H as [? [? ?]]. destruct H0 as [? Hq].
    apply ErWeak_lc_Eq_inv in Hq. tauto.
  - (* E_EqConv *)
    destruct H as [? [? ?]]. destruct H0 as [? [? ?]].
    auto.
  - (* E_IsoSnd *)
    destruct H as [? ?].
    apply ErWeak_lc_Eq_inv in H. apply ErWeak_lc_Eq_inv in H0.
    repeat split; tauto || constructor.
  - (* E_Empty *)
    split; intros; inversion H.
  - (* E_ConsTm *)
    destruct H as [H1 H2]. destruct H0 as [H3 _].
    split.
    + intros x0 A0 Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs; subst; auto | eauto].
    + intros cc pp Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs | eauto].
  - (* E_ConsCo *)
    destruct H as [H1 H2].
    split.
    + intros x0 A0 Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs | eauto].
    + intros cc pp Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs; subst; auto | eauto].
Qed.

Lemma Typing_lc : forall G a A, Typing G a A -> lc_tm a /\ lc_tm A.
Proof. intros. destruct ErWeak_lc_mut as [H1 _]. eauto. Qed.
Lemma PropWff_lc : forall G phi, PropWff G phi -> lc_constraint phi.
Proof. intros. destruct ErWeak_lc_mut as [_ [H1 _]]. eauto. Qed.
Lemma Iso_lc : forall G D p1 p2, Iso G D p1 p2 -> lc_constraint p1 /\ lc_constraint p2.
Proof. intros. destruct ErWeak_lc_mut as [_ [_ [H1 _]]]. eauto. Qed.
Lemma DefEq_lc : forall G D a b A, DefEq G D a b A -> lc_tm a /\ lc_tm b /\ lc_tm A.
Proof. intros. destruct ErWeak_lc_mut as [_ [_ [_ [H1 _]]]]. eauto. Qed.
Lemma Ctx_lc : forall G, Ctx G ->
  (forall x A, binds x (Tm A) G -> lc_tm A) /\ (forall c phi, binds c (Co phi) G -> lc_constraint phi).
Proof. intros. destruct ErWeak_lc_mut as [_ [_ [_ [_ H1]]]]. eauto. Qed.

(** scope *)
Lemma ErWeak_dom_cons : forall x (s : sort) (G : context), dom (x ~ s ++ G) [=] add x (dom G).
Proof. intros. simpl_env. simpl. fsetdec. Qed.

Lemma ErWeak_bind_tm : forall B x (s : sort) G,
  x `notin` fv_tm_tm_tm B -> x `notin` fv_co_co_tm B ->
  fv_tm_tm_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom (x ~ s ++ G) ->
  fv_co_co_tm (open_tm_wrt_tm B (a_Var_f x)) [<=] dom (x ~ s ++ G) ->
  fv_tm_tm_tm B [<=] dom G /\ fv_co_co_tm B [<=] dom G.
Proof.
  intros.
  pose proof (fv_tm_tm_tm_open_tm_wrt_tm_lower B (a_Var_f x)).
  pose proof (fv_co_co_tm_open_tm_wrt_tm_lower B (a_Var_f x)).
  pose proof (ErWeak_dom_cons x s G).
  split; fsetdec.
Qed.

Lemma ErWeak_bind_co : forall B c (s : sort) G,
  c `notin` fv_tm_tm_tm B -> c `notin` fv_co_co_tm B ->
  fv_tm_tm_tm (open_tm_wrt_co B (g_Var_f c)) [<=] dom (c ~ s ++ G) ->
  fv_co_co_tm (open_tm_wrt_co B (g_Var_f c)) [<=] dom (c ~ s ++ G) ->
  fv_tm_tm_tm B [<=] dom G /\ fv_co_co_tm B [<=] dom G.
Proof.
  intros.
  pose proof (fv_tm_tm_tm_open_tm_wrt_co_lower B (g_Var_f c)).
  pose proof (fv_co_co_tm_open_tm_wrt_co_lower B (g_Var_f c)).
  pose proof (ErWeak_dom_cons c s G).
  split; fsetdec.
Qed.

Ltac ErWeak_sc :=
  repeat match goal with h : _ /\ _ |- _ => destruct h end;
  simpl in *; repeat split; fsetdec.

Lemma ErWeak_scope_mut :
  (forall G a A, Typing G a A ->
     fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
  (forall G phi, PropWff G phi ->
     fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G) /\
  (forall G D p1 p2, Iso G D p1 p2 ->
     fv_tm_tm_constraint p1 [<=] dom G /\ fv_co_co_constraint p1 [<=] dom G /\
     fv_tm_tm_constraint p2 [<=] dom G /\ fv_co_co_constraint p2 [<=] dom G) /\
  (forall G D a b A, DefEq G D a b A ->
     fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm b [<=] dom G /\ fv_co_co_tm b [<=] dom G /\
     fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
  (forall G, Ctx G ->
     (forall x A, binds x (Tm A) G -> fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
     (forall c phi, binds c (Co phi) G -> fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G)).
Proof.
  apply Typing_mutind; intros.
  - (* E_Star *) ErWeak_sc.
  - (* E_Var *)
    destruct H as [H _]. destruct (H _ _ b) as [? ?].
    apply binds_In in b. ErWeak_sc.
  - (* E_Pi *)
    pick fresh x for (L \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1 [b2 _]]; [fsetdec|].
    destruct (ErWeak_bind_tm B x (Tm A) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_Abs *)
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_co_co_tm a \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1 [b2 [b3 b4]]]; [fsetdec|].
    destruct (ErWeak_bind_tm a x (Tm A) G); try fsetdec; auto.
    destruct (ErWeak_bind_tm B x (Tm A) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_App *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B a).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B a).
    ErWeak_sc.
  - (* E_IApp *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B a).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B a).
    ErWeak_sc.
  - (* E_Conv *) ErWeak_sc.
  - (* E_CPi *)
    pick fresh x for (L \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1 [b2 _]]; [fsetdec|].
    destruct (ErWeak_bind_co B x (Co phi) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_CAbs *)
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_co_co_tm a \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1 [b2 [b3 b4]]]; [fsetdec|].
    destruct (ErWeak_bind_co a x (Co phi) G); try fsetdec; auto.
    destruct (ErWeak_bind_co B x (Co phi) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_CApp *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B1 g_Triv).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B1 g_Triv).
    ErWeak_sc.
  - (* E_Fam *)
    ErWeak_sc.
  - (* E_Wff *) ErWeak_sc.
  - (* E_PropCong *) ErWeak_sc.
  - (* E_IsoConv *) ErWeak_sc.
  - (* E_CPiFst *) ErWeak_sc.
  - (* E_Assn *)
    destruct H as [_ H]. destruct (H _ _ b0) as [? ?]. ErWeak_sc.
  - (* E_Refl *) ErWeak_sc.
  - (* E_Sym *) ErWeak_sc.
  - (* E_Trans *) ErWeak_sc.
  - (* E_Beta *) ErWeak_sc.
  - (* E_PiCong *) ErWeak_sc.
  - (* E_AbsCong *)
    pick fresh x for (L \u fv_tm_tm_tm b1 \u fv_co_co_tm b1 \u fv_tm_tm_tm b2 \u fv_co_co_tm b2 \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1' [b1'' [b2' [b2'' [b3 b4]]]]]; [fsetdec|].
    destruct (ErWeak_bind_tm b1 x (Tm A1) G); try fsetdec; auto.
    destruct (ErWeak_bind_tm b2 x (Tm A1) G); try fsetdec; auto.
    destruct (ErWeak_bind_tm B x (Tm A1) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_AppCong *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B a2).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B a2).
    ErWeak_sc.
  - (* E_IAppCong *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B a).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B a).
    ErWeak_sc.
  - (* E_PiFst *) ErWeak_sc.
  - (* E_PiSnd *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B1 a1).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B1 a1).
    pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B2 a2).
    pose proof (fv_co_co_tm_open_tm_wrt_tm_upper B2 a2).
    ErWeak_sc.
  - (* E_CPiCong *) ErWeak_sc.
  - (* E_CAbsCong *)
    pick fresh x for (L \u fv_tm_tm_tm a \u fv_co_co_tm a \u fv_tm_tm_tm b \u fv_co_co_tm b \u fv_tm_tm_tm B \u fv_co_co_tm B).
    destruct (H x) as [b1' [b1'' [b2' [b2'' [b3 b4]]]]]; [fsetdec|].
    destruct (ErWeak_bind_co a x (Co phi1) G); try fsetdec; auto.
    destruct (ErWeak_bind_co b x (Co phi1) G); try fsetdec; auto.
    destruct (ErWeak_bind_co B x (Co phi1) G); try fsetdec; auto.
    ErWeak_sc.
  - (* E_CAppCong *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B g_Triv).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B g_Triv).
    ErWeak_sc.
  - (* E_CPiSnd *)
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B1 g_Triv).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B1 g_Triv).
    pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B2 g_Triv).
    pose proof (fv_co_co_tm_open_tm_wrt_co_upper B2 g_Triv).
    ErWeak_sc.
  - (* E_Cast *) ErWeak_sc.
  - (* E_EqConv *) ErWeak_sc.
  - (* E_IsoSnd *) ErWeak_sc.
  - (* E_Empty *)
    split; intros; inversion H.
  - (* E_ConsTm *)
    destruct H as [H1 H2]. destruct H0 as [? [? ?]].
    pose proof (ErWeak_dom_cons x (Tm A) G).
    split.
    + intros x0 A0 Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb].
      * inversion Hs; subst. split; fsetdec.
      * destruct (H1 _ _ Hb). split; fsetdec.
    + intros cc pp Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs |].
      destruct (H2 _ _ Hb). split; fsetdec.
  - (* E_ConsCo *)
    destruct H as [H1 H2]. destruct H0 as [? ?].
    pose proof (ErWeak_dom_cons c (Co phi) G).
    split.
    + intros x0 A0 Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb]; [inversion Hs |].
      destruct (H1 _ _ Hb). split; fsetdec.
    + intros cc pp Hb. apply ErWeak_binds_cons in Hb.
      destruct Hb as [[? Hs] | Hb].
      * inversion Hs; subst. split; fsetdec.
      * destruct (H2 _ _ Hb). split; fsetdec.
Qed.

Lemma Typing_scope : forall G a A, Typing G a A ->
  fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G.
Proof. intros. destruct ErWeak_scope_mut as [H1 _]. eauto. Qed.
Lemma PropWff_scope : forall G phi, PropWff G phi ->
  fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G.
Proof. intros. destruct ErWeak_scope_mut as [_ [H1 _]]. eauto. Qed.
Lemma Iso_scope : forall G D p1 p2, Iso G D p1 p2 ->
  fv_tm_tm_constraint p1 [<=] dom G /\ fv_co_co_constraint p1 [<=] dom G /\
  fv_tm_tm_constraint p2 [<=] dom G /\ fv_co_co_constraint p2 [<=] dom G.
Proof. intros. destruct ErWeak_scope_mut as [_ [_ [H1 _]]]. eauto. Qed.
Lemma DefEq_scope : forall G D a b A, DefEq G D a b A ->
  fv_tm_tm_tm a [<=] dom G /\ fv_co_co_tm a [<=] dom G /\ fv_tm_tm_tm b [<=] dom G /\ fv_co_co_tm b [<=] dom G /\
  fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G.
Proof. intros. destruct ErWeak_scope_mut as [_ [_ [_ [H1 _]]]]. eauto. Qed.
Lemma Ctx_scope : forall G, Ctx G ->
  (forall x A, binds x (Tm A) G -> fv_tm_tm_tm A [<=] dom G /\ fv_co_co_tm A [<=] dom G) /\
  (forall c phi, binds c (Co phi) G -> fv_tm_tm_constraint phi [<=] dom G /\ fv_co_co_constraint phi [<=] dom G).
Proof. intros. destruct ErWeak_scope_mut as [_ [_ [_ [_ H1]]]]. eauto. Qed.

(** weakening *)
Definition ErWeak_ext (G G' : context) : Prop := forall x s, binds x s G -> binds x s G'.

Lemma ErWeak_ext_cons : forall G G' x (s : sort), ErWeak_ext G G' -> ErWeak_ext (x ~ s ++ G) (x ~ s ++ G').
Proof.
  intros G G' x s H y t Hb.
  simpl_env in *. apply binds_cons_iff in Hb. apply binds_cons_iff.
  destruct Hb as [Hb | Hb]; [left; auto | right; apply H; auto].
Qed.

Lemma ErWeak_ext_dom : forall G G', ErWeak_ext G G' -> dom G [<=] dom G'.
Proof.
  intros G G' H x Hx.
  apply binds_In_inv in Hx as [s Hs].
  eapply binds_In. apply H. eauto.
Qed.

Lemma ErWeak_ext_weaken : forall F G E, ErWeak_ext (F ++ G) (F ++ E ++ G).
Proof. intros F G E x s Hb. apply binds_weaken. auto. Qed.

Definition ErWeak_WT (G : context) (a A : tm) : Prop := forall G', Ctx G' -> ErWeak_ext G G' -> Typing G' a A.
Definition ErWeak_WP (G : context) (phi : constraint) : Prop := forall G', Ctx G' -> ErWeak_ext G G' -> PropWff G' phi.
Definition ErWeak_WI (G : context) (D : available_props) (p1 p2 : constraint) : Prop :=
  forall G', Ctx G' -> ErWeak_ext G G' -> Iso G' D p1 p2.
Definition ErWeak_WD (G : context) (D : available_props) (a b A : tm) : Prop :=
  forall G', Ctx G' -> ErWeak_ext G G' -> DefEq G' D a b A.

Ltac wk_dom :=
  match goal with
  | |- DefEq ?G' (dom ?G') _ _ _ =>
    eapply DefEq_D_mono; [ solve [eauto] | apply ErWeak_ext_dom; assumption ]
  end.
Ltac wk_close := first [ solve [eauto] | wk_dom ].
Ltac wk_rule R := eapply R; wk_close.
Ltac wk_bindTm :=
  intros x Hx; multimatch goal with h : forall y, y `notin` _ -> _ |- _ => apply h end;
  [ fsetdec | apply Ctx_extend_Tm; [ eauto | fsetdec ] | apply ErWeak_ext_cons; assumption ].
Ltac wk_bindCo :=
  intros x Hx; multimatch goal with h : forall y, y `notin` _ -> _ |- _ => apply h end;
  [ fsetdec | apply Ctx_extend_Co; [ eauto | fsetdec ] | apply ErWeak_ext_cons; assumption ].
Ltac wk_rho H := intros x Hx; apply H; fsetdec.

Lemma ErWeak_weaken_mut :
  (forall G a A, Typing G a A -> ErWeak_WT G a A) /\
  (forall G phi, PropWff G phi -> ErWeak_WP G phi) /\
  (forall G D p1 p2, Iso G D p1 p2 -> ErWeak_WI G D p1 p2) /\
  (forall G D a b A, DefEq G D a b A -> ErWeak_WD G D a b A) /\
  (forall G, Ctx G -> True).
Proof.
  apply Typing_mutind; intros; try (intros G' HC Hext).
  - (* E_Star *) apply E_Star; auto.
  - (* E_Var *) eapply E_Var; [auto | apply Hext; auto].
  - (* E_Pi *)
    eapply E_Pi with (L := L \u dom G'); [wk_bindTm | eauto].
  - (* E_Abs *)
    eapply E_Abs with (L := L \u dom G'); [wk_bindTm | eauto | wk_rho r].
  - wk_rule E_App.
  - wk_rule E_IApp.
  - wk_rule E_Conv.
  - (* E_CPi *)
    eapply E_CPi with (L := L \u dom G'); [wk_bindCo | eauto].
  - (* E_CAbs *)
    eapply E_CAbs with (L := L \u dom G'); [wk_bindCo | eauto].
  - wk_rule E_CApp.
  - wk_rule E_Fam.
  - wk_rule E_Wff.
  - wk_rule E_PropCong.
  - wk_rule E_IsoConv.
  - wk_rule E_CPiFst.
  - (* E_Assn *) eapply E_Assn; [auto | apply Hext; eauto | auto].
  - wk_rule E_Refl.
  - wk_rule E_Sym.
  - wk_rule E_Trans.
  - wk_rule E_Beta.
  - (* E_PiCong *)
    eapply E_PiCong with (L := L \u dom G'); [eauto | wk_bindTm | eauto | eauto | eauto].
  - (* E_AbsCong *)
    eapply E_AbsCong with (L := L \u dom G'); [wk_bindTm | eauto | wk_rho r | wk_rho r0].
  - wk_rule E_AppCong.
  - wk_rule E_IAppCong.
  - wk_rule E_PiFst.
  - wk_rule E_PiSnd.
  - (* E_CPiCong *)
    eapply E_CPiCong with (L := L \u dom G'); [eauto | wk_bindCo | eauto | eauto | eauto].
  - (* E_CAbsCong *)
    eapply E_CAbsCong with (L := L \u dom G'); [wk_bindCo | eauto].
  - wk_rule E_CAppCong.
  - wk_rule E_CPiSnd.
  - wk_rule E_Cast.
  - wk_rule E_EqConv.
  - wk_rule E_IsoSnd.
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma Typing_weaken : forall F G E a A, Typing (F ++ G) a A -> Ctx (F ++ E ++ G) -> Typing (F ++ E ++ G) a A.
Proof.
  intros. destruct ErWeak_weaken_mut as [H1 _].
  eapply H1; [eauto | auto | apply ErWeak_ext_weaken].
Qed.
Lemma PropWff_weaken : forall F G E phi, PropWff (F ++ G) phi -> Ctx (F ++ E ++ G) -> PropWff (F ++ E ++ G) phi.
Proof.
  intros. destruct ErWeak_weaken_mut as [_ [H1 _]].
  eapply H1; [eauto | auto | apply ErWeak_ext_weaken].
Qed.
Lemma Iso_weaken : forall F G E D p1 p2, Iso (F ++ G) D p1 p2 -> Ctx (F ++ E ++ G) -> Iso (F ++ E ++ G) D p1 p2.
Proof.
  intros. destruct ErWeak_weaken_mut as [_ [_ [H1 _]]].
  eapply H1; [eauto | auto | apply ErWeak_ext_weaken].
Qed.
Lemma DefEq_weaken : forall F G E D a b A, DefEq (F ++ G) D a b A -> Ctx (F ++ E ++ G) -> DefEq (F ++ E ++ G) D a b A.
Proof.
  intros. destruct ErWeak_weaken_mut as [_ [_ [_ [H1 _]]]].
  eapply H1; [eauto | auto | apply ErWeak_ext_weaken].
Qed.
Lemma Typing_weaken_head : forall E G a A, Typing G a A -> Ctx (E ++ G) -> Typing (E ++ G) a A.
Proof. intros. apply (Typing_weaken nil G E); auto. Qed.
Lemma PropWff_weaken_head : forall E G phi, PropWff G phi -> Ctx (E ++ G) -> PropWff (E ++ G) phi.
Proof. intros. apply (PropWff_weaken nil G E); auto. Qed.
Lemma Iso_weaken_head : forall E G D p1 p2, Iso G D p1 p2 -> Ctx (E ++ G) -> Iso (E ++ G) D p1 p2.
Proof. intros. apply (Iso_weaken nil G E); auto. Qed.
Lemma DefEq_weaken_head : forall E G D a b A, DefEq G D a b A -> Ctx (E ++ G) -> DefEq (E ++ G) D a b A.
Proof. intros. apply (DefEq_weaken nil G E); auto. Qed.

Lemma Ctx_binds_Tm : forall G x A, Ctx G -> binds x (Tm A) G -> Typing G A a_Star.
Proof.
  intros G x A HC. revert x A.
  induction HC as [|G x0 A0 HC IH HT Hn|G c0 phi0 HC IH HP Hn]; intros x A Hb.
  - inversion Hb.
  - pose proof (E_ConsTm G x0 A0 HC HT Hn) as HC'.
    apply ErWeak_binds_cons in Hb as [[? Hs] | Hb].
    + inversion Hs; subst. eapply Typing_weaken_head; eauto.
    + eapply Typing_weaken_head; eauto.
  - pose proof (E_ConsCo G c0 phi0 HC HP Hn) as HC'.
    apply ErWeak_binds_cons in Hb as [[? Hs] | Hb].
    + inversion Hs.
    + eapply Typing_weaken_head; eauto.
Qed.
Lemma Ctx_binds_Co : forall G c phi, Ctx G -> binds c (Co phi) G -> PropWff G phi.
Proof.
  intros G c phi HC. revert c phi.
  induction HC as [|G x0 A0 HC IH HT Hn|G c0 phi0 HC IH HP Hn]; intros c phi Hb.
  - inversion Hb.
  - pose proof (E_ConsTm G x0 A0 HC HT Hn) as HC'.
    apply ErWeak_binds_cons in Hb as [[? Hs] | Hb].
    + inversion Hs.
    + eapply PropWff_weaken_head; eauto.
  - pose proof (E_ConsCo G c0 phi0 HC HP Hn) as HC'.
    apply ErWeak_binds_cons in Hb as [[? Hs] | Hb].
    + inversion Hs; subst. eapply PropWff_weaken_head; eauto.
    + eapply PropWff_weaken_head; eauto.
Qed.

(** symmetry of Iso *)
Lemma Iso_sym : forall G D p1 p2, Iso G D p1 p2 -> Iso G D p2 p1.
Proof.
  intros G D p1 p2 H. destruct H.
  - apply E_PropCong; apply E_Sym; auto.
  - apply E_IsoConv; auto. apply E_Sym; auto.
  - eapply E_CPiFst. apply E_Sym; eauto.
Qed.

(* ===== module ErSubstTm ===== *)

(** * Substitution for the erased system *)

(** ---- helpers ---- *)
Lemma ErSubstTm_var_neq : forall s x y, y <> x -> tm_subst_tm_tm s x (a_Var_f y) = a_Var_f y.
Proof. intros. simpl. destruct (x == y). congruence. reflexivity. Qed.
Lemma ErSubstTm_var_eq : forall s x, tm_subst_tm_tm s x (a_Var_f x) = s.
Proof. intros. simpl. destruct (x == x). reflexivity. congruence. Qed.

Lemma ErSubstTm_open_var : forall s x y b, lc_tm s -> y <> x ->
  tm_subst_tm_tm s x (open_tm_wrt_tm b (a_Var_f y)) = open_tm_wrt_tm (tm_subst_tm_tm s x b) (a_Var_f y).
Proof.
  intros s x y b Hs Hy.
  rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
  rewrite ErSubstTm_var_neq by auto. reflexivity.
Qed.

Lemma ErSubstTm_open_cvar : forall s x c b, lc_tm s ->
  tm_subst_tm_tm s x (open_tm_wrt_co b (g_Var_f c)) = open_tm_wrt_co (tm_subst_tm_tm s x b) (g_Var_f c).
Proof.
  intros s x c b Hs.
  rewrite tm_subst_tm_tm_open_tm_wrt_co by auto. reflexivity.
Qed.

Lemma ErSubstTm_RhoCheck : forall rho y t s x, RhoCheck rho y t -> y <> x -> y `notin` fv_tm_tm_tm s ->
  RhoCheck rho y (tm_subst_tm_tm s x t).
Proof.
  intros rho y t s x H Hyx Hys.
  inversion H; subst.
  - constructor; auto.
  - constructor.
    pose proof (fv_tm_tm_tm_tm_subst_tm_tm_tm_upper s x t).
    fsetdec.
Qed.


Lemma ErSubstTm_uniq : forall F x B G0, uniq (F ++ x ~ Tm B ++ G0) ->
  x `notin` dom F /\ x `notin` dom G0.
Proof.
  intros F x B G0 H.
  apply uniq_app_iff in H. destruct H as [H1 [H2 H3]].
  apply uniq_app_iff in H2. destruct H2 as [H4 [H5 H6]].
  unfold disjoint in H3, H6. simpl in *.
  apply uniq_cons_iff in H4. 
  split; fsetdec.
Qed.

Lemma ErSubstTm_var : forall F x B G0 s y A,
  uniq (F ++ x ~ Tm B ++ G0) -> binds y (Tm A) (F ++ x ~ Tm B ++ G0) -> Typing G0 s B ->
  Ctx (map (tm_subst_tm_sort s x) F ++ G0) ->
  Typing (map (tm_subst_tm_sort s x) F ++ G0) (tm_subst_tm_tm s x (a_Var_f y)) (tm_subst_tm_tm s x A).
Proof.
  intros F x B G0 s y A Hu Hb Hs HC.
  destruct (ErSubstTm_uniq _ _ _ _ Hu) as [HxF HxG].
  pose proof (Typing_Ctx _ _ _ Hs) as HG0.
  apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
  - assert (y <> x) as Hyx by (apply binds_In in Hb; intro; subst; contradiction).
    rewrite ErSubstTm_var_neq by auto.
    apply E_Var; [exact HC|].
    apply binds_app_l.
    exact (binds_map _ _ (tm_subst_tm_sort s x) _ _ _ Hb).
  - apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
    + apply binds_one_iff in Hb. destruct Hb as [Hy HA]. subst y.
      injection HA as HA. subst A.
      rewrite ErSubstTm_var_eq.
      assert (tm_subst_tm_tm s x B = B) as Heq.
      { apply tm_subst_tm_tm_fresh_eq.
        pose proof (Typing_scope _ _ _ Hs) as [_ [_ [Hsc _]]]. fsetdec. }
      rewrite Heq. apply Typing_weaken_head; auto.
    + assert (y <> x) as Hyx by (apply binds_In in Hb; intro; subst; contradiction).
      pose proof (proj1 (Ctx_scope _ HG0) _ _ Hb) as [Hsc _].
      assert (tm_subst_tm_tm s x A = A) as Heq.
      { apply tm_subst_tm_tm_fresh_eq. fsetdec. }
      rewrite Heq. rewrite ErSubstTm_var_neq by auto.
      apply E_Var; [exact HC|].
      apply binds_app_r. exact Hb.
Qed.

Ltac ErSubstTm_ih H F' := match goal with Hs0 : Typing _ _ _ |- _ => exact (H F' _ _ _ _ eq_refl Hs0) end.

Lemma ErSubstTm_mut :
  (forall G b B, Typing G b B -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> Typing G0 a A ->
     Typing (map (tm_subst_tm_sort a x) F ++ G0) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B)) /\
  (forall G phi, PropWff G phi -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> Typing G0 a A ->
     PropWff (map (tm_subst_tm_sort a x) F ++ G0) (tm_subst_tm_constraint a x phi)) /\
  (forall G D p1 p2, Iso G D p1 p2 -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> Typing G0 a A ->
     Iso (map (tm_subst_tm_sort a x) F ++ G0) D (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2)) /\
  (forall G D b1 b2 B, DefEq G D b1 b2 B -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> Typing G0 a A ->
     DefEq (map (tm_subst_tm_sort a x) F ++ G0) D (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2) (tm_subst_tm_tm a x B)) /\
  (forall G, Ctx G -> forall F x A G0 a, G = F ++ x ~ Tm A ++ G0 -> Typing G0 a A ->
     Ctx (map (tm_subst_tm_sort a x) F ++ G0)).
Proof.
  apply Typing_mutind.
  (* E_Star *)
  - intros G HC IHC F X Bx G0 s HG Hs; subst.
    apply E_Star. ErSubstTm_ih IHC F.
  (* E_Var *)
  - intros G x A HC IHC Hb F X Bx G0 s HG Hs; subst.
    eapply ErSubstTm_var; [apply Ctx_uniq; exact HC | exact Hb | exact Hs | ErSubstTm_ih IHC F].
  (* E_Pi *)
  - intros L G rho A B H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_Pi with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Tm A ++ F) X Bx G0 s eq_refl Hs) as H1.
      rewrite ErSubstTm_open_var in H1 by (auto; fsetdec).
      exact H1.
    + ErSubstTm_ih IH0 F.
  (* E_Abs *)
  - intros L G rho a A B H IH H0 IH0 H1 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_Abs with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Tm A ++ F) X Bx G0 s eq_refl Hs) as H2.
      rewrite ErSubstTm_open_var in H2 by (auto; fsetdec).
      rewrite ErSubstTm_open_var in H2 by (auto; fsetdec).
      exact H2.
    + ErSubstTm_ih IH0 F.
    + intros y Hy.
      rewrite <- ErSubstTm_open_var by (auto; fsetdec).
      apply ErSubstTm_RhoCheck; [apply H1; fsetdec | fsetdec | fsetdec].
  (* E_App *)
  - intros G b B a A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply E_App.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_IApp *)
  - intros G b B a A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply E_IApp.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_Conv *)
  - intros G a B A H IH H0 IH0 H1 IH1 F X Bx G0 s HG Hs; subst.
    eapply E_Conv.
    + ErSubstTm_ih IH F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH0 F.
    + ErSubstTm_ih IH1 F.
  (* E_CPi *)
  - intros L G phi B H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_CPi with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Co phi ++ F) X Bx G0 s eq_refl Hs) as H1.
      rewrite ErSubstTm_open_cvar in H1 by auto.
      exact H1.
    + ErSubstTm_ih IH0 F.
  (* E_CAbs *)
  - intros L G a phi B H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_CAbs with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Co phi ++ F) X Bx G0 s eq_refl Hs) as H1.
      rewrite ErSubstTm_open_cvar in H1 by auto.
      rewrite ErSubstTm_open_cvar in H1 by auto.
      exact H1.
    + ErSubstTm_ih IH0 F.
  (* E_CApp *)
  - intros G a1 B1 a b A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_co by auto.
    eapply (E_CApp _ _ _ (tm_subst_tm_tm s X a) (tm_subst_tm_tm s X b) (tm_subst_tm_tm s X A)).
    + ErSubstTm_ih IH F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH0 F.
  (* E_Fam *)
  - intros G F0 A a HC IHC Hb H IH F X Bx G0 s HG Hs; subst.
    destruct (toplevel_closed _ _ _ Hb) as [_ [_ [_ HA]]].
    rewrite (tm_subst_tm_tm_fresh_eq s X A) by auto.
    eapply E_Fam; [ErSubstTm_ih IHC F | exact Hb | exact H].
  (* E_Wff *)
  - intros G a b A H IH H0 IH0 H1 IH1 F X Bx G0 s HG Hs; subst.
    simpl tm_subst_tm_constraint.
    apply E_Wff.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
    + ErSubstTm_ih IH1 F.
  (* E_PropCong *)
  - intros G D A1 B1 A A2 B2 H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    simpl tm_subst_tm_constraint.
    apply E_PropCong.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_IsoConv *)
  - intros G D A1 A2 A B H IH H0 IH0 H1 IH1 F X Bx G0 s HG Hs; subst.
    simpl tm_subst_tm_constraint.
    eapply E_IsoConv.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
    + ErSubstTm_ih IH1 F.
  (* E_CPiFst *)
  - intros G D phi1 phi2 B1 B2 H IH F X Bx G0 s HG Hs; subst.
    eapply E_CPiFst.
    ErSubstTm_ih IH F.
  (* E_Assn *)
  - intros G D a b A c HC IHC Hb Hin F X Bx G0 s HG Hs; subst.
    destruct (ErSubstTm_uniq _ _ _ _ (Ctx_uniq _ HC)) as [HxF HxG].
    pose proof (Typing_Ctx _ _ _ Hs) as HG0.
    apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
    + eapply E_Assn with (c := c); [ErSubstTm_ih IHC F | | exact Hin].
      apply binds_app_l.
      exact (binds_map _ _ (tm_subst_tm_sort s X) _ _ _ Hb).
    + apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
      * apply binds_one_iff in Hb. destruct Hb as [_ Hb]. discriminate.
      * pose proof (proj2 (Ctx_scope _ HG0) _ _ Hb) as [Hsc _].
        simpl in Hsc.
        rewrite !tm_subst_tm_tm_fresh_eq by fsetdec.
        eapply E_Assn with (c := c); [ErSubstTm_ih IHC F | | exact Hin].
        apply binds_app_r. exact Hb.
  (* E_Refl *)
  - intros G D a A H IH F X Bx G0 s HG Hs; subst.
    apply E_Refl. ErSubstTm_ih IH F.
  (* E_Sym *)
  - intros G D a b A H IH F X Bx G0 s HG Hs; subst.
    apply E_Sym. ErSubstTm_ih IH F.
  (* E_Trans *)
  - intros G D a b A a1 H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    eapply E_Trans.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_Beta *)
  - intros G D a1 a2 B H IH H0 IH0 H1 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    eapply E_Beta.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
    + apply Beta_tm_subst; auto.
  (* E_PiCong *)
  - intros L G D rho A1 B1 A2 B2 H IH H0 IH0 H1 IH1 H2 IH2 H3 IH3 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_PiCong with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + ErSubstTm_ih IH F.
    + intros y Hy.
      pose proof (IH0 y ltac:(fsetdec) (y ~ Tm A1 ++ F) X Bx G0 s eq_refl Hs) as H4.
      rewrite ErSubstTm_open_var in H4 by (auto; fsetdec).
      rewrite ErSubstTm_open_var in H4 by (auto; fsetdec).
      exact H4.
    + ErSubstTm_ih IH1 F.
    + ErSubstTm_ih IH2 F.
    + ErSubstTm_ih IH3 F.
  (* E_AbsCong *)
  - intros L G D rho b1 b2 A1 B H IH H0 IH0 H1 H2 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_AbsCong with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Tm A1 ++ F) X Bx G0 s eq_refl Hs) as H4.
      rewrite ErSubstTm_open_var in H4 by (auto; fsetdec).
      rewrite ErSubstTm_open_var in H4 by (auto; fsetdec).
      rewrite ErSubstTm_open_var in H4 by (auto; fsetdec).
      exact H4.
    + ErSubstTm_ih IH0 F.
    + intros y Hy.
      rewrite <- ErSubstTm_open_var by (auto; fsetdec).
      apply ErSubstTm_RhoCheck; [apply H1; fsetdec | fsetdec | fsetdec].
    + intros y Hy.
      rewrite <- ErSubstTm_open_var by (auto; fsetdec).
      apply ErSubstTm_RhoCheck; [apply H2; fsetdec | fsetdec | fsetdec].
  (* E_AppCong *)
  - intros G D a1 a2 b1 b2 B A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply E_AppCong.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_IAppCong *)
  - intros G D a1 b1 B a A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply E_IAppCong.
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_PiFst *)
  - intros G D A1 A2 rho B1 B2 H IH F X Bx G0 s HG Hs; subst.
    eapply E_PiFst with (rho := rho) (B1 := tm_subst_tm_tm s X B1) (B2 := tm_subst_tm_tm s X B2).
    ErSubstTm_ih IH F.
  (* E_PiSnd *)
  - intros G D B1 a1 B2 a2 rho A1 A2 H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    rewrite !tm_subst_tm_tm_open_tm_wrt_tm by auto.
    eapply E_PiSnd with (rho := rho) (A1 := tm_subst_tm_tm s X A1) (A2 := tm_subst_tm_tm s X A2).
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_CPiCong *)
  - intros L G D phi1 A phi2 B H IH H0 IH0 H1 IH1 H2 IH2 H3 IH3 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_CPiCong with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + ErSubstTm_ih IH F.
    + intros y Hy.
      pose proof (IH0 y ltac:(fsetdec) (y ~ Co phi1 ++ F) X Bx G0 s eq_refl Hs) as H4.
      rewrite ErSubstTm_open_cvar in H4 by auto.
      rewrite ErSubstTm_open_cvar in H4 by auto.
      exact H4.
    + ErSubstTm_ih IH1 F.
    + ErSubstTm_ih IH2 F.
    + ErSubstTm_ih IH3 F.
  (* E_CAbsCong *)
  - intros L G D a b phi1 B H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    apply E_CAbsCong with (L := L \u {{X}} \u fv_tm_tm_tm s).
    + intros y Hy.
      pose proof (IH y ltac:(fsetdec) (y ~ Co phi1 ++ F) X Bx G0 s eq_refl Hs) as H4.
      rewrite ErSubstTm_open_cvar in H4 by auto.
      rewrite ErSubstTm_open_cvar in H4 by auto.
      rewrite ErSubstTm_open_cvar in H4 by auto.
      exact H4.
    + ErSubstTm_ih IH0 F.
  (* E_CAppCong *)
  - intros G D a1 b1 B a b A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    simpl tm_subst_tm_tm.
    rewrite tm_subst_tm_tm_open_tm_wrt_co by auto.
    eapply (E_CAppCong _ _ _ _ _ (tm_subst_tm_tm s X a) (tm_subst_tm_tm s X b) (tm_subst_tm_tm s X A)).
    + ErSubstTm_ih IH F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH0 F.
  (* E_CPiSnd *)
  - intros G D B1 B2 a1 a2 A a1' a2' A' H IH H0 IH0 H1 IH1 F X Bx G0 s HG Hs; subst.
    pose proof (proj1 (Typing_lc _ _ _ Hs)) as Hlc.
    rewrite !tm_subst_tm_tm_open_tm_wrt_co by auto.
    eapply (E_CPiSnd _ _ _ _ (tm_subst_tm_tm s X a1) (tm_subst_tm_tm s X a2) (tm_subst_tm_tm s X A)
              (tm_subst_tm_tm s X a1') (tm_subst_tm_tm s X a2') (tm_subst_tm_tm s X A')).
    + ErSubstTm_ih IH F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH0 F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH1 F.
  (* E_Cast *)
  - intros G D a' b' A' a b A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    eapply (E_Cast _ _ _ _ _ (tm_subst_tm_tm s X a) (tm_subst_tm_tm s X b) (tm_subst_tm_tm s X A)).
    + ErSubstTm_ih IH F.
    + ErSubstTm_ih IH0 F.
  (* E_EqConv *)
  - intros G D a b B A H IH H0 IH0 F X Bx G0 s HG Hs; subst.
    eapply E_EqConv.
    + ErSubstTm_ih IH F.
    + eapply DefEq_D_dom. ErSubstTm_ih IH0 F.
  (* E_IsoSnd *)
  - intros G D A A' a b a' b' H IH F X Bx G0 s HG Hs; subst.
    eapply (E_IsoSnd _ _ _ _ (tm_subst_tm_tm s X a) (tm_subst_tm_tm s X b) (tm_subst_tm_tm s X a') (tm_subst_tm_tm s X b')).
    ErSubstTm_ih IH F.
  (* E_Empty *)
  - intros F X Bx G0 s HG Hs.
    destruct F; discriminate.
  (* E_ConsTm *)
  - intros G x A HC IHC H IH Hn F X Bx G0 s HG Hs.
    destruct F as [|[y sy] F1]; simpl in HG; inversion HG; subst.
    + exact HC.
    + simpl. apply E_ConsTm.
      * ErSubstTm_ih IHC F1.
      * ErSubstTm_ih IH F1.
      * rewrite dom_app, dom_map in *. simpl in Hn. fsetdec.
  (* E_ConsCo *)
  - intros G c phi HC IHC H IH Hn F X Bx G0 s HG Hs.
    destruct F as [|[y sy] F1]; simpl in HG; inversion HG; subst.
    simpl. apply E_ConsCo.
    + ErSubstTm_ih IHC F1.
    + ErSubstTm_ih IH F1.
    + rewrite dom_app, dom_map in *. simpl in Hn. fsetdec.
Qed.

Lemma Typing_tm_subst : forall F x A G a b B,
  Typing (F ++ x ~ Tm A ++ G) b B -> Typing G a A ->
  Typing (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_tm a x b) (tm_subst_tm_tm a x B).
Proof.
  intros. destruct ErSubstTm_mut as [HH _]. eapply HH; eauto.
Qed.
Lemma PropWff_tm_subst : forall F x A G a phi,
  PropWff (F ++ x ~ Tm A ++ G) phi -> Typing G a A ->
  PropWff (map (tm_subst_tm_sort a x) F ++ G) (tm_subst_tm_constraint a x phi).
Proof.
  intros. destruct ErSubstTm_mut as [_ [HH _]]. eapply HH; eauto.
Qed.
Lemma Iso_tm_subst : forall F x A G a D p1 p2,
  Iso (F ++ x ~ Tm A ++ G) D p1 p2 -> Typing G a A ->
  Iso (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_constraint a x p1) (tm_subst_tm_constraint a x p2).
Proof.
  intros. destruct ErSubstTm_mut as [_ [_ [HH _]]]. eapply HH; eauto.
Qed.
Lemma DefEq_tm_subst : forall F x A G a D b1 b2 B,
  DefEq (F ++ x ~ Tm A ++ G) D b1 b2 B -> Typing G a A ->
  DefEq (map (tm_subst_tm_sort a x) F ++ G) D (tm_subst_tm_tm a x b1) (tm_subst_tm_tm a x b2) (tm_subst_tm_tm a x B).
Proof.
  intros. destruct ErSubstTm_mut as [_ [_ [_ [HH _]]]]. eapply HH; eauto.
Qed.
Lemma Ctx_tm_subst : forall F x A G a,
  Ctx (F ++ x ~ Tm A ++ G) -> Typing G a A -> Ctx (map (tm_subst_tm_sort a x) F ++ G).
Proof.
  intros. destruct ErSubstTm_mut as [_ [_ [_ [_ HH]]]]. eapply HH; eauto.
Qed.

(* ===== module ErSubstCo ===== *)

(** helpers for substitution of the trivial coercion *)
Lemma ErSubstCo_open_tm_tm : forall c B a, co_subst_co_tm g_Triv c (open_tm_wrt_tm B a) =
  open_tm_wrt_tm (co_subst_co_tm g_Triv c B) (co_subst_co_tm g_Triv c a).
Proof. intros. apply co_subst_co_tm_open_tm_wrt_tm. constructor. Qed.

Lemma ErSubstCo_open_tm_var : forall c B x, co_subst_co_tm g_Triv c (open_tm_wrt_tm B (a_Var_f x)) =
  open_tm_wrt_tm (co_subst_co_tm g_Triv c B) (a_Var_f x).
Proof. intros. rewrite ErSubstCo_open_tm_tm. reflexivity. Qed.

Lemma ErSubstCo_open_tm_co : forall c B h, co_subst_co_tm g_Triv c (open_tm_wrt_co B h) =
  open_tm_wrt_co (co_subst_co_tm g_Triv c B) (co_subst_co_co g_Triv c h).
Proof. intros. apply co_subst_co_tm_open_tm_wrt_co. constructor. Qed.

Lemma ErSubstCo_open_tm_triv : forall c B, co_subst_co_tm g_Triv c (open_tm_wrt_co B g_Triv) =
  open_tm_wrt_co (co_subst_co_tm g_Triv c B) g_Triv.
Proof. intros. rewrite ErSubstCo_open_tm_co. reflexivity. Qed.

Lemma ErSubstCo_open_tm_covar : forall c B x, x <> c -> co_subst_co_tm g_Triv c (open_tm_wrt_co B (g_Var_f x)) =
  open_tm_wrt_co (co_subst_co_tm g_Triv c B) (g_Var_f x).
Proof. intros. rewrite ErSubstCo_open_tm_co. simpl. destruct (c == x); [congruence | reflexivity]. Qed.

Lemma ErSubstCo_Value_mut :
  (forall a, Value a -> forall c, Value (co_subst_co_tm g_Triv c a)) /\
  (forall a, CoercedValue a -> forall c, CoercedValue (co_subst_co_tm g_Triv c a)).
Proof.
  apply (Infra2_Value_mutind (fun a _ => forall c, Value (co_subst_co_tm g_Triv c a))
                             (fun a _ => forall c, CoercedValue (co_subst_co_tm g_Triv c a))).
  - intros c. simpl. constructor.
  - intros rho A B hA hPi c. simpl. constructor.
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hA).
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros phi B hA hPi c. simpl. constructor.
    + exact (lc_constraint_subst_co_constraint g_Triv c _ lc_g_Triv hA).
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros A a hA hPi c. simpl. constructor.
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hA).
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros a hPi c. simpl. constructor.
    exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros L a H IH c. simpl. apply Value_UAbsIrrel with (L := L).
    intros x Hx. rewrite <- ErSubstCo_open_tm_var. apply IH. assumption.
  - intros L A a hA H IH c. simpl. apply Value_AbsIrrel with (L := L).
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hA).
    + intros x Hx. rewrite <- ErSubstCo_open_tm_var. apply IH. assumption.
  - intros phi a hA hPi c. simpl. constructor.
    + exact (lc_constraint_subst_co_constraint g_Triv c _ lc_g_Triv hA).
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros a hPi c. simpl. constructor.
    exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv hPi).
  - intros a v IH c. simpl. constructor. apply IH.
  - intros a g hg v IH c. simpl. apply CC.
    + exact (lc_co_subst_co_co g_Triv c _ lc_g_Triv hg).
    + apply IH.
Qed.

Lemma ErSubstCo_Beta : forall a b, Beta a b -> forall c, Beta (co_subst_co_tm g_Triv c a) (co_subst_co_tm g_Triv c b).
Proof.
  intros a b H c. destruct H.
  - simpl. rewrite ErSubstCo_open_tm_tm. apply Beta_AppAbs.
    + exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv H).
    + exact (proj1 ErSubstCo_Value_mut _ H0 c).
  - simpl. rewrite ErSubstCo_open_tm_triv. apply Beta_CAppCAbs.
    exact (lc_tm_subst_co_tm g_Triv c _ lc_g_Triv H).
  - pose proof (binds_toplevel _ _ _ H) as [_ [Ha _]]. subst a.
    replace (co_subst_co_tm g_Triv c (erase_tm FixDef)) with (erase_tm FixDef) by reflexivity.
    simpl. eapply Beta_Axiom. eassumption.
Qed.

Lemma ErSubstCo_RhoCheck : forall rho x t c, RhoCheck rho x t -> RhoCheck rho x (co_subst_co_tm g_Triv c t).
Proof.
  intros rho x t c H. destruct H as [x0 t0 _ | x0 t0 Hx].
  - constructor. auto.
  - constructor. pose proof (fv_tm_tm_tm_co_subst_co_co_tm_upper g_Triv c t0) as H1. simpl in H1. fsetdec.
Qed.

Lemma ErSubstCo_sort_fresh : forall G c s, Ctx G -> c `notin` dom G -> forall y, binds y s G ->
  co_subst_co_sort g_Triv c s = s.
Proof.
  intros G c s HC Hc y Hb.
  destruct (Ctx_scope _ HC) as [H1 H2].
  destruct s as [A | phi]; simpl.
  - destruct (H1 _ _ Hb) as [_ H]. rewrite co_subst_co_tm_fresh_eq; [reflexivity | fsetdec].
  - destruct (H2 _ _ Hb) as [_ H]. rewrite co_subst_co_constraint_fresh_eq; [reflexivity | fsetdec].
Qed.

Lemma ErSubstCo_binds_eq : forall F c a b A G y s,
  uniq (F ++ c ~ Co (Eq a b A) ++ G) -> binds y s (F ++ c ~ Co (Eq a b A) ++ G) -> y = c ->
  s = Co (Eq a b A).
Proof.
  intros F c a b A G y s Hu Hb ->.
  pose proof (fresh_mid_tail _ _ _ _ _ Hu) as H1. pose proof (fresh_mid_head _ _ _ _ _ Hu) as H2.
  apply binds_app_iff in Hb. destruct Hb as [Hb | Hb].
  - apply binds_In in Hb. fsetdec.
  - apply binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + apply binds_one_iff in Hb. destruct Hb as [_ ->]. reflexivity.
    + apply binds_In in Hb. fsetdec.
Qed.

Lemma ErSubstCo_binds_ne : forall F c a b A G y s,
  Ctx G -> uniq (F ++ c ~ Co (Eq a b A) ++ G) -> binds y s (F ++ c ~ Co (Eq a b A) ++ G) -> y <> c ->
  binds y (co_subst_co_sort g_Triv c s) (map (co_subst_co_sort g_Triv c) F ++ G).
Proof.
  intros F c a b A G y s HC Hu Hb Hne.
  pose proof (fresh_mid_tail _ _ _ _ _ Hu) as H1.
  apply binds_app_iff in Hb. destruct Hb as [Hb | Hb].
  - apply binds_app_l. apply binds_map. assumption.
  - apply binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + apply binds_one_iff in Hb. destruct Hb as [Hb _]. congruence.
    + erewrite ErSubstCo_sort_fresh by eassumption. apply binds_app_r. assumption.
Qed.

Lemma ErSubstCo_dom1 : forall F c (phi:sort) G, 
  remove c (dom (F ++ c ~ phi ++ G)) [<=] dom (map (co_subst_co_sort g_Triv c) F ++ G).
Proof.
  intros. pose proof (dom_map _ _ (co_subst_co_sort g_Triv c) F) as Hm. repeat rewrite dom_app. simpl. fsetdec.
Qed.
Lemma ErSubstCo_dom2 : forall F c G, 
  dom G [<=] dom (map (co_subst_co_sort g_Triv c) F ++ G).
Proof.
  intros. rewrite dom_app. fsetdec.
Qed.

Ltac ersc_ih IH :=
  eapply IH; try reflexivity; try assumption; try apply ErSubstCo_dom1; try apply ErSubstCo_dom2.

Lemma ErSubstCo_mut :
  (forall G0 t T, Typing G0 t T -> forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 ->
     Typing (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_tm g_Triv c t) (co_subst_co_tm g_Triv c T)) /\
  (forall G0 phi, PropWff G0 phi -> forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 ->
     PropWff (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_constraint g_Triv c phi)) /\
  (forall G0 D p1 p2, Iso G0 D p1 p2 -> forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> forall D'', remove c D [<=] D'' -> dom G [<=] D'' ->
     Iso (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_constraint g_Triv c p1) (co_subst_co_constraint g_Triv c p2)) /\
  (forall G0 D x y T, DefEq G0 D x y T -> forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> forall D'', remove c D [<=] D'' -> dom G [<=] D'' ->
     DefEq (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_tm g_Triv c x) (co_subst_co_tm g_Triv c y) (co_subst_co_tm g_Triv c T)) /\
  (forall G0, Ctx G0 -> forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> Ctx (map (co_subst_co_sort g_Triv c) F ++ G)).
Proof.
  apply (Typing_mutind
    (fun G0 t T _ => forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 ->
     Typing (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_tm g_Triv c t) (co_subst_co_tm g_Triv c T))
    (fun G0 phi _ => forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 ->
     PropWff (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_constraint g_Triv c phi))
    (fun G0 D p1 p2 _ => forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> forall D'', remove c D [<=] D'' -> dom G [<=] D'' ->
     Iso (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_constraint g_Triv c p1) (co_subst_co_constraint g_Triv c p2))
    (fun G0 D x y T _ => forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> forall D'', remove c D [<=] D'' -> dom G [<=] D'' ->
     DefEq (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_tm g_Triv c x) (co_subst_co_tm g_Triv c y) (co_subst_co_tm g_Triv c T))
    (fun G0 _ => forall F c a0 b0 A0 G, G0 = F ++ c ~ Co (Eq a0 b0 A0) ++ G ->
     DefEq G (dom G) a0 b0 A0 -> Ctx (map (co_subst_co_sort g_Triv c) F ++ G))).
  (* ---------- Typing ---------- *)
  - (* E_Star *)
    intros G0 HC IHC F c a0 b0 A0 G e hd. subst. apply E_Star. ersc_ih IHC.
  - (* E_Var *)
    intros G0 x A HC IHC Hb F c a0 b0 A0 G e hd. subst.
    pose proof (Ctx_uniq _ HC) as Hu. pose proof (DefEq_Ctx _ _ _ _ _ hd) as HCG.
    destruct (x == c) as [-> | Hne].
    + pose proof (ErSubstCo_binds_eq _ _ _ _ _ _ _ _ Hu Hb eq_refl) as E. discriminate E.
    + pose proof (ErSubstCo_binds_ne _ _ _ _ _ _ _ _ HCG Hu Hb Hne) as Hb'.
      apply E_Var; [ersc_ih IHC | exact Hb'].
  - (* E_Pi *)
    intros L G0 rho A B HB IHB HA IHA F c a0 b0 A0 G e hd. subst.
    apply E_Pi with (L := L).
    + intros x Hx.
      pose proof (IHB x Hx (x ~ Tm A ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd) as H.
      rewrite ErSubstCo_open_tm_var in H. exact H.
    + ersc_ih IHA.
  - (* E_Abs *)
    intros L G0 rho a A B H1 IH1 H2 IH2 H3 F c a0 b0 A0 G e hd. subst.
    apply E_Abs with (L := L).
    + intros x Hx.
      pose proof (IH1 x Hx (x ~ Tm A ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd) as H.
      rewrite ErSubstCo_open_tm_var in H. rewrite ErSubstCo_open_tm_var in H. exact H.
    + ersc_ih IH2.
    + intros x Hx. rewrite <- ErSubstCo_open_tm_var. apply ErSubstCo_RhoCheck. apply H3. assumption.
  - (* E_App *)
    intros G0 b a B A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd. subst.
    rewrite ErSubstCo_open_tm_tm. eapply E_App; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_IApp *)
    intros G0 b B a A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd. subst.
    rewrite ErSubstCo_open_tm_tm. eapply E_IApp; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_Conv *)
    intros G0 a B A H1 IH1 H2 IH2 H3 IH3 F c a0 b0 A0 G e hd. subst.
    eapply E_Conv; [ersc_ih IH1 | ersc_ih IH2 | ersc_ih IH3].
  - (* E_CPi *)
    intros L G0 phi B H1 IH1 H2 IH2 F c a0 b0 A0 G e hd. subst.
    apply E_CPi with (L := L \u {{c}}).
    + intros cc Hc.
      pose proof (IH1 cc ltac:(fsetdec) (cc ~ Co phi ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd) as H.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec. exact H.
    + ersc_ih IH2.
  - (* E_CAbs *)
    intros L G0 a phi B H1 IH1 H2 IH2 F c a0 b0 A0 G e hd. subst.
    apply E_CAbs with (L := L \u {{c}}).
    + intros cc Hc.
      pose proof (IH1 cc ltac:(fsetdec) (cc ~ Co phi ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd) as H.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec. exact H.
    + ersc_ih IH2.
  - (* E_CApp *)
    intros G0 a1 B1 a b A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd. subst.
    rewrite ErSubstCo_open_tm_triv. eapply E_CApp; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_Fam *)
    intros G0 F' A a HC IHC Hb HT IHT F c a0 b0 A0 G e hd. subst.
    pose proof (proj1 (proj2 (Typing_scope _ _ _ HT))) as Hs. simpl in Hs.
    rewrite (co_subst_co_tm_fresh_eq g_Triv c A) by fsetdec.
    eapply E_Fam; [ersc_ih IHC | exact Hb | exact HT].
  (* ---------- PropWff ---------- *)
  - intros G0 a b A H1 IH1 H2 IH2 H3 IH3 F c a0 b0 A0 G e hd. subst.
    eapply E_Wff; [ersc_ih IH1 | ersc_ih IH2 | ersc_ih IH3].
  (* ---------- Iso ---------- *)
  - intros G0 D A1 B1 A A2 B2 H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_PropCong; [ersc_ih IH1 | ersc_ih IH2].
  - intros G0 D A1 A2 A B H1 IH1 H2 IH2 H3 IH3 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_IsoConv; [ersc_ih IH1 | ersc_ih IH2 | ersc_ih IH3].
  - intros G0 D phi1 phi2 B1 B2 H1 IH1 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_CPiFst with (B1 := co_subst_co_tm g_Triv c B1) (B2 := co_subst_co_tm g_Triv c B2).
    ersc_ih IH1.
  (* ---------- DefEq ---------- *)
  - (* E_Assn *)
    intros G0 D a b A c' HC IHC Hb Hin F c a0 b0 A0 G e hd D'' h1 h2. subst.
    pose proof (Ctx_uniq _ HC) as Hu. pose proof (DefEq_Ctx _ _ _ _ _ hd) as HCG.
    destruct (c' == c) as [-> | Hne].
    + pose proof (ErSubstCo_binds_eq _ _ _ _ _ _ _ _ Hu Hb eq_refl) as E.
      injection E as <- <- <-.
      pose proof (fresh_mid_tail _ _ _ _ _ Hu) as Hf.
      pose proof (DefEq_scope _ _ _ _ _ hd) as Hs.
      destruct Hs as [_ [Hs1 [_ [Hs2 [_ Hs3]]]]].
      rewrite co_subst_co_tm_fresh_eq by fsetdec.
      rewrite co_subst_co_tm_fresh_eq by fsetdec.
      rewrite co_subst_co_tm_fresh_eq by fsetdec.
      eapply DefEq_D_mono; [ | exact h2].
      apply DefEq_weaken_head; [exact hd | ersc_ih IHC].
    + pose proof (ErSubstCo_binds_ne _ _ _ _ _ _ _ _ HCG Hu Hb Hne) as Hb'.
      eapply E_Assn; [ersc_ih IHC | exact Hb' | fsetdec].
  - intros G0 D a A H1 IH1 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_Refl; ersc_ih IH1.
  - intros G0 D a b A H1 IH1 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_Sym; ersc_ih IH1.
  - intros G0 D a b A a1 H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_Trans; [ersc_ih IH1 | ersc_ih IH2].
  - intros G0 D a1 a2 B H1 IH1 H2 IH2 H3 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_Beta; [ersc_ih IH1 | ersc_ih IH2 | apply ErSubstCo_Beta; assumption].
  - (* E_PiCong *)
    intros L G0 D rho A1 B1 A2 B2 H1 IH1 H2 IH2 H3 IH3 H4 IH4 H5 IH5 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    apply E_PiCong with (L := L).
    + ersc_ih IH1.
    + intros x Hx.
      pose proof (IH2 x Hx (x ~ Tm A1 ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd D'' h1 h2) as H.
      rewrite ErSubstCo_open_tm_var in H. rewrite ErSubstCo_open_tm_var in H. exact H.
    + ersc_ih IH3.
    + ersc_ih IH4.
    + ersc_ih IH5.
  - (* E_AbsCong *)
    intros L G0 D rho b1 b2 A1 B H1 IH1 H2 IH2 H3 H4 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    apply E_AbsCong with (L := L).
    + intros x Hx.
      pose proof (IH1 x Hx (x ~ Tm A1 ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd D'' h1 h2) as H.
      rewrite ErSubstCo_open_tm_var in H. rewrite ErSubstCo_open_tm_var in H.
      rewrite ErSubstCo_open_tm_var in H. exact H.
    + ersc_ih IH2.
    + intros x Hx. rewrite <- ErSubstCo_open_tm_var. apply ErSubstCo_RhoCheck. apply H3. assumption.
    + intros x Hx. rewrite <- ErSubstCo_open_tm_var. apply ErSubstCo_RhoCheck. apply H4. assumption.
  - (* E_AppCong *)
    intros G0 D a1 a2 b1 b2 B A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    rewrite ErSubstCo_open_tm_tm. eapply E_AppCong; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_IAppCong *)
    intros G0 D a1 b1 B a A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    rewrite ErSubstCo_open_tm_tm. eapply E_IAppCong; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_PiFst *)
    intros G0 D A1 A2 rho B1 B2 H1 IH1 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_PiFst with (rho := rho) (B1 := co_subst_co_tm g_Triv c B1) (B2 := co_subst_co_tm g_Triv c B2).
    ersc_ih IH1.
  - (* E_PiSnd *)
    intros G0 D B1 a1 B2 a2 rho A1 A2 H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    rewrite ErSubstCo_open_tm_tm. rewrite ErSubstCo_open_tm_tm.
    eapply E_PiSnd with (rho := rho) (A1 := co_subst_co_tm g_Triv c A1) (A2 := co_subst_co_tm g_Triv c A2);
      [ersc_ih IH1 | ersc_ih IH2].
  - (* E_CPiCong *)
    intros L G0 D phi1 A phi2 B H1 IH1 H2 IH2 H3 IH3 H4 IH4 H5 IH5 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    apply E_CPiCong with (L := L \u {{c}}).
    + ersc_ih IH1.
    + intros cc Hc.
      pose proof (IH2 cc ltac:(fsetdec) (cc ~ Co phi1 ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd D'' h1 h2) as H.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec. exact H.
    + ersc_ih IH3.
    + ersc_ih IH4.
    + ersc_ih IH5.
  - (* E_CAbsCong *)
    intros L G0 D a b phi1 B H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    apply E_CAbsCong with (L := L \u {{c}}).
    + intros cc Hc.
      pose proof (IH1 cc ltac:(fsetdec) (cc ~ Co phi1 ++ F) c a0 b0 A0 G (eq_sym (app_assoc _ _ _ _)) hd D'' h1 h2) as H.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec.
      rewrite ErSubstCo_open_tm_covar in H by fsetdec. exact H.
    + ersc_ih IH2.
  - (* E_CAppCong *)
    intros G0 D a1 b1 B a b A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    rewrite ErSubstCo_open_tm_triv. eapply E_CAppCong; [ersc_ih IH1 | ersc_ih IH2].
  - (* E_CPiSnd *)
    intros G0 D B1 B2 a1 a2 A a1' a2' A' H1 IH1 H2 IH2 H3 IH3 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    rewrite ErSubstCo_open_tm_triv. rewrite ErSubstCo_open_tm_triv.
    eapply E_CPiSnd with (a1 := co_subst_co_tm g_Triv c a1) (a2 := co_subst_co_tm g_Triv c a2)
      (A := co_subst_co_tm g_Triv c A) (a1' := co_subst_co_tm g_Triv c a1')
      (a2' := co_subst_co_tm g_Triv c a2') (A' := co_subst_co_tm g_Triv c A');
      [ersc_ih IH1 | ersc_ih IH2 | ersc_ih IH3].
  - (* E_Cast *)
    intros G0 D a' b' A' a b A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_Cast with (a := co_subst_co_tm g_Triv c a) (b := co_subst_co_tm g_Triv c b) (A := co_subst_co_tm g_Triv c A);
      [ersc_ih IH1 | ersc_ih IH2].
  - (* E_EqConv *)
    intros G0 D a b B A H1 IH1 H2 IH2 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_EqConv with (A := co_subst_co_tm g_Triv c A); [ersc_ih IH1 | ersc_ih IH2].
  - (* E_IsoSnd *)
    intros G0 D A A' a b a' b' H1 IH1 F c a0 b0 A0 G e hd D'' h1 h2. subst.
    eapply E_IsoSnd with (a := co_subst_co_tm g_Triv c a) (b := co_subst_co_tm g_Triv c b)
      (a' := co_subst_co_tm g_Triv c a') (b' := co_subst_co_tm g_Triv c b').
    ersc_ih IH1.
  (* ---------- Ctx ---------- *)
  - intros F c a0 b0 A0 G e hd. exfalso. destruct F; discriminate.
  - intros G0 x A HC IHC HT IHT Hn F c a0 b0 A0 G e hd.
    destruct F as [|[y s] F'].
    + inversion e.
    + inversion e. subst.
      pose proof (dom_map _ _ (co_subst_co_sort g_Triv c) F') as Hm.
      simpl. apply E_ConsTm.
      * ersc_ih IHC.
      * ersc_ih IHT.
      * intro Hin. apply Hn. repeat rewrite dom_app in *. simpl in *. fsetdec.
  - intros G0 cc phi HC IHC HP IHP Hn F c a0 b0 A0 G e hd.
    destruct F as [|[y s] F'].
    + inversion e. subst. exact (DefEq_Ctx _ _ _ _ _ hd).
    + inversion e. subst.
      pose proof (dom_map _ _ (co_subst_co_sort g_Triv c) F') as Hm.
      simpl. apply E_ConsCo.
      * ersc_ih IHC.
      * ersc_ih IHP.
      * intro Hin. apply Hn. repeat rewrite dom_app in *. simpl in *. fsetdec.
Qed.

Lemma Typing_co_subst : forall F c a b A G t T,
  Typing (F ++ c ~ Co (Eq a b A) ++ G) t T -> DefEq G (dom G) a b A ->
  Typing (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_tm g_Triv c t) (co_subst_co_tm g_Triv c T).
Proof.
  intros F c a b A G t T H hd.
  exact (proj1 ErSubstCo_mut _ _ _ H F c a b A G eq_refl hd).
Qed.
Lemma PropWff_co_subst : forall F c a b A G phi,
  PropWff (F ++ c ~ Co (Eq a b A) ++ G) phi -> DefEq G (dom G) a b A ->
  PropWff (map (co_subst_co_sort g_Triv c) F ++ G) (co_subst_co_constraint g_Triv c phi).
Proof.
  intros F c a b A G phi H hd.
  exact (proj1 (proj2 ErSubstCo_mut) _ _ H F c a b A G eq_refl hd).
Qed.
Lemma Iso_co_subst : forall F c a b A G D p1 p2 D'',
  Iso (F ++ c ~ Co (Eq a b A) ++ G) D p1 p2 -> DefEq G (dom G) a b A ->
  remove c D [<=] D'' -> dom G [<=] D'' ->
  Iso (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_constraint g_Triv c p1) (co_subst_co_constraint g_Triv c p2).
Proof.
  intros F c a b A G D p1 p2 D'' H hd h1 h2.
  exact (proj1 (proj2 (proj2 ErSubstCo_mut)) _ _ _ _ H F c a b A G eq_refl hd D'' h1 h2).
Qed.
Lemma DefEq_co_subst : forall F c a b A G D x y T D'',
  DefEq (F ++ c ~ Co (Eq a b A) ++ G) D x y T -> DefEq G (dom G) a b A ->
  remove c D [<=] D'' -> dom G [<=] D'' ->
  DefEq (map (co_subst_co_sort g_Triv c) F ++ G) D'' (co_subst_co_tm g_Triv c x) (co_subst_co_tm g_Triv c y) (co_subst_co_tm g_Triv c T).
Proof.
  intros F c a b A G D x y T D'' H hd h1 h2.
  exact (proj1 (proj2 (proj2 (proj2 ErSubstCo_mut))) _ _ _ _ _ H F c a b A G eq_refl hd D'' h1 h2).
Qed.
Lemma Ctx_co_subst : forall F c a b A G,
  Ctx (F ++ c ~ Co (Eq a b A) ++ G) -> DefEq G (dom G) a b A ->
  Ctx (map (co_subst_co_sort g_Triv c) F ++ G).
Proof.
  intros F c a b A G H hd.
  exact (proj2 (proj2 (proj2 (proj2 ErSubstCo_mut))) _ H F c a b A G eq_refl hd).
Qed.

(* ===== module ErInv ===== *)

Lemma ErInv_Pi_gen : forall G t T, Typing G t T -> forall rho A B, t = a_Pi rho A B ->
  Typing G A a_Star /\ exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  intros G t T H. induction H; intros rho0 A0 B0 Heq; try discriminate.
  - inversion Heq; subst. split; [assumption | exists L; assumption].
  - eapply IHTyping1. exact Heq.
Qed.

Lemma ErInv_CPi_gen : forall G t T, Typing G t T -> forall phi B, t = a_CPi phi B ->
  PropWff G phi /\ exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G t T H. induction H; intros phi0 B0 Heq; try discriminate.
  - eapply IHTyping1. exact Heq.
  - inversion Heq; subst. split; [assumption | exists L; assumption].
Qed.

(** inversion for Pi / CPi typing (the type may be anything convertible to a_Star but the body typing is at a_Star) *)
Lemma Typing_Pi_inv : forall G rho A B T, Typing G (a_Pi rho A B) T ->
  Typing G A a_Star /\ exists L, forall x, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star.
Proof.
  intros G rho A B T H. eapply ErInv_Pi_gen; [exact H | reflexivity].
Qed.
Lemma Typing_CPi_inv : forall G phi B T, Typing G (a_CPi phi B) T ->
  PropWff G phi /\ exists L, forall c, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star.
Proof.
  intros G phi B T H. eapply ErInv_CPi_gen; [exact H | reflexivity].
Qed.
(** consequences used for regularity-like arguments *)
Lemma Typing_Pi_open : forall G rho A B a T, Typing G (a_Pi rho A B) T -> Typing G a A -> Typing G (open_tm_wrt_tm B a) a_Star.
Proof.
  intros G rho A B a T H Ha.
  destruct (Typing_Pi_inv _ _ _ _ _ H) as [HA [L HB]].
  pick fresh x for (L \u fv_tm_tm_tm B).
  pose proof (HB x ltac:(fsetdec)) as H1.
  pose proof (Typing_tm_subst nil x A G a _ _ H1 Ha) as H2.
  rewrite <- (tm_subst_tm_tm_intro x B a) in H2 by (try fsetdec; exact (proj1 (Typing_lc _ _ _ Ha))).
  exact H2.
Qed.
Lemma Typing_CPi_open : forall G a b A B T, Typing G (a_CPi (Eq a b A) B) T -> DefEq G (dom G) a b A ->
  Typing G (open_tm_wrt_co B g_Triv) a_Star.
Proof.
  intros G a b A B T H hd.
  destruct (Typing_CPi_inv _ _ _ _ H) as [HP [L HB]].
  pick fresh c for (L \u fv_co_co_tm B).
  pose proof (HB c ltac:(fsetdec)) as H1.
  pose proof (Typing_co_subst nil c a b A G _ _ H1 hd) as H2.
  rewrite <- (co_subst_co_tm_intro c B g_Triv) in H2 by (try fsetdec; exact lc_g_Triv).
  exact H2.
Qed.

(* ===== module EraseThm ===== *)

(** * helper lemmas (EraseThm) *)
Lemma EraseThm_ctx_cons : forall x s G, erase_context (x ~ s ++ G) = x ~ erase_sort s ++ erase_context G.
Proof. intros; reflexivity. Qed.

Lemma EraseThm_open_var : forall B x,
  erase_tm (open_tm_wrt_tm B (a_Var_f x)) = open_tm_wrt_tm (erase_tm B) (a_Var_f x).
Proof. intros; rewrite erase_tm_open_tm_wrt_tm; reflexivity. Qed.

Lemma EraseThm_conv_eq : forall B3 B2 x g,
  open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) g) ->
  erase_tm (open_tm_wrt_tm B3 (a_Var_f x)) = erase_tm (open_tm_wrt_tm B2 (a_Var_f x)).
Proof.
  intros B3 B2 x g H. rewrite H. rewrite erase_tm_open_tm_wrt_tm. rewrite erase_tm_open_tm_wrt_tm.
  reflexivity.
Qed.

Lemma EraseThm_conv_eq_co : forall B3 B2 c g,
  open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 g ->
  erase_tm B3 = erase_tm B2.
Proof.
  intros B3 B2 c g H. rewrite <- (erase_tm_open_tm_wrt_co B3 (g_Var_f c)), H.
  apply erase_tm_open_tm_wrt_co.
Qed.

Lemma EraseThm_wff_tm : forall G a b A, AnnPropWff G (Eq a b A) -> AnnTyping G a A.
Proof. intros G a b A H. destruct (AnnPropWff_inv _ _ _ _ H) as [B [H1 _]]. exact H1. Qed.

Lemma EraseThm_cpi_wff : forall G phi B T, AnnTyping G (a_CPi phi B) T -> AnnPropWff G phi.
Proof. intros G phi B T H. destruct (AnnTyping_CPi_inv _ _ _ _ H) as [_ [H1 _]]. exact H1. Qed.

Lemma EraseThm_dom : forall G a b A, DefEq (erase_context G) (dom G) a b A ->
  DefEq (erase_context G) (dom (erase_context G)) a b A.
Proof. intros. rewrite dom_erase_context. exact H. Qed.

Ltac EraseThm_inj H := inversion H; subst; clear H.

(** * Erasure preserves the annotated judgments (strengthened form) *)
Theorem erase_mutual_strong :
  (forall G a A, AnnTyping G a A ->
     Typing (erase_context G) (erase_tm a) (erase_tm A) /\
     Typing (erase_context G) (erase_tm A) a_Star /\
     (forall b a' B A', a = a_App b Irrel a' -> AnnTyping G b (a_Pi Irrel A' B) ->
          Typing (erase_context G) (erase_tm a') (erase_tm A'))) /\
  (forall G phi, AnnPropWff G phi -> PropWff (erase_context G) (erase_constraint phi)) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 ->
          Iso (erase_context G) D (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b, AnnDefEq G D g a b ->
      forall A, AnnTyping G a A ->
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) /\
  (forall G, AnnCtx G -> Ctx (erase_context G) /\
    forall x A, binds x (Tm A) G -> Typing (erase_context G) (erase_tm A) a_Star).
Proof.
  apply Ann_mutind.
  (* An_Star *)
  - intros G HG [IHG _].
    assert (Hty : Typing (erase_context G) a_Star a_Star) by (apply E_Star; exact IHG).
    split; [exact Hty | split; [exact Hty | intros; discriminate]].
  (* An_Var *)
  - intros G x A HG [IHG1 IHG2] Hb.
    split; [|split; [exact (IHG2 x A Hb) | intros; discriminate]].
    apply E_Var; [exact IHG1 | exact (binds_erase_context _ _ _ Hb)].
  (* An_Pi *)
  - intros L G rho A B HB IHB HA IHA.
    destruct IHA as [IHA1 _].
    assert (Hty : Typing (erase_context G) (a_Pi rho (erase_tm A) (erase_tm B)) a_Star).
    { eapply E_Pi with (L := L); [|exact IHA1].
      intros x Hx. destruct (IHB x Hx) as [IH1 _]. rewrite EraseThm_open_var in IH1. exact IH1. }
    split; [exact Hty | split; [apply E_Star; exact (Typing_Ctx _ _ _ Hty) | intros; discriminate]].
  (* An_Abs *)
  - intros L G rho A a B HA IHA Hb IHb HR.
    destruct IHA as [IHA1 _].
    assert (Hpi : Typing (erase_context G) (a_Pi rho (erase_tm A) (erase_tm B)) a_Star).
    { eapply E_Pi with (L := L); [|exact IHA1].
      intros x Hx. destruct (IHb x Hx) as [_ [IH2 _]]. rewrite EraseThm_open_var in IH2. exact IH2. }
    split; [|split; [exact Hpi | intros; discriminate]].
    eapply E_Abs with (L := L); [|exact IHA1|].
    + intros x Hx. destruct (IHb x Hx) as [IH1 _]. rewrite !EraseThm_open_var in IH1. exact IH1.
    + intros x Hx. pose proof (HR x Hx) as H. rewrite EraseThm_open_var in H. exact H.
  (* An_App *)
  - intros G b rho a B A Hb IHb Ha IHa.
    destruct IHb as [IHb1 [IHb2 _]]. destruct IHa as [IHa1 [IHa2 IHa3]].
    simpl erase_tm in IHb1, IHb2.
    split; [|split].
    + rewrite erase_tm_open_tm_wrt_tm. destruct rho; simpl erase_tm.
      * eapply E_App; eassumption.
      * eapply E_IApp; eassumption.
    + rewrite erase_tm_open_tm_wrt_tm. eapply Typing_Pi_open; eassumption.
    + intros b' a' B' A' Heq Hb'. destruct rho; [discriminate|].
      inversion Heq; subst.
      pose proof (AnnTyping_unique _ _ _ Hb _ Hb') as Hu. inversion Hu; subst. exact IHa1.
  (* An_Conv *)
  - intros G a g B A Ha IHa Hg IHg HB IHB.
    destruct IHa as [IHa1 _]. destruct IHB as [IHB1 _].
    pose proof (IHg _ (AnnTyping_regularity _ _ _ Ha)) as Hd.
    simpl erase_tm in Hd, IHB1. apply EraseThm_dom in Hd.
    split; [|split; [exact IHB1 | intros; discriminate]].
    simpl erase_tm. eapply E_Conv; eassumption.
  (* An_CPi *)
  - intros L G phi B Hphi IHphi Hb IHb.
    assert (Hty : Typing (erase_context G) (a_CPi (erase_constraint phi) (erase_tm B)) a_Star).
    { eapply E_CPi with (L := L); [|exact IHphi].
      intros c Hc. destruct (IHb c Hc) as [IH1 _].
      rewrite erase_tm_open_tm_wrt_co in IH1. rewrite open_tm_wrt_co_erase_tm. exact IH1. }
    split; [exact Hty | split; [apply E_Star; exact (Typing_Ctx _ _ _ Hty) | intros; discriminate]].
  (* An_CAbs *)
  - intros L G phi a B Hphi IHphi Hb IHb.
    assert (Hpi : Typing (erase_context G) (a_CPi (erase_constraint phi) (erase_tm B)) a_Star).
    { eapply E_CPi with (L := L); [|exact IHphi].
      intros c Hc. destruct (IHb c Hc) as [_ [IH2 _]].
      rewrite erase_tm_open_tm_wrt_co in IH2. rewrite open_tm_wrt_co_erase_tm. exact IH2. }
    split; [|split; [exact Hpi | intros; discriminate]].
    eapply E_CAbs with (L := L); [|exact IHphi].
    intros c Hc. destruct (IHb c Hc) as [IH1 _].
    rewrite !erase_tm_open_tm_wrt_co in IH1. rewrite !open_tm_wrt_co_erase_tm. exact IH1.
  (* An_CApp *)
  - intros G a1 g B a b A1 Ha1 IHa1 Hg IHg.
    destruct IHa1 as [IHa11 [IHa12 _]].
    assert (Hw : AnnTyping G a A1).
    { apply (EraseThm_wff_tm _ _ b). eapply EraseThm_cpi_wff. eapply AnnTyping_regularity. exact Ha1. }
    pose proof (IHg _ Hw) as Hd. apply EraseThm_dom in Hd.
    simpl erase_tm in IHa11, IHa12.
    split; [|split; [|intros; discriminate]].
    + pose proof (E_CApp _ _ _ _ _ _ IHa11 Hd) as H.
      rewrite open_tm_wrt_co_erase_tm in H. rewrite erase_tm_open_tm_wrt_co. exact H.
    + pose proof (Typing_CPi_open _ _ _ _ _ _ IHa12 Hd) as H.
      rewrite open_tm_wrt_co_erase_tm in H. rewrite erase_tm_open_tm_wrt_co. exact H.
  (* An_Fam *)
  - intros G F A a HG [IHG1 IHG2] Hb HA [IHA1 [IHA2 _]].
    split; [|split; [|intros; discriminate]].
    + eapply E_Fam; [exact IHG1 | apply binds_an_toplevel_toplevel; exact Hb | exact IHA1].
    + assert (Hc : Ctx (erase_context G ++ nil)) by (rewrite app_nil_r; exact IHG1).
      pose proof (Typing_weaken_head (erase_context G) nil _ _ IHA1 Hc) as H.
      rewrite app_nil_r in H. exact H.
  (* An_Wff *)
  - intros G a b A B Ha [IHa1 [IHa2 _]] Hb [IHb1 _] He.
    simpl erase_constraint. eapply E_Wff; [exact IHa1 | rewrite He; exact IHb1 | exact IHa2].
  (* An_PropCong *)
  - intros G D g1 A g2 A1 B1 A2 B2 Hg1 IHg1 Hg2 IHg2 Hw1 IHw1 Hw2 IHw2.
    destruct (AnnPropWff_inv _ _ _ _ Hw1) as [Bx [HA1 [HB1 Heq]]].
    simpl erase_constraint. apply E_PropCong.
    + exact (IHg1 _ HA1).
    + pose proof (IHg2 _ HB1) as H. rewrite <- Heq in H. exact H.
  (* An_CPiFst *)
  - intros G D g phi1 phi2 A2 B2 Hg IHg.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg) as [[T HT] _].
    destruct (AnnTyping_CPi_inv _ _ _ _ HT) as [HTs _]. subst T.
    pose proof (IHg _ HT) as H. simpl erase_tm in H.
    eapply E_CPiFst; exact H.
  (* An_IsoSym *)
  - intros G D g phi2 phi1 Hi IHi. apply Iso_sym. exact IHi.
  (* An_IsoConv *)
  - intros G D a1 a2 A a1' a2' B g Hg IHg Hw IHw Hw' IHw' He1 He2.
    simpl erase_constraint in *. rewrite <- He1, <- He2 in *.
    pose proof (IHg _ (AnnTyping_regularity _ _ _ (EraseThm_wff_tm _ _ _ _ Hw))) as H.
    simpl erase_tm in H.
    eapply E_IsoConv; eassumption.
  (* An_Assn *)
  - intros G D c a b A HG [IHG1 _] Hb Hi A' Ha.
    pose proof (AnnCtx_binds_Co _ _ _ HG Hb) as Hw.
    pose proof (AnnTyping_unique _ _ _ (EraseThm_wff_tm _ _ _ _ Hw) _ Ha) as Hu. subst A'.
    eapply E_Assn; [exact IHG1 | exact (binds_erase_context _ _ _ Hb) | exact Hi].
  (* An_Refl *)
  - intros G D a A Ha [IH1 _] A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Ha _ Ha') as Hu. subst A'.
    apply E_Refl. exact IH1.
  (* An_EraseEq *)
  - intros G D a b g A B Ha [IH1 _] Hb IHb He Hg IHg A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Ha _ Ha') as Hu. subst A'.
    rewrite <- He. apply E_Refl. exact IH1.
  (* An_Sym *)
  - intros G D g a b B A g1 Hb [IHb1 [IHb2 _]] Ha [IHa1 [IHa2 _]] Hg1 IHg1 Hg IHg A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Ha _ Ha') as Hu. subst A'.
    pose proof (IHg _ Hb) as H1.
    pose proof (IHg1 _ (AnnTyping_regularity _ _ _ Hb)) as H2.
    simpl erase_tm in H2. apply EraseThm_dom in H2.
    eapply E_EqConv; [apply E_Sym; exact H1 | exact H2].
  (* An_Trans *)
  - intros G D g1 g2 a b a1 A A1 g3 Hg1 IHg1 Hg2 IHg2 Ha IHa Ha1 IHa1 Hg3 IHg3 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Ha _ Ha') as Hu. subst A'.
    pose proof (IHg1 _ Ha) as H1.
    pose proof (IHg2 _ Ha1) as H2.
    pose proof (IHg3 _ (AnnTyping_regularity _ _ _ Ha)) as H3.
    simpl erase_tm in H3. apply EraseThm_dom in H3.
    eapply E_Trans; [exact H1 | eapply E_EqConv; [exact H2 | apply E_Sym; exact H3]].
  (* An_Beta *)
  - intros G D a1 a2 B0 B1 Ha1 [IH1 _] Ha2 [IH2 _] He Hbeta A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Ha1 _ Ha') as Hu. subst A'.
    eapply E_Beta; [exact IH1 | rewrite He; exact IH2 | exact Hbeta].
  (* An_PiCong *)
  - intros L G D rho g1 g2 A1 B1 A2 B3 B2 Hg1 IHg1 Hg2 IHg2 He Hp1 IHp1 Hp2 IHp2 Hp3 IHp3 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Hp1 _ Ha') as Hu. subst A'.
    destruct (AnnTyping_Pi_inv _ _ _ _ _ Hp1) as [_ [HA1 [L1 HB1]]].
    destruct IHp1 as [IHp11 _]. destruct IHp3 as [IHp31 _].
    simpl erase_tm in IHp11, IHp31 |- *.
    eapply E_PiCong with (L := L \u L1).
    + exact (IHg1 _ HA1).
    + intros x Hx.
      assert (Hxl : x `notin` L) by fsetdec. assert (Hx1 : x `notin` L1) by fsetdec.
      pose proof (IHg2 x Hxl _ (HB1 x Hx1)) as H.
      pose proof (EraseThm_conv_eq _ _ _ _ (He x Hxl)) as Hq.
      rewrite <- Hq in H. rewrite !EraseThm_open_var in H. exact H.
    + exact (proj1 (Typing_Pi_inv _ _ _ _ _ IHp11)).
    + exact IHp11.
    + exact IHp31.
  (* An_AbsCong *)
  - intros L G D rho g1 g2 A1 b1 A2 b3 b2 B Hg1 IHg1 Hg2 IHg2 He HA1 IHA1 HA2 IHA2 HR1 HR3 Hb2 IHb2 A' Ha'.
    destruct (AnnTyping_Abs_inv _ _ _ _ _ Ha') as [B' [L1 [Hpi [_ [Hbod _]]]]]. subst A'.
    destruct IHA1 as [IHA11 _].
    simpl erase_tm in IHA11 |- *.
    eapply E_AbsCong with (L := L \u L1).
    + intros x Hx.
      assert (Hxl : x `notin` L) by fsetdec. assert (Hx1 : x `notin` L1) by fsetdec.
      pose proof (IHg2 x Hxl _ (Hbod x Hx1)) as H.
      pose proof (EraseThm_conv_eq _ _ _ _ (He x Hxl)) as Hq.
      rewrite <- Hq in H. rewrite !EraseThm_open_var in H. exact H.
    + exact IHA11.
    + intros x Hx. assert (Hxl : x `notin` L) by fsetdec.
      pose proof (HR1 x Hxl) as H. rewrite EraseThm_open_var in H. exact H.
    + intros x Hx. assert (Hxl : x `notin` L) by fsetdec.
      pose proof (HR3 x Hxl) as H. rewrite EraseThm_open_var in H. exact H.
  (* An_AppCong *)
  - intros G D g1 rho g2 a1 a2 b1 b2 A B g3 Hg1 IHg1 Hg2 IHg2 Hab IHab Hbb IHbb Hg3 IHg3 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Hab _ Ha') as Hu. subst A'.
    destruct (AnnTyping_App_inv _ _ _ _ _ Hab) as [A0 [B0 [Hb [Ha2 HAeq]]]]. subst A.
    pose proof (IHg1 _ Hb) as H1. pose proof (IHg2 _ Ha2) as H2.
    change (erase_tm (a_Pi rho A0 B0)) with (a_Pi rho (erase_tm A0) (erase_tm B0)) in H1.
    rewrite erase_tm_open_tm_wrt_tm.
    destruct rho.
    + simpl erase_tm. eapply E_AppCong; eassumption.
    + destruct IHab as [_ [_ IHab3]].
      pose proof (IHab3 a1 a2 B0 A0 eq_refl Hb) as H3.
      simpl erase_tm. eapply E_IAppCong; eassumption.
  (* An_PiFst *)
  - intros G D g A1 A2 rho B1 B2 Hg IHg A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg) as [[T HT] _].
    destruct (AnnTyping_Pi_inv _ _ _ _ _ HT) as [HTs [HA1 _]]. subst T.
    pose proof (AnnTyping_unique _ _ _ Ha' _ HA1) as Hu. subst A'.
    pose proof (IHg _ HT) as H. simpl erase_tm in H.
    eapply E_PiFst; exact H.
  (* An_PiSnd *)
  - intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 Hg1 IHg1 Hg2 IHg2 Ha1 IHa1 Ha2 IHa2 A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg1) as [[T HT] _].
    destruct (AnnTyping_Pi_inv _ _ _ _ _ HT) as [HTs _]. subst T.
    pose proof (AnnTyping_Pi_open _ _ _ _ _ _ HT Ha1) as Hopen.
    pose proof (AnnTyping_unique _ _ _ Ha' _ Hopen) as Hu. subst A'.
    pose proof (IHg1 _ HT) as H1. simpl erase_tm in H1.
    pose proof (IHg2 _ Ha1) as H2.
    rewrite !erase_tm_open_tm_wrt_tm. simpl erase_tm.
    eapply E_PiSnd; eassumption.
  (* An_CPiCong *)
  - intros L G D g1 g3 phi1 B1 phi2 B3 B2 Hg1 IHg1 Hg3 IHg3 He Hp1 IHp1 Hp3 IHp3 Hp2 IHp2 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Hp1 _ Ha') as Hu. subst A'.
    destruct (AnnTyping_CPi_inv _ _ _ _ Hp1) as [_ [Hphi [L1 HB1]]].
    destruct IHp1 as [IHp11 _]. destruct IHp3 as [IHp31 _].
    simpl erase_tm in IHp11, IHp31 |- *.
    pose proof (EraseThm_wff_tm) as _.
    eapply E_CPiCong with (L := L \u L1).
    + exact IHg1.
    + intros c Hc.
      assert (Hcl : c `notin` L) by fsetdec. assert (Hc1 : c `notin` L1) by fsetdec.
      pose proof (IHg3 c Hcl _ (HB1 c Hc1)) as H.
      pose proof (EraseThm_conv_eq_co _ _ _ _ (He c Hcl)) as Hq.
      rewrite !erase_tm_open_tm_wrt_co in H. rewrite !open_tm_wrt_co_erase_tm. rewrite Hq. exact H.
    + exact (proj1 (Typing_CPi_inv _ _ _ _ IHp11)).
    + exact IHp11.
    + exact IHp31.
  (* An_CAbsCong *)
  - intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 Hg1 IHg1 Hg3 IHg3 He Hc1 IHc1 Hc2 IHc2 Hc3 IHc3 Hg4 IHg4 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Hc1 _ Ha') as Hu. subst A'.
    destruct (AnnTyping_CAbs_inv _ _ _ _ Hc1) as [B0 [L1 [Heq [Hphi HB]]]].
    inversion Heq; subst B0; clear Heq.
    destruct IHc1 as [_ [IHc12 _]].
    simpl erase_tm in IHc12 |- *.
    eapply E_CAbsCong with (L := L \u L1).
    + intros c Hc.
      assert (Hcl : c `notin` L) by fsetdec. assert (Hc1' : c `notin` L1) by fsetdec.
      pose proof (IHg3 c Hcl _ (HB c Hc1')) as H.
      pose proof (EraseThm_conv_eq_co _ _ _ _ (He c Hcl)) as Hq.
      rewrite !erase_tm_open_tm_wrt_co in H. rewrite !open_tm_wrt_co_erase_tm. rewrite Hq. exact H.
    + exact (proj1 (Typing_CPi_inv _ _ _ _ IHc12)).
  (* An_CAppCong *)
  - intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 Hg1 IHg1 Hg2 IHg2 Hg3 IHg3 Hab IHab Hbb IHbb Hg4 IHg4 A' Ha'.
    pose proof (AnnTyping_unique _ _ _ Hab _ Ha') as Hu. subst A'.
    destruct (AnnTyping_CApp_inv _ _ _ _ Hab) as [a [b [A0 [B0 [Ha1 [Hg2' HAeq]]]]]]. subst A.
    destruct (AnnDefEq_unique _ _ _ _ _ Hg2 _ _ _ Hg2') as [E1 E2]. subst a2 b2.
    assert (Hw : AnnTyping G a A0).
    { apply (EraseThm_wff_tm _ _ b). eapply EraseThm_cpi_wff. eapply AnnTyping_regularity. exact Ha1. }
    pose proof (IHg1 _ Ha1) as H1. simpl erase_tm in H1.
    pose proof (IHg2 _ Hw) as H2. apply EraseThm_dom in H2.
    pose proof (E_CAppCong _ _ _ _ _ _ _ _ H1 H2) as H.
    rewrite open_tm_wrt_co_erase_tm in H. rewrite erase_tm_open_tm_wrt_co. simpl erase_tm. exact H.
  (* An_CPiSnd *)
  - intros G D g1 g2 g3 B1 B2 a a' A b b' B Hg1 IHg1 Hg2 IHg2 Hg3 IHg3 A' Ha'.
    destruct (AnnDefEq_regularity _ _ _ _ _ Hg1) as [[T1 HT1] [T2 HT2]].
    destruct (AnnTyping_CPi_inv _ _ _ _ HT1) as [HTs [Hphi1 _]]. subst T1.
    pose proof (EraseThm_wff_tm _ _ _ _ Hphi1) as Hwa.
    pose proof (EraseThm_wff_tm _ _ _ _ (EraseThm_cpi_wff _ _ _ _ HT2)) as Hwb.
    pose proof (AnnTyping_CPi_open _ _ _ _ _ _ _ HT1 Hg2) as Hopen.
    pose proof (AnnTyping_unique _ _ _ Ha' _ Hopen) as Hu. subst A'.
    pose proof (IHg1 _ HT1) as H1. simpl erase_tm in H1.
    pose proof (IHg2 _ Hwa) as H2. apply EraseThm_dom in H2.
    pose proof (IHg3 _ Hwb) as H3. apply EraseThm_dom in H3.
    pose proof (E_CPiSnd _ _ _ _ _ _ _ _ _ _ H1 H2 H3) as H.
    rewrite !open_tm_wrt_co_erase_tm in H. rewrite !erase_tm_open_tm_wrt_co. exact H.
  (* An_Cast *)
  - intros G D g1 g2 b b' a a' A B Hg1 IHg1 Hi IHi A' Ha'.
    destruct (AnnIso_regularity _ _ _ _ _ Hi) as [Hw1 Hw2].
    pose proof (AnnTyping_unique _ _ _ (EraseThm_wff_tm _ _ _ _ Hw2) _ Ha') as Hu. subst A'.
    pose proof (IHg1 _ (EraseThm_wff_tm _ _ _ _ Hw1)) as H.
    eapply E_Cast; [exact H | exact IHi].
  (* An_IsoSnd *)
  - intros G D g A B a a' b b' Hi IHi A' Ha'.
    destruct (AnnIso_regularity _ _ _ _ _ Hi) as [Hw1 Hw2].
    pose proof (AnnTyping_regularity _ _ _ (EraseThm_wff_tm _ _ _ _ Hw1)) as HAs.
    pose proof (AnnTyping_unique _ _ _ Ha' _ HAs) as Hu. subst A'.
    eapply E_IsoSnd; exact IHi.
  (* An_Empty *)
  - split; [apply E_Empty|].
    intros x A H. unfold binds in H. simpl in H. contradiction.
  (* An_ConsTm *)
  - intros G x A HG [IHG1 IHG2] HA [IHA1 _] Hn.
    assert (HC : Ctx (x ~ Tm (erase_tm A) ++ erase_context G)).
    { apply E_ConsTm; [exact IHG1 | exact IHA1 | rewrite dom_erase_context; exact Hn]. }
    split; [exact HC|].
    intros y B Hb. rewrite binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + apply binds_one_iff in Hb. destruct Hb as [_ Hb]. inversion Hb; subst.
      exact (Typing_weaken_head _ _ _ _ IHA1 HC).
    + exact (Typing_weaken_head _ _ _ _ (IHG2 y B Hb) HC).
  (* An_ConsCo *)
  - intros G c phi HG [IHG1 IHG2] Hphi IHphi Hn.
    assert (HC : Ctx (c ~ Co (erase_constraint phi) ++ erase_context G)).
    { apply E_ConsCo; [exact IHG1 | exact IHphi | rewrite dom_erase_context; exact Hn]. }
    split; [exact HC|].
    intros y B Hb. rewrite binds_app_iff in Hb. destruct Hb as [Hb | Hb].
    + apply binds_one_iff in Hb. destruct Hb as [_ Hb]. discriminate.
    + exact (Typing_weaken_head _ _ _ _ (IHG2 y B Hb) HC).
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
  destruct erase_mutual_strong as [H1 [H2 [H3 [H4 H5]]]].
  refine (conj _ (conj H2 (conj H3 (conj H4 _)))).
  - intros G a A H. exact (proj1 (H1 G a A H)).
  - intros G0 HG0. split; [exact (proj1 (H5 G0 HG0)) | intros c t Hb; exact (binds_erase_context _ _ _ Hb)].
Qed.

(* ===== module AnnotDefs ===== *)

(** * Predicates for the annotation theorem (induction invariants) *)
Definition AnnTm (G0:context) (a A:tm) : Prop :=
  exists a0 A0, erase_tm a0 = a /\ erase_tm A0 = A /\ AnnTyping G0 a0 A0.
Definition AnnWff (G0:context) (phi:constraint) : Prop :=
  exists phi0, erase_constraint phi0 = phi /\ AnnPropWff G0 phi0.
Definition AnnIsoEx (G0:context) (D:available_props) (p1 p2:constraint) : Prop :=
  exists g0 p1' p2', erase_constraint p1' = p1 /\ erase_constraint p2' = p2 /\ AnnIso G0 D g0 p1' p2'.
Definition AnnDE (G0:context) (D:available_props) (a b A:tm) : Prop :=
  exists g a0 b0 A0, erase_tm a0 = a /\ erase_tm b0 = b /\ erase_tm A0 = A /\
    AnnDefEq G0 D g a0 b0 /\ AnnTyping G0 a0 A0 /\ AnnTyping G0 b0 A0.

Definition PT (G:context) (a A:tm) (_:Typing G a A) : Prop :=
  forall G0, erase_context G0 = G -> AnnCtx G0 -> AnnTm G0 a A.
Definition PW (G:context) (phi:constraint) (_:PropWff G phi) : Prop :=
  forall G0, erase_context G0 = G -> AnnCtx G0 -> AnnWff G0 phi.
Definition PI (G:context) (D:available_props) (p1 p2:constraint) (_:Iso G D p1 p2) : Prop :=
  forall G0, erase_context G0 = G -> AnnCtx G0 -> AnnIsoEx G0 D p1 p2.
Definition PD (G:context) (D:available_props) (a b A:tm) (_:DefEq G D a b A) : Prop :=
  forall G0, erase_context G0 = G -> AnnCtx G0 -> AnnDE G0 D a b A.
Definition PC (G:context) (_:Ctx G) : Prop := True.

(* ===== module AnnotT ===== *)

(** ---- helpers (prefix annotT_) ---- *)

Lemma annotT_star_conv : forall G0 A, AnnCtx G0 -> AnnTm G0 A a_Star ->
  exists A0, erase_tm A0 = A /\ AnnTyping G0 A0 a_Star.
Proof.
  intros G0 A Hctx (a0 & A0 & Ha & HA & HT).
  assert (HS : AnnTyping G0 a_Star a_Star) by (apply An_Star; auto).
  destruct (ann_conv G0 a0 A0 a_Star HT HS) as (a1 & He & HT1).
  - rewrite HA; reflexivity.
  - exists a1; split; auto. rewrite He; auto.
Qed.

Lemma annotT_bind_tm : forall G0 A0 A G L b B,
  AnnTyping G0 A0 a_Star -> erase_tm A0 = A -> erase_context G0 = G ->
  (forall x, x `notin` L -> forall G1, erase_context G1 = x ~ Tm A ++ G -> AnnCtx G1 ->
      AnnTm G1 (open_tm_wrt_tm b (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  exists b1 B1, erase_tm b1 = b /\ erase_tm B1 = B /\
    (forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm B1 (a_Var_f y))).
Proof.
  intros G0 A0 A G L b B HA0 HeA HeG H.
  eapply ann_bind_tm with (L := L \u dom G0); auto.
  intros x Hx.
  assert (x `notin` L) by fsetdec.
  assert (x `notin` dom G0) by fsetdec.
  destruct (H x H0 (x ~ Tm A0 ++ G0)) as (b0 & B0 & Hb & HB & HT).
  - unfold erase_context; simpl. fold (erase_context G0). subst; reflexivity.
  - apply AnnCtx_extend_Tm; auto.
  - exists b0, B0; auto.
Qed.

Lemma annotT_bind_co : forall G0 phi0 phi G L b B,
  AnnPropWff G0 phi0 -> erase_constraint phi0 = phi -> erase_context G0 = G ->
  (forall c, c `notin` L -> forall G1, erase_context G1 = c ~ Co phi ++ G -> AnnCtx G1 ->
      AnnTm G1 (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))) ->
  exists b1 B1, erase_tm b1 = b /\ erase_tm B1 = B /\
    (forall y, y `notin` dom G0 -> AnnTyping (y ~ Co phi0 ++ G0) (open_tm_wrt_co b1 (g_Var_f y)) (open_tm_wrt_co B1 (g_Var_f y))).
Proof.
  intros G0 phi0 phi G L b B HA0 HeA HeG H.
  eapply ann_bind_co with (L := L \u dom G0); auto.
  intros x Hx.
  assert (x `notin` L) by fsetdec.
  assert (x `notin` dom G0) by fsetdec.
  destruct (H x H0 (x ~ Co phi0 ++ G0)) as (b0 & B0 & Hb & HB & HT).
  - unfold erase_context; simpl. fold (erase_context G0). subst; reflexivity.
  - apply AnnCtx_extend_Co; auto.
  - exists b0, B0; auto.
Qed.

(** make a family of star-kinded bodies literally typed a_Star *)
Lemma annotT_star_body_tm : forall G0 A0 b1 B1,
  erase_tm B1 = a_Star ->
  (forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm b1 (a_Var_f y)) (open_tm_wrt_tm B1 (a_Var_f y))) ->
  exists b2, erase_tm b2 = erase_tm b1 /\
    (forall y, y `notin` dom G0 -> AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm b2 (a_Var_f y)) a_Star).
Proof.
  intros G0 A0 b1 B1 He H.
  exists (a_Conv b1 (g_Refl2 B1 a_Star (g_Refl a_Star))).
  split; [reflexivity|].
  intros y Hy.
  pose proof (H y Hy) as HT.
  pose proof (AnnTyping_regularity _ _ _ HT) as HR.
  pose proof (AnnTyping_AnnCtx _ _ _ HT) as HC.
  assert (HS : AnnTyping (y ~ Tm A0 ++ G0) a_Star a_Star) by (apply An_Star; auto).
  unfold open_tm_wrt_tm; simpl.
  fold (open_tm_wrt_tm b1 (a_Var_f y)); fold (open_tm_wrt_tm B1 (a_Var_f y)).
  eapply An_Conv with (A := open_tm_wrt_tm B1 (a_Var_f y)); auto.
  eapply An_EraseEq with (A := a_Star) (B := a_Star); auto.
  - rewrite erase_tm_open_tm_wrt_tm, He. reflexivity.
  - apply An_Refl with (A := a_Star); auto.
Qed.

Lemma annotT_star_body_co : forall G0 phi0 b1 B1,
  erase_tm B1 = a_Star ->
  (forall y, y `notin` dom G0 -> AnnTyping (y ~ Co phi0 ++ G0) (open_tm_wrt_co b1 (g_Var_f y)) (open_tm_wrt_co B1 (g_Var_f y))) ->
  exists b2, erase_tm b2 = erase_tm b1 /\
    (forall y, y `notin` dom G0 -> AnnTyping (y ~ Co phi0 ++ G0) (open_tm_wrt_co b2 (g_Var_f y)) a_Star).
Proof.
  intros G0 phi0 b1 B1 He H.
  exists (a_Conv b1 (g_Refl2 B1 a_Star (g_Refl a_Star))).
  split; [reflexivity|].
  intros y Hy.
  pose proof (H y Hy) as HT.
  pose proof (AnnTyping_regularity _ _ _ HT) as HR.
  pose proof (AnnTyping_AnnCtx _ _ _ HT) as HC.
  assert (HS : AnnTyping (y ~ Co phi0 ++ G0) a_Star a_Star) by (apply An_Star; auto).
  unfold open_tm_wrt_co; simpl.
  fold (open_tm_wrt_co b1 (g_Var_f y)); fold (open_tm_wrt_co B1 (g_Var_f y)).
  eapply An_Conv with (A := open_tm_wrt_co B1 (g_Var_f y)); auto.
  eapply An_EraseEq with (A := a_Star) (B := a_Star); auto.
  - rewrite erase_tm_open_tm_wrt_co, He. reflexivity.
  - apply An_Refl with (A := a_Star); auto.
Qed.

Lemma annotT_app : forall G0 rho b0 P A B a0 A0,
  AnnTyping G0 b0 P -> erase_tm P = a_Pi rho A B -> AnnTyping G0 a0 A0 -> erase_tm A0 = A ->
  exists b1 a1 B1, erase_tm b1 = erase_tm b0 /\ erase_tm a1 = erase_tm a0 /\ erase_tm B1 = B /\
    AnnTyping G0 (a_App b1 rho a1) (open_tm_wrt_tm B1 a1).
Proof.
  intros G0 rho b0 P A B a0 A0 Hb HP Ha HA.
  destruct (ann_pi_shape _ _ _ _ _ _ (AnnTyping_regularity _ _ _ Hb) HP) as (A1 & B1 & HeA1 & HeB1 & HPi).
  destruct (AnnTyping_Pi_inv _ _ _ _ _ HPi) as (_ & HA1 & _).
  destruct (ann_conv _ _ _ (a_Pi rho A1 B1) Hb HPi) as (b1 & Heb1 & Hb1).
  { rewrite HP; simpl; rewrite HeA1, HeB1; reflexivity. }
  destruct (ann_conv _ _ _ A1 Ha HA1) as (a1 & Hea1 & Ha1).
  { rewrite HA, HeA1; reflexivity. }
  exists b1, a1, B1; repeat split; auto.
  eapply An_App; eauto.
Qed.

Lemma annotT_align_diff : forall G0 D g a b A a' b' A' B'',
  AnnDefEq G0 D g a b -> AnnTyping G0 a A -> AnnTyping G0 b A -> AnnTyping G0 a' A' -> AnnTyping G0 b' B'' ->
  erase_tm a = erase_tm a' -> erase_tm b = erase_tm b' -> erase_tm A = erase_tm A' -> erase_tm A' = erase_tm B'' ->
  exists g', AnnDefEq G0 D g' a' b'.
Proof.
  intros. eapply ann_align2; eauto. congruence.
Qed.

(** ---- the induction steps ---- *)

Lemma annot_E_Star : forall (G : context) (c : Ctx G), PC G c -> PT G a_Star a_Star (E_Star G c).
Proof.
  intros G c _. unfold PT, AnnTm. intros G0 Hec Hctx.
  exists a_Star, a_Star. repeat split. apply An_Star; auto.
Qed.

Lemma annot_E_Var : forall (G : context) (x : tmvar) (A : tm) (c : Ctx G), PC G c -> forall b : binds x (Tm A) G, PT G (a_Var_f x) A (E_Var G x A c b).
Proof.
  intros G x A c _ b. unfold PT, AnnTm. intros G0 Hec Hctx. subst G.
  destruct (binds_erase_context_inv _ _ _ b) as (s & Hb & Hs).
  destruct s as [A0 | phi]; simpl in Hs; try discriminate.
  inversion Hs. exists (a_Var_f x), A0. repeat split; auto.
  apply An_Var; auto.
Qed.

Lemma annot_E_Pi : forall (L : atoms) (G : context) (rho : relflag) (A B : tm) (t : forall x : atom, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star),
  (forall (x : atom) (n : x `notin` L), PT (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star (t x n)) -> forall t0 : Typing G A a_Star, PT G A a_Star t0 -> PT G (a_Pi rho A B) a_Star (E_Pi L G rho A B t t0).
Proof.
  intros L G rho A B t IH t0 IH0. unfold PT in *. intros G0 Hec Hctx.
  destruct (annotT_star_conv G0 A Hctx (IH0 G0 Hec Hctx)) as (A0 & HeA & HA0).
  destruct (annotT_bind_tm G0 A0 A G L B a_Star HA0 HeA Hec) as (B1 & T1 & HeB & HeT & HB).
  { intros x Hx G1 H1 H2. apply (IH x Hx G1 H1 H2). }
  destruct (annotT_star_body_tm G0 A0 B1 T1 HeT HB) as (B2 & HeB2 & HB2).
  unfold AnnTm. exists (a_Pi rho A0 B2), a_Star. simpl. rewrite HeA, HeB2, HeB.
  repeat split; auto.
  eapply An_Pi with (L := dom G0); auto.
Qed.

Lemma annot_E_Abs : forall (L : atoms) (G : context) (rho : relflag) (a A B : tm) (t : forall x : atom, x `notin` L -> Typing (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))),
  (forall (x : atom) (n : x `notin` L), PT (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) (t x n)) ->
  forall t0 : Typing G A a_Star, PT G A a_Star t0 -> forall r : forall x : atom, x `notin` L -> RhoCheck rho x (open_tm_wrt_tm a (a_Var_f x)), PT G (a_UAbs rho a) (a_Pi rho A B) (E_Abs L G rho a A B t t0 r).
Proof.
  intros L G rho a A B t IH t0 IH0 r. unfold PT in *. intros G0 Hec Hctx.
  destruct (annotT_star_conv G0 A Hctx (IH0 G0 Hec Hctx)) as (A0 & HeA & HA0).
  destruct (annotT_bind_tm G0 A0 A G L a B HA0 HeA Hec) as (a1 & B1 & Hea & HeB & HB).
  { intros x Hx G1 H1 H2. apply (IH x Hx G1 H1 H2). }
  unfold AnnTm. exists (a_Abs rho A0 a1), (a_Pi rho A0 B1). simpl. rewrite HeA, HeB, Hea.
  repeat split; auto.
  eapply An_Abs with (L := L \u dom G0); auto.
  intros x Hx. rewrite erase_tm_open_tm_wrt_tm. simpl. rewrite Hea. apply r. fsetdec.
Qed.

Lemma annot_E_App : forall (G : context) (b a B A : tm) (t : Typing G b (a_Pi Rel A B)), PT G b (a_Pi Rel A B) t -> forall t0 : Typing G a A, PT G a A t0 -> PT G (a_App b Rel a) (open_tm_wrt_tm B a) (E_App G b a B A t t0).
Proof.
  intros G b a B A t IH t0 IH0. unfold PT in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as (b0 & P & Hb & HP & HbT).
  destruct (IH0 G0 Hec Hctx) as (a0 & A0 & Ha & HA & HaT).
  destruct (annotT_app G0 Rel b0 P A B a0 A0 HbT HP HaT HA) as (b1 & a1 & B1 & H1 & H2 & H3 & H4).
  unfold AnnTm. exists (a_App b1 Rel a1), (open_tm_wrt_tm B1 a1). simpl.
  rewrite H1, erase_tm_open_tm_wrt_tm, H2, H3, Hb, Ha. repeat split; auto.
Qed.

Lemma annot_E_IApp : forall (G : context) (b B a A : tm) (t : Typing G b (a_Pi Irrel A B)), PT G b (a_Pi Irrel A B) t -> forall t0 : Typing G a A, PT G a A t0 -> PT G (a_App b Irrel a_Bullet) (open_tm_wrt_tm B a) (E_IApp G b B a A t t0).
Proof.
  intros G b B a A t IH t0 IH0. unfold PT in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as (b0 & P & Hb & HP & HbT).
  destruct (IH0 G0 Hec Hctx) as (a0 & A0 & Ha & HA & HaT).
  destruct (annotT_app G0 Irrel b0 P A B a0 A0 HbT HP HaT HA) as (b1 & a1 & B1 & H1 & H2 & H3 & H4).
  unfold AnnTm. exists (a_App b1 Irrel a1), (open_tm_wrt_tm B1 a1). simpl.
  rewrite H1, erase_tm_open_tm_wrt_tm, H2, H3, Hb, Ha. repeat split; auto.
Qed.

Lemma annot_E_Conv : forall (G : context) (a B A : tm) (t : Typing G a A), PT G a A t -> forall d : DefEq G (dom G) A B a_Star, PD G (dom G) A B a_Star d -> forall t0 : Typing G B a_Star, PT G B a_Star t0 -> PT G a B (E_Conv G a B A t d t0).
Proof.
  intros G a B A t IH d IHd t0 IH0. unfold PT, PD in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as (a0 & A0 & Ha & HA & HaT).
  destruct (IHd G0 Hec Hctx) as (g & A1 & B1 & T & HA1 & HB1 & HT & Hg & HAT & HBT).
  assert (HS : AnnTyping G0 a_Star a_Star) by (apply An_Star; auto).
  subst G. rewrite dom_erase_context in Hg.
  destruct (ann_retype_defeq G0 (dom G0) g A1 B1 T a_Star Hg HAT HBT HS) as (g' & A2 & B2 & He1 & He2 & Hg' & HA2 & HB2).
  { rewrite HT; reflexivity. }
  destruct (ann_conv G0 a0 A0 A2 HaT HA2) as (a1 & Hea1 & Ha1).
  { rewrite HA, <- HA1, He1; reflexivity. }
  unfold AnnTm. exists (a_Conv a1 g'), B2. simpl. rewrite Hea1, He2, HB1. repeat split; auto.
  eapply An_Conv; eauto.
Qed.

Lemma annot_E_CPi : forall (L : atoms) (G : context) (phi : constraint) (B : tm) (t : forall c : atom, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star),
  (forall (c : atom) (n : c `notin` L), PT (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star (t c n)) -> forall p : PropWff G phi, PW G phi p -> PT G (a_CPi phi B) a_Star (E_CPi L G phi B t p).
Proof.
  intros L G phi B t IH p IHp. unfold PT, PW in *. intros G0 Hec Hctx.
  destruct (IHp G0 Hec Hctx) as (phi0 & Hphi & Hw).
  destruct (annotT_bind_co G0 phi0 phi G L B a_Star Hw Hphi Hec) as (B1 & T1 & HeB & HeT & HB).
  { intros x Hx G1 H1 H2. apply (IH x Hx G1 H1 H2). }
  destruct (annotT_star_body_co G0 phi0 B1 T1 HeT HB) as (B2 & HeB2 & HB2).
  unfold AnnTm. exists (a_CPi phi0 B2), a_Star. simpl. rewrite Hphi, HeB2, HeB.
  repeat split; auto.
  eapply An_CPi with (L := dom G0); auto.
Qed.

Lemma annot_E_CAbs : forall (L : atoms) (G : context) (a : tm) (phi : constraint) (B : tm) (t : forall c : atom, c `notin` L -> Typing (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))),
  (forall (c : atom) (n : c `notin` L), PT (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) (t c n)) -> forall p : PropWff G phi, PW G phi p -> PT G (a_UCAbs a) (a_CPi phi B) (E_CAbs L G a phi B t p).
Proof.
  intros L G a phi B t IH p IHp. unfold PT, PW in *. intros G0 Hec Hctx.
  destruct (IHp G0 Hec Hctx) as (phi0 & Hphi & Hw).
  destruct (annotT_bind_co G0 phi0 phi G L a B Hw Hphi Hec) as (a1 & B1 & Hea & HeB & HB).
  { intros x Hx G1 H1 H2. apply (IH x Hx G1 H1 H2). }
  unfold AnnTm. exists (a_CAbs phi0 a1), (a_CPi phi0 B1). simpl. rewrite Hphi, HeB, Hea.
  repeat split; auto.
  eapply An_CAbs with (L := dom G0); auto.
Qed.

Lemma annot_E_CApp : forall (G : context) (a1 B1 a b A : tm) (t : Typing G a1 (a_CPi (Eq a b A) B1)),
  PT G a1 (a_CPi (Eq a b A) B1) t -> forall d : DefEq G (dom G) a b A, PD G (dom G) a b A d -> PT G (a_CApp a1 g_Triv) (open_tm_wrt_co B1 g_Triv) (E_CApp G a1 B1 a b A t d).
Proof.
  intros G a1 B1 a b A t IH d IHd. unfold PT, PD in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as (a10 & P & Ha1 & HP & HaT).
  destruct (IHd G0 Hec Hctx) as (g & a0 & b0 & A0 & Ha0 & Hb0 & HA0 & Hg & Ha0T & Hb0T).
  subst G. rewrite dom_erase_context in Hg.
  destruct (ann_cpi_shape _ _ _ _ _ (AnnTyping_regularity _ _ _ HaT) HP) as (phi1 & B1' & Hphi1 & HeB1 & HCPi).
  destruct phi1 as [a' b' A']. simpl in Hphi1. inversion Hphi1.
  destruct (AnnTyping_CPi_inv _ _ _ _ HCPi) as (_ & Hwff & _).
  destruct (AnnPropWff_inv _ _ _ _ Hwff) as (B'' & Ha' & Hb' & HeAB).
  destruct (ann_conv _ _ _ (a_CPi (Eq a' b' A') B1') HaT HCPi) as (a11 & Hea11 & Ha11).
  { rewrite HP. simpl. rewrite HeB1, Hphi1. reflexivity. }
  destruct (ann_align2 G0 (dom G0) g a0 b0 A0 a' b' A' B'' Hg Ha0T Hb0T Ha' Hb') as (g' & Hg').
  { congruence. }
  { congruence. }
  { congruence. }
  { congruence. }
  unfold AnnTm. exists (a_CApp a11 g'), (open_tm_wrt_co B1' g'). simpl.
  assert (Hop : open_tm_wrt_co B1 g_Triv = B1) by (rewrite <- HeB1; apply open_tm_wrt_co_erase_tm).
  rewrite Hea11, erase_tm_open_tm_wrt_co, Ha1, HeB1, Hop.
  repeat split; auto.
  eapply An_CApp; eauto.
Qed.

Lemma annotT_FixTy : AnnTyping nil FixTy a_Star.
Proof.
  unfold FixTy.
  eapply An_Pi with (L := empty).
  - intros x Hx.
    assert (HC : AnnCtx (x ~ Tm a_Star ++ nil)).
    { apply AnnCtx_extend_Tm; simpl; auto. apply An_Star; apply An_Empty. }
    assert (HV : AnnTyping (x ~ Tm a_Star ++ nil) (a_Var_f x) a_Star).
    { apply An_Var; auto. }
    assert (Pi1 : AnnTyping (x ~ Tm a_Star ++ nil) (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star).
    { eapply An_Pi with (L := {{x}}); auto.
      intros z Hz. unfold open_tm_wrt_tm; simpl.
      apply An_Var.
      - apply AnnCtx_extend_Tm; simpl; auto.
      - unfold binds; simpl; auto. }
    unfold open_tm_wrt_tm; simpl.
    eapply An_Pi with (L := {{x}}); auto.
    intros y Hy.
    unfold open_tm_wrt_tm; simpl.
    apply An_Var.
    + apply AnnCtx_extend_Tm; simpl; auto.
    + unfold binds; simpl; auto.
  - apply An_Star; apply An_Empty.
Qed.

Lemma annot_E_Fam : forall (G : context) (F : tyfam) (A a : tm) (c : Ctx G), PC G c -> forall (b : binds F (Ax a A) toplevel) (t : Typing nil A a_Star), PT nil A a_Star t -> PT G (a_Fam F) A (E_Fam G F A a c b t).
Proof.
  intros G F A a c _ b t _. unfold PT, AnnTm. intros G0 Hec Hctx.
  destruct (binds_toplevel _ _ _ b) as (HF & Ha & HA). subst F A.
  exists (a_Fam Fix), FixTy. repeat split; auto.
  refine (An_Fam _ _ _ FixDef Hctx _ annotT_FixTy).
  unfold an_toplevel. apply binds_one_3. reflexivity.
  all: reflexivity.
Qed.

Lemma annot_E_Wff : forall (G : context) (a b A : tm) (t : Typing G a A), PT G a A t -> forall t0 : Typing G b A, PT G b A t0 -> forall t1 : Typing G A a_Star, PT G A a_Star t1 -> PW G (Eq a b A) (E_Wff G a b A t t0 t1).
Proof.
  intros G a b A t IH t0 IH0 t1 IH1. unfold PT, PW in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as (a0 & A0 & Ha & HA & HaT).
  destruct (IH0 G0 Hec Hctx) as (b0 & B0 & Hb & HB & HbT).
  unfold AnnWff. exists (Eq a0 b0 A0). simpl. rewrite Ha, Hb, HA. split; auto.
  eapply An_Wff; eauto. congruence.
Qed.

(* ===== module AnnotI ===== *)

Lemma annot_E_PropCong : forall (G : context) (D : available_props) (A1 B1 A A2 B2 : tm) (d : DefEq G D A1 A2 A), PD G D A1 A2 A d -> forall d0 : DefEq G D B1 B2 A, PD G D B1 B2 A d0 -> PI G D (Eq A1 B1 A) (Eq A2 B2 A) (E_PropCong G D A1 B1 A A2 B2 d d0).
Proof.
  intros G D A1 B1 A A2 B2 d IH1 d0 IH2.
  unfold PD, PI, AnnDE, AnnIsoEx in *. intros G0 Hec Hctx.
  destruct (IH1 G0 Hec Hctx) as [g1 [a0 [b0 [T0 [Ha0 [Hb0 [HT0 [Hg1 [Ha Hb]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g2 [c0 [d1 [T1 [Hc0 [Hd1 [HT1 [Hg2 [Hc Hd]]]]]]]]].
  exists (g_EqCong g1 T0 g2), (Eq a0 c0 T0), (Eq b0 d1 T0).
  split; [simpl; congruence|]. split; [simpl; congruence|].
  apply An_PropCong; auto.
  - eapply An_Wff; eauto. congruence.
  - eapply An_Wff; eauto. congruence.
Qed.

Lemma annot_E_IsoConv : forall (G : context) (D : available_props) (A1 A2 A B : tm) (d : DefEq G D A B a_Star),
  PD G D A B a_Star d -> forall p : PropWff G (Eq A1 A2 A), PW G (Eq A1 A2 A) p -> forall p0 : PropWff G (Eq A1 A2 B), PW G (Eq A1 A2 B) p0 -> PI G D (Eq A1 A2 A) (Eq A1 A2 B) (E_IsoConv G D A1 A2 A B d p p0).
Proof.
  intros G D A1 A2 A B d IH p IHp p0 IHp0.
  unfold PD, PW, PI, AnnDE, AnnWff, AnnIsoEx in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as [g [a' [b' [T [Ha [Hb [HT [Hg [Hta Htb]]]]]]]]].
  destruct (IHp G0 Hec Hctx) as [phi0 [Hphi0 Hw0]].
  destruct (IHp0 G0 Hec Hctx) as [phi1 [Hphi1 Hw1]].
  destruct phi0 as [x1 x2 X]. destruct phi1 as [y1 y2 Y].
  simpl in Hphi0, Hphi1. injection Hphi0 as Hx1 Hx2 HX. injection Hphi1 as Hy1 Hy2 HY.
  assert (Hstar : AnnTyping G0 a_Star a_Star) by (apply An_Star; auto).
  destruct (ann_retype_defeq G0 D g a' b' T a_Star Hg Hta Htb Hstar) as [g' [a'' [b'' [Ha'' [Hb'' [Hg' [Hta' Htb']]]]]]].
  { rewrite HT. reflexivity. }
  destruct (AnnPropWff_inv _ _ _ _ Hw0) as [X' [Hx1t [Hx2t HXX]]].
  destruct (AnnPropWff_inv _ _ _ _ Hw1) as [Y' [Hy1t [Hy2t HYY]]].
  pose proof (AnnTyping_regularity _ _ _ Hx1t) as HXs.
  pose proof (AnnTyping_regularity _ _ _ Hy1t) as HYs.
  destruct (ann_align G0 D g' a'' b'' a_Star X Y a_Star Hg' Hta' Htb' HXs HYs) as [g'' Hg''].
  { simpl in *. congruence. }
  { simpl in *. congruence. }
  { reflexivity. }
  exists (g_IsoConv (Eq x1 x2 X) (Eq y1 y2 Y) g''), (Eq x1 x2 X), (Eq y1 y2 Y).
  split; [simpl; congruence|]. split; [simpl; congruence|].
  eapply An_IsoConv; eauto. congruence. congruence.
Qed.

Lemma annot_E_CPiFst : forall (G : context) (D : available_props) (phi1 phi2 : constraint) (B1 B2 : tm) (d : DefEq G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star), PD G D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star d -> PI G D phi1 phi2 (E_CPiFst G D phi1 phi2 B1 B2 d).
Proof.
  intros G D phi1 phi2 B1 B2 d IH.
  unfold PD, PI, AnnDE, AnnIsoEx in *. intros G0 Hec Hctx.
  destruct (IH G0 Hec Hctx) as [g [e1 [e2 [T [He1 [He2 [HT [Hg [Hte1 Hte2]]]]]]]]].
  assert (Hstar : AnnTyping G0 a_Star a_Star) by (apply An_Star; auto).
  destruct (ann_retype_defeq G0 D g e1 e2 T a_Star Hg Hte1 Hte2 Hstar) as [g' [e1' [e2' [He1' [He2' [Hg' [Hte1' Hte2']]]]]]].
  { rewrite HT. reflexivity. }
  destruct (ann_cpi_shape G0 e1' a_Star phi1 B1 Hte1') as [p1 [C1 [Hp1 [HC1 Hs1]]]].
  { congruence. }
  destruct (ann_cpi_shape G0 e2' a_Star phi2 B2 Hte2') as [p2 [C2 [Hp2 [HC2 Hs2]]]].
  { congruence. }
  destruct (ann_align G0 D g' e1' e2' a_Star (a_CPi p1 C1) (a_CPi p2 C2) a_Star Hg' Hte1' Hte2' Hs1 Hs2) as [g'' Hg''].
  { simpl. congruence. }
  { simpl. congruence. }
  { reflexivity. }
  exists (g_CPiFst g''), p1, p2.
  split; auto. split; auto.
  eapply An_CPiFst; eauto.
Qed.

(* ===== module AnnotQ1 ===== *)

(** ** Helper lemmas *)

(** symmetry of a coercion between types (both of type a_Star) *)
Lemma AnnotQ1_sym_star : forall G D g A B, AnnDefEq G D g A B ->
  AnnTyping G A a_Star -> AnnTyping G B a_Star -> exists g', AnnDefEq G D g' B A.
Proof.
  intros G D g A B H HA HB.
  assert (AnnCtx G) by (eapply AnnTyping_AnnCtx; eauto).
  exists (g_Sym g).
  eapply An_Sym with (B := a_Star) (A := a_Star) (g1 := g_Refl a_Star); eauto using An_Star, An_Refl.
Qed.

(** make the right endpoint have the type of the left one *)
Lemma AnnotQ1_fix_right : forall G D g a b A B, AnnDefEq G D g a b ->
  AnnTyping G a A -> AnnTyping G b B -> erase_tm A = erase_tm B ->
  exists g' b', erase_tm b' = erase_tm b /\ AnnDefEq G D g' a b' /\ AnnTyping G b' A.
Proof.
  intros G D g a b A B H Ha Hb He.
  assert (HA : AnnTyping G A a_Star) by (eapply AnnTyping_regularity; eauto).
  assert (HB : AnnTyping G B a_Star) by (eapply AnnTyping_regularity; eauto).
  destruct (ann_conv G b B A Hb HA (eq_sym He)) as [b' [Hb1 Hb2]].
  destruct (ann_refl2 G D b b' B A Hb Hb2 (eq_sym Hb1) (eq_sym He)) as [gr Hgr].
  destruct (ann_refl2 G (dom G) A B a_Star a_Star HA HB He eq_refl) as [g3 Hg3].
  exists (g_Trans g gr), b'. split; [auto|]. split; [|auto].
  eapply An_Trans; eauto.
Qed.

(** transport both endpoints of a coercion along a coercion between their (common) type *)
Lemma AnnotQ1_conv_pair : forall G D g a b A C g', AnnDefEq G D g a b ->
  AnnTyping G a A -> AnnTyping G b A -> AnnDefEq G (dom G) g' A C -> AnnTyping G C a_Star ->
  exists g'', AnnDefEq G D g'' (a_Conv a g') (a_Conv b g') /\
    AnnTyping G (a_Conv a g') C /\ AnnTyping G (a_Conv b g') C.
Proof.
  intros G D g a b A C g' H Ha Hb Hg HC.
  assert (HA : AnnTyping G A a_Star) by (eapply AnnTyping_regularity; eauto).
  assert (Hac : AnnTyping G (a_Conv a g') C) by (eapply An_Conv; eauto).
  assert (Hbc : AnnTyping G (a_Conv b g') C) by (eapply An_Conv; eauto).
  destruct (AnnotQ1_sym_star _ _ _ _ _ Hg HA HC) as [gs Hgs].
  assert (HgA : AnnDefEq G D (g_Refl2 a (a_Conv a g') g') a (a_Conv a g')).
  { eapply An_EraseEq with (A := A) (B := C); simpl; eauto. }
  assert (HgB : AnnDefEq G D (g_Refl2 b (a_Conv b g') g') b (a_Conv b g')).
  { eapply An_EraseEq with (A := A) (B := C); simpl; eauto. }
  assert (HAA : AnnDefEq G (dom G) (g_Refl A) A A) by (eapply An_Refl; eauto).
  exists (g_Trans (g_Sym (g_Refl2 a (a_Conv a g') g')) (g_Trans g (g_Refl2 b (a_Conv b g') g'))).
  split; [|auto].
  eapply An_Trans with (a := a_Conv a g') (a1 := a) (b := a_Conv b g') (A := C) (A1 := A) (g3 := gs).
  - eapply An_Sym with (B := A) (A := C) (g1 := g'); eauto.
  - eapply An_Trans with (a1 := b) (A := A) (A1 := A) (g3 := g_Refl A); eauto.
  - auto.
  - auto.
  - auto.
Qed.

Ltac q1_intro :=
  unfold PT, PW, PI, PD, AnnTm, AnnWff, AnnIsoEx, AnnDE in *; intros G0 Hec Hctx.

(** from an Iso instance with erasures [Eq a b A] and [Eq a' b' A'] *)
Lemma AnnotQ1_iso_inv : forall G0 D g p1 p2 a b A a' b' A',
  AnnIso G0 D g p1 p2 -> erase_constraint p1 = Eq a b A -> erase_constraint p2 = Eq a' b' A' ->
  exists a1 b1 A1 B1 a1p b1p A1p B1p,
    p1 = Eq a1 b1 A1 /\ p2 = Eq a1p b1p A1p /\
    erase_tm a1 = a /\ erase_tm b1 = b /\ erase_tm A1 = A /\
    erase_tm a1p = a' /\ erase_tm b1p = b' /\ erase_tm A1p = A' /\
    AnnTyping G0 a1 A1 /\ AnnTyping G0 b1 B1 /\ erase_tm A1 = erase_tm B1 /\
    AnnTyping G0 a1p A1p /\ AnnTyping G0 b1p B1p /\ erase_tm A1p = erase_tm B1p.
Proof.
  intros G0 D g p1 p2 a b A a' b' A' H H1 H2.
  destruct (AnnIso_regularity _ _ _ _ _ H) as [W1 W2].
  destruct p1 as [a1 b1 A1]; destruct p2 as [a1p b1p A1p]; simpl in H1, H2.
  injection H1; injection H2; intros; subst.
  destruct (AnnPropWff_inv _ _ _ _ W1) as [B1 [? [? ?]]].
  destruct (AnnPropWff_inv _ _ _ _ W2) as [B1p [? [? ?]]].
  exists a1, b1, A1, B1, a1p, b1p, A1p, B1p. repeat split; auto.
Qed.


Lemma annot_E_Assn : forall (G : context) (D : available_props) (a b A : tm) (c : covar) (c0 : Ctx G), PC G c0 -> forall (b0 : binds c (Co (Eq a b A)) G) (i : c `in` D), PD G D a b A (E_Assn G D a b A c c0 b0 i).
Proof.
  intros G D a b A c c0 _ Hb i. q1_intro.
  subst G.
  destruct (binds_erase_context_inv _ _ _ Hb) as [s [Hs He]].
  destruct s as [t | phi0]; simpl in He; [discriminate|].
  destruct phi0 as [a0 b0 A0]; simpl in He.
  injection He; intros; subst.
  pose proof (AnnCtx_binds_Co _ _ _ Hctx Hs) as W.
  destruct (AnnPropWff_inv _ _ _ _ W) as [B0 [Ha [Hbb Hee]]].
  assert (Hg : AnnDefEq G0 D (g_Var_f c) a0 b0) by (eapply An_Assn; eauto).
  destruct (AnnotQ1_fix_right _ _ _ _ _ _ _ Hg Ha Hbb Hee) as [g' [b' [E [H1 H2]]]].
  exists g', a0, b', A0. repeat split; auto.
Qed.

Lemma annot_E_Refl : forall (G : context) (D : available_props) (a A : tm) (t : Typing G a A), PT G a A t -> PD G D a a A (E_Refl G D a A t).
Proof.
  intros G D a A t IH. q1_intro.
  destruct (IH G0 Hec Hctx) as [a0 [A0 [E1 [E2 T]]]].
  exists (g_Refl a0), a0, a0, A0. repeat split; auto. eapply An_Refl; eauto.
Qed.

Lemma annot_E_Sym : forall (G : context) (D : available_props) (a b A : tm) (d : DefEq G D b a A), PD G D b a A d -> PD G D a b A (E_Sym G D a b A d).
Proof.
  intros G D a b A d IH. q1_intro.
  destruct (IH G0 Hec Hctx) as [g [b0 [a0 [A0 [E1 [E2 [E3 [H [T1 T2]]]]]]]]].
  assert (HA : AnnTyping G0 A0 a_Star) by (eapply AnnTyping_regularity; eauto).
  exists (g_Sym g), a0, b0, A0. repeat split; auto.
  eapply An_Sym with (B := A0) (A := A0) (g1 := g_Refl A0); eauto.
  eapply An_Refl; eauto.
Qed.

Lemma annot_E_Trans : forall (G : context) (D : available_props) (a b A a1 : tm) (d : DefEq G D a a1 A), PD G D a a1 A d -> forall d0 : DefEq G D a1 b A, PD G D a1 b A d0 -> PD G D a b A (E_Trans G D a b A a1 d d0).
Proof.
  intros G D a b A a1 d IH1 d0 IH2. q1_intro.
  destruct (IH1 G0 Hec Hctx) as [g1 [a0 [x1 [A0 [E1 [E2 [E3 [H1 [T1 T2]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g2 [x2 [b0 [A0' [F1 [F2 [F3 [H2 [S1 S2]]]]]]]]].
  assert (HA : AnnTyping G0 A0 a_Star) by (eapply AnnTyping_regularity; eauto).
  destruct (ann_conv G0 b0 A0' A0 S2 HA (eq_trans F3 (eq_sym E3))) as [b' [Eb Tb]].
  destruct (ann_align2 G0 D g2 x2 b0 A0' x1 b' A0 A0 H2 S1 S2 T2 Tb) as [g2' H2'].
  { congruence. } { congruence. } { congruence. } { congruence. }
  exists (g_Trans g1 g2'), a0, b', A0. repeat split; try congruence; auto.
  eapply An_Trans with (A := A0) (A1 := A0) (g3 := g_Refl A0); eauto.
  eapply An_Refl; eauto.
Qed.

Lemma annot_E_Beta : forall (G : context) (D : available_props) (a1 a2 B : tm) (t : Typing G a1 B), PT G a1 B t -> forall t0 : Typing G a2 B, PT G a2 B t0 -> forall b : Beta a1 a2, PD G D a1 a2 B (E_Beta G D a1 a2 B t t0 b).
Proof.
  intros G D a1 a2 B t IH1 t0 IH2 bb. q1_intro.
  destruct (IH1 G0 Hec Hctx) as [a0 [B0 [E1 [E2 T1]]]].
  destruct (IH2 G0 Hec Hctx) as [b0 [B0' [F1 [F2 T2]]]].
  assert (Hg : AnnDefEq G0 D (g_Beta a0 b0) a0 b0).
  { eapply An_Beta with (B0 := B0) (B1 := B0'); try congruence; auto; rewrite E1, F1; auto. }
  destruct (AnnotQ1_fix_right _ _ _ _ _ _ _ Hg T1 T2 (eq_trans E2 (eq_sym F2))) as [g' [b' [E [H1 H2]]]].
  exists g', a0, b', B0. repeat split; try congruence; auto.
Qed.

Lemma annot_E_EqConv : forall (G : context) (D : available_props) (a b B A : tm) (d : DefEq G D a b A), PD G D a b A d -> forall d0 : DefEq G (dom G) A B a_Star, PD G (dom G) A B a_Star d0 -> PD G D a b B (E_EqConv G D a b B A d d0).
Proof.
  intros G D a b B A d IH1 d0 IH2. q1_intro.
  destruct (IH1 G0 Hec Hctx) as [g [a0 [b0 [A0 [E1 [E2 [E3 [H1 [T1 T2]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g' [A1 [B1 [T [F1 [F2 [F3 [H2 [S1 S2]]]]]]]]].
  assert (HA : AnnTyping G0 A0 a_Star) by (eapply AnnTyping_regularity; eauto).
  subst G; rewrite dom_erase_context in H2.
  assert (HS : AnnTyping G0 a_Star a_Star) by (apply An_Star; auto).
  destruct (ann_conv G0 B1 T a_Star S2 HS (eq_trans F3 eq_refl)) as [B1p [Eb Tb]].
  destruct (ann_align2 G0 (dom G0) g' A1 B1 T A0 B1p a_Star a_Star H2 S1 S2 HA Tb) as [g'' H3].
  { congruence. } { congruence. } { rewrite F3. reflexivity. } { rewrite F3. reflexivity. }
  destruct (AnnotQ1_conv_pair _ _ _ _ _ _ _ _ H1 T1 T2 H3 Tb) as [gg [K1 [K2 K3]]].
  exists gg, (a_Conv a0 g''), (a_Conv b0 g''), B1p. simpl. repeat split; try congruence; auto.
Qed.

Lemma annot_E_Cast : forall (G : context) (D : available_props) (a' b' A' a b A : tm) (d : DefEq G D a b A), PD G D a b A d -> forall i : Iso G D (Eq a b A) (Eq a' b' A'), PI G D (Eq a b A) (Eq a' b' A') i -> PD G D a' b' A' (E_Cast G D a' b' A' a b A d i).
Proof.
  intros G D a' b' A' a b A d IH1 i IH2. q1_intro.
  destruct (IH1 G0 Hec Hctx) as [g [a0 [b0 [A0 [E1 [E2 [E3 [H1 [T1 T2]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g2 [p1 [p2 [P1 [P2 HI]]]]].
  destruct (AnnotQ1_iso_inv _ _ _ _ _ _ _ _ _ _ _ HI P1 P2)
    as (a1 & b1 & A1 & B1 & a1p & b1p & A1p & B1p & Q1 & Q2 & R1 & R2 & R3 & R4 & R5 & R6 & U1 & U2 & U3 & U4 & U5 & U6).
  subst p1 p2.
  destruct (ann_align2 G0 D g a0 b0 A0 a1 b1 A1 B1 H1 T1 T2 U1 U2) as [g1 Hg1].
  { congruence. } { congruence. } { congruence. } { congruence. }
  assert (Hc : AnnDefEq G0 D (g_Cast g1 g2) a1p b1p).
  { eapply An_Cast with (g1 := g1) (g2 := g2) (a := a1) (a' := b1) (A := A1) (B := A1p); auto. }
  assert (HA1 : AnnTyping G0 A1p a_Star) by (eapply AnnTyping_regularity; eauto).
  assert (HB1 : AnnTyping G0 B1p a_Star) by (eapply AnnTyping_regularity; eauto).
  destruct (AnnotQ1_fix_right _ _ _ _ _ _ _ Hc U4 U5 U6) as [g' [b'' [E [H3 H4]]]].
  exists g', a1p, b'', A1p. repeat split; try congruence; auto.
Qed.

Lemma annot_E_IsoSnd : forall (G : context) (D : available_props) (A A' a b a' b' : tm) (i : Iso G D (Eq a b A) (Eq a' b' A')), PI G D (Eq a b A) (Eq a' b' A') i -> PD G D A A' a_Star (E_IsoSnd G D A A' a b a' b' i).
Proof.
  intros G D A A' a b a' b' i IH. q1_intro.
  destruct (IH G0 Hec Hctx) as [g2 [p1 [p2 [P1 [P2 HI]]]]].
  destruct (AnnotQ1_iso_inv _ _ _ _ _ _ _ _ _ _ _ HI P1 P2)
    as (a1 & b1 & A1 & B1 & a1p & b1p & A1p & B1p & Q1 & Q2 & R1 & R2 & R3 & R4 & R5 & R6 & U1 & U2 & U3 & U4 & U5 & U6).
  subst p1 p2.
  assert (HA1 : AnnTyping G0 A1 a_Star) by (eapply AnnTyping_regularity; eauto).
  assert (HA1p : AnnTyping G0 A1p a_Star) by (eapply AnnTyping_regularity; eauto).
  exists (g_IsoSnd g2), A1, A1p, a_Star. repeat split; auto.
  eapply An_IsoSnd; eauto.
Qed.

(* ===== module AnnotQ2 ===== *)

(** * Helpers for AnnotQ2 *)

Lemma AnnotQ2_star_open_tm : forall x, open_tm_wrt_tm a_Star (a_Var_f x) = a_Star.
Proof. reflexivity. Qed.
Lemma AnnotQ2_star_open_co : forall c, open_tm_wrt_co a_Star (g_Var_f c) = a_Star.
Proof. reflexivity. Qed.

(** closing a star-typed DefEq in a term binder, keeping the exact star type *)
Lemma AnnotQ2_close_star_tm : forall G0 A0 D x g u0 v0, x `notin` dom G0 ->
  AnnDefEq (x ~ Tm A0 ++ G0) D g u0 v0 ->
  AnnTyping (x ~ Tm A0 ++ G0) u0 a_Star -> AnnTyping (x ~ Tm A0 ++ G0) v0 a_Star ->
  exists g' u' v', open_tm_wrt_tm u' (a_Var_f x) = u0 /\ open_tm_wrt_tm v' (a_Var_f x) = v0 /\
    x `notin` fv_tm_tm_tm u' /\ x `notin` fv_tm_tm_tm v' /\
    (forall y, y `notin` dom G0 ->
       AnnDefEq (y ~ Tm A0 ++ G0) D (open_co_wrt_tm g' (a_Var_f y)) (open_tm_wrt_tm u' (a_Var_f y)) (open_tm_wrt_tm v' (a_Var_f y)) /\
       AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm u' (a_Var_f y)) a_Star /\
       AnnTyping (y ~ Tm A0 ++ G0) (open_tm_wrt_tm v' (a_Var_f y)) a_Star).
Proof.
  intros G0 A0 D x g u0 v0 Hx Hd Hu Hv.
  destruct (AnnDefEq_close_tm _ _ _ _ _ _ _ Hd) as (g' & u1 & v1 & E1 & E2 & E3 & F1 & F2 & F3 & Fam).
  destruct (AnnTyping_close_tm _ _ _ _ _ Hu) as (t1 & T1 & Et1 & ET1 & Ft1 & FT1 & Fam1).
  destruct (AnnTyping_close_tm _ _ _ _ _ Hv) as (t2 & T2 & Et2 & ET2 & Ft2 & FT2 & Fam2).
  assert (T1 = a_Star) by (apply (open_tm_wrt_tm_inj T1 a_Star x); [assumption|simpl; fsetdec|rewrite ET1; reflexivity]).
  assert (T2 = a_Star) by (apply (open_tm_wrt_tm_inj T2 a_Star x); [assumption|simpl; fsetdec|rewrite ET2; reflexivity]).
  assert (t1 = u1) by (apply (open_tm_wrt_tm_inj t1 u1 x); [assumption|assumption|rewrite Et1, E2; reflexivity]).
  assert (t2 = v1) by (apply (open_tm_wrt_tm_inj t2 v1 x); [assumption|assumption|rewrite Et2, E3; reflexivity]).
  subst.
  exists g', u1, v1.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros y0 Hy0. split; [apply Fam; assumption|]. split; [apply Fam1; assumption|apply Fam2; assumption].
Qed.

Lemma AnnotQ2_close_star_co : forall G0 p0 D c g u0 v0, c `notin` dom G0 -> c `notin` D ->
  AnnDefEq (c ~ Co p0 ++ G0) D g u0 v0 ->
  AnnTyping (c ~ Co p0 ++ G0) u0 a_Star -> AnnTyping (c ~ Co p0 ++ G0) v0 a_Star ->
  exists g' u' v', open_tm_wrt_co u' (g_Var_f c) = u0 /\ open_tm_wrt_co v' (g_Var_f c) = v0 /\
    c `notin` fv_co_co_tm u' /\ c `notin` fv_co_co_tm v' /\
    (forall y, y `notin` dom G0 ->
       AnnDefEq (y ~ Co p0 ++ G0) D (open_co_wrt_co g' (g_Var_f y)) (open_tm_wrt_co u' (g_Var_f y)) (open_tm_wrt_co v' (g_Var_f y)) /\
       AnnTyping (y ~ Co p0 ++ G0) (open_tm_wrt_co u' (g_Var_f y)) a_Star /\
       AnnTyping (y ~ Co p0 ++ G0) (open_tm_wrt_co v' (g_Var_f y)) a_Star).
Proof.
  intros G0 p0 D c g u0 v0 Hx HD Hd Hu Hv.
  destruct (AnnDefEq_close_co _ _ _ _ _ _ _ Hd) as (g' & u1 & v1 & E1 & E2 & E3 & F1 & F2 & F3 & Fam).
  destruct (AnnTyping_close_co _ _ _ _ _ Hu) as (t1 & T1 & Et1 & ET1 & Ft1 & FT1 & Fam1).
  destruct (AnnTyping_close_co _ _ _ _ _ Hv) as (t2 & T2 & Et2 & ET2 & Ft2 & FT2 & Fam2).
  assert (T1 = a_Star) by (apply (open_tm_wrt_co_inj T1 a_Star c); [assumption|simpl; fsetdec|rewrite ET1; reflexivity]).
  assert (T2 = a_Star) by (apply (open_tm_wrt_co_inj T2 a_Star c); [assumption|simpl; fsetdec|rewrite ET2; reflexivity]).
  assert (t1 = u1) by (apply (open_tm_wrt_co_inj t1 u1 c); [assumption|assumption|rewrite Et1, E2; reflexivity]).
  assert (t2 = v1) by (apply (open_tm_wrt_co_inj t2 v1 c); [assumption|assumption|rewrite Et2, E3; reflexivity]).
  subst.
  exists g', u1, v1.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros y0 Hy0. split; [|split; [apply Fam1; assumption|apply Fam2; assumption]].
  apply Fam; [assumption| |intro; contradiction].
  fsetdec.
Qed.

(** erasure of a closed body *)
Lemma AnnotQ2_erase_body_tm : forall u' x B u0, x `notin` fv_tm_tm_tm u' -> x `notin` fv_tm_tm_tm B ->
  open_tm_wrt_tm u' (a_Var_f x) = u0 -> erase_tm u0 = open_tm_wrt_tm B (a_Var_f x) -> erase_tm u' = B.
Proof.
  intros u' x B u0 H1 H2 E1 E2.
  apply (open_tm_wrt_tm_inj (erase_tm u') B x).
  - pose proof (fv_tm_tm_tm_erase_tm u'). fsetdec.
  - assumption.
  - rewrite <- E2, <- E1. symmetry. apply erase_tm_open_tm_wrt_tm.
Qed.

Lemma AnnotQ2_erase_body_co : forall u' c B u0, c `notin` fv_co_co_tm B ->
  open_tm_wrt_co u' (g_Var_f c) = u0 -> erase_tm u0 = open_tm_wrt_co B (g_Var_f c) -> erase_tm u' = B.
Proof.
  intros u' c B u0 H2 E1 E2.
  apply (open_tm_wrt_co_inj (erase_tm u') B c).
  - pose proof (fv_co_co_tm_erase_tm u'). fsetdec.
  - assumption.
  - rewrite <- E2, <- E1. rewrite erase_tm_open_tm_wrt_co. apply open_tm_wrt_co_erase_tm.
Qed.

(** the third component of the Pi / Abs congruences, term version *)
Lemma AnnotQ2_mk_B3_tm : forall B2 g1 x1, x1 `notin` fv_tm_tm_tm B2 -> x1 `notin` fv_tm_tm_co g1 ->
  lc_co g1 -> lc_tm (open_tm_wrt_tm B2 (a_Var_f x1)) ->
  exists B3, (forall y, open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1))) /\
    fv_tm_tm_tm B3 [<=] fv_tm_tm_tm B2 \u fv_tm_tm_co g1.
Proof.
  intros B2 g1 x1 H1 H2 Hlc1 Hlc2.
  assert (Hlc : lc_tm (open_tm_wrt_tm B2 (a_Conv (a_Var_f x1) (g_Sym g1)))).
  { apply lc_open_tm_wrt_tm with (x := x1); try assumption.
    constructor; [constructor|constructor; assumption]. }
  destruct (tm_close_tm_exists x1 _ Hlc) as (B3 & E & F1 & F2 & F3).
  exists B3. split.
  - intro y.
    rewrite (tm_subst_tm_tm_intro x1 B3 (a_Var_f y) F1 (lc_a_Var_f y)).
    rewrite E.
    rewrite tm_subst_tm_tm_open_tm_wrt_tm by constructor.
    rewrite (tm_subst_tm_tm_fresh_eq _ _ B2 H1).
    f_equal.
    simpl. match goal with |- context [if ?c then _ else _] => destruct c as [|n]; [|exfalso; apply n; reflexivity] end.
    rewrite (tm_subst_tm_co_fresh_eq _ _ g1 H2). reflexivity.
  - pose proof (fv_tm_tm_tm_open_tm_wrt_tm_upper B2 (a_Conv (a_Var_f x1) (g_Sym g1))).
    simpl in H. simpl in F2. fsetdec.
Qed.

Lemma AnnotQ2_mk_B3_co : forall B2 g1 c1, c1 `notin` fv_co_co_tm B2 -> c1 `notin` fv_co_co_co g1 ->
  lc_co g1 -> lc_tm (open_tm_wrt_co B2 (g_Var_f c1)) ->
  exists B3, (forall c, open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) /\
    fv_tm_tm_tm B3 [<=] fv_tm_tm_tm B2 \u fv_tm_tm_co g1 /\
    fv_co_co_tm B3 [<=] fv_co_co_tm B2 \u fv_co_co_co g1.
Proof.
  intros B2 g1 c1 H1 H2 Hlc1 Hlc2.
  assert (Hlc : lc_tm (open_tm_wrt_co B2 (g_Cast (g_Var_f c1) (g_Sym g1)))).
  { apply lc_open_tm_wrt_co with (c := c1); try assumption.
    constructor; [constructor|constructor; assumption]. }
  destruct (co_close_tm_exists c1 _ Hlc) as (B3 & E & F1 & F2 & F3).
  exists B3. split; [|split].
  - intro c.
    rewrite (co_subst_co_tm_intro c1 B3 (g_Var_f c) F1 (lc_g_Var_f c)).
    rewrite E.
    rewrite co_subst_co_tm_open_tm_wrt_co by constructor.
    rewrite (co_subst_co_tm_fresh_eq _ _ B2 H1).
    f_equal.
    simpl. match goal with |- context [if ?c then _ else _] => destruct c as [|n]; [|exfalso; apply n; reflexivity] end.
    rewrite (co_subst_co_co_fresh_eq _ _ g1 H2). reflexivity.
  - pose proof (fv_tm_tm_tm_open_tm_wrt_co_upper B2 (g_Cast (g_Var_f c1) (g_Sym g1))).
    simpl in H. simpl in F2. fsetdec.
  - pose proof (fv_co_co_tm_open_tm_wrt_co_upper B2 (g_Cast (g_Var_f c1) (g_Sym g1))).
    simpl in H. simpl in F3. fsetdec.
Qed.

(** typing of the substituted body (term version) *)
Lemma AnnotQ2_B3_typing_tm : forall G0 D g1 e1 e2 t T y,
  AnnCtx G0 -> AnnDefEq G0 D g1 e1 e2 -> AnnTyping G0 e1 a_Star -> AnnTyping G0 e2 a_Star ->
  (forall x, x `notin` dom G0 -> AnnTyping (x ~ Tm e1 ++ G0) (open_tm_wrt_tm t (a_Var_f x)) (open_tm_wrt_tm T (a_Var_f x))) ->
  y `notin` dom G0 ->
  AnnTyping (y ~ Tm e2 ++ G0) (open_tm_wrt_tm t (a_Conv (a_Var_f y) (g_Sym g1)))
            (open_tm_wrt_tm T (a_Conv (a_Var_f y) (g_Sym g1))).
Proof.
  intros G0 D g1 e1 e2 t T y Hctx Hd He1 He2 Hfam Hy.
  assert (Hctx1 : AnnCtx (y ~ Tm e2 ++ G0)) by (apply AnnCtx_extend_Tm; assumption).
  assert (He1w : AnnTyping (y ~ Tm e2 ++ G0) e1 a_Star) by (apply AnnTyping_weaken_head; assumption).
  assert (He2w : AnnTyping (y ~ Tm e2 ++ G0) e2 a_Star) by (apply AnnTyping_weaken_head; assumption).
  assert (Hdw : AnnDefEq (y ~ Tm e2 ++ G0) (dom (y ~ Tm e2 ++ G0)) g1 e1 e2).
  { apply AnnDefEq_D_dom with (D := D). apply AnnDefEq_weaken_head; assumption. }
  assert (Hconv : AnnTyping (y ~ Tm e2 ++ G0) (a_Conv (a_Var_f y) (g_Sym g1)) e1).
  { eapply An_Conv with (A := e2); [|eapply An_Sym with (A := a_Star) (B := a_Star)|assumption].
    - apply An_Var; [assumption|]. simpl. auto.
    - exact He1w.
    - exact He2w.
    - apply An_Refl with (A := a_Star). constructor; assumption.
    - exact Hdw. }
  pose (L := dom G0 \u {{y}} \u fv_tm_tm_tm t \u fv_tm_tm_tm T).
  pick fresh x for L.
  assert (Hxf : x `notin` fv_tm_tm_tm t) by (unfold L in *; fsetdec).
  assert (Hxg : x `notin` fv_tm_tm_tm T) by (unfold L in *; fsetdec).
  assert (Hxd : x `notin` dom G0) by (unfold L in *; fsetdec).
  assert (Hxy : x `notin` dom (y ~ Tm e2 ++ G0)) by (simpl; unfold L in *; fsetdec).
  assert (Hctx2 : AnnCtx (x ~ Tm e1 ++ y ~ Tm e2 ++ G0)) by (apply AnnCtx_extend_Tm; assumption).
  pose proof (Hfam x Hxd) as Hx.
  pose proof (AnnTyping_weaken (x ~ Tm e1) G0 (y ~ Tm e2) _ _ Hx Hctx2) as Hxw.
  pose proof (AnnTyping_tm_subst nil x e1 (y ~ Tm e2 ++ G0) _ _ _ Hxw Hconv) as Hs.
  simpl in Hs.
  assert (Hlc : lc_tm (a_Conv (a_Var_f y) (g_Sym g1))) by exact (proj1 (AnnTyping_lc _ _ _ Hconv)).
  rewrite <- (tm_subst_tm_tm_intro x t _ Hxf Hlc) in Hs.
  rewrite <- (tm_subst_tm_tm_intro x T _ Hxg Hlc) in Hs.
  exact Hs.
Qed.

(** typing of the substituted body (coercion version) *)
Lemma AnnotQ2_B3_typing_co : forall G0 D g1 p1 p2 t T c,
  AnnIso G0 D g1 p1 p2 ->
  (forall c', c' `notin` dom G0 -> AnnTyping (c' ~ Co p1 ++ G0) (open_tm_wrt_co t (g_Var_f c')) (open_tm_wrt_co T (g_Var_f c'))) ->
  c `notin` dom G0 ->
  AnnTyping (c ~ Co p2 ++ G0) (open_tm_wrt_co t (g_Cast (g_Var_f c) (g_Sym g1)))
            (open_tm_wrt_co T (g_Cast (g_Var_f c) (g_Sym g1))).
Proof.
  intros G0 D g1 p1 p2 t T c Hi Hfam Hc.
  destruct (AnnIso_regularity _ _ _ _ _ Hi) as [Hw1 Hw2].
  destruct p1 as [a b A]. destruct p2 as [a0 a0' A0].
  assert (Hctx : AnnCtx G0) by (eapply AnnPropWff_AnnCtx; exact Hw1).
  assert (Hctx1 : AnnCtx (c ~ Co (Eq a0 a0' A0) ++ G0)) by (apply AnnCtx_extend_Co; assumption).
  assert (Hw1w : AnnPropWff (c ~ Co (Eq a0 a0' A0) ++ G0) (Eq a b A)) by (apply AnnPropWff_weaken_head; assumption).
  assert (Hiw : AnnIso (c ~ Co (Eq a0 a0' A0) ++ G0) (dom (c ~ Co (Eq a0 a0' A0) ++ G0)) g1 (Eq a b A) (Eq a0 a0' A0)).
  { apply AnnIso_D_dom with (D := D). apply AnnIso_weaken_head; assumption. }
  assert (Hg : AnnDefEq (c ~ Co (Eq a0 a0' A0) ++ G0) (dom (c ~ Co (Eq a0 a0' A0) ++ G0))
                 (g_Cast (g_Var_f c) (g_Sym g1)) a b).
  { eapply An_Cast with (a := a0) (a' := a0') (A := A0) (B := A).
    - apply An_Assn with (A := A0); [assumption| |]. 
      + simpl. auto.
      + simpl. fsetdec.
    - apply An_IsoSym. exact Hiw. }
  pose (L := dom G0 \u {{c}} \u fv_co_co_tm t \u fv_co_co_tm T).
  pick fresh c' for L.
  assert (Hxf : c' `notin` fv_co_co_tm t) by (unfold L in *; fsetdec).
  assert (Hxg : c' `notin` fv_co_co_tm T) by (unfold L in *; fsetdec).
  assert (Hxd : c' `notin` dom G0) by (unfold L in *; fsetdec).
  assert (Hxy : c' `notin` dom (c ~ Co (Eq a0 a0' A0) ++ G0)) by (simpl; unfold L in *; fsetdec).
  assert (Hctx2 : AnnCtx (c' ~ Co (Eq a b A) ++ c ~ Co (Eq a0 a0' A0) ++ G0)) by (apply AnnCtx_extend_Co; assumption).
  pose proof (Hfam c' Hxd) as Hx.
  pose proof (AnnTyping_weaken (c' ~ Co (Eq a b A)) G0 (c ~ Co (Eq a0 a0' A0)) _ _ Hx Hctx2) as Hxw.
  pose proof (AnnTyping_co_subst nil c' a b A (c ~ Co (Eq a0 a0' A0) ++ G0) _ _ _ Hxw Hg) as Hs.
  simpl in Hs.
  assert (Hlc : lc_co (g_Cast (g_Var_f c) (g_Sym g1))) by exact (proj1 (AnnDefEq_lc _ _ _ _ _ Hg)).
  rewrite <- (co_subst_co_tm_intro c' t _ Hxf Hlc) in Hs.
  rewrite <- (co_subst_co_tm_intro c' T _ Hxg Hlc) in Hs.
  exact Hs.
Qed.

(** retype the second endpoint of a coercion to the type of the first one *)
Lemma AnnotQ2_conv_end : forall G0 D g a b A A1,
  AnnDefEq G0 D g a b -> AnnTyping G0 a A -> AnnTyping G0 b A1 -> erase_tm A = erase_tm A1 ->
  exists g' b', erase_tm b' = erase_tm b /\ AnnDefEq G0 D g' a b' /\ AnnTyping G0 b' A.
Proof.
  intros G0 D g a b A A1 Hd Ha Hb Hee.
  pose proof (AnnTyping_regularity _ _ _ Ha) as HA.
  pose proof (AnnTyping_regularity _ _ _ Hb) as HA1.
  destruct (ann_conv G0 b A1 A Hb HA (eq_sym Hee)) as (b' & Eb & Hb').
  destruct (ann_refl2 G0 (dom G0) A A1 a_Star a_Star HA HA1 Hee eq_refl) as (g3 & Hg3).
  destruct (ann_refl2 G0 D b b' A1 A Hb Hb' (eq_sym Eb) (eq_sym Hee)) as (g2 & Hg2).
  exists (g_Trans g g2), b'. split; [exact Eb|]. split; [|exact Hb'].
  eapply An_Trans; [exact Hd|exact Hg2|exact Ha|exact Hb|exact Hg3].
Qed.

Lemma AnnotQ2_erase_B3_tm : forall B3 B2' g1 B2,
  (forall y, open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2' (a_Conv (a_Var_f y) (g_Sym g1))) ->
  fv_tm_tm_tm B3 [<=] fv_tm_tm_tm B2' \u fv_tm_tm_co g1 -> erase_tm B2' = B2 -> erase_tm B3 = B2.
Proof.
  intros B3 B2' g1 B2 Heq Hfv Her.
  pick fresh y for (fv_tm_tm_tm B3 \u fv_tm_tm_tm B2).
  apply (open_tm_wrt_tm_inj (erase_tm B3) B2 y).
  - pose proof (fv_tm_tm_tm_erase_tm B3). fsetdec.
  - fsetdec.
  - subst B2.
    pose proof (erase_tm_open_tm_wrt_tm B3 (a_Var_f y)) as H1.
    rewrite Heq in H1. rewrite erase_tm_open_tm_wrt_tm in H1. simpl in H1.
    symmetry. exact H1.
Qed.

Lemma annot_E_PiCong : forall (L : atoms) (G : context) (D : available_props) (rho : relflag) (A1 B1 A2 B2 : tm) (d : DefEq G D A1 A2 a_Star),
  PD G D A1 A2 a_Star d ->
  forall d0 : forall x : atom, x `notin` L -> DefEq (x ~ Tm A1 ++ G) D (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star,
  (forall (x : atom) (n : x `notin` L), PD (x ~ Tm A1 ++ G) D (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) a_Star (d0 x n)) ->
  forall t : Typing G A1 a_Star,
  PT G A1 a_Star t ->
  forall t0 : Typing G (a_Pi rho A1 B1) a_Star,
  PT G (a_Pi rho A1 B1) a_Star t0 -> forall t1 : Typing G (a_Pi rho A2 B2) a_Star, PT G (a_Pi rho A2 B2) a_Star t1 -> PD G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star (E_PiCong L G D rho A1 B1 A2 B2 d d0 t t0 t1).
Proof.
  intros L G D rho A1 B1 A2 B2 d IH1 d0 IH2 t IHt t0 IHt0 t1 IHt1.
  unfold PD, AnnDE in IH1, IH2 |- *.
  intros G0 Hec Hctx.
  destruct (IH1 G0 Hec Hctx) as (g1 & e1 & e2 & T & Ee1 & Ee2 & ET & Hd1 & Ht1 & Ht2).
  assert (Hstar : AnnTyping G0 a_Star a_Star) by (constructor; assumption).
  destruct (ann_retype_defeq G0 D g1 e1 e2 T a_Star Hd1 Ht1 Ht2 Hstar (ltac:(rewrite ET; reflexivity)))
    as (g1' & e1' & e2' & Ee1' & Ee2' & Hd1' & He1' & He2').
  pick fresh x0 for (L \u dom G0 \u fv_tm_tm_tm B1 \u fv_tm_tm_tm B2).
  assert (Hx0d : x0 `notin` dom G0) by fsetdec.
  assert (Hctx0 : AnnCtx (x0 ~ Tm e1' ++ G0)) by (apply AnnCtx_extend_Tm; assumption).
  assert (Hec0 : erase_context (x0 ~ Tm e1' ++ G0) = x0 ~ Tm A1 ++ G)
    by (simpl; rewrite Hec, Ee1', Ee1; reflexivity).
  destruct (IH2 x0 ltac:(fsetdec) (x0 ~ Tm e1' ++ G0) Hec0 Hctx0)
    as (g & u & v & T0 & Eu & Ev & ET0 & Hd & Hu & Hv).
  assert (Hstar0 : AnnTyping (x0 ~ Tm e1' ++ G0) a_Star a_Star) by (constructor; assumption).
  destruct (ann_retype_defeq _ D g u v T0 a_Star Hd Hu Hv Hstar0 (ltac:(rewrite ET0; reflexivity)))
    as (g' & u' & v' & Eu' & Ev' & Hd' & Hu' & Hv').
  destruct (AnnotQ2_close_star_tm G0 e1' D x0 g' u' v' Hx0d Hd' Hu' Hv')
    as (g2 & B1' & B2' & E1 & E2 & Hf1 & Hf2 & Fam).
  assert (EB1 : erase_tm B1' = B1)
    by (eapply AnnotQ2_erase_body_tm; [exact Hf1|fsetdec|exact E1|rewrite Eu', Eu; reflexivity]).
  assert (EB2 : erase_tm B2' = B2)
    by (eapply AnnotQ2_erase_body_tm; [exact Hf2|fsetdec|exact E2|rewrite Ev', Ev; reflexivity]).
  destruct (Fam x0 Hx0d) as (Hdx & Hux & Hvx).
  destruct (AnnTyping_lc _ _ _ Hvx) as [Hlcv _].
  destruct (AnnDefEq_lc _ _ _ _ _ Hd1') as (Hlcg1 & _ & _).
  destruct (AnnDefEq_scope _ _ _ _ _ Hd1') as (Hsc & _).
  assert (Hxg : x0 `notin` fv_tm_tm_co g1') by (intro Hin; apply Hx0d; apply Hsc; exact Hin).
  destruct (AnnotQ2_mk_B3_tm B2' g1' x0 Hf2 Hxg Hlcg1 Hlcv) as (B3 & EB3 & FB3).
  assert (EB3e : erase_tm B3 = B2) by (eapply AnnotQ2_erase_B3_tm; [exact EB3|exact FB3|exact EB2]).
  assert (Hpi1 : AnnTyping G0 (a_Pi rho e1' B1') a_Star).
  { apply An_Pi with (L := dom G0); [|exact He1']. intros x Hx. exact (proj1 (proj2 (Fam x Hx))). }
  assert (Hpi2 : AnnTyping G0 (a_Pi rho e1' B2') a_Star).
  { apply An_Pi with (L := dom G0); [|exact He1']. intros x Hx. exact (proj2 (proj2 (Fam x Hx))). }
  assert (Hpi3 : AnnTyping G0 (a_Pi rho e2' B3) a_Star).
  { apply An_Pi with (L := dom G0); [|exact He2']. intros y Hy. rewrite EB3.
    exact (AnnotQ2_B3_typing_tm G0 D g1' e1' e2' B2' a_Star y Hctx Hd1' He1' He2'
             (fun x Hx => proj2 (proj2 (Fam x Hx))) Hy). }
  exists (g_PiCong rho g1' g2), (a_Pi rho e1' B1'), (a_Pi rho e2' B3), a_Star.
  simpl. rewrite Ee1', Ee2', Ee1, Ee2, EB1, EB3e.
  repeat split; try reflexivity; try exact Hpi1; try exact Hpi3.
  apply An_PiCong with (L := dom G0) (B2 := B2'); try assumption.
  - intros x Hx. exact (proj1 (Fam x Hx)).
  - intros x Hx. apply EB3.
Qed.

Lemma annot_E_AbsCong : forall (L : atoms) (G : context) (D : available_props) (rho : relflag) (b1 b2 A1 B : tm) (d : forall x : atom, x `notin` L -> DefEq (x ~ Tm A1 ++ G) D (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))),
  (forall (x : atom) (n : x `notin` L), PD (x ~ Tm A1 ++ G) D (open_tm_wrt_tm b1 (a_Var_f x)) (open_tm_wrt_tm b2 (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x)) (d x n)) ->
  forall t : Typing G A1 a_Star,
  PT G A1 a_Star t ->
  forall (r : forall x : atom, x `notin` L -> RhoCheck rho x (open_tm_wrt_tm b1 (a_Var_f x))) (r0 : forall x : atom, x `notin` L -> RhoCheck rho x (open_tm_wrt_tm b2 (a_Var_f x))),
  PD G D (a_UAbs rho b1) (a_UAbs rho b2) (a_Pi rho A1 B) (E_AbsCong L G D rho b1 b2 A1 B d t r r0).
Proof.
  intros L G D rho b1 b2 A1 B d IH2 t IHt r r0.
  unfold PD, AnnDE in IH2 |- *. unfold PT, AnnTm in IHt.
  intros G0 Hec Hctx.
  destruct (IHt G0 Hec Hctx) as (e1 & T & Ee1 & ET & Ht).
  assert (Hstar : AnnTyping G0 a_Star a_Star) by (constructor; assumption).
  destruct (ann_conv G0 e1 T a_Star Ht Hstar (ltac:(rewrite ET; reflexivity)))
    as (e1' & Ee1' & He1').
  assert (Hbind : forall x, x `notin` L \u dom G0 -> exists g u0 v0 T0,
       erase_tm u0 = open_tm_wrt_tm b1 (a_Var_f x) /\ erase_tm v0 = open_tm_wrt_tm b2 (a_Var_f x) /\
       erase_tm T0 = open_tm_wrt_tm B (a_Var_f x) /\
       AnnDefEq (x ~ Tm e1' ++ G0) D g u0 v0 /\ AnnTyping (x ~ Tm e1' ++ G0) u0 T0 /\ AnnTyping (x ~ Tm e1' ++ G0) v0 T0).
  { intros x Hx.
    assert (Hctx0 : AnnCtx (x ~ Tm e1' ++ G0)) by (apply AnnCtx_extend_Tm; [assumption|fsetdec]).
    assert (Hec0 : erase_context (x ~ Tm e1' ++ G0) = x ~ Tm A1 ++ G)
      by (simpl; rewrite Hec, Ee1', Ee1; reflexivity).
    destruct (IH2 x ltac:(fsetdec) (x ~ Tm e1' ++ G0) Hec0 Hctx0)
      as (g & u & v & T0 & Eu & Ev & ET0 & Hd & Hu & Hv).
    exists g, u, v, T0. repeat split; assumption. }
  destruct (ann_bind_defeq_tm G0 e1' D b1 b2 B (L \u dom G0) He1' Hbind)
    as (g2 & b1' & b2' & T' & Eb1 & Eb2 & ET' & Fam).
  assert (Hrefl : AnnDefEq G0 D (g_Refl e1') e1' e1') by (apply An_Refl with (A := a_Star); assumption).
  destruct (AnnDefEq_scope _ _ _ _ _ Hrefl) as (Hsc & _).
  pick fresh x1 for (dom G0 \u fv_tm_tm_tm b2' \u fv_tm_tm_tm T').
  assert (Hx1d : x1 `notin` dom G0) by fsetdec.
  destruct (Fam x1 Hx1d) as (Hdx & Hux & Hvx).
  destruct (AnnTyping_lc _ _ _ Hvx) as [Hlcv Hlct].
  destruct (AnnDefEq_lc _ _ _ _ _ Hrefl) as (Hlcg1 & _ & _).
  assert (Hxg : x1 `notin` fv_tm_tm_co (g_Refl e1')) by (intro Hin; apply Hx1d; apply Hsc; exact Hin).
  destruct (AnnotQ2_mk_B3_tm b2' (g_Refl e1') x1 ltac:(fsetdec) Hxg Hlcg1 Hlcv) as (b3 & Eb3 & Fb3).
  destruct (AnnotQ2_mk_B3_tm T' (g_Refl e1') x1 ltac:(fsetdec) Hxg Hlcg1 Hlct) as (T3 & ET3 & FT3).
  assert (Eb3e : erase_tm b3 = b2) by (eapply AnnotQ2_erase_B3_tm; [exact Eb3|exact Fb3|exact Eb2]).
  assert (ET3e : erase_tm T3 = B) by (eapply AnnotQ2_erase_B3_tm; [exact ET3|exact FT3|exact ET']).
  assert (Hrc1 : forall x, x `notin` L \u dom G0 -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b1' (a_Var_f x)))).
  { intros x Hx. rewrite erase_tm_open_tm_wrt_tm. simpl. rewrite Eb1. apply r. fsetdec. }
  assert (Hrc2 : forall x, x `notin` L \u dom G0 -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b2' (a_Var_f x)))).
  { intros x Hx. rewrite erase_tm_open_tm_wrt_tm. simpl. rewrite Eb2. apply r0. fsetdec. }
  assert (Hrc3 : forall x, x `notin` L \u dom G0 -> RhoCheck rho x (erase_tm (open_tm_wrt_tm b3 (a_Var_f x)))).
  { intros x Hx. rewrite erase_tm_open_tm_wrt_tm. simpl. rewrite Eb3e. apply r0. fsetdec. }
  assert (HA : AnnTyping G0 (a_Abs rho e1' b1') (a_Pi rho e1' T')).
  { apply An_Abs with (L := L \u dom G0); [exact He1'| |exact Hrc1].
    intros x Hx. exact (proj1 (proj2 (Fam x ltac:(fsetdec)))). }
  assert (HA2 : AnnTyping G0 (a_Abs rho e1' b2') (a_Pi rho e1' T')).
  { apply An_Abs with (L := L \u dom G0); [exact He1'| |exact Hrc2].
    intros x Hx. exact (proj2 (proj2 (Fam x ltac:(fsetdec)))). }
  assert (HA3 : AnnTyping G0 (a_Abs rho e1' b3) (a_Pi rho e1' T3)).
  { apply An_Abs with (L := L \u dom G0); [exact He1'| |exact Hrc3].
    intros y Hy. rewrite Eb3, ET3.
    exact (AnnotQ2_B3_typing_tm G0 D (g_Refl e1') e1' e1' b2' T' y Hctx Hrefl He1' He1'
             (fun x Hx => proj2 (proj2 (Fam x Hx))) ltac:(fsetdec)). }
  assert (Hcong : AnnDefEq G0 D (g_AbsCong rho (g_Refl e1') g2) (a_Abs rho e1' b1') (a_Abs rho e1' b3)).
  { apply An_AbsCong with (L := L \u dom G0) (b2 := b2') (B := a_Pi rho e1' T'); try assumption.
    - intros x Hx. exact (proj1 (Fam x ltac:(fsetdec))).
    - intros x Hx. apply Eb3. }
  destruct (AnnotQ2_conv_end G0 D _ _ _ _ _ Hcong HA HA3 (ltac:(simpl; rewrite ET', ET3e; reflexivity)))
    as (g' & b'' & Eb'' & Hg' & Hb'').
  exists g', (a_Abs rho e1' b1'), b'', (a_Pi rho e1' T').
  simpl. rewrite Eb1, Ee1', Ee1, ET'.
  repeat split; try assumption; try reflexivity.
  rewrite Eb''. simpl. rewrite Eb3e. reflexivity.
Qed.

Lemma AnnotQ2_erase_B3_co : forall B3 B2' g1 (c : atom),
  (forall c, open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2' (g_Cast (g_Var_f c) (g_Sym g1))) ->
  erase_tm B3 = erase_tm B2'.
Proof.
  intros B3 B2' g1 c Heq.
  pose proof (Heq c) as H. apply (f_equal erase_tm) in H.
  rewrite !erase_tm_open_tm_wrt_co in H. exact H.
Qed.

Lemma annot_E_CPiCong : forall (L : atoms) (G : context) (D : available_props) (phi1 : constraint) (A : tm) (phi2 : constraint) (B : tm) (i : Iso G D phi1 phi2),
  PI G D phi1 phi2 i ->
  forall d : forall c : atom, c `notin` L -> DefEq (c ~ Co phi1 ++ G) D (open_tm_wrt_co A (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) a_Star,
  (forall (c : atom) (n : c `notin` L), PD (c ~ Co phi1 ++ G) D (open_tm_wrt_co A (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) a_Star (d c n)) ->
  forall p : PropWff G phi1,
  PW G phi1 p ->
  forall t : Typing G (a_CPi phi1 A) a_Star, PT G (a_CPi phi1 A) a_Star t -> forall t0 : Typing G (a_CPi phi2 B) a_Star, PT G (a_CPi phi2 B) a_Star t0 -> PD G D (a_CPi phi1 A) (a_CPi phi2 B) a_Star (E_CPiCong L G D phi1 A phi2 B i d p t t0).
Proof.
  intros L G D phi1 A phi2 B i IHi d IH2 p IHp t IHt t0 IHt0.
  unfold PD, AnnDE in IH2 |- *. unfold PI, AnnIsoEx in IHi.
  intros G0 Hec Hctx.
  destruct (IHi G0 Hec Hctx) as (g1 & p1 & p2 & Ep1 & Ep2 & Hi).
  destruct (AnnIso_regularity _ _ _ _ _ Hi) as [Hw1 Hw2].
  pick fresh c0 for (L \u dom G0 \u fv_co_co_tm A \u fv_co_co_tm B \u D).
  assert (Hc0d : c0 `notin` dom G0) by fsetdec.
  assert (Hctx0 : AnnCtx (c0 ~ Co p1 ++ G0)) by (apply AnnCtx_extend_Co; assumption).
  assert (Hec0 : erase_context (c0 ~ Co p1 ++ G0) = c0 ~ Co phi1 ++ G)
    by (simpl; rewrite Hec, Ep1; reflexivity).
  destruct (IH2 c0 ltac:(fsetdec) (c0 ~ Co p1 ++ G0) Hec0 Hctx0)
    as (g & u & v & T0 & Eu & Ev & ET0 & Hd & Hu & Hv).
  assert (Hstar0 : AnnTyping (c0 ~ Co p1 ++ G0) a_Star a_Star) by (constructor; assumption).
  destruct (ann_retype_defeq _ D g u v T0 a_Star Hd Hu Hv Hstar0 (ltac:(rewrite ET0; reflexivity)))
    as (g' & u' & v' & Eu' & Ev' & Hd' & Hu' & Hv').
  destruct (AnnotQ2_close_star_co G0 p1 D c0 g' u' v' Hc0d ltac:(fsetdec) Hd' Hu' Hv')
    as (g3 & A' & B' & E1 & E2 & Hf1 & Hf2 & Fam).
  assert (EA : erase_tm A' = A)
    by (apply (AnnotQ2_erase_body_co A' c0 A u'); [fsetdec|exact E1|rewrite Eu', Eu; reflexivity]).
  assert (EB2 : erase_tm B' = B)
    by (apply (AnnotQ2_erase_body_co B' c0 B v'); [fsetdec|exact E2|rewrite Ev', Ev; reflexivity]).
  destruct (Fam c0 Hc0d) as (Hdx & Hux & Hvx).
  destruct (AnnTyping_lc _ _ _ Hvx) as [Hlcv _].
  destruct (AnnIso_lc _ _ _ _ _ Hi) as (Hlcg1 & _ & _).
  destruct (AnnIso_scope _ _ _ _ _ Hi) as (_ & Hsc & _).
  assert (Hxg : c0 `notin` fv_co_co_co g1) by (intro Hin; apply Hc0d; apply Hsc; exact Hin).
  destruct (AnnotQ2_mk_B3_co B' g1 c0 Hf2 Hxg Hlcg1 Hlcv) as (B3 & EB3 & FB3 & FB3').
  assert (EB3e : erase_tm B3 = B) by (rewrite (AnnotQ2_erase_B3_co B3 B' g1 c0 EB3); exact EB2).
  assert (Hpi1 : AnnTyping G0 (a_CPi p1 A') a_Star).
  { apply An_CPi with (L := dom G0); [exact Hw1|]. intros x Hx. exact (proj1 (proj2 (Fam x Hx))). }
  assert (Hpi2 : AnnTyping G0 (a_CPi p1 B') a_Star).
  { apply An_CPi with (L := dom G0); [exact Hw1|]. intros x Hx. exact (proj2 (proj2 (Fam x Hx))). }
  assert (Hpi3 : AnnTyping G0 (a_CPi p2 B3) a_Star).
  { apply An_CPi with (L := dom G0); [exact Hw2|]. intros y Hy. rewrite EB3.
    exact (AnnotQ2_B3_typing_co G0 D g1 p1 p2 B' a_Star y Hi
             (fun x Hx => proj2 (proj2 (Fam x Hx))) Hy). }
  exists (g_CPiCong g1 g3), (a_CPi p1 A'), (a_CPi p2 B3), a_Star.
  simpl. rewrite Ep1, Ep2, EA, EB3e.
  repeat split; try reflexivity; try exact Hpi1; try exact Hpi3.
  apply An_CPiCong with (L := dom G0) (B2 := B'); try assumption.
  - intros x Hx. exact (proj1 (Fam x Hx)).
  - intros x Hx. apply EB3.
Qed.

Lemma annot_E_CAbsCong : forall (L : atoms) (G : context) (D : available_props) (a b : tm) (phi1 : constraint) (B : tm)
    (d : forall c : atom, c `notin` L -> DefEq (c ~ Co phi1 ++ G) D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))),
  (forall (c : atom) (n : c `notin` L), PD (c ~ Co phi1 ++ G) D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co b (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c)) (d c n)) ->
  forall p : PropWff G phi1, PW G phi1 p -> PD G D (a_UCAbs a) (a_UCAbs b) (a_CPi phi1 B) (E_CAbsCong L G D a b phi1 B d p).
Proof.
  intros L G D a b phi1 B d IH2 p IHp.
  unfold PD, AnnDE in IH2 |- *. unfold PW, AnnWff in IHp.
  intros G0 Hec Hctx.
  destruct (IHp G0 Hec Hctx) as (p0 & Ep0 & Hw0).
  assert (Hbind : forall c, c `notin` L \u dom G0 -> exists g u0 v0 T0,
       erase_tm u0 = open_tm_wrt_co a (g_Var_f c) /\ erase_tm v0 = open_tm_wrt_co b (g_Var_f c) /\
       erase_tm T0 = open_tm_wrt_co B (g_Var_f c) /\
       AnnDefEq (c ~ Co p0 ++ G0) D g u0 v0 /\ AnnTyping (c ~ Co p0 ++ G0) u0 T0 /\ AnnTyping (c ~ Co p0 ++ G0) v0 T0).
  { intros c Hc.
    assert (Hctx0 : AnnCtx (c ~ Co p0 ++ G0)) by (apply AnnCtx_extend_Co; [assumption|fsetdec]).
    assert (Hec0 : erase_context (c ~ Co p0 ++ G0) = c ~ Co phi1 ++ G)
      by (simpl; rewrite Hec, Ep0; reflexivity).
    destruct (IH2 c ltac:(fsetdec) (c ~ Co p0 ++ G0) Hec0 Hctx0)
      as (g & u & v & T0 & Eu & Ev & ET0 & Hd & Hu & Hv).
    exists g, u, v, T0. repeat split; assumption. }
  destruct (ann_bind_defeq_co G0 p0 D a b B (L \u dom G0) Hw0 Hbind)
    as (g3 & a1 & a2 & B1' & Ea1 & Ea2 & EB1' & Fam).
  (* the reflexive isomorphism *)
  destruct p0 as [e f E].
  destruct (AnnPropWff_inv _ _ _ _ Hw0) as (E' & He & Hf & EEE).
  assert (Hiso : AnnIso G0 D (g_EqCong (g_Refl e) E (g_Refl f)) (Eq e f E) (Eq e f E)).
  { apply An_PropCong; try assumption.
    - apply An_Refl with (A := E); assumption.
    - apply An_Refl with (A := E'); assumption. }
  destruct (AnnIso_lc _ _ _ _ _ Hiso) as (Hlcg1 & _ & _).
  destruct (AnnIso_scope _ _ _ _ _ Hiso) as (_ & Hsc & _).
  pick fresh c1 for (dom G0 \u fv_co_co_tm a2 \u fv_co_co_tm B1').
  assert (Hc1d : c1 `notin` dom G0) by fsetdec.
  assert (Hxg : c1 `notin` fv_co_co_co (g_EqCong (g_Refl e) E (g_Refl f))) by (intro Hin; apply Hc1d; apply Hsc; exact Hin).
  destruct (Fam c1 Hc1d) as (Hdx & Hux & Hvx).
  destruct (AnnTyping_lc _ _ _ Hvx) as [Hlcv Hlct].
  destruct (AnnotQ2_mk_B3_co a2 _ c1 ltac:(fsetdec) Hxg Hlcg1 Hlcv) as (a3 & Ea3 & Fa3 & Fa3').
  destruct (AnnotQ2_mk_B3_co B1' _ c1 ltac:(fsetdec) Hxg Hlcg1 Hlct) as (B2' & EB2' & FB2 & FB2').
  assert (Ea3e : erase_tm a3 = b) by (rewrite (AnnotQ2_erase_B3_co a3 a2 _ c1 Ea3); exact Ea2).
  assert (EB2e : erase_tm B2' = erase_tm B1') by (apply (AnnotQ2_erase_B3_co B2' B1' _ c1 EB2')).
  assert (HA : AnnTyping G0 (a_CAbs (Eq e f E) a1) (a_CPi (Eq e f E) B1')).
  { apply An_CAbs with (L := dom G0); [exact Hw0|]. intros x Hx. exact (proj1 (proj2 (Fam x Hx))). }
  assert (HA2 : AnnTyping G0 (a_CAbs (Eq e f E) a2) (a_CPi (Eq e f E) B1')).
  { apply An_CAbs with (L := dom G0); [exact Hw0|]. intros x Hx. exact (proj2 (proj2 (Fam x Hx))). }
  assert (HA3 : AnnTyping G0 (a_CAbs (Eq e f E) a3) (a_CPi (Eq e f E) B2')).
  { apply An_CAbs with (L := dom G0); [exact Hw0|]. intros y Hy. rewrite Ea3, EB2'.
    exact (AnnotQ2_B3_typing_co G0 D _ (Eq e f E) (Eq e f E) a2 B1' y Hiso
             (fun x Hx => proj2 (proj2 (Fam x Hx))) Hy). }
  pose proof (AnnTyping_regularity _ _ _ HA) as HR1.
  pose proof (AnnTyping_regularity _ _ _ HA3) as HR3.
  destruct (ann_refl2 G0 (dom G0) (a_CPi (Eq e f E) B1') (a_CPi (Eq e f E) B2') a_Star a_Star HR1 HR3
              (ltac:(simpl; rewrite EB2e; reflexivity)) eq_refl) as (g4 & Hg4).
  assert (Hcong : AnnDefEq G0 D (g_CAbsCong (g_EqCong (g_Refl e) E (g_Refl f)) g3 g4) (a_CAbs (Eq e f E) a1) (a_CAbs (Eq e f E) a3)).
  { apply An_CAbsCong with (L := dom G0) (a2 := a2) (B1 := B1') (B := a_CPi (Eq e f E) B1') (B2 := B2'); try assumption.
    - intros x Hx. exact (proj1 (Fam x Hx)).
    - intros x Hx. apply Ea3. }
  destruct (AnnotQ2_conv_end G0 D _ _ _ _ _ Hcong HA HA3 (ltac:(simpl; rewrite EB2e; reflexivity)))
    as (g' & b'' & Eb'' & Hg' & Hb'').
  exists g', (a_CAbs (Eq e f E) a1), b'', (a_CPi (Eq e f E) B1').
  simpl. rewrite Ea1, EB1'.
  simpl in Ep0. rewrite Ep0.
  repeat split; try assumption; try reflexivity.
  rewrite Eb''. simpl. rewrite Ea3e. reflexivity.
Qed.

(* ===== module AnnotQ3 ===== *)

(** helpers *)
Lemma AnnotQ3_refl_dom : forall G0 a A, AnnTyping G0 a A -> AnnDefEq G0 (dom G0) (g_Refl A) A A.
Proof.
  intros. eapply An_Refl. eapply AnnTyping_regularity; eauto.
Qed.

Lemma AnnotQ3_trans_refl2 : forall G0 D g a b A A1 b' B' g3 g0,
  AnnDefEq G0 D g a b -> AnnTyping G0 a A -> AnnTyping G0 b A1 -> AnnTyping G0 b' B' ->
  AnnDefEq G0 (dom G0) g3 A A1 -> AnnDefEq G0 (dom G0) g0 A1 B' -> erase_tm b = erase_tm b' ->
  exists g', AnnDefEq G0 D g' a b'.
Proof.
  intros G0 D g a b A A1 b' B' g3 g0 H1 H2 H3 H4 H5 H6 H7.
  exists (g_Trans g (g_Refl2 b b' g0)).
  eapply An_Trans with (A:=A) (A1:=A1) (a1:=b) (g3 := g3); eauto.
  eapply An_EraseEq; eauto.
Qed.

Lemma AnnotQ3_finish : forall G0 D cc x y A0 B0 g3,
  AnnDefEq G0 D cc x y -> AnnTyping G0 x A0 -> AnnTyping G0 y B0 ->
  AnnTyping G0 A0 a_Star -> AnnTyping G0 B0 a_Star -> AnnDefEq G0 (dom G0) g3 A0 B0 ->
  exists g y', erase_tm y' = erase_tm y /\ AnnTyping G0 y' A0 /\ AnnDefEq G0 D g x y'.
Proof.
  intros G0 D cc x y A0 B0 g3 H1 H2 H3 H4 H5 H6.
  assert (Hctx : AnnCtx G0) by (eapply AnnTyping_AnnCtx; eauto).
  assert (Hs : AnnDefEq G0 (dom G0) (g_Sym g3) B0 A0).
  { eapply An_Sym with (B := a_Star) (A := a_Star) (g1 := g_Refl a_Star); eauto.
    eapply An_Refl; apply An_Star; auto. }
  assert (Hy : AnnTyping G0 (a_Conv y (g_Sym g3)) A0) by (eapply An_Conv; eauto).
  destruct (AnnotQ3_trans_refl2 G0 D cc x y A0 B0 (a_Conv y (g_Sym g3)) A0 g3 (g_Sym g3)
    H1 H2 H3 Hy H6 Hs eq_refl) as [g' Hg'].
  exists g', (a_Conv y (g_Sym g3)). repeat split; auto.
Qed.

Lemma AnnotQ3_pi_star : forall G0 D rho A1 B1 A2 B2, AnnCtx G0 ->
  AnnDE G0 D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star ->
  exists g A1' B1' A2' B2', erase_tm A1' = A1 /\ erase_tm B1' = B1 /\ erase_tm A2' = A2 /\ erase_tm B2' = B2 /\
    AnnTyping G0 (a_Pi rho A1' B1') a_Star /\ AnnTyping G0 (a_Pi rho A2' B2') a_Star /\
    AnnDefEq G0 D g (a_Pi rho A1' B1') (a_Pi rho A2' B2').
Proof.
  intros G0 D rho A1 B1 A2 B2 Hctx [g [p [q [T [Hp [Hq [HT [Hg [Hpt Hqt]]]]]]]]].
  destruct (ann_retype_defeq G0 D g p q T a_Star Hg Hpt Hqt (An_Star G0 Hctx) (ltac:(simpl; exact HT)))
    as [g' [p' [q' [Hp' [Hq' [Hg' [Hpt' Hqt']]]]]]].
  destruct (ann_pi_shape G0 p' a_Star rho A1 B1 Hpt' (eq_trans Hp' Hp)) as [A1' [B1' [e1 [e2 Hw1]]]].
  destruct (ann_pi_shape G0 q' a_Star rho A2 B2 Hqt' (eq_trans Hq' Hq)) as [A2' [B2' [e3 [e4 Hw2]]]].
  destruct (ann_align G0 D g' p' q' a_Star (a_Pi rho A1' B1') (a_Pi rho A2' B2') a_Star Hg' Hpt' Hqt' Hw1 Hw2
    (ltac:(simpl; rewrite e1, e2; exact (eq_trans Hp' Hp)))
    (ltac:(simpl; rewrite e3, e4; exact (eq_trans Hq' Hq))) eq_refl) as [g'' Hg''].
  exists g'', A1', B1', A2', B2'. repeat split; auto.
Qed.

Lemma AnnotQ3_cpi_star : forall G0 D phi1 B1 phi2 B2, AnnCtx G0 ->
  AnnDE G0 D (a_CPi phi1 B1) (a_CPi phi2 B2) a_Star ->
  exists g phi1' B1' phi2' B2', erase_constraint phi1' = phi1 /\ erase_tm B1' = B1 /\
    erase_constraint phi2' = phi2 /\ erase_tm B2' = B2 /\
    AnnTyping G0 (a_CPi phi1' B1') a_Star /\ AnnTyping G0 (a_CPi phi2' B2') a_Star /\
    AnnDefEq G0 D g (a_CPi phi1' B1') (a_CPi phi2' B2').
Proof.
  intros G0 D phi1 B1 phi2 B2 Hctx [g [p [q [T [Hp [Hq [HT [Hg [Hpt Hqt]]]]]]]]].
  destruct (ann_retype_defeq G0 D g p q T a_Star Hg Hpt Hqt (An_Star G0 Hctx) (ltac:(simpl; exact HT)))
    as [g' [p' [q' [Hp' [Hq' [Hg' [Hpt' Hqt']]]]]]].
  destruct (ann_cpi_shape G0 p' a_Star phi1 B1 Hpt' (eq_trans Hp' Hp)) as [A1' [B1' [e1 [e2 Hw1]]]].
  destruct (ann_cpi_shape G0 q' a_Star phi2 B2 Hqt' (eq_trans Hq' Hq)) as [A2' [B2' [e3 [e4 Hw2]]]].
  destruct (ann_align G0 D g' p' q' a_Star (a_CPi A1' B1') (a_CPi A2' B2') a_Star Hg' Hpt' Hqt' Hw1 Hw2
    (ltac:(simpl; rewrite e1, e2; exact (eq_trans Hp' Hp)))
    (ltac:(simpl; rewrite e3, e4; exact (eq_trans Hq' Hq))) eq_refl) as [g'' Hg''].
  exists g'', A1', B1', A2', B2'. repeat split; auto.
Qed.

(** align a dom-coercion from an AnnDE to the endpoints of a syntactic Eq wff *)
Lemma AnnotQ3_align_eq : forall G0 D a b A x y X,
  AnnDE G0 D a b A -> AnnPropWff G0 (Eq x y X) ->
  erase_tm x = a -> erase_tm y = b -> erase_tm X = A ->
  exists g, AnnDefEq G0 D g x y.
Proof.
  intros G0 D a b A x y X [g [c1 [c2 [T [Hc1 [Hc2 [HT [Hg [Hct1 Hct2]]]]]]]]] Hw Hx Hy HX.
  destruct (AnnPropWff_inv _ _ _ _ Hw) as [Y [Hx' [Hy' HXY]]].
  eapply ann_align2 with (g := g) (a := c1) (b := c2) (A := T) (A' := X) (B' := Y); eauto.
  - congruence.
  - congruence.
  - congruence.
  - congruence.
Qed.

Lemma annot_E_AppCong : forall (G : context) (D : available_props) (a1 a2 b1 b2 B A : tm) (d : DefEq G D a1 b1 (a_Pi Rel A B)),
  PD G D a1 b1 (a_Pi Rel A B) d -> forall d0 : DefEq G D a2 b2 A, PD G D a2 b2 A d0 -> PD G D (a_App a1 Rel a2) (a_App b1 Rel b2) (open_tm_wrt_tm B a2) (E_AppCong G D a1 a2 b1 b2 B A d d0).
Proof.
  intros G D a1 a2 b1 b2 B A d IH1 d0 IH2 G0 Hec Hctx.
  destruct (IH1 G0 Hec Hctx) as [g1 [e1 [f1 [T [He1 [Hf1 [HT [Hg1 [Het1 Hft1]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g2 [e2 [f2 [T2 [He2 [Hf2 [HT2 [Hg2 [Het2 Hft2]]]]]]]]].
  destruct (ann_pi_shape G0 T a_Star Rel A B (AnnTyping_regularity _ _ _ Het1) HT) as [A1 [B1 [eA [eB HP]]]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ HP) as [_ [HA1 _]].
  destruct (ann_retype_defeq G0 D g1 e1 f1 T (a_Pi Rel A1 B1) Hg1 Het1 Hft1 HP (ltac:(simpl; rewrite eA, eB; exact HT)))
    as [g1' [e1' [f1' [He1' [Hf1' [Hg1' [Het1' Hft1']]]]]]].
  destruct (ann_retype_defeq G0 D g2 e2 f2 T2 A1 Hg2 Het2 Hft2 HA1 (ltac:(congruence)))
    as [g2' [e2' [f2' [He2' [Hf2' [Hg2'' [Het2' Hft2']]]]]]].
  assert (Hx : AnnTyping G0 (a_App e1' Rel e2') (open_tm_wrt_tm B1 e2')) by (eapply An_App; eauto).
  assert (Hy : AnnTyping G0 (a_App f1' Rel f2') (open_tm_wrt_tm B1 f2')) by (eapply An_App; eauto).
  assert (HA0 : AnnTyping G0 (open_tm_wrt_tm B1 e2') a_Star) by (eapply AnnTyping_Pi_open; eauto).
  assert (HB0 : AnnTyping G0 (open_tm_wrt_tm B1 f2') a_Star) by (eapply AnnTyping_Pi_open; eauto).
  assert (Hg3 : AnnDefEq G0 (dom G0) (g_PiSnd (g_Refl (a_Pi Rel A1 B1)) g2') (open_tm_wrt_tm B1 e2') (open_tm_wrt_tm B1 f2')).
  { eapply An_PiSnd with (A1 := A1) (A2 := A1); eauto.
    - eapply An_Refl; eauto.
    - eapply AnnDefEq_D_dom; eauto. }
  assert (Hcc : AnnDefEq G0 D (g_AppCong g1' Rel g2') (a_App e1' Rel e2') (a_App f1' Rel f2')).
  { eapply An_AppCong; eauto. }
  destruct (AnnotQ3_finish G0 D _ _ _ _ _ _ Hcc Hx Hy HA0 HB0 Hg3) as [g [y' [Hy1 [Hy2 Hy3]]]].
  exists g, (a_App e1' Rel e2'), y', (open_tm_wrt_tm B1 e2').
  repeat split; auto.
  - simpl. rewrite He1', He1, He2', He2. reflexivity.
  - rewrite Hy1. simpl. rewrite Hf1', Hf1, Hf2', Hf2. reflexivity.
  - rewrite erase_tm_open_tm_wrt_tm. rewrite eB, He2', He2. reflexivity.
Qed.

Lemma annot_E_IAppCong : forall (G : context) (D : available_props) (a1 b1 B a A : tm) (d : DefEq G D a1 b1 (a_Pi Irrel A B)),
  PD G D a1 b1 (a_Pi Irrel A B) d -> forall t : Typing G a A, PT G a A t -> PD G D (a_App a1 Irrel a_Bullet) (a_App b1 Irrel a_Bullet) (open_tm_wrt_tm B a) (E_IAppCong G D a1 b1 B a A d t).
Proof.
  intros G D a1 b1 B a A d IH1 t IH2 G0 Hec Hctx.
  destruct (IH1 G0 Hec Hctx) as [g1 [e1 [f1 [T [He1 [Hf1 [HT [Hg1 [Het1 Hft1]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [e [T2 [He [HT2 Het]]]].
  destruct (ann_pi_shape G0 T a_Star Irrel A B (AnnTyping_regularity _ _ _ Het1) HT) as [A1 [B1 [eA [eB HP]]]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ HP) as [_ [HA1 _]].
  destruct (ann_retype_defeq G0 D g1 e1 f1 T (a_Pi Irrel A1 B1) Hg1 Het1 Hft1 HP (ltac:(simpl; rewrite eA, eB; exact HT)))
    as [g1' [e1' [f1' [He1' [Hf1' [Hg1' [Het1' Hft1']]]]]]].
  destruct (ann_conv G0 e T2 A1 Het HA1 (ltac:(congruence))) as [e' [He' Het']].
  assert (Hx : AnnTyping G0 (a_App e1' Irrel e') (open_tm_wrt_tm B1 e')) by (eapply An_App; eauto).
  assert (Hy : AnnTyping G0 (a_App f1' Irrel e') (open_tm_wrt_tm B1 e')) by (eapply An_App; eauto).
  assert (HA0 : AnnTyping G0 (open_tm_wrt_tm B1 e') a_Star) by (eapply AnnTyping_Pi_open; eauto).
  exists (g_AppCong g1' Irrel (g_Refl e')), (a_App e1' Irrel e'), (a_App f1' Irrel e'), (open_tm_wrt_tm B1 e').
  repeat split; auto.
  - simpl. rewrite He1', He1. reflexivity.
  - simpl. rewrite Hf1', Hf1. reflexivity.
  - rewrite erase_tm_open_tm_wrt_tm. rewrite eB, He', He. reflexivity.
  - eapply An_AppCong with (A := open_tm_wrt_tm B1 e') (B := open_tm_wrt_tm B1 e'); eauto.
    + eapply An_Refl; eauto.
    + eapply AnnotQ3_refl_dom; eauto.
Qed.

Lemma annot_E_CAppCong : forall (G : context) (D : available_props) (a1 b1 B a b A : tm) (d : DefEq G D a1 b1 (a_CPi (Eq a b A) B)),
  PD G D a1 b1 (a_CPi (Eq a b A) B) d -> forall d0 : DefEq G (dom G) a b A, PD G (dom G) a b A d0 -> PD G D (a_CApp a1 g_Triv) (a_CApp b1 g_Triv) (open_tm_wrt_co B g_Triv) (E_CAppCong G D a1 b1 B a b A d d0).
Proof.
  intros G D a1 b1 B a b A d IH1 d0 IH2 G0 Hec Hctx.
  destruct (IH1 G0 Hec Hctx) as [g1 [e1 [f1 [T [He1 [Hf1 [HT [Hg1 [Het1 Hft1]]]]]]]]].
  assert (Hd : dom G = dom G0) by (rewrite <- Hec; apply dom_erase_context).
  pose proof (IH2 G0 Hec Hctx) as H2. rewrite Hd in H2.
  destruct (ann_cpi_shape G0 T a_Star (Eq a b A) B (AnnTyping_regularity _ _ _ Het1) HT) as [phi [B1 [ephi [eB HP]]]].
  destruct phi as [x y X]. simpl in ephi. injection ephi as ex ey eX.
  destruct (AnnTyping_CPi_inv _ _ _ _ HP) as [_ [Hwff _]].
  destruct (ann_retype_defeq G0 D g1 e1 f1 T (a_CPi (Eq x y X) B1) Hg1 Het1 Hft1 HP (ltac:(simpl; rewrite ex, ey, eX, eB; exact HT)))
    as [g1' [e1' [f1' [He1' [Hf1' [Hg1' [Het1' Hft1']]]]]]].
  destruct (AnnotQ3_align_eq G0 (dom G0) a b A x y X H2 Hwff ex ey eX) as [g3 Hg3].
  assert (Hx : AnnTyping G0 (a_CApp e1' g3) (open_tm_wrt_co B1 g3)) by (eapply An_CApp; eauto).
  assert (Hy : AnnTyping G0 (a_CApp f1' g3) (open_tm_wrt_co B1 g3)) by (eapply An_CApp; eauto).
  assert (HA0 : AnnTyping G0 (open_tm_wrt_co B1 g3) a_Star) by (eapply AnnTyping_CPi_open; eauto).
  exists (g_CAppCong g1' g3 g3), (a_CApp e1' g3), (a_CApp f1' g3), (open_tm_wrt_co B1 g3).
  repeat split; auto.
  - simpl. rewrite He1', He1. reflexivity.
  - simpl. rewrite Hf1', Hf1. reflexivity.
  - rewrite erase_tm_open_tm_wrt_co, <- eB, open_tm_wrt_co_erase_tm. reflexivity.
  - eapply An_CAppCong with (A := open_tm_wrt_co B1 g3) (B := open_tm_wrt_co B1 g3); eauto.
    eapply AnnotQ3_refl_dom; eauto.
Qed.

Lemma annot_E_PiFst : forall (G : context) (D : available_props) (A1 A2 : tm) (rho : relflag) (B1 B2 : tm) (d : DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star), PD G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star d -> PD G D A1 A2 a_Star (E_PiFst G D A1 A2 rho B1 B2 d).
Proof.
  intros G D A1 A2 rho B1 B2 d IH G0 Hec Hctx.
  destruct (AnnotQ3_pi_star G0 D rho A1 B1 A2 B2 Hctx (IH G0 Hec Hctx)) as [g [A1' [B1' [A2' [B2' [e1 [e2 [e3 [e4 [W1 [W2 Hg]]]]]]]]]]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ W1) as [_ [H1 _]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ W2) as [_ [H2 _]].
  exists (g_PiFst g), A1', A2', a_Star. repeat split; auto.
  eapply An_PiFst; eauto.
Qed.

Lemma annot_E_PiSnd : forall (G : context) (D : available_props) (B1 a1 B2 a2 : tm) (rho : relflag) (A1 A2 : tm) (d : DefEq G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star),
  PD G D (a_Pi rho A1 B1) (a_Pi rho A2 B2) a_Star d -> forall d0 : DefEq G D a1 a2 A1, PD G D a1 a2 A1 d0 -> PD G D (open_tm_wrt_tm B1 a1) (open_tm_wrt_tm B2 a2) a_Star (E_PiSnd G D B1 a1 B2 a2 rho A1 A2 d d0).
Proof.
  intros G D B1 a1 B2 a2 rho A1 A2 d IH1 d0 IH2 G0 Hec Hctx.
  destruct (AnnotQ3_pi_star G0 D rho A1 B1 A2 B2 Hctx (IH1 G0 Hec Hctx)) as [g1 [A1' [B1' [A2' [B2' [e1 [e2 [e3 [e4 [W1 [W2 Hg1]]]]]]]]]]].
  destruct (IH2 G0 Hec Hctx) as [g2 [c1 [c2 [T [Hc1 [Hc2 [HT [Hg2 [Hct1 Hct2]]]]]]]]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ W1) as [_ [HA1 _]].
  destruct (AnnTyping_Pi_inv _ _ _ _ _ W2) as [_ [HA2 _]].
  destruct (ann_conv G0 c1 T A1' Hct1 HA1 (ltac:(congruence))) as [c1' [Hc1' Hct1']].
  destruct (ann_conv G0 c2 T A1' Hct2 HA1 (ltac:(congruence))) as [c2' [Hc2' Hct2']].
  destruct (ann_align G0 D g2 c1 c2 T c1' c2' A1' Hg2 Hct1 Hct2 Hct1' Hct2' (eq_sym Hc1') (eq_sym Hc2') (ltac:(congruence)))
    as [g2' Hg2'].
  assert (Hdom : AnnDefEq G0 (dom G0) (g_PiFst g1) A1' A2').
  { apply AnnDefEq_D_dom with (D := D). eapply An_PiFst; eauto. }
  assert (Hcv : AnnTyping G0 (a_Conv c2' (g_PiFst g1)) A2') by (eapply An_Conv; eauto).
  destruct (AnnotQ3_trans_refl2 G0 D g2' c1' c2' A1' A1' (a_Conv c2' (g_PiFst g1)) A2' (g_Refl A1') (g_PiFst g1)
    Hg2' Hct1' Hct2' Hcv (AnnotQ3_refl_dom _ _ _ Hct1') Hdom eq_refl) as [g2'' Hg2''].
  exists (g_PiSnd g1 g2''), (open_tm_wrt_tm B1' c1'), (open_tm_wrt_tm B2' (a_Conv c2' (g_PiFst g1))), a_Star.
  repeat split; auto.
  - rewrite erase_tm_open_tm_wrt_tm, e2, Hc1', Hc1. reflexivity.
  - rewrite erase_tm_open_tm_wrt_tm, e4. simpl. rewrite Hc2', Hc2. reflexivity.
  - eapply An_PiSnd; eauto.
  - eapply AnnTyping_Pi_open; eauto.
  - eapply AnnTyping_Pi_open; eauto.
Qed.

Lemma annot_E_CPiSnd : forall (G : context) (D : available_props) (B1 B2 a1 a2 A a1' a2' A' : tm) (d : DefEq G D (a_CPi (Eq a1 a2 A) B1) (a_CPi (Eq a1' a2' A') B2) a_Star),
  PD G D (a_CPi (Eq a1 a2 A) B1) (a_CPi (Eq a1' a2' A') B2) a_Star d ->
  forall d0 : DefEq G (dom G) a1 a2 A,
  PD G (dom G) a1 a2 A d0 -> forall d1 : DefEq G (dom G) a1' a2' A', PD G (dom G) a1' a2' A' d1 -> PD G D (open_tm_wrt_co B1 g_Triv) (open_tm_wrt_co B2 g_Triv) a_Star (E_CPiSnd G D B1 B2 a1 a2 A a1' a2' A' d d0 d1).
Proof.
  intros G D B1 B2 a1 a2 A a1' a2' A' d IH1 d0 IH2 d1 IH3 G0 Hec Hctx.
  assert (Hd : dom G = dom G0) by (rewrite <- Hec; apply dom_erase_context).
  pose proof (IH2 G0 Hec Hctx) as H2. rewrite Hd in H2.
  pose proof (IH3 G0 Hec Hctx) as H3. rewrite Hd in H3.
  destruct (AnnotQ3_cpi_star G0 D _ B1 _ B2 Hctx (IH1 G0 Hec Hctx)) as [g1 [phi1 [B1' [phi2 [B2' [e1 [e2 [e3 [e4 [W1 [W2 Hg1]]]]]]]]]]].
  destruct phi1 as [x1 y1 X1]. destruct phi2 as [x2 y2 X2]. simpl in e1, e3.
  injection e1 as ex1 ey1 eX1. injection e3 as ex2 ey2 eX2.
  destruct (AnnTyping_CPi_inv _ _ _ _ W1) as [_ [Hw1 _]].
  destruct (AnnTyping_CPi_inv _ _ _ _ W2) as [_ [Hw2 _]].
  destruct (AnnotQ3_align_eq G0 (dom G0) a1 a2 A x1 y1 X1 H2 Hw1 ex1 ey1 eX1) as [g2 Hg2].
  destruct (AnnotQ3_align_eq G0 (dom G0) a1' a2' A' x2 y2 X2 H3 Hw2 ex2 ey2 eX2) as [g3 Hg3].
  exists (g_CPiSnd g1 g2 g3), (open_tm_wrt_co B1' g2), (open_tm_wrt_co B2' g3), a_Star.
  repeat split; auto.
  - rewrite erase_tm_open_tm_wrt_co, <- e2, open_tm_wrt_co_erase_tm. reflexivity.
  - rewrite erase_tm_open_tm_wrt_co, <- e4, open_tm_wrt_co_erase_tm. reflexivity.
  - eapply An_CPiSnd; eauto.
  - eapply AnnTyping_CPi_open; eauto.
  - eapply AnnTyping_CPi_open; eauto.
Qed.

(* ===== module Annot ===== *)

Lemma annot_ctx_Empty : PC nil E_Empty.
Proof. exact I. Qed.
Lemma annot_ctx_ConsTm : forall (G : context) (x : tmvar) (A : tm) (c : Ctx G), PC G c -> forall t : Typing G A a_Star, PT G A a_Star t -> forall n : x `notin` dom G, PC (x ~ Tm A ++ G) (E_ConsTm G x A c t n).
Proof. intros; exact I. Qed.
Lemma annot_ctx_ConsCo : forall (G : context) (c : covar) (phi : constraint) (c0 : Ctx G), PC G c0 -> forall p : PropWff G phi, PW G phi p -> forall n : c `notin` dom G, PC (c ~ Co phi ++ G) (E_ConsCo G c phi c0 p n).
Proof. intros; exact I. Qed.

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
  pose proof (Typing_mutind PT PW PI PD PC
    annot_E_Star annot_E_Var annot_E_Pi annot_E_Abs annot_E_App annot_E_IApp annot_E_Conv
    annot_E_CPi annot_E_CAbs annot_E_CApp annot_E_Fam annot_E_Wff
    annot_E_PropCong annot_E_IsoConv annot_E_CPiFst
    annot_E_Assn annot_E_Refl annot_E_Sym annot_E_Trans annot_E_Beta annot_E_PiCong annot_E_AbsCong
    annot_E_AppCong annot_E_IAppCong annot_E_PiFst annot_E_PiSnd annot_E_CPiCong annot_E_CAbsCong
    annot_E_CAppCong annot_E_CPiSnd annot_E_Cast annot_E_EqConv annot_E_IsoSnd
    annot_ctx_Empty annot_ctx_ConsTm annot_ctx_ConsCo) as H.
  destruct H as [HT [HW [HI [HD _]]]].
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros G a A h G0 e c. exact (HT G a A h G0 e c).
  - intros G phi h G0 e c. exact (HW G phi h G0 e c).
  - intros G D p1 p2 h G0 e c. exact (HI G D p1 p2 h G0 e c).
  - intros G D a b A h G0 e c. exact (HD G D a b A h G0 e c).
  - intros; exact I.
Qed.

