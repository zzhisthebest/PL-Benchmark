Require Import Language.
From Stdlib Require Import Arith Lia.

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

(* ===== Infra1.v ===== *)

Scheme tm_ind' := Induction for tm Sort Prop
  with brs_ind' := Induction for brs Sort Prop
  with co_ind' := Induction for co Sort Prop
  with constraint_ind' := Induction for constraint Sort Prop.
Combined Scheme tm_brs_co_constraint_mutind from tm_ind', brs_ind', co_ind', constraint_ind'.

Fixpoint fvc_tm  (t:tm) {struct t} : vars :=
  match t with
  | a_Star => {}
  | (a_Var_b a0) => {}
  | (a_Var_f a0) => {}
  | (a_Abs a0 a1 a2) => (fvc_tm a1) \u (fvc_tm a2)
  | (a_UAbs a0 a1) => (fvc_tm a1)
  | (a_App a0 a1 a2) => (fvc_tm a0) \u (fvc_tm a2)
  | (a_Fam a0) => {}
  | (a_Const a0) => {}
  | (a_Pi a0 a1 a2) => (fvc_tm a1) \u (fvc_tm a2)
  | (a_Conv a0 a1) => (fvc_tm a0) \u (fvc_co a1)
  | (a_CPi a0 a1) => (fvc_constraint a0) \u (fvc_tm a1)
  | (a_CAbs a0 a1) => (fvc_constraint a0) \u (fvc_tm a1)
  | (a_UCAbs a0) => (fvc_tm a0)
  | (a_CApp a0 a1) => (fvc_tm a0) \u (fvc_co a1)
  | a_Bullet => {}
  | (a_DataCon a0) => {}
  | (a_Case a0 a1) => (fvc_tm a0) \u (fvc_brs a1)
  end
with fvc_brs  (t:brs) {struct t} : vars :=
  match t with
  | br_None => {}
  | (br_One a0 a1 a2) => (fvc_tm a1) \u (fvc_brs a2)
  end
with fvc_co  (t:co) {struct t} : vars :=
  match t with
  | g_Triv => {}
  | (g_Var_b a0) => {}
  | (g_Var_f a0) => {{ a0 }}
  | (g_Beta a0 a1) => (fvc_tm a0) \u (fvc_tm a1)
  | (g_Refl a0) => (fvc_tm a0)
  | (g_Refl2 a0 a1 a2) => (fvc_tm a0) \u (fvc_tm a1) \u (fvc_co a2)
  | (g_Sym a0) => (fvc_co a0)
  | (g_Trans a0 a1) => (fvc_co a0) \u (fvc_co a1)
  | (g_PiCong a0 a1 a2) => (fvc_co a1) \u (fvc_co a2)
  | (g_AbsCong a0 a1 a2) => (fvc_co a1) \u (fvc_co a2)
  | (g_AppCong a0 a1 a2) => (fvc_co a0) \u (fvc_co a2)
  | (g_PiFst a0) => (fvc_co a0)
  | (g_CPiFst a0) => (fvc_co a0)
  | (g_IsoSnd a0) => (fvc_co a0)
  | (g_PiSnd a0 a1) => (fvc_co a0) \u (fvc_co a1)
  | (g_CPiCong a0 a1) => (fvc_co a0) \u (fvc_co a1)
  | (g_CAbsCong a0 a1 a2) => (fvc_co a0) \u (fvc_co a1) \u (fvc_co a2)
  | (g_CAppCong a0 a1 a2) => (fvc_co a0) \u (fvc_co a1) \u (fvc_co a2)
  | (g_CPiSnd a0 a1 a2) => (fvc_co a0) \u (fvc_co a1) \u (fvc_co a2)
  | (g_Cast a0 a1) => (fvc_co a0) \u (fvc_co a1)
  | (g_EqCong a0 a1 a2) => (fvc_co a0) \u (fvc_tm a1) \u (fvc_co a2)
  | (g_IsoConv a0 a1 a2) => (fvc_constraint a0) \u (fvc_constraint a1) \u (fvc_co a2)
  | (g_Eta a0) => (fvc_tm a0)
  | (g_Left a0 a1) => (fvc_co a0) \u (fvc_co a1)
  | (g_Right a0 a1) => (fvc_co a0) \u (fvc_co a1)
  end
with fvc_constraint  (t:constraint) {struct t} : vars :=
  match t with
  | (Eq a0 a1 a2) => (fvc_tm a0) \u (fvc_tm a1) \u (fvc_tm a2)
  end
.

Fixpoint tsub_tm (x:var) (b:tm) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b a0) => (a_Var_b a0)
  | (a_Var_f a0) => if (a0 == x) then b else (a_Var_f a0)
  | (a_Abs a0 a1 a2) => (a_Abs a0 (tsub_tm x b a1) (tsub_tm x b a2))
  | (a_UAbs a0 a1) => (a_UAbs a0 (tsub_tm x b a1))
  | (a_App a0 a1 a2) => (a_App (tsub_tm x b a0) a1 (tsub_tm x b a2))
  | (a_Fam a0) => (a_Fam a0)
  | (a_Const a0) => (a_Const a0)
  | (a_Pi a0 a1 a2) => (a_Pi a0 (tsub_tm x b a1) (tsub_tm x b a2))
  | (a_Conv a0 a1) => (a_Conv (tsub_tm x b a0) (tsub_co x b a1))
  | (a_CPi a0 a1) => (a_CPi (tsub_constraint x b a0) (tsub_tm x b a1))
  | (a_CAbs a0 a1) => (a_CAbs (tsub_constraint x b a0) (tsub_tm x b a1))
  | (a_UCAbs a0) => (a_UCAbs (tsub_tm x b a0))
  | (a_CApp a0 a1) => (a_CApp (tsub_tm x b a0) (tsub_co x b a1))
  | a_Bullet => a_Bullet
  | (a_DataCon a0) => (a_DataCon a0)
  | (a_Case a0 a1) => (a_Case (tsub_tm x b a0) (tsub_brs x b a1))
  end
with tsub_brs (x:var) (b:tm) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One a0 a1 a2) => (br_One a0 (tsub_tm x b a1) (tsub_brs x b a2))
  end
with tsub_co (x:var) (b:tm) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b a0) => (g_Var_b a0)
  | (g_Var_f a0) => (g_Var_f a0)
  | (g_Beta a0 a1) => (g_Beta (tsub_tm x b a0) (tsub_tm x b a1))
  | (g_Refl a0) => (g_Refl (tsub_tm x b a0))
  | (g_Refl2 a0 a1 a2) => (g_Refl2 (tsub_tm x b a0) (tsub_tm x b a1) (tsub_co x b a2))
  | (g_Sym a0) => (g_Sym (tsub_co x b a0))
  | (g_Trans a0 a1) => (g_Trans (tsub_co x b a0) (tsub_co x b a1))
  | (g_PiCong a0 a1 a2) => (g_PiCong a0 (tsub_co x b a1) (tsub_co x b a2))
  | (g_AbsCong a0 a1 a2) => (g_AbsCong a0 (tsub_co x b a1) (tsub_co x b a2))
  | (g_AppCong a0 a1 a2) => (g_AppCong (tsub_co x b a0) a1 (tsub_co x b a2))
  | (g_PiFst a0) => (g_PiFst (tsub_co x b a0))
  | (g_CPiFst a0) => (g_CPiFst (tsub_co x b a0))
  | (g_IsoSnd a0) => (g_IsoSnd (tsub_co x b a0))
  | (g_PiSnd a0 a1) => (g_PiSnd (tsub_co x b a0) (tsub_co x b a1))
  | (g_CPiCong a0 a1) => (g_CPiCong (tsub_co x b a0) (tsub_co x b a1))
  | (g_CAbsCong a0 a1 a2) => (g_CAbsCong (tsub_co x b a0) (tsub_co x b a1) (tsub_co x b a2))
  | (g_CAppCong a0 a1 a2) => (g_CAppCong (tsub_co x b a0) (tsub_co x b a1) (tsub_co x b a2))
  | (g_CPiSnd a0 a1 a2) => (g_CPiSnd (tsub_co x b a0) (tsub_co x b a1) (tsub_co x b a2))
  | (g_Cast a0 a1) => (g_Cast (tsub_co x b a0) (tsub_co x b a1))
  | (g_EqCong a0 a1 a2) => (g_EqCong (tsub_co x b a0) (tsub_tm x b a1) (tsub_co x b a2))
  | (g_IsoConv a0 a1 a2) => (g_IsoConv (tsub_constraint x b a0) (tsub_constraint x b a1) (tsub_co x b a2))
  | (g_Eta a0) => (g_Eta (tsub_tm x b a0))
  | (g_Left a0 a1) => (g_Left (tsub_co x b a0) (tsub_co x b a1))
  | (g_Right a0 a1) => (g_Right (tsub_co x b a0) (tsub_co x b a1))
  end
with tsub_constraint (x:var) (b:tm) (t:constraint) {struct t} : constraint :=
  match t with
  | (Eq a0 a1 a2) => (Eq (tsub_tm x b a0) (tsub_tm x b a1) (tsub_tm x b a2))
  end
.

Fixpoint csub_tm (c:var) (g:co) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b a0) => (a_Var_b a0)
  | (a_Var_f a0) => (a_Var_f a0)
  | (a_Abs a0 a1 a2) => (a_Abs a0 (csub_tm c g a1) (csub_tm c g a2))
  | (a_UAbs a0 a1) => (a_UAbs a0 (csub_tm c g a1))
  | (a_App a0 a1 a2) => (a_App (csub_tm c g a0) a1 (csub_tm c g a2))
  | (a_Fam a0) => (a_Fam a0)
  | (a_Const a0) => (a_Const a0)
  | (a_Pi a0 a1 a2) => (a_Pi a0 (csub_tm c g a1) (csub_tm c g a2))
  | (a_Conv a0 a1) => (a_Conv (csub_tm c g a0) (csub_co c g a1))
  | (a_CPi a0 a1) => (a_CPi (csub_constraint c g a0) (csub_tm c g a1))
  | (a_CAbs a0 a1) => (a_CAbs (csub_constraint c g a0) (csub_tm c g a1))
  | (a_UCAbs a0) => (a_UCAbs (csub_tm c g a0))
  | (a_CApp a0 a1) => (a_CApp (csub_tm c g a0) (csub_co c g a1))
  | a_Bullet => a_Bullet
  | (a_DataCon a0) => (a_DataCon a0)
  | (a_Case a0 a1) => (a_Case (csub_tm c g a0) (csub_brs c g a1))
  end
with csub_brs (c:var) (g:co) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One a0 a1 a2) => (br_One a0 (csub_tm c g a1) (csub_brs c g a2))
  end
with csub_co (c:var) (g:co) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b a0) => (g_Var_b a0)
  | (g_Var_f a0) => if (a0 == c) then g else (g_Var_f a0)
  | (g_Beta a0 a1) => (g_Beta (csub_tm c g a0) (csub_tm c g a1))
  | (g_Refl a0) => (g_Refl (csub_tm c g a0))
  | (g_Refl2 a0 a1 a2) => (g_Refl2 (csub_tm c g a0) (csub_tm c g a1) (csub_co c g a2))
  | (g_Sym a0) => (g_Sym (csub_co c g a0))
  | (g_Trans a0 a1) => (g_Trans (csub_co c g a0) (csub_co c g a1))
  | (g_PiCong a0 a1 a2) => (g_PiCong a0 (csub_co c g a1) (csub_co c g a2))
  | (g_AbsCong a0 a1 a2) => (g_AbsCong a0 (csub_co c g a1) (csub_co c g a2))
  | (g_AppCong a0 a1 a2) => (g_AppCong (csub_co c g a0) a1 (csub_co c g a2))
  | (g_PiFst a0) => (g_PiFst (csub_co c g a0))
  | (g_CPiFst a0) => (g_CPiFst (csub_co c g a0))
  | (g_IsoSnd a0) => (g_IsoSnd (csub_co c g a0))
  | (g_PiSnd a0 a1) => (g_PiSnd (csub_co c g a0) (csub_co c g a1))
  | (g_CPiCong a0 a1) => (g_CPiCong (csub_co c g a0) (csub_co c g a1))
  | (g_CAbsCong a0 a1 a2) => (g_CAbsCong (csub_co c g a0) (csub_co c g a1) (csub_co c g a2))
  | (g_CAppCong a0 a1 a2) => (g_CAppCong (csub_co c g a0) (csub_co c g a1) (csub_co c g a2))
  | (g_CPiSnd a0 a1 a2) => (g_CPiSnd (csub_co c g a0) (csub_co c g a1) (csub_co c g a2))
  | (g_Cast a0 a1) => (g_Cast (csub_co c g a0) (csub_co c g a1))
  | (g_EqCong a0 a1 a2) => (g_EqCong (csub_co c g a0) (csub_tm c g a1) (csub_co c g a2))
  | (g_IsoConv a0 a1 a2) => (g_IsoConv (csub_constraint c g a0) (csub_constraint c g a1) (csub_co c g a2))
  | (g_Eta a0) => (g_Eta (csub_tm c g a0))
  | (g_Left a0 a1) => (g_Left (csub_co c g a0) (csub_co c g a1))
  | (g_Right a0 a1) => (g_Right (csub_co c g a0) (csub_co c g a1))
  end
with csub_constraint (c:var) (g:co) (t:constraint) {struct t} : constraint :=
  match t with
  | (Eq a0 a1 a2) => (Eq (csub_tm c g a0) (csub_tm c g a1) (csub_tm c g a2))
  end
.

Fixpoint tcl_tm (x:var) (k:nat) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b a0) => (a_Var_b a0)
  | (a_Var_f a0) => if (a0 == x) then (a_Var_b k) else (a_Var_f a0)
  | (a_Abs a0 a1 a2) => (a_Abs a0 (tcl_tm x k a1) (tcl_tm x (S k) a2))
  | (a_UAbs a0 a1) => (a_UAbs a0 (tcl_tm x (S k) a1))
  | (a_App a0 a1 a2) => (a_App (tcl_tm x k a0) a1 (tcl_tm x k a2))
  | (a_Fam a0) => (a_Fam a0)
  | (a_Const a0) => (a_Const a0)
  | (a_Pi a0 a1 a2) => (a_Pi a0 (tcl_tm x k a1) (tcl_tm x (S k) a2))
  | (a_Conv a0 a1) => (a_Conv (tcl_tm x k a0) (tcl_co x k a1))
  | (a_CPi a0 a1) => (a_CPi (tcl_constraint x k a0) (tcl_tm x k a1))
  | (a_CAbs a0 a1) => (a_CAbs (tcl_constraint x k a0) (tcl_tm x k a1))
  | (a_UCAbs a0) => (a_UCAbs (tcl_tm x k a0))
  | (a_CApp a0 a1) => (a_CApp (tcl_tm x k a0) (tcl_co x k a1))
  | a_Bullet => a_Bullet
  | (a_DataCon a0) => (a_DataCon a0)
  | (a_Case a0 a1) => (a_Case (tcl_tm x k a0) (tcl_brs x k a1))
  end
with tcl_brs (x:var) (k:nat) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One a0 a1 a2) => (br_One a0 (tcl_tm x k a1) (tcl_brs x k a2))
  end
with tcl_co (x:var) (k:nat) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b a0) => (g_Var_b a0)
  | (g_Var_f a0) => (g_Var_f a0)
  | (g_Beta a0 a1) => (g_Beta (tcl_tm x k a0) (tcl_tm x k a1))
  | (g_Refl a0) => (g_Refl (tcl_tm x k a0))
  | (g_Refl2 a0 a1 a2) => (g_Refl2 (tcl_tm x k a0) (tcl_tm x k a1) (tcl_co x k a2))
  | (g_Sym a0) => (g_Sym (tcl_co x k a0))
  | (g_Trans a0 a1) => (g_Trans (tcl_co x k a0) (tcl_co x k a1))
  | (g_PiCong a0 a1 a2) => (g_PiCong a0 (tcl_co x k a1) (tcl_co x (S k) a2))
  | (g_AbsCong a0 a1 a2) => (g_AbsCong a0 (tcl_co x k a1) (tcl_co x (S k) a2))
  | (g_AppCong a0 a1 a2) => (g_AppCong (tcl_co x k a0) a1 (tcl_co x k a2))
  | (g_PiFst a0) => (g_PiFst (tcl_co x k a0))
  | (g_CPiFst a0) => (g_CPiFst (tcl_co x k a0))
  | (g_IsoSnd a0) => (g_IsoSnd (tcl_co x k a0))
  | (g_PiSnd a0 a1) => (g_PiSnd (tcl_co x k a0) (tcl_co x k a1))
  | (g_CPiCong a0 a1) => (g_CPiCong (tcl_co x k a0) (tcl_co x k a1))
  | (g_CAbsCong a0 a1 a2) => (g_CAbsCong (tcl_co x k a0) (tcl_co x k a1) (tcl_co x k a2))
  | (g_CAppCong a0 a1 a2) => (g_CAppCong (tcl_co x k a0) (tcl_co x k a1) (tcl_co x k a2))
  | (g_CPiSnd a0 a1 a2) => (g_CPiSnd (tcl_co x k a0) (tcl_co x k a1) (tcl_co x k a2))
  | (g_Cast a0 a1) => (g_Cast (tcl_co x k a0) (tcl_co x k a1))
  | (g_EqCong a0 a1 a2) => (g_EqCong (tcl_co x k a0) (tcl_tm x k a1) (tcl_co x k a2))
  | (g_IsoConv a0 a1 a2) => (g_IsoConv (tcl_constraint x k a0) (tcl_constraint x k a1) (tcl_co x k a2))
  | (g_Eta a0) => (g_Eta (tcl_tm x k a0))
  | (g_Left a0 a1) => (g_Left (tcl_co x k a0) (tcl_co x k a1))
  | (g_Right a0 a1) => (g_Right (tcl_co x k a0) (tcl_co x k a1))
  end
with tcl_constraint (x:var) (k:nat) (t:constraint) {struct t} : constraint :=
  match t with
  | (Eq a0 a1 a2) => (Eq (tcl_tm x k a0) (tcl_tm x k a1) (tcl_tm x k a2))
  end
.

Fixpoint ccl_tm (c:var) (k:nat) (t:tm) {struct t} : tm :=
  match t with
  | a_Star => a_Star
  | (a_Var_b a0) => (a_Var_b a0)
  | (a_Var_f a0) => (a_Var_f a0)
  | (a_Abs a0 a1 a2) => (a_Abs a0 (ccl_tm c k a1) (ccl_tm c k a2))
  | (a_UAbs a0 a1) => (a_UAbs a0 (ccl_tm c k a1))
  | (a_App a0 a1 a2) => (a_App (ccl_tm c k a0) a1 (ccl_tm c k a2))
  | (a_Fam a0) => (a_Fam a0)
  | (a_Const a0) => (a_Const a0)
  | (a_Pi a0 a1 a2) => (a_Pi a0 (ccl_tm c k a1) (ccl_tm c k a2))
  | (a_Conv a0 a1) => (a_Conv (ccl_tm c k a0) (ccl_co c k a1))
  | (a_CPi a0 a1) => (a_CPi (ccl_constraint c k a0) (ccl_tm c (S k) a1))
  | (a_CAbs a0 a1) => (a_CAbs (ccl_constraint c k a0) (ccl_tm c (S k) a1))
  | (a_UCAbs a0) => (a_UCAbs (ccl_tm c (S k) a0))
  | (a_CApp a0 a1) => (a_CApp (ccl_tm c k a0) (ccl_co c k a1))
  | a_Bullet => a_Bullet
  | (a_DataCon a0) => (a_DataCon a0)
  | (a_Case a0 a1) => (a_Case (ccl_tm c k a0) (ccl_brs c k a1))
  end
with ccl_brs (c:var) (k:nat) (t:brs) {struct t} : brs :=
  match t with
  | br_None => br_None
  | (br_One a0 a1 a2) => (br_One a0 (ccl_tm c k a1) (ccl_brs c k a2))
  end
with ccl_co (c:var) (k:nat) (t:co) {struct t} : co :=
  match t with
  | g_Triv => g_Triv
  | (g_Var_b a0) => (g_Var_b a0)
  | (g_Var_f a0) => if (a0 == c) then (g_Var_b k) else (g_Var_f a0)
  | (g_Beta a0 a1) => (g_Beta (ccl_tm c k a0) (ccl_tm c k a1))
  | (g_Refl a0) => (g_Refl (ccl_tm c k a0))
  | (g_Refl2 a0 a1 a2) => (g_Refl2 (ccl_tm c k a0) (ccl_tm c k a1) (ccl_co c k a2))
  | (g_Sym a0) => (g_Sym (ccl_co c k a0))
  | (g_Trans a0 a1) => (g_Trans (ccl_co c k a0) (ccl_co c k a1))
  | (g_PiCong a0 a1 a2) => (g_PiCong a0 (ccl_co c k a1) (ccl_co c k a2))
  | (g_AbsCong a0 a1 a2) => (g_AbsCong a0 (ccl_co c k a1) (ccl_co c k a2))
  | (g_AppCong a0 a1 a2) => (g_AppCong (ccl_co c k a0) a1 (ccl_co c k a2))
  | (g_PiFst a0) => (g_PiFst (ccl_co c k a0))
  | (g_CPiFst a0) => (g_CPiFst (ccl_co c k a0))
  | (g_IsoSnd a0) => (g_IsoSnd (ccl_co c k a0))
  | (g_PiSnd a0 a1) => (g_PiSnd (ccl_co c k a0) (ccl_co c k a1))
  | (g_CPiCong a0 a1) => (g_CPiCong (ccl_co c k a0) (ccl_co c (S k) a1))
  | (g_CAbsCong a0 a1 a2) => (g_CAbsCong (ccl_co c k a0) (ccl_co c (S k) a1) (ccl_co c k a2))
  | (g_CAppCong a0 a1 a2) => (g_CAppCong (ccl_co c k a0) (ccl_co c k a1) (ccl_co c k a2))
  | (g_CPiSnd a0 a1 a2) => (g_CPiSnd (ccl_co c k a0) (ccl_co c k a1) (ccl_co c k a2))
  | (g_Cast a0 a1) => (g_Cast (ccl_co c k a0) (ccl_co c k a1))
  | (g_EqCong a0 a1 a2) => (g_EqCong (ccl_co c k a0) (ccl_tm c k a1) (ccl_co c k a2))
  | (g_IsoConv a0 a1 a2) => (g_IsoConv (ccl_constraint c k a0) (ccl_constraint c k a1) (ccl_co c k a2))
  | (g_Eta a0) => (g_Eta (ccl_tm c k a0))
  | (g_Left a0 a1) => (g_Left (ccl_co c k a0) (ccl_co c k a1))
  | (g_Right a0 a1) => (g_Right (ccl_co c k a0) (ccl_co c k a1))
  end
with ccl_constraint (c:var) (k:nat) (t:constraint) {struct t} : constraint :=
  match t with
  | (Eq a0 a1 a2) => (Eq (ccl_tm c k a0) (ccl_tm c k a1) (ccl_tm c k a2))
  end
.

Fixpoint ok_tm (n m:nat) (t:tm) {struct t} : Prop :=
  match t with
  | a_Star => True
  | (a_Var_b a0) => a0 < n
  | (a_Var_f a0) => True
  | (a_Abs a0 a1 a2) => (ok_tm n m a1) /\ (ok_tm (S n) m a2)
  | (a_UAbs a0 a1) => (ok_tm (S n) m a1)
  | (a_App a0 a1 a2) => (ok_tm n m a0) /\ (ok_tm n m a2)
  | (a_Fam a0) => True
  | (a_Const a0) => True
  | (a_Pi a0 a1 a2) => (ok_tm n m a1) /\ (ok_tm (S n) m a2)
  | (a_Conv a0 a1) => (ok_tm n m a0) /\ (ok_co n m a1)
  | (a_CPi a0 a1) => (ok_constraint n m a0) /\ (ok_tm n (S m) a1)
  | (a_CAbs a0 a1) => (ok_constraint n m a0) /\ (ok_tm n (S m) a1)
  | (a_UCAbs a0) => (ok_tm n (S m) a0)
  | (a_CApp a0 a1) => (ok_tm n m a0) /\ (ok_co n m a1)
  | a_Bullet => True
  | (a_DataCon a0) => True
  | (a_Case a0 a1) => (ok_tm n m a0) /\ (ok_brs n m a1)
  end
with ok_brs (n m:nat) (t:brs) {struct t} : Prop :=
  match t with
  | br_None => True
  | (br_One a0 a1 a2) => (ok_tm n m a1) /\ (ok_brs n m a2)
  end
with ok_co (n m:nat) (t:co) {struct t} : Prop :=
  match t with
  | g_Triv => True
  | (g_Var_b a0) => a0 < m
  | (g_Var_f a0) => True
  | (g_Beta a0 a1) => (ok_tm n m a0) /\ (ok_tm n m a1)
  | (g_Refl a0) => (ok_tm n m a0)
  | (g_Refl2 a0 a1 a2) => (ok_tm n m a0) /\ (ok_tm n m a1) /\ (ok_co n m a2)
  | (g_Sym a0) => (ok_co n m a0)
  | (g_Trans a0 a1) => (ok_co n m a0) /\ (ok_co n m a1)
  | (g_PiCong a0 a1 a2) => (ok_co n m a1) /\ (ok_co (S n) m a2)
  | (g_AbsCong a0 a1 a2) => (ok_co n m a1) /\ (ok_co (S n) m a2)
  | (g_AppCong a0 a1 a2) => (ok_co n m a0) /\ (ok_co n m a2)
  | (g_PiFst a0) => (ok_co n m a0)
  | (g_CPiFst a0) => (ok_co n m a0)
  | (g_IsoSnd a0) => (ok_co n m a0)
  | (g_PiSnd a0 a1) => (ok_co n m a0) /\ (ok_co n m a1)
  | (g_CPiCong a0 a1) => (ok_co n m a0) /\ (ok_co n (S m) a1)
  | (g_CAbsCong a0 a1 a2) => (ok_co n m a0) /\ (ok_co n (S m) a1) /\ (ok_co n m a2)
  | (g_CAppCong a0 a1 a2) => (ok_co n m a0) /\ (ok_co n m a1) /\ (ok_co n m a2)
  | (g_CPiSnd a0 a1 a2) => (ok_co n m a0) /\ (ok_co n m a1) /\ (ok_co n m a2)
  | (g_Cast a0 a1) => (ok_co n m a0) /\ (ok_co n m a1)
  | (g_EqCong a0 a1 a2) => (ok_co n m a0) /\ (ok_tm n m a1) /\ (ok_co n m a2)
  | (g_IsoConv a0 a1 a2) => (ok_constraint n m a0) /\ (ok_constraint n m a1) /\ (ok_co n m a2)
  | (g_Eta a0) => (ok_tm n m a0)
  | (g_Left a0 a1) => (ok_co n m a0) /\ (ok_co n m a1)
  | (g_Right a0 a1) => (ok_co n m a0) /\ (ok_co n m a1)
  end
with ok_constraint (n m:nat) (t:constraint) {struct t} : Prop :=
  match t with
  | (Eq a0 a1 a2) => (ok_tm n m a0) /\ (ok_tm n m a1) /\ (ok_tm n m a2)
  end
.

Fixpoint sz_tm  (t:tm) {struct t} : nat :=
  match t with
  | a_Star => 1
  | (a_Var_b a0) => 1
  | (a_Var_f a0) => 1
  | (a_Abs a0 a1 a2) => S ((sz_tm a1) + (sz_tm a2))
  | (a_UAbs a0 a1) => S ((sz_tm a1))
  | (a_App a0 a1 a2) => S ((sz_tm a0) + (sz_tm a2))
  | (a_Fam a0) => 1
  | (a_Const a0) => 1
  | (a_Pi a0 a1 a2) => S ((sz_tm a1) + (sz_tm a2))
  | (a_Conv a0 a1) => S ((sz_tm a0) + (sz_co a1))
  | (a_CPi a0 a1) => S ((sz_constraint a0) + (sz_tm a1))
  | (a_CAbs a0 a1) => S ((sz_constraint a0) + (sz_tm a1))
  | (a_UCAbs a0) => S ((sz_tm a0))
  | (a_CApp a0 a1) => S ((sz_tm a0) + (sz_co a1))
  | a_Bullet => 1
  | (a_DataCon a0) => 1
  | (a_Case a0 a1) => S ((sz_tm a0) + (sz_brs a1))
  end
with sz_brs  (t:brs) {struct t} : nat :=
  match t with
  | br_None => 1
  | (br_One a0 a1 a2) => S ((sz_tm a1) + (sz_brs a2))
  end
with sz_co  (t:co) {struct t} : nat :=
  match t with
  | g_Triv => 1
  | (g_Var_b a0) => 1
  | (g_Var_f a0) => 1
  | (g_Beta a0 a1) => S ((sz_tm a0) + (sz_tm a1))
  | (g_Refl a0) => S ((sz_tm a0))
  | (g_Refl2 a0 a1 a2) => S ((sz_tm a0) + (sz_tm a1) + (sz_co a2))
  | (g_Sym a0) => S ((sz_co a0))
  | (g_Trans a0 a1) => S ((sz_co a0) + (sz_co a1))
  | (g_PiCong a0 a1 a2) => S ((sz_co a1) + (sz_co a2))
  | (g_AbsCong a0 a1 a2) => S ((sz_co a1) + (sz_co a2))
  | (g_AppCong a0 a1 a2) => S ((sz_co a0) + (sz_co a2))
  | (g_PiFst a0) => S ((sz_co a0))
  | (g_CPiFst a0) => S ((sz_co a0))
  | (g_IsoSnd a0) => S ((sz_co a0))
  | (g_PiSnd a0 a1) => S ((sz_co a0) + (sz_co a1))
  | (g_CPiCong a0 a1) => S ((sz_co a0) + (sz_co a1))
  | (g_CAbsCong a0 a1 a2) => S ((sz_co a0) + (sz_co a1) + (sz_co a2))
  | (g_CAppCong a0 a1 a2) => S ((sz_co a0) + (sz_co a1) + (sz_co a2))
  | (g_CPiSnd a0 a1 a2) => S ((sz_co a0) + (sz_co a1) + (sz_co a2))
  | (g_Cast a0 a1) => S ((sz_co a0) + (sz_co a1))
  | (g_EqCong a0 a1 a2) => S ((sz_co a0) + (sz_tm a1) + (sz_co a2))
  | (g_IsoConv a0 a1 a2) => S ((sz_constraint a0) + (sz_constraint a1) + (sz_co a2))
  | (g_Eta a0) => S ((sz_tm a0))
  | (g_Left a0 a1) => S ((sz_co a0) + (sz_co a1))
  | (g_Right a0 a1) => S ((sz_co a0) + (sz_co a1))
  end
with sz_constraint  (t:constraint) {struct t} : nat :=
  match t with
  | (Eq a0 a1 a2) => S ((sz_tm a0) + (sz_tm a1) + (sz_tm a2))
  end
.


(* ===== Infra2.v ===== *)

Ltac lt_cases :=
  repeat match goal with
  | |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  | H : context [lt_eq_lt_dec ?a ?b] |- _ => destruct (lt_eq_lt_dec a b) as [[?|?]|?]
  end.

Ltac ok_t :=
  intros; simpl in *; lt_cases; simpl in *; 
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  repeat split; try lia; try tauto; eauto.

(* inverse: opening with a variable at the current level *)
Lemma ok_open_tm_inv :
  (forall t n m x, ok_tm n m (open_tm_wrt_tm_rec n (a_Var_f x) t) -> ok_tm (S n) m t) /\
  (forall t n m x, ok_brs n m (open_brs_wrt_tm_rec n (a_Var_f x) t) -> ok_brs (S n) m t) /\
  (forall t n m x, ok_co n m (open_co_wrt_tm_rec n (a_Var_f x) t) -> ok_co (S n) m t) /\
  (forall t n m x, ok_constraint n m (open_constraint_wrt_tm_rec n (a_Var_f x) t) -> ok_constraint (S n) m t).
Proof.
  apply tm_brs_co_constraint_mutind; ok_t.
Qed.

Lemma ok_open_co_inv :
  (forall t n m x, ok_tm n m (open_tm_wrt_co_rec m (g_Var_f x) t) -> ok_tm n (S m) t) /\
  (forall t n m x, ok_brs n m (open_brs_wrt_co_rec m (g_Var_f x) t) -> ok_brs n (S m) t) /\
  (forall t n m x, ok_co n m (open_co_wrt_co_rec m (g_Var_f x) t) -> ok_co n (S m) t) /\
  (forall t n m x, ok_constraint n m (open_constraint_wrt_co_rec m (g_Var_f x) t) -> ok_constraint n (S m) t).
Proof.
  apply tm_brs_co_constraint_mutind; ok_t.
Qed.

Lemma ok_mono :
  (forall t n m n' m', ok_tm n m t -> n <= n' -> m <= m' -> ok_tm n' m' t) /\
  (forall t n m n' m', ok_brs n m t -> n <= n' -> m <= m' -> ok_brs n' m' t) /\
  (forall t n m n' m', ok_co n m t -> n <= n' -> m <= m' -> ok_co n' m' t) /\
  (forall t n m n' m', ok_constraint n m t -> n <= n' -> m <= m' -> ok_constraint n' m' t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; try lia; eauto 3 with arith.
Qed.

Lemma ok_tm_Sn : forall a n m, ok_tm n m a -> ok_tm (S n) m a.
Proof. intros; eapply (proj1 ok_mono); eauto. Qed.
Lemma ok_tm_Sm : forall a n m, ok_tm n m a -> ok_tm n (S m) a.
Proof. intros; eapply (proj1 ok_mono); eauto. Qed.
Lemma ok_co_Sn : forall a n m, ok_co n m a -> ok_co (S n) m a.
Proof. intros; eapply (proj1 (proj2 (proj2 ok_mono))); eauto. Qed.
Lemma ok_co_Sm : forall a n m, ok_co n m a -> ok_co n (S m) a.
Proof. intros; eapply (proj1 (proj2 (proj2 ok_mono))); eauto. Qed.
Hint Resolve ok_tm_Sn ok_tm_Sm ok_co_Sn ok_co_Sm : ok.

Lemma ok_open_tm :
  (forall t n m a, ok_tm (S n) m t -> ok_tm n m a -> ok_tm n m (open_tm_wrt_tm_rec n a t)) /\
  (forall t n m a, ok_brs (S n) m t -> ok_tm n m a -> ok_brs n m (open_brs_wrt_tm_rec n a t)) /\
  (forall t n m a, ok_co (S n) m t -> ok_tm n m a -> ok_co n m (open_co_wrt_tm_rec n a t)) /\
  (forall t n m a, ok_constraint (S n) m t -> ok_tm n m a -> ok_constraint n m (open_constraint_wrt_tm_rec n a t)).
Proof.
  pose proof ok_mono as [Hm _].
  apply tm_brs_co_constraint_mutind; intros; simpl in *; lt_cases; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; try lia; try tauto; eauto 4 with ok.
Qed.

Lemma ok_open_co :
  (forall t n m g, ok_tm n (S m) t -> ok_co n m g -> ok_tm n m (open_tm_wrt_co_rec m g t)) /\
  (forall t n m g, ok_brs n (S m) t -> ok_co n m g -> ok_brs n m (open_brs_wrt_co_rec m g t)) /\
  (forall t n m g, ok_co n (S m) t -> ok_co n m g -> ok_co n m (open_co_wrt_co_rec m g t)) /\
  (forall t n m g, ok_constraint n (S m) t -> ok_co n m g -> ok_constraint n m (open_constraint_wrt_co_rec m g t)).
Proof.
  pose proof ok_mono as [_ [_ [Hm _]]].
  apply tm_brs_co_constraint_mutind; intros; simpl in *; lt_cases; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; try lia; try tauto; eauto 4 with ok.
Qed.

Ltac ih_t :=
  multimatch goal with IH : _ |- _ => solve [eapply IH; [eassumption | lia]] end.

Ltac eq_t :=
  intros; simpl in *; lt_cases; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try lia; f_equal; try ih_t; eauto.

Lemma open_rec_ok_tm :
  (forall t n m k a, ok_tm n m t -> n <= k -> open_tm_wrt_tm_rec k a t = t) /\
  (forall t n m k a, ok_brs n m t -> n <= k -> open_brs_wrt_tm_rec k a t = t) /\
  (forall t n m k a, ok_co n m t -> n <= k -> open_co_wrt_tm_rec k a t = t) /\
  (forall t n m k a, ok_constraint n m t -> n <= k -> open_constraint_wrt_tm_rec k a t = t).
Proof.
  apply tm_brs_co_constraint_mutind; eq_t.
Qed.

Lemma open_rec_ok_co :
  (forall t n m k g, ok_tm n m t -> m <= k -> open_tm_wrt_co_rec k g t = t) /\
  (forall t n m k g, ok_brs n m t -> m <= k -> open_brs_wrt_co_rec k g t = t) /\
  (forall t n m k g, ok_co n m t -> m <= k -> open_co_wrt_co_rec k g t = t) /\
  (forall t n m k g, ok_constraint n m t -> m <= k -> open_constraint_wrt_co_rec k g t = t).
Proof.
  apply tm_brs_co_constraint_mutind; eq_t.
Qed.

Lemma ok_tsub :
  (forall t n m x b, ok_tm n m b -> ok_tm n m t -> ok_tm n m (tsub_tm x b t)) /\
  (forall t n m x b, ok_tm n m b -> ok_brs n m t -> ok_brs n m (tsub_brs x b t)) /\
  (forall t n m x b, ok_tm n m b -> ok_co n m t -> ok_co n m (tsub_co x b t)) /\
  (forall t n m x b, ok_tm n m b -> ok_constraint n m t -> ok_constraint n m (tsub_constraint x b t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (destruct (_ == _)); simpl; repeat split; eauto 4 with ok.
Qed.

Lemma ok_csub :
  (forall t n m x g, ok_co n m g -> ok_tm n m t -> ok_tm n m (csub_tm x g t)) /\
  (forall t n m x g, ok_co n m g -> ok_brs n m t -> ok_brs n m (csub_brs x g t)) /\
  (forall t n m x g, ok_co n m g -> ok_co n m t -> ok_co n m (csub_co x g t)) /\
  (forall t n m x g, ok_co n m g -> ok_constraint n m t -> ok_constraint n m (csub_constraint x g t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (destruct (_ == _)); simpl; repeat split; eauto 4 with ok.
Qed.

Lemma sz_open_tm :
  (forall t k x, sz_tm (open_tm_wrt_tm_rec k (a_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_brs (open_brs_wrt_tm_rec k (a_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_co (open_co_wrt_tm_rec k (a_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_constraint (open_constraint_wrt_tm_rec k (a_Var_f x) t) = sz_constraint t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *; lt_cases; simpl; auto.
Qed.

Lemma sz_open_co :
  (forall t k x, sz_tm (open_tm_wrt_co_rec k (g_Var_f x) t) = sz_tm t) /\
  (forall t k x, sz_brs (open_brs_wrt_co_rec k (g_Var_f x) t) = sz_brs t) /\
  (forall t k x, sz_co (open_co_wrt_co_rec k (g_Var_f x) t) = sz_co t) /\
  (forall t k x, sz_constraint (open_constraint_wrt_co_rec k (g_Var_f x) t) = sz_constraint t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *; lt_cases; simpl; auto.
Qed.

Scheme lc_constraint_ind' := Induction for lc_constraint Sort Prop
  with lc_co_ind' := Induction for lc_co Sort Prop
  with lc_brs_ind' := Induction for lc_brs Sort Prop
  with lc_tm_ind' := Induction for lc_tm Sort Prop.
Combined Scheme lc_mutind from lc_constraint_ind', lc_co_ind', lc_brs_ind', lc_tm_ind'.


Lemma lc_ok :
  (forall t, lc_constraint t -> ok_constraint 0 0 t) /\
  (forall t, lc_co t -> ok_co 0 0 t) /\
  (forall t, lc_brs t -> ok_brs 0 0 t) /\
  (forall t, lc_tm t -> ok_tm 0 0 t).
Proof.
  pose proof ok_open_tm_inv as (I1 & I2 & I3 & I4).
  pose proof ok_open_co_inv as (J1 & J2 & J3 & J4).
  apply lc_mutind; intros; simpl in *; repeat split; auto;
  unfold open_tm_wrt_tm, open_co_wrt_tm, open_tm_wrt_co, open_co_wrt_co in *.
  all: first [ refine (I1 _ _ _ (proj1_sig (atom_fresh empty)) _) | refine (I3 _ _ _ (proj1_sig (atom_fresh empty)) _) | refine (J1 _ _ _ (proj1_sig (atom_fresh empty)) _) | refine (J3 _ _ _ (proj1_sig (atom_fresh empty)) _) ]; eauto.
Qed.

Ltac lc_finish IHt IHb IHg IHc S1 S3 T1 T3 O1 O3 P1 P3 :=
      (simpl in *;
       try (exfalso; lia);
       repeat match goal with H : _ /\ _ |- _ => destruct H end;
       constructor;
       first [ (eapply IHt; [lia|eassumption]) | (eapply IHg; [lia|eassumption])
             | (eapply IHb; [lia|eassumption]) | (eapply IHc; [lia|eassumption])
             | (intros ?x;
                first
                [ eapply IHt; [ unfold open_tm_wrt_tm; rewrite S1; lia | apply O1; [assumption| exact I] ]
                | eapply IHg; [ unfold open_co_wrt_tm; rewrite S3; lia | apply O3; [assumption| exact I] ]
                | eapply IHt; [ unfold open_tm_wrt_co; rewrite T1; lia | apply P1; [assumption| exact I] ]
                | eapply IHg; [ unfold open_co_wrt_co; rewrite T3; lia | apply P3; [assumption| exact I] ] ]) ]).

Lemma ok_lc_aux : forall n,
  (forall t, sz_tm t < n -> ok_tm 0 0 t -> lc_tm t) /\
  (forall t, sz_brs t < n -> ok_brs 0 0 t -> lc_brs t) /\
  (forall t, sz_co t < n -> ok_co 0 0 t -> lc_co t) /\
  (forall t, sz_constraint t < n -> ok_constraint 0 0 t -> lc_constraint t).
Proof.
  pose proof sz_open_tm as (S1 & S2 & S3 & S4).
  pose proof sz_open_co as (T1 & T2 & T3 & T4).
  pose proof ok_open_tm as (O1 & O2 & O3 & O4).
  pose proof ok_open_co as (P1 & P2 & P3 & P4).
  induction n as [|n IH].
  - repeat split; intros; lia.
  - destruct IH as (IHt & IHb & IHg & IHc).
    repeat split; intros t Hs Hok; destruct t; lc_finish IHt IHb IHg IHc S1 S3 T1 T3 O1 O3 P1 P3.
Qed.

Lemma ok_lc :
  (forall t, ok_tm 0 0 t -> lc_tm t) /\
  (forall t, ok_brs 0 0 t -> lc_brs t) /\
  (forall t, ok_co 0 0 t -> lc_co t) /\
  (forall t, ok_constraint 0 0 t -> lc_constraint t).
Proof.
  repeat split; intros t H.
  - eapply (proj1 (ok_lc_aux (S (sz_tm t)))); eauto.
  - eapply (proj1 (proj2 (ok_lc_aux (S (sz_brs t))))); eauto.
  - eapply (proj1 (proj2 (proj2 (ok_lc_aux (S (sz_co t)))))); eauto.
  - eapply (proj2 (proj2 (proj2 (ok_lc_aux (S (sz_constraint t)))))); eauto.
Qed.

(* ===== Infra3.v ===== *)

Ltac destr_all :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac sub_t :=
  intros; simpl in *; destr_all; destruct_notin;
  try (match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end);
  simpl in *; try (subst; exfalso; fsetdec);
  f_equal; eauto.

Lemma tsub_fresh :
  (forall t x b, x `notin` fv_tm_tm_tm t -> tsub_tm x b t = t) /\
  (forall t x b, x `notin` fv_tm_tm_brs t -> tsub_brs x b t = t) /\
  (forall t x b, x `notin` fv_tm_tm_co t -> tsub_co x b t = t) /\
  (forall t x b, x `notin` fv_tm_tm_constraint t -> tsub_constraint x b t = t).
Proof.
  apply tm_brs_co_constraint_mutind; sub_t.
Qed.

Lemma csub_fresh :
  (forall t x g, x `notin` fvc_tm t -> csub_tm x g t = t) /\
  (forall t x g, x `notin` fvc_brs t -> csub_brs x g t = t) /\
  (forall t x g, x `notin` fvc_co t -> csub_co x g t = t) /\
  (forall t x g, x `notin` fvc_constraint t -> csub_constraint x g t = t).
Proof.
  apply tm_brs_co_constraint_mutind; sub_t.
Qed.

Ltac comm_t OKLEM :=
  intros; simpl in *;
  try (match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end);
  lt_cases; simpl in *; try reflexivity;
  try (f_equal; eauto; fail);
  try (symmetry; eapply OKLEM; [eassumption | lia]);
  try (f_equal; eauto).

Lemma tsub_open_tm :
  (forall t k a x b, ok_tm 0 0 b -> tsub_tm x b (open_tm_wrt_tm_rec k a t) = open_tm_wrt_tm_rec k (tsub_tm x b a) (tsub_tm x b t)) /\
  (forall t k a x b, ok_tm 0 0 b -> tsub_brs x b (open_brs_wrt_tm_rec k a t) = open_brs_wrt_tm_rec k (tsub_tm x b a) (tsub_brs x b t)) /\
  (forall t k a x b, ok_tm 0 0 b -> tsub_co x b (open_co_wrt_tm_rec k a t) = open_co_wrt_tm_rec k (tsub_tm x b a) (tsub_co x b t)) /\
  (forall t k a x b, ok_tm 0 0 b -> tsub_constraint x b (open_constraint_wrt_tm_rec k a t) = open_constraint_wrt_tm_rec k (tsub_tm x b a) (tsub_constraint x b t)).
Proof.
  apply tm_brs_co_constraint_mutind; comm_t (proj1 open_rec_ok_tm).
Qed.

Lemma tsub_open_co :
  (forall t k g x b, ok_tm 0 0 b -> tsub_tm x b (open_tm_wrt_co_rec k g t) = open_tm_wrt_co_rec k (tsub_co x b g) (tsub_tm x b t)) /\
  (forall t k g x b, ok_tm 0 0 b -> tsub_brs x b (open_brs_wrt_co_rec k g t) = open_brs_wrt_co_rec k (tsub_co x b g) (tsub_brs x b t)) /\
  (forall t k g x b, ok_tm 0 0 b -> tsub_co x b (open_co_wrt_co_rec k g t) = open_co_wrt_co_rec k (tsub_co x b g) (tsub_co x b t)) /\
  (forall t k g x b, ok_tm 0 0 b -> tsub_constraint x b (open_constraint_wrt_co_rec k g t) = open_constraint_wrt_co_rec k (tsub_co x b g) (tsub_constraint x b t)).
Proof.
  apply tm_brs_co_constraint_mutind; comm_t (proj1 open_rec_ok_co).
Qed.

Lemma csub_open_tm :
  (forall t k a x g, ok_co 0 0 g -> csub_tm x g (open_tm_wrt_tm_rec k a t) = open_tm_wrt_tm_rec k (csub_tm x g a) (csub_tm x g t)) /\
  (forall t k a x g, ok_co 0 0 g -> csub_brs x g (open_brs_wrt_tm_rec k a t) = open_brs_wrt_tm_rec k (csub_tm x g a) (csub_brs x g t)) /\
  (forall t k a x g, ok_co 0 0 g -> csub_co x g (open_co_wrt_tm_rec k a t) = open_co_wrt_tm_rec k (csub_tm x g a) (csub_co x g t)) /\
  (forall t k a x g, ok_co 0 0 g -> csub_constraint x g (open_constraint_wrt_tm_rec k a t) = open_constraint_wrt_tm_rec k (csub_tm x g a) (csub_constraint x g t)).
Proof.
  apply tm_brs_co_constraint_mutind; comm_t (proj1 (proj2 (proj2 open_rec_ok_tm))).
Qed.

Lemma csub_open_co :
  (forall t k h x g, ok_co 0 0 g -> csub_tm x g (open_tm_wrt_co_rec k h t) = open_tm_wrt_co_rec k (csub_co x g h) (csub_tm x g t)) /\
  (forall t k h x g, ok_co 0 0 g -> csub_brs x g (open_brs_wrt_co_rec k h t) = open_brs_wrt_co_rec k (csub_co x g h) (csub_brs x g t)) /\
  (forall t k h x g, ok_co 0 0 g -> csub_co x g (open_co_wrt_co_rec k h t) = open_co_wrt_co_rec k (csub_co x g h) (csub_co x g t)) /\
  (forall t k h x g, ok_co 0 0 g -> csub_constraint x g (open_constraint_wrt_co_rec k h t) = open_constraint_wrt_co_rec k (csub_co x g h) (csub_constraint x g t)).
Proof.
  apply tm_brs_co_constraint_mutind; comm_t (proj1 (proj2 (proj2 open_rec_ok_co))).
Qed.

(* ---- free variable bounds ---- *)
Ltac inst_nat :=
  repeat match goal with
  | H : forall n : nat, _, k : nat |- _ => pose proof (H k); pose proof (H (S k)); clear H
  end.
Ltac fv_t := intros; simpl; inst_nat; try (match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end); simpl; lt_cases; simpl; try fsetdec.

Lemma fv_tsub_upper : forall x b,
  (forall t, fv_tm_tm_tm (tsub_tm x b t) [<=] fv_tm_tm_tm b \u fv_tm_tm_tm t) /\
  (forall t, fv_tm_tm_brs (tsub_brs x b t) [<=] fv_tm_tm_tm b \u fv_tm_tm_brs t) /\
  (forall t, fv_tm_tm_co (tsub_co x b t) [<=] fv_tm_tm_tm b \u fv_tm_tm_co t) /\
  (forall t, fv_tm_tm_constraint (tsub_constraint x b t) [<=] fv_tm_tm_tm b \u fv_tm_tm_constraint t).
Proof.
  intros x b; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_tsub_upper : forall x b,
  (forall t, fvc_tm (tsub_tm x b t) [<=] fvc_tm b \u fvc_tm t) /\
  (forall t, fvc_brs (tsub_brs x b t) [<=] fvc_tm b \u fvc_brs t) /\
  (forall t, fvc_co (tsub_co x b t) [<=] fvc_tm b \u fvc_co t) /\
  (forall t, fvc_constraint (tsub_constraint x b t) [<=] fvc_tm b \u fvc_constraint t).
Proof.
  intros x b; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fv_csub_upper : forall x g,
  (forall t, fv_tm_tm_tm (csub_tm x g t) [<=] fv_tm_tm_co g \u fv_tm_tm_tm t) /\
  (forall t, fv_tm_tm_brs (csub_brs x g t) [<=] fv_tm_tm_co g \u fv_tm_tm_brs t) /\
  (forall t, fv_tm_tm_co (csub_co x g t) [<=] fv_tm_tm_co g \u fv_tm_tm_co t) /\
  (forall t, fv_tm_tm_constraint (csub_constraint x g t) [<=] fv_tm_tm_co g \u fv_tm_tm_constraint t).
Proof.
  intros x g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_csub_upper : forall x g,
  (forall t, fvc_tm (csub_tm x g t) [<=] fvc_co g \u fvc_tm t) /\
  (forall t, fvc_brs (csub_brs x g t) [<=] fvc_co g \u fvc_brs t) /\
  (forall t, fvc_co (csub_co x g t) [<=] fvc_co g \u fvc_co t) /\
  (forall t, fvc_constraint (csub_constraint x g t) [<=] fvc_co g \u fvc_constraint t).
Proof.
  intros x g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fv_open_tm_upper : forall a,
  (forall t k, fv_tm_tm_tm (open_tm_wrt_tm_rec k a t) [<=] fv_tm_tm_tm a \u fv_tm_tm_tm t) /\
  (forall t k, fv_tm_tm_brs (open_brs_wrt_tm_rec k a t) [<=] fv_tm_tm_tm a \u fv_tm_tm_brs t) /\
  (forall t k, fv_tm_tm_co (open_co_wrt_tm_rec k a t) [<=] fv_tm_tm_tm a \u fv_tm_tm_co t) /\
  (forall t k, fv_tm_tm_constraint (open_constraint_wrt_tm_rec k a t) [<=] fv_tm_tm_tm a \u fv_tm_tm_constraint t).
Proof.
  intros a; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fv_open_tm_lower : forall a,
  (forall t k, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm_rec k a t)) /\
  (forall t k, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_tm_rec k a t)) /\
  (forall t k, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_tm_rec k a t)) /\
  (forall t k, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_tm_rec k a t)).
Proof.
  intros a; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fv_open_co_upper : forall g,
  (forall t k, fv_tm_tm_tm (open_tm_wrt_co_rec k g t) [<=] fv_tm_tm_co g \u fv_tm_tm_tm t) /\
  (forall t k, fv_tm_tm_brs (open_brs_wrt_co_rec k g t) [<=] fv_tm_tm_co g \u fv_tm_tm_brs t) /\
  (forall t k, fv_tm_tm_co (open_co_wrt_co_rec k g t) [<=] fv_tm_tm_co g \u fv_tm_tm_co t) /\
  (forall t k, fv_tm_tm_constraint (open_constraint_wrt_co_rec k g t) [<=] fv_tm_tm_co g \u fv_tm_tm_constraint t).
Proof.
  intros g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fv_open_co_lower : forall g,
  (forall t k, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_co_rec k g t)) /\
  (forall t k, fv_tm_tm_brs t [<=] fv_tm_tm_brs (open_brs_wrt_co_rec k g t)) /\
  (forall t k, fv_tm_tm_co t [<=] fv_tm_tm_co (open_co_wrt_co_rec k g t)) /\
  (forall t k, fv_tm_tm_constraint t [<=] fv_tm_tm_constraint (open_constraint_wrt_co_rec k g t)).
Proof.
  intros g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_open_tm_upper : forall a,
  (forall t k, fvc_tm (open_tm_wrt_tm_rec k a t) [<=] fvc_tm a \u fvc_tm t) /\
  (forall t k, fvc_brs (open_brs_wrt_tm_rec k a t) [<=] fvc_tm a \u fvc_brs t) /\
  (forall t k, fvc_co (open_co_wrt_tm_rec k a t) [<=] fvc_tm a \u fvc_co t) /\
  (forall t k, fvc_constraint (open_constraint_wrt_tm_rec k a t) [<=] fvc_tm a \u fvc_constraint t).
Proof.
  intros a; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_open_tm_lower : forall a,
  (forall t k, fvc_tm t [<=] fvc_tm (open_tm_wrt_tm_rec k a t)) /\
  (forall t k, fvc_brs t [<=] fvc_brs (open_brs_wrt_tm_rec k a t)) /\
  (forall t k, fvc_co t [<=] fvc_co (open_co_wrt_tm_rec k a t)) /\
  (forall t k, fvc_constraint t [<=] fvc_constraint (open_constraint_wrt_tm_rec k a t)).
Proof.
  intros a; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_open_co_upper : forall g,
  (forall t k, fvc_tm (open_tm_wrt_co_rec k g t) [<=] fvc_co g \u fvc_tm t) /\
  (forall t k, fvc_brs (open_brs_wrt_co_rec k g t) [<=] fvc_co g \u fvc_brs t) /\
  (forall t k, fvc_co (open_co_wrt_co_rec k g t) [<=] fvc_co g \u fvc_co t) /\
  (forall t k, fvc_constraint (open_constraint_wrt_co_rec k g t) [<=] fvc_co g \u fvc_constraint t).
Proof.
  intros g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

Lemma fvc_open_co_lower : forall g,
  (forall t k, fvc_tm t [<=] fvc_tm (open_tm_wrt_co_rec k g t)) /\
  (forall t k, fvc_brs t [<=] fvc_brs (open_brs_wrt_co_rec k g t)) /\
  (forall t k, fvc_co t [<=] fvc_co (open_co_wrt_co_rec k g t)) /\
  (forall t k, fvc_constraint t [<=] fvc_constraint (open_constraint_wrt_co_rec k g t)).
Proof.
  intros g; apply tm_brs_co_constraint_mutind; fv_t.
Qed.

(* ---- erasure ---- *)
Ltac er_t :=
  intros; simpl in *; lt_cases; simpl in *;
  repeat match goal with r : relflag |- _ => destruct r end; simpl in *;
  try (match goal with |- context [if ?a == ?b then _ else _] => destruct (a == b) end); simpl in *;
  try reflexivity; try (eauto; fail); try (f_equal; eauto; fail); try (f_equal; eauto).

Lemma erase_open_tm :
  (forall t k a, erase_tm (open_tm_wrt_tm_rec k a t) = open_tm_wrt_tm_rec k (erase_tm a) (erase_tm t)) /\
  (forall t k a, erase_brs (open_brs_wrt_tm_rec k a t) = open_brs_wrt_tm_rec k (erase_tm a) (erase_brs t)) /\
  (forall t:co, True) /\
  (forall t k a, erase_constraint (open_constraint_wrt_tm_rec k a t) = open_constraint_wrt_tm_rec k (erase_tm a) (erase_constraint t)).
Proof.
  apply tm_brs_co_constraint_mutind; er_t.
Qed.

Lemma erase_open_co :
  (forall t k g, erase_tm (open_tm_wrt_co_rec k g t) = erase_tm t) /\
  (forall t k g, erase_brs (open_brs_wrt_co_rec k g t) = erase_brs t) /\
  (forall t:co, True) /\
  (forall t k g, erase_constraint (open_constraint_wrt_co_rec k g t) = erase_constraint t).
Proof.
  apply tm_brs_co_constraint_mutind; er_t.
Qed.

Lemma erase_tsub : forall x b,
  (forall t, erase_tm (tsub_tm x b t) = tsub_tm x (erase_tm b) (erase_tm t)) /\
  (forall t, erase_brs (tsub_brs x b t) = tsub_brs x (erase_tm b) (erase_brs t)) /\
  (forall t:co, True) /\
  (forall t, erase_constraint (tsub_constraint x b t) = tsub_constraint x (erase_tm b) (erase_constraint t)).
Proof.
  intros x b; apply tm_brs_co_constraint_mutind; er_t.
Qed.

Lemma erase_csub : forall x g,
  (forall t, erase_tm (csub_tm x g t) = erase_tm t) /\
  (forall t, erase_brs (csub_brs x g t) = erase_brs t) /\
  (forall t:co, True) /\
  (forall t, erase_constraint (csub_constraint x g t) = erase_constraint t).
Proof.
  intros x g; apply tm_brs_co_constraint_mutind; er_t.
Qed.

Lemma fv_erase :
  (forall t, fv_tm_tm_tm (erase_tm t) [<=] fv_tm_tm_tm t) /\
  (forall t, fv_tm_tm_brs (erase_brs t) [<=] fv_tm_tm_brs t) /\
  (forall t:co, True) /\
  (forall t, fv_tm_tm_constraint (erase_constraint t) [<=] fv_tm_tm_constraint t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with r : relflag |- _ => destruct r end; simpl in *; try fsetdec.
Qed.

Lemma ok_erase :
  (forall t n m, ok_tm n m t -> forall m', ok_tm n m' (erase_tm t)) /\
  (forall t n m, ok_brs n m t -> forall m', ok_brs n m' (erase_brs t)) /\
  (forall t:co, True) /\
  (forall t n m, ok_constraint n m t -> forall m', ok_constraint n m' (erase_constraint t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *; destr_all;
  repeat match goal with r : relflag |- _ => destruct r end; simpl in *;
  repeat split; eauto.
Qed.

(* ---- injectivity of opening by a fresh variable ---- *)
Ltac inj_t :=
  intros; 
  match goal with s : _ |- _ => idtac end;
  repeat match goal with
  | H : _ = _ |- _ => revert H
  end;
  idtac.

Lemma open_tm_inj :
  (forall t s k x, x `notin` fv_tm_tm_tm t -> x `notin` fv_tm_tm_tm s ->
     open_tm_wrt_tm_rec k (a_Var_f x) t = open_tm_wrt_tm_rec k (a_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fv_tm_tm_brs t -> x `notin` fv_tm_tm_brs s ->
     open_brs_wrt_tm_rec k (a_Var_f x) t = open_brs_wrt_tm_rec k (a_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fv_tm_tm_co t -> x `notin` fv_tm_tm_co s ->
     open_co_wrt_tm_rec k (a_Var_f x) t = open_co_wrt_tm_rec k (a_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fv_tm_tm_constraint t -> x `notin` fv_tm_tm_constraint s ->
     open_constraint_wrt_tm_rec k (a_Var_f x) t = open_constraint_wrt_tm_rec k (a_Var_f x) s -> t = s).
Proof.
  apply tm_brs_co_constraint_mutind; intros;
  match goal with
  | E : _ = open_tm_wrt_tm_rec _ _ ?s |- _ => destruct s
  | E : _ = open_brs_wrt_tm_rec _ _ ?s |- _ => destruct s
  | E : _ = open_co_wrt_tm_rec _ _ ?s |- _ => destruct s
  | E : _ = open_constraint_wrt_tm_rec _ _ ?s |- _ => destruct s
  end; simpl in *; lt_cases; simpl in *;
  try discriminate;
  repeat match goal with H : _ = _ |- _ => injection H; clear H; intros end; subst;
  destruct_notin; try (exfalso; fsetdec); try lia; try reflexivity;
  f_equal; try lia; eauto.
Qed.

Lemma open_co_inj :
  (forall t s k x, x `notin` fvc_tm t -> x `notin` fvc_tm s ->
     open_tm_wrt_co_rec k (g_Var_f x) t = open_tm_wrt_co_rec k (g_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fvc_brs t -> x `notin` fvc_brs s ->
     open_brs_wrt_co_rec k (g_Var_f x) t = open_brs_wrt_co_rec k (g_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fvc_co t -> x `notin` fvc_co s ->
     open_co_wrt_co_rec k (g_Var_f x) t = open_co_wrt_co_rec k (g_Var_f x) s -> t = s) /\
  (forall t s k x, x `notin` fvc_constraint t -> x `notin` fvc_constraint s ->
     open_constraint_wrt_co_rec k (g_Var_f x) t = open_constraint_wrt_co_rec k (g_Var_f x) s -> t = s).
Proof.
  apply tm_brs_co_constraint_mutind; intros;
  match goal with
  | E : _ = open_tm_wrt_co_rec _ _ ?s |- _ => destruct s
  | E : _ = open_brs_wrt_co_rec _ _ ?s |- _ => destruct s
  | E : _ = open_co_wrt_co_rec _ _ ?s |- _ => destruct s
  | E : _ = open_constraint_wrt_co_rec _ _ ?s |- _ => destruct s
  end; simpl in *; lt_cases; simpl in *;
  try discriminate;
  repeat match goal with H : _ = _ |- _ => injection H; clear H; intros end; subst;
  destruct_notin; try (exfalso; fsetdec); try lia; try reflexivity;
  f_equal; try lia; eauto.
Qed.

(* ---- opening by a variable is substitution ---- *)
Lemma ite_neq_atom : forall (x y:atom) (A:Type) (a b:A), x <> y -> (if x == y then a else b) = b.
Proof. intros. destruct (x == y); [congruence | reflexivity]. Qed.
Lemma ite_eq_atom : forall (x:atom) (A:Type) (a b:A), (if x == x then a else b) = a.
Proof. intros. destruct (x == x); [reflexivity | congruence]. Qed.

Lemma open_tm_tsub : forall t x a, x `notin` fv_tm_tm_tm t -> ok_tm 0 0 a ->
  open_tm_wrt_tm t a = tsub_tm x a (open_tm_wrt_tm t (a_Var_f x)).
Proof.
  intros. unfold open_tm_wrt_tm.
  rewrite (proj1 tsub_open_tm); auto. simpl. rewrite ite_eq_atom.
  rewrite (proj1 tsub_fresh t x a); auto.
Qed.

Lemma open_tm_co_csub : forall t c g, c `notin` fvc_tm t -> ok_co 0 0 g ->
  open_tm_wrt_co t g = csub_tm c g (open_tm_wrt_co t (g_Var_f c)).
Proof.
  intros. unfold open_tm_wrt_co.
  rewrite (proj1 csub_open_co); auto. simpl. rewrite ite_eq_atom.
  rewrite (proj1 csub_fresh t c g); auto.
Qed.

Lemma open_co_tsub : forall t x a, x `notin` fv_tm_tm_co t -> ok_tm 0 0 a ->
  open_co_wrt_tm t a = tsub_co x a (open_co_wrt_tm t (a_Var_f x)).
Proof.
  intros. unfold open_co_wrt_tm.
  rewrite (proj1 (proj2 (proj2 tsub_open_tm))); auto. simpl. rewrite ite_eq_atom.
  rewrite (proj1 (proj2 (proj2 tsub_fresh)) t x a); auto.
Qed.

Lemma open_co_co_csub : forall t c g, c `notin` fvc_co t -> ok_co 0 0 g ->
  open_co_wrt_co t g = csub_co c g (open_co_wrt_co t (g_Var_f c)).
Proof.
  intros. unfold open_co_wrt_co.
  rewrite (proj1 (proj2 (proj2 csub_open_co))); auto. simpl. rewrite ite_eq_atom.
  rewrite (proj1 (proj2 (proj2 csub_fresh)) t c g); auto.
Qed.

(* substitution of a variable commutes with opening by a different variable *)
Lemma tsub_open_tm_var : forall t x b y, ok_tm 0 0 b -> y <> x ->
  tsub_tm x b (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (tsub_tm x b t) (a_Var_f y).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite (proj1 tsub_open_tm); auto. simpl. rewrite ite_neq_atom; auto.
Qed.

Lemma tsub_open_co_var : forall t x b c, ok_tm 0 0 b ->
  tsub_tm x b (open_tm_wrt_co t (g_Var_f c)) = open_tm_wrt_co (tsub_tm x b t) (g_Var_f c).
Proof.
  intros. unfold open_tm_wrt_co. rewrite (proj1 tsub_open_co); auto.
Qed.

Lemma tsub_open_tm_var_co : forall t x b y, ok_tm 0 0 b -> y <> x ->
  tsub_co x b (open_co_wrt_tm t (a_Var_f y)) = open_co_wrt_tm (tsub_co x b t) (a_Var_f y).
Proof.
  intros. unfold open_co_wrt_tm. rewrite (proj1 (proj2 (proj2 tsub_open_tm))); auto. simpl.
  rewrite ite_neq_atom; auto.
Qed.

Lemma tsub_open_co_var_co : forall t x b c, ok_tm 0 0 b ->
  tsub_co x b (open_co_wrt_co t (g_Var_f c)) = open_co_wrt_co (tsub_co x b t) (g_Var_f c).
Proof.
  intros. unfold open_co_wrt_co. rewrite (proj1 (proj2 (proj2 tsub_open_co))); auto.
Qed.

Lemma csub_open_tm_var : forall t c g y, ok_co 0 0 g ->
  csub_tm c g (open_tm_wrt_tm t (a_Var_f y)) = open_tm_wrt_tm (csub_tm c g t) (a_Var_f y).
Proof.
  intros. unfold open_tm_wrt_tm. rewrite (proj1 csub_open_tm); auto.
Qed.

Lemma csub_open_tm_var_co : forall t c g y, ok_co 0 0 g ->
  csub_co c g (open_co_wrt_tm t (a_Var_f y)) = open_co_wrt_tm (csub_co c g t) (a_Var_f y).
Proof.
  intros. unfold open_co_wrt_tm. rewrite (proj1 (proj2 (proj2 csub_open_tm))); auto.
Qed.

Lemma csub_open_co_var : forall t c g c', ok_co 0 0 g -> c' <> c ->
  csub_tm c g (open_tm_wrt_co t (g_Var_f c')) = open_tm_wrt_co (csub_tm c g t) (g_Var_f c').
Proof.
  intros. unfold open_tm_wrt_co. rewrite (proj1 csub_open_co); auto. simpl.
  rewrite ite_neq_atom; auto.
Qed.

Lemma csub_open_co_var_co : forall t c g c', ok_co 0 0 g -> c' <> c ->
  csub_co c g (open_co_wrt_co t (g_Var_f c')) = open_co_wrt_co (csub_co c g t) (g_Var_f c').
Proof.
  intros. unfold open_co_wrt_co. rewrite (proj1 (proj2 (proj2 csub_open_co))); auto. simpl.
  rewrite ite_neq_atom; auto.
Qed.

Definition tsub_sort (x:var) (b:tm) (s:sort) : sort :=
  match s with Tm a => Tm (tsub_tm x b a) | Co phi => Co (tsub_constraint x b phi) end.
Definition csub_sort (c:var) (g:co) (s:sort) : sort :=
  match s with Tm a => Tm (csub_tm c g a) | Co phi => Co (csub_constraint c g phi) end.

(* ===== Infra4.v ===== *)

Scheme AnnPropWff_ind' := Induction for AnnPropWff Sort Prop
  with AnnTyping_ind' := Induction for AnnTyping Sort Prop
  with AnnIso_ind' := Induction for AnnIso Sort Prop
  with AnnDefEq_ind' := Induction for AnnDefEq Sort Prop
  with AnnCtx_ind' := Induction for AnnCtx Sort Prop
  with AnnSig_ind' := Induction for AnnSig Sort Prop.
Combined Scheme Ann_mutind from AnnPropWff_ind', AnnTyping_ind', AnnIso_ind', AnnDefEq_ind', AnnCtx_ind', AnnSig_ind'.

Scheme Par_ind' := Induction for Par Sort Prop
  with MultiPar_ind' := Induction for MultiPar Sort Prop
  with joins_ind' := Induction for joins Sort Prop.
Combined Scheme Par_mutind from Par_ind', MultiPar_ind', joins_ind'.

Scheme Value_ind' := Induction for Value Sort Prop
  with CoercedValue_ind' := Induction for CoercedValue Sort Prop.
Combined Scheme Value_mutind from Value_ind', CoercedValue_ind'.

Lemma an_toplevel_binds : forall F a A, binds F (Ax a A) an_toplevel -> F = Fix /\ a = FixDef /\ A = FixTy.
Proof.
  intros. unfold an_toplevel in H. 
  apply binds_one_iff in H. destruct H as [? H]. inversion H; auto.
Qed.

(* ---- contexts: free variables ---- *)
Definition fv_sort (s:sort) : vars :=
  match s with Tm a => fv_tm_tm_tm a | Co phi => fv_tm_tm_constraint phi end.
Fixpoint fv_ctx (G:context) : vars :=
  match G with nil => {} | (_,s)::G' => fv_sort s \u fv_ctx G' end.
Definition fvc_sort (s:sort) : vars :=
  match s with Tm a => fvc_tm a | Co phi => fvc_constraint phi end.
Fixpoint fvc_ctx (G:context) : vars :=
  match G with nil => {} | (_,s)::G' => fvc_sort s \u fvc_ctx G' end.

(* ===== PartW1.v ===== *)

(* ------------------------------------------------------------------ *)
(* contexts of derivations *)
Lemma tw_ctx_all :
  (forall G phi, AnnPropWff G phi -> AnnCtx G) /\
  (forall G a A, AnnTyping G a A -> AnnCtx G) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> AnnCtx G) /\
  (forall G D g a b, AnnDefEq G D g a b -> AnnCtx G) /\
  (forall G, AnnCtx G -> True) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind; intros; eauto.
Qed.

Lemma ann_ctx_typing : forall G a A, AnnTyping G a A -> AnnCtx G.
Proof. intros; eapply (proj1 (proj2 tw_ctx_all)); eauto. Qed.
Lemma ann_ctx_defeq : forall G D g a b, AnnDefEq G D g a b -> AnnCtx G.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 tw_ctx_all)))); eauto. Qed.
Lemma ann_ctx_iso : forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> AnnCtx G.
Proof. intros; eapply (proj1 (proj2 (proj2 tw_ctx_all))); eauto. Qed.
Lemma ann_ctx_wff : forall G phi, AnnPropWff G phi -> AnnCtx G.
Proof. intros; eapply (proj1 tw_ctx_all); eauto. Qed.

Lemma tw_ctx_inv_tm : forall G x A, AnnCtx (x ~ Tm A ++ G) ->
  AnnCtx G /\ AnnTyping G A a_Star /\ x `notin` dom G.
Proof. intros. inversion H; subst; auto. Qed.
Lemma tw_ctx_inv_co : forall G x phi, AnnCtx (x ~ Co phi ++ G) ->
  AnnCtx G /\ AnnPropWff G phi /\ x `notin` dom G.
Proof. intros. inversion H; subst; auto. Qed.

Lemma tw_uniq_all :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> True) /\
  (forall G D g a b, AnnDefEq G D g a b -> True) /\
  (forall G, AnnCtx G -> uniq G) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind; intros; auto.
  all: try (apply uniq_push; auto; fail).
Qed.

Lemma ann_ctx_uniq : forall G, AnnCtx G -> uniq G.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 (proj2 tw_uniq_all))))); eauto. Qed.

(* ------------------------------------------------------------------ *)
(* monotonicity *)
Lemma tw_mono_all :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> forall D', D [<=] D' -> AnnIso G D' g phi1 phi2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D', D [<=] D' -> AnnDefEq G D' g a b) /\
  (forall G, AnnCtx G -> True) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind; intros; auto.
  all: try (econstructor; eauto; fail).
Qed.

Lemma ann_defeq_mono : forall G D g a b, AnnDefEq G D g a b ->
  forall D', D [<=] D' -> AnnDefEq G D' g a b.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 tw_mono_all)))) ; eauto. Qed.
Lemma ann_iso_mono : forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
  forall D', D [<=] D' -> AnnIso G D' g phi1 phi2.
Proof. intros; eapply (proj1 (proj2 (proj2 tw_mono_all))) ; eauto. Qed.

(* ------------------------------------------------------------------ *)
(* ok-ness *)
Lemma tw_oi_tm : forall t x, ok_tm 0 0 (open_tm_wrt_tm t (a_Var_f x)) -> ok_tm 1 0 t.
Proof. intros. exact (proj1 ok_open_tm_inv t 0 0 x H). Qed.
Lemma tw_oi_tm_co : forall t x, ok_tm 0 0 (open_tm_wrt_co t (g_Var_f x)) -> ok_tm 0 1 t.
Proof. intros. exact (proj1 ok_open_co_inv t 0 0 x H). Qed.
Lemma tw_oi_co_tm : forall t x, ok_co 0 0 (open_co_wrt_tm t (a_Var_f x)) -> ok_co 1 0 t.
Proof. intros. exact (proj1 (proj2 (proj2 ok_open_tm_inv)) t 0 0 x H). Qed.
Lemma tw_oi_co_co : forall t x, ok_co 0 0 (open_co_wrt_co t (g_Var_f x)) -> ok_co 0 1 t.
Proof. intros. exact (proj1 (proj2 (proj2 ok_open_co_inv)) t 0 0 x H). Qed.
Lemma tw_o_tm : forall t a, ok_tm 1 0 t -> ok_tm 0 0 a -> ok_tm 0 0 (open_tm_wrt_tm t a).
Proof. intros. exact (proj1 ok_open_tm t 0 0 a H H0). Qed.
Lemma tw_o_co : forall t g, ok_tm 0 1 t -> ok_co 0 0 g -> ok_tm 0 0 (open_tm_wrt_co t g).
Proof. intros. exact (proj1 ok_open_co t 0 0 g H H0). Qed.

Ltac tw_clean :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  end.

Definition tw_ok_ctx (G:context) : Prop :=
  (forall x A, binds x (Tm A) G -> ok_tm 0 0 A) /\
  (forall c phi, binds c (Co phi) G -> ok_constraint 0 0 phi).

Lemma tw_ok_all :
  (forall G phi, AnnPropWff G phi -> ok_constraint 0 0 phi) /\
  (forall G a A, AnnTyping G a A -> ok_tm 0 0 a /\ ok_tm 0 0 A) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
     ok_co 0 0 g /\ ok_constraint 0 0 phi1 /\ ok_constraint 0 0 phi2) /\
  (forall G D g a b, AnnDefEq G D g a b -> ok_co 0 0 g /\ ok_tm 0 0 a /\ ok_tm 0 0 b) /\
  (forall G, AnnCtx G -> tw_ok_ctx G) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind.
  (* generic cases first; manual ones are solved by bullets below via `try` *)
  all: try (intros; simpl in *; tw_clean; repeat split; auto; fail).
  - (* Var *)
    intros G x A a IH b. split; [exact I|]. exact (proj1 IH x A b).
  - (* Pi *)
    intros L G rho A B a IHa a0 IHa0.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_tm.
  - (* Abs *)
    intros L G rho A a B a0 IH0 a1 IH1 r.
    destruct (atom_fresh L) as [x Hx].
    specialize (IH1 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_tm.
  - (* App *)
    intros G b rho a B A a0 IH0 a1 IH1.
    simpl in *. tw_clean.
    repeat split; auto. apply tw_o_tm; auto.
  - (* CPi *)
    intros L G phi B a IHa a0 IHa0.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa0 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_tm_co.
  - (* CAbs *)
    intros L G phi a B a0 IH0 a1 IH1.
    destruct (atom_fresh L) as [x Hx].
    specialize (IH1 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_tm_co.
  - (* CApp *)
    intros G a1 g B a b A1 a0 IH0 a2 IH2.
    simpl in *. tw_clean.
    repeat split; auto. apply tw_o_co; auto.
  - (* Assn *)
    intros G D c a b A a0 IH b0 i.
    split; [exact I|].
    pose proof (proj2 IH c _ b0) as H. simpl in H. tw_clean. auto.
  - (* PiCong *)
    intros L G D rho g1 g2 A1 B1 A2 B3 B2 a IHa a0 IHa0 e a1 IH1 a2 IH2 a3 IH3.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa0 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_co_tm.
  - (* AbsCong *)
    intros L G D rho g1 g2 A1 b1 A2 b3 b2 B a IHa a0 IHa0 e a1 IH1 a2 IH2 r1 r3 a3 IH3.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa0 x Hx). simpl in *. tw_clean.
    pose proof (e x Hx) as E.
    assert (ok_tm 0 0 (open_tm_wrt_tm b3 (a_Var_f x))).
    { rewrite E. apply tw_o_tm; simpl; auto. }
    repeat split; eauto using tw_oi_co_tm, tw_oi_tm.
  - (* PiSnd *)
    intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 a IHa a0 IH0 a3 IH3 a4 IH4.
    simpl in *. tw_clean.
    repeat split; auto; apply tw_o_tm; auto.
  - (* CPiCong *)
    intros L G D g1 g3 phi1 B1 phi2 B3 B2 a IHa a0 IHa0 e a1 IH1 a2 IH2 a3 IH3.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa0 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_co_co.
  - (* CAbsCong *)
    intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 a IHa a0 IHa0 e a4 IH4 a5 IH5 a6 IH6 a7 IH7.
    destruct (atom_fresh L) as [x Hx].
    specialize (IHa0 x Hx). simpl in *. tw_clean.
    repeat split; eauto using tw_oi_co_co.
  - (* CPiSnd *)
    intros G D g1 g2 g3 B1 B2 a a' A b b' B a0 IH0 a1 IH1 a2 IH2.
    simpl in *. tw_clean.
    repeat split; auto; apply tw_o_co; auto.
  - (* Empty *)
    split; intros; apply binds_nil_iff in H; contradiction.
  - (* ConsTm *)
    intros G x A a IHa a0 IH0 n.
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[E1 E2]|Hb];
      first [ discriminate | idtac ].
    + inversion E2; subst. exact (proj1 IH0).
    + exact (proj1 IHa y B Hb).
    + exact (proj2 IHa y B Hb).
  - (* ConsCo *)
    intros G c phi a IHa a0 IH0 n.
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[E1 E2]|Hb];
      first [ discriminate | idtac ].
    + exact (proj1 IHa y B Hb).
    + inversion E2; subst. exact IH0.
    + exact (proj2 IHa y B Hb).
Qed.

Lemma ann_ok_typing : forall G a A, AnnTyping G a A -> ok_tm 0 0 a /\ ok_tm 0 0 A.
Proof. intros; eapply (proj1 (proj2 tw_ok_all)); eauto. Qed.
Lemma ann_ok_wff : forall G phi, AnnPropWff G phi -> ok_constraint 0 0 phi.
Proof. intros; eapply (proj1 tw_ok_all); eauto. Qed.
Lemma ann_ok_defeq : forall G D g a b, AnnDefEq G D g a b ->
  ok_co 0 0 g /\ ok_tm 0 0 a /\ ok_tm 0 0 b.
Proof. intros; eapply (proj1 (proj2 (proj2 (proj2 tw_ok_all)))); eauto. Qed.
Lemma ann_ok_iso : forall G D g phi1 phi2, AnnIso G D g phi1 phi2 ->
  ok_co 0 0 g /\ ok_constraint 0 0 phi1 /\ ok_constraint 0 0 phi2.
Proof. intros; eapply (proj1 (proj2 (proj2 tw_ok_all))); eauto. Qed.

(* ------------------------------------------------------------------ *)
(* weakening *)
Lemma tw_inv_pi : forall G rho A B T, AnnTyping G (a_Pi rho A B) T -> AnnTyping G A a_Star.
Proof. intros. inversion H; subst; auto. Qed.
Lemma tw_inv_cpi : forall G phi B T, AnnTyping G (a_CPi phi B) T -> AnnPropWff G phi.
Proof. intros. inversion H; subst; auto. Qed.
Lemma tw_inv_cabs : forall G phi b T, AnnTyping G (a_CAbs phi b) T -> AnnPropWff G phi.
Proof. intros. inversion H; subst; auto. Qed.

Lemma tw_dom_sub : forall (G1 G' G0 : context), dom (G1 ++ G0) [<=] dom (G1 ++ G' ++ G0).
Proof. intros. rewrite !dom_app. fsetdec. Qed.
Hint Resolve tw_dom_sub : tw.

Lemma tw_binds_wk : forall (G1 G' G0 : context) x s, binds x s (G1 ++ G0) -> binds x s (G1 ++ G' ++ G0).
Proof.
  intros. apply binds_app_iff in H. apply binds_app_iff. destruct H; auto.
  all: try (right; apply binds_app_iff; auto).
Qed.
Hint Resolve tw_binds_wk : tw.

Lemma tw_weaken_all :
  (forall G phi, AnnPropWff G phi -> forall G1 G0, G = G1 ++ G0 -> forall G',
      AnnCtx (G1 ++ G' ++ G0) -> AnnPropWff (G1 ++ G' ++ G0) phi) /\
  (forall G a A, AnnTyping G a A -> forall G1 G0, G = G1 ++ G0 -> forall G',
      AnnCtx (G1 ++ G' ++ G0) -> AnnTyping (G1 ++ G' ++ G0) a A) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> forall G1 G0, G = G1 ++ G0 -> forall G' D',
      AnnCtx (G1 ++ G' ++ G0) -> D [<=] D' -> AnnIso (G1 ++ G' ++ G0) D' g phi1 phi2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall G1 G0, G = G1 ++ G0 -> forall G' D',
      AnnCtx (G1 ++ G' ++ G0) -> D [<=] D' -> AnnDefEq (G1 ++ G' ++ G0) D' g a b) /\
  (forall G, AnnCtx G -> True) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind.
  all: try (intros; subst; econstructor; eauto 3 with tw; fail).
  - (* Pi *)
    intros L G rho A B a IHa a0 IHa0 G1 G0 Heq G' Hctx; subst.
    pose proof (IHa0 G1 G0 eq_refl G' Hctx) as HA.
    apply An_Pi with (L := L \u dom (G1 ++ G' ++ G0)); [|exact HA].
    intros x Hx.
    refine (IHa x _ (x ~ Tm A ++ G1) G0 eq_refl G' _); [fsetdec|].
    apply An_ConsTm; [exact Hctx | exact HA | fsetdec].
  - (* Abs *)
    intros L G rho A a B a0 IH0 a1 IH1 r G1 G0 Heq G' Hctx; subst.
    pose proof (IH0 G1 G0 eq_refl G' Hctx) as HA.
    apply An_Abs with (L := L \u dom (G1 ++ G' ++ G0)); [exact HA| |].
    + intros x Hx.
      refine (IH1 x _ (x ~ Tm A ++ G1) G0 eq_refl G' _); [fsetdec|].
      apply An_ConsTm; [exact Hctx | exact HA | fsetdec].
    + intros x Hx. apply r. fsetdec.
  - (* CPi *)
    intros L G phi B a IHa a0 IHa0 G1 G0 Heq G' Hctx; subst.
    pose proof (IHa G1 G0 eq_refl G' Hctx) as HA.
    apply An_CPi with (L := L \u dom (G1 ++ G' ++ G0)); [exact HA|].
    intros x Hx.
    refine (IHa0 x _ (x ~ Co phi ++ G1) G0 eq_refl G' _); [fsetdec|].
    apply An_ConsCo; [exact Hctx | exact HA | fsetdec].
  - (* CAbs *)
    intros L G phi a B a0 IH0 a1 IH1 G1 G0 Heq G' Hctx; subst.
    pose proof (IH0 G1 G0 eq_refl G' Hctx) as HA.
    apply An_CAbs with (L := L \u dom (G1 ++ G' ++ G0)); [exact HA|].
    intros x Hx.
    refine (IH1 x _ (x ~ Co phi ++ G1) G0 eq_refl G' _); [fsetdec|].
    apply An_ConsCo; [exact Hctx | exact HA | fsetdec].
  - (* PiCong *)
    intros L G D rho g1 g2 A1 B1 A2 B3 B2 a IHa a0 IHa0 e a1 IH1 a2 IH2 a3 IH3 G1 G0 Heq G' D' Hctx Hsub; subst.
    pose proof (IH1 G1 G0 eq_refl G' Hctx) as HP1.
    pose proof (tw_inv_pi _ _ _ _ _ HP1) as HA.
    apply An_PiCong with (L := L \u dom (G1 ++ G' ++ G0)) (B2 := B2).
    + eauto with tw.
    + intros x Hx.
      refine (IHa0 x _ (x ~ Tm A1 ++ G1) G0 eq_refl G' D' _ Hsub); [fsetdec|].
      apply An_ConsTm; [exact Hctx | exact HA | fsetdec].
    + intros x Hx. apply e. fsetdec.
    + exact HP1.
    + eauto with tw.
    + eauto with tw.
  - (* AbsCong *)
    intros L G D rho g1 g2 A1 b1 A2 b3 b2 B a IHa a0 IHa0 e a1 IH1 a2 IH2 r1 r3 a3 IH3 G1 G0 Heq G' D' Hctx Hsub; subst.
    pose proof (IH1 G1 G0 eq_refl G' Hctx) as HA.
    apply An_AbsCong with (L := L \u dom (G1 ++ G' ++ G0)) (b2 := b2) (B := B).
    + eauto with tw.
    + intros x Hx.
      refine (IHa0 x _ (x ~ Tm A1 ++ G1) G0 eq_refl G' D' _ Hsub); [fsetdec|].
      apply An_ConsTm; [exact Hctx | exact HA | fsetdec].
    + intros x Hx. apply e. fsetdec.
    + exact HA.
    + eauto with tw.
    + intros x Hx. apply r1. fsetdec.
    + intros x Hx. apply r3. fsetdec.
    + eauto with tw.
  - (* CPiCong *)
    intros L G D g1 g3 phi1 B1 phi2 B3 B2 a IHa a0 IHa0 e a1 IH1 a2 IH2 a3 IH3 G1 G0 Heq G' D' Hctx Hsub; subst.
    pose proof (IH1 G1 G0 eq_refl G' Hctx) as HP1.
    pose proof (tw_inv_cpi _ _ _ _ HP1) as HA.
    apply An_CPiCong with (L := L \u dom (G1 ++ G' ++ G0)) (B2 := B2).
    + eauto with tw.
    + intros x Hx.
      refine (IHa0 x _ (x ~ Co phi1 ++ G1) G0 eq_refl G' D' _ Hsub); [fsetdec|].
      apply An_ConsCo; [exact Hctx | exact HA | fsetdec].
    + intros x Hx. apply e. fsetdec.
    + exact HP1.
    + eauto with tw.
    + eauto with tw.
  - (* CAbsCong *)
    intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 a IHa a0 IHa0 e a4 IH4 a5 IH5 a6 IH6 a7 IH7 G1 G0 Heq G' D' Hctx Hsub; subst.
    pose proof (IH4 G1 G0 eq_refl G' Hctx) as HP1.
    pose proof (tw_inv_cabs _ _ _ _ HP1) as HA.
    apply An_CAbsCong with (L := L \u dom (G1 ++ G' ++ G0)) (a2 := a2) (B1 := B1) (B := B) (B2 := B2).
    + eauto with tw.
    + intros x Hx.
      refine (IHa0 x _ (x ~ Co phi1 ++ G1) G0 eq_refl G' D' _ Hsub); [fsetdec|].
      apply An_ConsCo; [exact Hctx | exact HA | fsetdec].
    + intros x Hx. apply e. fsetdec.
    + exact HP1.
    + eauto with tw.
    + eauto with tw.
    + eauto with tw.
Qed.

Lemma ann_weaken_typing : forall G1 G0 a A, AnnTyping (G1 ++ G0) a A ->
  forall G', AnnCtx (G1 ++ G' ++ G0) -> AnnTyping (G1 ++ G' ++ G0) a A.
Proof. intros. eapply (proj1 (proj2 tw_weaken_all)); eauto. Qed.
Lemma ann_weaken_wff : forall G1 G0 phi, AnnPropWff (G1 ++ G0) phi ->
  forall G', AnnCtx (G1 ++ G' ++ G0) -> AnnPropWff (G1 ++ G' ++ G0) phi.
Proof. intros. eapply (proj1 tw_weaken_all); eauto. Qed.
Lemma ann_weaken_defeq : forall G1 G0 D g a b, AnnDefEq (G1 ++ G0) D g a b ->
  forall G' D', AnnCtx (G1 ++ G' ++ G0) -> D [<=] D' -> AnnDefEq (G1 ++ G' ++ G0) D' g a b.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 tw_weaken_all)))); eauto. Qed.
Lemma ann_weaken_iso : forall G1 G0 D g phi1 phi2, AnnIso (G1 ++ G0) D g phi1 phi2 ->
  forall G' D', AnnCtx (G1 ++ G' ++ G0) -> D [<=] D' -> AnnIso (G1 ++ G' ++ G0) D' g phi1 phi2.
Proof. intros. eapply (proj1 (proj2 (proj2 tw_weaken_all))); eauto. Qed.

(* ------------------------------------------------------------------ *)
(* contexts bind well-formed sorts *)
Definition tw_bind_ctx (G:context) : Prop :=
  (forall x A, binds x (Tm A) G -> AnnTyping G A a_Star) /\
  (forall c phi, binds c (Co phi) G -> AnnPropWff G phi).

Lemma tw_binds_all :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> True) /\
  (forall G D g a b, AnnDefEq G D g a b -> True) /\
  (forall G, AnnCtx G -> tw_bind_ctx G) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind; intros; auto.
  - split; intros; apply binds_nil_iff in H; contradiction.
  - (* ConsTm *)
    rename a into Hc. rename a0 into HA. destruct H as [IH1 IH2].
    assert (Hc' : AnnCtx (x ~ Tm A ++ G)) by (apply An_ConsTm; auto).
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[E1 E2]|Hb];
      first [ discriminate | idtac ].
    + inversion E2; subst.
      exact (ann_weaken_typing nil G _ _ HA (x ~ Tm _) Hc').
    + exact (ann_weaken_typing nil G _ _ (IH1 y B Hb) (x ~ Tm A) Hc').
    + exact (ann_weaken_wff nil G _ (IH2 y B Hb) (x ~ Tm A) Hc').
  - (* ConsCo *)
    rename a into Hc. rename a0 into HA. destruct H as [IH1 IH2].
    assert (Hc' : AnnCtx (c ~ Co phi ++ G)) by (apply An_ConsCo; auto).
    split; intros y B Hb; apply binds_cons_iff in Hb; destruct Hb as [[E1 E2]|Hb];
      first [ discriminate | idtac ].
    + exact (ann_weaken_typing nil G _ _ (IH1 y B Hb) (c ~ Co phi) Hc').
    + inversion E2; subst.
      exact (ann_weaken_wff nil G _ HA (c ~ Co _) Hc').
    + exact (ann_weaken_wff nil G _ (IH2 y B Hb) (c ~ Co phi) Hc').
Qed.

Lemma ann_ctx_binds_tm : forall G x A, AnnCtx G -> binds x (Tm A) G ->
  AnnTyping G A a_Star.
Proof. intros. exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 tw_binds_all)))) _ H) _ _ H0). Qed.
Lemma ann_ctx_binds_co : forall G c phi, AnnCtx G -> binds c (Co phi) G ->
  AnnPropWff G phi.
Proof. intros. exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 tw_binds_all)))) _ H) _ _ H0). Qed.

(* ===== PartTS.v ===== *)

(* ================= tag tt_ : substitution of a term for a term variable ================= *)

(* ---- local closure / lc preserved ---- *)
Lemma tt_lc_tsub_tm : forall t x b, ok_tm 0 0 b -> lc_tm t -> lc_tm (tsub_tm x b t).
Proof.
  intros. apply (proj1 ok_lc). apply (proj1 ok_tsub); auto. apply (proj2 (proj2 (proj2 lc_ok))); auto.
Qed.
Lemma tt_lc_tsub_co : forall t x b, ok_tm 0 0 b -> lc_co t -> lc_co (tsub_co x b t).
Proof.
  intros. apply (proj1 (proj2 (proj2 ok_lc))). apply (proj1 (proj2 (proj2 ok_tsub))); auto.
  apply (proj1 (proj2 lc_ok)); auto.
Qed.
Lemma tt_lc_tsub_constraint : forall t x b, ok_tm 0 0 b -> lc_constraint t -> lc_constraint (tsub_constraint x b t).
Proof.
  intros. apply (proj2 (proj2 (proj2 ok_lc))). apply (proj2 (proj2 (proj2 ok_tsub))); auto.
  apply (proj1 lc_ok); auto.
Qed.

(* ---- commuting with opening ---- *)
Lemma tt_open_tm : forall B a x b, ok_tm 0 0 b ->
  tsub_tm x b (open_tm_wrt_tm B a) = open_tm_wrt_tm (tsub_tm x b B) (tsub_tm x b a).
Proof. intros. unfold open_tm_wrt_tm. rewrite (proj1 tsub_open_tm); auto. Qed.
Lemma tt_open_tm_co : forall B g x b, ok_tm 0 0 b ->
  tsub_tm x b (open_tm_wrt_co B g) = open_tm_wrt_co (tsub_tm x b B) (tsub_co x b g).
Proof. intros. unfold open_tm_wrt_co. rewrite (proj1 tsub_open_co); auto. Qed.

(* ---- Value ---- *)
Inductive tt_done (P:Prop) : Prop := tt_mk : P -> tt_done P.
Ltac tt_lc_tac x b H :=
  repeat match goal with
  | l : lc_tm ?t |- _ => let l' := fresh "l" in
       pose proof (tt_mk _ (tt_lc_tsub_tm t x b H l)) as l'; simpl in l'; clear l
  | l : lc_constraint ?t |- _ => let l' := fresh "l" in
       pose proof (tt_mk _ (tt_lc_tsub_constraint t x b H l)) as l'; simpl in l'; clear l
  | l : lc_co ?t |- _ => let l' := fresh "l" in
       pose proof (tt_mk _ (tt_lc_tsub_co t x b H l)) as l'; simpl in l'; clear l
  end;
  repeat match goal with l : tt_done _ |- _ => destruct l end.

Lemma tt_Value_tsub :
  (forall v, Value v -> forall x b, ok_tm 0 0 b -> Value (tsub_tm x b v)) /\
  (forall v, CoercedValue v -> forall x b, ok_tm 0 0 b -> CoercedValue (tsub_tm x b v)).
Proof.
  refine (Value_mutind (fun v _ => forall x b, ok_tm 0 0 b -> Value (tsub_tm x b v))
                       (fun v _ => forall x b, ok_tm 0 0 b -> CoercedValue (tsub_tm x b v)) _ _ _ _ _ _ _ _ _ _ _).
  all: intros; simpl in *.
  - constructor.
  - tt_lc_tac x b H; constructor; auto.
  - tt_lc_tac x b H; constructor; auto.
  - tt_lc_tac x b H; constructor; auto.
  - tt_lc_tac x b H; constructor; auto.
  - eapply Value_UAbsIrrel with (L := L \u {{x}}). intros y Hy.
    rewrite <- (tsub_open_tm_var a x b y) by auto.
    apply H; auto.
  - eapply Value_AbsIrrel with (L := L \u {{x}}).
    + tt_lc_tac x b H0; auto.
    + intros y Hy. rewrite <- (tsub_open_tm_var a x b y) by auto. apply H; auto.
  - tt_lc_tac x b H; constructor; auto.
  - tt_lc_tac x b H; constructor; auto.
  - constructor; auto.
  - tt_lc_tac x b H0; apply CC; auto.
Qed.

(* ---- Beta ---- *)
Lemma tt_toplevel_binds : forall F a A, binds F (Ax a A) toplevel ->
  a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros. unfold toplevel, an_toplevel, erase_sig in H. simpl in H.
  apply binds_one_iff in H. destruct H as [_ H]. inversion H; auto.
Qed.

Lemma tt_toplevel_closed : forall F a A x b, binds F (Ax a A) toplevel ->
  tsub_tm x b a = a.
Proof.
  intros. apply tt_toplevel_binds in H. destruct H as [-> _].
  apply (proj1 tsub_fresh). simpl. fsetdec.
Qed.

Lemma tt_Beta_tsub : forall s t, Beta s t -> forall x b, ok_tm 0 0 b ->
  Beta (tsub_tm x b s) (tsub_tm x b t).
Proof.
  intros s t H x b Hb. destruct H.
  - rewrite tt_open_tm; auto. simpl.
    constructor.
    + apply tt_lc_tsub_tm; auto.
    + pose proof (proj1 tt_Value_tsub _ H0 x b Hb) as HV. simpl in HV. auto.
  - rewrite tt_open_tm_co; auto. simpl.
    constructor.
    pose proof (tt_lc_tsub_tm _ x b Hb H). simpl in H0. auto.
  - pose proof (tt_toplevel_closed _ _ _ x b H) as HC. simpl. rewrite HC. econstructor; eauto.
Qed.

(* ---- misc helpers ---- *)
Lemma tt_erase : forall x b t, erase_tm (tsub_tm x b t) = tsub_tm x (erase_tm b) (erase_tm t).
Proof. intros. apply (proj1 (erase_tsub x b)). Qed.

Lemma tt_erase_eq : forall x b s t, erase_tm s = erase_tm t ->
  erase_tm (tsub_tm x b s) = erase_tm (tsub_tm x b t).
Proof. intros. rewrite !tt_erase, H. reflexivity. Qed.

Lemma tt_fv_binds_tm : forall (G0:context) y A x, binds y (Tm A) G0 -> x `notin` fv_ctx G0 ->
  x `notin` fv_tm_tm_tm A.
Proof.
  induction G0 as [|[z s] G IH]; intros y A x Hb Hn.
  - inversion Hb.
  - simpl in Hn. apply binds_cons_iff in Hb. destruct Hb as [[_ E]|Hb].
    + subst s. simpl in Hn. fsetdec.
    + eapply IH; eauto.
Qed.

Lemma tt_fv_binds_co : forall (G0:context) y phi x, binds y (Co phi) G0 -> x `notin` fv_ctx G0 ->
  x `notin` fv_tm_tm_constraint phi.
Proof.
  induction G0 as [|[z s] G IH]; intros y A x Hb Hn.
  - inversion Hb.
  - simpl in Hn. apply binds_cons_iff in Hb. destruct Hb as [[_ E]|Hb].
    + subst s. simpl in Hn. fsetdec.
    + eapply IH; eauto.
Qed.

Lemma tt_uniq_mid : forall (Gp:context) xs s Gq, uniq (Gp ++ xs ~ s ++ Gq) ->
  xs `notin` dom Gp /\ xs `notin` dom Gq.
Proof.
  intros. apply uniq_app_iff in H. destruct H as [_ [H2 H3]].
  split.
  - unfold disjoint in H3. simpl in H3. fsetdec.
  - inversion H2; auto.
Qed.

Lemma tt_dom_rem : forall (Gp:context) xs (s:sort) Gq (f:sort -> sort),
  AtomSetImpl.remove xs (dom (Gp ++ xs ~ s ++ Gq)) [<=] dom (map f Gp ++ Gq).
Proof.
  intros.
  pose proof (dom_app _ Gp (xs ~ s ++ Gq)). pose proof (dom_app _ (xs ~ s) Gq).
  pose proof (dom_app _ (map f Gp) Gq). pose proof (dom_map _ _ f Gp).
  simpl in *. fsetdec.
Qed.

Lemma tt_dom_mid : forall (Gp:context) xs (s:sort) Gq (f:sort -> sort) y,
  y `notin` dom (Gp ++ xs ~ s ++ Gq) -> y `notin` dom (map f Gp ++ Gq).
Proof.
  intros.
  pose proof (dom_app _ Gp (xs ~ s ++ Gq)). pose proof (dom_app _ (xs ~ s) Gq).
  pose proof (dom_app _ (map f Gp) Gq). pose proof (dom_map _ _ f Gp).
  simpl in *. fsetdec.
Qed.

Lemma tt_rho : forall rho y xs bs a,
  RhoCheck rho y (erase_tm (open_tm_wrt_tm a (a_Var_f y))) -> y <> xs ->
  y `notin` fv_tm_tm_tm bs -> ok_tm 0 0 bs ->
  RhoCheck rho y (erase_tm (open_tm_wrt_tm (tsub_tm xs bs a) (a_Var_f y))).
Proof.
  intros rho y xs bs a R Hy Hn Hok.
  inversion R; subst.
  - constructor; auto.
  - constructor. rewrite <- (tsub_open_tm_var a xs bs y Hok Hy). rewrite tt_erase.
    pose proof (proj1 (fv_tsub_upper xs (erase_tm bs)) (erase_tm (open_tm_wrt_tm a (a_Var_f y)))).
    pose proof (proj1 fv_erase bs). fsetdec.
Qed.

Lemma tt_eq_tm : forall B3 B2 g1 xs bs y, ok_tm 0 0 bs -> y <> xs ->
  open_tm_wrt_tm B3 (a_Var_f y) = open_tm_wrt_tm B2 (a_Conv (a_Var_f y) (g_Sym g1)) ->
  open_tm_wrt_tm (tsub_tm xs bs B3) (a_Var_f y) =
  open_tm_wrt_tm (tsub_tm xs bs B2) (a_Conv (a_Var_f y) (g_Sym (tsub_co xs bs g1))).
Proof.
  intros B3 B2 g1 xs bs y Hok Hy E.
  apply (f_equal (tsub_tm xs bs)) in E.
  rewrite (tsub_open_tm_var _ _ _ _ Hok Hy) in E.
  rewrite tt_open_tm in E; auto. simpl in E. rewrite ite_neq_atom in E; auto.
Qed.

Lemma tt_eq_co : forall B3 B2 g1 xs bs c, ok_tm 0 0 bs ->
  open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1)) ->
  open_tm_wrt_co (tsub_tm xs bs B3) (g_Var_f c) =
  open_tm_wrt_co (tsub_tm xs bs B2) (g_Cast (g_Var_f c) (g_Sym (tsub_co xs bs g1))).
Proof.
  intros B3 B2 g1 xs bs c Hok E.
  apply (f_equal (tsub_tm xs bs)) in E.
  rewrite (tsub_open_co_var _ _ _ _ Hok) in E.
  rewrite tt_open_tm_co in E; auto.
Qed.

(* ---- main induction ---- *)
Definition tt_W (G:context) (phi:constraint) (_:AnnPropWff G phi) : Prop :=
  forall Gp xs As Gq bs, G = Gp ++ xs ~ Tm As ++ Gq -> AnnTyping Gq bs As ->
  xs `notin` fv_ctx Gq -> xs `notin` fv_tm_tm_tm As ->
  AnnPropWff (map (tsub_sort xs bs) Gp ++ Gq) (tsub_constraint xs bs phi).
Definition tt_T (G:context) (a B:tm) (_:AnnTyping G a B) : Prop :=
  forall Gp xs As Gq bs, G = Gp ++ xs ~ Tm As ++ Gq -> AnnTyping Gq bs As ->
  xs `notin` fv_ctx Gq -> xs `notin` fv_tm_tm_tm As ->
  AnnTyping (map (tsub_sort xs bs) Gp ++ Gq) (tsub_tm xs bs a) (tsub_tm xs bs B).
Definition tt_I (G:context) (D:available_props) (g:co) (p1 p2:constraint) (_:AnnIso G D g p1 p2) : Prop :=
  forall Gp xs As Gq bs, G = Gp ++ xs ~ Tm As ++ Gq -> AnnTyping Gq bs As ->
  xs `notin` fv_ctx Gq -> xs `notin` fv_tm_tm_tm As ->
  forall D', AtomSetImpl.remove xs D [<=] D' ->
  AnnIso (map (tsub_sort xs bs) Gp ++ Gq) D' (tsub_co xs bs g) (tsub_constraint xs bs p1) (tsub_constraint xs bs p2).
Definition tt_D (G:context) (D:available_props) (g:co) (a b:tm) (_:AnnDefEq G D g a b) : Prop :=
  forall Gp xs As Gq bs, G = Gp ++ xs ~ Tm As ++ Gq -> AnnTyping Gq bs As ->
  xs `notin` fv_ctx Gq -> xs `notin` fv_tm_tm_tm As ->
  forall D', AtomSetImpl.remove xs D [<=] D' ->
  AnnDefEq (map (tsub_sort xs bs) Gp ++ Gq) D' (tsub_co xs bs g) (tsub_tm xs bs a) (tsub_tm xs bs b).
Definition tt_C (G:context) (_:AnnCtx G) : Prop :=
  forall Gp xs As Gq bs, G = Gp ++ xs ~ Tm As ++ Gq -> AnnTyping Gq bs As ->
  xs `notin` fv_ctx Gq -> xs `notin` fv_tm_tm_tm As ->
  AnnCtx (map (tsub_sort xs bs) Gp ++ Gq).
Definition tt_S (S:sig) (_:AnnSig S) : Prop := True.

Ltac tt_rw H :=
  repeat first [ rewrite tsub_open_tm_var in H by assumption
               | rewrite tsub_open_co_var in H by assumption
               | rewrite tsub_open_tm_var_co in H by assumption
               | rewrite tsub_open_co_var_co in H by assumption ].

Ltac tt_intro :=
  intros Gp xs As Gq bs Heq Hb Hx1 Hx2; lazymatch type of Heq with ?g = _ => subst g end;
  pose proof (proj1 (ann_ok_typing _ _ _ Hb)) as Hbok.
Ltac tt_intro2 :=
  intros Gp xs As Gq bs Heq Hb Hx1 Hx2 D' HD; lazymatch type of Heq with ?g = _ => subst g end;
  pose proof (proj1 (ann_ok_typing _ _ _ Hb)) as Hbok.
Ltac tt_get k :=
  match goal with
  | Hb : AnnTyping ?Gq ?bs ?As, Hx1 : ?xs `notin` fv_ctx ?Gq, Hx2 : ?xs `notin` fv_tm_tm_tm ?As
    |- context [map (tsub_sort ?xs ?bs) ?Gp ++ ?Gq] => k Gp xs As Gq bs Hb Hx1 Hx2
  end.
Ltac tt_ex IH :=
  tt_get ltac:(fun Gp xs As Gq bs Hb Hx1 Hx2 => exact (IH Gp xs As Gq bs eq_refl Hb Hx1 Hx2)).
Ltac tt_exD IH :=
  tt_get ltac:(fun Gp xs As Gq bs Hb Hx1 Hx2 =>
    match goal with HD : AtomSetImpl.remove _ _ [<=] ?D' |- _ =>
      exact (IH Gp xs As Gq bs eq_refl Hb Hx1 Hx2 D' HD) end).
Ltac tt_dd IH :=
  tt_get ltac:(fun Gp xs As Gq bs Hb Hx1 Hx2 =>
    exact (IH Gp xs As Gq bs eq_refl Hb Hx1 Hx2 _ (tt_dom_rem _ _ _ _ _))).
Ltac tt_cof IH y G1' :=
  tt_get ltac:(fun Gp xs As Gq bs Hb Hx1 Hx2 =>
    assert (Hyx : y <> xs) by fsetdec;
    let H := fresh "H" in
    pose proof (IH y ltac:(fsetdec) G1' xs As Gq bs eq_refl Hb Hx1 Hx2) as H; tt_rw H; exact H).
Ltac tt_cofD IH y G1' :=
  tt_get ltac:(fun Gp xs As Gq bs Hb Hx1 Hx2 =>
    match goal with HD : AtomSetImpl.remove _ _ [<=] ?D' |- _ =>
    assert (Hyx : y <> xs) by fsetdec;
    let H := fresh "H" in
    pose proof (IH y ltac:(fsetdec) G1' xs As Gq bs eq_refl Hb Hx1 Hx2 D' HD) as H; tt_rw H; exact H end).

Lemma tt_main :
  (forall G phi (H:AnnPropWff G phi), tt_W G phi H) /\
  (forall G a B (H:AnnTyping G a B), tt_T G a B H) /\
  (forall G D g p1 p2 (H:AnnIso G D g p1 p2), tt_I G D g p1 p2 H) /\
  (forall G D g a b (H:AnnDefEq G D g a b), tt_D G D g a b H) /\
  (forall G (H:AnnCtx G), tt_C G H) /\
  (forall S (H:AnnSig S), tt_S S H).
Proof.
  apply (Ann_mutind tt_W tt_T tt_I tt_D tt_C tt_S);
    unfold tt_W, tt_T, tt_I, tt_D, tt_C, tt_S.
  - (* Wff *)
    intros G a b A B a0 IH0 a1 IH1 e. tt_intro. simpl.
    eapply An_Wff; [tt_ex IH0 | tt_ex IH1 | apply tt_erase_eq; auto].
  - (* Star *)
    intros G a IH. tt_intro. simpl. apply An_Star. tt_ex IH.
  - (* Var *)
    intros G x A a IH b. tt_intro.
    pose proof (IH Gp xs As Gq bs eq_refl Hb Hx1 Hx2) as IHc.
    pose proof (ann_ctx_uniq _ a) as Hu.
    pose proof (tt_uniq_mid _ _ _ _ Hu) as [Hu1 Hu2].
    destruct (binds_app_uniq_1 _ _ _ _ _ Hu b) as [[H1 H2]|[H1 H2]].
    + simpl in H2. assert (x <> xs) by fsetdec.
      simpl. rewrite ite_neq_atom by auto.
      apply An_Var; auto. apply binds_app_2.
      exact (binds_map_2 _ _ (tsub_sort xs bs) x (Tm A) Gp H1).
    + simpl in H1. apply binds_cons_iff in H1. destruct H1 as [[E1 E2]|H1].
      * subst x. injection E2 as E2. subst A.
        simpl. rewrite ite_eq_atom.
        rewrite (proj1 tsub_fresh As xs bs Hx2).
        exact (ann_weaken_typing nil Gq bs As Hb _ IHc).
      * assert (x <> xs) by (intro; subst; apply binds_In in H1; contradiction).
        simpl. rewrite ite_neq_atom by auto.
        rewrite (proj1 tsub_fresh A xs bs (tt_fv_binds_tm _ _ _ _ H1 Hx1)).
        apply An_Var; auto.
  - (* Pi *)
    intros L G rho A B a IHa a0 IH0. tt_intro. simpl.
    apply An_Pi with (L := L \u {{xs}}).
    + intros y Hy. tt_cof IHa y (y ~ Tm A ++ Gp).
    + tt_ex IH0.
  - (* Abs *)
    intros L G rho A a B a0 IH0 a1 IH1 r. tt_intro. simpl.
    apply An_Abs with (L := L \u {{xs}} \u fv_tm_tm_tm bs).
    + tt_ex IH0.
    + intros y Hy. tt_cof IH1 y (y ~ Tm A ++ Gp).
    + intros y Hy. eapply tt_rho; [apply r; fsetdec | fsetdec | fsetdec | auto].
  - (* App *)
    intros G b rho a B A a0 IH0 a1 IH1. tt_intro.
    rewrite tt_open_tm by auto. simpl.
    pose proof (IH0 Gp xs As Gq bs eq_refl Hb Hx1 Hx2) as H0. simpl in H0.
    eapply An_App; [exact H0 | tt_ex IH1].
  - (* Conv *)
    intros G a g B A a0 IH0 a1 IH1 a2 IH2. tt_intro. simpl.
    eapply An_Conv; [tt_ex IH0 | tt_dd IH1 | tt_ex IH2].
  - (* CPi *)
    intros L G phi B a IH a0 IH0. tt_intro. simpl.
    apply An_CPi with (L := L \u {{xs}}).
    + tt_ex IH.
    + intros y Hy. tt_cof IH0 y (y ~ Co phi ++ Gp).
  - (* CAbs *)
    intros L G phi a B a0 IH0 a1 IH1. tt_intro. simpl.
    apply An_CAbs with (L := L \u {{xs}}).
    + tt_ex IH0.
    + intros y Hy. tt_cof IH1 y (y ~ Co phi ++ Gp).
  - (* CApp *)
    intros G a1 g B a b A1 a0 IH0 a2 IH2. tt_intro.
    rewrite tt_open_tm_co by auto. simpl.
    pose proof (IH0 Gp xs As Gq bs eq_refl Hb Hx1 Hx2) as H0. simpl in H0.
    eapply An_CApp; [exact H0 | tt_dd IH2].
  - (* Fam *)
    intros G F A a a0 IH0 b a1 IH1. tt_intro.
    pose proof (an_toplevel_binds _ _ _ b) as (E1 & E2 & E3).
    assert (HF : tsub_tm xs bs A = A) by (rewrite E3; reflexivity).
    rewrite HF. simpl.
    eapply An_Fam; [tt_ex IH0 | exact b | exact a1].
  - (* PropCong *)
    intros G D g1 A g2 A1 B1 A2 B2 a IHa a0 IH0 a1 IH1 a2 IH2. tt_intro2. simpl.
    eapply An_PropCong; [tt_exD IHa | tt_exD IH0 | tt_ex IH1 | tt_ex IH2].
  - (* CPiFst *)
    intros G D g phi1 phi2 A2 B2 a IH. tt_intro2. simpl.
    eapply An_CPiFst. tt_exD IH.
  - (* IsoSym *)
    intros G D g phi2 phi1 a IH. tt_intro2. simpl.
    eapply An_IsoSym. tt_exD IH.
  - (* IsoConv *)
    intros G D a1 a2 A a1' a2' B g a IH a0 IH0 a3 IH3 e e0. tt_intro2. simpl.
    eapply An_IsoConv; [tt_exD IH | tt_ex IH0 | tt_ex IH3 | apply tt_erase_eq; auto | apply tt_erase_eq; auto].
  - (* Assn *)
    intros G D c a b A a0 IH0 b0 i. tt_intro2.
    pose proof (IH0 Gp xs As Gq bs eq_refl Hb Hx1 Hx2) as IHc.
    pose proof (ann_ctx_uniq _ a0) as Hu.
    pose proof (tt_uniq_mid _ _ _ _ Hu) as [Hu1 Hu2].
    destruct (binds_app_uniq_1 _ _ _ _ _ Hu b0) as [[H1 H2]|[H1 H2]].
    + simpl in H2. assert (Hc : c <> xs) by fsetdec.
      simpl.
      eapply An_Assn with (A := tsub_tm xs bs A); [exact IHc | | ].
      * apply binds_app_2. exact (binds_map_2 _ _ (tsub_sort xs bs) c (Co (Eq a b A)) Gp H1).
      * apply HD; fsetdec.
    + simpl in H1. apply binds_cons_iff in H1. destruct H1 as [[E1 E2]|H1].
      * discriminate E2.
      * assert (Hc : c <> xs) by (intro; subst; apply binds_In in H1; contradiction).
        pose proof (tt_fv_binds_co _ _ _ _ H1 Hx1) as Hf. simpl in Hf.
        simpl. rewrite (proj1 tsub_fresh a xs bs) by fsetdec.
        rewrite (proj1 tsub_fresh b xs bs) by fsetdec.
        eapply An_Assn with (A := A); [exact IHc | | ].
        -- apply binds_app_3. auto.
        -- apply HD; fsetdec.
  - (* Refl *)
    intros G D a A a0 IH. tt_intro2. simpl.
    eapply An_Refl. tt_ex IH.
  - (* EraseEq *)
    intros G D a b g A B a0 IH0 a1 IH1 e a2 IH2. tt_intro2. simpl.
    eapply An_EraseEq; [tt_ex IH0 | tt_ex IH1 | apply tt_erase_eq; auto | tt_dd IH2].
  - (* Sym *)
    intros G D g a b B A g1 a0 IH0 a1 IH1 a2 IH2 a3 IH3. tt_intro2. simpl.
    eapply An_Sym; [tt_ex IH0 | tt_ex IH1 | tt_dd IH2 | tt_exD IH3].
  - (* Trans *)
    intros G D g1 g2 a b a1 A A1 g3 a0 IH0 a2 IH2 a3 IH3 a4 IH4 a5 IH5. tt_intro2. simpl.
    eapply An_Trans; [tt_exD IH0 | tt_exD IH2 | tt_ex IH3 | tt_ex IH4 | tt_dd IH5].
  - (* Beta *)
    intros G D a1 a2 B0 B1 a IH a0 IH0 e b0. tt_intro2. simpl.
    eapply An_Beta; [tt_ex IH | tt_ex IH0 | apply tt_erase_eq; auto | ].
    rewrite !tt_erase. apply tt_Beta_tsub; auto.
    exact (proj1 ok_erase _ _ _ Hbok 0).
  - (* PiCong *)
    intros L G D rho g1 g2 A1 B1 A2 B3 B2 a IHa a0 IH0 e a1 IH1 a2 IH2 a3 IH3. tt_intro2. simpl.
    eapply An_PiCong with (L := L \u {{xs}}); [tt_exD IHa | | | tt_ex IH1 | tt_ex IH2 | tt_ex IH3].
    + intros y Hy. tt_cofD IH0 y (y ~ Tm A1 ++ Gp).
    + intros y Hy. apply tt_eq_tm; [auto | fsetdec | apply e; fsetdec].
  - (* AbsCong *)
    intros L G D rho g1 g2 A1 b1 A2 b3 b2 B a IHa a0 IH0 e a1 IH1 a2 IH2 r r0 a3 IH3. tt_intro2. simpl.
    eapply An_AbsCong with (L := L \u {{xs}} \u fv_tm_tm_tm bs);
      [tt_exD IHa | | | tt_ex IH1 | tt_ex IH2 | | | tt_ex IH3].
    + intros y Hy. tt_cofD IH0 y (y ~ Tm A1 ++ Gp).
    + intros y Hy. apply tt_eq_tm; [auto | fsetdec | apply e; fsetdec].
    + intros y Hy. eapply tt_rho; [apply r; fsetdec | fsetdec | fsetdec | auto].
    + intros y Hy. eapply tt_rho; [apply r0; fsetdec | fsetdec | fsetdec | auto].
  - (* AppCong *)
    intros G D g1 rho g2 a1 a2 b1 b2 A B g3 a IHa a0 IH0 a3 IH3 a4 IH4 a5 IH5. tt_intro2. simpl.
    eapply An_AppCong; [tt_exD IHa | tt_exD IH0 | tt_ex IH3 | tt_ex IH4 | tt_dd IH5].
  - (* PiFst *)
    intros G D g A1 A2 rho B1 B2 a IH. tt_intro2. simpl.
    eapply An_PiFst. tt_exD IH.
  - (* PiSnd *)
    intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 a IHa a0 IH0 a3 IH3 a4 IH4. tt_intro2.
    repeat rewrite tt_open_tm by auto. simpl.
    eapply An_PiSnd; [tt_exD IHa | tt_exD IH0 | tt_ex IH3 | tt_ex IH4].
  - (* CPiCong *)
    intros L G D g1 g3 phi1 B1 phi2 B3 B2 a IHa a0 IH0 e a1 IH1 a2 IH2 a3 IH3. tt_intro2. simpl.
    eapply An_CPiCong with (L := L \u {{xs}}); [tt_exD IHa | | | tt_ex IH1 | tt_ex IH2 | tt_ex IH3].
    + intros y Hy. tt_cofD IH0 y (y ~ Co phi1 ++ Gp).
    + intros y Hy. apply tt_eq_co; [auto | apply e; fsetdec].
  - (* CAbsCong *)
    intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 a IHa a0 IH0 e a4 IH4 a5 IH5 a6 IH6 a7 IH7. tt_intro2. simpl.
    eapply An_CAbsCong with (L := L \u {{xs}});
      [tt_exD IHa | | | tt_ex IH4 | tt_ex IH5 | tt_ex IH6 | tt_dd IH7].
    + intros y Hy. tt_cofD IH0 y (y ~ Co phi1 ++ Gp).
    + intros y Hy. apply tt_eq_co; [auto | apply e; fsetdec].
  - (* CAppCong *)
    intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 a IHa a0 IH0 a4 IH4 a5 IH5 a6 IH6 a7 IH7. tt_intro2. simpl.
    eapply An_CAppCong; [tt_exD IHa | tt_dd IH0 | tt_dd IH4 | tt_ex IH5 | tt_ex IH6 | tt_dd IH7].
  - (* CPiSnd *)
    intros G D g1 g2 g3 B1 B2 a a' A b b' B a0 IH0 a1 IH1 a2 IH2. tt_intro2.
    repeat rewrite tt_open_tm_co by auto. simpl.
    eapply An_CPiSnd; [tt_exD IH0 | tt_dd IH1 | tt_dd IH2].
  - (* Cast *)
    intros G D g1 g2 b b' a a' A B a0 IH0 a1 IH1. tt_intro2. simpl.
    eapply An_Cast; [tt_exD IH0 | tt_exD IH1].
  - (* IsoSnd *)
    intros G D g A B a a' b b' a0 IH0. tt_intro2. simpl.
    eapply An_IsoSnd. tt_exD IH0.
  - (* Empty *)
    intros Gp xs As Gq bs Heq. destruct Gp; simpl in Heq; discriminate.
  - (* ConsTm *)
    intros G y A a IH a0 IH0 n. intros Gp xs As Gq bs Heq Hb Hx1 Hx2.
    destruct Gp as [|[y' s] Gp'].
    + simpl in Heq. inversion Heq; subst. simpl. exact a.
    + simpl in Heq. inversion Heq; subst G; subst.
      pose proof (IH Gp' xs As Gq bs eq_refl Hb Hx1 Hx2) as IHc.
      pose proof (IH0 Gp' xs As Gq bs eq_refl Hb Hx1 Hx2) as IHT.
      refine (An_ConsTm _ _ _ IHc IHT _). eapply tt_dom_mid. exact n.
  - (* ConsCo *)
    intros G y phi a IH a0 IH0 n. intros Gp xs As Gq bs Heq Hb Hx1 Hx2.
    destruct Gp as [|[y' s] Gp'].
    + simpl in Heq. inversion Heq.
    + simpl in Heq. inversion Heq; subst G; subst.
      pose proof (IH Gp' xs As Gq bs eq_refl Hb Hx1 Hx2) as IHc.
      pose proof (IH0 Gp' xs As Gq bs eq_refl Hb Hx1 Hx2) as IHT.
      refine (An_ConsCo _ _ _ IHc IHT _). eapply tt_dom_mid. exact n.
  - exact I.
  - intros; exact I.
Qed.

(* ================= the five interface lemmas ================= *)
Lemma ann_tsubst_typing : forall G1 x A G0 a B b,
  AnnTyping (G1 ++ x ~ Tm A ++ G0) a B ->
  AnnTyping G0 b A ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  AnnTyping (map (tsub_sort x b) G1 ++ G0) (tsub_tm x b a) (tsub_tm x b B).
Proof.
  intros. exact (proj1 (proj2 tt_main) _ _ _ H G1 x A G0 b eq_refl H0 H1 H2).
Qed.
Lemma ann_tsubst_wff : forall G1 x A G0 phi b,
  AnnPropWff (G1 ++ x ~ Tm A ++ G0) phi ->
  AnnTyping G0 b A ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  AnnPropWff (map (tsub_sort x b) G1 ++ G0) (tsub_constraint x b phi).
Proof.
  intros. exact (proj1 tt_main _ _ H G1 x A G0 b eq_refl H0 H1 H2).
Qed.
Lemma ann_tsubst_defeq : forall G1 x A G0 D g a1 a2 b,
  AnnDefEq (G1 ++ x ~ Tm A ++ G0) D g a1 a2 ->
  AnnTyping G0 b A ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  forall D', AtomSetImpl.remove x D [<=] D' ->
  AnnDefEq (map (tsub_sort x b) G1 ++ G0) D' (tsub_co x b g) (tsub_tm x b a1) (tsub_tm x b a2).
Proof.
  intros. exact (proj1 (proj2 (proj2 (proj2 tt_main))) _ _ _ _ _ H G1 x A G0 b eq_refl H0 H1 H2 D' H3).
Qed.
Lemma ann_tsubst_iso : forall G1 x A G0 D g phi1 phi2 b,
  AnnIso (G1 ++ x ~ Tm A ++ G0) D g phi1 phi2 ->
  AnnTyping G0 b A ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  forall D', AtomSetImpl.remove x D [<=] D' ->
  AnnIso (map (tsub_sort x b) G1 ++ G0) D' (tsub_co x b g) (tsub_constraint x b phi1) (tsub_constraint x b phi2).
Proof.
  intros. exact (proj1 (proj2 (proj2 tt_main)) _ _ _ _ _ H G1 x A G0 b eq_refl H0 H1 H2 D' H3).
Qed.
Lemma ann_tsubst_ctx : forall G1 x A G0 b,
  AnnCtx (G1 ++ x ~ Tm A ++ G0) ->
  AnnTyping G0 b A ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  AnnCtx (map (tsub_sort x b) G1 ++ G0).
Proof.
  intros. exact (proj1 (proj2 (proj2 (proj2 (proj2 tt_main)))) _ H G1 x A G0 b eq_refl H0 H1 H2).
Qed.


(* ===== PartCS.v ===== *)

(* ===== auxiliary facts on contexts ===== *)
Lemma tk_dom1 : forall G1 cc phi Z0 gg,
  AtomSetImpl.remove cc (dom (G1 ++ cc ~ Co phi ++ Z0)) [<=] dom (map (csub_sort cc gg) G1 ++ Z0).
Proof.
  intros. repeat rewrite dom_app. rewrite dom_map. simpl. fsetdec.
Qed.

Lemma tk_dom2 : forall G1 cc Z0 gg, dom Z0 [<=] dom (map (csub_sort cc gg) G1 ++ Z0).
Proof.
  intros. repeat rewrite dom_app. rewrite dom_map. fsetdec.
Qed.

Lemma tk_fvc_binds : forall G x s, binds x s G -> fvc_sort s [<=] fvc_ctx G.
Proof.
  induction G as [|[y t] G IH]; intros x s H.
  - inversion H.
  - apply binds_cons_iff in H. destruct H as [[? ?]|H].
    + subst. simpl. fsetdec.
    + apply IH in H. simpl. fsetdec.
Qed.

Lemma tk_csub_sort_fresh : forall Z0 x s cc gg, binds x s Z0 -> cc `notin` fvc_ctx Z0 ->
  csub_sort cc gg s = s.
Proof.
  intros Z0 x s cc gg H H1.
  apply tk_fvc_binds in H. destruct s as [a|phi]; simpl in *.
  - rewrite (proj1 csub_fresh); auto.
  - rewrite (proj2 (proj2 (proj2 csub_fresh))); auto.
Qed.

Lemma tk_binds : forall G1 cc phi Z0 gg x s,
  uniq (G1 ++ cc ~ Co phi ++ Z0) -> cc `notin` fvc_ctx Z0 ->
  binds x s (G1 ++ cc ~ Co phi ++ Z0) ->
  (x = cc /\ s = Co phi) \/ (x <> cc /\ binds x (csub_sort cc gg s) (map (csub_sort cc gg) G1 ++ Z0)).
Proof.
  intros G1 cc phi Z0 gg x s Hu Hn Hb.
  apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
  - right. split.
    + intro; subst. apply binds_In in Hb.
      pose proof (fresh_mid_head _ _ _ _ _ Hu). fsetdec.
    + apply binds_app_iff. left. apply binds_map. auto.
  - apply binds_app_iff in Hb. destruct Hb as [Hb|Hb].
    + apply binds_one_iff in Hb. left. tauto.
    + right. split.
      * intro; subst. apply binds_In in Hb.
        pose proof (fresh_mid_tail _ _ _ _ _ Hu). fsetdec.
      * erewrite tk_csub_sort_fresh by eauto.
        apply binds_app_iff. right. auto.
Qed.

(* ===== commutation lemmas ===== *)
Lemma tk_csub_open_tm : forall B a cc gg, ok_co 0 0 gg ->
  csub_tm cc gg (open_tm_wrt_tm B a) = open_tm_wrt_tm (csub_tm cc gg B) (csub_tm cc gg a).
Proof. intros. unfold open_tm_wrt_tm. apply (proj1 csub_open_tm); auto. Qed.

Lemma tk_csub_open_co : forall B h cc gg, ok_co 0 0 gg ->
  csub_tm cc gg (open_tm_wrt_co B h) = open_tm_wrt_co (csub_tm cc gg B) (csub_co cc gg h).
Proof. intros. unfold open_tm_wrt_co. apply (proj1 csub_open_co); auto. Qed.

Lemma tk_eq_tm : forall B3 B2 h x cc gg, ok_co 0 0 gg ->
  open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 h ->
  open_tm_wrt_tm (csub_tm cc gg B3) (a_Var_f x) = open_tm_wrt_tm (csub_tm cc gg B2) (csub_tm cc gg h).
Proof.
  intros. apply (f_equal (csub_tm cc gg)) in H0.
  rewrite 2 tk_csub_open_tm in H0 by auto. exact H0.
Qed.

Lemma tk_eq_co : forall B3 B2 h h' x cc gg, ok_co 0 0 gg -> x <> cc -> csub_co cc gg h = h' ->
  open_tm_wrt_co B3 (g_Var_f x) = open_tm_wrt_co B2 h ->
  open_tm_wrt_co (csub_tm cc gg B3) (g_Var_f x) = open_tm_wrt_co (csub_tm cc gg B2) h'.
Proof.
  intros. subst h'. apply (f_equal (csub_tm cc gg)) in H2.
  rewrite 2 tk_csub_open_co in H2 by auto. simpl in H2. rewrite ite_neq_atom in H2 by auto. exact H2.
Qed.

Lemma tk_cast : forall x g1 cc gg, x <> cc ->
  csub_co cc gg (g_Cast (g_Var_f x) (g_Sym g1)) = g_Cast (g_Var_f x) (g_Sym (csub_co cc gg g1)).
Proof. intros. simpl. rewrite ite_neq_atom by auto. reflexivity. Qed.

 Lemma tk_rho : forall rho x a cc gg, ok_co 0 0 gg ->
  RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  RhoCheck rho x (erase_tm (open_tm_wrt_tm (csub_tm cc gg a) (a_Var_f x))).
Proof.
  intros. rewrite <- csub_open_tm_var by auto. rewrite (proj1 (erase_csub _ _)). auto.
Qed.

(* ===== tactics ===== *)
Ltac tk_ih G1 :=
  repeat (match goal with H : _ |- _ => progress (specialize (H G1 eq_refl)) end).

Ltac tk_dd0 G1 gg :=
  repeat (match goal with H : _ |- _ =>
    progress (specialize (H _ (tk_dom1 G1 _ _ _ gg) (tk_dom2 G1 _ _ gg))) end).

Ltac tk_dd G1 gg D' HD HD0 :=
  repeat (match goal with H : _ |- _ =>
    progress (first [ specialize (H D' HD HD0)
                    | specialize (H _ (tk_dom1 G1 _ _ _ gg) (tk_dom2 G1 _ _ gg)) ]) end).

Ltac tk_rw H :=
  repeat first [ rewrite csub_open_tm_var in H by assumption
               | rewrite csub_open_tm_var_co in H by assumption
               | rewrite csub_open_co_var in H by assumption
               | rewrite csub_open_co_var_co in H by assumption ].

Ltac tk_er := repeat rewrite (proj1 (erase_csub _ _)).
Ltac tk_cb := cbn [csub_tm csub_co csub_constraint csub_brs] in *.
Ltac tk_sol := first [ eassumption | (tk_er; assumption) | (tk_cb; eassumption) | (tk_cb; tk_er; assumption) ].


(* ===== main mutual induction ===== *)
Lemma tk_main : forall cc p0 q0 T0 Z0 gg,
  AnnDefEq Z0 (dom Z0) gg p0 q0 -> cc `notin` fvc_ctx Z0 -> cc `notin` fvc_constraint (Eq p0 q0 T0) ->
  (forall G phi, AnnPropWff G phi -> forall G1, G = G1 ++ cc ~ Co (Eq p0 q0 T0) ++ Z0 ->
     AnnPropWff (map (csub_sort cc gg) G1 ++ Z0) (csub_constraint cc gg phi)) /\
  (forall G a A, AnnTyping G a A -> forall G1, G = G1 ++ cc ~ Co (Eq p0 q0 T0) ++ Z0 ->
     AnnTyping (map (csub_sort cc gg) G1 ++ Z0) (csub_tm cc gg a) (csub_tm cc gg A)) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> forall G1, G = G1 ++ cc ~ Co (Eq p0 q0 T0) ++ Z0 ->
     forall D', AtomSetImpl.remove cc D [<=] D' -> dom Z0 [<=] D' ->
     AnnIso (map (csub_sort cc gg) G1 ++ Z0) D' (csub_co cc gg g) (csub_constraint cc gg phi1) (csub_constraint cc gg phi2)) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall G1, G = G1 ++ cc ~ Co (Eq p0 q0 T0) ++ Z0 ->
     forall D', AtomSetImpl.remove cc D [<=] D' -> dom Z0 [<=] D' ->
     AnnDefEq (map (csub_sort cc gg) G1 ++ Z0) D' (csub_co cc gg g) (csub_tm cc gg a) (csub_tm cc gg b)) /\
  (forall G, AnnCtx G -> forall G1, G = G1 ++ cc ~ Co (Eq p0 q0 T0) ++ Z0 ->
     AnnCtx (map (csub_sort cc gg) G1 ++ Z0)) /\
  (forall S, AnnSig S -> True).
Proof.
  intros cc p0 q0 T0 Z0 gg Hg Hc1 Hc2.
  assert (Hok : ok_co 0 0 gg) by (apply (ann_ok_defeq _ _ _ _ _ Hg)).
  apply Ann_mutind.
  (* An_Wff *)
  - intros G a b A B Ha IHa Hb IHb e G1 Heq. subst G. tk_ih G1. cbn [csub_constraint].
    eapply An_Wff; tk_sol.
  (* An_Star *)
  - intros G Hc IHc G1 Heq. subst G. tk_ih G1. apply An_Star. exact IHc.
  (* An_Var *)
  - intros G x A Hc IHc Hb G1 Heq. subst G. tk_ih G1.
    destruct (tk_binds G1 cc _ Z0 gg x (Tm A) (ann_ctx_uniq _ Hc) Hc1 Hb) as [[_ E]|[Hne Hb']].
    + discriminate.
    + apply An_Var; assumption.
  (* An_Pi *)
  - intros L G rho A B Hb IHb Ha IHa G1 Heq. subst G. tk_ih G1. cbn [csub_tm].
    apply An_Pi with (L := L); [|exact IHa].
    intros x Hx. specialize (IHb x Hx (x ~ Tm A ++ G1) eq_refl). tk_rw IHb. exact IHb.
  (* An_Abs *)
  - intros L G rho A a B Ha IHa Hb IHb Hr G1 Heq. subst G. tk_ih G1. cbn [csub_tm].
    apply An_Abs with (L := L).
    + exact IHa.
    + intros x Hx. specialize (IHb x Hx (x ~ Tm A ++ G1) eq_refl). tk_rw IHb. exact IHb.
    + intros x Hx. apply tk_rho; auto.
  (* An_App *)
  - intros G b rho a B A Hb IHb Ha IHa G1 Heq. subst G. tk_ih G1.
    rewrite tk_csub_open_tm by auto. cbn [csub_tm]. eapply An_App; tk_sol.
  (* An_Conv *)
  - intros G a g B A Ha IHa Hd IHd Hs IHs G1 Heq. subst G. tk_ih G1. tk_dd0 G1 gg.
    cbn [csub_tm]. eapply An_Conv; tk_sol.
  (* An_CPi *)
  - intros L G phi B Hw IHw Hb IHb G1 Heq. subst G. tk_ih G1. cbn [csub_tm].
    apply An_CPi with (L := L \u {{cc}}); [exact IHw|].
    intros x Hx. assert (Hne : x <> cc) by fsetdec.
    specialize (IHb x ltac:(fsetdec) (x ~ Co phi ++ G1) eq_refl). tk_rw IHb. exact IHb.
  (* An_CAbs *)
  - intros L G phi a B Hw IHw Hb IHb G1 Heq. subst G. tk_ih G1. cbn [csub_tm].
    apply An_CAbs with (L := L \u {{cc}}); [exact IHw|].
    intros x Hx. assert (Hne : x <> cc) by fsetdec.
    specialize (IHb x ltac:(fsetdec) (x ~ Co phi ++ G1) eq_refl). tk_rw IHb. exact IHb.
  (* An_CApp *)
  - intros G a1 g B a b A1 Ha IHa Hd IHd G1 Heq. subst G. tk_ih G1. tk_dd0 G1 gg.
    rewrite tk_csub_open_co by auto. cbn [csub_tm]. eapply An_CApp; tk_sol.
  (* An_Fam *)
  - intros G F A a Hc IHc Hb Ht IHt G1 Heq. subst G. tk_ih G1.
    destruct (an_toplevel_binds _ _ _ Hb) as (_ & _ & ->).
    assert (E : csub_tm cc gg FixTy = FixTy) by reflexivity. rewrite E. cbn [csub_tm].
    eapply An_Fam; eauto.
  (* An_PropCong *)
  - intros G D g1 A g2 A1 B1 A2 B2 H1 IH1 H2 IH2 W1 IW1 W2 IW2 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_constraint].
    eapply An_PropCong; tk_sol.
  (* An_CPiFst *)
  - intros G D g phi1 phi2 A2 B2 H IH G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co].
    eapply An_CPiFst; tk_sol.
  (* An_IsoSym *)
  - intros G D g phi2 phi1 H IH G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co].
    eapply An_IsoSym; tk_sol.
  (* An_IsoConv *)
  - intros G D a1 a2 A a1' a2' B g H IH W1 IW1 W2 IW2 e e0 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_constraint].
    eapply An_IsoConv; tk_sol.
  (* An_Assn *)
  - intros G D c a b A Hc IHc Hb Hi G1 Heq D' HD HD0. subst G. tk_ih G1.
    destruct (tk_binds G1 cc _ Z0 gg c (Co (Eq a b A)) (ann_ctx_uniq _ Hc) Hc1 Hb) as [[E1 E2]|[Hne Hb']].
    + subst c. injection E2 as E3 E4 E5. subst a b A.
      cbn [csub_co]. rewrite ite_eq_atom.
      simpl in Hc2. destruct_notin.
      rewrite (proj1 csub_fresh p0 cc gg) by assumption.
      rewrite (proj1 csub_fresh q0 cc gg) by assumption.
      exact (ann_weaken_defeq nil Z0 (dom Z0) gg p0 q0 Hg (map (csub_sort cc gg) G1) D' IHc HD0).
    + cbn [csub_co]. rewrite ite_neq_atom by assumption.
      eapply An_Assn; [exact IHc|exact Hb'|]. fsetdec.
  (* An_Refl *)
  - intros G D a A Ha IHa G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co].
    eapply An_Refl; tk_sol.
  (* An_EraseEq *)
  - intros G D a b g A B Ha IHa Hb IHb e Hd IHd G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_EraseEq; tk_sol.
  (* An_Sym *)
  - intros G D g a b B A g1 Hb IHb Ha IHa Hd1 IHd1 Hd IHd G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_Sym; tk_sol.
  (* An_Trans *)
  - intros G D g1 g2 a b a1 A A1 g3 Hd1 IHd1 Hd2 IHd2 Ha IHa Hb IHb Hd3 IHd3 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co]. eapply An_Trans; tk_sol.
  (* An_Beta *)
  - intros G D a1 a2 B0 B1 Ha IHa Hb IHb e Hbeta G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_Beta; tk_sol.
  (* An_PiCong *)
  - intros L G D rho g1 g2 A1 B1 A2 B3 B2 Hd IHd Hb IHb He Ht1 IHt1 Ht2 IHt2 Ht3 IHt3 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm].
    eapply An_PiCong with (L := L) (B2 := csub_tm cc gg B2); try tk_sol.
    + intros x Hx. specialize (IHb x Hx (x ~ Tm A1 ++ G1) eq_refl D' HD HD0). tk_rw IHb. exact IHb.
    + intros x Hx. exact (tk_eq_tm _ _ _ _ _ _ Hok (He x Hx)).
  (* An_AbsCong *)
  - intros L G D rho g1 g2 A1 b1 A2 b3 b2 B Hd IHd Hb IHb He Hs1 IHs1 Hs2 IHs2 R1 R3 Hab IHab G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm].
    eapply An_AbsCong with (L := L) (b2 := csub_tm cc gg b2); try tk_sol.
    + intros x Hx. specialize (IHb x Hx (x ~ Tm A1 ++ G1) eq_refl D' HD HD0). tk_rw IHb. exact IHb.
    + intros x Hx. exact (tk_eq_tm _ _ _ _ _ _ Hok (He x Hx)).
    + intros x Hx. apply tk_rho; auto.
    + intros x Hx. apply tk_rho; auto.
  (* An_AppCong *)
  - intros G D g1 rho g2 a1 a2 b1 b2 A B g3 Hd1 IHd1 Hd2 IHd2 Ha IHa Hb IHb Hd3 IHd3 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm]. eapply An_AppCong; tk_sol.
  (* An_PiFst *)
  - intros G D g A1 A2 rho B1 B2 H IH G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_PiFst; tk_sol.
  (* An_PiSnd *)
  - intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 Hd1 IHd1 Hd2 IHd2 Ha IHa Hb IHb G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. repeat rewrite tk_csub_open_tm by assumption.
    cbn [csub_co]. eapply An_PiSnd; tk_sol.
  (* An_CPiCong *)
  - intros L G D g1 g3 phi1 B1 phi2 B3 B2 Hi IHi Hb IHb He Ht1 IHt1 Ht2 IHt2 Ht3 IHt3 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm].
    eapply An_CPiCong with (L := L \u {{cc}}) (B2 := csub_tm cc gg B2); try tk_sol.
    + intros x Hx. assert (Hne : x <> cc) by fsetdec.
      specialize (IHb x ltac:(fsetdec) (x ~ Co phi1 ++ G1) eq_refl D' HD HD0). tk_rw IHb. exact IHb.
    + intros x Hx. assert (Hne : x <> cc) by fsetdec.
      exact (tk_eq_co _ _ _ _ _ _ _ Hok Hne (tk_cast _ _ _ _ Hne) (He x ltac:(fsetdec))).
  (* An_CAbsCong *)
  - intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 Hi IHi Hb IHb He Ht1 IHt1 Ht2 IHt2 Ht3 IHt3 Hd4 IHd4 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm].
    eapply An_CAbsCong with (L := L \u {{cc}}) (a2 := csub_tm cc gg a2); try tk_sol.
    + intros x Hx. assert (Hne : x <> cc) by fsetdec.
      specialize (IHb x ltac:(fsetdec) (x ~ Co phi1 ++ G1) eq_refl D' HD HD0). tk_rw IHb. exact IHb.
    + intros x Hx. assert (Hne : x <> cc) by fsetdec.
      exact (tk_eq_co _ _ _ _ _ _ _ Hok Hne (tk_cast _ _ _ _ Hne) (He x ltac:(fsetdec))).
  (* An_CAppCong *)
  - intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 Hd1 IHd1 Hd2 IHd2 Hd3 IHd3 Ha IHa Hb IHb Hd4 IHd4 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. cbn [csub_co csub_tm]. eapply An_CAppCong; tk_sol.
  (* An_CPiSnd *)
  - intros G D g1 g2 g3 B1 B2 a a' A b b' B Hd1 IHd1 Hd2 IHd2 Hd3 IHd3 G1 Heq D' HD HD0.
    subst G. tk_ih G1. tk_dd G1 gg D' HD HD0. repeat rewrite tk_csub_open_co by assumption.
    cbn [csub_co]. eapply An_CPiSnd; tk_sol.
  (* An_Cast *)
  - intros G D g1 g2 b b' a a' A B Hd IHd Hi IHi G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_Cast; tk_sol.
  (* An_IsoSnd *)
  - intros G D g A B a a' b b' Hi IHi G1 Heq D' HD HD0. subst G. tk_ih G1. tk_dd G1 gg D' HD HD0.
    cbn [csub_co]. eapply An_IsoSnd; tk_sol.
  (* An_Empty *)
  - intros G1 Heq. destruct G1; discriminate.
  (* An_ConsTm *)
  - intros G x A Hc IHc Ht IHt Hn G1 Heq.
    destruct G1 as [|[y s] G1']; simpl in Heq; inversion Heq; subst.
    tk_ih G1'.
    change (AnnCtx (y ~ Tm (csub_tm cc gg A) ++ (map (csub_sort cc gg) G1' ++ Z0))).
    apply An_ConsTm; [exact IHc|exact IHt|].
    repeat rewrite dom_app in *. repeat rewrite dom_map in *. simpl in Hn. fsetdec.
  (* An_ConsCo *)
  - intros G c phi Hc IHc Hw IHw Hn G1 Heq.
    destruct G1 as [|[y s] G1']; simpl in Heq; inversion Heq; subst.
    + simpl. assumption.
    + tk_ih G1'.
      change (AnnCtx (y ~ Co (csub_constraint cc gg phi) ++ (map (csub_sort cc gg) G1' ++ Z0))).
      apply An_ConsCo; [exact IHc|exact IHw|].
      repeat rewrite dom_app in *. repeat rewrite dom_map in *. simpl in Hn. fsetdec.
  (* An_Sig_Empty *)
  - intros; trivial.
  (* An_Sig_ConsAx *)
  - intros; trivial.
Qed.

(* ===== the five stub lemmas ===== *)
Lemma ann_csubst_typing : forall G1 c a0 b0 A0 G0 a B g,
  AnnTyping (G1 ++ c ~ Co (Eq a0 b0 A0) ++ G0) a B ->
  AnnDefEq G0 (dom G0) g a0 b0 ->
  c `notin` fvc_ctx G0 -> c `notin` fvc_constraint (Eq a0 b0 A0) ->
  AnnTyping (map (csub_sort c g) G1 ++ G0) (csub_tm c g a) (csub_tm c g B).
Proof.
  intros G1 c a0 b0 A0 G0 a B g H Hg H1 H2.
  exact (proj1 (proj2 (tk_main c a0 b0 A0 G0 g Hg H1 H2)) _ _ _ H G1 eq_refl).
Qed.
Lemma ann_csubst_wff : forall G1 c a0 b0 A0 G0 phi g,
  AnnPropWff (G1 ++ c ~ Co (Eq a0 b0 A0) ++ G0) phi ->
  AnnDefEq G0 (dom G0) g a0 b0 ->
  c `notin` fvc_ctx G0 -> c `notin` fvc_constraint (Eq a0 b0 A0) ->
  AnnPropWff (map (csub_sort c g) G1 ++ G0) (csub_constraint c g phi).
Proof.
  intros G1 c a0 b0 A0 G0 phi g H Hg H1 H2.
  exact (proj1 (tk_main c a0 b0 A0 G0 g Hg H1 H2) _ _ H G1 eq_refl).
Qed.
Lemma ann_csubst_defeq : forall G1 c a0 b0 A0 G0 D g' a1 a2 g,
  AnnDefEq (G1 ++ c ~ Co (Eq a0 b0 A0) ++ G0) D g' a1 a2 ->
  AnnDefEq G0 (dom G0) g a0 b0 ->
  c `notin` fvc_ctx G0 -> c `notin` fvc_constraint (Eq a0 b0 A0) ->
  forall D', AtomSetImpl.remove c D [<=] D' -> dom G0 [<=] D' ->
  AnnDefEq (map (csub_sort c g) G1 ++ G0) D' (csub_co c g g') (csub_tm c g a1) (csub_tm c g a2).
Proof.
  intros G1 c a0 b0 A0 G0 D g' a1 a2 g H Hg H1 H2 D' HD HD0.
  exact (proj1 (proj2 (proj2 (proj2 (tk_main c a0 b0 A0 G0 g Hg H1 H2)))) _ _ _ _ _ H G1 eq_refl D' HD HD0).
Qed.
Lemma ann_csubst_iso : forall G1 c a0 b0 A0 G0 D g' phi1 phi2 g,
  AnnIso (G1 ++ c ~ Co (Eq a0 b0 A0) ++ G0) D g' phi1 phi2 ->
  AnnDefEq G0 (dom G0) g a0 b0 ->
  c `notin` fvc_ctx G0 -> c `notin` fvc_constraint (Eq a0 b0 A0) ->
  forall D', AtomSetImpl.remove c D [<=] D' -> dom G0 [<=] D' ->
  AnnIso (map (csub_sort c g) G1 ++ G0) D' (csub_co c g g') (csub_constraint c g phi1) (csub_constraint c g phi2).
Proof.
  intros G1 c a0 b0 A0 G0 D g' phi1 phi2 g H Hg H1 H2 D' HD HD0.
  exact (proj1 (proj2 (proj2 (tk_main c a0 b0 A0 G0 g Hg H1 H2))) _ _ _ _ _ H G1 eq_refl D' HD HD0).
Qed.
Lemma ann_csubst_ctx : forall G1 c a0 b0 A0 G0 g,
  AnnCtx (G1 ++ c ~ Co (Eq a0 b0 A0) ++ G0) ->
  AnnDefEq G0 (dom G0) g a0 b0 ->
  c `notin` fvc_ctx G0 -> c `notin` fvc_constraint (Eq a0 b0 A0) ->
  AnnCtx (map (csub_sort c g) G1 ++ G0).
Proof.
  intros G1 c a0 b0 A0 G0 g H Hg H1 H2.
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (tk_main c a0 b0 A0 G0 g Hg H1 H2))))) _ H G1 eq_refl).
Qed.


(* ===== PartW2.v ===== *)

(* inversion lemmas for the (non-converted) Pi / CPi types *)
Lemma tw_inv_pi_star : forall G rho A B, AnnTyping G (a_Pi rho A B) a_Star ->
  exists L, (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm B (a_Var_f x)) a_Star)
            /\ AnnTyping G A a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tw_inv_cpi_star : forall G phi B, AnnTyping G (a_CPi phi B) a_Star ->
  exists L, AnnPropWff G phi /\
    (forall c, c `notin` L -> AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co B (g_Var_f c)) a_Star).
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tw_reg_all :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> AnnTyping G A a_Star) /\
  (forall G D g phi1 phi2, AnnIso G D g phi1 phi2 -> True) /\
  (forall G D g a b, AnnDefEq G D g a b -> True) /\
  (forall G, AnnCtx G -> True) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind; intros; try exact I.
  - (* Star *) apply An_Star; auto.
  - (* Var *) eapply ann_ctx_binds_tm; eauto.
  - (* Pi *) apply An_Star. eapply ann_ctx_typing; eauto.
  - (* Abs *)
    apply An_Pi with (L := L); auto.
  - (* App *)
    rename a0 into Hb, H into IHb, a1 into a0.
    destruct (tw_inv_pi_star _ _ _ _ IHb) as [L [HB HA]].
    destruct (atom_fresh (L \u fv_ctx G \u fv_tm_tm_tm A \u fv_tm_tm_tm B)) as [x Hx].
    pose proof (ann_tsubst_typing nil x A G _ _ a (HB x ltac:(fsetdec)) a0
                  ltac:(fsetdec) ltac:(fsetdec)) as HS.
    simpl in HS.
    destruct (ann_ok_typing _ _ _ a0) as [Hoka _].
    rewrite (open_tm_tsub B x a) by (auto; fsetdec).
    exact HS.
  - (* Conv *) auto.
  - (* CPi *) apply An_Star. eapply ann_ctx_wff; eauto.
  - (* CAbs *)
    apply An_CPi with (L := L); auto.
  - (* CApp *)
    rename a0 into Hb, H into IHb, a2 into a0.
    destruct (tw_inv_cpi_star _ _ _ IHb) as [L [HW HB]].
    destruct (atom_fresh (L \u fvc_ctx G \u fvc_tm a \u fvc_tm b \u fvc_tm A1 \u fvc_tm B)) as [c Hc].
    pose proof (ann_csubst_typing nil c a b A1 G _ _ g (HB c ltac:(fsetdec)) a0
                  ltac:(fsetdec) ltac:(simpl; fsetdec)) as HS.
    simpl in HS.
    destruct (ann_ok_defeq _ _ _ _ _ a0) as [Hokg _].
    rewrite (open_tm_co_csub B c g) by (auto; fsetdec).
    exact HS.
  - (* Fam *)
    pose proof (ann_weaken_typing nil nil _ _ a1 G) as HW.
    simpl in HW. rewrite app_nil_r in HW. auto.
Qed.

Lemma ann_regular : forall G a A, AnnTyping G a A -> AnnTyping G A a_Star.
Proof. intros. exact (proj1 (proj2 tw_reg_all) _ _ _ H). Qed.

(* ===== PartU.v ===== *)

Lemma tu_open_tm_inj : forall t s x, x `notin` fv_tm_tm_tm t -> x `notin` fv_tm_tm_tm s ->
  open_tm_wrt_tm t (a_Var_f x) = open_tm_wrt_tm s (a_Var_f x) -> t = s.
Proof. intros. eapply (proj1 open_tm_inj); eauto. Qed.

Lemma tu_open_co_inj : forall t s x, x `notin` fvc_tm t -> x `notin` fvc_tm s ->
  open_tm_wrt_co t (g_Var_f x) = open_tm_wrt_co s (g_Var_f x) -> t = s.
Proof. intros. eapply (proj1 open_co_inj); eauto. Qed.

Ltac tu_ih :=
  repeat match goal with
  | IH : forall D' a' b', AnnDefEq ?G D' ?g a' b' -> _ , H : AnnDefEq ?G _ ?g _ _ |- _ =>
       let H' := fresh "E" in pose proof (IH _ _ _ H) as H'; clear H; destruct H' as [? ?]; subst
  | IH : forall D' a' b', AnnIso ?G D' ?g a' b' -> _ , H : AnnIso ?G _ ?g _ _ |- _ =>
       let H' := fresh "E" in pose proof (IH _ _ _ H) as H'; clear H; destruct H' as [? ?]; subst
  end.

Ltac tu_inj := repeat match goal with
 | H : a_CPi _ _ = a_CPi _ _ |- _ => inversion H; subst; clear H
 | H : a_Pi _ _ _ = a_Pi _ _ _ |- _ => inversion H; subst; clear H
 | H : Eq _ _ _ = Eq _ _ _ |- _ => inversion H; subst; clear H
 end.

Ltac tu_inv :=
  match goal with X : _ |- _ => inversion X; subst; clear X end.

Lemma tu_unique :
  (forall G phi, AnnPropWff G phi -> True) /\
  (forall G a A, AnnTyping G a A -> True) /\
  (forall G D g p1 p2, AnnIso G D g p1 p2 -> forall D' q1 q2, AnnIso G D' g q1 q2 -> q1 = p1 /\ q2 = p2) /\
  (forall G D g a b, AnnDefEq G D g a b -> forall D' a' b', AnnDefEq G D' g a' b' -> a' = a /\ b' = b) /\
  (forall G, AnnCtx G -> True) /\
  (forall S, AnnSig S -> True).
Proof.
  apply Ann_mutind with
   (P := fun _ _ _ => True) (P0 := fun _ _ _ _ => True) (P3 := fun _ _ => True) (P4 := fun _ _ => True)
   (P1 := fun G D g p1 p2 _ => forall D' q1 q2, AnnIso G D' g q1 q2 -> q1 = p1 /\ q2 = p2)
   (P2 := fun G D g a b _ => forall D' a' b', AnnDefEq G D' g a' b' -> a' = a /\ b' = b);
  try (intros; exact I).
  all: intros; tu_inv; tu_ih; tu_inj; try (split; reflexivity).
  all: idtac.
  1: { pose proof (binds_unique _ _ _ _ _ H3 b0 (ann_ctx_uniq _ a0)) as E; inversion E; subst; auto. }
  1: { pick fresh x for (L \u L0 \u fv_tm_tm_tm B0 \u fv_tm_tm_tm B1 \u fv_tm_tm_tm B2 \u fv_tm_tm_tm B3 \u fv_tm_tm_tm B4 \u fv_tm_tm_tm B5).
    destruct (H0 x ltac:(fsetdec) _ _ _ (H9 x ltac:(fsetdec))) as [E1 E2].
    assert (B0 = B1) by (eapply tu_open_tm_inj; [ | | exact E1]; fsetdec).
    assert (B5 = B2) by (eapply tu_open_tm_inj; [ | | exact E2]; fsetdec).
    subst.
    assert (B4 = B3) by (eapply tu_open_tm_inj with (x:=x); [fsetdec|fsetdec| rewrite (H10 x ltac:(fsetdec)), (e x ltac:(fsetdec)); reflexivity]).
    subst; auto. }
  1: { pick fresh x for (L \u L0 \u fv_tm_tm_tm b0 \u fv_tm_tm_tm b1 \u fv_tm_tm_tm b2 \u fv_tm_tm_tm b3 \u fv_tm_tm_tm b4 \u fv_tm_tm_tm b5).
    destruct (H0 x ltac:(fsetdec) _ _ _ (H9 x ltac:(fsetdec))) as [E1 E2].
    assert (b0 = b1) by (eapply tu_open_tm_inj; [ | | exact E1]; fsetdec).
    assert (b5 = b2) by (eapply tu_open_tm_inj; [ | | exact E2]; fsetdec).
    subst.
    assert (b4 = b3) by (eapply tu_open_tm_inj with (x:=x); [fsetdec|fsetdec| rewrite (H10 x ltac:(fsetdec)), (e x ltac:(fsetdec)); reflexivity]).
    subst; auto. }
  1: { pick fresh x for (L \u L0 \u fvc_tm B0 \u fvc_tm B1 \u fvc_tm B2 \u fvc_tm B3 \u fvc_tm B4 \u fvc_tm B5).
    destruct (H0 x ltac:(fsetdec) _ _ _ (H8 x ltac:(fsetdec))) as [E1 E2].
    assert (B0 = B1) by (eapply tu_open_co_inj; [ | | exact E1]; fsetdec).
    assert (B5 = B2) by (eapply tu_open_co_inj; [ | | exact E2]; fsetdec).
    subst.
    assert (B4 = B3) by (eapply tu_open_co_inj with (x:=x); [fsetdec|fsetdec| rewrite (H9 x ltac:(fsetdec)), (e x ltac:(fsetdec)); reflexivity]).
    subst; auto. }
  1: { pick fresh x for (L \u L0 \u fvc_tm a1 \u fvc_tm a2 \u fvc_tm a3 \u fvc_tm a8 \u fvc_tm a9 \u fvc_tm a10).
    destruct (H0 x ltac:(fsetdec) _ _ _ (H10 x ltac:(fsetdec))) as [E1 E2].
    assert (a8 = a1) by (eapply tu_open_co_inj; [ | | exact E1]; fsetdec).
    assert (a10 = a2) by (eapply tu_open_co_inj; [ | | exact E2]; fsetdec).
    subst.
    assert (a9 = a3) by (eapply tu_open_co_inj with (x:=x); [fsetdec|fsetdec| rewrite (H11 x ltac:(fsetdec)), (e x ltac:(fsetdec)); reflexivity]).
    subst; auto. }
  Qed.

Lemma tu_defeq_unique : forall G D g a b D' a' b',
  AnnDefEq G D g a b -> AnnDefEq G D' g a' b' -> a' = a /\ b' = b.
Proof.
  intros. destruct tu_unique as (_ & _ & _ & U & _). eauto.
Qed.

(* ---------- typing of FixDef ---------- *)
Lemma tu_binds_hd : forall x (s:sort) G, binds x s (x ~ s ++ G).
Proof. intros. simpl. apply binds_cons_iff; left; auto. Qed.

Lemma tu_binds_tl : forall x y (s s':sort) G, x <> y -> binds x s G -> binds x s (y ~ s' ++ G).
Proof. intros. simpl. apply binds_cons_iff; right; auto. Qed.

Lemma tu_ctx_tm : forall G x A, AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G ->
  AnnCtx (x ~ Tm A ++ G).
Proof. intros. apply An_ConsTm; auto. Qed.

Lemma tu_fix_typing : forall G, AnnCtx G -> AnnTyping nil FixTy a_Star -> AnnTyping G FixDef FixTy.
Proof.
  intros G HG HF. unfold FixDef, FixTy.
  eapply An_Abs with (L := dom G).
  - apply An_Star; auto.
  - intros x Hx.
    assert (C1 : AnnCtx (x ~ Tm a_Star ++ G)) by (apply tu_ctx_tm; auto using An_Star).
    assert (Tx : AnnTyping (x ~ Tm a_Star ++ G) (a_Var_f x) a_Star)
      by (apply An_Var; [ exact C1 | apply tu_binds_hd ]).
    assert (P : AnnTyping (x ~ Tm a_Star ++ G) (a_Pi Rel (a_Var_f x) (a_Var_f x)) a_Star).
    { eapply An_Pi with (L := dom G \u {{x}}); [ | exact Tx].
      intros y Hy. unfold open_tm_wrt_tm; simpl.
      apply An_Var.
      - apply tu_ctx_tm; [ assumption | assumption | simpl dom; fsetdec ].
      - apply tu_binds_tl; [ intro; subst; fsetdec | apply tu_binds_hd ]. }
    unfold open_tm_wrt_tm; simpl.
    eapply An_Abs with (L := dom G \u {{x}}).
    + exact P.
    + intros f Hf.
      assert (C2 : AnnCtx (f ~ Tm (a_Pi Rel (a_Var_f x) (a_Var_f x)) ++ x ~ Tm a_Star ++ G))
        by (apply tu_ctx_tm; [ assumption | assumption | simpl dom; fsetdec ]).
      unfold open_tm_wrt_tm; simpl.
      assert (Tf : AnnTyping (f ~ Tm (a_Pi Rel (a_Var_f x) (a_Var_f x)) ++ x ~ Tm a_Star ++ G) (a_Var_f f)
                       (a_Pi Rel (a_Var_f x) (a_Var_f x))) by (apply An_Var; [ exact C2 | apply tu_binds_hd ]).
      assert (Tx2 : AnnTyping (f ~ Tm (a_Pi Rel (a_Var_f x) (a_Var_f x)) ++ x ~ Tm a_Star ++ G) (a_Var_f x) a_Star).
      { apply An_Var; [ exact C2 | apply tu_binds_tl; [ intro; subst; fsetdec | apply tu_binds_hd ] ]. }
      eapply An_App with (A := a_Var_f x) (B := a_Var_f x).
      * exact Tf.
      * eapply An_App with (A := a_Pi Rel (a_Var_f x) (a_Var_f x)) (B := a_Var_f x).
        -- eapply An_App with (B := a_Pi Rel (a_Pi Rel (a_Var_b 0) (a_Var_b 1)) (a_Var_b 1)) (A := a_Star)
             (rho := Irrel) (b := a_Fam Fix).
           ++ eapply An_Fam; [ exact C2 | | exact HF ]. unfold an_toplevel. apply binds_one_iff; auto.
           ++ exact Tx2.
        -- exact Tf.
    + intros f Hf. apply Rho_Rel. auto.
  - intros x Hx. apply Rho_IrrRel. unfold open_tm_wrt_tm; simpl. fsetdec.
Qed.

(* ---------- inversion lemmas ---------- *)
Lemma tu_inv_app : forall G b rho a T, AnnTyping G (a_App b rho a) T ->
  exists A B, AnnTyping G b (a_Pi rho A B) /\ AnnTyping G a A /\ T = open_tm_wrt_tm B a.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tu_inv_abs : forall G rho A a T, AnnTyping G (a_Abs rho A a) T ->
  exists L B, AnnTyping G A a_Star /\
    (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) /\
    (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))) /\
    T = a_Pi rho A B.
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma tu_inv_conv : forall G a g T, AnnTyping G (a_Conv a g) T ->
  exists A, AnnTyping G a A /\ AnnDefEq G (dom G) g A T /\ AnnTyping G T a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tu_inv_capp : forall G a g T, AnnTyping G (a_CApp a g) T ->
  exists B a0 b0 A1, AnnTyping G a (a_CPi (Eq a0 b0 A1) B) /\ AnnDefEq G (dom G) g a0 b0 /\
    T = open_tm_wrt_co B g.
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma tu_inv_cabs : forall G phi a T, AnnTyping G (a_CAbs phi a) T ->
  exists L B, AnnPropWff G phi /\
    (forall c, c `notin` L -> AnnTyping (c ~ Co phi ++ G) (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co B (g_Var_f c))) /\
    T = a_CPi phi B.
Proof. intros. inversion H; subst. eauto 10. Qed.

Lemma tu_inv_fam : forall G F T, AnnTyping G (a_Fam F) T ->
  exists a, AnnCtx G /\ binds F (Ax a T) an_toplevel /\ AnnTyping nil T a_Star.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tu_inv_pi : forall G rho A B T, AnnTyping G (a_Pi rho A B) T -> AnnTyping G A a_Star.
Proof. intros. inversion H; subst. auto. Qed.

Arguments tu_inv_app {G b rho a T} _.
Arguments tu_inv_abs {G rho A a T} _.
Arguments tu_inv_conv {G a g T} _.
Arguments tu_inv_capp {G a g T} _.
Arguments tu_inv_cabs {G phi a T} _.
Arguments tu_inv_fam {G F T} _.
(* ---------- fv of erased opening ---------- *)
Lemma tu_open_fv : forall t b x, x `notin` fv_tm_tm_tm (open_tm_wrt_tm t (a_Var_f x)) -> ok_tm 0 0 b ->
  fv_tm_tm_tm (open_tm_wrt_tm t b) [<=] fv_tm_tm_tm t.
Proof.
  intros t b x H Hb.
  assert (Hl : fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm t (a_Var_f x))) by (exact (proj1 (fv_open_tm_lower _) t 0)).
  assert (Hu : fv_tm_tm_tm (open_tm_wrt_tm t (a_Var_f x)) [<=] {{x}} \u fv_tm_tm_tm t) by (exact (proj1 (fv_open_tm_upper _) t 0)).
  assert (Hx : x `notin` fv_tm_tm_tm t) by fsetdec.
  rewrite (open_tm_tsub t x b Hx Hb).
  rewrite (proj1 tsub_fresh _ _ _ H). fsetdec.
Qed.

Lemma tu_fv_open_upper : forall t b, fv_tm_tm_tm (open_tm_wrt_tm t b) [<=] fv_tm_tm_tm b \u fv_tm_tm_tm t.
Proof. intros. exact (proj1 (fv_open_tm_upper _) t 0). Qed.

Lemma tu_fv_open_lower : forall t b, fv_tm_tm_tm t [<=] fv_tm_tm_tm (open_tm_wrt_tm t b).
Proof. intros. exact (proj1 (fv_open_tm_lower _) t 0). Qed.

(* ---------- main induction ---------- *)
Lemma tu_pres : forall G a a', head_reduction G a a' -> forall T, AnnTyping G a T ->
  AnnTyping G a' T /\ fv_tm_tm_tm (erase_tm a') [<=] fv_tm_tm_tm (erase_tm a).
Proof.
  intros G a a' H. induction H; intros T HT.
  - (* AppLeft *)
    destruct (tu_inv_app HT) as (A & B & Hb & Ha & ->).
    destruct (IHhead_reduction _ Hb) as [H1 H2].
    split; [ eapply An_App; eauto | simpl; destruct rho; simpl; fsetdec ].
  - (* AppAbs *)
    destruct (tu_inv_app HT) as (A' & B & Hb & Ha & ->).
    destruct (tu_inv_abs Hb) as (L & B' & HA & Hbody & Hrho & E).
    inversion E; subst; clear E.
    destruct (ann_ok_typing _ _ _ Ha) as [Hok _].
    split.
    + pick fresh x for (L \u fv_tm_tm_tm w \u fv_tm_tm_tm B' \u fv_ctx G \u fv_tm_tm_tm A).
      pose proof (ann_tsubst_typing nil x A G _ _ a (Hbody x ltac:(fsetdec)) Ha ltac:(fsetdec) ltac:(fsetdec)) as Hs1.
      simpl in Hs1.
      rewrite <- (open_tm_tsub w x a ltac:(fsetdec) Hok) in Hs1.
      rewrite <- (open_tm_tsub B' x a ltac:(fsetdec) Hok) in Hs1.
      exact Hs1.
    + unfold open_tm_wrt_tm. rewrite (proj1 erase_open_tm).
      destruct rho; simpl.
      * pose proof (tu_fv_open_upper (erase_tm w) (erase_tm a)). unfold open_tm_wrt_tm in H0. fsetdec.
      * pick fresh x for (L \u fv_tm_tm_tm w).
        pose proof (Hrho x ltac:(fsetdec)) as Hr.
        assert (H3 : x `notin` fv_tm_tm_tm (erase_tm (open_tm_wrt_tm w (a_Var_f x)))) by (inversion Hr; assumption).
        unfold open_tm_wrt_tm in H3. rewrite (proj1 erase_open_tm) in H3. simpl in H3.
        pose proof (tu_open_fv (erase_tm w) (erase_tm a) x H3 (proj1 ok_erase _ _ _ Hok _)).
        unfold open_tm_wrt_tm in H0. fsetdec.
  - (* CAppLeft *)
    destruct (tu_inv_capp HT) as (B & a0 & b0 & A1 & Hb & Hg & ->).
    destruct (IHhead_reduction _ Hb) as [H1 H2].
    split; [ eapply An_CApp; eauto | simpl; fsetdec ].
  - (* CAppCAbs *)
    destruct (tu_inv_capp HT) as (B & a0 & b0 & A0 & Hb & Hg & ->).
    destruct (tu_inv_cabs Hb) as (L & B' & Hw & Hbody & E).
    inversion E; subst; clear E.
    destruct (ann_ok_defeq _ _ _ _ _ Hg) as [Hok _].
    split.
    + pick fresh c for (L \u fvc_tm b \u fvc_tm B' \u fvc_ctx G \u fvc_constraint (Eq a0 b0 A0)).
      pose proof (ann_csubst_typing nil c a0 b0 A0 G _ _ g (Hbody c ltac:(fsetdec)) Hg ltac:(fsetdec) ltac:(fsetdec)) as Hs1.
      simpl in Hs1.
      rewrite <- (open_tm_co_csub b c g ltac:(fsetdec) Hok) in Hs1.
      rewrite <- (open_tm_co_csub B' c g ltac:(fsetdec) Hok) in Hs1.
      exact Hs1.
    + unfold open_tm_wrt_co. rewrite (proj1 erase_open_co). simpl. fsetdec.
  - (* AbsTerm *)
    destruct (tu_inv_abs HT) as (L' & B & HA & Hbody & Hrho & ->).
    split.
    + eapply An_Abs with (L := L \u L'); [ exact HA | | ].
      * intros x Hx. destruct (H1 x ltac:(fsetdec) _ (Hbody x ltac:(fsetdec))) as [? _]. assumption.
      * intros x Hx. apply Rho_IrrRel.
        pose proof (Hrho x ltac:(fsetdec)) as Hr.
        assert (H3 : x `notin` fv_tm_tm_tm (erase_tm (open_tm_wrt_tm b (a_Var_f x)))) by (inversion Hr; assumption).
        destruct (H1 x ltac:(fsetdec) _ (Hbody x ltac:(fsetdec))) as [_ Hf]. fsetdec.
    + pick fresh x for (L \u L' \u fv_tm_tm_tm b \u fv_tm_tm_tm b').
      destruct (H1 x ltac:(fsetdec) _ (Hbody x ltac:(fsetdec))) as [_ Hf].
      unfold open_tm_wrt_tm in Hf. rewrite (proj1 erase_open_tm) in Hf. rewrite (proj1 erase_open_tm) in Hf.
      pose proof (tu_fv_open_upper (erase_tm b) (a_Var_f x)) as Hu. unfold open_tm_wrt_tm in Hu.
      pose proof (tu_fv_open_lower (erase_tm b') (a_Var_f x)) as Hl. unfold open_tm_wrt_tm in Hl.
      pose proof (proj1 fv_erase b') as Hb'. 
      simpl. simpl in Hf, Hu, Hl. fsetdec.
  - (* Axiom *)
    destruct (tu_inv_fam HT) as (a0 & HC & Hb & HF).
    destruct (an_toplevel_binds _ _ _ H) as (-> & -> & ->).
    destruct (an_toplevel_binds _ _ _ Hb) as (_ & _ & ->).
    split; [ apply tu_fix_typing; assumption | unfold FixDef; simpl; fsetdec ].
  - (* ConvTerm *)
    destruct (tu_inv_conv HT) as (A0 & Hv & Hg & Hs).
    destruct (IHhead_reduction _ Hv) as [H1 H2].
    split; [ eapply An_Conv; eauto | simpl; assumption ].
  - (* Combine *)
    destruct (tu_inv_conv HT) as (A1 & Hin & Hg2 & Hs).
    destruct (tu_inv_conv Hin) as (A0 & Hv & Hg1 & HA1).
    pose proof (ann_regular _ _ _ Hv) as HA0.
    pose proof (ann_ctx_typing _ _ _ Hv) as HC.
    split.
    + eapply An_Conv; [ exact Hv | | exact Hs ].
      eapply An_Trans with (A := a_Star) (A1 := a_Star) (g3 := g_Refl a_Star);
        [ exact Hg1 | exact Hg2 | exact HA0 | exact HA1 | apply An_Refl with (A := a_Star); apply An_Star; exact HC ].
    + simpl. fsetdec.
  - (* Push *)
    subst.
    destruct (tu_inv_app HT) as (A & B & Hb & Ha & ->).
    destruct (tu_inv_conv Hb) as (A0 & Hv & Hg & Hpi).
    destruct (tu_defeq_unique _ _ _ _ _ _ _ _ Hg H0) as [E1 E2].
    inversion E2; subst; clear E2.
    pose proof (ann_regular _ _ _ Hv) as Hpi1.
    pose proof (ann_regular _ _ _ HT) as HTs.
    pose proof (tu_inv_pi _ _ _ _ _ Hpi1) as HA1.
    pose proof (tu_inv_pi _ _ _ _ _ Hpi) as HA2.
    pose proof (ann_ctx_typing _ _ _ Hv) as HC.
    assert (HPF : AnnDefEq G (dom G) (g_PiFst g) A1 A) by (eapply An_PiFst; exact H0).
    assert (HSym : AnnDefEq G (dom G) (g_Sym (g_PiFst g)) A A1).
    { eapply An_Sym with (B := a_Star) (A := a_Star) (g1 := g_Refl a_Star);
        [ exact HA1 | exact HA2 | apply An_Refl with (A := a_Star); apply An_Star; exact HC | exact HPF ]. }
    assert (Hb' : AnnTyping G (a_Conv b (g_Sym (g_PiFst g))) A1) by (eapply An_Conv; [ exact Ha | exact HSym | exact HA1 ]).
    assert (HR2 : AnnDefEq G (dom G) (g_Refl2 (a_Conv b (g_Sym (g_PiFst g))) b (g_PiFst g)) (a_Conv b (g_Sym (g_PiFst g))) b).
    { eapply An_EraseEq; [ exact Hb' | exact Ha | reflexivity | exact HPF ]. }
    assert (Hg' : AnnDefEq G (dom G) (g_PiSnd g (g_Refl2 (a_Conv b (g_Sym (g_PiFst g))) b (g_PiFst g)))
                    (open_tm_wrt_tm B1 (a_Conv b (g_Sym (g_PiFst g)))) (open_tm_wrt_tm B b)).
    { eapply An_PiSnd; [ exact H0 | exact HR2 | exact Hb' | exact Ha ]. }
    split.
    + eapply An_Conv; [ eapply An_App; [ exact Hv | exact Hb' ] | exact Hg' | exact HTs ].
    + simpl. destruct rho; simpl; fsetdec.
  - (* CPush *)
    subst.
    destruct (tu_inv_capp HT) as (B & a0 & b0 & A0 & Hb & Hg1 & ->).
    destruct (tu_inv_conv Hb) as (A' & Hv & Hg & Hpi).
    destruct (tu_defeq_unique _ _ _ _ _ _ _ _ Hg H0) as [E1 E2].
    inversion E2; subst; clear E2.
    pose proof (ann_regular _ _ _ HT) as HTs.
    destruct phi1 as [a1 b1 C1].
    assert (Hi1 : AnnIso G (dom G) (g_CPiFst g) (Eq a1 b1 C1) (Eq a0 b0 A0)) by (eapply An_CPiFst; exact H0).
    assert (Hi2 : AnnIso G (dom G) (g_Sym (g_CPiFst g)) (Eq a0 b0 A0) (Eq a1 b1 C1)) by (apply An_IsoSym; exact Hi1).
    assert (Hg1' : AnnDefEq G (dom G) (g_Cast g1 (g_Sym (g_CPiFst g))) a1 b1) by (eapply An_Cast; [ exact Hg1 | exact Hi2 ]).
    assert (Hg' : AnnDefEq G (dom G) (g_CPiSnd g (g_Cast g1 (g_Sym (g_CPiFst g))) g1)
                    (open_tm_wrt_co A1 (g_Cast g1 (g_Sym (g_CPiFst g)))) (open_tm_wrt_co B g1)).
    { eapply An_CPiSnd; [ exact H0 | exact Hg1' | exact Hg1 ]. }
    split.
    + eapply An_Conv; [ eapply An_CApp; [ exact Hv | exact Hg1' ] | exact Hg' | exact HTs ].
    + simpl. fsetdec.
Qed.

Theorem preservation : forall G a A, AnnTyping G a A -> forall a', head_reduction G a a' -> AnnTyping G a' A.
Proof. intros. eapply tu_pres; eauto. Qed.


(* ===== PartC1.v ===== *)

(* ---- definitions copied verbatim from IfC.v ---- *)
Inductive ParS : tm -> tm -> Prop :=
  | ParS_refl : forall a, ParS a a
  | ParS_step : forall a b c, Par nil empty a b -> ParS b c -> ParS a c.

Definition conv (a b : tm) : Prop := exists c, ParS a c /\ ParS b c.

Definition GoodC (G : context) (D : available_props) : Prop :=
  forall c1 A B1 T1, binds c1 (Co (Eq A B1 T1)) G -> c1 `in` D ->
    exists C, Par G D A C /\ Par G D B1 C.

Notation tcP := (Par nil empty).

Lemma Par_ctx_irrel : forall G D a b G' D', Par G D a b -> Par G' D' a b.
Proof.
  intros G D a b G' D' H. revert G' D'.
  induction H; intros; try (econstructor; eauto; fail).
Qed.

(* ---- the "erased" fragment ---- *)
Fixpoint tc_er (t:tm) : Prop :=
  match t with
  | a_Star => True
  | a_Var_b _ => True
  | a_Var_f _ => True
  | a_Fam _ => True
  | a_Const _ => True
  | a_Bullet => True
  | a_UAbs _ b => tc_er b
  | a_UCAbs b => tc_er b
  | a_App a _ b => tc_er a /\ tc_er b
  | a_Pi _ A B => tc_er A /\ tc_er B
  | a_CPi phi B => tc_erc phi /\ tc_er B
  | a_CApp a g => tc_er a /\ g = g_Triv
  | _ => False
  end
with tc_erc (phi:constraint) : Prop :=
  match phi with Eq a b A => tc_er a /\ tc_er b /\ tc_er A end.

Ltac tc_simp := intros; simpl in *; destr_all; subst; simpl in *.
Ltac tc_fin := try contradiction; repeat split; first [ exact I | eauto | tauto | discriminate ].

Lemma tc_er_open :
  (forall t k s, tc_er t -> tc_er s -> tc_er (open_tm_wrt_tm_rec k s t)) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t k s, tc_erc t -> tc_er s -> tc_erc (open_constraint_wrt_tm_rec k s t)).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; lt_cases; simpl in *; tc_fin.
Qed.

Lemma tc_er_open_inv :
  (forall t k y, tc_er (open_tm_wrt_tm_rec k (a_Var_f y) t) -> tc_er t) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t k y, tc_erc (open_constraint_wrt_tm_rec k (a_Var_f y) t) -> tc_erc t).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; lt_cases; simpl in *; try tc_fin.
  all: try (match goal with g : co |- _ => destruct g; simpl in *; try discriminate; tc_fin end).
Qed.

Lemma tc_er_open_co_id :
  (forall t k g, tc_er t -> open_tm_wrt_co_rec k g t = t) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t k g, tc_erc t -> open_constraint_wrt_co_rec k g t = t).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; try tauto; f_equal; auto.
Qed.

Lemma tc_er_open_co_inv :
  (forall t k c, tc_er (open_tm_wrt_co_rec k (g_Var_f c) t) -> tc_er t) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t k c, tc_erc (open_constraint_wrt_co_rec k (g_Var_f c) t) -> tc_erc t).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; try tc_fin.
  all: try (match goal with g : co |- _ => destruct g; simpl in *; lt_cases; simpl in *; try discriminate; tc_fin end).
Qed.

Lemma tc_er_erase :
  (forall t, tc_er (erase_tm t)) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t, tc_erc (erase_constraint t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with r : relflag |- _ => destruct r end; simpl in *; repeat split; auto.
Qed.

Lemma tc_er_okm :
  (forall t n m, tc_er t -> ok_tm n m t -> forall m', ok_tm n m' t) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t n m, tc_erc t -> ok_constraint n m t -> forall m', ok_constraint n m' t).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; try tauto; repeat split; eauto.
Qed.

(* ---- closing ---- *)
Lemma tc_tcl_open :
  (forall t n m x, ok_tm n m t -> open_tm_wrt_tm_rec n (a_Var_f x) (tcl_tm x n t) = t) /\
  (forall t n m x, ok_brs n m t -> open_brs_wrt_tm_rec n (a_Var_f x) (tcl_brs x n t) = t) /\
  (forall t n m x, ok_co n m t -> open_co_wrt_tm_rec n (a_Var_f x) (tcl_co x n t) = t) /\
  (forall t n m x, ok_constraint n m t -> open_constraint_wrt_tm_rec n (a_Var_f x) (tcl_constraint x n t) = t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *; destr_all;
  try (destruct (_ == _)); simpl; lt_cases; simpl; try lia; subst; try reflexivity;
  f_equal; eauto.
Qed.

Lemma tc_fv_tcl :
  (forall t k x, x `notin` fv_tm_tm_tm (tcl_tm x k t)) /\
  (forall t k x, x `notin` fv_tm_tm_brs (tcl_brs x k t)) /\
  (forall t k x, x `notin` fv_tm_tm_co (tcl_co x k t)) /\
  (forall t k x, x `notin` fv_tm_tm_constraint (tcl_constraint x k t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl;
  try (destruct (_ == _)); simpl; try fsetdec; try (repeat split; fsetdec).
  all: try (repeat apply notin_union; eauto).
Qed.

Lemma tc_ok_tcl :
  (forall t n m x, ok_tm n m t -> ok_tm (S n) m (tcl_tm x n t)) /\
  (forall t n m x, ok_brs n m t -> ok_brs (S n) m (tcl_brs x n t)) /\
  (forall t n m x, ok_co n m t -> ok_co (S n) m (tcl_co x n t)) /\
  (forall t n m x, ok_constraint n m t -> ok_constraint (S n) m (tcl_constraint x n t)).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *; destr_all;
  try (destruct (_ == _)); simpl; repeat split; try lia; eauto.
Qed.

Lemma tc_er_tcl :
  (forall t x k, tc_er t -> tc_er (tcl_tm x k t)) /\
  (forall t:brs, True) /\ (forall t:co, True) /\
  (forall t x k, tc_erc t -> tc_erc (tcl_constraint x k t)).
Proof.
  apply tm_brs_co_constraint_mutind; tc_simp; try tauto; try (destruct (_ == _)); simpl; try tauto.
  all: try (repeat split; eauto).
Qed.

(* ---- toplevel ---- *)
Lemma tc_toplevel_binds : forall F a A, binds F (Ax a A) toplevel ->
  F = Fix /\ a = erase_tm FixDef /\ A = erase_tm FixTy.
Proof.
  intros F a A H. unfold toplevel, erase_sig, an_toplevel in H.
  change (binds F (Ax a A) (Fix ~ erase_csort (Ax FixDef FixTy))) in H.
  apply binds_one_iff in H. destruct H as [? H]. unfold erase_csort in H.
  injection H; intros; subst; auto.
Qed.

Lemma tc_toplevel_fix : binds Fix (Ax (erase_tm FixDef) (erase_tm FixTy)) toplevel.
Proof.
  unfold toplevel, erase_sig, an_toplevel.
  change (binds Fix (Ax (erase_tm FixDef) (erase_tm FixTy)) (Fix ~ erase_csort (Ax FixDef FixTy))).
  apply binds_one_iff; auto.
Qed.

Lemma tc_fixdef_ok : ok_tm 0 0 (erase_tm FixDef).
Proof.
  eapply (proj1 ok_erase FixDef 0 0); unfold FixDef; simpl; repeat split; lia.
Qed.

Lemma tc_fixdef_fv : forall x, x `notin` fv_tm_tm_tm (erase_tm FixDef).
Proof.
  intros x. pose proof (proj1 fv_erase FixDef) as H. unfold FixDef in *. simpl in *. fsetdec.
Qed.

Lemma tc_fixdef_er : tc_er (erase_tm FixDef).
Proof. apply (proj1 tc_er_erase). Qed.

Lemma tc_lc_of_ok : forall a, ok_tm 0 0 a -> lc_tm a.
Proof. intros; apply (proj1 ok_lc); auto. Qed.

Lemma tc_ok_Pi_body : forall B x, ok_tm 0 0 (open_tm_wrt_tm B (a_Var_f x)) -> ok_tm 1 0 B.
Proof. intros. eapply (proj1 ok_open_tm_inv); eauto. Qed.
Lemma tc_ok_co_body : forall B x, ok_tm 0 0 (open_tm_wrt_co B (g_Var_f x)) -> ok_tm 0 1 B.
Proof. intros. eapply (proj1 ok_open_co_inv); eauto. Qed.
Lemma tc_ok_open : forall B b, ok_tm 1 0 B -> ok_tm 0 0 b -> ok_tm 0 0 (open_tm_wrt_tm B b).
Proof. intros. unfold open_tm_wrt_tm. apply (proj1 ok_open_tm); auto. Qed.
Lemma tc_ok_open_co : forall B, ok_tm 0 1 B -> ok_tm 0 0 (open_tm_wrt_co B g_Triv).
Proof. intros. unfold open_tm_wrt_co. apply (proj1 ok_open_co); simpl; auto. Qed.
Lemma tc_ok_open_var : forall B x, ok_tm 1 0 B -> ok_tm 0 0 (open_tm_wrt_tm B (a_Var_f x)).
Proof. intros. apply tc_ok_open; simpl; auto. Qed.
Lemma tc_ok_open_cvar : forall B x, ok_tm 0 1 B -> ok_tm 0 0 (open_tm_wrt_co B (g_Var_f x)).
Proof. intros. unfold open_tm_wrt_co. apply (proj1 ok_open_co); simpl; auto. Qed.

Lemma tc_Par_ok : forall G D a b, Par G D a b -> ok_tm 0 0 a /\ ok_tm 0 0 b.
Proof.
  intros G D a b H. induction H; destr_all.
  - split; apply (proj2 (proj2 (proj2 lc_ok))); auto.
  - simpl in *. repeat split; auto. apply tc_ok_open; auto.
  - simpl in *; auto.
  - simpl in *. split; auto. apply tc_ok_open_co; auto.
  - simpl in *; auto.
  - destruct (atom_fresh L) as [x Hx]. match goal with Hc : forall y, y `notin` L -> ok_tm 0 0 _ /\ _ |- _ => specialize (Hc x Hx) end; destr_all; simpl.
    split; eapply tc_ok_Pi_body; eauto.
  - destruct (atom_fresh L) as [x Hx]. match goal with Hc : forall y, y `notin` L -> ok_tm 0 0 _ /\ _ |- _ => specialize (Hc x Hx) end; destr_all; simpl. repeat split; auto;
    eapply tc_ok_Pi_body; eauto.
  - destruct (atom_fresh L) as [x Hx]. match goal with Hc : forall y, y `notin` L -> ok_tm 0 0 _ /\ _ |- _ => specialize (Hc x Hx) end; destr_all; simpl.
    split; eapply tc_ok_co_body; eauto.
  - destruct (atom_fresh L) as [x Hx]. match goal with Hc : forall y, y `notin` L -> ok_tm 0 0 _ /\ _ |- _ => specialize (Hc x Hx) end; destr_all; simpl.
    repeat split; auto; eapply tc_ok_co_body; eauto.
  - apply tc_toplevel_binds in H as (? & ? & ?). subst. simpl. split; auto using tc_fixdef_ok.
Qed.

Lemma tc_Par_er : forall G D a b, Par G D a b -> tc_er a -> tc_er b.
Proof.
  intros G D a b H. induction H; intros Her; simpl in Her; destr_all; subst.
  - auto.
  - specialize (IHPar1 H1). specialize (IHPar2 H2). simpl in IHPar1.
    unfold open_tm_wrt_tm. apply (proj1 tc_er_open); auto.
  - simpl; auto.
  - specialize (IHPar H0). simpl in IHPar. unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id); auto.
  - simpl; auto.
  - destruct (atom_fresh L) as [x Hx]. specialize (H0 x Hx).
    assert (tc_er (open_tm_wrt_tm a (a_Var_f x))) by (apply (proj1 tc_er_open); simpl; auto).
    simpl. eapply (proj1 tc_er_open_inv). apply H0; auto.
  - destruct (atom_fresh L) as [x Hx]. specialize (H1 x Hx).
    assert (tc_er (open_tm_wrt_tm B (a_Var_f x))) by (apply (proj1 tc_er_open); simpl; auto).
    simpl. split; auto. eapply (proj1 tc_er_open_inv). apply H1; auto.
  - destruct (atom_fresh L) as [x Hx]. specialize (H0 x Hx).
    assert (tc_er (open_tm_wrt_co a (g_Var_f x))) by (unfold open_tm_wrt_co; rewrite (proj1 tc_er_open_co_id); auto).
    simpl. eapply (proj1 tc_er_open_co_inv). apply H0; auto.
  - destruct (atom_fresh L) as [x Hx]. specialize (H2 x Hx).
    assert (tc_er (open_tm_wrt_co a (g_Var_f x))) by (unfold open_tm_wrt_co; rewrite (proj1 tc_er_open_co_id); auto).
    simpl. repeat split; auto. eapply (proj1 tc_er_open_co_inv). apply H2; auto.
  - apply tc_toplevel_binds in H as (? & ? & ?). subst. apply tc_fixdef_er.
Qed.

(* ---- substitution ---- *)
Definition tc_parc (p q : constraint) : Prop :=
  match p, q with Eq a b A, Eq a' b' A' => tcP a a' /\ tcP b b' /\ tcP A A' end.

Lemma tc_ok_ok : forall a, lc_tm a -> ok_tm 0 0 a.
Proof. apply (proj2 (proj2 (proj2 lc_ok))). Qed.
Lemma tc_par_refl_ok : forall G D a, ok_tm 0 0 a -> Par G D a a.
Proof. intros. apply Par_Refl. apply tc_lc_of_ok; auto. Qed.
Lemma tc_er_open_var : forall B y, tc_er B -> tc_er (open_tm_wrt_tm B (a_Var_f y)).
Proof. intros. apply (proj1 tc_er_open); simpl; auto. Qed.
Lemma tc_er_open_cvar : forall B c, tc_er B -> tc_er (open_tm_wrt_co B (g_Var_f c)).
Proof. intros. unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id); auto. Qed.
Hint Resolve tc_er_open_var tc_er_open_cvar : tc.

Lemma tc_bind_sub : forall x b b' B B' y, ok_tm 0 0 b -> ok_tm 0 0 b' -> y <> x ->
  tcP (tsub_tm x b (open_tm_wrt_tm B (a_Var_f y))) (tsub_tm x b' (open_tm_wrt_tm B' (a_Var_f y))) ->
  tcP (open_tm_wrt_tm (tsub_tm x b B) (a_Var_f y)) (open_tm_wrt_tm (tsub_tm x b' B') (a_Var_f y)).
Proof.
  intros. rewrite <- (tsub_open_tm_var _ x b y) by auto.
  rewrite <- (tsub_open_tm_var _ x b' y) by auto. auto.
Qed.
Lemma tc_cbind_sub : forall x b b' B B' c, ok_tm 0 0 b -> ok_tm 0 0 b' ->
  tcP (tsub_tm x b (open_tm_wrt_co B (g_Var_f c))) (tsub_tm x b' (open_tm_wrt_co B' (g_Var_f c))) ->
  tcP (open_tm_wrt_co (tsub_tm x b B) (g_Var_f c)) (open_tm_wrt_co (tsub_tm x b' B') (g_Var_f c)).
Proof.
  intros. rewrite <- (tsub_open_co_var _ x b c) by auto.
  rewrite <- (tsub_open_co_var _ x b' c) by auto. auto.
Qed.

Ltac tc_get_ok := match goal with Hp : tcP ?b ?b', Hk : ok_tm 0 0 ?b |- _ => pose proof (tc_Par_ok _ _ _ _ Hp) as [? ?] end.

Lemma tc_par_subst_refl_aux :
  (forall phi, lc_constraint phi -> tc_erc phi -> forall b b' x, tcP b b' -> ok_tm 0 0 b ->
      tc_parc (tsub_constraint x b phi) (tsub_constraint x b' phi)) /\
  (forall g, lc_co g -> True) /\ (forall g, lc_brs g -> True) /\
  (forall a, lc_tm a -> tc_er a -> forall b b' x, tcP b b' -> ok_tm 0 0 b ->
      tcP (tsub_tm x b a) (tsub_tm x b' a)).
Proof.
  apply lc_mutind; intros; simpl in *; destr_all; subst; try tauto; try contradiction.
  - repeat split; eauto.
  - apply Par_Refl; constructor.
  - destruct (_ == _); auto. apply Par_Refl; constructor.
  - tc_get_ok. eapply Par_Abs with (L := {{x}}); intros y Hy.
    apply tc_bind_sub; auto; try fsetdec. eauto with tc.
  - apply Par_App; eauto.
  - apply Par_Refl; constructor.
  - apply Par_Refl; constructor.
  - tc_get_ok. eapply Par_Pi with (L := {{x}}); [eauto|]. intros y Hy.
    apply tc_bind_sub; auto; try fsetdec. eauto with tc.
  - tc_get_ok. pose proof (H H1 b b' x H2 H3) as Hc.
    destruct phi as [A1 B1 C1]. simpl in Hc, H1. destr_all.
    eapply Par_CPi with (L := {{x}}); try eassumption.
    intros c Hc2. apply tc_cbind_sub; auto. eauto with tc.
  - tc_get_ok. eapply Par_CAbs with (L := {{x}}); intros c Hc.
    apply tc_cbind_sub; auto. eauto with tc.
  - apply Par_CApp; eauto.
  - apply Par_Refl; constructor.
Qed.

Ltac tc_ih_c := match goal with IH : forall y, y `notin` _ -> tc_er _ -> forall b b' x, _ |- _ => eapply IH; [ fsetdec | eauto with tc | eauto | eauto ] end.

Lemma tc_fixdef_tsub : forall x b, tsub_tm x b (erase_tm FixDef) = erase_tm FixDef.
Proof. intros. apply (proj1 tsub_fresh). apply tc_fixdef_fv. Qed.

Lemma tc_par_subst : forall G D a a', Par G D a a' -> tc_er a ->
  forall b b' x, tcP b b' -> ok_tm 0 0 b -> tcP (tsub_tm x b a) (tsub_tm x b' a').
Proof.
  intros G D a a' H. induction H; intros Her b0 b0' x HP Hok; simpl in Her; destr_all; subst.
  - apply (proj2 (proj2 (proj2 tc_par_subst_refl_aux))); auto.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ ?].
    specialize (IHPar1 H1 _ _ x HP Hok). specialize (IHPar2 H2 _ _ x HP Hok). simpl in *.
    unfold open_tm_wrt_tm. rewrite (proj1 tsub_open_tm) by auto.
    eapply Par_Beta; eauto.
  - simpl. apply Par_App; eauto.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ ?].
    specialize (IHPar H0 _ _ x HP Hok). simpl in *.
    unfold open_tm_wrt_co. rewrite (proj1 tsub_open_co) by auto. simpl.
    eapply Par_CBeta; eauto.
  - simpl. apply Par_CApp; eauto.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ Hokb]. simpl.
    eapply Par_Abs with (L := L \u {{x}}); intros y Hy.
    apply tc_bind_sub; auto; try fsetdec.
    tc_ih_c.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ Hokb]. simpl.
    eapply Par_Pi with (L := L \u {{x}}); [eauto|]. intros y Hy.
    apply tc_bind_sub; auto; try fsetdec.
    tc_ih_c.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ Hokb]. simpl.
    eapply Par_CAbs with (L := L \u {{x}}); intros y Hy.
    apply tc_cbind_sub; auto.
    tc_ih_c.
  - pose proof (tc_Par_ok _ _ _ _ HP) as [_ Hokb]. simpl.
    eapply Par_CPi with (L := L \u {{x}}); eauto.
    intros y Hy.
    apply tc_cbind_sub; auto.
    tc_ih_c.
  - apply tc_toplevel_binds in H as (? & ? & ?). subst.
    rewrite tc_fixdef_tsub. change (tsub_tm x b0 (a_Fam Fix)) with (a_Fam Fix). eapply Par_Axiom. apply tc_toplevel_fix.
Qed.

(* ---- consequences of substitution ---- *)
Lemma tc_par_open : forall G D B B' L b b', tc_er B ->
  (forall x, x `notin` L -> Par G D (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  tcP b b' -> ok_tm 0 0 b -> tcP (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b').
Proof.
  intros G D B B' L b b' Her H HP Hok.
  pose proof (tc_Par_ok _ _ _ _ HP) as [_ Hok'].
  destruct (atom_fresh (L \u fv_tm_tm_tm B \u fv_tm_tm_tm B')) as [x Hx].
  rewrite (open_tm_tsub B x b) by (auto; fsetdec).
  rewrite (open_tm_tsub B' x b') by (auto; fsetdec).
  refine (tc_par_subst G D _ _ (H x _) _ b b' x HP Hok). { fsetdec. } auto with tc.
Qed.

Lemma tc_par_bind_all : forall G D B B' L, tc_er B ->
  (forall x, x `notin` L -> Par G D (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x))) ->
  forall y, tcP (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)).
Proof.
  intros. eapply tc_par_open; eauto. all: try (apply Par_Refl; constructor). all: simpl; auto.
Qed.

Lemma tc_par_cbody : forall G D a a' L, tc_er a ->
  (forall c, c `notin` L -> Par G D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c))) ->
  tc_er a' /\ tcP a a'.
Proof.
  intros G D a a' L Her H.
  destruct (atom_fresh L) as [c Hc]. specialize (H c Hc).
  assert (tc_er (open_tm_wrt_co a' (g_Var_f c))).
  { eapply tc_Par_er; eauto. apply tc_er_open_cvar; auto. }
  assert (tc_er a') by (eapply (proj1 tc_er_open_co_inv); eauto).
  split; auto.
  unfold open_tm_wrt_co in H. rewrite (proj1 tc_er_open_co_id) in H by auto.
  rewrite (proj1 tc_er_open_co_id) in H by auto.
  eapply Par_ctx_irrel; eauto.
Qed.

Lemma tc_par_cbody_rev : forall G D a a', tc_er a -> tc_er a' -> Par G D a a' ->
  forall c, Par G D (open_tm_wrt_co a (g_Var_f c)) (open_tm_wrt_co a' (g_Var_f c)).
Proof.
  intros. unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id) by auto.
  rewrite (proj1 tc_er_open_co_id) by auto. auto.
Qed.

(* ===== PartC2.v ===== *)

Definition tc_Pb (B B' : tm) : Prop :=
  forall y, tcP (open_tm_wrt_tm B (a_Var_f y)) (open_tm_wrt_tm B' (a_Var_f y)).

Lemma tc_Pb_refl : forall B, ok_tm 1 0 B -> tc_Pb B B.
Proof. intros B H y. apply tc_par_refl_ok. apply tc_ok_open_var; auto. Qed.

Lemma tc_Pb_er : forall B B', tc_Pb B B' -> tc_er B -> tc_er B'.
Proof.
  intros B B' H Her. pose proof (H (proj1_sig (atom_fresh empty))) as H1.
  eapply (proj1 tc_er_open_inv). eapply tc_Par_er; eauto. apply tc_er_open_var; auto.
Qed.

Lemma tc_Pb_ok : forall B B', tc_Pb B B' -> ok_tm 1 0 B -> ok_tm 1 0 B'.
Proof.
  intros B B' H Hok. pose proof (H (proj1_sig (atom_fresh empty))) as H1.
  apply tc_Par_ok in H1. destruct H1. eapply tc_ok_Pi_body; eauto.
Qed.

Lemma tc_Pb_trans_open : forall B B' b b', tc_Pb B B' -> tc_er B -> tcP b b' -> ok_tm 0 0 b ->
  tcP (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b').
Proof. intros. eapply (tc_par_open nil empty B B' empty b b'); auto. Qed.

(* closing *)
Lemma tc_close : forall B C x, x `notin` fv_tm_tm_tm B -> tc_er B -> tcP (open_tm_wrt_tm B (a_Var_f x)) C ->
  tc_Pb B (tcl_tm x 0 C) /\ open_tm_wrt_tm (tcl_tm x 0 C) (a_Var_f x) = C /\
  tc_er (tcl_tm x 0 C) /\ ok_tm 1 0 (tcl_tm x 0 C) /\ x `notin` fv_tm_tm_tm (tcl_tm x 0 C).
Proof.
  intros B C x Hx Her H.
  assert (HO : ok_tm 0 0 C) by (apply tc_Par_ok in H; tauto).
  assert (HE : tc_er C) by (eapply tc_Par_er; eauto; apply tc_er_open_var; auto).
  assert (Heq : open_tm_wrt_tm (tcl_tm x 0 C) (a_Var_f x) = C) by (apply (proj1 tc_tcl_open) with (m:=0); auto).
  repeat split; auto.
  - intros y.
    assert (Hy : ok_tm 0 0 (a_Var_f y)) by (simpl; auto).
    pose proof (tc_par_subst _ _ _ _ H (tc_er_open_var _ x Her) (a_Var_f y) (a_Var_f y) x (Par_Refl _ _ _ (lc_a_Var_f y)) Hy) as H1.
    rewrite <- (open_tm_tsub B x (a_Var_f y)) in H1 by auto.
    pose proof (open_tm_tsub (tcl_tm x 0 C) x (a_Var_f y) (proj1 tc_fv_tcl _ _ _) Hy) as E.
    rewrite Heq in E. rewrite <- E in H1. exact H1.
  - apply (proj1 tc_er_tcl); auto.
  - apply (proj1 tc_ok_tcl); auto.
  - apply (proj1 tc_fv_tcl).
Qed.

Lemma tc_inv_UAbs : forall r a c, tcP (a_UAbs r a) c -> ok_tm 0 0 (a_UAbs r a) -> tc_er a ->
  exists a', c = a_UAbs r a' /\ tc_Pb a a'.
Proof.
  intros r a c H Hok Her. inversion H; subst.
  - exists a. split; auto. apply tc_Pb_refl; auto.
  - exists a'. split; auto. intros y. eapply tc_par_bind_all; eauto.
Qed.

Lemma tc_inv_Pi : forall r A B c, tcP (a_Pi r A B) c -> ok_tm 0 0 (a_Pi r A B) -> tc_er A -> tc_er B ->
  exists A' B', c = a_Pi r A' B' /\ tcP A A' /\ tc_Pb B B'.
Proof.
  intros r A B c H Hok HA HB. inversion H; subst.
  - simpl in Hok. destr_all. exists A, B. repeat split; auto using tc_par_refl_ok. apply tc_Pb_refl; auto.
  - exists A', B'. repeat split; auto. intros y. eapply tc_par_bind_all; eauto.
Qed.

Lemma tc_inv_UCAbs : forall a c, tcP (a_UCAbs a) c -> ok_tm 0 0 (a_UCAbs a) -> tc_er a ->
  exists a', c = a_UCAbs a' /\ tcP a a' /\ tc_er a'.
Proof.
  intros a c H Hok Her. inversion H; subst.
  - exists a. repeat split; auto. apply tc_par_refl_ok. simpl in Hok. eapply (proj1 tc_er_okm); eauto.
  - edestruct (tc_par_cbody _ _ _ _ _ Her ltac:(eassumption)) as [? ?]. exists a'. repeat split; auto.
Qed.

Lemma tc_inv_CPi : forall A B A1 a c, tcP (a_CPi (Eq A B A1) a) c -> ok_tm 0 0 (a_CPi (Eq A B A1) a) ->
  tc_er (a_CPi (Eq A B A1) a) ->
  exists A' B' A1' a', c = a_CPi (Eq A' B' A1') a' /\ tcP A A' /\ tcP B B' /\ tcP A1 A1' /\ tcP a a'.
Proof.
  intros A B A1 a c H Hok Her. inversion H; subst.
  - simpl in Hok, Her. destr_all. exists A, B, A1, a. repeat split; auto using tc_par_refl_ok.
    apply tc_par_refl_ok. eapply (proj1 tc_er_okm); eauto.
  - simpl in Her. destr_all. edestruct (tc_par_cbody _ _ _ _ _ ltac:(eauto) ltac:(eassumption)) as [? ?].
    exists A', B', A1', a'. repeat split; auto.
Qed.

Lemma tc_inv_Star : forall c, tcP a_Star c -> c = a_Star.
Proof. intros c H. inversion H; subst; auto. Qed.

Lemma tc_inv_Pi_weak : forall r A B c, tcP (a_Pi r A B) c -> exists A' B', c = a_Pi r A' B'.
Proof. intros r A B c H. inversion H; subst; eauto. Qed.

Lemma tc_inv_CPi_weak : forall phi B c, tcP (a_CPi phi B) c -> exists phi' B', c = a_CPi phi' B'.
Proof. intros phi B c H. inversion H; subst; eauto. Qed.

Lemma tc_P : forall G D a b, Par G D a b -> tcP a b.
Proof. intros. eapply Par_ctx_irrel; eauto. Qed.

Lemma tc_inv_App : forall a rho b c, tcP (a_App a rho b) c ->
  (c = a_App a rho b /\ lc_tm (a_App a rho b)) \/
  (exists a' b', tcP a (a_UAbs rho a') /\ tcP b b' /\ c = open_tm_wrt_tm a' b') \/
  (exists a' b', tcP a a' /\ tcP b b' /\ c = a_App a' rho b').
Proof.
  intros. inversion H; subst.
  - left; auto.
  - right; left. eauto 10.
  - right; right. eauto 10.
Qed.

Lemma tc_inv_CApp : forall a c, tcP (a_CApp a g_Triv) c ->
  (c = a_CApp a g_Triv /\ lc_tm (a_CApp a g_Triv)) \/
  (exists a', tcP a (a_UCAbs a') /\ c = open_tm_wrt_co a' g_Triv) \/
  (exists a', tcP a a' /\ c = a_CApp a' g_Triv).
Proof.
  intros. inversion H; subst.
  - left; auto.
  - right; left. eauto 10.
  - right; right. eauto 10.
Qed.

Lemma tc_inv_Fam : forall F c, tcP (a_Fam F) c -> (c = a_Fam F) \/ (F = Fix /\ c = erase_tm FixDef).
Proof.
  intros. inversion H; subst.
  - left; auto.
  - right. match goal with Hb : binds _ _ toplevel |- _ => apply tc_toplevel_binds in Hb; destruct Hb as (? & ? & ?) end; auto.
Qed.

Lemma tc_uabs_join : forall r a' x d, tc_er a' -> ok_tm 1 0 a' -> tcP (a_UAbs r a') d -> tcP x d ->
  exists e, d = a_UAbs r e /\ tc_Pb a' e /\ tcP x (a_UAbs r e).
Proof.
  intros r a' x d Her Hok H1 H2.
  destruct (tc_inv_UAbs _ _ _ H1 Hok Her) as (e & -> & HP). eauto.
Qed.

Lemma tc_beta_join : forall r a' a'' b' b'' d1 d2,
  tc_er a' -> ok_tm 1 0 a' -> tc_er a'' -> ok_tm 1 0 a'' -> ok_tm 0 0 b' -> ok_tm 0 0 b'' ->
  tcP (a_UAbs r a') d1 -> tcP (a_UAbs r a'') d1 -> tcP b' d2 -> tcP b'' d2 ->
  exists d, tcP (open_tm_wrt_tm a' b') d /\ tcP (open_tm_wrt_tm a'' b'') d.
Proof.
  intros r a' a'' b' b'' d1 d2 E1 O1 E2 O2 Ob1 Ob2 H1 H2 H3 H4.
  destruct (tc_uabs_join _ _ _ _ E1 O1 H1 H2) as (e & -> & P1 & P2).
  destruct (tc_inv_UAbs _ _ _ P2 O2 E2) as (e' & Heq & P3). injection Heq as Heq'. subst e'.
  exists (open_tm_wrt_tm e d2). split; eapply tc_Pb_trans_open; eauto using tc_Pb_er.
Qed.

Lemma tc_CBeta_er : forall a e, tc_er e -> tcP a (a_UCAbs e) -> tcP (a_CApp a g_Triv) e.
Proof.
  intros a e He H. pose proof (Par_CBeta nil empty a e H) as H1.
  unfold open_tm_wrt_co in H1. rewrite (proj1 tc_er_open_co_id) in H1 by auto. exact H1.
Qed.

Ltac tc_okinfo H :=
  let a := fresh "Ok" in
  pose proof (tc_Par_ok _ _ _ _ H) as [?Ok ?Ok].

Lemma tc_open_ok_uabs : forall rho a, ok_tm 0 0 (a_UAbs rho a) -> ok_tm 1 0 a.
Proof. intros. simpl in H. auto. Qed.

Lemma tc_diamond : forall G D a b, Par G D a b -> tc_er a -> forall c, tcP a c ->
  exists d, tcP b d /\ tcP c d.
Proof.
  intros G D a b H.
  induction H as [G D a Hl
    | G D a rho b a' b' Ha IHa Hb IHb
    | G D a rho b a' b' Ha IHa Hb IHb
    | G D a a' Ha IHa
    | G D a a' Ha IHa
    | L G D rho a a' Hc IHc
    | L G D rho A B A' B' HA IHA Hc IHc
    | L G D a a' Hc IHc
    | L G D A B A1 a A' B' A1' a' HA IHA HB IHB Hc IHc HA1 IHA1
    | G D F a A Hbd].
  - (* Refl *)
    intros Her c Hc. exists c. split; auto.
    apply tc_par_refl_ok. exact (proj2 (tc_Par_ok _ _ _ _ Hc)).
  - (* Beta *)
    intros Her c Hc. simpl in Her. destruct Her as [Era Erb].
    pose proof (tc_P _ _ _ _ Ha) as Ha'. pose proof (tc_P _ _ _ _ Hb) as Hb'.
    destruct (tc_Par_ok _ _ _ _ Ha') as [Oka Oka']. destruct (tc_Par_ok _ _ _ _ Hb') as [Okb Okb'].
    pose proof (tc_Par_er _ _ _ _ Ha' Era) as Era'. simpl in Era', Oka'.
    destruct (tc_inv_App _ _ _ _ Hc) as [[-> _] | [(a1 & b1 & Ha1 & Hb1 & ->) | (a1 & b1 & Ha1 & Hb1 & ->)]].
    + exists (open_tm_wrt_tm a' b'). split.
      * apply tc_par_refl_ok. apply tc_ok_open; auto.
      * eapply Par_Beta; eassumption.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2). destruct (IHb Erb _ Hb1) as (d2 & Q1 & Q2).
      destruct (tc_Par_ok _ _ _ _ Ha1) as [_ Oka1]. destruct (tc_Par_ok _ _ _ _ Hb1) as [_ Okb1].
      pose proof (tc_Par_er _ _ _ _ Ha1 Era) as Era1. simpl in Era1, Oka1.
      destruct (tc_beta_join rho a' a1 b' b1 d1 d2) as (d & R1 & R2); auto.
      exists d. split; auto.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2). destruct (IHb Erb _ Hb1) as (d2 & Q1 & Q2).
      destruct (tc_uabs_join _ _ _ _ Era' Oka' P1 P2) as (e & -> & R1 & R2).
      exists (open_tm_wrt_tm e d2). split.
      * eapply tc_Pb_trans_open; eauto.
      * eapply Par_Beta; eassumption.
  - (* App *)
    intros Her c Hc. simpl in Her. destruct Her as [Era Erb].
    pose proof (tc_P _ _ _ _ Ha) as Ha'. pose proof (tc_P _ _ _ _ Hb) as Hb'.
    destruct (tc_Par_ok _ _ _ _ Ha') as [Oka Oka']. destruct (tc_Par_ok _ _ _ _ Hb') as [Okb Okb'].
    destruct (tc_inv_App _ _ _ _ Hc) as [[-> _] | [(a1 & b1 & Ha1 & Hb1 & ->) | (a1 & b1 & Ha1 & Hb1 & ->)]].
    + exists (a_App a' rho b'). split.
      * apply tc_par_refl_ok. simpl; auto.
      * apply Par_App; assumption.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2). destruct (IHb Erb _ Hb1) as (d2 & Q1 & Q2).
      destruct (tc_Par_ok _ _ _ _ Ha1) as [_ Oka1]. destruct (tc_Par_ok _ _ _ _ Hb1) as [_ Okb1].
      pose proof (tc_Par_er _ _ _ _ Ha1 Era) as Era1. simpl in Era1, Oka1.
      destruct (tc_inv_UAbs _ _ _ P2 Oka1 Era1) as (e & -> & R1).
      exists (open_tm_wrt_tm e d2). split.
      * eapply Par_Beta; eassumption.
      * eapply tc_Pb_trans_open; eauto using tc_Pb_er.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2). destruct (IHb Erb _ Hb1) as (d2 & Q1 & Q2).
      exists (a_App d1 rho d2). split; apply Par_App; assumption.
  - (* CBeta *)
    intros Her c Hc. simpl in Her. destruct Her as [Era _].
    pose proof (tc_P _ _ _ _ Ha) as Ha'.
    destruct (tc_Par_ok _ _ _ _ Ha') as [Oka Oka']. simpl in Oka'.
    pose proof (tc_Par_er _ _ _ _ Ha' Era) as Era'. simpl in Era'.
    destruct (tc_inv_CApp _ _ Hc) as [[-> _] | [(a1 & Ha1 & ->) | (a1 & Ha1 & ->)]].
    + exists (open_tm_wrt_co a' g_Triv). split.
      * apply tc_par_refl_ok. apply tc_ok_open_co; auto.
      * eapply Par_CBeta; eassumption.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2).
      destruct (tc_Par_ok _ _ _ _ Ha1) as [_ Oka1]. pose proof (tc_Par_er _ _ _ _ Ha1 Era) as Era1.
      destruct (tc_inv_UCAbs _ _ P1 Oka' Era') as (e & -> & R1 & R2).
      destruct (tc_inv_UCAbs _ _ P2 Oka1 Era1) as (e' & Heq & R3 & R4).
      injection Heq as Heq'. subst e'.
      exists e. unfold open_tm_wrt_co. simpl in Era1.
      rewrite (proj1 tc_er_open_co_id) by auto. rewrite (proj1 tc_er_open_co_id) by auto. auto.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2).
      destruct (tc_inv_UCAbs _ _ P1 Oka' Era') as (e & -> & R1 & R2).
      exists e. split.
      * unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id) by auto. auto.
      * apply tc_CBeta_er; assumption.
  - (* CApp *)
    intros Her c Hc. simpl in Her. destruct Her as [Era _].
    pose proof (tc_P _ _ _ _ Ha) as Ha'.
    destruct (tc_Par_ok _ _ _ _ Ha') as [Oka Oka'].
    destruct (tc_inv_CApp _ _ Hc) as [[-> _] | [(a1 & Ha1 & ->) | (a1 & Ha1 & ->)]].
    + exists (a_CApp a' g_Triv). split.
      * apply tc_par_refl_ok. simpl; auto.
      * apply Par_CApp; assumption.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2).
      destruct (tc_Par_ok _ _ _ _ Ha1) as [_ Oka1]. pose proof (tc_Par_er _ _ _ _ Ha1 Era) as Era1.
      destruct (tc_inv_UCAbs _ _ P2 Oka1 Era1) as (e & -> & R1 & R2).
      exists e. split.
      * apply tc_CBeta_er; assumption.
      * unfold open_tm_wrt_co. simpl in Era1. rewrite (proj1 tc_er_open_co_id) by auto. auto.
    + destruct (IHa Era _ Ha1) as (d1 & P1 & P2).
      exists (a_CApp d1 g_Triv). split; apply Par_CApp; assumption.
  - (* Abs *)
    intros Her c Hc2. simpl in Her.
    pose proof (tc_P _ _ _ _ (Par_Abs L G D rho a a' Hc)) as HAbs.
    destruct (tc_Par_ok _ _ _ _ HAbs) as [Oka Oka'].
    pose proof (tc_Par_er _ _ _ _ HAbs Her) as Era'. simpl in Era'.
    destruct (tc_inv_UAbs _ _ _ Hc2 Oka Her) as (a'' & -> & Pb2).
    pose proof (tc_Pb_er _ _ Pb2 Her) as Era''.
    destruct (atom_fresh (L \u fv_tm_tm_tm a \u fv_tm_tm_tm a' \u fv_tm_tm_tm a'')) as [x Hx].
    destruct (IHc x ltac:(fsetdec) (tc_er_open_var _ x Her) _ (Pb2 x)) as (dx & P1 & P2).
    destruct (tc_close a' dx x ltac:(fsetdec) Era' P1) as (Pb1' & _).
    destruct (tc_close a'' dx x ltac:(fsetdec) Era'' P2) as (Pb2' & _).
    exists (a_UAbs rho (tcl_tm x 0 dx)). split.
    + eapply Par_Abs with (L := empty). intros y _. apply Pb1'.
    + eapply Par_Abs with (L := empty). intros y _. apply Pb2'.
  - (* Pi *)
    intros Her c Hc2. simpl in Her. destruct Her as [EA EB].
    pose proof (tc_P _ _ _ _ (Par_Pi L G D rho A B A' B' HA Hc)) as HPi.
    destruct (tc_Par_ok _ _ _ _ HPi) as [Oka Oka'].
    pose proof (tc_Par_er _ _ _ _ HPi (conj EA EB)) as Era'. simpl in Era'. destruct Era' as [EA' EB'].
    destruct (tc_inv_Pi _ _ _ _ Hc2 Oka EA EB) as (A'' & B'' & -> & PA2 & Pb2).
    pose proof (tc_Pb_er _ _ Pb2 EB) as EB''.
    destruct (IHA EA _ PA2) as (dA & Q1 & Q2).
    destruct (atom_fresh (L \u fv_tm_tm_tm B \u fv_tm_tm_tm B' \u fv_tm_tm_tm B'')) as [x Hx].
    destruct (IHc x ltac:(fsetdec) (tc_er_open_var _ x EB) _ (Pb2 x)) as (dx & P1 & P2).
    destruct (tc_close B' dx x ltac:(fsetdec) EB' P1) as (Pb1' & _).
    destruct (tc_close B'' dx x ltac:(fsetdec) EB'' P2) as (Pb2' & _).
    exists (a_Pi rho dA (tcl_tm x 0 dx)). split.
    + eapply Par_Pi with (L := empty); [exact Q1 |]. intros y _. apply Pb1'.
    + eapply Par_Pi with (L := empty); [exact Q2 |]. intros y _. apply Pb2'.
  - (* CAbs *)
    intros Her c Hc2. simpl in Her.
    pose proof (tc_P _ _ _ _ (Par_CAbs L G D a a' Hc)) as HAbs.
    destruct (tc_Par_ok _ _ _ _ HAbs) as [Oka Oka'].
    destruct (tc_inv_UCAbs _ _ Hc2 Oka Her) as (a'' & -> & Pa2 & Era'').
    destruct (tc_par_cbody _ _ _ _ _ Her Hc) as [Era' Pa'].
    destruct (atom_fresh L) as [x Hx].
    assert (Ha2 : tcP (open_tm_wrt_co a (g_Var_f x)) a'').
    { unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id) by auto. auto. }
    destruct (IHc x Hx (tc_er_open_cvar _ x Her) _ Ha2) as (d & P1 & P2).
    unfold open_tm_wrt_co in P1. rewrite (proj1 tc_er_open_co_id) in P1 by auto.
    pose proof (tc_Par_er _ _ _ _ P1 Era') as Ed.
    exists (a_UCAbs d). split.
    + eapply Par_CAbs with (L := empty). intros. apply tc_par_cbody_rev; auto.
    + eapply Par_CAbs with (L := empty). intros. apply tc_par_cbody_rev; auto.
  - (* CPi *)
    intros Her c Hc2. simpl in Her. destruct Her as [Eph Ea]. simpl in Eph. destruct Eph as (EA & EB & EA1).
    pose proof (tc_P _ _ _ _ (Par_CPi L G D A B A1 a A' B' A1' a' HA HB Hc HA1)) as HCPi.
    destruct (tc_Par_ok _ _ _ _ HCPi) as [Oka Oka'].
    destruct (tc_inv_CPi _ _ _ _ _ Hc2 Oka ltac:(simpl; auto)) as (A'' & B'' & A1'' & a'' & -> & PA2 & PB2 & PA12 & Pa2).
    destruct (tc_par_cbody _ _ _ _ _ Ea Hc) as [Era' Pa'].
    destruct (IHA EA _ PA2) as (dA & Q1 & Q2).
    destruct (IHB EB _ PB2) as (dB & R1 & R2).
    destruct (IHA1 EA1 _ PA12) as (dA1 & S1 & S2).
    destruct (atom_fresh L) as [x Hx].
    assert (Ha2 : tcP (open_tm_wrt_co a (g_Var_f x)) a'').
    { unfold open_tm_wrt_co. rewrite (proj1 tc_er_open_co_id) by auto. auto. }
    destruct (IHc x Hx (tc_er_open_cvar _ x Ea) _ Ha2) as (d & P1 & P2).
    unfold open_tm_wrt_co in P1. rewrite (proj1 tc_er_open_co_id) in P1 by auto.
    pose proof (tc_Par_er _ _ _ _ P1 Era') as Ed.
    pose proof (tc_Par_er _ _ _ _ Pa2 Ea) as Era''.
    exists (a_CPi (Eq dA dB dA1) d). split.
    + eapply Par_CPi with (L := empty); try eassumption. intros. apply tc_par_cbody_rev; auto.
    + eapply Par_CPi with (L := empty); try eassumption. intros. apply tc_par_cbody_rev; auto.
  - (* Axiom *)
    intros Her c Hc. pose proof (tc_P _ _ _ _ (Par_Axiom G D F a A Hbd)) as HAx.
    destruct (tc_Par_ok _ _ _ _ HAx) as [_ Oka].
    exists a. split; [apply tc_par_refl_ok; auto |].
    destruct (tc_inv_Fam _ _ Hc) as [-> | [-> ->]]; auto.
    apply tc_toplevel_binds in Hbd as (_ & -> & _). apply tc_par_refl_ok; auto.
Qed.

(* ===== PartC3.v ===== *)

Definition tc_ee (a:tm) : Prop := tc_er a /\ ok_tm 0 0 a.

Lemma tc_ee_Par : forall a b, tcP a b -> tc_ee a -> tc_ee b.
Proof.
  intros a b H [E O]. split; [eapply tc_Par_er; eauto | exact (proj2 (tc_Par_ok _ _ _ _ H))].
Qed.

Lemma tc_ParS_trans : forall a b c, ParS a b -> ParS b c -> ParS a c.
Proof. intros a b c H. induction H; intros; auto. econstructor; eauto. Qed.

Lemma tc_ParS_one : forall a b, tcP a b -> ParS a b.
Proof. intros. econstructor; eauto. constructor. Qed.

Lemma tc_ParS_ee : forall a b, ParS a b -> tc_ee a -> tc_ee b.
Proof. intros a b H. induction H; intros; auto. apply IHParS. eapply tc_ee_Par; eauto. Qed.

Lemma tc_ParS_ok : forall a b, ParS a b -> ok_tm 0 0 a -> ok_tm 0 0 b.
Proof. intros a b H. induction H; intros; auto. apply IHParS. exact (proj2 (tc_Par_ok _ _ _ _ H)). Qed.

Lemma tc_ParS_er : forall a b, ParS a b -> tc_er a -> tc_er b.
Proof. intros a b H. induction H; intros; auto. apply IHParS. eapply tc_Par_er; eauto. Qed.

Lemma tc_ParS_lift : forall (f : tm -> tm) (Q : tm -> Prop),
  (forall a b, tcP a b -> Q a -> tcP (f a) (f b)) -> (forall a b, tcP a b -> Q a -> Q b) ->
  forall a b, ParS a b -> Q a -> ParS (f a) (f b).
Proof.
  intros f Q H1 H2 a b H. induction H; intros HQ.
  - constructor.
  - econstructor; [apply H1; eauto|]. apply IHParS; eauto.
Qed.

(* confluence *)
Lemma tc_strip : forall a b c, tcP a b -> ParS a c -> tc_er a ->
  exists d, ParS b d /\ ParS c d.
Proof.
  intros a b c H1 H2. revert b H1. induction H2 as [a | a a1 c Ha Hs IH]; intros b H1 Her.
  - exists b. split; [constructor | apply tc_ParS_one; auto].
  - destruct (tc_diamond _ _ _ _ H1 Her _ Ha) as (d1 & P1 & P2).
    destruct (IH d1 P2 (tc_Par_er _ _ _ _ Ha Her)) as (d & Q1 & Q2).
    exists d. split; auto. econstructor; eauto.
Qed.

Lemma tc_confl : forall a b c, ParS a b -> ParS a c -> tc_er a ->
  exists d, ParS b d /\ ParS c d.
Proof.
  intros a b c H. revert c. induction H as [a | a a1 b Ha Hs IH]; intros c H2 Her.
  - exists c. split; [auto | constructor].
  - destruct (tc_strip _ _ _ Ha H2 Her) as (d1 & P1 & P2).
    destruct (IH d1 P1 (tc_Par_er _ _ _ _ Ha Her)) as (d & Q1 & Q2).
    exists d. split; auto. eapply tc_ParS_trans; eauto.
Qed.

Lemma tc_conv_refl : forall a, conv a a.
Proof. intros. exists a. split; constructor. Qed.

Lemma conv_sym : forall a b, conv a b -> conv b a.
Proof. intros a b [c [H1 H2]]. exists c; auto. Qed.

Lemma tc_conv_trans : forall a b c, conv a b -> conv b c -> tc_er b -> conv a c.
Proof.
  intros a b c [x [H1 H2]] [y [H3 H4]] Her.
  destruct (tc_confl _ _ _ H2 H3 Her) as (z & P1 & P2).
  exists z. split; eapply tc_ParS_trans; eauto.
Qed.

Lemma tc_conv_ParS : forall a b, ParS a b -> conv a b.
Proof. intros. exists b. split; [auto | constructor]. Qed.

(* ---- Pb closure ---- *)
Inductive tc_PbS : tm -> tm -> Prop :=
  | tc_PbS_refl : forall B, tc_PbS B B
  | tc_PbS_step : forall B B1 B2, tc_Pb B B1 -> tc_PbS B1 B2 -> tc_PbS B B2.

Lemma tc_PbS_er : forall B B', tc_PbS B B' -> tc_er B -> tc_er B'.
Proof. intros B B' H. induction H; intros; auto. apply IHtc_PbS. eapply tc_Pb_er; eauto. Qed.
Lemma tc_PbS_ok : forall B B', tc_PbS B B' -> ok_tm 1 0 B -> ok_tm 1 0 B'.
Proof. intros B B' H. induction H; intros; auto. apply IHtc_PbS. eapply tc_Pb_ok; eauto. Qed.
Lemma tc_PbS_trans : forall B B' B'', tc_PbS B B' -> tc_PbS B' B'' -> tc_PbS B B''.
Proof. intros B B' B'' H. induction H; intros; auto. econstructor; eauto. Qed.

Lemma tc_PbS_one : forall B B', tc_Pb B B' -> tc_PbS B B'.
Proof. intros. econstructor; eauto. constructor. Qed.

Lemma tc_ParS_UAbs : forall r B B', tc_PbS B B' -> ParS (a_UAbs r B) (a_UAbs r B').
Proof.
  intros r B B' H. induction H.
  - constructor.
  - econstructor; [|apply IHtc_PbS]. eapply Par_Abs with (L := empty). intros y _. apply H.
Qed.

Lemma tc_ParS_open_r : forall B b b', ParS b b' -> tc_er B -> ok_tm 1 0 B -> ok_tm 0 0 b ->
  ParS (open_tm_wrt_tm B b) (open_tm_wrt_tm B b').
Proof.
  intros B b b' H Her HB Hb.
  eapply (tc_ParS_lift (fun x => open_tm_wrt_tm B x) (fun x => ok_tm 0 0 x)); eauto.
  - intros a b0 H0 Hq. simpl. apply tc_Pb_trans_open; auto. apply tc_Pb_refl; auto.
  - intros a b0 H0 Hq. exact (proj2 (tc_Par_ok _ _ _ _ H0)).
Qed.

Lemma tc_PbS_open_l : forall B B' b, tc_PbS B B' -> tc_er B -> ok_tm 1 0 B -> ok_tm 0 0 b ->
  ParS (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b).
Proof.
  intros B B' b H. induction H; intros Her HB Hb.
  - constructor.
  - econstructor.
    + apply tc_Pb_trans_open; eauto. apply tc_par_refl_ok; auto.
    + apply IHtc_PbS; eauto using tc_Pb_er, tc_Pb_ok.
Qed.

Lemma tc_PbS_open : forall B B' b b', tc_PbS B B' -> ParS b b' -> tc_er B -> ok_tm 1 0 B -> ok_tm 0 0 b ->
  ParS (open_tm_wrt_tm B b) (open_tm_wrt_tm B' b').
Proof.
  intros. eapply tc_ParS_trans.
  - eapply tc_PbS_open_l; eauto.
  - eapply tc_ParS_open_r; eauto using tc_PbS_er, tc_PbS_ok, tc_ParS_ok.
Qed.

(* closing along ParS *)
Lemma tc_PbS_close : forall B C x, x `notin` fv_tm_tm_tm B -> tc_er B -> ok_tm 0 0 (open_tm_wrt_tm B (a_Var_f x)) ->
  ParS (open_tm_wrt_tm B (a_Var_f x)) C ->
  exists D, C = open_tm_wrt_tm D (a_Var_f x) /\ tc_PbS B D /\ tc_er D /\ ok_tm 1 0 D /\ x `notin` fv_tm_tm_tm D.
Proof.
  intros B C x Hx Her Hok H. remember (open_tm_wrt_tm B (a_Var_f x)) as B0 eqn:HB0.
  revert B Hx Her Hok HB0. induction H as [B0 | B0 b C Hs Hr IH]; intros B Hx Her Hok HB0; subst.
  - exists B. repeat split; auto using tc_PbS_refl. eapply tc_ok_Pi_body; eauto.
  - destruct (tc_close B b x Hx Her Hs) as (Pb & Heq & E & O & F).
    pose proof (proj2 (tc_Par_ok _ _ _ _ Hs)) as Okb.
    destruct (IH (tcl_tm x 0 b) F E Okb (eq_sym Heq)) as (D & HD & P1 & P2 & P3 & P4).
    exists D. repeat split; auto. eapply tc_PbS_step; eauto.
Qed.

Lemma tc_ee_ok1 : forall B x, tc_ee (open_tm_wrt_tm B (a_Var_f x)) -> ok_tm 1 0 B.
Proof. intros B x [_ H]. eapply tc_ok_Pi_body; eauto. Qed.

Lemma tc_conv_body : forall B1 B2 x, x `notin` fv_tm_tm_tm B1 -> x `notin` fv_tm_tm_tm B2 ->
  tc_er B1 -> tc_er B2 -> ok_tm 1 0 B1 -> ok_tm 1 0 B2 ->
  conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) ->
  exists D, tc_PbS B1 D /\ tc_PbS B2 D /\ tc_er D /\ ok_tm 1 0 D.
Proof.
  intros B1 B2 x F1 F2 E1 E2 O1 O2 [C [H1 H2]].
  destruct (tc_PbS_close B1 C x F1 E1 (tc_ok_open_var _ x O1) H1) as (D1 & HC1 & P1 & Q1 & R1 & S1).
  destruct (tc_PbS_close B2 C x F2 E2 (tc_ok_open_var _ x O2) H2) as (D2 & HC2 & P2 & Q2 & R2 & S2).
  assert (D1 = D2) as ->.
  { eapply (proj1 open_tm_inj) with (k := 0) (x := x); auto. unfold open_tm_wrt_tm in *. congruence. }
  eauto.
Qed.

Lemma tc_ParS_App_l : forall a a' rho e, ParS a a' -> ok_tm 0 0 e -> ParS (a_App a rho e) (a_App a' rho e).
Proof.
  intros a a' rho e H He.
  eapply (tc_ParS_lift (fun x => a_App x rho e) (fun _ => True)); eauto.
  intros. apply Par_App; auto. apply tc_par_refl_ok; auto.
Qed.
Lemma tc_ParS_App_r : forall a e e' rho, ParS e e' -> ok_tm 0 0 a -> ParS (a_App a rho e) (a_App a rho e').
Proof.
  intros a e e' rho H He.
  eapply (tc_ParS_lift (fun x => a_App a rho x) (fun _ => True)); eauto.
  intros. apply Par_App; auto. apply tc_par_refl_ok; auto.
Qed.

Lemma tc_conv_App : forall a a' e e' rho, tc_ee a -> tc_ee a' -> tc_ee e -> tc_ee e' ->
  conv a a' -> conv e e' -> conv (a_App a rho e) (a_App a' rho e').
Proof.
  intros a a' e e' rho [Ea Oa] [Ea' Oa'] [Ee Oe] [Ee' Oe'] [x [H1 H2]] [y [H3 H4]].
  exists (a_App x rho y). split.
  - eapply tc_ParS_trans; [apply tc_ParS_App_l; eauto | apply tc_ParS_App_r; eauto using tc_ParS_ok].
  - eapply tc_ParS_trans; [apply tc_ParS_App_l; eauto | apply tc_ParS_App_r; eauto using tc_ParS_ok].
Qed.

Lemma tc_conv_CApp : forall a a', conv a a' -> conv (a_CApp a g_Triv) (a_CApp a' g_Triv).
Proof.
  intros a a' [x [H1 H2]]. exists (a_CApp x g_Triv). split;
  eapply (tc_ParS_lift (fun x => a_CApp x g_Triv) (fun _ => True)); eauto;
  intros; apply Par_CApp; auto.
Qed.

Lemma tc_conv_UAbs : forall r B1 B2 x, x `notin` fv_tm_tm_tm B1 -> x `notin` fv_tm_tm_tm B2 ->
  tc_er B1 -> tc_er B2 -> ok_tm 1 0 B1 -> ok_tm 1 0 B2 ->
  conv (open_tm_wrt_tm B1 (a_Var_f x)) (open_tm_wrt_tm B2 (a_Var_f x)) ->
  conv (a_UAbs r B1) (a_UAbs r B2).
Proof.
  intros r B1 B2 x F1 F2 E1 E2 O1 O2 H.
  destruct (tc_conv_body _ _ _ F1 F2 E1 E2 O1 O2 H) as (D & P1 & P2 & _).
  exists (a_UAbs r D). split; apply tc_ParS_UAbs; auto.
Qed.

Lemma tc_ParS_Pi_l : forall r A A' B, ParS A A' -> ok_tm 1 0 B -> ParS (a_Pi r A B) (a_Pi r A' B).
Proof.
  intros r A A' B H HB.
  eapply (tc_ParS_lift (fun x => a_Pi r x B) (fun _ => True)); eauto.
  intros. eapply Par_Pi with (L := empty); [auto|]. intros y _. apply tc_Pb_refl; auto.
Qed.
Lemma tc_ParS_Pi_r : forall r A B B', tc_PbS B B' -> ok_tm 0 0 A -> ParS (a_Pi r A B) (a_Pi r A B').
Proof.
  intros r A B B' H HA. induction H.
  - constructor.
  - econstructor; [|apply IHtc_PbS].
    eapply Par_Pi with (L := empty); [apply tc_par_refl_ok; auto|]. intros y _. apply H.
Qed.

Lemma tc_conv_Pi : forall r A A' B B' x, tc_ee A -> tc_ee A' -> conv A A' ->
  x `notin` fv_tm_tm_tm B -> x `notin` fv_tm_tm_tm B' ->
  tc_er B -> tc_er B' -> ok_tm 1 0 B -> ok_tm 1 0 B' ->
  conv (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B' (a_Var_f x)) ->
  conv (a_Pi r A B) (a_Pi r A' B').
Proof.
  intros r A A' B B' x [EA OA] [EA' OA'] [e [H1 H2]] F1 F2 E1 E2 O1 O2 H.
  destruct (tc_conv_body _ _ _ F1 F2 E1 E2 O1 O2 H) as (D & P1 & P2 & _).
  exists (a_Pi r e D). split.
  - eapply tc_ParS_trans; [apply tc_ParS_Pi_l; eauto | apply tc_ParS_Pi_r; eauto using tc_ParS_ok].
  - eapply tc_ParS_trans; [apply tc_ParS_Pi_l; eauto | apply tc_ParS_Pi_r; eauto using tc_ParS_ok].
Qed.

Lemma tc_ParS_UCAbs : forall a a', ParS a a' -> tc_er a -> ParS (a_UCAbs a) (a_UCAbs a').
Proof.
  intros a a' H Her.
  eapply (tc_ParS_lift (fun x => a_UCAbs x) (fun x => tc_er x)); eauto.
  - intros. eapply Par_CAbs with (L := empty). intros. apply tc_par_cbody_rev; auto. eapply tc_Par_er; eauto.
  - intros. eapply tc_Par_er; eauto.
Qed.

Lemma tc_conv_UCAbs : forall a a', tc_er a -> tc_er a' -> conv a a' -> conv (a_UCAbs a) (a_UCAbs a').
Proof.
  intros a a' Ea Ea' [x [H1 H2]]. exists (a_UCAbs x). split; apply tc_ParS_UCAbs; auto.
Qed.

Lemma tc_ParS_CPi : forall A A' B B' A1 A1' a a',
  ParS A A' -> ParS B B' -> ParS A1 A1' -> ParS a a' -> tc_ee A -> tc_ee B -> tc_ee A1 -> tc_ee a ->
  ParS (a_CPi (Eq A B A1) a) (a_CPi (Eq A' B' A1') a').
Proof.
  intros A A' B B' A1 A1' a a' HA HB HA1 Ha [EA OA] [EB OB] [EA1 OA1] [Ea Oa].
  pose proof (tc_ParS_ok _ _ HA OA) as OA'. pose proof (tc_ParS_ok _ _ HB OB) as OB'.
  pose proof (tc_ParS_ok _ _ HA1 OA1) as OA1'. pose proof (tc_ParS_er _ _ Ha Ea) as Ea'.
  pose proof (tc_ParS_ok _ _ Ha Oa) as Oa'.
  eapply tc_ParS_trans.
  { eapply (tc_ParS_lift (fun x => a_CPi (Eq x B A1) a) (fun _ => True)); eauto.
    intros. eapply Par_CPi with (L := empty); try (apply tc_par_refl_ok; auto); auto.
    intros. apply tc_par_cbody_rev; auto. apply tc_par_refl_ok; auto. }
  eapply tc_ParS_trans.
  { eapply (tc_ParS_lift (fun x => a_CPi (Eq A' x A1) a) (fun _ => True)); eauto.
    intros. eapply Par_CPi with (L := empty); try (apply tc_par_refl_ok; auto); auto.
    intros. apply tc_par_cbody_rev; auto. apply tc_par_refl_ok; auto. }
  eapply tc_ParS_trans.
  { eapply (tc_ParS_lift (fun x => a_CPi (Eq A' B' x) a) (fun _ => True)); eauto.
    intros. eapply Par_CPi with (L := empty); try (apply tc_par_refl_ok; auto); auto.
    intros. apply tc_par_cbody_rev; auto. apply tc_par_refl_ok; auto. }
  { eapply (tc_ParS_lift (fun x => a_CPi (Eq A' B' A1') x) (fun x => tc_er x)); eauto.
    - intros. eapply Par_CPi with (L := empty); try (apply tc_par_refl_ok; auto); auto.
      intros. apply tc_par_cbody_rev; auto. eapply tc_Par_er; eauto.
    - intros. eapply tc_Par_er; eauto. }
Qed.

Lemma tc_conv_CPi : forall A A' B B' A1 A1' a a',
  tc_ee A -> tc_ee A' -> tc_ee B -> tc_ee B' -> tc_ee A1 -> tc_ee A1' -> tc_ee a -> tc_ee a' ->
  conv A A' -> conv B B' -> conv A1 A1' -> conv a a' ->
  conv (a_CPi (Eq A B A1) a) (a_CPi (Eq A' B' A1') a').
Proof.
  intros A A' B B' A1 A1' a a' EA EA' EB EB' EA1 EA1' Ea Ea' [x [H1 H2]] [y [H3 H4]] [z [H5 H6]] [w [H7 H8]].
  exists (a_CPi (Eq x y z) w). split; apply tc_ParS_CPi; auto.
Qed.

(* ---- inversion of ParS ---- *)
Lemma tc_ParS_inv_Pi : forall r A B c, ParS (a_Pi r A B) c -> ok_tm 0 0 (a_Pi r A B) -> tc_er A -> tc_er B ->
  exists A' B', c = a_Pi r A' B' /\ ParS A A' /\ tc_PbS B B'.
Proof.
  intros r A B c H. remember (a_Pi r A B) as P eqn:HP. revert r A B HP.
  induction H as [P | P b c Hs Hr IH]; intros r A B HP Hok EA EB; subst.
  - exists A, B. repeat split; constructor.
  - destruct (tc_inv_Pi _ _ _ _ Hs Hok EA EB) as (A1 & B1 & -> & P1 & P2).
    pose proof (tc_Par_ok _ _ _ _ Hs) as [_ Ok1]. pose proof (tc_Par_er _ _ _ _ Hs (conj EA EB)) as E1. simpl in E1.
    destruct E1 as [E1 E2].
    destruct (IH r A1 B1 eq_refl Ok1 E1 E2) as (A2 & B2 & -> & Q1 & Q2).
    exists A2, B2. repeat split; auto.
    + econstructor; eauto.
    + eapply tc_PbS_step; eauto.
Qed.

Lemma tc_ParS_inv_CPi : forall A B A1 a c, ParS (a_CPi (Eq A B A1) a) c -> ok_tm 0 0 (a_CPi (Eq A B A1) a) ->
  tc_er (a_CPi (Eq A B A1) a) ->
  exists A' B' A1' a', c = a_CPi (Eq A' B' A1') a' /\ ParS A A' /\ ParS B B' /\ ParS A1 A1' /\ ParS a a'.
Proof.
  intros A B A1 a c H. remember (a_CPi (Eq A B A1) a) as P eqn:HP. revert A B A1 a HP.
  induction H as [P | P b c Hs Hr IH]; intros A B A1 a HP Hok Her; subst.
  - exists A, B, A1, a. repeat split; constructor.
  - destruct (tc_inv_CPi _ _ _ _ _ Hs Hok Her) as (A' & B' & A1' & a' & -> & P1 & P2 & P3 & P4).
    pose proof (tc_Par_ok _ _ _ _ Hs) as [_ Ok1]. pose proof (tc_Par_er _ _ _ _ Hs Her) as E1.
    destruct (IH A' B' A1' a' eq_refl Ok1 E1) as (A2 & B2 & A12 & a2 & -> & Q1 & Q2 & Q3 & Q4).
    exists A2, B2, A12, a2. repeat split; auto; econstructor; eauto.
Qed.

Lemma tc_ParS_Star : forall c, ParS a_Star c -> c = a_Star.
Proof.
  intros c H. remember a_Star as P eqn:HP. induction H; subst; auto.
  apply tc_inv_Star in H. subst. auto.
Qed.

Lemma tc_ParS_Pi_weak : forall r A B c, ParS (a_Pi r A B) c -> exists A' B', c = a_Pi r A' B'.
Proof.
  intros r A B c H. remember (a_Pi r A B) as P eqn:HP. revert A B HP.
  induction H as [P | P b c Hs Hr IH]; intros A B HP; subst.
  - eauto.
  - destruct (tc_inv_Pi_weak _ _ _ _ Hs) as (A1 & B1 & ->). eauto.
Qed.

Lemma tc_ParS_CPi_weak : forall phi B c, ParS (a_CPi phi B) c -> exists phi' B', c = a_CPi phi' B'.
Proof.
  intros phi B c H. remember (a_CPi phi B) as P eqn:HP. revert phi B HP.
  induction H as [P | P b c Hs Hr IH]; intros phi B HP; subst.
  - eauto.
  - destruct (tc_inv_CPi_weak _ _ _ Hs) as (A1 & B1 & ->). eauto.
Qed.

Lemma conv_star_pi : forall r A B, conv a_Star (a_Pi r A B) -> False.
Proof.
  intros r A B [c [H1 H2]]. apply tc_ParS_Star in H1. subst.
  destruct (tc_ParS_Pi_weak _ _ _ _ H2) as (? & ? & ?). discriminate.
Qed.

Lemma conv_star_cpi : forall phi B, conv a_Star (a_CPi phi B) -> False.
Proof.
  intros phi B [c [H1 H2]]. apply tc_ParS_Star in H1. subst.
  destruct (tc_ParS_CPi_weak _ _ _ H2) as (? & ? & ?). discriminate.
Qed.

Lemma conv_pi_cpi : forall r A B phi C, conv (a_Pi r A B) (a_CPi phi C) -> False.
Proof.
  intros r A B phi C [c [H1 H2]].
  destruct (tc_ParS_Pi_weak _ _ _ _ H1) as (? & ? & ?). subst.
  destruct (tc_ParS_CPi_weak _ _ _ H2) as (? & ? & ?). discriminate.
Qed.

Lemma conv_pi_pi : forall r A B r' A' B', conv (a_Pi r A B) (a_Pi r' A' B') -> r = r'.
Proof.
  intros r A B r' A' B' [c [H1 H2]].
  destruct (tc_ParS_Pi_weak _ _ _ _ H1) as (? & ? & ?). subst.
  destruct (tc_ParS_Pi_weak _ _ _ _ H2) as (? & ? & ?). congruence.
Qed.

(* ===== PartC.v ===== *)

(* ---- Beta is contained in Par ---- *)
Lemma tc_lc_cof : forall a L, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  forall y, lc_tm (open_tm_wrt_tm a (a_Var_f y)).
Proof.
  intros a L H y. destruct (atom_fresh L) as [x Hx].
  pose proof (H x Hx) as H1. apply (proj2 (proj2 (proj2 lc_ok))) in H1.
  apply tc_lc_of_ok. apply tc_ok_open_var. eapply tc_ok_Pi_body; eauto.
Qed.

Lemma tc_lc_cof_ex : forall a L, (forall x, x `notin` L -> lc_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  lc_tm (a_UAbs Irrel a).
Proof. intros. constructor. eapply tc_lc_cof; eauto. Qed.

Lemma tc_value_lc :
  (forall v, Value v -> lc_tm v) /\ (forall v, CoercedValue v -> lc_tm v).
Proof.
  apply Value_mutind; intros; auto using lc_a_Star.
  - eapply tc_lc_cof_ex; eauto.
  - constructor; auto. eapply tc_lc_cof; eauto.
  - constructor; auto.
Qed.

Lemma tc_Beta_Par : forall a b, Beta a b -> tcP a b.
Proof.
  intros a b H. destruct H.
  - apply Par_Beta with (a' := v); apply Par_Refl; auto. apply (proj1 tc_value_lc); auto.
  - apply Par_CBeta; apply Par_Refl; auto.
  - eapply Par_Axiom; eauto.
Qed.

Lemma tc_conv_Beta : forall a b, Beta a b -> conv a b.
Proof. intros. apply tc_conv_ParS. apply tc_ParS_one. apply tc_Beta_Par; auto. Qed.

(* ---- helpers on erasure ---- *)
Lemma tc_ee_erase : forall t, ok_tm 0 0 t -> tc_ee (erase_tm t).
Proof.
  intros t H. split; [apply (proj1 tc_er_erase) | apply (proj1 ok_erase t 0 0 H)].
Qed.

Lemma tc_erase_open : forall B a, erase_tm (open_tm_wrt_tm B a) = open_tm_wrt_tm (erase_tm B) (erase_tm a).
Proof. intros. unfold open_tm_wrt_tm. apply (proj1 erase_open_tm). Qed.

Lemma tc_erase_open_co : forall B g, erase_tm (open_tm_wrt_co B g) = erase_tm B.
Proof. intros. unfold open_tm_wrt_co. apply (proj1 erase_open_co). Qed.

Lemma tc_erase_B3 : forall L B3 B2 g1,
  (forall x, x `notin` L -> open_tm_wrt_tm B3 (a_Var_f x) = open_tm_wrt_tm B2 (a_Conv (a_Var_f x) (g_Sym g1))) ->
  erase_tm B3 = erase_tm B2.
Proof.
  intros L B3 B2 g1 H.
  destruct (atom_fresh (L \u fv_tm_tm_tm B3 \u fv_tm_tm_tm B2)) as [x Hx].
  pose proof (H x ltac:(fsetdec)) as E.
  apply (f_equal erase_tm) in E. rewrite !tc_erase_open in E. simpl in E.
  pose proof (proj1 fv_erase B3). pose proof (proj1 fv_erase B2).
  eapply (proj1 open_tm_inj) with (k := 0) (x := x); [ | | exact E]; unfold open_tm_wrt_tm in *; fsetdec.
Qed.

Lemma tc_erase_C3 : forall L B3 B2 g1,
  (forall c, c `notin` L -> open_tm_wrt_co B3 (g_Var_f c) = open_tm_wrt_co B2 (g_Cast (g_Var_f c) (g_Sym g1))) ->
  erase_tm B3 = erase_tm B2.
Proof.
  intros L B3 B2 g1 H.
  destruct (atom_fresh L) as [x Hx].
  pose proof (H x Hx) as E.
  apply (f_equal erase_tm) in E. rewrite !tc_erase_open_co in E. auto.
Qed.

(* ---- GoodC extension ---- *)
Lemma tc_goodc_tm : forall G D x A, GoodC (erase_context G) D -> GoodC (erase_context (x ~ Tm A ++ G)) D.
Proof.
  intros G D x A H c1 A0 B0 T0 Hb Hin. unfold erase_context in Hb. simpl in Hb.
  apply binds_cons_iff in Hb. destruct Hb as [[_ Hb] | Hb]; [discriminate | destruct (H c1 A0 B0 T0 Hb Hin) as (C & P1 & P2); exists C; split; eapply Par_ctx_irrel; eauto].
Qed.

Lemma tc_goodc_co : forall G D c phi, c `notin` D -> GoodC (erase_context G) D ->
  GoodC (erase_context (c ~ Co phi ++ G)) D.
Proof.
  intros G D c phi Hc H c1 A0 B0 T0 Hb Hin. unfold erase_context in Hb. simpl in Hb.
  apply binds_cons_iff in Hb. destruct Hb as [[? _] | Hb]; [subst; exfalso; auto | destruct (H c1 A0 B0 T0 Hb Hin) as (C & P1 & P2); exists C; split; eapply Par_ctx_irrel; eauto].
Qed.

(* ---- inversion for conv ---- *)
Lemma tc_conv_Pi_inv : forall r A B A' B', tc_ee (a_Pi r A B) -> tc_ee (a_Pi r A' B') -> conv (a_Pi r A B) (a_Pi r A' B') ->
  exists A0 B0, ParS A A0 /\ ParS A' A0 /\ tc_PbS B B0 /\ tc_PbS B' B0.
Proof.
  intros r A B A' B' [E1 O1] [E2 O2] [c [H1 H2]]. simpl in E1, E2. destruct E1, E2.
  destruct (tc_ParS_inv_Pi _ _ _ _ H1 O1 ltac:(auto) ltac:(auto)) as (A1 & B1 & -> & P1 & P2).
  destruct (tc_ParS_inv_Pi _ _ _ _ H2 O2 ltac:(auto) ltac:(auto)) as (A2 & B2 & Heq & P3 & P4).
  injection Heq as <- <-. exists A1, B1. auto.
Qed.

Lemma tc_conv_CPi_inv : forall A B A1 a A' B' A1' a',
  tc_ee (a_CPi (Eq A B A1) a) -> tc_ee (a_CPi (Eq A' B' A1') a') ->
  conv (a_CPi (Eq A B A1) a) (a_CPi (Eq A' B' A1') a') ->
  conv A A' /\ conv B B' /\ conv A1 A1' /\ conv a a'.
Proof.
  intros A B A1 a A' B' A1' a' [E1 O1] [E2 O2] [c [H1 H2]].
  destruct (tc_ParS_inv_CPi _ _ _ _ _ H1 O1 E1) as (A2 & B2 & C2 & d2 & -> & P1 & P2 & P3 & P4).
  destruct (tc_ParS_inv_CPi _ _ _ _ _ H2 O2 E2) as (A3 & B3 & C3 & d3 & Heq & Q1 & Q2 & Q3 & Q4).
  injection Heq as <- <- <- <-.
  repeat split; eexists; split; eauto.
Qed.

Lemma tc_ee_Pi : forall r A B, tc_ee (a_Pi r A B) -> tc_ee A /\ tc_er B /\ ok_tm 1 0 B.
Proof. intros r A B [E O]. simpl in E, O. destruct E, O. repeat split; auto. Qed.

Lemma tc_ee_CPi : forall A B A1 a, tc_ee (a_CPi (Eq A B A1) a) ->
  tc_ee A /\ tc_ee B /\ tc_ee A1 /\ tc_ee a.
Proof.
  intros A B A1 a [E O]. simpl in E, O. destruct E as [(E1 & E2 & E3) E4]. destruct O as [(O1 & O2 & O3) O4].
  repeat split; auto. eapply (proj1 tc_er_okm); eauto.
Qed.

Lemma tc_ee_bullet : tc_ee a_Bullet.
Proof. split; simpl; auto. Qed.

Definition tc_convc (p q : constraint) : Prop :=
  match p, q with Eq a b A, Eq a' b' A' => conv a a' /\ conv b b' /\ conv A A' end.

Lemma tc_convc_sym : forall p q, tc_convc p q -> tc_convc q p.
Proof. intros [] [] (?&?&?); simpl; repeat split; apply conv_sym; auto. Qed.

Lemma tc_main :
  (forall G phi (w : AnnPropWff G phi), True) /\
  (forall G a A (w : AnnTyping G a A), True) /\
  (forall G D g p1 p2 (w : AnnIso G D g p1 p2),
     GoodC (erase_context G) D -> tc_convc (erase_constraint p1) (erase_constraint p2)) /\
  (forall G D g a b (w : AnnDefEq G D g a b),
     GoodC (erase_context G) D -> conv (erase_tm a) (erase_tm b)) /\
  (forall G (w : AnnCtx G), True) /\
  (forall S (w : AnnSig S), True).
Proof.
  apply Ann_mutind; try (intros; exact I).
  - (* PropCong *)
    intros G D g1 A g2 A1 B1 A2 B2 a IHa a0 IHa0 a1 _ a2 _ HG. simpl.
    repeat split; [apply IHa | apply IHa0 | apply tc_conv_refl]; auto.
  - (* CPiFst *)
    intros G D g phi1 phi2 A2 B2 a IHa HG.
    destruct (ann_ok_defeq _ _ _ _ _ a) as (_ & O1 & O2).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2.
    pose proof (IHa HG) as H.
    destruct phi1 as [x1 y1 z1], phi2 as [x2 y2 z2]. simpl in E1, E2, H.
    destruct (tc_conv_CPi_inv _ _ _ _ _ _ _ _ E1 E2 H) as (? & ? & ? & _). simpl. auto.
  - (* IsoSym *)
    intros G D g phi2 phi1 a IHa HG. apply tc_convc_sym. apply IHa; auto.
  - (* IsoConv *)
    intros G D a1 a2 A a1' a2' B g a IHa a0 _ a3 _ e e0 HG. simpl. rewrite e, e0.
    repeat split; try apply tc_conv_refl. apply IHa; auto.
  - (* Assn *)
    intros G D c a b A a0 _ b0 i HG.
    pose proof (binds_map _ _ erase_sort c (Co (Eq a b A)) G b0) as Hb.
    destruct (HG c (erase_tm a) (erase_tm b) (erase_tm A) Hb i) as (C & P1 & P2).
    exists C. split; apply tc_ParS_one; eapply Par_ctx_irrel; eauto.
  - (* Refl *)
    intros G D a A a0 _ HG. apply tc_conv_refl.
  - (* EraseEq *)
    intros G D a b g A B a0 _ a1 _ e a2 _ HG. rewrite e. apply tc_conv_refl.
  - (* Sym *)
    intros G D g a b B A g1 a0 _ a1 _ a2 _ a3 IHa3 HG. apply conv_sym. apply IHa3; auto.
  - (* Trans *)
    intros G D g1 g2 a b a1 A A1 g3 a0 IH0 a2 IH2 a3 _ a4 _ a5 _ HG.
    eapply tc_conv_trans; [apply IH0; auto | apply IH2; auto | apply (proj1 tc_er_erase)].
  - (* Beta *)
    intros G D a1 a2 B0 B1 a _ a0 _ e b HG. apply tc_conv_Beta; auto.
  - (* PiCong *)
    intros L G D rho g1 g2 A1 B1 A2 B3 B2 a IHa a0 IHa0 e a1 _ a2 _ a3 _ HG.
    destruct (ann_ok_typing _ _ _ a1) as (O1 & _). destruct (ann_ok_typing _ _ _ a2) as (O2 & _).
    destruct (ann_ok_typing _ _ _ a3) as (O3 & _).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2. pose proof (tc_ee_erase _ O3) as E3.
    simpl in E1, E2, E3.
    destruct (tc_ee_Pi _ _ _ E1) as (EA1 & EB1 & OB1). destruct (tc_ee_Pi _ _ _ E2) as (_ & EB2 & OB2).
    destruct (tc_ee_Pi _ _ _ E3) as (EA2 & _ & _).
    pose proof (tc_erase_B3 L B3 B2 g1 e) as EB3.
    destruct (atom_fresh (L \u fv_tm_tm_tm (erase_tm B1) \u fv_tm_tm_tm (erase_tm B2))) as [x Hx].
    pose proof (IHa0 x ltac:(fsetdec) (tc_goodc_tm G D x A1 HG)) as H.
    rewrite !tc_erase_open in H. simpl in H.
    simpl. rewrite EB3.
    eapply tc_conv_Pi with (x := x); try assumption; try fsetdec. apply IHa; auto.
  - (* AbsCong *)
    intros L G D rho g1 g2 A1 b1 A2 b3 b2 B a IHa a0 IHa0 e a1 _ a2 _ r r0 a3 _ HG.
    destruct (atom_fresh (L \u fv_tm_tm_tm (erase_tm b1) \u fv_tm_tm_tm (erase_tm b2))) as [x Hx].
    destruct (ann_ok_defeq _ _ _ _ _ (a0 x ltac:(fsetdec))) as (_ & O1 & O2).
    pose proof (IHa0 x ltac:(fsetdec) (tc_goodc_tm G D x A1 HG)) as H.
    rewrite !tc_erase_open in H. simpl in H.
    simpl. rewrite (tc_erase_B3 L b3 b2 g1 e).
    eapply tc_conv_UAbs with (x := x); try assumption; try fsetdec;
      try apply (proj1 tc_er_erase).
    + apply (proj1 ok_erase _ _ _ (tc_ok_Pi_body _ x O1)).
    + apply (proj1 ok_erase _ _ _ (tc_ok_Pi_body _ x O2)).
  - (* AppCong *)
    intros G D g1 rho g2 a1 a2 b1 b2 A B g3 a IHa a0 IHa0 a3 _ a4 _ a5 _ HG.
    destruct (ann_ok_defeq _ _ _ _ _ a) as (_ & Oa1 & Ob1). destruct (ann_ok_defeq _ _ _ _ _ a0) as (_ & Oa2 & Ob2).
    destruct rho; simpl.
    + refine (tc_conv_App _ _ _ _ _ (tc_ee_erase _ Oa1) (tc_ee_erase _ Ob1) (tc_ee_erase _ Oa2) (tc_ee_erase _ Ob2) (IHa HG) (IHa0 HG)).
    + refine (tc_conv_App _ _ a_Bullet a_Bullet _ (tc_ee_erase _ Oa1) (tc_ee_erase _ Ob1) tc_ee_bullet tc_ee_bullet (IHa HG) (tc_conv_refl _)).
  - (* PiFst *)
    intros G D g A1 A2 rho B1 B2 a IHa HG.
    destruct (ann_ok_defeq _ _ _ _ _ a) as (_ & O1 & O2).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2. simpl in E1, E2.
    destruct (tc_conv_Pi_inv _ _ _ _ _ E1 E2 (IHa HG)) as (A0 & B0 & P1 & P2 & _).
    exists A0; auto.
  - (* PiSnd *)
    intros G D g1 g2 B1 a1 B2 a2 rho A1 A2 a IHa a0 IHa0 a3 _ a4 _ HG.
    destruct (ann_ok_defeq _ _ _ _ _ a) as (_ & O1 & O2).
    destruct (ann_ok_typing _ _ _ a3) as (Oa1 & _). destruct (ann_ok_typing _ _ _ a4) as (Oa2 & _).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2. simpl in E1, E2.
    destruct (tc_ee_Pi _ _ _ E1) as (EA1 & EB1 & OB1). destruct (tc_ee_Pi _ _ _ E2) as (EA2 & EB2 & OB2).
    destruct (tc_conv_Pi_inv _ _ _ _ _ E1 E2 (IHa HG)) as (A0 & B0 & P1 & P2 & Q1 & Q2).
    destruct (IHa0 HG) as (e & R1 & R2).
    rewrite !tc_erase_open.
    exists (open_tm_wrt_tm B0 e). split.
    + apply tc_PbS_open; auto. apply (proj1 ok_erase _ _ _ Oa1).
    + apply tc_PbS_open; auto. apply (proj1 ok_erase _ _ _ Oa2).
  - (* CPiCong *)
    intros L G D g1 g3 phi1 B1 phi2 B3 B2 a IHa a0 IHa0 e a1 _ a2 _ a3 _ HG.
    destruct (ann_ok_typing _ _ _ a1) as (O1 & _). destruct (ann_ok_typing _ _ _ a2) as (O2 & _).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2.
    pose proof (tc_erase_C3 L B3 B2 g1 e) as EB3.
    destruct (atom_fresh (L \u D)) as [c Hc].
    pose proof (IHa0 c ltac:(fsetdec) (tc_goodc_co G D c phi1 ltac:(fsetdec) HG)) as H.
    rewrite !tc_erase_open_co in H.
    pose proof (IHa HG) as Hi.
    simpl in E1, E2. rewrite EB3 in E2. simpl. rewrite EB3.
    destruct phi1 as [x1 y1 z1], phi2 as [x2 y2 z2]. simpl in E1, E2, Hi.
    destruct (tc_ee_CPi _ _ _ _ E1) as (F1 & F2 & F3 & F4). destruct (tc_ee_CPi _ _ _ _ E2) as (G1 & G2 & G3 & G4).
    destruct Hi as (? & ? & ?).
    apply tc_conv_CPi; assumption.
  - (* CAbsCong *)
    intros L G D g1 g3 g4 phi1 a1 phi2 a3 a2 B1 B B2 a IHa a0 IHa0 e a4 _ a5 _ a6 _ a7 _ HG.
    destruct (atom_fresh (L \u D)) as [c Hc].
    pose proof (IHa0 c ltac:(fsetdec) (tc_goodc_co G D c phi1 ltac:(fsetdec) HG)) as H.
    rewrite !tc_erase_open_co in H.
    pose proof (tc_erase_C3 L a3 a2 g1 e) as E3.
    simpl. rewrite E3.
    apply tc_conv_UCAbs; [apply (proj1 tc_er_erase) | apply (proj1 tc_er_erase) | exact H].
  - (* CAppCong *)
    intros G D g1 g2 g3 a1 b1 a2 b2 a3 b3 A B g4 a IHa a0 _ a4 _ a5 _ a6 _ a7 _ HG.
    simpl. apply tc_conv_CApp. apply IHa; auto.
  - (* CPiSnd *)
    intros G D g1 g2 g3 B1 B2 a a' A b b' B a0 IH0 a1 _ a2 _ HG.
    destruct (ann_ok_defeq _ _ _ _ _ a0) as (_ & O1 & O2).
    pose proof (tc_ee_erase _ O1) as E1. pose proof (tc_ee_erase _ O2) as E2. simpl in E1, E2.
    pose proof (IH0 HG) as H. simpl in H.
    rewrite !tc_erase_open_co.
    destruct (tc_conv_CPi_inv _ _ _ _ _ _ _ _ E1 E2 H) as (_ & _ & _ & H4). auto.
  - (* Cast *)
    intros G D g1 g2 b b' a a' A B a0 IH0 a1 IH1 HG.
    pose proof (IH0 HG) as H0. pose proof (IH1 HG) as H1. simpl in H1. destruct H1 as (H1 & H2 & _).
    eapply tc_conv_trans with (b := erase_tm a); [apply conv_sym; auto | | apply (proj1 tc_er_erase)].
    eapply tc_conv_trans with (b := erase_tm a'); [auto | auto | apply (proj1 tc_er_erase)].
  - (* IsoSnd *)
    intros G D g A B a a' b b' a0 IH0 HG.
    pose proof (IH0 HG) as H. simpl in H. destruct H as (_ & _ & H). exact H.
Qed.

Theorem consistency_defeq : forall G D g a b,
  AnnDefEq G D g a b -> GoodC (erase_context G) D -> conv (erase_tm a) (erase_tm b).
Proof.
  intros G D g a b H HG.
  exact ((proj1 (proj2 (proj2 (proj2 tc_main)))) G D g a b H HG).
Qed.

(* ===== PartRc.v ===== *)


(* ================= syntactic helpers ================= *)
Lemma tr_tcl_open :
  (forall t k m x y, ok_tm k m t -> open_tm_wrt_tm_rec k (a_Var_f y) (tcl_tm x k t) = tsub_tm x (a_Var_f y) t) /\
  (forall t k m x y, ok_brs k m t -> open_brs_wrt_tm_rec k (a_Var_f y) (tcl_brs x k t) = tsub_brs x (a_Var_f y) t) /\
  (forall t k m x y, ok_co k m t -> open_co_wrt_tm_rec k (a_Var_f y) (tcl_co x k t) = tsub_co x (a_Var_f y) t) /\
  (forall t k m x y, ok_constraint k m t -> open_constraint_wrt_tm_rec k (a_Var_f y) (tcl_constraint x k t) = tsub_constraint x (a_Var_f y) t).
Proof.
  apply tm_brs_co_constraint_mutind; intros; simpl in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (destruct (_ == _); simpl);
  try (lt_cases; simpl; try lia);
  try (f_equal; eauto; fail);
  try (f_equal; eauto).
  all: try (lt_cases; simpl; try lia; reflexivity).
Qed.

Lemma tr_ok_var : forall y, ok_tm 0 0 (a_Var_f y). Proof. intros; simpl; auto. Qed.
Hint Resolve tr_ok_var : tr.

Lemma tr_lc_tsub_tm : forall t x y, lc_tm t -> lc_tm (tsub_tm x (a_Var_f y) t).
Proof.
  intros. apply (proj1 ok_lc). apply (proj1 ok_tsub); [apply tr_ok_var|]. apply (proj2 (proj2 (proj2 lc_ok))); auto.
Qed.
Lemma tr_lc_tsub_co : forall t x y, lc_co t -> lc_co (tsub_co x (a_Var_f y) t).
Proof.
  intros. apply (proj1 (proj2 (proj2 ok_lc))). apply (proj1 (proj2 (proj2 ok_tsub))); [apply tr_ok_var|]. apply (proj1 (proj2 lc_ok)); auto.
Qed.
Lemma tr_lc_tsub_constraint : forall t x y, lc_constraint t -> lc_constraint (tsub_constraint x (a_Var_f y) t).
Proof.
  intros. apply (proj2 (proj2 (proj2 ok_lc))). apply (proj2 (proj2 (proj2 ok_tsub))); [apply tr_ok_var|]. apply (proj1 lc_ok); auto.
Qed.
Hint Resolve tr_lc_tsub_tm tr_lc_tsub_co tr_lc_tsub_constraint : tr.

Ltac tr_lcs x y :=
  repeat match goal with
  | H : lc_tm ?t |- _ => apply (tr_lc_tsub_tm t x y) in H; simpl in H; revert H
  | H : lc_constraint ?t |- _ => apply (tr_lc_tsub_constraint t x y) in H; simpl in H; revert H
  | H : lc_co ?t |- _ => apply (tr_lc_tsub_co t x y) in H; simpl in H; revert H
  end; intros.

Lemma tr_value_tsub :
  (forall v, Value v -> forall x y, Value (tsub_tm x (a_Var_f y) v)) /\
  (forall v, CoercedValue v -> forall x y, CoercedValue (tsub_tm x (a_Var_f y) v)).
Proof.
  apply Value_mutind; try solve [intros; simpl; tr_lcs x y; constructor; eauto with tr].
  - intros L a Hv IH x y. simpl. eapply Value_UAbsIrrel with (L := L \u singleton x). intros z Hz.
    rewrite <- tsub_open_tm_var by (eauto with tr; fsetdec). apply IH; fsetdec.
  - intros L A a HA Hv IH x y. simpl. tr_lcs x y. eapply Value_AbsIrrel with (L := L \u singleton x); eauto with tr. intros z Hz.
    rewrite <- tsub_open_tm_var by (eauto with tr; fsetdec). apply IH; fsetdec.
Qed.

Ltac tr_vals x y :=
  repeat match goal with
  | H : Value ?t |- _ => let H' := fresh in pose proof (proj1 tr_value_tsub t H x y) as H'; simpl in H'; clear H; revert H'
  end; intros; tr_lcs x y.

(* ================= weakening for head_reduction ================= *)
Lemma tr_dom_sub : forall (G1 G' G0 : context), dom (G1 ++ G0) [<=] dom (G1 ++ G' ++ G0).
Proof. intros. rewrite !dom_app. fsetdec. Qed.

Lemma tr_ctx_cons_tm : forall G x A, AnnCtx G -> AnnTyping G A a_Star -> x `notin` dom G -> AnnCtx (x ~ Tm A ++ G).
Proof. intros. constructor; auto. Qed.

Lemma tr_weaken_hr : forall G t t', head_reduction G t t' ->
  forall G1 G0 G', G = G1 ++ G0 -> AnnCtx (G1 ++ G' ++ G0) -> head_reduction (G1 ++ G' ++ G0) t t'.
Proof.
  intros G t t' H. induction H; intros G1 G0 G' E HC; subst.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - eapply An_AbsTerm with (L := L \u dom (G1 ++ G' ++ G0)).
    + eapply ann_weaken_typing; eauto.
    + intros x Hx.
      assert (HA : AnnTyping (G1 ++ G' ++ G0) A a_Star) by (eapply ann_weaken_typing; eauto).
      apply (H1 x ltac:(fsetdec) (x ~ Tm A ++ G1) G0 G'); auto.
      simpl. apply tr_ctx_cons_tm; auto.
  - eapply An_Axiom; eauto.
  - constructor; auto.
  - constructor; auto.
  - eapply An_Push; eauto.
    eapply ann_weaken_defeq; eauto. apply tr_dom_sub.
  - eapply An_CPush; eauto.
    eapply ann_weaken_defeq; eauto. apply tr_dom_sub.
Qed.

(* ================= renaming for head_reduction ================= *)
Lemma tr_dom_rename : forall G1 x A G0 y,
  AtomSetImpl.remove x (dom (G1 ++ x ~ Tm A ++ G0)) [<=] dom (map (tsub_sort x (a_Var_f y)) G1 ++ G0).
Proof.
  intros. rewrite !dom_app, dom_map. simpl. fsetdec.
Qed.

Lemma tr_rename_hr : forall G t t', head_reduction G t t' ->
  forall G1 x A G0 y, G = G1 ++ x ~ Tm A ++ G0 -> AnnCtx G0 -> binds y (Tm A) G0 ->
  x `notin` fv_ctx G0 -> x `notin` fv_tm_tm_tm A ->
  head_reduction (map (tsub_sort x (a_Var_f y)) G1 ++ G0) (tsub_tm x (a_Var_f y) t) (tsub_tm x (a_Var_f y) t').
Proof.
  intros G t t' H. induction H; intros G1 x0 A0 G0 y E HC HB Hf1 Hf2; subst; simpl.
  - tr_vals x0 y. constructor; eauto.
  - tr_vals x0 y. unfold open_tm_wrt_tm. rewrite (proj1 tsub_open_tm) by (apply tr_ok_var).
    simpl in *. constructor; eauto.
  - tr_vals x0 y. constructor; eauto.
  - tr_vals x0 y. unfold open_tm_wrt_co. rewrite (proj1 tsub_open_co) by (apply tr_ok_var).
    constructor; eauto.
  - eapply An_AbsTerm with (L := L \u singleton x0).
    + pose proof (ann_tsubst_typing G1 x0 A0 G0 A a_Star (a_Var_f y) H (An_Var _ _ _ HC HB) Hf1 Hf2) as T.
      simpl in T. exact T.
    + intros z Hz.
      rewrite <- !tsub_open_tm_var by (eauto with tr; fsetdec).
      pose proof (H1 z ltac:(fsetdec) (z ~ Tm A ++ G1) x0 A0 G0 y eq_refl HC HB Hf1 Hf2) as T.
      simpl in T. exact T.
  - pose proof (an_toplevel_binds _ _ _ H) as (? & ? & ?). subst.
    assert (E : tsub_tm x0 (a_Var_f y) FixDef = FixDef) by reflexivity. rewrite E.
    eapply An_Axiom. eauto.
  - tr_vals x0 y. constructor; eauto.
  - tr_vals x0 y. constructor; eauto.
  - tr_vals x0 y.
    eapply An_Push; [eauto | | reflexivity | reflexivity].
    pose proof (ann_tsubst_defeq G1 x0 A0 G0 (dom (G1 ++ x0 ~ Tm A0 ++ G0)) g _ _ (a_Var_f y) H0 (An_Var _ _ _ HC HB) Hf1 Hf2) as T.
      simpl in T. 
      apply T. apply tr_dom_rename.
  - tr_vals x0 y.
    eapply An_CPush; [eauto | | reflexivity | reflexivity].
    pose proof (ann_tsubst_defeq G1 x0 A0 G0 (dom (G1 ++ x0 ~ Tm A0 ++ G0)) g _ _ (a_Var_f y) H0 (An_Var _ _ _ HC HB) Hf1 Hf2) as T.
      simpl in T. 
      apply T. apply tr_dom_rename.
Qed.

(* ================= the Abs-Irrel step ================= *)
Lemma tr_ctx_tm_inv : forall G x A, AnnCtx (x ~ Tm A ++ G) ->
  AnnCtx G /\ AnnTyping G A a_Star /\ x `notin` dom G.
Proof. intros. inversion H; subst; auto. Qed.

Lemma tr_abs_irrel_step : forall G A a x0 a',
  AnnCtx (x0 ~ Tm A ++ G) -> x0 `notin` fv_tm_tm_tm a -> x0 `notin` fv_ctx G -> x0 `notin` fv_tm_tm_tm A ->
  ok_tm 0 0 a' ->
  head_reduction (x0 ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x0)) a' ->
  exists b', forall y, y `notin` dom G \u singleton x0 ->
    head_reduction (y ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f y)) (open_tm_wrt_tm b' (a_Var_f y)).
Proof.
  intros G A a x0 a' HC Hf Hf1 Hf2 Hok H.
  exists (tcl_tm x0 0 a'). intros y Hy.
  destruct (tr_ctx_tm_inv _ _ _ HC) as (HG & HA & Hx0).
  assert (HCy : AnnCtx (y ~ Tm A ++ G)) by (apply tr_ctx_cons_tm; auto).
  assert (HAy : AnnTyping (y ~ Tm A ++ G) A a_Star).
  { change (AnnTyping (nil ++ y ~ Tm A ++ G) A a_Star). eapply (ann_weaken_typing nil G); eauto. }
  assert (HCxy : AnnCtx (x0 ~ Tm A ++ y ~ Tm A ++ G)).
  { apply tr_ctx_cons_tm; auto. all: try (simpl; fsetdec). }
  pose proof (tr_weaken_hr _ _ _ H (x0 ~ Tm A) G (y ~ Tm A) eq_refl HCxy) as H1.
  pose proof (tr_rename_hr _ _ _ H1 nil x0 A (y ~ Tm A ++ G) y eq_refl HCy) as H2.
  assert (Hb : binds y (Tm A) (y ~ Tm A ++ G)) by (simpl; auto).
  specialize (H2 Hb ltac:(simpl; fsetdec) Hf2). simpl in H2.
  rewrite (open_tm_tsub a x0 (a_Var_f y)) by (auto with tr).
  change (open_tm_wrt_tm (tcl_tm x0 0 a') (a_Var_f y)) with (open_tm_wrt_tm_rec 0 (a_Var_f y) (tcl_tm x0 0 a')).
  rewrite (proj1 tr_tcl_open a' 0 0 x0 y Hok).
  exact H2.
Qed.

Lemma tr_cv_rename : forall a x0 y, CoercedValue (open_tm_wrt_tm a (a_Var_f x0)) -> x0 `notin` fv_tm_tm_tm a ->
  CoercedValue (open_tm_wrt_tm a (a_Var_f y)).
Proof.
  intros. rewrite (open_tm_tsub a x0 (a_Var_f y)) by auto with tr.
  apply (proj2 tr_value_tsub); auto.
Qed.

(* ================= canonical forms ================= *)
Lemma tr_canon : forall G v T, Value v -> AnnTyping G v T ->
  (exists r A' w B', v = a_Abs r A' w /\ T = a_Pi r A' B') \/
  T = a_Star \/
  (exists phi w B', v = a_CAbs phi w /\ T = a_CPi phi B').
Proof.
  intros G v T Hv Ht. inversion Hv; subst; inversion Ht; subst;
  first [ left; do 4 eexists; split; reflexivity
        | right; left; reflexivity
        | right; right; do 3 eexists; split; reflexivity ].
Qed.

(* ================= the invariant ================= *)
Definition tr_H (G : context) (a : tm) : Prop :=
  (forall x A, binds x (Tm A) G -> x `notin` fv_tm_tm_tm (erase_tm a)) /\
  GoodC (erase_context G) (dom G).

Lemma tr_H_irr : forall G a, irrelevant G (dom G) a -> tr_H G a.
Proof. intros G a [H1 [_ H2]]. split; auto. Qed.

Lemma tr_H_app : forall G b rho a, tr_H G (a_App b rho a) -> tr_H G b.
Proof.
  intros G b rho a [H1 H2]. split; auto.
  intros x A Hb. pose proof (H1 x A Hb). destruct rho; simpl in *; fsetdec.
Qed.
Lemma tr_H_capp : forall G b g, tr_H G (a_CApp b g) -> tr_H G b.
Proof.
  intros G b g [H1 H2]. split; auto.
  intros x A Hb. pose proof (H1 x A Hb). simpl in *; fsetdec.
Qed.
Lemma tr_H_conv : forall G b g, tr_H G (a_Conv b g) -> tr_H G b.
Proof.
  intros G b g [H1 H2]. split; auto.
Qed.

Lemma tr_H_open : forall G A a x, x `notin` dom G -> tr_H G (a_Abs Irrel A a) ->
  RhoCheck Irrel x (erase_tm (open_tm_wrt_tm a (a_Var_f x))) ->
  tr_H (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)).
Proof.
  intros G A a x Hx [H1 H2] HR. inversion HR; subst. split.
  - intros y A' Hb. apply binds_cons_iff in Hb as [[? ?] | Hb]; subst; auto.
    pose proof (binds_In _ _ _ _ Hb) as Hy. pose proof (H1 y A' Hb) as Hy2. simpl in Hy2.
    pose proof (proj1 erase_open_tm a 0 (a_Var_f x)) as E. 
    pose proof (proj1 (fv_open_tm_upper (a_Var_f x)) (erase_tm a) 0) as U.
    unfold open_tm_wrt_tm. rewrite E. simpl in U. simpl. fsetdec.
  - intros c1 A1 B1 T1 Hb Hin. simpl in Hb.
    apply binds_cons_iff in Hb as [[? ?] | Hb]; [discriminate|].
    pose proof (binds_In _ _ _ _ Hb) as Hin'. unfold erase_context in Hin'. rewrite dom_map in Hin'.
    destruct (H2 c1 A1 B1 T1 Hb Hin') as (C & P1 & P2).
    exists C. split; eapply Par_ctx_irrel; eauto.
Qed.

(* ================= the cases ================= *)
Notation tr_goal G a := (CoercedValue a \/ exists a', head_reduction G a a').

Lemma tr_lc_tm_of : forall G a A, AnnTyping G a A -> lc_tm a /\ lc_tm A.
Proof. intros. destruct (ann_ok_typing _ _ _ H) as [? ?]. split; apply (proj1 ok_lc); auto. Qed.

Lemma tr_case_star : forall G, AnnCtx G -> tr_goal G a_Star.
Proof. intros. left. repeat constructor. Qed.

Lemma tr_case_var : forall G x A, binds x (Tm A) G -> tr_H G (a_Var_f x) -> tr_goal G (a_Var_f x).
Proof. intros G x A Hb [H1 _]. pose proof (H1 x A Hb). simpl in *. exfalso. fsetdec. Qed.

Lemma tr_case_pi : forall G rho A B, AnnTyping G (a_Pi rho A B) a_Star -> tr_goal G (a_Pi rho A B).
Proof.
  intros. apply tr_lc_tm_of in H as [H _]. left. apply CV. apply Value_Pi; auto. inversion H; auto.
Qed.

Lemma tr_case_cpi : forall G phi B, AnnTyping G (a_CPi phi B) a_Star -> tr_goal G (a_CPi phi B).
Proof.
  intros. apply tr_lc_tm_of in H as [H _]. left. apply CV. apply Value_CPi; auto. inversion H; auto.
Qed.

Lemma tr_case_cabs : forall G phi a B, AnnTyping G (a_CAbs phi a) B -> tr_goal G (a_CAbs phi a).
Proof.
  intros. apply tr_lc_tm_of in H as [H _]. left. apply CV. apply Value_CAbs; auto. inversion H; auto.
Qed.

Lemma tr_case_fam : forall G F A a, binds F (Ax a A) an_toplevel -> tr_goal G (a_Fam F).
Proof. intros. right. exists a. eapply An_Axiom; eauto. Qed.

Lemma tr_case_abs : forall L G rho A a B,
  AnnTyping G A a_Star ->
  (forall x, x `notin` L -> AnnTyping (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) (open_tm_wrt_tm B (a_Var_f x))) ->
  (forall x, x `notin` L -> RhoCheck rho x (erase_tm (open_tm_wrt_tm a (a_Var_f x)))) ->
  (forall x, x `notin` L -> tr_H (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x)) ->
     tr_goal (x ~ Tm A ++ G) (open_tm_wrt_tm a (a_Var_f x))) ->
  tr_H G (a_Abs rho A a) -> tr_goal G (a_Abs rho A a).
Proof.
  intros L G rho A a B HA Hb Hr IH HH.
  pose proof (An_Abs L G rho A a B HA Hb Hr) as Ht.
  destruct rho.
  - apply tr_lc_tm_of in Ht as [Ht _]. left. apply CV. apply Value_AbsRel; auto. inversion Ht; auto.
  - destruct (atom_fresh (L \u dom G \u fv_tm_tm_tm a \u fv_ctx G \u fv_tm_tm_tm A)) as [x0 Hx0].
    pose proof (tr_H_open G A a x0 ltac:(fsetdec) HH (Hr x0 ltac:(fsetdec))) as H0.
    destruct (IH x0 ltac:(fsetdec) H0) as [HCV | [a' Ha']].
    + left. apply CV. apply tr_lc_tm_of in Ht as [Ht _].
      eapply Value_AbsIrrel with (L := empty).
      * inversion Ht; auto.
      * intros y _. eapply tr_cv_rename; [exact HCV | fsetdec].
    + right.
      pose proof (Hb x0 ltac:(fsetdec)) as Hbx.
      pose proof (preservation _ _ _ Hbx _ Ha') as Hpa.
      destruct (ann_ok_typing _ _ _ Hpa) as [Hok _].
      destruct (tr_abs_irrel_step G A a x0 a' (ann_ctx_typing _ _ _ Hbx) ltac:(fsetdec) ltac:(fsetdec) ltac:(fsetdec) Hok Ha') as [b' Hb'].
      exists (a_Abs Irrel A b'). eapply An_AbsTerm with (L := dom G \u singleton x0); auto.
Qed.

Lemma tr_case_conv : forall G a g B A,
  AnnTyping G a A -> AnnDefEq G (dom G) g A B ->
  (tr_H G a -> tr_goal G a) -> tr_H G (a_Conv a g) -> tr_goal G (a_Conv a g).
Proof.
  intros G a g B A Ht Hd IH HH.
  destruct (ann_ok_defeq _ _ _ _ _ Hd) as [Hg _]. apply (proj1 (proj2 (proj2 ok_lc))) in Hg.
  destruct (IH (tr_H_conv _ _ _ HH)) as [HCV | [a' Ha']].
  - inversion HCV; subst.
    + left. apply CC; auto.
    + right. eexists. eapply An_Combine; eauto.
  - right. eexists. eapply An_ConvTerm; eauto.
Qed.

Lemma tr_case_app : forall G b rho a B A,
  AnnTyping G b (a_Pi rho A B) -> AnnTyping G a A ->
  (tr_H G b -> tr_goal G b) -> tr_H G (a_App b rho a) -> tr_goal G (a_App b rho a).
Proof.
  intros G b rho a B A Hb Ha IH HH. right.
  destruct (ann_ok_typing _ _ _ Ha) as [Hoka _]. apply (proj1 ok_lc) in Hoka.
  destruct (IH (tr_H_app _ _ _ _ HH)) as [HCV | [b' Hb']].
  2: { eexists. eapply An_AppLeft; eauto. }
  inversion HCV; subst.
  - destruct (tr_canon _ _ _ H Hb) as [(r & A' & w & B0 & E1 & E2) | [E | (phi & w & B0 & E1 & E2)]]; subst; try discriminate.
    inversion E2; subst. eexists. eapply An_AppAbs; eauto.
  - inversion Hb; subst.
    pose proof (consistency_defeq _ _ _ _ _ H5 (proj2 HH)) as Hconv.
    destruct (tr_canon _ _ _ H0 H3) as [(r & A' & w & B0 & E1 & E2) | [E | (phi & w & B0 & E1 & E2)]]; subst.
    + simpl in Hconv. pose proof (conv_pi_pi _ _ _ _ _ _ Hconv) as ->.
      eexists. eapply An_Push; eauto.
    + simpl in Hconv. exfalso. eapply conv_star_pi; eauto.
    + simpl in Hconv. exfalso. eapply conv_pi_cpi; eauto. apply conv_sym; eauto.
Qed.

Lemma tr_case_capp : forall G a1 g B a b A1,
  AnnTyping G a1 (a_CPi (Eq a b A1) B) -> AnnDefEq G (dom G) g a b ->
  (tr_H G a1 -> tr_goal G a1) -> tr_H G (a_CApp a1 g) -> tr_goal G (a_CApp a1 g).
Proof.
  intros G a1 g B a b A1 Hb Hd IH HH. right.
  destruct (ann_ok_defeq _ _ _ _ _ Hd) as [Hg _]. apply (proj1 (proj2 (proj2 ok_lc))) in Hg.
  destruct (IH (tr_H_capp _ _ _ HH)) as [HCV | [b' Hb']].
  2: { eexists. eapply An_CAppLeft; eauto. }
  inversion HCV; subst.
  - destruct (tr_canon _ _ _ H Hb) as [(r & A' & w & B0 & E1 & E2) | [E | (phi & w & B0 & E1 & E2)]]; subst; try discriminate.
    inversion E2; subst. 
    pose proof (tr_lc_tm_of _ _ _ Hb) as [Hlc _]. inversion Hlc; subst.
    eexists. eapply An_CAppCAbs; eauto.
  - inversion Hb; subst.
    pose proof (consistency_defeq _ _ _ _ _ H5 (proj2 HH)) as Hconv.
    destruct (tr_canon _ _ _ H0 H3) as [(r & A' & w & B0 & E1 & E2) | [E | (phi & w & B0 & E1 & E2)]]; subst.
    + simpl in Hconv. exfalso. eapply conv_pi_cpi; eauto.
    + simpl in Hconv. exfalso. eapply conv_star_cpi; eauto.
    + eexists. eapply An_CPush; eauto.
Qed.

Lemma tr_progress_aux :
  (forall G phi (w : AnnPropWff G phi), True) /\
  (forall G a A (w : AnnTyping G a A), tr_H G a -> tr_goal G a) /\
  (forall G D g phi1 phi2 (w : AnnIso G D g phi1 phi2), True) /\
  (forall G D g a b (w : AnnDefEq G D g a b), True) /\
  (forall G (w : AnnCtx G), True) /\
  (forall S (w : AnnSig S), True).
Proof.
  apply Ann_mutind; try (intros; exact I).
  - intros. apply tr_case_star; auto.
  - intros G x A _ _ b HH. eapply tr_case_var; eauto.
  - intros L G rho A B Hb _ HA _ _. apply tr_case_pi. eapply An_Pi; eauto.
  - intros L G rho A a B HA _ Hb IHb Hr HH. eapply tr_case_abs; eauto.
  - intros G b rho a B A Hb IH Ha _ HH. eapply tr_case_app; eauto.
  - intros G a g B A Ha IH Hd _ _ _ HH. eapply tr_case_conv; eauto.
  - intros L G phi B w _ H _ _. apply tr_case_cpi. eapply An_CPi; eauto.
  - intros L G phi a B w _ H _ _. eapply tr_case_cabs. eapply An_CAbs; eauto.
  - intros G a1 g B a b A1 Hb IH Hd _ HH. eapply tr_case_capp; eauto.
  - intros G F A a _ _ b _ _ _. eapply tr_case_fam; eauto.
Qed.

Theorem progress : forall G a A, irrelevant G (dom G) a -> AnnTyping G a A ->
  CoercedValue a \/ exists a', head_reduction G a a'.
Proof.
  intros G a A Hi Ht. destruct tr_progress_aux as (_ & H & _).
  apply (H G a A Ht). apply tr_H_irr; auto.
Qed.


