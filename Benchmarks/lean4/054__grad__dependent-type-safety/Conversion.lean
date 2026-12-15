import Syntax

namespace GraD
open tm

inductive consistent {S : Usage} : tm S → tm S → Prop where
  | con_Type : consistent (S := S) a_Type a_Type
  | con_Unit : consistent (S := S) a_TyUnit a_TyUnit
  | con_Pi : consistent (S := S) (a_Pi q A B) (a_Pi q' A' B')
  | con_Sigma : consistent (S := S) (a_Sigma q A B) (a_Sigma q' A' B')
  | con_Box : consistent (S := S) (a_Box q A) (a_Box q A')
  | con_Sum : consistent (S := S) (a_Sum A B) (a_Sum A' B')
  | con_unit : consistent (S := S) a_TmUnit a_TmUnit
  | con_lam : consistent (S := S) (a_Lam q A a) (a_Lam q A' a')
  | con_box : consistent (S := S) (a_box q a) (a_box q' a')
  | con_inj1 : consistent (S := S) (a_Inj1 a) (a_Inj1 a')
  | con_inj2 : consistent (S := S) (a_Inj2 a) (a_Inj2 a')

inductive ty {S : Usage} : tm S → Prop where
  | ty_Type : ty (S := S) a_Type
  | ty_Unit : ty (S := S) a_TyUnit
  | ty_Pi : ty (S := S) (a_Pi q A B)
  | ty_Sigma : ty (S := S) (a_Sigma q A B)
  | ty_Box : ty (S := S) (a_Box q A)
  | ty_Sum : ty (S := S) (a_Sum A B)

inductive value {S : Usage} : tm S → Prop where
  | val_ty : ty t → value (S := S) t
  | val_unit : value (S := S) a_TmUnit
  | val_lam : value (S := S) (a_Lam q A a)
  | val_box : value (S := S) (a_box q a)
  | val_inj1 : value (S := S) (a_Inj1 a)
  | val_inj2 : value (S := S) (a_Inj2 a)
  | val_tensor : value (S := S) (a_Tensor a b)

structure Conversion (S : Usage) where
  Beta : tm S → tm S → Prop
  Beta_lc1 : ∀ A B, Beta A B → lc_tm A
  Beta_lc2 : ∀ A B, Beta A B → lc_tm B
  B_Refl : ∀ (A:tm S), lc_tm A → Beta A A
  B_Sym : ∀ (A B:tm S), Beta B A → Beta A B
  B_Trans : ∀ (A B A1:tm S), Beta A A1 → Beta A1 B → Beta A B
  B_Step : ∀ (a a':tm S), Step a a' → Beta a a'
  subst_Beta1 : ∀ a0 x A B, lc_tm a0 → Beta A B → Beta (subst_tm_tm a0 x A) (subst_tm_tm a0 x B)
  subst_Beta2 : ∀ a0 a1 x B, lc_tm B → Beta a0 a1 → Beta (subst_tm_tm a0 x B) (subst_tm_tm a1 x B)
  subst_Beta : ∀ a0 a1 x A B, Beta a0 a1 → Beta A B → Beta (subst_tm_tm a0 x A) (subst_tm_tm a1 x B)
  invert_Beta_a_Pi0 : ∀ {q A B q0 A0 B0 }, Beta (a_Pi q A B) (a_Pi q0 A0 B0) → q = q0
  invert_Beta_a_Pi1 : ∀ {q A B q0 A0 B0 }, Beta (a_Pi q A B) (a_Pi q0 A0 B0) → Beta A A0
  invert_Beta_a_Pi2 : ∀ {q A B q0 A0 B0 }, Beta (a_Pi q A B) (a_Pi q0 A0 B0) → ∀ x, x ∉ (fv_tm_tm B ++ fv_tm_tm B0) → Beta (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))
  invert_Beta_a_Sigma0 : ∀ {q A B q0 A0 B0 }, Beta (a_Sigma q A B) (a_Sigma q0 A0 B0) → q = q0
  invert_Beta_a_Sigma1 : ∀ {q A B q0 A0 B0 }, Beta (a_Sigma q A B) (a_Sigma q0 A0 B0) → Beta A A0
  invert_Beta_a_Sigma2 : ∀ {q A B q0 A0 B0 }, Beta (a_Sigma q A B) (a_Sigma q0 A0 B0) → ∀ x, x ∉ (fv_tm_tm B ++ fv_tm_tm B0) → Beta (open_tm_wrt_tm B (a_Var_f x)) (open_tm_wrt_tm B0 (a_Var_f x))
  invert_Beta_Box1 : ∀ {q1 q2 A B}, Beta (a_Box q1 A) (a_Box q2 B) → Beta A B
  invert_Beta_Box2 : ∀ {q1 q2 A B}, Beta (a_Box q1 A) (a_Box q2 B) → q1 = q2
  invert_Beta_Sum1 : ∀ {A1 B1 A2 B2}, Beta (a_Sum A1 B1) (a_Sum A2 B2) → Beta A1 A2
  invert_Beta_Sum2 : ∀ {A1 B1 A2 B2}, Beta (a_Sum A1 B1) (a_Sum A2 B2) → Beta B1 B2
  Beta_consistent : ∀ A B, Beta A B → value A → value B → consistent A B

end GraD
