import Conversion

namespace GraD
open tm TermSort

inductive Typing {S : Usage} (C : Conversion S) : D S → Ctx S → tm S → tm S → Prop where
  | T_sub : Typing C D5 G1 a A →
      ctx_sub D5 G1 G2 →
      Typing C D5 G2 a A
  | T_type : Typing C [] [] a_Type a_Type
  | T_var : x ∉ D5.map Prod.fst →
      Typing C D5 G A a_Type →
      Typing C ((x, Tm A) :: D5) ((x, S.lin, Tm A) :: (ctx_mul S.irr G )) (a_Var_f x) A
  | T_weak : x ∉ D5.map Prod.fst →
      Typing C D5 G1 a B →
      Typing C D5 G2 A a_Type →
      Typing C ((x, Tm A) :: D5) ((x, S.irr, Tm A) :: G1) a B
  | T_pi : Typing C D5 G1 A a_Type →
      ( ∀ x , x ∉ (L : List Nat) →
      Typing C ((x, Tm A) :: D5) ((x, r, Tm A) :: G2) ( open_tm_wrt_tm B (a_Var_f x) ) a_Type ) →
      Typing C D5 (ctx_plus G1 G2 ) (a_Pi q A B) a_Type
  | T_lam : ( ∀ x , x ∉ (L : List Nat) →
      Typing C ((x, Tm A) :: D5) ((x, q, Tm A) :: G1) ( open_tm_wrt_tm a (a_Var_f x) ) ( open_tm_wrt_tm B (a_Var_f x) ) ) →
      Typing C D5 G2 A a_Type →
      Typing C D5 G1 (a_Lam q A a) (a_Pi q A B)
  | T_app : Typing C D5 G1 a (a_Pi q A B) →
      Typing C D5 G2 b A →
      Typing C D5 (ctx_plus G1 (ctx_mul q G2 ) ) (a_App a b) (open_tm_wrt_tm B b )
  | T_conv : Typing C D5 G1 a A →
      Typing C D5 G2 B a_Type →
      C.Beta A B →
      Typing C D5 G1 a B
  | T_unit : Typing C [] [] a_TmUnit a_TyUnit
  | T_Unit : Typing C [] [] a_TyUnit a_Type
  | T_UnitE : Typing C D5 G1 a a_TyUnit →
      B1 = (open_tm_wrt_tm B a_TmUnit ) →
      Typing C D5 G2 b B1 →
      ( ∀ y , y ∉ (L : List Nat) →
      Typing C ((y, Tm a_TyUnit) :: D5) ((y, r, Tm a_TyUnit) :: G3) ( open_tm_wrt_tm B (a_Var_f y) ) a_Type ) →
      Typing C D5 (ctx_plus G1 G2 ) (a_letunitB a b ( (a_Lam r a_TyUnit B) ) ) (open_tm_wrt_tm B a )
  | T_Box : Typing C D5 G A a_Type →
      Typing C D5 G (a_Box q A) a_Type
  | T_box : Typing C D5 G a A →
      Typing C D5 (ctx_mul q G ) (a_box q a) (a_Box q A)
  | T_letbox : Typing C D5 G1 a (a_Box q A) →
      ( ∀ x , x ∉ (L : List Nat) →
      Typing C ((x, Tm A) :: D5) ((x, q, Tm A) :: G2) ( open_tm_wrt_tm b (a_Var_f x) ) (open_tm_wrt_tm B (a_box q (a_Var_f x)) ) ) →
      ( ∀ y , y ∉ (L : List Nat) →
      Typing C ((y, Tm (a_Box q A)) :: D5) ((y, r, Tm (a_Box q A)) :: G3) ( open_tm_wrt_tm B (a_Var_f y) ) a_Type ) →
      Typing C D5 (ctx_plus G1 G2 ) (a_LetBoxB a b ( (a_Lam r (a_Box q A) B) ) ) (open_tm_wrt_tm B a )
  | T_sum : Typing C D5 G1 A1 a_Type →
      Typing C D5 G2 A2 a_Type →
      Typing C D5 (ctx_plus G1 G2 ) (a_Sum A1 A2) a_Type
  | T_inj1 : Typing C D5 G a A1 →
      Typing C D5 G1 A2 a_Type →
      Typing C D5 G (a_Inj1 a) (a_Sum A1 A2)
  | T_inj2 : Typing C D5 G a A2 →
      Typing C D5 G1 A1 a_Type →
      Typing C D5 G (a_Inj2 a) (a_Sum A1 A2)
  | T_case : ( S.le S.lin q = true ) →
      Typing C D5 G1 a (a_Sum A1 A2) →
      ( ∀ x , x ∉ (L : List Nat) →
      ( open_tm_wrt_tm B1 (a_Var_f x) ) = (open_tm_wrt_tm B (a_Inj1 (a_Var_f x)) ) ) →
      ( ∀ x , x ∉ (L : List Nat) →
      ( open_tm_wrt_tm B2 (a_Var_f x) ) = (open_tm_wrt_tm B (a_Inj2 (a_Var_f x)) ) ) →
      Typing C D5 G2 b1 (a_Pi q A1 B1) →
      Typing C D5 G2 b2 (a_Pi q A2 B2) →
      ( ∀ y , y ∉ (L : List Nat) →
      Typing C ((y, Tm (a_Sum A1 A2)) :: D5) ((y, r, Tm (a_Sum A1 A2)) :: G3) ( open_tm_wrt_tm B (a_Var_f y) ) a_Type ) →
      Typing C D5 (ctx_plus (ctx_mul q G1 ) G2 ) (a_Case q a b1 b2 ( (a_Lam r (a_Sum A1 A2) B) ) ) (open_tm_wrt_tm B a )
  | T_Sigma : Typing C D5 G1 A a_Type →
      ( ∀ x , x ∉ (L : List Nat) →
      Typing C ((x, Tm A) :: D5) ((x, r, Tm A) :: G2) ( open_tm_wrt_tm B (a_Var_f x) ) a_Type ) →
      Typing C D5 (ctx_plus G1 G2 ) (a_Sigma q A B) a_Type
  | T_Tensor : Typing C D5 G1 a A →
      Typing C D5 G2 b (open_tm_wrt_tm B a ) →
      ( ∀ x , x ∉ (L : List Nat) →
      Typing C ((x, Tm A) :: D5) ((x, r, Tm A) :: G3) ( open_tm_wrt_tm B (a_Var_f x) ) a_Type ) →
      Typing C D5 (ctx_plus (ctx_mul q G1 ) G2 ) (a_Tensor a b) (a_Sigma q A B)
  | T_Spread : A = (a_Sigma q A1 A2) →
      Typing C D5 G1 a A →
      ( ∀ x , x ∉ (L : List Nat) →
      ∀ y, y ∉ (x :: L) →
      Typing C ((x, Tm A1) :: D5) ((x, q, Tm A1) :: G2) (open_tm_wrt_tm b (a_Var_f x)) (a_Pi S.lin (open_tm_wrt_tm A2 (a_Var_f x)) (close_tm_wrt_tm y (open_tm_wrt_tm B (a_Tensor (a_Var_f x) (a_Var_f y)))))) →
      ( ∀ y , y ∉ (L : List Nat) →
      Typing C ((y, Tm A) :: D5) ((y, r, Tm A) :: G3) (open_tm_wrt_tm B (a_Var_f y)) a_Type) →
      Typing C D5 (ctx_plus G1 G2) (a_Spread a b (a_Lam r A B)) (open_tm_wrt_tm B a)

theorem preservation {S : Usage} (C : Conversion S) : ∀ d g a A, Typing C d g a A → ∀ a', Step a a' → Typing C d g a' A := by sorry

theorem progress {S : Usage} (C : Conversion S) : ∀ a A, Typing C [] [] a A → value a ∨ ∃ a', Step a a' := by sorry

end GraD
