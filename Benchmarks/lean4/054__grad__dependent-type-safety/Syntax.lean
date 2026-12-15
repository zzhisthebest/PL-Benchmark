namespace GraD

structure Usage where
  Q : Type
  irr : Q
  lin : Q
  eqb : Q → Q → Bool
  le : Q → Q → Bool
  add : Q → Q → Q
  mul : Q → Q → Q
  decEq : DecidableEq Q
  eqb_eq : ∀ a b, eqb a b = true ↔ a = b
  add_zero_l : ∀ a, add irr a = a
  mul_zero_l : ∀ a, mul irr a = irr
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add a (add b c) = add (add a b) c
  mul_one_l : ∀ a, mul lin a = a
  mul_assoc : ∀ a b c, mul a (mul b c) = mul (mul a b) c
  distr_l : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero_r : ∀ a, mul a irr = irr
  mul_one_r : ∀ a, mul a lin = a
  distr_r : ∀ a b c, mul c (add a b) = add (mul c a) (mul c b)
  refl : ∀ a, le a a = true
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  le_add : ∀ a b c, le a b = true → le (add a c) (add b c) = true
  le_mul_r : ∀ a b c, le a b = true → le (mul a c) (mul b c) = true
  le_mul_l : ∀ a b c, le a b = true → le (mul c a) (mul c b) = true

inductive tm (S : Usage) where
  | a_TyUnit : tm S
  | a_TmUnit : tm S
  | a_letunitB : tm S → tm S → tm S → tm S
  | a_Pi : S.Q → tm S → tm S → tm S
  | a_Lam : S.Q → tm S → tm S → tm S
  | a_App : tm S → tm S → tm S
  | a_Box : S.Q → tm S → tm S
  | a_LetBoxB : tm S → tm S → tm S → tm S
  | a_Type : tm S
  | a_Var_b : Nat → tm S
  | a_Var_f : Nat → tm S
  | a_box : S.Q → tm S → tm S
  | a_Let : tm S → tm S → tm S
  | a_Sum : tm S → tm S → tm S
  | a_Inj1 : tm S → tm S
  | a_Inj2 : tm S → tm S
  | a_Case : S.Q → tm S → tm S → tm S → tm S → tm S
  | a_Sigma : S.Q → tm S → tm S → tm S
  | a_Tensor : tm S → tm S → tm S
  | a_Spread : tm S → tm S → tm S → tm S
open tm
variable {S : Usage}
inductive TermSort (S : Usage) where
  | Tm : tm S → TermSort S
abbrev D (S : Usage) := List (Nat × TermSort S)
abbrev Ctx (S : Usage) := List (Nat × S.Q × TermSort S)

def ctx_mul (q : S.Q) (g : Ctx S) : Ctx S :=
  g.map fun (x, p, a) => (x,S.mul q p,a)
def ctx_plus : Ctx S → Ctx S → Ctx S
  | (x,p,a)::gs, (_,q,_)::hs => (x,S.add p q,a) :: ctx_plus gs hs
  | [], _ => []
  | _::_, [] => []
termination_by structural g _ => g
inductive ctx_sub {S : Usage} : D S → Ctx S → Ctx S → Prop where
  | empty : ctx_sub [] [] []
  | cons : S.le p q = true → ctx_sub d g h → x ∉ d.map Prod.fst →
      ctx_sub ((x,a)::d) ((x,p,a)::g) ((x,q,a)::h)

def open_tm_wrt_tm_rec (k : Nat) (a5 : tm S) : tm S → tm S
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_letunitB a b B => a_letunitB (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b) (open_tm_wrt_tm_rec k a5 B)
  | a_Pi q A B => a_Pi q (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Nat.succ k) a5 B)
  | a_Lam q A a => a_Lam q (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Nat.succ k) a5 a)
  | a_App a b => a_App (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b)
  | a_Box q A => a_Box q (open_tm_wrt_tm_rec k a5 A)
  | a_LetBoxB a b B => a_LetBoxB (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec (Nat.succ k) a5 b) (open_tm_wrt_tm_rec k a5 B)
  | a_Type => a_Type
  | a_Var_b nat =>
      if nat < k then a_Var_b nat else if nat = k then a5 else a_Var_b (nat-1)
  | a_Var_f x => a_Var_f x
  | a_box q a => a_box q (open_tm_wrt_tm_rec k a5 a)
  | a_Let a b => a_Let (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec (Nat.succ k) a5 b)
  | a_Sum A1 A2 => a_Sum (open_tm_wrt_tm_rec k a5 A1) (open_tm_wrt_tm_rec k a5 A2)
  | a_Inj1 a => a_Inj1 (open_tm_wrt_tm_rec k a5 a)
  | a_Inj2 a => a_Inj2 (open_tm_wrt_tm_rec k a5 a)
  | a_Case q a b1 b2 B => a_Case q (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b1) (open_tm_wrt_tm_rec k a5 b2) (open_tm_wrt_tm_rec k a5 B)
  | a_Sigma q A B => a_Sigma q (open_tm_wrt_tm_rec k a5 A) (open_tm_wrt_tm_rec (Nat.succ k) a5 B)
  | a_Tensor a b => a_Tensor (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec k a5 b)
  | a_Spread a b B => a_Spread (open_tm_wrt_tm_rec k a5 a) (open_tm_wrt_tm_rec (Nat.succ k) a5 b) (open_tm_wrt_tm_rec k a5 B)

def fv_tm_tm  : tm S → List Nat
  | a_TyUnit => []
  | a_TmUnit => []
  | a_letunitB a b B => (fv_tm_tm a) ++ (fv_tm_tm b) ++ (fv_tm_tm B)
  | a_Pi q A B => (fv_tm_tm A) ++ (fv_tm_tm B)
  | a_Lam q A a => (fv_tm_tm A) ++ (fv_tm_tm a)
  | a_App a b => (fv_tm_tm a) ++ (fv_tm_tm b)
  | a_Box q A => (fv_tm_tm A)
  | a_LetBoxB a b B => (fv_tm_tm a) ++ (fv_tm_tm b) ++ (fv_tm_tm B)
  | a_Type => []
  | a_Var_b nat => []
  | a_Var_f x => [x]
  | a_box q a => (fv_tm_tm a)
  | a_Let a b => (fv_tm_tm a) ++ (fv_tm_tm b)
  | a_Sum A1 A2 => (fv_tm_tm A1) ++ (fv_tm_tm A2)
  | a_Inj1 a => (fv_tm_tm a)
  | a_Inj2 a => (fv_tm_tm a)
  | a_Case q a b1 b2 B => (fv_tm_tm a) ++ (fv_tm_tm b1) ++ (fv_tm_tm b2) ++ (fv_tm_tm B)
  | a_Sigma q A B => (fv_tm_tm A) ++ (fv_tm_tm B)
  | a_Tensor a b => (fv_tm_tm a) ++ (fv_tm_tm b)
  | a_Spread a b B => (fv_tm_tm a) ++ (fv_tm_tm b) ++ (fv_tm_tm B)

def subst_tm_tm (a5 : tm S) (x5 : Nat) : tm S → tm S
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_letunitB a b B => a_letunitB (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b) (subst_tm_tm a5 x5 B)
  | a_Pi q A B => a_Pi q (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 B)
  | a_Lam q A a => a_Lam q (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 a)
  | a_App a b => a_App (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b)
  | a_Box q A => a_Box q (subst_tm_tm a5 x5 A)
  | a_LetBoxB a b B => a_LetBoxB (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b) (subst_tm_tm a5 x5 B)
  | a_Type => a_Type
  | a_Var_b nat => a_Var_b nat
  | a_Var_f x => (if x = x5 then a5 else (a_Var_f x))
  | a_box q a => a_box q (subst_tm_tm a5 x5 a)
  | a_Let a b => a_Let (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b)
  | a_Sum A1 A2 => a_Sum (subst_tm_tm a5 x5 A1) (subst_tm_tm a5 x5 A2)
  | a_Inj1 a => a_Inj1 (subst_tm_tm a5 x5 a)
  | a_Inj2 a => a_Inj2 (subst_tm_tm a5 x5 a)
  | a_Case q a b1 b2 B => a_Case q (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b1) (subst_tm_tm a5 x5 b2) (subst_tm_tm a5 x5 B)
  | a_Sigma q A B => a_Sigma q (subst_tm_tm a5 x5 A) (subst_tm_tm a5 x5 B)
  | a_Tensor a b => a_Tensor (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b)
  | a_Spread a b B => a_Spread (subst_tm_tm a5 x5 a) (subst_tm_tm a5 x5 b) (subst_tm_tm a5 x5 B)

def close_tm_wrt_tm_rec (n1 x1 : Nat) : tm S → tm S
  | a_TyUnit => a_TyUnit
  | a_TmUnit => a_TmUnit
  | a_letunitB a2 b1 B1 => a_letunitB (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec n1 x1 b1) (close_tm_wrt_tm_rec n1 x1 B1)
  | a_Pi q1 A1 B1 => a_Pi q1 (close_tm_wrt_tm_rec n1 x1 A1) (close_tm_wrt_tm_rec (Nat.succ n1) x1 B1)
  | a_Lam q1 A1 a2 => a_Lam q1 (close_tm_wrt_tm_rec n1 x1 A1) (close_tm_wrt_tm_rec (Nat.succ n1) x1 a2)
  | a_App a2 b1 => a_App (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec n1 x1 b1)
  | a_Box q1 A1 => a_Box q1 (close_tm_wrt_tm_rec n1 x1 A1)
  | a_LetBoxB a2 b1 B1 => a_LetBoxB (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec (Nat.succ n1) x1 b1) (close_tm_wrt_tm_rec n1 x1 B1)
  | a_Type => a_Type
  | a_Var_f x2 => if (x1 == x2) then (a_Var_b n1) else (a_Var_f x2)
  | a_Var_b n2 => if (n2 < n1) then (a_Var_b n2) else (a_Var_b (Nat.succ n2))
  | a_box q1 a2 => a_box q1 (close_tm_wrt_tm_rec n1 x1 a2)
  | a_Let a2 b1 => a_Let (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec (Nat.succ n1) x1 b1)
  | a_Sum A1 A2 => a_Sum (close_tm_wrt_tm_rec n1 x1 A1) (close_tm_wrt_tm_rec n1 x1 A2)
  | a_Inj1 a2 => a_Inj1 (close_tm_wrt_tm_rec n1 x1 a2)
  | a_Inj2 a2 => a_Inj2 (close_tm_wrt_tm_rec n1 x1 a2)
  | a_Case q1 a2 b1 b2 B1 => a_Case q1 (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec n1 x1 b1) (close_tm_wrt_tm_rec n1 x1 b2) (close_tm_wrt_tm_rec n1 x1 B1)
  | a_Sigma q1 A1 B1 => a_Sigma q1 (close_tm_wrt_tm_rec n1 x1 A1) (close_tm_wrt_tm_rec (Nat.succ n1) x1 B1)
  | a_Tensor a2 b1 => a_Tensor (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec n1 x1 b1)
  | a_Spread a2 b1 B1 => a_Spread (close_tm_wrt_tm_rec n1 x1 a2) (close_tm_wrt_tm_rec (Nat.succ n1) x1 b1) (close_tm_wrt_tm_rec n1 x1 B1)

abbrev open_tm_wrt_tm (a b : tm S) := open_tm_wrt_tm_rec 0 b a
abbrev close_tm_wrt_tm (x : Nat) (a : tm S) := close_tm_wrt_tm_rec 0 x a

inductive lc_tm {S : Usage} : tm S → Prop where
  | lc_a_TyUnit : (lc_tm (S := S) a_TyUnit)
  | lc_a_TmUnit : (lc_tm (S := S) a_TmUnit)
  | lc_a_letunitB : (lc_tm (S := S) a) → (lc_tm (S := S) b) → (lc_tm (S := S) B) → (lc_tm (S := S) (a_letunitB a b B))
  | lc_a_Pi : (lc_tm (S := S) A) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm B (a_Var_f x) ) ) → (lc_tm (S := S) (a_Pi q A B))
  | lc_a_Lam : (lc_tm (S := S) A) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm a (a_Var_f x) ) ) → (lc_tm (S := S) (a_Lam q A a))
  | lc_a_App : (lc_tm (S := S) a) → (lc_tm (S := S) b) → (lc_tm (S := S) (a_App a b))
  | lc_a_Box : (lc_tm (S := S) A) → (lc_tm (S := S) (a_Box q A))
  | lc_a_LetBoxB : (lc_tm (S := S) a) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm b (a_Var_f x) ) ) → (lc_tm (S := S) B) → (lc_tm (S := S) (a_LetBoxB a b B))
  | lc_a_Type : (lc_tm (S := S) a_Type)
  | lc_a_Var_f : (lc_tm (S := S) (a_Var_f x))
  | lc_a_box : (lc_tm (S := S) a) → (lc_tm (S := S) (a_box q a))
  | lc_a_Let : (lc_tm (S := S) a) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm b (a_Var_f x) ) ) → (lc_tm (S := S) (a_Let a b))
  | lc_a_Sum : (lc_tm (S := S) A1) → (lc_tm (S := S) A2) → (lc_tm (S := S) (a_Sum A1 A2))
  | lc_a_Inj1 : (lc_tm (S := S) a) → (lc_tm (S := S) (a_Inj1 a))
  | lc_a_Inj2 : (lc_tm (S := S) a) → (lc_tm (S := S) (a_Inj2 a))
  | lc_a_Case : (lc_tm (S := S) a) → (lc_tm (S := S) b1) → (lc_tm (S := S) b2) → (lc_tm (S := S) B) → (lc_tm (S := S) (a_Case q a b1 b2 B))
  | lc_a_Sigma : (lc_tm (S := S) A) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm B (a_Var_f x) ) ) → (lc_tm (S := S) (a_Sigma q A B))
  | lc_a_Tensor : (lc_tm (S := S) a) → (lc_tm (S := S) b) → (lc_tm (S := S) (a_Tensor a b))
  | lc_a_Spread : (lc_tm (S := S) a) → ( ∀ x , lc_tm (S := S) ( open_tm_wrt_tm b (a_Var_f x) ) ) → (lc_tm (S := S) B) → (lc_tm (S := S) (a_Spread a b B))

inductive Step {S : Usage} : tm S → tm S → Prop where
  | S_AppCong : lc_tm b → Step (S := S) a a' → Step (S := S) (a_App a b) (a_App a' b)
  | S_Beta : lc_tm A → lc_tm (a_Lam q A a) → lc_tm b → Step (S := S) (a_App ( (a_Lam q A a) ) b) (open_tm_wrt_tm a b )
  | S_UnitCong : lc_tm b → lc_tm B → Step (S := S) a a' → Step (S := S) (a_letunitB a b B) (a_letunitB a' b B)
  | S_UnitBeta : lc_tm B → lc_tm b → Step (S := S) (a_letunitB a_TmUnit b B) b
  | S_BoxCong : lc_tm (a_LetBoxB a b B) → lc_tm B → Step (S := S) a a' → Step (S := S) (a_LetBoxB a b B) (a_LetBoxB a' b B)
  | S_BoxBeta : lc_tm (a_LetBoxB (a_box q a) b B) → lc_tm B → lc_tm a → Step (S := S) (a_LetBoxB (a_box q a) b B) (open_tm_wrt_tm b a )
  | S_CaseCong : lc_tm b1 → lc_tm b2 → lc_tm B → Step (S := S) a a' → Step (S := S) (a_Case q a b1 b2 B) (a_Case q a' b1 b2 B)
  | S_Case1Beta : lc_tm b2 → lc_tm B → lc_tm b1 → lc_tm a → Step (S := S) (a_Case q ( (a_Inj1 a) ) b1 b2 B) (a_App b1 a)
  | S_Case2Beta : lc_tm b1 → lc_tm B → lc_tm b2 → lc_tm a → Step (S := S) (a_Case q ( (a_Inj2 a) ) b1 b2 B) (a_App b2 a)
  | S_SpreadCong : lc_tm (a_Spread a b B) → lc_tm B → Step (S := S) a a' → Step (S := S) (a_Spread a b B) (a_Spread a' b B)
  | S_SpreadBeta : lc_tm (a_Spread (a_Tensor a0 a1) b B) → lc_tm B → lc_tm a0 → lc_tm a1 → Step (S := S) (a_Spread (a_Tensor a0 a1) b B) (a_App (open_tm_wrt_tm b a0 ) a1)
end GraD
