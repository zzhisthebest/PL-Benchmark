import Terms
import Types
namespace FOmegaEq
open Kind
inductive Entails : {D : Ctx} → List (Con D) → Con D → Prop where
  | ax : p ∈ P → Entails P p
  | var : Entails P (.eqn (.var x h) (.var x h'))
  | lam {D : Ctx} {j k : Kind} {a b : Ty (ext D j) k} {P : List (Con D)} : Entails (P.map (shiftC j)) (.eqn a b) → Entails P (.eqn (.lam a) (.lam b))
  | app : Entails P (.eqn a b) → Entails P (.eqn s t) → Entails P (.eqn (.app a s) (.app b t))
  | ctor : Entails P (.eqn (.ctor c) (.ctor c))
  | carr : Entails P (.eqn a b) → Entails P (.eqn (.carr p a) (.carr p b))
  | cprod : Entails P (.eqn a b) → Entails P (.eqn (.cprod p a) (.cprod p b))
  | symm : Entails P (.eqn a b) → Entails P (.eqn b a)
  | trans : Entails P (.eqn a b) → Entails P (.eqn b c) → Entails P (.eqn a c)
  | eta (t : Ty D (arr j k)) : Entails P (.eqn t (.lam (.app (shift j t) (.var none rfl))))
  | beta : Entails P (.eqn (.app (.lam t) s) (substT t s))
  | appInjR : tctd a c → tctd b c → Entails P (.eqn (.app a s) (.app b t)) → Entails P (.eqn s t)
  | appInjL : tctd a c → tctd b c → Entails P (.eqn (.app a s) (.app b t)) → Entails P (.eqn a b)
  | carrInjR : Entails P (.eqn (.carr p a) (.carr q b)) → Entails P (.eqn a b)
  | cprodInjR : Entails P (.eqn (.cprod p a) (.cprod q b)) → Entails P (.eqn a b)
  | cprodInjL : Entails P (.eqn (.cprod p a) (.cprod q b)) → Entails P p → Entails P q
  | carrInjL : Entails P (.eqn (.carr p a) (.carr q b)) → Entails P p → Entails P q
mutual
inductive typing_expr : {V : Type} → {D : Ctx} → List (Con D) → (V → Ty D star) → Expr V → Ty D star → Prop where
  | val : typing_val P G v t → typing_expr P G (.e_val v) t
  | bind : typing_expr P G e a → typing_expr P (extend G a) f b → typing_expr P G (.e_bind e f) b
  | conv : Entails P (.eqn s t) → typing_expr P G e s → typing_expr P G e t
  | app : typing_val P G f (arrowT a b) → typing_val P G v a → typing_expr P G (.e_app f v) b
  | tapp : typing_val P G v (allT t) → typing_expr P G (.e_tapp v) (substT t s)
  | projL : typing_val P G v (prodT a b) → typing_expr P G (.e_proj .L v) a
  | projR : typing_val P G v (prodT a b) → typing_expr P G (.e_proj .R v) b
  | abort : typing_val P G v (.ctor .void) → typing_expr P G (.e_abort v) t
  | caseE : typing_expr P (extend G a) e t → typing_expr P (extend G b) f t → typing_val P G v (sumT a b) → typing_expr P G (.e_case v e f) t
  | unpack {D : Ctx} {s : Ty D star} {k : Kind} {t : Ty (ext D k) star} {V : Type} {P : List (Con D)} {G : V → Ty D star} {e : Expr (Option V)} {v : Value V} : typing_val P G v (exT t) → typing_expr (P.map (shiftC k)) (extend (fun x => shift k (G x)) t) e (shift k s) → typing_expr P G (.e_unpack v e) s
  | unroll : rel_app (fixT body) (substT body (fixT body)) a b → typing_val P G v a → typing_expr P G (.e_unroll v) b
  | cabort : Entails P p → tdiscr p → typing_expr P G .e_cabort t
  | capp : Entails P p → typing_val P G v (.carr p t) → typing_expr P G (.e_capp v) t
  | lwith : typing_val P G v (.cprod p s) → typing_expr (p::P) (extend G s) e t → typing_expr P G (.e_lwith v e) t
inductive typing_val : {V : Type} → {D : Ctx} → List (Con D) → (V → Ty D star) → Value V → Ty D star → Prop where
  | var : G x = t → typing_val P G (.v_var x) t
  | conv : Entails P (.eqn s t) → typing_val P G v s → typing_val P G v t
  | unit : typing_val P G .v_unit (.ctor .unit)
  | lam : typing_expr P (extend G a) e b → typing_val P G (.v_lam e) (arrowT a b)
  | pair : typing_val P G v a → typing_val P G w b → typing_val P G (.v_pair v w) (prodT a b)
  | injL : typing_val P G v a → typing_val P G (.v_inj .L v) (sumT a b)
  | injR : typing_val P G v b → typing_val P G (.v_inj .R v) (sumT a b)
  | tlam {D : Ctx} {k : Kind} {t : Ty (ext D k) star} {V : Type} {P : List (Con D)} {G : V → Ty D star} {e : Expr V} : typing_expr (P.map (shiftC k)) (fun x => shift k (G x)) e t → typing_val P G (.v_tlam e) (allT t)
  | pack : typing_val P G v (substT t s) → typing_val P G (.v_pack v) (exT t)
  | roll : rel_app (fixT body) (substT body (fixT body)) a b → typing_val P G v b → typing_val P G (.v_roll v) a
  | lamC : typing_expr (p::P) G e t → typing_val P G (.v_lamC e) (.carr p t)
  | withC : typing_val P G v t → Entails P p → typing_val P G (.v_withC v) (.cprod p t)
  | fixV : typing_expr P (extend (extend G (arrowT a b)) a) e b → typing_val P G (.v_fix e) (arrowT a b)
end

theorem soundness (e : Expr Empty) (τ : Ty mt star) (HT : typing_expr [] Empty.elim e τ) : safe e := by sorry

end FOmegaEq
