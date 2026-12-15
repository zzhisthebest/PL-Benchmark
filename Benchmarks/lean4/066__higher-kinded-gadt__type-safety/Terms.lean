namespace FOmegaEq

inductive Ax where | L | R

def extend {A : Type} {B : Type u} (f : A → B) (v : B) : Option A → B
  | none => v
  | some x => f x

mutual
inductive Value : Type → Type 1 where
  | v_var : V → Value V
  | v_unit : Value V
  | v_lam : Expr (Option V) → Value V
  | v_pair : Value V → Value V → Value V
  | v_inj : Ax → Value V → Value V
  | v_tlam : Expr V → Value V
  | v_pack : Value V → Value V
  | v_roll : Value V → Value V
  | v_lamC : Expr V → Value V
  | v_withC : Value V → Value V
  | v_fix : Expr (Option (Option V)) → Value V
inductive Expr : Type → Type 1 where
  | e_val : Value V → Expr V
  | e_bind : Expr V → Expr (Option V) → Expr V
  | e_app : Value V → Value V → Expr V
  | e_tapp : Value V → Expr V
  | e_proj : Ax → Value V → Expr V
  | e_abort : Value V → Expr V
  | e_case : Value V → Expr (Option V) → Expr (Option V) → Expr V
  | e_unpack : Value V → Expr (Option V) → Expr V
  | e_unroll : Value V → Expr V
  | e_cabort : Expr V
  | e_capp : Value V → Expr V
  | e_lwith : Value V → Expr (Option V) → Expr V
end

open Value Expr

mutual
def mapV {A B : Type} (f : A → B) : Value A → Value B
  | v_var x0 => v_var (f x0)
  | v_unit => v_unit
  | v_lam x0 => v_lam (mapE (Option.map f) x0)
  | v_pair x0 x1 => v_pair (mapV f x0) (mapV f x1)
  | v_inj x0 x1 => v_inj x0 (mapV f x1)
  | v_tlam x0 => v_tlam (mapE f x0)
  | v_pack x0 => v_pack (mapV f x0)
  | v_roll x0 => v_roll (mapV f x0)
  | v_lamC x0 => v_lamC (mapE f x0)
  | v_withC x0 => v_withC (mapV f x0)
  | v_fix x0 => v_fix (mapE (Option.map (Option.map f)) x0)
def mapE {A B : Type} (f : A → B) : Expr A → Expr B
  | e_val x0 => e_val (mapV f x0)
  | e_bind x0 x1 => e_bind (mapE f x0) (mapE (Option.map f) x1)
  | e_app x0 x1 => e_app (mapV f x0) (mapV f x1)
  | e_tapp x0 => e_tapp (mapV f x0)
  | e_proj x0 x1 => e_proj x0 (mapV f x1)
  | e_abort x0 => e_abort (mapV f x0)
  | e_case x0 x1 x2 => e_case (mapV f x0) (mapE (Option.map f) x1) (mapE (Option.map f) x2)
  | e_unpack x0 x1 => e_unpack (mapV f x0) (mapE (Option.map f) x1)
  | e_unroll x0 => e_unroll (mapV f x0)
  | e_cabort => e_cabort
  | e_capp x0 => e_capp (mapV f x0)
  | e_lwith x0 x1 => e_lwith (mapV f x0) (mapE (Option.map f) x1)
end

def liftBind (f : A → Value B) : Option A → Value (Option B)
  | none => v_var none
  | some x => mapV some (f x)

mutual
def bindV {A B : Type} (f : A → Value B) : Value A → Value B
  | v_var x0 => f x0
  | v_unit => v_unit
  | v_lam x0 => v_lam (bindE (liftBind f) x0)
  | v_pair x0 x1 => v_pair (bindV f x0) (bindV f x1)
  | v_inj x0 x1 => v_inj x0 (bindV f x1)
  | v_tlam x0 => v_tlam (bindE f x0)
  | v_pack x0 => v_pack (bindV f x0)
  | v_roll x0 => v_roll (bindV f x0)
  | v_lamC x0 => v_lamC (bindE f x0)
  | v_withC x0 => v_withC (bindV f x0)
  | v_fix x0 => v_fix (bindE (liftBind (liftBind f)) x0)
def bindE {A B : Type} (f : A → Value B) : Expr A → Expr B
  | e_val x0 => e_val (bindV f x0)
  | e_bind x0 x1 => e_bind (bindE f x0) (bindE (liftBind f) x1)
  | e_app x0 x1 => e_app (bindV f x0) (bindV f x1)
  | e_tapp x0 => e_tapp (bindV f x0)
  | e_proj x0 x1 => e_proj x0 (bindV f x1)
  | e_abort x0 => e_abort (bindV f x0)
  | e_case x0 x1 x2 => e_case (bindV f x0) (bindE (liftBind f) x1) (bindE (liftBind f) x2)
  | e_unpack x0 x1 => e_unpack (bindV f x0) (bindE (liftBind f) x1)
  | e_unroll x0 => e_unroll (bindV f x0)
  | e_cabort => e_cabort
  | e_capp x0 => e_capp (bindV f x0)
  | e_lwith x0 x1 => e_lwith (bindV f x0) (bindE (liftBind f) x1)
end

def substE (e : Expr (Option V)) (v : Value V) := bindE (extend v_var v) e
inductive head_step : Expr Empty → Expr Empty → Prop where
  | LamBetaRec : head_step (e_app (v_fix e) v) (substE (substE e (mapV some v)) (v_fix e))
  | LamBetaE : head_step (e_app (v_lam e) v) (substE e v)
  | LamBetaT : head_step (e_tapp (v_tlam e)) e
  | LamBetaC : head_step (e_capp (v_lamC e)) e
  | ProjLE : head_step (e_proj .L (v_pair v1 v2)) (e_val v1)
  | ProjRE : head_step (e_proj .R (v_pair v1 v2)) (e_val v2)
  | CaseLE : head_step (e_case (v_inj .L v) e1 e2) (substE e1 v)
  | CaseRE : head_step (e_case (v_inj .R v) e1 e2) (substE e2 v)
  | UnpackE : head_step (e_unpack (v_pack v) e) (substE e v)
  | UnrollE : head_step (e_unroll (v_roll v)) (e_val v)
  | WithE : head_step (e_lwith (v_withC v) e) (substE e v)
  | BindE : head_step (e_bind (e_val v) e') (substE e' v)
  | BindE' : head_step e' e'' → head_step (e_bind e' e) (e_bind e'' e)
inductive step : Expr Empty → Expr Empty → Prop where
  | refl : step e e
  | next : head_step e e' → step e' e'' → step e e''
def safe (e : Expr Empty) := ∀ e', step e e' → (∃ v, e' = e_val v) ∨ ∃ e'', head_step e' e''

end FOmegaEq
