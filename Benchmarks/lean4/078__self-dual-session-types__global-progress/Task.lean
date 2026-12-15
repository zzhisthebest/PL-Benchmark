namespace LambdaBar

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
abbrev NameBytes := List UInt8

axiom excludedMiddle (P : Prop) : P ∨ ¬P
mutual
inductive Expr where
  | val : Val → Expr
  | var : NameBytes → Expr
  | lam : NameBytes → Expr → Expr
  | app : Expr → Expr → Expr
  | unit : Expr
  | pair : Expr → Expr → Expr
  | letPair : Expr → Expr → Expr
  | inj : Nat → Expr → Expr
  | matchSum (n : Nat) : Expr → (Fin n → Expr) → Expr
  | fork : Expr → Expr
inductive Val where
  | lam : NameBytes → Expr → Val
  | unit : Val
  | pair : Val → Val → Val
  | inj : Nat → Val → Val
  | barrier : Nat → Val
end

inductive Lin where | lin | unr
-- A possibly infinite type is observed along finite paths. Invalid edges
-- and all their descendants carry the canonical dummy label.
inductive Tag where | fn : Lin → Tag | unit | pair | sum : Nat → Tag
def Tag.arity : Tag → Nat
  | .fn _ | .pair => 2
  | .unit => 0
  | .sum n => n

structure Ty where
  atPath : List Nat → Tag
  valid : ∀ p i tail, (atPath p).arity ≤ i → atPath (p ++ i :: tail) = .unit

def node (a : Tag) (ts : Fin a.arity → Ty) : Ty where
  atPath := fun
    | [] => a
    | i :: rest => if h : i < a.arity then (ts ⟨i,h⟩).atPath rest else .unit
  valid := by
    intro p i tail
    cases p with
    | nil =>
      intro ge
      exact dif_neg (Nat.not_lt_of_ge ge)
    | cons j p =>
      change (if h : j < a.arity then (ts ⟨j,h⟩).atPath p else .unit).arity ≤ i →
        (if h : j < a.arity then (ts ⟨j,h⟩).atPath (p ++ i :: tail) else .unit) = .unit
      by_cases h : j < a.arity
      · rw [dif_pos h, dif_pos h]
        exact (ts ⟨j,h⟩).valid p i tail
      · intro _
        exact dif_neg h

def binary (A B : Ty) (i : Fin 2) : Ty := if i.val = 0 then A else B
def funT (l : Lin) (A B : Ty) := node (.fn l) (binary A B)
def unitT := node .unit (fun i => nomatch i)
def pairT (A B : Ty) := node .pair (binary A B)
def sumT (n : Nat) (ts : Fin n → Ty) := node (.sum n) ts

inductive UnrF (R : Ty → Prop) : Ty → Prop where
  | fn : UnrF R (funT .unr A B)
  | unit : UnrF R unitT
  | pair : R A → R B → UnrF R (pairT A B)
  | sum (n : Nat) (ts : Fin n → Ty) : (∀ i, R (ts i)) → UnrF R (sumT n ts)
-- Greatest fixed point of the four source rules.
def Unr (t : Ty) := ∃ R : Ty → Prop, R t ∧ ∀ a, R a → UnrF R a

structure Map (K V : Type) where
  get : K → Option V
  finite : ∃ keys : List K, ∀ k, get k ≠ none → k ∈ keys
def empty : Map K V := ⟨fun _ => none, ⟨[], fun _ h => False.elim (h rfl)⟩⟩
def insert [DecidableEq K] (k : K) (v : V) (m : Map K V) : Map K V where
  get i := if i = k then some v else m.get i
  finite := by
    obtain ⟨l,h⟩ := m.finite
    refine ⟨k::l, ?_⟩
    intro i hi
    by_cases e : i = k
    · subst i
      exact List.Mem.head _
    · exact List.mem_cons_of_mem _ (h i (by rwa [if_neg e] at hi))
def unionM (a b : Map K V) : Map K V where
  get i := (a.get i).or (b.get i)
  finite := by
    obtain ⟨l,h⟩ := a.finite
    obtain ⟨r,h'⟩ := b.finite
    refine ⟨l++r, ?_⟩
    intro i hi
    cases e : a.get i with
    | none => exact List.mem_append_right _ (h' i (by rw [e] at hi; exact hi))
    | some x => exact List.mem_append_left _ (h i (fun he => by rw [e] at he; contradiction))


abbrev Env := Map NameBytes Ty
def envUnr (g : Env) := ∀ x t, g.get x = some t → Unr t
def disj (a b : Env) := ∀ i t u, a.get i = some t → b.get i = some u → t = u ∧ Unr t
def splitEnv (g a b : Env) := g = unionM a b ∧ disj a b
def bindEnv (g' : Env) (x : NameBytes) (t : Ty) (g : Env) :=
  g' = insert x t g ∧ ∀ u, g.get x = some u → Unr u
def varEnv (g : Env) (x : NameBytes) (t : Ty) := ∃ g', g = insert x t g' ∧ envUnr g'
inductive Typed : Env → Expr → Ty → Prop where
  | Var_typed :
    varEnv Γ x t →
    Typed Γ (Expr.var x) t
  | Fun_typed :
    bindEnv Γ' x t1 Γ →
    (l = Lin.unr → envUnr Γ) →
    Typed Γ' e t2 →
    Typed Γ (Expr.lam x e) (funT l t1 t2)
  | App_typed :
    splitEnv Γ Γ1 Γ2 →
    Typed Γ1 e1 (funT l t1 t2) →
    Typed Γ2 e2 t1 →
    Typed Γ (Expr.app e1 e2) t2
  | Unit_typed :
    envUnr Γ →
    Typed Γ Expr.unit unitT
  | Pair_typed :
    splitEnv Γ Γ1 Γ2 →
    Typed Γ1 e1 t1 →
    Typed Γ2 e2 t2 →
    Typed Γ (Expr.pair e1 e2) (pairT t1 t2)
  | LetPair_typed :
    splitEnv Γ Γ1 Γ2 →
    Typed Γ1 e1 (pairT t1 t2) →
    Typed Γ2 e2 (funT Lin.lin t1 (funT Lin.lin t2 t)) →
    Typed Γ (Expr.letPair e1 e2) t
  | Sum_typed (n : Nat) (ts : Fin n → Ty) (i : Fin n) :
    Typed Γ e (ts i) →
    Typed Γ (Expr.inj i e) (sumT n ts)
  | MatchSumN_typed (n : Nat) (ts : Fin n → Ty) (es : Fin n → Expr) :
    splitEnv Γ Γ1 Γ2 →
    (n = 0 → envUnr Γ2) →
    Typed Γ1 e (sumT n ts) →
    (∀ i, Typed Γ2 (es i) (funT Lin.lin (ts i) t)) →
    Typed Γ (Expr.matchSum n e es) t

  | Fork_typed :
    Typed Γ e (funT Lin.lin (funT Lin.lin t2 t1) unitT) →
    Typed Γ (Expr.fork e) (funT Lin.lin t1 t2)

def subst (x : NameBytes) (a : Val) : Expr → Expr
  | Expr.val v => Expr.val v
  | Expr.var x' => if x = x' then Expr.val a else Expr.var x'
  | Expr.lam x' e => Expr.lam x' (if x = x' then e else subst x a e)
  | Expr.app e1 e2 => Expr.app (subst x a e1) (subst x a e2)
  | Expr.unit => Expr.unit
  | Expr.pair e1 e2 => Expr.pair (subst x a e1) (subst x a e2)
  | Expr.letPair e1 e2 => Expr.letPair (subst x a e1) (subst x a e2)
  | Expr.inj n e => Expr.inj n (subst x a e)
  | Expr.matchSum n e1 e2 => Expr.matchSum n (subst x a e1) (fun i => subst x a (e2 i))
  | Expr.fork e => Expr.fork (subst x a e)
inductive PureStep : Expr → Expr → Prop where
  | Fun_step :
    PureStep (Expr.lam x e) (Expr.val <| Val.lam x e)
  | App_step :
    PureStep (Expr.app (Expr.val <| Val.lam x e) (Expr.val a)) (subst x a e)
  | Unit_step :
    PureStep Expr.unit (Expr.val <| Val.unit)
  | Pair_step :
    PureStep (Expr.pair (Expr.val v1) (Expr.val v2)) (Expr.val <| Val.pair v1 v2)
  | LetPair_step :
    PureStep (Expr.letPair (Expr.val <| Val.pair v1 v2) e) (Expr.app (Expr.app e (Expr.val v1)) (Expr.val v2))
  | Sum_step :
    PureStep (Expr.inj n (Expr.val v)) (Expr.val <| Val.inj n v)
  | MatchSum_step (n : Nat) (i : Fin n) (es : Fin n → Expr) :
    PureStep (Expr.matchSum n (Expr.val <| Val.inj i v) es) (Expr.app (es i) (Expr.val v))

inductive Ctx1 : (Expr → Expr) → Prop where
  | Ctx_App_l : Ctx1 (fun x => Expr.app x (Expr.val v))
  | Ctx_App_r : Ctx1 (fun x => Expr.app e x)
  | Ctx_Pair_l : Ctx1 (fun x => Expr.pair x e)
  | Ctx_Pair_r : Ctx1 (fun x => Expr.pair e x)
  | Ctx_LetPair : Ctx1 (fun x => Expr.letPair x e)
  | Ctx_Sum : Ctx1 (fun x => Expr.inj i x)
  | Ctx_MatchSum : Ctx1 (fun x => Expr.matchSum n x es)
  | Ctx_ForkBarrier : Ctx1 (fun x => Expr.fork x)
inductive Ctx : (Expr → Expr) → Prop where
  | Ctx_id : Ctx id
  | Ctx_comp : Ctx1 k1 → Ctx k2 → Ctx (k1 ∘ k2)

inductive Obj where | thread : Expr → Obj | barrier
abbrev Cfg := Map Nat Obj
inductive LocalStep : Nat → Cfg → Cfg → Prop where
  | Pure_step :
    Ctx k → PureStep e e' →
    LocalStep i (insert i (Obj.thread (k e)) empty) (insert i (Obj.thread (k e')) empty)
  | Exit_step :
    LocalStep i (insert i (Obj.thread (Expr.val v)) empty) empty

  | Fork_step :
    i ≠ j → i ≠ n → j ≠ n → Ctx k →
    LocalStep i (insert i (Obj.thread (k (Expr.fork (Expr.val v)))) empty)
                 (insert i (Obj.thread (k (Expr.val <| Val.barrier n))) (insert j (Obj.thread (Expr.app (Expr.val v) (Expr.val <| Val.barrier n))) (insert n (Obj.barrier) empty)))
  | Sync_step :
    i ≠ j → i ≠ n → j ≠ n → Ctx k1 → Ctx k2 →
    LocalStep n (insert i (Obj.thread (k1 (Expr.app (Expr.val <| Val.barrier n) (Expr.val v1)))) (insert j (Obj.thread (k2 (Expr.app (Expr.val <| Val.barrier n) (Expr.val v2)))) (insert n (Obj.barrier) empty)))
                 (insert i (Obj.thread (k1 <| Expr.val v2)) (insert j (Obj.thread (k2 <| Expr.val v1)) empty))

def apart (a b : Cfg) := ∀ i x y, a.get i = some x → b.get i = some y → False
inductive Step : Nat → Cfg → Cfg → Prop where
  | frame : apart a f → apart b f → LocalStep i a b → Step i (unionM a f) (unionM b f)
inductive Steps : Cfg → Cfg → Prop where
  | refl : Steps a a
  | step : (∃ i, Step i a b) → Steps b c → Steps a c

def globalProgress (r : Cfg) := (∀ i, r.get i = none) ∨ ∃ i r', Step i r r'

theorem typed_global_progress (e : Expr) (r : Cfg) :
    Typed empty e unitT → Steps (insert 0 (.thread e) empty) r → globalProgress r := by
  sorry
end LambdaBar
