namespace LambdaBar

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g
abbrev NameBytes := List UInt8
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

structure Tree (Label : Type) (arity : Label → Nat) (dummy : Label) where
  atPath : List Nat → Label
  valid : ∀ p i tail, arity (atPath p) ≤ i → atPath (p ++ i :: tail) = dummy

def rootNode {arity : α → Nat} {d : α} (a : α) (ts : Fin (arity a) → Tree α arity d) :
    Tree α arity d where
  atPath := fun
    | [] => a
    | j :: rest => if h : j < arity a then (ts ⟨j,h⟩).atPath rest else d
  valid := by
    intro p i tail
    cases p with
    | nil =>
      intro ge
      exact dif_neg (Nat.not_lt_of_ge ge)
    | cons j p =>
      change arity (if h : j < arity a then _ else _) ≤ i →
        (if h : j < arity a then (ts ⟨j,h⟩).atPath (p ++ i :: tail) else d) = d
      by_cases h : j < arity a
      · rw [dif_pos h, dif_pos h]
        exact (ts ⟨j,h⟩).valid p i tail
      · intro _
        exact dif_neg h

def child (t : Tree α arity d) (i : Nat) : Tree α arity d :=
  ⟨fun p => t.atPath (i::p), fun p j tail => t.valid (i::p) j tail⟩
abbrev Ty := Tree Tag Tag.arity .unit
def node := @rootNode Tag Tag.arity Tag.unit

def binary (A B : Ty) (i : Fin 2) : Ty := if i.val = 0 then A else B
def funT (l : Lin) (A B : Ty) := node (.fn l) (binary A B)
def unitT := node .unit (fun i => nomatch i)
def pairT (A B : Ty) := node .pair (binary A B)
def sumT (n : Nat) (ts : Fin n → Ty) := node (.sum n) ts

inductive UnrLayer (P : Ty → Prop) : Ty → Prop where
  | fn : UnrLayer P (funT .unr A B)
  | unit : UnrLayer P unitT
  | pair : P A → P B → UnrLayer P (pairT A B)
  | sum (n : Nat) (ts : Fin n → Ty) : (∀ i, P (ts i)) → UnrLayer P (sumT n ts)

def Unr (t : Ty) := ∃ P : Ty → Prop, P t ∧ ∀ u, P u → UnrLayer P u

structure Map (K V : Type) where
  get : K → Option V
  finite : ∃ keys : List K, ∀ k, get k ≠ none → k ∈ keys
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


inductive SessionLabel where
  | send (n : Nat) (payload : Fin n → Ty)
  | recv (n : Nat) (payload : Fin n → Ty)
  | done
def SessionLabel.arity : SessionLabel → Nat
  | .send n _ | .recv n _ => n
  | .done => 0
abbrev Session := Tree SessionLabel SessionLabel.arity .done
def SendTB (n : Nat) (ts : Fin n → Ty) (σs : Fin n → Session) : Session :=
  rootNode (.send n ts) σs
def RecvTB (n : Nat) (ts : Fin n → Ty) (σs : Fin n → Session) : Session :=
  rootNode (.recv n ts) σs
def EndTB : Session := rootNode SessionLabel.done (fun i => nomatch i)
def SessionLabel.swap : SessionLabel → SessionLabel
  | .send n ts => .recv n ts
  | .recv n ts => .send n ts
  | .done => .done
def dual (σ : Session) : Session where
  atPath p := (σ.atPath p).swap
  valid := by
    intro p i tail h
    have same : (σ.atPath p).swap.arity = (σ.atPath p).arity := by
      cases σ.atPath p <;> rfl
    rw [same] at h
    rw [σ.valid p i tail h]
    rfl

-- One observation of the corecursive interpretation of session types.
inductive LState where
  | sess (σ : Session)
  | alternatives (n : Nat) (σs : Fin n → Session) (ts : Fin n → Ty)
  | branch (σ : Session) (t : Ty)
  | payload (t : Ty)
  | unit
def observeL : LState → (a : Tag) × (Fin a.arity → LState)
  | .unit => ⟨.unit, fun i => nomatch i⟩
  | .payload t => ⟨t.atPath [], fun i => .payload (child t i)⟩
  | .branch σ t => ⟨.pair, fun i => if i.val = 0 then .sess σ else .payload t⟩
  | .alternatives n ss ts => ⟨.sum n, fun i => .branch (ss i) (ts i)⟩
  | .sess σ =>
    match σ.atPath [] with
    | .done => ⟨.fn .lin, fun _ => .unit⟩
    | .send n ts => ⟨.fn .lin, fun i => if i.val = 0 then
        .alternatives n (fun j => dual (child σ j)) ts else .unit⟩
    | .recv n ts => ⟨.fn .lin, fun i => if i.val = 0 then .unit else
        .alternatives n (fun j => child σ j) ts⟩

def labelL (st : LState) : List Nat → Tag
  | [] => (observeL st).1
  | i::p => if h : i < (observeL st).1.arity then
      labelL ((observeL st).2 ⟨i,h⟩) p else .unit

def toL (σ : Session) : Ty where
  atPath := labelL (.sess σ)
  valid := by
    generalize LState.sess σ = st
    intro p
    induction p generalizing st with
    | nil =>
      intro i tail hi
      exact dif_neg (Nat.not_lt_of_ge hi)
    | cons j p ih =>
      intro i tail
      change (if h : j < (observeL st).1.arity then _ else Tag.unit).arity ≤ i →
        (if h : j < (observeL st).1.arity then
          labelL ((observeL st).2 ⟨j,h⟩) (p ++ i::tail) else .unit) = .unit
      by_cases h : j < (observeL st).1.arity
      · rw [dif_pos h, dif_pos h]
        apply ih
      · intro _
        exact dif_neg h

def SendB (e1 : Expr) (i : Nat) (e2 : Expr) : Expr :=
  .letPair (.pair e1 e2) (.lam [120] (.lam [121] (.fork (.lam [122]
    (.app (.var [120]) (.inj i (.pair (.var [122]) (.var [121]))))))))
def RecvB (e : Expr) := Expr.app e .unit
def ForkB := Expr.fork
def CloseB (e : Expr) := Expr.app e .unit

theorem ForkB_typed (Γ : Env) (σ : Session) (e : Expr) :
    Typed Γ e (funT .lin (toL (dual σ)) unitT) → Typed Γ (ForkB e) (toL σ) := by
  sorry
theorem SendB_typed (Γ Γ1 Γ2 : Env) (e1 e2 : Expr) (n : Nat)
    (ts : Fin n → Ty) (σs : Fin n → Session) (i : Fin n) :
    splitEnv Γ Γ1 Γ2 → Typed Γ1 e1 (toL (SendTB n ts σs)) → Typed Γ2 e2 (ts i) →
    Typed Γ (SendB e1 i e2) (toL (σs i)) := by
  sorry
theorem RecvB_typed (Γ : Env) (e : Expr) (n : Nat) (ts : Fin n → Ty) (σs : Fin n → Session) :
    Typed Γ e (toL (RecvTB n ts σs)) →
    Typed Γ (RecvB e) (sumT n (fun i => pairT (toL (σs i)) (ts i))) := by
  sorry
theorem CloseB_typed (Γ : Env) (e : Expr) :
    Typed Γ e (toL EndTB) → Typed Γ (CloseB e) unitT := by
  sorry

end LambdaBar
