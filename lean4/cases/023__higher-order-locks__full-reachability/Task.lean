namespace Locks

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
  | forkBarrier : Expr → Expr
  | newLock : Expr → Expr
  | forkLock : Expr → Expr → Expr
  | acquire : Expr → Expr
  | release : Expr → Expr → Expr
  | wait : Expr → Expr
  | drop : Expr → Expr
inductive Val where
  | lam : NameBytes → Expr → Val
  | unit : Val
  | pair : Val → Val → Val
  | inj : Nat → Val → Val
  | barrier : Nat → Val
  | lock : Nat → Val
end

inductive Lin where | lin | unr
inductive State where | opened | closed
inductive Owner where | owner | client
abbrev Cap := Owner × State
inductive SplitOwner : Owner → Owner → Owner → Prop where
  | left : SplitOwner .owner .client .owner
  | right : SplitOwner .owner .owner .client
  | neither : SplitOwner .client .client .client
inductive SplitState : State → State → State → Prop where
  | left : SplitState .opened .closed .opened
  | right : SplitState .opened .opened .closed
  | neither : SplitState .closed .closed .closed
def SplitCap (a b c : Cap) := SplitOwner a.1 b.1 c.1 ∧ SplitState a.2 b.2 c.2

-- A possibly infinite type is observed along finite paths. Invalid edges
-- and all their descendants carry the canonical dummy label.
inductive Tag where | fn : Lin → Tag | unit | pair | sum : Nat → Tag | lock : Cap → Tag
def Tag.arity : Tag → Nat
  | .fn _ | .pair => 2
  | .unit => 0
  | .sum n => n
  | .lock _ => 1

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
def lockT (c : Cap) (A : Ty) := node (.lock c) (fun _ => A)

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
    Typed Γ (Expr.forkBarrier e) (funT Lin.lin t1 t2)

  | NewLock_typed :
    Typed Γ e t →
    Typed Γ (Expr.newLock e) (lockT (Owner.owner,State.closed) t)
  | ForkLock_typed :
    splitEnv Γ Γ1 Γ2 →
    SplitCap l1 l2 l3 →
    Typed Γ1 e1 (lockT l1 t) →
    Typed Γ2 e2 (funT Lin.lin (lockT l2 t) unitT) →
    Typed Γ (Expr.forkLock e1 e2) (lockT l3 t)
  | Acquire_typed :
    Typed Γ e (lockT (lo,State.closed) t) →
    Typed Γ (Expr.acquire e) (pairT (lockT (lo,State.opened) t) t)
  | Release_typed :
    splitEnv Γ Γ1 Γ2 →
    Typed Γ1 e1 (lockT (lo,State.opened) t) →
    Typed Γ2 e2 t →
    Typed Γ (Expr.release e1 e2) (lockT (lo,State.closed) t)
  | Wait_typed :
    Typed Γ e (lockT (Owner.owner,State.closed) t) →
    Typed Γ (Expr.wait e) t
  | Drop_typed :
    Typed Γ e (lockT (Owner.client,State.closed) t) →
    Typed Γ (Expr.drop e) unitT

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
  | Expr.forkBarrier e => Expr.forkBarrier (subst x a e)
  | Expr.newLock e => Expr.newLock (subst x a e)
  | Expr.forkLock e1 e2 => Expr.forkLock (subst x a e1) (subst x a e2)
  | Expr.acquire e => Expr.acquire (subst x a e)
  | Expr.release e1 e2 => Expr.release (subst x a e1) (subst x a e2)
  | Expr.wait e => Expr.wait (subst x a e)
  | Expr.drop e => Expr.drop (subst x a e)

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
  | Ctx_App_l : Ctx1 (fun x => Expr.app x e)
  | Ctx_App_r : Ctx1 (fun x => Expr.app e x)
  | Ctx_Pair_l : Ctx1 (fun x => Expr.pair x e)
  | Ctx_Pair_r : Ctx1 (fun x => Expr.pair e x)
  | Ctx_LetPair : Ctx1 (fun x => Expr.letPair x e)
  | Ctx_Sum : Ctx1 (fun x => Expr.inj i x)
  | Ctx_MatchSum : Ctx1 (fun x => Expr.matchSum n x es)
  | Ctx_ForkBarrier : Ctx1 (fun x => Expr.forkBarrier x)
  | Ctx_NewLock : Ctx1 (fun x => Expr.newLock x)
  | Ctx_ForkLock_l : Ctx1 (fun x => Expr.forkLock x e)
  | Ctx_ForkLock_r : Ctx1 (fun x => Expr.forkLock e x)
  | Ctx_Acquire : Ctx1 (fun x => Expr.acquire x)
  | Ctx_Release_l : Ctx1 (fun x => Expr.release x e)
  | Ctx_Release_r : Ctx1 (fun x => Expr.release e x)
  | Ctx_Wait : Ctx1 (fun x => Expr.wait x)
  | Ctx_Drop : Ctx1 (fun x => Expr.drop x)

inductive Ctx : (Expr → Expr) → Prop where
  | Ctx_id : Ctx id
  | Ctx_comp : Ctx1 k1 → Ctx k2 → Ctx (k1 ∘ k2)

inductive Obj where | thread : Expr → Obj | barrier | lock : Nat → Option Val → Obj
abbrev Cfg := Map Nat Obj
inductive LocalStep : Nat → Cfg → Cfg → Prop where
  | Pure_step :
    Ctx k → PureStep e e' →
    LocalStep i (insert i (Obj.thread (k e)) empty) (insert i (Obj.thread (k e')) empty)
  | Exit_step :
    LocalStep i (insert i (Obj.thread (Expr.val Val.unit)) empty) empty

  | Fork_step :
    i ≠ j → i ≠ n → j ≠ n → Ctx k →
    LocalStep i (insert i (Obj.thread (k (Expr.forkBarrier (Expr.val v)))) empty)
                 (insert i (Obj.thread (k (Expr.val <| Val.barrier n))) (insert j (Obj.thread (Expr.app (Expr.val v) (Expr.val <| Val.barrier n))) (insert n (Obj.barrier) empty)))
  | Sync_step :
    i ≠ j → i ≠ n → j ≠ n → Ctx k1 → Ctx k2 →
    LocalStep n (insert i (Obj.thread (k1 (Expr.app (Expr.val <| Val.barrier n) (Expr.val v1)))) (insert j (Obj.thread (k2 (Expr.app (Expr.val <| Val.barrier n) (Expr.val v2)))) (insert n (Obj.barrier) empty)))
                 (insert i (Obj.thread (k1 <| Expr.val v2)) (insert j (Obj.thread (k2 <| Expr.val v1)) empty))

  | NewLock_step :
    i ≠ n → Ctx k →
    LocalStep i (insert i (Obj.thread (k (Expr.newLock (Expr.val v)))) empty)
                 (insert i (Obj.thread (k (Expr.val <| Val.lock n))) (insert n (Obj.lock 0 (some v)) empty))
  | ForkLock_step :
    i ≠ j → i ≠ n → j ≠ n → Ctx k →
    LocalStep n (insert i (Obj.thread (k (Expr.forkLock (Expr.val <| Val.lock n) (Expr.val v)))) (insert n (Obj.lock refcnt o) empty))
                 (insert i (Obj.thread (k (Expr.val <| Val.lock n))) (insert j (Obj.thread (Expr.app (Expr.val v) (Expr.val <| Val.lock n))) (insert n (Obj.lock (Nat.succ refcnt) o) empty)))
  | Acquire_step :
    i ≠ n → Ctx k →
    LocalStep n (insert i (Obj.thread (k (Expr.acquire (Expr.val <| Val.lock n)))) (insert n (Obj.lock refcnt (some v)) empty))
                 (insert i (Obj.thread (k (Expr.val <| Val.pair (Val.lock n) v))) (insert n (Obj.lock refcnt none) empty))
  | Release_step :
    i ≠ n → Ctx k →
    LocalStep n (insert i (Obj.thread (k (Expr.release (Expr.val <| Val.lock n) (Expr.val v)))) (insert n (Obj.lock refcnt none) empty))
                 (insert i (Obj.thread (k (Expr.val <| Val.lock n))) (insert n (Obj.lock refcnt (some v)) empty))
  | Wait_step :
    i ≠ n → Ctx k →
    LocalStep n (insert i (Obj.thread (k (Expr.wait (Expr.val <| Val.lock n)))) (insert n (Obj.lock 0 (some v)) empty))
                 (insert i (Obj.thread (k (Expr.val v))) empty)
  | Drop_step :
    i ≠ n → Ctx k →
    LocalStep n (insert i (Obj.thread (k (Expr.drop (Expr.val <| Val.lock n)))) (insert n (Obj.lock (Nat.succ refcnt) o) empty))
                 (insert i (Obj.thread (k (Expr.val <| Val.unit))) (insert n (Obj.lock refcnt o) empty))

def apart (a b : Cfg) := ∀ i x y, a.get i = some x → b.get i = some y → False
inductive Step : Nat → Cfg → Cfg → Prop where
  | frame : apart a f → apart b f → LocalStep i a b → Step i (unionM a f) (unionM b f)
inductive Steps : Cfg → Cfg → Prop where
  | refl : Steps a a
  | step : (∃ i, Step i a b) → Steps b c → Steps a c

mutual
def exprRef : Expr → Nat → Prop
  | .val v, j => valRef v j
  | .var _, _ => False
  | .lam _ e, j => exprRef e j
  | .app e f, j => exprRef e j ∨ exprRef f j
  | .unit, _ => False
  | .pair e f, j => exprRef e j ∨ exprRef f j
  | .letPair e f, j => exprRef e j ∨ exprRef f j
  | .inj _ e, j => exprRef e j
  | .matchSum _ e es, j => exprRef e j ∨ ∃ i, exprRef (es i) j
  | .forkBarrier e, j => exprRef e j
  | .newLock e, j => exprRef e j
  | .forkLock e f, j => exprRef e j ∨ exprRef f j
  | .acquire e, j => exprRef e j
  | .release e f, j => exprRef e j ∨ exprRef f j
  | .wait e, j => exprRef e j
  | .drop e, j => exprRef e j
def valRef : Val → Nat → Prop
  | .lam _ e, j => exprRef e j
  | .unit, _ => False
  | .pair v w, j => valRef v j ∨ valRef w j
  | .inj _ v, j => valRef v j
  | .barrier i, j => j = i
  | .lock i, j => j = i
end
def objRef : Obj → Nat → Prop
  | .thread e, j => exprRef e j
  | .barrier, _ => False
  | .lock _ none, _ => False
  | .lock _ (some v), j => valRef v j

inductive HeadWaiting : Expr → Nat → Prop where
  | barrier : HeadWaiting (.app (.val (.barrier j)) (.val v)) j
  | fork : HeadWaiting (.forkLock (.val (.lock j)) (.val v)) j
  | acquire : HeadWaiting (.acquire (.val (.lock j))) j
  | release : HeadWaiting (.release (.val (.lock j)) (.val v)) j
  | wait : HeadWaiting (.wait (.val (.lock j))) j
  | drop : HeadWaiting (.drop (.val (.lock j))) j
def exprWaiting (e : Expr) (j : Nat) := ∃ k e', Ctx k ∧ e = k e' ∧ HeadWaiting e' j
def waiting (r : Cfg) (i j : Nat) :=
  (∃ e, r.get i = some (.thread e) ∧ exprWaiting e j) ∨
  (∃ y, r.get j = some y ∧ objRef y i ∧ ∀ e, y = .thread e → ¬ exprWaiting e i)
inductive Reachable (r : Cfg) : Nat → Prop where
  | canStep : (∃ r', Step i r r') → Reachable r i
  | waitingFor : waiting r i j → Reachable r j → Reachable r i

def fullyReachable (r : Cfg) := ∀ i, r.get i = none ∨ Reachable r i

theorem typed_full_reachability (e : Expr) (r : Cfg) :
    Typed empty e unitT → Steps (insert 0 (.thread e) empty) r → fullyReachable r := by
  sorry
end Locks
