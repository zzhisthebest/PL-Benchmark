namespace GV

abbrev session := Nat
abbrev participant := Nat
abbrev endpoint := session × participant
abbrev Name := List UInt8

mutual
inductive val where
  | UnitV : val
  | NatV : Nat → val
  | PairV : val → val → val
  | InjV : Bool → val → val
  | InjNV : Nat → val → val
  | FunV : Name → expr → val
  | UFunV : Name → expr → val
  | ChanV : endpoint → (participant → participant) → val

inductive expr where
  | Val : val → expr
  | Var : Name → expr
  | Pair : expr → expr → expr
  | Inj : Bool → expr → expr
  | InjN : Nat → expr → expr
  | App : expr → expr → expr
  | UApp : expr → expr → expr
  | Lam : Name → expr → expr
  | ULam : Name → expr → expr
  | Send : participant → expr → Nat → expr → expr
  | Recv : participant → expr → expr
  | Let : Name → expr → expr → expr
  | LetUnit : expr → expr → expr
  | LetProd : Name → Name → expr → expr → expr
  | MatchVoid : expr → expr
  | MatchSum : expr → Name → expr → expr → expr
  | MatchSumN (n : Nat) : expr → (Fin n → expr) → expr
  | If : expr → expr → expr → expr
  | Spawn (n : Nat) : (Fin n → expr) → expr
  | Close : expr → expr
  | Relabel : (participant → participant) → expr → expr
end
open val expr

def subst (x:Name) (a:val) (e:expr) : expr :=
  match e with
  | Val _ => e
  | Var x' => if (x = x') then Val a else e
  | App e1 e2 => App (subst x a e1) (subst x a e2)
  | Inj b e1 => Inj b (subst x a e1)
  | Pair e1 e2 => Pair (subst x a e1) (subst x a e2)
  | UApp e1 e2 => UApp (subst x a e1) (subst x a e2)
  | Lam x' e1 => if (x = x') then e else Lam x' (subst x a e1)
  | ULam x' e1 => if (x = x') then e else ULam x' (subst x a e1)
  | Send p e1 i e2 => Send p (subst x a e1) i (subst x a e2)
  | Recv p e1 => Recv p (subst x a e1)
  | Let x' e1 e2 => Let x' (subst x a e1) (if (x = x') then e2 else subst x a e2)
  | LetUnit e1 e2 => LetUnit (subst x a e1) (subst x a e2)
  | LetProd x' y' e1 e2 =>
    LetProd x' y' (subst x a e1) (if (x = x' ∨ x = y') then e2 else subst x a e2)
  | MatchVoid e1 => MatchVoid (subst x a e1)
  | MatchSum e1 x' eL eR =>
    MatchSum (subst x a e1) x'
    (if (x = x') then eL else subst x a eL)
    (if (x = x') then eR else subst x a eR)
  | InjN n e => InjN n (subst x a e)
  | MatchSumN n e f => MatchSumN n (subst x a e) (fun i => subst x a (f i))
  | If e1 e2 e3 => If (subst x a e1) (subst x a e2) (subst x a e3)
  | Spawn ps f => Spawn ps (fun p => subst x a (f p))
  | Close e1 => Close (subst x a e1)
  | Relabel π e1 => Relabel π (subst x a e1)

termination_by structural e

inductive pure_step : expr → expr → Prop where
  | Pair_step : ∀ v1 v2,
    pure_step (Pair (Val v1) (Val v2)) (Val (PairV v1 v2))
  | Inj_step : ∀ v1 b,
    pure_step (Inj b (Val v1)) (Val (InjV b v1))
  | App_step : ∀ x e a,
    pure_step (App (Val (FunV x e)) (Val a)) (subst x a e)
  | UApp_step : ∀ x e a,
    pure_step (UApp (Val (UFunV x e)) (Val a)) (subst x a e)
  | Lam_step : ∀ x e,
    pure_step (Lam x e) (Val (FunV x e))
  | ULam_step : ∀ x e,
    pure_step (ULam x e) (Val (UFunV x e))
  | If_step1 : ∀ n e1 e2,
    n ≠ 0 →
    pure_step (If (Val (NatV n)) e1 e2) e1
  | If_step2 : ∀ e1 e2,
    pure_step (If (Val (NatV 0)) e1 e2) e2
  | MatchSum_step : ∀ x v eL eR b,
    pure_step (MatchSum (Val (InjV b v)) x eL eR)
      (if b then subst x v eL else subst x v eR)
  | InjN_step : ∀ n v,
    pure_step (InjN n (Val v)) (Val (InjNV n v))
  | MatchSumN_step : ∀ n i v f,
    pure_step (MatchSumN n (Val (InjNV (i.val) v)) f) (App (f i) (Val v))
  | Let_step : ∀ x v e,
    pure_step (Let x (Val v) e) (subst x v e)
  | LetUnit_step : ∀ e,
    pure_step (LetUnit (Val UnitV) e) e
  | LetProd_step : ∀ x1 x2 v1 v2 e,
    pure_step (LetProd x1 x2 (Val (PairV v1 v2)) e) (subst x1 v1 <| subst x2 v2 e)
  | Relabel_step : ∀ π1 π2 c p,
    pure_step (Relabel π1 (Val (ChanV (c,p) π2))) (Val (ChanV (c,p) (π2 ∘ π1)))

structure Map (K V : Type) where
  get : K → Option V
  finite : ∃ ks : List K, ∀ k, (get k).isSome = true → k ∈ ks

namespace Map
def empty : Map K V := ⟨fun _ => none, [], fun _ h => nomatch h⟩
def put [DecidableEq K] (m : Map K V) (k : K) (v : V) : Map K V :=
  ⟨fun i => if i = k then some v else m.get i, by
    obtain ⟨ks,h⟩ := m.finite
    refine ⟨k :: ks, ?_⟩
    intro i hi
    by_cases e : i = k
    · subst i; exact List.Mem.head _
    · change (if i = k then some v else m.get i).isSome = true at hi
      rw [if_neg e] at hi
      exact List.Mem.tail _ (h i hi)⟩
def erase [DecidableEq K] (m : Map K V) (k : K) : Map K V :=
  ⟨fun i => if i = k then none else m.get i, by
    obtain ⟨ks,h⟩ := m.finite
    refine ⟨ks, ?_⟩
    intro i hi
    by_cases e : i = k
    · change (if i = k then none else m.get i).isSome = true at hi
      rw [if_pos e] at hi
      exact nomatch hi
    · change (if i = k then none else m.get i).isSome = true at hi
      rw [if_neg e] at hi
      exact h i hi⟩
def alter [DecidableEq K] (f : V → V) (k : K) (m : Map K V) :=
  match m.get k with | none => m | some v => m.put k (f v)
def union (a b : Map K V) : Map K V :=
  ⟨fun k => (a.get k).orElse fun _ => b.get k, by
    obtain ⟨ks,h⟩ := a.finite
    obtain ⟨ls,j⟩ := b.finite
    refine ⟨ks ++ ls, ?_⟩
    intro k hk
    cases e : a.get k with
    | none =>
      change ((a.get k).orElse (fun _ => b.get k)).isSome = true at hk
      rw [e] at hk
      exact List.mem_append_right _ (j k hk)
    | some v => exact List.mem_append_left _ (h k (by rw [e]; rfl))⟩
end Map

abbrev entryT := Nat × val
abbrev bufsT (A B V : Type) := Map B (Map A (List V))
abbrev heap := bufsT participant endpoint entryT
def push [DecidableEq A] [DecidableEq B] (p : A) (q : B) (v : V) (bs : bufsT A B V) :=
  bs.alter (Map.alter (fun buf => buf ++ [v]) p) q
def pop [DecidableEq A] [DecidableEq B] (p : A) (q : B) (bs : bufsT A B V) : Option (V × bufsT A B V) :=
  match bs.get q with
  | none => none
  | some inner => match inner.get p with
    | none => none
    | some [] => none
    | some (x :: xs) => some (x,bs.put q (inner.put p xs))

def init_chans (n : Nat) : bufsT participant participant A :=
  let row := (List.range n).foldl (fun m i => Map.put m i ([] : List A)) Map.empty
  (List.range n).foldl (fun m j => Map.put m j row) Map.empty

def spawnHeap (c : session) (n : Nat) (h : heap) : heap :=
  let rows := init_chans (A := entryT) n
  let fresh := (List.range n).foldl (fun (m : heap) i =>
    match rows.get i with | none => m | some row => m.put (c,i) row) Map.empty
  fresh.union h
def init_threads (c : session) (n : Nat) (fv : Fin n → val) :=
  List.ofFn fun i => App (Val (fv i)) (Val (ChanV (c,i.val+1) id))

inductive head_step : expr → heap → expr → heap → List expr → Prop where
  | Pure_step : ∀ e e' h,
    pure_step e e' → head_step e h e' h []
  | Send_step : ∀ h c p q y i π,


    head_step (Send q (Val (ChanV (c,p) π)) i (Val y)) h
          (Val (ChanV (c,p) π))
          (push p (c,π q) (i,y) h)
          []
  | Recv_step : ∀ h c p q i y h' π,
    pop (π p) (c,q) h = some ((i,y), h') →
    head_step (Recv p (Val (ChanV (c,q) π))) h
          (Val (InjNV i (PairV (ChanV (c,q) π) y)))
          h'
          []
  | Close_step : ∀ c p h π,
    head_step (Close (Val (ChanV (c,p) π))) h
          (Val UnitV)
          (h.erase (c,p))
          []
  | Spawn_step : ∀ (h : heap) c n f fv,
    (∀ p, h.get (c,p) = none) →
    (∀ p, f p = Val (fv p)) →
    head_step
      (Spawn n f) h
      (Val (ChanV (c, 0) id))
      (spawnHeap c (n+1) h)
      (init_threads c n fv)

inductive ctx1 : (expr → expr) → Prop where
  | Ctx_App_l e : ctx1 (fun x => App x e)
  | Ctx_App_r v : ctx1 (fun x => App (Val v) x)
  | Ctx_Pair_l e : ctx1 (fun x => Pair x e)
  | Ctx_Pair_r v : ctx1 (fun x => Pair (Val v) x)
  | Ctx_Inj b : ctx1 (fun x => Inj b x)
  | Ctx_UApp_l e : ctx1 (fun x => UApp x e)
  | Ctx_UApp_r v : ctx1 (fun x => UApp (Val v) x)
  | Ctx_Send_l p e i : ctx1 (fun x => Send p x i e)
  | Ctx_Send_r p v i : ctx1 (fun x => Send p (Val v) i x)
  | Ctx_Recv p : ctx1 (fun x => Recv p x)
  | Ctx_Let s e : ctx1 (fun x => Let s x e)
  | Ctx_LetUnit e : ctx1 (fun x => LetUnit x e)
  | Ctx_LetProd s1 s2 e : ctx1 (fun x => LetProd s1 s2 x e)
  | Ctx_MatchVoid : ctx1 (fun x => MatchVoid x)
  | Ctx_MatchSum s e1 e2 : ctx1 (fun x => MatchSum x s e1 e2)
  | Ctx_InjN i : ctx1 (fun x => InjN i x)
  | Ctx_MatchSumN n f : ctx1 (fun x => MatchSumN n x f)
  | Ctx_If e1 e2 : ctx1 (fun x => If x e1 e2)
  | Ctx_Spawn n (f : Fin n → expr) (p : Fin n) :
    ctx1 (fun x => Spawn n (fun q => if (p = q) then x else f q))
  | Ctx_Close : ctx1 (fun x => Close x)
  | Ctx_Relabel π : ctx1 (fun x => Relabel π x)

inductive ctx : (expr → expr) → Prop where
  | Ctx_nil : ctx (fun x => x)
  | Ctx_cons : ∀ k1 k2, ctx1 k1 → ctx k2 → ctx (fun x => (k1 (k2 x)))

inductive ctx_step : expr → heap → expr → heap → List expr → Prop where
  | Ctx_step : ∀ k e h e' h' ts,
    ctx k → head_step e h e' h' ts → ctx_step (k e) h (k e') h' ts

def lookupIndex : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => lookupIndex xs n
termination_by structural xs _ => xs

inductive stepi : Nat → List expr → heap → List expr → heap → Prop where
  | Head_step : ∀ e e' h h' i ts es,
    ctx_step e h e' h' ts →
    lookupIndex es i = some e →
    stepi i es h (es.set i e' ++ ts) h'

def can_stepi (i : Nat) (es : List expr) (h : heap) := ∃ es' h', stepi i es h es' h'

def step (es : List expr) (h : heap) (es' : List expr) (h' : heap) := ∃ i, stepi i es h es' h'

inductive steps : List expr → heap → List expr → heap → Prop where
  | Trans_step : ∀ e1 e2 e3 s1 s2 s3,
    step e1 s1 e2 s2 →
    steps e2 s2 e3 s3 →
    steps e1 s1 e3 s3
  | Empty_step : ∀ e1 s1,
    steps e1 s1 e1 s1

end GV
