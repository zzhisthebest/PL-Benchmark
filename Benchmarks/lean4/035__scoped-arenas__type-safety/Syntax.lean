namespace Scoped

inductive Var
  | varF : Nat → Var
  | varB : Nat → Var

def indexr (n : Nat) : List α → Option α
  | [] => none
  | a::xs => if n = xs.length then some a else indexr n xs

def updateR (n : Nat) (f : α → α) : List α → List α
  | [] => []
  | a::xs => if n = xs.length then f a :: xs else a :: updateR n f xs
def update (xs : List α) (n : Nat) (v : α) := updateR n (fun _ => v) xs
def supdate (xs : List (Option (List α))) (l o : Nat) (v : α) :=
  updateR l (Option.map fun c => update c o v) xs
def cinsert (xs : List (Option (List α))) (l : Nat) (v : α) :=
  updateR l (Option.map (v :: ·)) xs
def sindexr (l o : Nat) (σ : List (List α)) := (indexr l σ).bind (indexr o)
def sindexr' (l o : Nat) (σ : List (Option (List α))) := ((indexr l σ).join).bind (indexr o)

abbrev Nats := Nat → Bool
structure Qual where
  fresh : Bool
  fv : Nats
  bv : Nats
  loc : Nats

def n_empty : Nats := fun _ => false
def n_one (x : Nat) : Nats := fun i => i == x
def qFresh (b : Bool) : Qual := ⟨b,n_empty,n_empty,n_empty⟩
def q_empty := qFresh false
def qF (x : Nat) (b := false) : Qual := ⟨b,n_one x,n_empty,n_empty⟩
def qB (x : Nat) (b := false) : Qual := ⟨b,n_empty,n_one x,n_empty⟩
def qL (x : Nat) (b := false) : Qual := ⟨b,n_empty,n_empty,n_one x⟩
def qdom (xs : List α) : Qual := ⟨true,n_empty,n_empty,fun i => decide (i < xs.length)⟩
def qdom' (xs : List (Option α)) : Qual := ⟨true,n_empty,n_empty,
  fun i => decide (i < xs.length) && ((indexr i xs).join).isSome⟩
def qzip (op : Bool → Bool → Bool) (a b : Qual) : Qual :=
  ⟨op a.fresh b.fresh,fun i => op (a.fv i) (b.fv i),fun i => op (a.bv i) (b.bv i),
   fun i => op (a.loc i) (b.loc i)⟩
def qor := qzip (· || ·)
def qand := qzip (· && ·)
def qdiff := qzip (fun x y => x && !y)
def qqplus (a b : Qual) := if a.fresh then qor a b else a
def Subq (a b : Qual) := (a.fresh → b.fresh) ∧ (∀ i, a.fv i → b.fv i) ∧
  (∀ i, a.bv i → b.bv i) ∧ (∀ i, a.loc i → b.loc i)
def closedQ (b f l : Nat) (q : Qual) := (∀ i, q.fv i → i < f) ∧
  (∀ i, q.bv i → i < b) ∧ (∀ i, q.loc i → i < l)
def open_qual (k : Nat) (u q : Qual) :=
  if q.bv k then qor {q with bv := fun i => q.bv i && !(i == k)} u else q

inductive Ty
  | TTop
  | TVar : Var → Ty
  | TAll : Qual → Qual → Ty → Ty → Ty
  | TUnit
  | TFun : Qual → Qual → Ty → Ty → Ty
  | TRef : Qual → Ty → Ty
inductive Tm
  | ttabs : Tm → Tm
  | ttapp : Tm → Tm
  | tunit
  | tvar : Var → Tm
  | tabs : Tm → Tm
  | tapp : Tm → Tm → Tm
  | tloc : Nat → Nat → Tm
  | tref : Tm → Tm
  | tderef : Tm → Tm
  | tassign : Tm → Tm → Tm
  | trefat : Tm → Tm → Tm
  | twithr : Tm → Tm → Tm
  | twithc : Nat → Tm → Tm

inductive Binding
  | bind_tm | bind_ty

def extendsList (xs ys : List α) := ∃ zs, xs = zs ++ ys

def open_rec_tm (k : Nat) (u : Tm) : Tm → Tm
  | .ttabs t => .ttabs (open_rec_tm (k+2) u t)
  | .ttapp t => .ttapp (open_rec_tm k u t)
  | .tunit => .tunit
  | .tvar (.varF x) => .tvar (.varF x)
  | .tvar (.varB x) => if k = x then u else .tvar (.varB x)
  | .tabs t => .tabs (open_rec_tm (k+2) u t)
  | .tapp t v => .tapp (open_rec_tm k u t) (open_rec_tm k u v)
  | .tloc l o => .tloc l o
  | .tref t => .tref (open_rec_tm k u t)
  | .trefat t v => .trefat (open_rec_tm k u t) (open_rec_tm k u v)
  | .tderef t => .tderef (open_rec_tm k u t)
  | .tassign t v => .tassign (open_rec_tm k u t) (open_rec_tm k u v)
  | .twithr t v => .twithr (open_rec_tm k u t) (open_rec_tm (k+2) u v)
  | .twithc l t => .twithc l (open_rec_tm k u t)

def open_tm (u v t : Tm) := open_rec_tm 1 v (open_rec_tm 0 u t)
def open_tm' (env : List α) (t : Tm) :=
  open_tm (.tvar (.varF env.length)) (.tvar (.varF (env.length+1))) t
def openq (u v q : Qual) := open_qual 1 v (open_qual 0 u q)
def openq' (env : List α) := openq (qF env.length) (qF (env.length+1))
def open_rec_ty (k : Nat) (u : Ty) (d : Qual) : Ty → Ty
  | .TTop => .TTop
  | .TUnit => .TUnit
  | .TVar (.varF x) => .TVar (.varF x)
  | .TVar (.varB x) => if k = x then u else .TVar (.varB x)
  | .TAll a b s t => .TAll (open_qual k d a) (open_qual (k+2) d b) (open_rec_ty k u d s) (open_rec_ty (k+2) u d t)
  | .TFun a b s t => .TFun (open_qual k d a) (open_qual (k+2) d b) (open_rec_ty k u d s) (open_rec_ty (k+2) u d t)
  | .TRef a t => .TRef (open_qual k d a) (open_rec_ty k u d t)

def open_ty (u : Ty) (a : Qual) (v : Ty) (b : Qual) (t : Ty) := open_rec_ty 1 v b (open_rec_ty 0 u a t)
def open_ty' (env : List α) := open_ty (.TVar (.varF env.length)) (qF env.length)
  (.TVar (.varF (env.length+1))) (qF (env.length+1))

end Scoped
