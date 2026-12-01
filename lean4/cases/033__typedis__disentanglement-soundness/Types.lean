import Syntax
namespace TypeDis

private def nameOrd : Name → Name → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | x::xs, y::ys =>
    if x.toNat < y.toNat then .lt else if y.toNat < x.toNat then .gt else nameOrd xs ys

private def edgeOrd (p q : Name × Name) : Ordering :=
  match nameOrd p.1 q.1 with
  | .lt => .lt
  | .gt => .gt
  | .eq => nameOrd p.2 q.2

private def insertEdge (p : Name × Name) : List (Name × Name) → List (Name × Name)
  | [] => [p]
  | q::qs => match edgeOrd p q with
    | .lt => p::q::qs
    | .eq => q::qs
    | .gt => q::insertEdge p qs

def normalizeEdges (xs : List (Name × Name)) := xs.foldr insertEdge []
abbrev Constraints := {es : List (Name × Name) // ∃ xs, es = normalizeEdges xs}
def constraints (xs : List (Name × Name)) : Constraints := ⟨normalizeEdges xs, xs, rfl⟩
def unionC (a b : Constraints) := constraints (a.val ++ b.val)
def fvConstraints (c : Constraints) := c.val.flatMap (fun p => [p.1,p.2])
def binderNames (bs : List Binder) : List Name := bs.filterMap id
def without (xs ys : List Name) := xs.filter (fun x => !(ys.contains x))
def disjointN (xs ys : List Name) := ∀ x ∈ xs, x ∉ ys

private def insertEntry (p : Name × α) : List (Name × α) → List (Name × α)
  | [] => [p]
  | q::qs => match nameOrd p.1 q.1 with
    | .lt => p::q::qs
    | .eq => p::qs
    | .gt => q::insertEntry p qs

def normalizeEntries (xs : List (Name × α)) := xs.foldr insertEntry []
abbrev NameMap (α : Type) := {es : List (Name × α) // ∃ xs, es = normalizeEntries xs}
def nameMap (xs : List (Name × α)) : NameMap α := ⟨normalizeEntries xs, xs, rfl⟩
def putName (x : Name) (v : α) (m : NameMap α) := nameMap ((x,v)::m.val)
def binsert (b : Binder) (v : α) (m : NameMap α) := b.elim m (fun x => putName x v m)
def extendMap (xs : List Binder) (ys : List α) (m : NameMap α) :=
  (xs.zip ys).foldl (fun acc (b,v) => binsert b v acc) m
def deleteNames (bs : List Binder) (m : NameMap α) :=
  nameMap (m.val.filter (fun p => !(bs.contains (some p.1))))
def findOpt (m : NameMap Name) (x : Name) := (m.val.lookup x).getD x
def tsubstConstraints (m : NameMap Name) (c : Constraints) :=
  constraints (c.val.map fun (x,y) => (findOpt m x, findOpt m y))

inductive TBase
  | TBUnit | TBInt | TBBool
mutual
  inductive Typ
    | TVar : Name → Typ
    | TBase : TBase → Typ
    | TTypat : Typat → Name → Typ
    | TLam : Binder → Typ → Typ
    | TApp : Typ → Name → Typ
    | TForall : Binder → Nat → Typ → Typ
    | TRec : Name → Typat → Name → Typ
  inductive Typat
    | TArray : Typ → Typat
    | TProd : Typ → Typ → Typat
    | TSum : Typ → Typ → Typat
    | TArrow : List Binder → Constraints → Name → List Typ → Typ → Typat
end

mutual
  def fvTyp : Typ → List Name
    | .TVar x => []
    | .TBase _ => []
    | .TTypat t δ => fvTypat t ++ [δ]
    | .TLam b t => without (fvTyp t) b.toList
    | .TApp t δ => fvTyp t ++ [δ]
    | .TForall b _ t => fvTyp t
    | .TRec x t δ => fvTypat t ++ [δ]
  def fvTypat : Typat → List Name
    | .TArray t => fvTyp t
    | .TProd t u => fvTyp t ++ fvTyp u
    | .TSum t u => fvTyp t ++ fvTyp u
    | .TArrow bs c δ ts r => without ([δ] ++ fvConstraints c ++ fvTyp r ++ fvList ts) (binderNames bs)
  def fvList : List Typ → List Name
    | [] => []
    | t::ts => fvTyp t ++ fvList ts
end

mutual
  def bvTyp : Typ → List Name
    | .TVar x => []
    | .TBase _ => []
    | .TTypat t δ => bvTypat t
    | .TLam b t => b.toList ++ bvTyp t
    | .TApp t δ => bvTyp t
    | .TForall b _ t => bvTyp t
    | .TRec x t δ => bvTypat t
  def bvTypat : Typat → List Name
    | .TArray t => bvTyp t
    | .TProd t u => bvTyp t ++ bvTyp u
    | .TSum t u => bvTyp t ++ bvTyp u
    | .TArrow bs c δ ts r => binderNames bs ++ bvTyp r ++ bvList ts
  def bvList : List Typ → List Name
    | [] => []
    | t::ts => bvTyp t ++ bvList ts
end

mutual
  def fvvTyp : Typ → List Name
    | .TVar x => [x]
    | .TBase _ => []
    | .TTypat t δ => fvvTypat t
    | .TLam b t => fvvTyp t
    | .TApp t δ => fvvTyp t
    | .TForall b _ t => without (fvvTyp t) b.toList
    | .TRec x t δ => without (fvvTypat t) [x]
  def fvvTypat : Typat → List Name
    | .TArray t => fvvTyp t
    | .TProd t u => fvvTyp t ++ fvvTyp u
    | .TSum t u => fvvTyp t ++ fvvTyp u
    | .TArrow bs c δ ts r => fvvTyp r ++ fvvList ts
  def fvvList : List Typ → List Name
    | [] => []
    | t::ts => fvvTyp t ++ fvvList ts
end

mutual
  def bvvTyp : Typ → List Name
    | .TVar x => []
    | .TBase _ => []
    | .TTypat t δ => bvvTypat t
    | .TLam b t => bvvTyp t
    | .TApp t δ => bvvTyp t
    | .TForall b _ t => bvvTyp t ++ b.toList
    | .TRec x t δ => bvvTypat t ++ [x]
  def bvvTypat : Typat → List Name
    | .TArray t => bvvTyp t
    | .TProd t u => bvvTyp t ++ bvvTyp u
    | .TSum t u => bvvTyp t ++ bvvTyp u
    | .TArrow bs c δ ts r => bvvTyp r ++ bvvList ts
  def bvvList : List Typ → List Name
    | [] => []
    | t::ts => bvvTyp t ++ bvvList ts
end

mutual
  def tsubstTyp (m : NameMap Name) : Typ → Typ
    | .TVar x => .TVar x
    | .TBase b => .TBase b
    | .TTypat a d => .TTypat (tsubstTypat m a) (findOpt m d)
    | .TLam x t => .TLam x (tsubstTyp (deleteNames [x] m) t)
    | .TApp t d => .TApp (tsubstTyp m t) (findOpt m d)
    | .TForall x k t => .TForall x k (tsubstTyp m t)
    | .TRec x a d => .TRec x (tsubstTypat m a) (findOpt m d)
  def tsubstTypat (m : NameMap Name) : Typat → Typat
    | .TArray t => .TArray (tsubstTyp m t)
    | .TProd t u => .TProd (tsubstTyp m t) (tsubstTyp m u)
    | .TSum t u => .TSum (tsubstTyp m t) (tsubstTyp m u)
    | .TArrow xs c d ts t =>
      let m' := deleteNames xs m
      .TArrow xs (tsubstConstraints m' c) (findOpt m' d) (tsubstList m' ts) (tsubstTyp m' t)
  def tsubstList (m : NameMap Name) : List Typ → List Typ
    | [] => []
    | t::ts => tsubstTyp m t :: tsubstList m ts
end

mutual
  def vsubstTyp (x : Name) (r : Typ) : Typ → Typ
    | .TVar y => if x = y then r else .TVar y
    | .TBase b => .TBase b
    | .TTypat a d => .TTypat (vsubstTypat x r a) d
    | .TLam d t => .TLam d (vsubstTyp x r t)
    | .TApp t d => .TApp (vsubstTyp x r t) d
    | .TForall b k t => .TForall b k (if some x = b then t else vsubstTyp x r t)
    | .TRec y a d => .TRec y (if x = y then a else vsubstTypat x r a) d
  def vsubstTypat (x : Name) (r : Typ) : Typat → Typat
    | .TArray t => .TArray (vsubstTyp x r t)
    | .TProd t u => .TProd (vsubstTyp x r t) (vsubstTyp x r u)
    | .TSum t u => .TSum (vsubstTyp x r t) (vsubstTyp x r u)
    | .TArrow xs c d ts t => .TArrow xs c d (vsubstList x r ts) (vsubstTyp x r t)
  def vsubstList (x : Name) (r : Typ) : List Typ → List Typ
    | [] => []
    | t::ts => vsubstTyp x r t :: vsubstList x r ts
end

mutual
  def wkTyp (m : NameMap Nat) : Typ → Nat → Prop
    | .TVar x, k => m.val.lookup x = some k
    | .TBase _, k => k = 0
    | .TTypat a _, k => k = 0 ∧ wkTypat m a
    | .TLam _ _, 0 => False
    | .TLam _ t, k+1 => wkTyp m t k
    | .TApp t _, k => wkTyp m t (k+1)
    | .TForall x j t, k => k = 0 ∧ wkTyp (binsert x j m) t 0
    | .TRec x a _, k => k = 0 ∧ wkTypat (putName x 0 m) a
  def wkTypat (m : NameMap Nat) : Typat → Prop
    | .TArray t => wkTyp m t 0
    | .TProd t u => wkTyp m t 0 ∧ wkTyp m u 0
    | .TSum t u => wkTyp m t 0 ∧ wkTyp m u 0
    | .TArrow _ _ _ ts t => wkList m ts ∧ wkTyp m t 0
  def wkList (m : NameMap Nat) : List Typ → Prop
    | [] => True
    | t::ts => wkTyp m t 0 ∧ wkList m ts
end

end TypeDis
