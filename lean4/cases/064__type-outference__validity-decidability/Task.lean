/- Copyright 2025 Ross Tate. Licensed under the Apache License, Version 2.0.
   Lean translation of the supplied type-outference task. -/
namespace Outference

inductive Sign where | neg | pos
def Sign.negate : Sign → Sign | .neg => .pos | .pos => .neg
def Sign.mul : Sign → Sign → Sign | .neg => Sign.negate | .pos => id
def signed (R : A → A → Prop) : Sign → A → A → Prop
  | .neg => fun a b => R b a
  | .pos => R

inductive Path where | last | fst : Path → Path | snd : Path → Path
  deriving DecidableEq
structure SubCount (A : Type) where
  path : A → Path
  inj : ∀ {x y}, path x = path y → x = y

structure Entry (K : Type) (V : K → Type) (P : K → Prop) where
  key : K
  valid : P key
  val : V key

inductive Tree (K : Type) (V : K → Type) : (Path → K → Prop) → Type where
  | empty : Tree K V P
  | node : Option (Entry K V (P .last)) →
      Tree K V (fun p => P (.fst p)) → Tree K V (fun p => P (.snd p)) → Tree K V P

def treeHas {K V} : {P : Path → K → Prop} → Tree K V P → Path → Prop
  | _, .empty, _ => False
  | _, .node h _ _, .last => match h with | none => False | some _ => True
  | _, .node _ a _, .fst p => treeHas a p
  | _, .node _ _ b, .snd p => treeHas b p

abbrev KeySet {A : Type} (s : SubCount A) := Tree A (fun _ => Unit) (fun p a => s.path a = p)
def contains {A : Type} {s : SubCount A} (t : KeySet s) (a : A) := treeHas t (s.path a)

abbrev Inputs := List Type
def SumSort : Inputs → Type
  | [] => Empty
  | a::s => Sum a (SumSort s)
def Elim (T : Type) : Inputs → Type
  | [] => Unit
  | a::s => (a → T) × Elim T s
def applyElim {T : Type} : {s : Inputs} → Elim T s → SumSort s → T
  | [], _, x => nomatch x
  | _::_, f, .inl x => f.1 x
  | _::_, f, .inr x => applyElim f.2 x

structure Scheme where
  I : Type
  param : I → Type
  M : Type
  keys : SubCount M
  arg : M → Type

inductive Expr (s : Scheme) : Inputs → Type 1 where
  | input : SumSort ctx → Expr s ctx
  | invoke : Expr s ctx → (m : s.M) → (s.arg m → Expr s ctx) → Expr s ctx
  | obj : s.I → (ms : KeySet s.keys) → ((m : s.M) → contains ms m → Expr s (s.arg m :: ctx)) → Expr s ctx

inductive UT (s : Scheme) (V : Type) where
  | var : V → UT s V
  | any : UT s V
  | iface (i : s.I) : (s.param i → UT s V) → UT s V

structure Sig (T I : Type) where
  input : I → T
  result : T
structure Body (s : Scheme) (T : Type) where
  methods : KeySet s.keys
  method : (m : s.M) → contains methods m → Sig T (s.arg m)
structure ISig (s : Scheme) (V : Type) where
  variance : V → Sign
  body : Body s (UT s V)
abbrev Hier (s : Scheme) := (i : s.I) → ISig s (s.param i)

inductive Variance {s : Scheme} (h : Hier s) (v : V → Sign) : UT s V → Sign → Prop where
  | var : Variance h v (.var x) (v x)
  | any (z) : Variance h v .any z
  | iface {i : s.I} {a : s.param i → UT s V} {z : Sign} :
      (∀ p, Variance h v (a p) (z.mul ((h i).variance p))) → Variance h v (.iface i a) z

def HierV {s : Scheme} (h : Hier s) : Prop :=
  ∀ i m (hit : contains (h i).body.methods m),
    let sig := (h i).body.method m hit
    (∀ x, Variance h (h i).variance (sig.input x) .neg) ∧ Variance h (h i).variance sig.result .pos

structure Space {s : Scheme} (h : Hier s) where
  T : Type
  any : T
  iface : (i : s.I) → (s.param i → T) → T
  sub : T → T → Prop
  refl : ∀ t, sub t t
  trans : ∀ t u v, sub t u → sub u v → sub t v
  variance : ∀ i a b, (∀ p, signed sub ((h i).variance p) (a p) (b p)) → sub (iface i a) (iface i b)
  inheritAny : ∀ i a, sub (iface i a) any
  unreachable : T → Prop
  downClosed : ∀ t u, sub t u → unreachable u → unreachable t

def tsubst {s : Scheme} {h : Hier s} (S : Space h) (f : V → S.T) : UT s V → S.T
  | .var x => f x
  | .any => S.any
  | .iface i as => S.iface i (fun p => tsubst S f (as p))

def substSig {s : Scheme} {h : Hier s} (S : Space h) (f : V → S.T) (g : Sig (UT s V) I) : Sig S.T I :=
  ⟨fun x => tsubst S f (g.input x), tsubst S f g.result⟩
def substBody {s : Scheme} {h : Hier s} (S : Space h) (f : V → S.T) (b : Body s (UT s V)) : Body s S.T :=
  ⟨b.methods, fun m hit => substSig S f (b.method m hit)⟩
def subSig {s : Scheme} {h : Hier s} (S : Space h) (a b : Sig S.T I) :=
  (∀ x, S.sub (b.input x) (a.input x)) ∧ S.sub a.result b.result
structure SubBody {s : Scheme} {h : Hier s} (S : Space h) (a b : Body s S.T) : Prop where
  incl : ∀ m, contains b.methods m → contains a.methods m
  sig : ∀ m hit, subSig S (a.method m (incl m hit)) (b.method m hit)

inductive CheckMethod {s : Scheme} {h : Hier s} (S : Space h) (m : s.M) : S.T → Sig S.T (s.arg m) → Prop where
  | unreachable : S.unreachable t → CheckMethod S m t sig
  | iface (i : s.I) (as : s.param i → S.T) (hit : contains (h i).body.methods m) :
      CheckMethod S m (S.iface i as) (substSig S as ((h i).body.method m hit))

inductive Check {s : Scheme} {h : Hier s} (S : Space h) :
    {ctx : Inputs} → Elim S.T ctx → Expr s ctx → S.T → Prop where
  | sub : Check S c e t → S.sub t u → Check S c e u
  | input {ctx} {c : Elim S.T ctx} (x : SumSort ctx) : Check S c (.input x) (applyElim c x)
  | invoke {ctx} {c : Elim S.T ctx} (m : s.M) (r : Expr s ctx) (args : s.arg m → Expr s ctx)
      (t : S.T) (sig : Sig S.T (s.arg m)) : CheckMethod S m t sig → Check S c r t →
      (∀ x, Check S c (args x) (sig.input x)) → Check S c (.invoke r m args) sig.result
  | obj {ctx} {c : Elim S.T ctx} (i : s.I) (b : Body s S.T)
      (bodies : (m : s.M) → contains b.methods m → Expr s (s.arg m :: ctx)) (as : s.param i → S.T) :
      SubBody S b (substBody S as (h i).body) →
      (∀ m hit, Check S (ctx := s.arg m :: ctx) ((b.method m hit).input,c) (bodies m hit) (b.method m hit).result) →
      Check S c (.obj i b.methods bodies) (S.iface i as)

-- Counterpart of the source's equality in SProp and its SSet interface.
inductive StrictEq {A : Type} (x : A) : A → Prop where
  | refl : StrictEq x x
structure SSet (A : Type) : Prop where
  toEq : ∀ {a b : A}, StrictEq a b → a = b

structure Consistent {s : Scheme} {h : Hier s} (ss : SSet s.I) (S : Space h) : Prop where
  iface : ∀ i a j b, S.sub (S.iface i a) (S.iface j b) →
    ∃ e : StrictEq i j, ∀ p, signed S.sub ((h i).variance p) (a p) (b (ss.toEq e ▸ p))
  anyLive : ¬ S.unreachable S.any
  noAnyIface : ∀ i a, ¬ S.sub S.any (S.iface i a)
  ifaceLive : ∀ i a, ¬ S.unreachable (S.iface i a)

inductive Trunk where
  | leaf
  | branch (present : Bool) (first second : Trunk)

def inTrunk : Trunk → Path → Prop
  | .leaf, _ => False
  | .branch hd _ _, .last => match hd with | false => False | true => True
  | .branch _ l _, .fst p => inTrunk l p
  | .branch _ _ r, .snd p => inTrunk r p

structure FiniteCode (A : Type) extends SubCount A where
  trunk : Trunk
  covers : ∀ a, inTrunk trunk (path a)
  decode : (p : Path) → inTrunk trunk p → A
  decodes : ∀ p hit, p = path (decode p hit)

structure Program (s : Scheme) where
  expression : Expr s []
  ty : UT s Empty

private def finiteSSet {A : Type} (F : FiniteCode A) : SSet A where
  toEq := fun {a b} e =>
    if h : F.path a = F.path b then F.inj h else
      False.elim (h (by cases e; rfl))

def ProgramV {s : Scheme} (h : Hier s) (ss : SSet s.I) (p : Program s) : Prop :=
  HierV h ∧ ∃ S : Space h, Consistent ss S ∧ Check S (ctx := []) () p.expression (tsubst S Empty.elim p.ty)

def programv_decider {s : Scheme} (h : Hier s) (fi : FiniteCode s.I)
    (_ : ∀ i, FiniteCode (s.param i)) (_ : ∀ m, FiniteCode (s.arg m)) (p : Program s) :
    Decidable (ProgramV h (finiteSSet fi) p) := by
  sorry
end Outference
