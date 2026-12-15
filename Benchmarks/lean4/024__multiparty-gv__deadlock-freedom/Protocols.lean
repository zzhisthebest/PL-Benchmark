import Semantics

namespace GV

-- A type or protocol is specified by all its finite observations; these
-- agree when truncated. There is no finite bound on the observed depth.
axiom functionalExtensionality {A : Sort u} {B : A → Sort v} (f g : (x : A) → B x) :
  (∀ x, f x = g x) → f = g

inductive SortK where | ty | sess
open SortK
inductive Layer (X : SortK → Type) : SortK → Type where
  | unit : Layer X ty
  | void : Layer X ty
  | nat : Layer X ty
  | pair : X ty → X ty → Layer X ty
  | sum : X ty → X ty → Layer X ty
  | fn : X ty → X ty → Layer X ty
  | ufn : X ty → X ty → Layer X ty
  | sumN (n : Nat) : (Fin n → X ty) → Layer X ty
  | chan : X sess → Layer X ty
  | stop : Layer X sess
  | send : (n : Nat) → participant → (Fin n → X ty) → (Fin n → X sess) → Layer X sess
  | recv : (n : Nat) → participant → (Fin n → X ty) → (Fin n → X sess) → Layer X sess

def Layer.map {X Y : SortK → Type} (f : ∀ {k}, X k → Y k) : Layer X k → Layer Y k
  | .unit => .unit
  | .void => .void
  | .nat => .nat
  | .pair a b => .pair (f a) (f b)
  | .sum a b => .sum (f a) (f b)
  | .fn a b => .fn (f a) (f b)
  | .ufn a b => .ufn (f a) (f b)
  | .sumN n a => .sumN n (fun i => f (a i))
  | .chan a => .chan (f a)
  | .stop => .stop
  | .send n p a b => .send n p (fun i => f (a i)) (fun i => f (b i))
  | .recv n p a b => .recv n p (fun i => f (a i)) (fun i => f (b i))

def Prefix : Nat → SortK → Type
  | 0, _ => Unit
  | n+1, k => Layer (Prefix n) k

def forget : (n : Nat) → {k : SortK} → Prefix (n+1) k → Prefix n k
  | 0, _, _ => ()
  | n+1, _, t => Layer.map (forget n) t

structure Tree (k : SortK) where
  obs : (n : Nat) → Prefix n k
  coherent : ∀ n, forget n (obs (n+1)) = obs n

abbrev type := Tree ty
abbrev session_type := Tree sess

def node (t : Layer Tree k) : Tree k where
  obs
    | 0 => ()
    | n+1 => t.map (fun x => x.obs n)
  coherent := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      cases t <;> dsimp only [Layer.map, forget] <;>
        first | rfl | congr 1 <;> first | exact Tree.coherent _ _ | apply functionalExtensionality; intro i; exact Tree.coherent _ _

abbrev UnitT : type := node .unit
abbrev VoidT : type := node .void
abbrev NatT : type := node .nat
abbrev PairT (a b : type) := node (.pair a b)
abbrev SumT (a b : type) := node (.sum a b)
abbrev FunT (a b : type) := node (.fn a b)
abbrev UFunT (a b : type) := node (.ufn a b)
abbrev SumNT (n : Nat) (a : Fin n → type) := node (.sumN n a)
abbrev ChanT (s : session_type) := node (.chan s)
abbrev EndT : session_type := node .stop
abbrev SendT (n : Nat) (p : participant) (a : Fin n → type) (s : Fin n → session_type) := node (.send n p a s)
abbrev RecvT (n : Nat) (p : participant) (a : Fin n → type) (s : Fin n → session_type) := node (.recv n p a s)

-- Relabel only the participant names on this protocol. Payload types
-- may themselves contain channels, but they are not relabelled.
def renameObs (π : participant → participant) : (n : Nat) → Prefix n sess → Prefix n sess
  | 0, _ => ()
  | n+1, .stop => .stop
  | n+1, .send m p ts ss => .send m (π p) ts (fun i => renameObs π n (ss i))
  | n+1, .recv m p ts ss => .recv m (π p) ts (fun i => renameObs π n (ss i))

private theorem forgetRename (π : participant → participant) (n : Nat) (s : Prefix (n+1) sess) :
    forget n (renameObs π (n+1) s) = renameObs π n (forget n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases s <;> dsimp only [forget, renameObs, Layer.map] <;>
      first | rfl | congr 1; apply functionalExtensionality; intro i; exact ih _

def relabelT (π : participant → participant) (s : session_type) : session_type where
  obs n := renameObs π n (s.obs n)
  coherent n := (forgetRename π n _).trans (congrArg (renameObs π n) (s.coherent n))

abbrev TreeRel := (k : SortK) → Tree k → Tree k → Prop

inductive EquivLayer (r : TreeRel) : TreeRel where
  | unit : EquivLayer r ty UnitT UnitT
  | void : EquivLayer r ty VoidT VoidT
  | nat : EquivLayer r ty NatT NatT
  | pair : r ty a a' → r ty b b' → EquivLayer r ty (PairT a b) (PairT a' b')
  | sum : r ty a a' → r ty b b' → EquivLayer r ty (SumT a b) (SumT a' b')
  | fn : r ty a a' → r ty b b' → EquivLayer r ty (FunT a b) (FunT a' b')
  | ufn : r ty a a' → r ty b b' → EquivLayer r ty (UFunT a b) (UFunT a' b')
  | sumN {f g : Fin n → type} : (∀ i, r ty (f i) (g i)) → EquivLayer r ty (SumNT n f) (SumNT n g)
  | chan : r sess s t → EquivLayer r ty (ChanT s) (ChanT t)
  | stop : EquivLayer r sess EndT EndT
  | send {a b : Fin n → type} {s t : Fin n → session_type} : (∀ i, r ty (a i) (b i)) → (∀ i, r sess (s i) (t i)) →
      EquivLayer r sess (SendT n p a s) (SendT n p b t)
  | recv {a b : Fin n → type} {s t : Fin n → session_type} : (∀ i, r ty (a i) (b i)) → (∀ i, r sess (s i) (t i)) →
      EquivLayer r sess (RecvT n p a s) (RecvT n p b t)

def treeEquiv (k : SortK) (a b : Tree k) :=
  ∃ r : TreeRel, r k a b ∧ ∀ j x y, r j x y → EquivLayer r j x y

axiom classic (p : Prop) : p ∨ ¬p

inductive UnrestrictedLayer (r : type → Prop) : type → Prop where
  | nat : UnrestrictedLayer r NatT
  | unit : UnrestrictedLayer r UnitT
  | void : UnrestrictedLayer r VoidT
  | ufn : UnrestrictedLayer r (UFunT a b)
  | pair : r a → r b → UnrestrictedLayer r (PairT a b)
  | sum : r a → r b → UnrestrictedLayer r (SumT a b)
  | sumN {f : Fin n → type} : (∀ i, r (f i)) → UnrestrictedLayer r (SumNT n f)
def unrestricted (a : type) := ∃ r : type → Prop, r a ∧ ∀ x, r x → UnrestrictedLayer r x

abbrev envT := Map Name type
def disj (a b : envT) := ∀ x s t, a.get x = some s → b.get x = some t → treeEquiv ty s t ∧ unrestricted s
def Γunrestricted (a : envT) := ∀ x t, a.get x = some t → unrestricted t
def optionEquiv (a b : Option type) : Prop :=
  match a, b with
  | some x, some y => treeEquiv ty x y
  | none, none => True
  | none, some _ => False
  | some _, none => False
structure disj_union (n : Nat) (Γ : envT) (f : Fin n → envT) : Prop where
  du_disj : ∀ p q, p ≠ q → disj (f p) (f q)
  du_left : ∀ p x t, optionEquiv ((f p).get x) (some t) → optionEquiv (Γ.get x) (some t)
  du_right : ∀ x t, optionEquiv (Γ.get x) (some t) → ∃ p, optionEquiv ((f p).get x) (some t)

abbrev sentryT := Nat × type
abbrev Buffers := bufsT participant participant sentryT
abbrev Sessions := Map participant session_type
def can_progress (b : bufsT participant participant A) (ss : Sessions) :=
  ∃ q s, ss.get q = some s ∧ match s.obs 1 with
    | .recv _ p _ _ => ∃ v b', pop p q b = some (v,b')
    | .stop => True
    | .send _ _ _ _ => True
def buf_empty (b : Buffers) (p : participant) :=
  ∀ bs, b.get p = some bs → ∀ q buf, bs.get q = some buf → buf = []
def is_present (p : A) (q : B) (b : bufsT A B V) := ((b.get q).bind (fun bs => bs.get p)).isSome = true

structure BufferLayer (r : Buffers → Sessions → Prop) (b : Buffers) (ss : Sessions) : Prop where
  send : ∀ n p q ts cont (i : Fin n), ss.get p = some (SendT n q ts cont) →
    is_present p q b ∧ r (push p q (i.val, ts i) b) (ss.put p (cont i))
  recv : ∀ b' n p q t i ts cont, ss.get q = some (RecvT n p ts cont) →
    pop p q b = some ((i,t),b') → ∃ j : Fin n, i = j.val ∧ t = ts j ∧ r b' (ss.put q (cont j))
  stop : ∀ p, ss.get p = some EndT → buf_empty b p ∧ r (b.erase p) (ss.erase p)
  progress : b = Map.empty ∨ can_progress b ss
  dom : ∀ p, (b.get p).isSome = (ss.get p).isSome

def sbufs_typed (b : Buffers) (ss : Sessions) :=
  ∃ r : Buffers → Sessions → Prop, r b ss ∧ ∀ buf sessions, r buf sessions → BufferLayer r buf sessions
def consistent (n : Nat) (ss : Fin n → session_type) :=
  sbufs_typed (init_chans n) ((List.finRange n).foldl (fun m i => Map.put m i.val (ss i)) Map.empty)

end GV
