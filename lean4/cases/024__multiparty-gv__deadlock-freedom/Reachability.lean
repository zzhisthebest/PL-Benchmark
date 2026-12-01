import Semantics

namespace GV
open expr val
inductive object where
  | Thread : Nat → object
  | Chan : session → object
deriving DecidableEq
open object

mutual
def expr_refs (e : expr) : List object :=
  match e with
  | Val v => val_refs v
  | Var x => []
  | Pair e1 e2 => expr_refs e1 ++ expr_refs e2
  | Inj b e1 => expr_refs e1
  | App e1 e2 => expr_refs e1 ++ expr_refs e2
  | UApp e1 e2 => expr_refs e1 ++ expr_refs e2
  | Lam s e1 => expr_refs e1
  | ULam s e1 => expr_refs e1
  | Send p e1 i e2 => expr_refs e1 ++ expr_refs e2
  | Recv p e1 => expr_refs e1
  | Let s e1 e2 => expr_refs e1 ++ expr_refs e2
  | LetUnit e1 e2 => expr_refs e1 ++ expr_refs e2
  | LetProd s1 s2 e1 e2 => expr_refs e1 ++ expr_refs e2
  | MatchVoid e1 => expr_refs e1
  | MatchSum e1 s e2 e3 => expr_refs e1 ++ expr_refs e2 ++ expr_refs e3
  | InjN i e => expr_refs e
  | MatchSumN n e f => expr_refs e ++ (List.ofFn fun i : Fin n => expr_refs (f i)).flatten
  | If e1 e2 e3 => expr_refs e1 ++ expr_refs e2
  | Spawn n f => (List.ofFn fun i : Fin n => expr_refs (f i)).flatten
  | Close e1 => expr_refs e1
  | Relabel π e1 => expr_refs e1
def val_refs (v : val) : List object :=
  match v with
  | UnitV => []
  | NatV n => []
  | PairV v1 v2 => val_refs v1 ++ val_refs v2
  | InjV b v1 => val_refs v1
  | InjNV i v1 => val_refs v1
  | FunV s e1 => expr_refs e1
  | UFunV s e1 => expr_refs e1
  | ChanV (c,b) _ => [Chan c]
end

def obj_refs (es : List expr) (h : heap) (x o : object) : Prop :=
  match x with
  | Thread n => ∃ e, lookupIndex es n = some e ∧ o ∈ expr_refs e
  | Chan c => ∃ p row q buf ent, h.get (c,p) = some row ∧ row.get q = some buf ∧
      ent ∈ buf ∧ o ∈ val_refs ent.2
def thread_blocked (es : List expr) (h : heap) (i c : Nat) : Prop :=
  ∃ p q k π, ctx k ∧ lookupIndex es i = some (k (Recv p (Val (ChanV (c,q) π)))) ∧
    (h.get (c,q)).isSome = true ∧ pop (π p) (c,q) h = none
def active (es : List expr) (h : heap) : object → Prop
  | Thread i => ∃ e, lookupIndex es i = some e ∧ e ≠ Val UnitV
  | Chan c => ∃ p, (h.get (c,p)).isSome = true

structure deadlock (es : List expr) (h : heap) (s : List object) : Prop where
  dl_nonempty : s ≠ []
  dl_active : ∀ x ∈ s, active es h x
  dl_threadb : ∀ i, Thread i ∈ s → ¬ can_stepi i es h
  dl_threadw : ∀ i c, Thread i ∈ s → thread_blocked es h i c → Chan c ∈ s
  dl_chan : ∀ c x, Chan c ∈ s → obj_refs es h x (Chan c) → x ∈ s

def deadlock_free (es : List expr) (h : heap) := ∀ s, ¬ deadlock es h s
inductive reachable (es : List expr) (h : heap) : object → Prop where
  | Thread_step_reachable : can_stepi i es h → reachable es h (Thread i)
  | Thread_blocked_reachable : reachable es h (Chan c) → thread_blocked es h i c → reachable es h (Thread i)
  | Chan_ref_reachable : obj_refs es h x (Chan c) → reachable es h x → reachable es h (Chan c)
def fully_reachable (es : List expr) (h : heap) := ∀ x, active es h x → reachable es h x
end GV
