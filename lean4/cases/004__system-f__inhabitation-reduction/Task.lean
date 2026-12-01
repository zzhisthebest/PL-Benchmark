namespace Inhabitation

inductive PureTerm where
  | var (i : Nat)
  | app (m n : PureTerm)
  | abs (body : PureTerm)

inductive PolyType where
  | var (i : Nat)
  | arr (a b : PolyType)
  | abs (body : PolyType)

abbrev Environment := List PolyType

def scons (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def rename (ξ : Nat → Nat) : PolyType → PolyType
  | .var x => .var (ξ x)
  | .arr s t => .arr (rename ξ s) (rename ξ t)
  | .abs s => .abs (rename (scons 0 (Nat.succ ∘ ξ)) s)

def subst (σ : Nat → PolyType) : PolyType → PolyType
  | .var x => σ x
  | .arr s t => .arr (subst σ s) (subst σ t)
  | .abs s => .abs (subst (scons (.var 0) (rename Nat.succ ∘ σ)) s)

def nthOpt : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n+1 => nthOpt as n

inductive TypeAssignment : Environment → PureTerm → PolyType → Prop where
  | var : nthOpt Γ x = some t → TypeAssignment Γ (.var x) t
  | app : TypeAssignment Γ m (.arr s t) → TypeAssignment Γ n s → TypeAssignment Γ (.app m n) t
  | abs : TypeAssignment (s :: Γ) m t → TypeAssignment Γ (.abs m) (.arr s t)
  | inst : TypeAssignment Γ m (.abs s) → TypeAssignment Γ m (subst (scons t PolyType.var) s)
  | gen : TypeAssignment (Γ.map (rename Nat.succ)) m s → TypeAssignment Γ m (.abs s)

def Reduces (p : α → Prop) (q : β → Prop) := ∃ f : α → β, ∀ x, p x ↔ q (f x)

def SysF_INH (p : Environment × PolyType) := ∃ m, TypeAssignment p.1 m p.2

inductive Constraint where
  | one (x : Nat)
  | plus (x y z : Nat)
  | mult (x y z : Nat)

def Holds (c : Constraint) (φ : Nat → Nat) : Prop :=
  match c with
  | .one x => φ x = 1
  | .plus x y z => φ x + φ y = φ z
  | .mult x y z => φ x * φ y = φ z

def H10C_SAT (cs : List Constraint) := ∃ φ, ∀ c ∈ cs, Holds c φ

theorem reduction : Reduces H10C_SAT SysF_INH := by
  sorry

end Inhabitation
