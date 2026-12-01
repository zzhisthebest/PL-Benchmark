namespace Typability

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

def SysF_TYP (m : PureTerm) := ∃ Γ t, TypeAssignment Γ m t

inductive Term where
  | atom (x : Nat)
  | arr (s t : Term)

abbrev Valuation := Nat → Term

def substitute (φ : Valuation) : Term → Term
  | .atom x => φ x
  | .arr s t => .arr (substitute φ s) (substitute φ t)

def LU2SemiU : (Term × Term) × Term → Prop
  | ((s,t₀),t₁) => ∃ φ ψ₀ ψ₁ : Valuation,
      substitute ψ₀ (substitute φ s) = substitute φ t₀ ∧
      substitute ψ₁ (substitute φ s) = substitute φ t₁

theorem reduction : Reduces LU2SemiU SysF_TYP := by
  sorry

end Typability
