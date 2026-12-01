namespace IntersectionInhabitation

abbrev Ssts := List ((Nat × Nat) × (Nat × Nat))
inductive Step (rules : Ssts) : List Nat → List Nat → Prop where
  | intro (u v : List Nat) : ((a,b),(c,d)) ∈ rules →
      Step rules (u ++ a :: b :: v) (u ++ c :: d :: v)

inductive Multi (rules : Ssts) : List Nat → List Nat → Prop where
  | step : Step rules x y → Multi rules x y
  | refl : Multi rules x x
  | trans : Multi rules x y → Multi rules y z → Multi rules x z

def SSTS01 (rules : Ssts) := ∃ n : Nat,
  Multi rules (List.replicate (1+n) 0) (List.replicate (1+n) 1)

inductive Term where
  | var (i : Nat) | app (m n : Term) | lam (body : Term)

inductive Sty where
  | atom (i : Nat)
  | arr (s : Sty) (more : List Sty) (t : Sty)

abbrev Ty := Sty × List Sty
inductive TypeAssignment : List Ty → Term → Sty → Prop where
  | var : Γ[x]? = some (s,φ) → t ∈ s :: φ → TypeAssignment Γ (.var x) t
  | app : TypeAssignment Γ m (.arr s φ t) → TypeAssignment Γ n s →
      (∀ a, a ∈ φ → TypeAssignment Γ n a) → TypeAssignment Γ (.app m n) t
  | arr : TypeAssignment ((s,φ) :: Γ) m t → TypeAssignment Γ (.lam m) (.arr s φ t)

def CD_INH (p : List Ty × Sty) := ∃ m, TypeAssignment p.1 m p.2
def Reduces (p : α → Prop) (q : β → Prop) := ∃ f : α → β, ∀ x, p x ↔ q (f x)

theorem reduction : Reduces SSTS01 CD_INH := by
  sorry

end IntersectionInhabitation
