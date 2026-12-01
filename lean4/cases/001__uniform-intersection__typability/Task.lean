namespace UniformIntersection

inductive Sty where
  | atom (x : Nat)
  | arr (s t : Sty)

inductive Tm where
  | var (n : Nat)
  | app (m n : Tm)
  | lam (annotation : Sty) (body : Tm)

def nthOpt : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n+1 => nthOpt as n

inductive Stlc : List Sty → Tm → Sty → Prop where
  | var : nthOpt Γ x = some t → Stlc Γ (.var x) t
  | app : Stlc Γ m (.arr s t) → Stlc Γ n s → Stlc Γ (.app m n) t
  | lam : Stlc (s :: Γ) m t → Stlc Γ (.lam (.arr s t) m) (.arr s t)

inductive NiTy where
  | atom (x : Nat)
  | arr (domain : List NiTy) (codomain : NiTy)

abbrev Env := List (List NiTy)

inductive All (p : α → Prop) : List α → Prop where
  | nil : All p []
  | cons : p x → All p xs → All p (x :: xs)

inductive All₂ (r : α → β → Prop) : List α → List β → Prop where
  | nil : All₂ r [] []
  | cons : r x y → All₂ r xs ys → All₂ r (x :: xs) (y :: ys)

inductive Ssim : Sty → NiTy → Prop where
  | atom : Ssim (.atom x) (.atom x)
  | arr : (∀ c, c ∈ a :: u → Ssim s c) → Ssim t b →
      Ssim (.arr s t) (.arr (a :: u) b)

def envPerm (gs ds : List Env) : Prop :=
  ∀ x : Nat, (gs.flatMap (fun g => (nthOpt g x).getD [])).Perm
             (ds.flatMap (fun d => (nthOpt d x).getD []))

mutual
inductive Nitlc : Env → Tm → NiTy → Prop where
  | var : Ssim t a → a ∈ ((nthOpt g x).getD []) → Nitlc g (.var x) a
  | app : envPerm [g] (g' :: ds) →
      Nitlc g' m (.arr u a) →
      NitlcArgs n u ds →
      Nitlc g (.app m n) a
  | lam : Ssim t (.arr u a) → Nitlc (u :: g) m a →
      Nitlc g (.lam t m) (.arr u a)

-- The pointwise Forall2 premise of the application rule.
inductive NitlcArgs : Tm → List NiTy → List Env → Prop where
  | nil : NitlcArgs n [] []
  | cons : Nitlc d n b → NitlcArgs n u ds → NitlcArgs n (b :: u) (d :: ds)
end

theorem nitlc_type_inference (m : Tm) (g₀ : List Sty) (t : Sty) :
    Stlc g₀ m t →
    ∃ g a, Nitlc g m a ∧
      All₂ (fun s u => u ≠ [] ∧ All (Ssim s) u) g₀ g ∧ Ssim t a := by
  sorry

end UniformIntersection
