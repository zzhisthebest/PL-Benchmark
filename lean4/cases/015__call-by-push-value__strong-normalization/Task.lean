namespace CBPV

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

def Ix : Nat → Type
  | 0 => Empty
  | n+1 => Option (Ix n)

def consIx {n : Nat} (x : α) (xs : Ix n → α) : Ix (n+1) → α
  | none => x
  | some i => xs i

def upRen {m n : Nat} (f : Ix m → Ix n) : Ix (m+1) → Ix (n+1) :=
  consIx none (some ∘ f)

mutual
inductive Val : Nat → Type where
  | var : Ix n → Val n
  | unit : Val n
  | pair : Val n → Val n → Val n
  | inj : Bool → Val n → Val n
  | thunk : Comp n → Val n
inductive Comp : Nat → Type where
  | unit : Comp n
  | force : Val n → Comp n
  | lam : Comp (n+1) → Comp n
  | app : Comp n → Val n → Comp n
  | tuple : Comp n → Comp n → Comp n
  | ret : Val n → Comp n
  | letin : Comp n → Comp (n+1) → Comp n
  | proj : Bool → Comp n → Comp n
  | caseZ : Val n → Comp n
  | caseS : Val n → Comp (n+1) → Comp (n+1) → Comp n
  | caseP : Val n → Comp (n+2) → Comp n
end

mutual
def renV {m n : Nat} (f : Ix m → Ix n) : Val m → Val n
  | .var i => .var (f i)
  | .unit => .unit
  | .pair v w => .pair (renV f v) (renV f w)
  | .inj b v => .inj b (renV f v)
  | .thunk c => .thunk (renC f c)
def renC {m n : Nat} (f : Ix m → Ix n) : Comp m → Comp n
  | .unit => .unit
  | .force v => .force (renV f v)
  | .lam c => .lam (renC (upRen f) c)
  | .app c v => .app (renC f c) (renV f v)
  | .tuple c d => .tuple (renC f c) (renC f d)
  | .ret v => .ret (renV f v)
  | .letin c d => .letin (renC f c) (renC (upRen f) d)
  | .proj b c => .proj b (renC f c)
  | .caseZ v => .caseZ (renV f v)
  | .caseS v c d => .caseS (renV f v) (renC (upRen f) c) (renC (upRen f) d)
  | .caseP v c => .caseP (renV f v) (renC (upRen (upRen f)) c)
end

def upSub {m n : Nat} (f : Ix m → Val n) : Ix (m+1) → Val (n+1) :=
  consIx (.var none) (renV (n := n+1) some ∘ f)

mutual
def substV {m n : Nat} (f : Ix m → Val n) : Val m → Val n
  | .var i => f i
  | .unit => .unit
  | .pair v w => .pair (substV f v) (substV f w)
  | .inj b v => .inj b (substV f v)
  | .thunk c => .thunk (substC f c)
def substC {m n : Nat} (f : Ix m → Val n) : Comp m → Comp n
  | .unit => .unit
  | .force v => .force (substV f v)
  | .lam c => .lam (substC (upSub f) c)
  | .app c v => .app (substC f c) (substV f v)
  | .tuple c d => .tuple (substC f c) (substC f d)
  | .ret v => .ret (substV f v)
  | .letin c d => .letin (substC f c) (substC (upSub f) d)
  | .proj b c => .proj b (substC f c)
  | .caseZ v => .caseZ (substV f v)
  | .caseS v c d => .caseS (substV f v) (substC (upSub f) c) (substC (upSub f) d)
  | .caseP v c => .caseP (substV f v) (substC (upSub (upSub f)) c)
end

inductive Primitive {n : Nat} : Comp n → Comp n → Prop where
  | force : Primitive (.force (.thunk c)) c
  | app : substC (consIx v Val.var) c = d → Primitive (.app (.lam c) v) d
  | proj (b : Bool) : c = (if b then d else e) → Primitive (.proj b (.tuple d e)) c
  | letin : substC (consIx v Val.var) c = d → Primitive (.letin (.ret v) c) d
  | caseS (b : Bool) : substC (consIx v Val.var) (if b then c else d) = e →
      Primitive (.caseS (.inj b v) c d) e
  | caseP : substC (consIx w (consIx v Val.var)) c = d → Primitive (.caseP (.pair v w) c) d

mutual
inductive Step : {n : Nat} → Comp n → Comp n → Prop where
  | force {n : Nat} {v v' : Val n} : VStep v v' → @Step n (.force v) (.force v')
  | lam {n : Nat} {c c' : Comp (n+1)} : Step c c' → @Step n (.lam c) (.lam c')
  | app1 {n : Nat} {c c' : Comp n} {v : Val n} : Step c c' → @Step n (.app c v) (.app c' v)
  | app2 {n : Nat} {c : Comp n} {v v' : Val n} : VStep v v' → @Step n (.app c v) (.app c v')
  | tuple1 {n : Nat} {c c' : Comp n} {d : Comp n} : Step c c' → @Step n (.tuple c d) (.tuple c' d)
  | tuple2 {n : Nat} {c : Comp n} {d d' : Comp n} : Step d d' → @Step n (.tuple c d) (.tuple c d')
  | ret {n : Nat} {v v' : Val n} : VStep v v' → @Step n (.ret v) (.ret v')
  | letin1 {n : Nat} {c c' : Comp n} {d : Comp (n+1)} : Step c c' → @Step n (.letin c d) (.letin c' d)
  | letin2 {n : Nat} {c : Comp n} {d d' : Comp (n+1)} : Step d d' → @Step n (.letin c d) (.letin c d')
  | proj2 {n : Nat} {b : Bool} {c c' : Comp n} : Step c c' → @Step n (.proj b c) (.proj b c')
  | caseZ {n : Nat} {v v' : Val n} : VStep v v' → @Step n (.caseZ v) (.caseZ v')
  | caseS1 {n : Nat} {v v' : Val n} {c : Comp (n+1)} {d : Comp (n+1)} : VStep v v' → @Step n (.caseS v c d) (.caseS v' c d)
  | caseS2 {n : Nat} {v : Val n} {c c' : Comp (n+1)} {d : Comp (n+1)} : Step c c' → @Step n (.caseS v c d) (.caseS v c' d)
  | caseS3 {n : Nat} {v : Val n} {c : Comp (n+1)} {d d' : Comp (n+1)} : Step d d' → @Step n (.caseS v c d) (.caseS v c d')
  | caseP1 {n : Nat} {v v' : Val n} {c : Comp (n+2)} : VStep v v' → @Step n (.caseP v c) (.caseP v' c)
  | caseP2 {n : Nat} {v : Val n} {c c' : Comp (n+2)} : Step c c' → @Step n (.caseP v c) (.caseP v c')
  | primitive {c d : Comp n} : Primitive c d → @Step n c d
inductive VStep : {n : Nat} → Val n → Val n → Prop where
  | pair1 {n : Nat} {v v' : Val n} {w : Val n} : VStep v v' → @VStep n (.pair v w) (.pair v' w)
  | pair2 {n : Nat} {v : Val n} {w w' : Val n} : VStep w w' → @VStep n (.pair v w) (.pair v w')
  | inj2 {n : Nat} {b : Bool} {v v' : Val n} : VStep v v' → @VStep n (.inj b v) (.inj b v')
  | thunk {n : Nat} {c c' : Comp n} : Step c c' → @VStep n (.thunk c) (.thunk c')
end

mutual
inductive VTy where
  | zero | one | thunk (b : CTy) | sum (a b : VTy) | prod (a b : VTy)
inductive CTy where
  | unit | ret (a : VTy) | prod (a b : CTy) | arrow (a : VTy) (b : CTy)
end
abbrev Ctx (n : Nat) := Ix n → VTy

mutual
inductive VTyped : {n : Nat} → Ctx n → Val n → VTy → Type where
  | var {g : Ctx n} (i : Ix n) : VTyped g (.var i) (g i)
  | unit {g : Ctx n} : VTyped g .unit .one
  | pair {g : Ctx n} : VTyped g v a → VTyped g w b → VTyped g (.pair v w) (.prod a b)
  | inj {g : Ctx n} (tag : Bool) : VTyped g v (if tag then a else b) → VTyped g (.inj tag v) (.sum a b)
  | thunk {g : Ctx n} : CTyped g c b → VTyped g (.thunk c) (.thunk b)
inductive CTyped : {n : Nat} → Ctx n → Comp n → CTy → Type where
  | unit {g : Ctx n} : CTyped g .unit .unit
  | lam {g : Ctx n} : CTyped (consIx a g) c b → CTyped g (.lam c) (.arrow a b)
  | letin {g : Ctx n} : CTyped g c (.ret a) → CTyped (consIx a g) d b → CTyped g (.letin c d) b
  | ret {g : Ctx n} : VTyped g v a → CTyped g (.ret v) (.ret a)
  | app {g : Ctx n} : CTyped g c (.arrow a b) → VTyped g v a → CTyped g (.app c v) b
  | tuple {g : Ctx n} : CTyped g c b₁ → CTyped g d b₂ → CTyped g (.tuple c d) (.prod b₁ b₂)
  | proj {g : Ctx n} (tag : Bool) : CTyped g c (.prod b₁ b₂) → CTyped g (.proj tag c) (if tag then b₁ else b₂)
  | force {g : Ctx n} : VTyped g v (.thunk b) → CTyped g (.force v) b
  | caseZ {g : Ctx n} : VTyped g v .zero → CTyped g (.caseZ v) b
  | caseS {g : Ctx n} : VTyped g v (.sum a b) → CTyped (consIx a g) c t →
      CTyped (consIx b g) d t → CTyped g (.caseS v c d) t
  | caseP {g : Ctx n} : VTyped g v (.prod a b) → CTyped (consIx b (consIx a g)) c t →
      CTyped g (.caseP v c) t
end

inductive SN (r : α → α → Prop) : α → Prop where
  | intro : (∀ y, r x y → SN r y) → SN r x

theorem strong_normalisation_cbpv (n : Nat) (g : Ctx n) (p : Comp n) (b : CTy) :
    CTyped g p b → SN Step p := by
  sorry

end CBPV
