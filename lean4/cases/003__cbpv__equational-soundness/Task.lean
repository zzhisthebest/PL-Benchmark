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

inductive Ground where
  | unit | sum (a b : Ground) | prod (a b : Ground)

def groundTy : Ground → VTy
  | .unit => .one
  | .sum a b => .sum (groundTy a) (groundTy b)
  | .prod a b => .prod (groundTy a) (groundTy b)

inductive Weak {n : Nat} : Comp n → Comp n → Prop where
  | primitive : Primitive a b → Weak a b
  | app : Weak a b → Weak (.app a v) (.app b v)
  | proj : Weak a b → Weak (.proj tag a) (.proj tag b)
  | letin : Weak a b → Weak (.letin a d) (.letin b d)

inductive Star (r : α → α → Prop) : α → α → Prop where
  | refl : Star r x x
  | step : r x y → Star r y z → Star r x z

inductive Sym (r : α → α → Prop) : α → α → Prop where
  | fwd : r x y → Sym r x y
  | bwd : r y x → Sym r x y

def HoleTerm : Bool → Nat → Type
  | true => Val
  | false => Comp
def HoleType : Bool → Type
  | true => VTy
  | false => CTy

mutual
inductive VCtx : Bool → Nat → Nat → Type where
  | hole : VCtx true m m
  | pair1 : VCtx t m n → Val m → VCtx t m n
  | pair2 : Val m → VCtx t m n → VCtx t m n
  | inj : Bool → VCtx t m n → VCtx t m n
  | thunk : CCtx t m n → VCtx t m n
inductive CCtx : Bool → Nat → Nat → Type where
  | hole : CCtx false m m
  | force : VCtx t m n → CCtx t m n
  | lam : CCtx t (m+1) n → CCtx t m n
  | app1 : CCtx t m n → Val m → CCtx t m n
  | app2 : Comp m → VCtx t m n → CCtx t m n
  | tuple1 : CCtx t m n → Comp m → CCtx t m n
  | tuple2 : Comp m → CCtx t m n → CCtx t m n
  | ret : VCtx t m n → CCtx t m n
  | letin1 : CCtx t m n → Comp (m+1) → CCtx t m n
  | letin2 : Comp m → CCtx t (m+1) n → CCtx t m n
  | proj : Bool → CCtx t m n → CCtx t m n
  | caseZ : VCtx t m n → CCtx t m n
  | caseS1 : VCtx t m n → Comp (m+1) → Comp (m+1) → CCtx t m n
  | caseS2 : Val m → CCtx t (m+1) n → Comp (m+1) → CCtx t m n
  | caseS3 : Val m → Comp (m+1) → CCtx t (m+1) n → CCtx t m n
  | caseP1 : VCtx t m n → Comp (m+2) → CCtx t m n
  | caseP2 : Val m → CCtx t (m+2) n → CCtx t m n
end

mutual
def fillV : {t : Bool} → {m n : Nat} → VCtx t m n → HoleTerm t n → Val m
  | _, _, _, .hole, x => x
  | _, _, _, .pair1 z x1, x => .pair (fillV z x) x1
  | _, _, _, .pair2 x0 z, x => .pair x0 (fillV z x)
  | _, _, _, .inj tag z, x => .inj tag (fillV z x)
  | _, _, _, .thunk z, x => .thunk (fillC z x)
def fillC : {t : Bool} → {m n : Nat} → CCtx t m n → HoleTerm t n → Comp m
  | _, _, _, .hole, x => x
  | _, _, _, .force z, x => .force (fillV z x)
  | _, _, _, .lam z, x => .lam (fillC z x)
  | _, _, _, .app1 z x1, x => .app (fillC z x) x1
  | _, _, _, .app2 x0 z, x => .app x0 (fillV z x)
  | _, _, _, .tuple1 z x1, x => .tuple (fillC z x) x1
  | _, _, _, .tuple2 x0 z, x => .tuple x0 (fillC z x)
  | _, _, _, .ret z, x => .ret (fillV z x)
  | _, _, _, .letin1 z x1, x => .letin (fillC z x) x1
  | _, _, _, .letin2 x0 z, x => .letin x0 (fillC z x)
  | _, _, _, .proj tag z, x => .proj tag (fillC z x)
  | _, _, _, .caseZ z, x => .caseZ (fillV z x)
  | _, _, _, .caseS1 z x1 x2, x => .caseS (fillV z x) x1 x2
  | _, _, _, .caseS2 x0 z x2, x => .caseS x0 (fillC z x) x2
  | _, _, _, .caseS3 x0 x1 z, x => .caseS x0 x1 (fillC z x)
  | _, _, _, .caseP1 z x1, x => .caseP (fillV z x) x1
  | _, _, _, .caseP2 x0 z, x => .caseP x0 (fillC z x)
end

mutual
inductive VCtxTyping : {m n : Nat} → {t : Bool} → Ctx m → Ctx n → VCtx t m n → VTy → HoleType t → Type where
  | hole {g : Ctx m} {a : VTy} : VCtxTyping g g .hole a a
  | pair1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z a q → VTyped g x1 b →
      VCtxTyping g d (.pair1 z x1) (.prod a b) q
  | pair2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VTyped g x0 a → VCtxTyping g d z b q →
      VCtxTyping g d (.pair2 x0 z) (.prod a b) q
  | inj {g : Ctx m} {d : Ctx n} {q : HoleType t} (tag : Bool) : VCtxTyping g d z (if tag then a else b) q →
      VCtxTyping g d (.inj tag z) (.sum a b) q
  | thunk {g : Ctx m} {d : Ctx n} {q : HoleType t} : CCtxTyping g d z b q →
      VCtxTyping g d (.thunk z) (.thunk b) q
inductive CCtxTyping : {m n : Nat} → {t : Bool} → Ctx m → Ctx n → CCtx t m n → CTy → HoleType t → Type where
  | hole {g : Ctx m} {a : CTy} : CCtxTyping g g .hole a a
  | force {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z (.thunk b) q →
      CCtxTyping g d (.force z) (b) q
  | lam {g : Ctx m} {d : Ctx n} {q : HoleType t} : CCtxTyping (consIx a g) d z b q →
      CCtxTyping g d (.lam z) (.arrow a b) q
  | app1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CCtxTyping g d z (.arrow a b) q → VTyped g x1 a →
      CCtxTyping g d (.app1 z x1) (b) q
  | app2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CTyped g x0 (.arrow a b) → VCtxTyping g d z a q →
      CCtxTyping g d (.app2 x0 z) (b) q
  | tuple1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CCtxTyping g d z b₁ q → CTyped g x1 b₂ →
      CCtxTyping g d (.tuple1 z x1) (.prod b₁ b₂) q
  | tuple2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CTyped g x0 b₁ → CCtxTyping g d z b₂ q →
      CCtxTyping g d (.tuple2 x0 z) (.prod b₁ b₂) q
  | ret {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z a q →
      CCtxTyping g d (.ret z) (.ret a) q
  | letin1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CCtxTyping g d z (.ret a) q → CTyped (consIx a g) x1 b →
      CCtxTyping g d (.letin1 z x1) (b) q
  | letin2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : CTyped g x0 (.ret a) → CCtxTyping (consIx a g) d z b q →
      CCtxTyping g d (.letin2 x0 z) (b) q
  | proj {g : Ctx m} {d : Ctx n} {q : HoleType t} (tag : Bool) : CCtxTyping g d z (.prod b₁ b₂) q →
      CCtxTyping g d (.proj tag z) (if tag then b₁ else b₂) q
  | caseZ {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z .zero q →
      CCtxTyping g d (.caseZ z) (b) q
  | caseS1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z (.sum a₁ a₂) q → CTyped (consIx a₁ g) x1 b → CTyped (consIx a₂ g) x2 b →
      CCtxTyping g d (.caseS1 z x1 x2) (b) q
  | caseS2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VTyped g x0 (.sum a₁ a₂) → CCtxTyping (consIx a₁ g) d z b q → CTyped (consIx a₂ g) x2 b →
      CCtxTyping g d (.caseS2 x0 z x2) (b) q
  | caseS3 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VTyped g x0 (.sum a₁ a₂) → CTyped (consIx a₁ g) x1 b → CCtxTyping (consIx a₂ g) d z b q →
      CCtxTyping g d (.caseS3 x0 x1 z) (b) q
  | caseP1 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VCtxTyping g d z (.prod a₁ a₂) q → CTyped (consIx a₂ (consIx a₁ g)) x1 b →
      CCtxTyping g d (.caseP1 z x1) (b) q
  | caseP2 {g : Ctx m} {d : Ctx n} {q : HoleType t} : VTyped g x0 (.prod a₁ a₂) → CCtxTyping (consIx a₂ (consIx a₁ g)) d z b q →
      CCtxTyping g d (.caseP2 x0 z) (b) q
end

structure TypedComp (g : Ctx n) (b : CTy) where
  term : Comp n
  typing : CTyped g term b

def nullCtx : Ctx 0 := Empty.elim

def ObsEq {g : Ctx n} {b : CTy} (p q : TypedComp g b) :=
  ∀ (a : Ground) (c : CCtx false 0 n), CCtxTyping nullCtx g c (.ret (groundTy a)) b →
    ∀ v, Star Weak (fillC c p.term) (.ret v) ↔ Star Weak (fillC c q.term) (.ret v)

theorem equiv_soundness_CBPV (n : Nat) (g : Ctx n) (b : CTy) (p q : TypedComp g b) :
    Star (Sym Step) p.term q.term → ObsEq p q := by
  sorry

end CBPV
