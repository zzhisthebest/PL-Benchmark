set_option autoImplicit true
namespace Strictness

axiom functionalExtensionality {α : Sort u} {β : α → Sort v} (f g : (x : α) → β x) :
    (∀ x, f x = g x) → f = g

def Ix : Nat → Type
  | 0 => Empty
  | n+1 => Option (Ix n)

def push {n : Nat} (x : α) (g : Ix n → α) : Ix (n+1) → α
  | none => x
  | some i => g i

def ixEq : (n : Nat) → Ix n → Ix n → Bool
  | 0, i, _ => nomatch i
  | _+1, none, none => true
  | _+1, none, some _ => false
  | _+1, some _, none => false
  | n+1, some i, some j => ixEq n i j

def envSet {n : Nat} (g : Ix n → α) (i : Ix n) (a : α) : Ix n → α :=
  fun j => if ixEq n i j then a else g j

def restrictEnv {α : Type} : (n : Nat) → (Ix n → α) → (m : Nat) → m ≤ n → Ix m → α
  | 0, g, 0, _, i => g i
  | 0, _, _+1, h, _ => nomatch h
  | n+1, g, m, h, i => if e : m = n+1 then g (e ▸ i)
    else restrictEnv n (fun j => g (some j)) m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)) i

def downEnv {n : Nat} (g : Ix n → α) (m : Nat) (h : m ≤ n) := restrictEnv n g m h

inductive Attr where | lazyA | strictA | unknown
open Attr

def attrLe (a b : Attr) : Prop :=
  match a with
  | unknown => True
  | lazyA => b = lazyA
  | strictA => b = strictA

def attrAdd (a b : Attr) : Attr :=
  match a with
  | lazyA => b
  | strictA => strictA
  | unknown => match b with
    | lazyA => unknown
    | unknown => unknown
    | strictA => strictA

abbrev Attrs n := Ix n → Attr
def lazyVec : Attrs n := fun _ => lazyA
def plusV (a b : Attrs n) : Attrs n := fun i => attrAdd (a i) (b i)
def leV (a b : Attrs n) := ∀ i, attrLe (a i) (b i)

inductive Kind where | valK | compK
open Kind
inductive Ty (n : Nat) : Kind → Type where
  | vUnit : Ty n valK
  | vThunk : Attrs n → Ty n compK → Ty n valK
  | vProd : Ty n valK → Ty n valK → Ty n valK
  | vSum : Ty n valK → Ty n valK → Ty n valK
  | cAbs : Attr → Ty n valK → Ty n compK → Ty n compK
  | cf : Ty n valK → Ty n compK

def mapTy (f : Attrs n → Attrs m) : {k : Kind} → Ty n k → Ty m k
  | _, .vUnit => .vUnit
  | _, .vThunk g b => .vThunk (f g) (mapTy f b)
  | _, .vProd a b => .vProd (mapTy f a) (mapTy f b)
  | _, .vSum a b => .vSum (mapTy f a) (mapTy f b)
  | _, .cAbs q a b => .cAbs q (mapTy f a) (mapTy f b)
  | _, .cf a => .cf (mapTy f a)

def upTy (q : Attr) (a : Ty n k) := mapTy (push q) a
def downTy (a : Ty n k) (m : Nat) (h : m ≤ n) := mapTy (fun g => downEnv g m h) a

mutual
inductive Val : Nat → Type where
  | var : Ix n → Val n
  | unit : Val n
  | thunk : Comp n → Val n
  | pair : Val n → Val n → Val n
  | inl : Val n → Val n
  | inr : Val n → Val n
inductive Comp : Nat → Type where
  | ret : Val n → Comp n
  | bindC : Comp n → Comp (n+1) → Comp n
  | force : Val n → Comp n
  | seqC : Val n → Comp n → Comp n
  | abs : Comp (n+1) → Comp n
  | app : Comp n → Val n → Comp n
  | split : Val n → Comp (n+2) → Comp n
  | caseC : Val n → Comp (n+1) → Comp (n+1) → Comp n
  | sub : Comp n → Comp n
end

abbrev Ctx n := Ix n → Ty n valK
def insertCtx (a : Ty n valK) (G : Ctx n) : Ctx (n+1) :=
  push (upTy lazyA a) (fun i => upTy lazyA (G i))

mutual
inductive VWt : {n : Nat} → Attrs n → Ctx n → Val n → Ty n valK → Prop where
  | var : A = G i → g = envSet lazyVec i strictA → VWt g G (.var i) A
  | unit : g = lazyVec → VWt g G .unit .vUnit
  | thunk : CWt d G M B → g = lazyVec → VWt g G (.thunk M) (.vThunk d B)
  | pair : VWt a G v A → VWt b G w B → g = plusV a b → VWt g G (.pair v w) (.vProd A B)
  | inl : VWt g G v A → VWt g G (.inl v) (.vSum A B)
  | inr : VWt g G v B → VWt g G (.inr v) (.vSum A B)
inductive CWt : {n : Nat} → Attrs n → Ctx n → Comp n → Ty n compK → Prop where
  | ret : VWt g G v A → CWt g G (.ret v) (.cf A)
  | bindC {n : Nat} {G : Ctx n} {g : Attrs n} {B : Ty n compK} {a b : Attrs n} {A : Ty n valK} {M : Comp n} {N : Comp (n+1)} {B' : Ty (n+1) compK} : CWt a G M (.cf A) → CWt (push q b) (insertCtx A G) N B' →
      g = plusV a b → B = downTy B' n (Nat.le_succ n) → CWt g G (.bindC M N) B
  | force : VWt a G v (.vThunk b B) → g = plusV a b → CWt g G (.force v) B
  | seqC : VWt a G v .vUnit → CWt b G M B → g = plusV a b → CWt g G (.seqC v M) B
  | split {n : Nat} {G : Ctx n} {g : Attrs n} {B : Ty n compK} {a b : Attrs n} {A D : Ty n valK} {v : Val n} {M : Comp (n+2)} {B' : Ty (n+2) compK} : VWt a G v (.vProd A D) → CWt (push q (push r b)) (insertCtx (upTy lazyA A) (insertCtx D G)) M B' →
      g = plusV a b → B = downTy B' n (Nat.le_trans (Nat.le_succ n) (Nat.le_succ _)) → CWt g G (.split v M) B
  | caseC {n : Nat} {G : Ctx n} {g : Attrs n} {B : Ty n compK} {a b : Attrs n} {A D : Ty n valK} {v : Val n} {M N : Comp (n+1)} {B₁ B₂ : Ty (n+1) compK} : VWt a G v (.vSum A D) → CWt (push q b) (insertCtx A G) M B₁ →
      CWt (push r b) (insertCtx D G) N B₂ → g = plusV a b →
      B = downTy B₁ n (Nat.le_succ n) → B = downTy B₂ n (Nat.le_succ n) → CWt g G (.caseC v M N) B
  | abs {n : Nat} {G : Ctx n} {g : Attrs n} {B : Ty n compK} {A : Ty n valK} {M : Comp (n+1)} {B' : Ty (n+1) compK} : CWt (push q g) (insertCtx A G) M B' → B = downTy B' n (Nat.le_succ n) → CWt g G (.abs M) (.cAbs q A B)
  | app : CWt a G M (.cAbs q A B) → VWt b G v A → g = plusV a b → CWt g G (.app M v) B
  | sub : CWt d G M B → leV g d → CWt g G (.sub M) B
end

inductive Clos : Kind → Type where
  | absent : Clos valK
  | unit : Clos valK
  | thunk (outer inner : Nat) : Attrs outer → (Ix inner → Clos valK) → Comp inner → Clos valK
  | pair : Clos valK → Clos valK → Clos valK
  | inl : Clos valK → Clos valK
  | inr : Clos valK → Clos valK
  | ret : Clos valK → Clos compK
  | closure (outer inner : Nat) : Attrs outer → (Ix inner → Clos valK) → Comp (inner+1) → Clos compK

abbrev Env n := Ix n → Clos valK

def minN : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, m+1 => minN n m + 1

private theorem minLE : ∀ n m, minN n m ≤ n
  | 0, _ => Nat.le_refl _
  | n+1, 0 => Nat.zero_le (n+1)
  | n+1, m+1 => Nat.succ_le_succ (minLE n m)

def downClos (scope : Nat) : {k : Kind} → Clos k → Clos k
  | _, .absent => .absent
  | _, .unit => .unit
  | _, .thunk n m g r M => .thunk (minN n scope) m (downEnv g _ (minLE n scope)) r M
  | _, .pair a b => .pair (downClos scope a) (downClos scope b)
  | _, .inl a => .inl (downClos scope a)
  | _, .inr a => .inr (downClos scope a)
  | _, .ret a => .ret (downClos scope a)
  | _, .closure n m g r M => .closure (minN n scope) m (downEnv g _ (minLE n scope)) r M

inductive EvalVal {n : Nat} : Attrs n → Env n → Val n → Clos valK → Prop where
  | var {r : Env n} : w = r i → g = envSet lazyVec i strictA → w ≠ .absent → EvalVal g r (.var i) w
  | unit : g = lazyVec → EvalVal g r .unit .unit
  | thunk : g = lazyVec → EvalVal g r (.thunk M) (.thunk n n d r M)
  | pair : EvalVal a r v x → EvalVal b r w y → g = plusV a b → EvalVal g r (.pair v w) (.pair x y)
  | inl : EvalVal g r v w → EvalVal g r (.inl v) (.inl w)
  | inr : EvalVal g r v w → EvalVal g r (.inr v) (.inr w)

inductive EvalComp : {n : Nat} → Attrs n → Env n → Comp n → Clos compK → Prop where
  | abs {n} {g : Attrs n} {r : Env n} {M : Comp (n+1)} : EvalComp g r (.abs M) (.closure n n g r M)
  | app {n o m : Nat} {g a b : Attrs n} {r : Env n} {d : Attrs o} {e : Attrs m} {s : Env m} {h : o ≤ m} {M : Comp n} {N : Comp (m+1)} {v : Val n} {w : Clos valK} {z t : Clos compK} :
      EvalComp a r M (.closure o m d s N) → EvalVal b r v w → d = downEnv e o h →
      EvalComp (push q e) (push (downClos o w) s) N z → g = plusV a b → t = downClos o z →
      EvalComp g r (.app M v) t
  | split {n} {g a b : Attrs n} {r : Env n} {v : Val n} {N : Comp (n+2)} : EvalVal a r v (.pair x y) →
      EvalComp (push q (push p b)) (push x (push y r)) N z → g = plusV a b → t = downClos n z →
      EvalComp g r (.split v N) t
  | ret : EvalVal g r v w → EvalComp g r (.ret v) (.ret w)
  | bindC {n} {g a b : Attrs n} {r : Env n} {M : Comp n} {N : Comp (n+1)} :
      EvalComp a r M (.ret w) → EvalComp (push q b) (push w r) N z →
      g = plusV a b → t = downClos n z → EvalComp g r (.bindC M N) t
  | force {n o m : Nat} {g a b : Attrs n} {r : Env n} {d : Attrs o} {e : Attrs m} {s : Env m}
      {h : o ≤ n} {h' : o ≤ m} {v : Val n} {M : Comp m} : EvalVal a r v (.thunk o m d s M) → EvalComp e s M z →
      downEnv e o h' = d → downEnv b o h = d → g = plusV a b → t = downClos o z → EvalComp g r (.force v) t
  | seqC : EvalVal a r v .unit → EvalComp b r N t → g = plusV a b → EvalComp g r (.seqC v N) t
  | casel {n} {g a b : Attrs n} {r : Env n} {v : Val n} {M N : Comp (n+1)} : EvalVal a r v (.inl w) →
      EvalComp (push q b) (push w r) M z → g = plusV a b → t = downClos n z → EvalComp g r (.caseC v M N) t
  | caser {n} {g a b : Attrs n} {r : Env n} {v : Val n} {M N : Comp (n+1)} : EvalVal a r v (.inr w) →
      EvalComp (push q b) (push w r) N z → g = plusV a b → t = downClos n z → EvalComp g r (.caseC v M N) t
  | sub : EvalComp d r M B → leV g d → EvalComp g r (.sub M) B

def stricter (a b : Attrs n) : Prop := ∀ i, match a i with
  | lazyA => b i = lazyA
  | strictA => True
  | unknown => True

def LR {n : Nat} (lower : Nat) (gCtx : Attrs n) : {k : Kind} → Ty n k → Clos k → Prop
  | _, .vUnit, c => c = .unit
  | _, .vThunk g B, c =>
      ∃ (o m : Nat) (d : Attrs o) (e : Attrs m) (r : Env m) (M : Comp m) (hi : o ≤ m) (hn : o ≤ n) (_ : lower ≤ o),
        downEnv g o hn = d ∧ downEnv e o hi = d ∧ c = .thunk o m d r M ∧
        ∀ (h : lower ≤ n), stricter (downEnv gCtx lower h) (downEnv g lower h) → ∃ t, EvalComp e r M t ∧ LR lower gCtx B (downClos o t)
  | _, .vProd A B, c => ∃ x y, c = .pair x y ∧ LR lower gCtx A x ∧ LR lower gCtx B y
  | _, .vSum A B, c => ∃ w, (c = .inl w ∧ LR lower gCtx A w) ∨ (c = .inr w ∧ LR lower gCtx B w)
  | _, .cf A, c => ∃ w, c = .ret w ∧ LR lower gCtx A w
  | _, .cAbs q A B, c =>
      ∃ (o m : Nat) (d : Attrs o) (e : Attrs m) (r : Env m) (M : Comp (m+1)) (_ : o ≤ n) (hi : o ≤ m) (_ : lower ≤ o),
        downEnv e o hi = d ∧ c = .closure o m d r M ∧
        ∀ w, LR lower gCtx A w → ∃ t, EvalComp (push q e) (push (downClos o w) r) M t ∧ LR lower gCtx B (downClos o t)

def envOK (g : Attrs n) (r : Env n) (G : Ctx n) (lower : Nat) (gCtx : Attrs n) :=
  ∀ i, g i ≠ lazyA → LR lower gCtx (G i) (r i)

theorem lazy_soundness (n : Nat) (g : Attrs n) (G : Ctx n) (r : Env n) :
    envOK g r G n g → ∀ i, g i = lazyA →
    (∀ v A, VWt g G v A → ∃ w, EvalVal g (envSet r i .absent) v w) ∧
    (∀ M B, CWt g G M B → ∃ t, EvalComp g (envSet r i .absent) M t) := by
  sorry

end Strictness
