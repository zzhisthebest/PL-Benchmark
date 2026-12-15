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

abbrev Ren n m := Ix n → Ix m
def liftRen {n m : Nat} (f : Ren n m) : Ren (n+1) (m+1) :=
  push none (fun i => some (f i))
def shift {n : Nat} : Ren n (n+1) := some

mutual
def renV {n m : Nat} (f : Ren n m) : Val n → Val m
  | .var i => .var (f i)
  | .unit => .unit
  | .thunk M => .thunk (renC f M)
  | .pair v w => .pair (renV f v) (renV f w)
  | .inl v => .inl (renV f v)
  | .inr v => .inr (renV f v)
def renC {n m : Nat} (f : Ren n m) : Comp n → Comp m
  | .ret v => .ret (renV f v)
  | .bindC M N => .bindC (renC f M) (renC (liftRen f) N)
  | .force v => .force (renV f v)
  | .seqC v M => .seqC (renV f v) (renC f M)
  | .abs M => .abs (renC (liftRen f) M)
  | .app M v => .app (renC f M) (renV f v)
  | .split v M => .split (renV f v) (renC (liftRen (liftRen f)) M)
  | .caseC v M N => .caseC (renV f v) (renC (liftRen f) M) (renC (liftRen f) N)
  | .sub M => .sub (renC f M)
end

inductive CbnTy : Nat → Type where
  | unit : CbnTy n
  | prod : Attrs n → CbnTy n → Attrs n → CbnTy n → CbnTy n
  | sum : Attrs n → CbnTy n → Attrs n → CbnTy n → CbnTy n
  | arr : Attrs n → Attr → Attrs n → CbnTy n → CbnTy (n+1) → CbnTy n

def liftMap {n m : Nat} (f : Attrs n → Attrs m) (g : Attrs (n+1)) : Attrs (m+1) :=
  push (g none) (f (fun i => g (some i)))

def mapCbn {n m : Nat} (f : Attrs n → Attrs m) : CbnTy n → CbnTy m
  | .unit => .unit
  | .prod a A b B => .prod (f a) (mapCbn f A) (f b) (mapCbn f B)
  | .sum a A b B => .sum (f a) (mapCbn f A) (f b) (mapCbn f B)
  | .arr a q b A B => .arr (f a) q (f b) (mapCbn f A) (mapCbn (liftMap f) B)

def upCbn (A : CbnTy n) := mapCbn (push lazyA) A
def dropA {n : Nat} (g : Attrs (n+1)) : Attrs n := fun i => g (some i)

def downCbn (A : CbnTy (n+1)) : CbnTy n := mapCbn dropA A

inductive Term : Nat → Type where
  | var : Ix n → Term n
  | unit : Term n
  | letE : Term n → Term (n+1) → Term n
  | pair : Term n → Term n → Term n
  | inl : Term n → Term n
  | inr : Term n → Term n
  | seqE : Term n → Term n → Term n
  | abs : Term (n+1) → Term n
  | app : Term n → Term n → Term n
  | split : Term n → Term (n+2) → Term n
  | caseE : Term n → Term (n+1) → Term (n+1) → Term n
  | sub : Term n → Term n

abbrev CbnCtx n := Ix n → CbnTy n × Attrs n
def ins (A : CbnTy n) (g : Attrs n) (G : CbnCtx n) : CbnCtx (n+1) :=
  push (upCbn A, push lazyA g) (fun i => (upCbn (G i).1, push lazyA (G i).2))

inductive CbnWt : {n : Nat} → Attrs n → CbnCtx n → Term n → CbnTy n → Prop where
  | var : (A, d) = G i → g = envSet d i strictA → CbnWt g G (.var i) A
  | unit : g = lazyVec → CbnWt g G .unit .unit
  | letE : CbnWt a G e A → CbnWt (push q g) (ins A a G) b B → T = downCbn B → CbnWt g G (.letE e b) T
  | pair : CbnWt a G e A → CbnWt b G f B → g = lazyVec → CbnWt g G (.pair e f) (.prod a A b B)
  | inl : CbnWt a G e A → g = lazyVec → CbnWt g G (.inl e) (.sum a A b B)
  | inr : CbnWt b G e B → g = lazyVec → CbnWt g G (.inr e) (.sum a A b B)
  | seqE : CbnWt a G e .unit → CbnWt b G f T → g = plusV a b → CbnWt g G (.seqE e f) T
  | split : CbnWt a G e (.prod c A d B) → CbnWt (push p (push q b)) (ins (upCbn A) (push lazyA c) (ins B d G)) f T' →
      g = plusV a b → T = downCbn (downCbn T') → CbnWt g G (.split e f) T
  | caseE : CbnWt a G e (.sum c A d B) → CbnWt (push p b) (ins A c G) f T₁ →
      CbnWt (push q b) (ins B d G) h T₂ → g = plusV a b → T = downCbn T₁ → T = downCbn T₂ →
      CbnWt g G (.caseE e f h) T
  | abs : CbnWt (push q b) (ins A a G) e B → g = lazyVec → CbnWt g G (.abs e) (.arr a q b A B)
  | app : CbnWt a G e (.arr b q c A B) → CbnWt b G f A → g = plusV a c → T = downCbn B → CbnWt g G (.app e f) T
  | sub : CbnWt d G e A → leV g d → CbnWt g G (.sub e) A

def translateType {n : Nat} : CbnTy n → Ty n compK × Attrs n
  | .unit => (.cf .vUnit, lazyVec)
  | .sum a A b B => let (C, c) := translateType A; let (D, d) := translateType B
                     (.cf (.vSum (.vThunk (plusV a c) C) (.vThunk (plusV b d) D)), lazyVec)
  | .prod a A b B => let (C, c) := translateType A; let (D, d) := translateType B
                      (.cf (.vProd (.vThunk (plusV a c) C) (.vThunk (plusV b d) D)), lazyVec)
  | .arr a q b A B => let (C, c) := translateType A; let (D, d) := translateType B
                       (.cAbs (attrAdd q (d none)) (.vThunk (plusV a c) C) (mapTy dropA D),
                         plusV b (fun i => d (some i)))

def translateContext (G : CbnCtx n) : Ctx n := fun i =>
  let (A, a) := G i
  let (B, b) := translateType A
  .vThunk (plusV a b) B

def translateTerm {n : Nat} : Term n → Comp n
  | .var i => .force (.var i)
  | .abs e => .abs (translateTerm e)
  | .app e f => .app (translateTerm e) (.thunk (translateTerm f))
  | .letE e f => .bindC (.ret (.thunk (translateTerm e))) (translateTerm f)
  | .unit => .ret .unit
  | .seqE e f => .bindC (translateTerm e) (.seqC (.var none) (renC shift (translateTerm f)))
  | .pair e f => .ret (.pair (.thunk (translateTerm e)) (.thunk (translateTerm f)))
  | .inl e => .ret (.inl (.thunk (translateTerm e)))
  | .inr e => .ret (.inr (.thunk (translateTerm e)))
  | .split e f => .bindC (translateTerm e) (.split (.var none) (renC (liftRen (liftRen shift)) (translateTerm f)))
  | .caseE e f h => .bindC (translateTerm e) (.caseC (.var none) (renC (liftRen shift) (translateTerm f)) (renC (liftRen shift) (translateTerm h)))
  | .sub e => .sub (translateTerm e)

theorem translation_correct_returner (n : Nat) (g : Attrs n) (G : CbnCtx n) (e : Term n)
    (T : CbnTy n) (A : Ty n valK) (d : Attrs n) :
    CbnWt g G e T → (Ty.cf A, d) = translateType T →
    CWt g (translateContext G) (translateTerm e) (.cf A) := by
  sorry
end Strictness
