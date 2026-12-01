namespace FOmegaEq
inductive Kind where | star | arr (a b : Kind)
deriving DecidableEq
open Kind
inductive TC : Kind → Type where
  | unit : TC star
  | void : TC star
  | arrow : TC (arr star (arr star star))
  | sum : TC (arr star (arr star star))
  | prod : TC (arr star (arr star star))
  | all (k) : TC (arr (arr k star) star)
  | ex (k) : TC (arr (arr k star) star)
  | recTy (k) : TC (arr (arr k k) k)
structure Ctx where
  dom : Type
  kind : dom → Kind
def mt : Ctx := ⟨Empty, Empty.elim⟩
def ext (D : Ctx) (k : Kind) : Ctx :=
  ⟨Option D.dom, fun | none => k | some x => D.kind x⟩
mutual
inductive Ty : Ctx → Kind → Type 1 where
  | var {D} (x : D.dom) : D.kind x = k → Ty D k
  | lam : Ty (ext D j) k → Ty D (arr j k)
  | app : Ty D (arr j k) → Ty D j → Ty D k
  | ctor : TC k → Ty D k
  | carr : Con D → Ty D star → Ty D star
  | cprod : Con D → Ty D star → Ty D star
inductive Con : Ctx → Type 1 where
  | eqn : Ty D k → Ty D k → Con D
end
def arrowT (a b : Ty D star) := Ty.app (.app (.ctor .arrow) a) b
def sumT (a b : Ty D star) := Ty.app (.app (.ctor .sum) a) b
def prodT (a b : Ty D star) := Ty.app (.app (.ctor .prod) a) b
def allT (t : Ty (ext D k) star) := Ty.app (.ctor (.all k)) (.lam t)
def exT (t : Ty (ext D k) star) := Ty.app (.ctor (.ex k)) (.lam t)
def fixT (t : Ty (ext D k) k) := Ty.app (.ctor (.recTy k)) (.lam t)
structure Ren (D E : Ctx) where
  f : D.dom → E.dom
  ok : ∀ x, E.kind (f x) = D.kind x
def upRen (r : Ren D E) (k) : Ren (ext D k) (ext E k) :=
  ⟨Option.map r.f, fun | none => rfl | some x => r.ok x⟩
def weaken (D : Ctx) (k) : Ren D (ext D k) := ⟨some, fun _ => rfl⟩
mutual
def tmap {D E k} (r : Ren D E) : Ty D k → Ty E k
  | .var x h => .var (r.f x) ((r.ok x).trans h)
  | .lam t => .lam (tmap (upRen r _) t)
  | .app a b => .app (tmap r a) (tmap r b)
  | .ctor c => .ctor c
  | .carr p t => .carr (cmap r p) (tmap r t)
  | .cprod p t => .cprod (cmap r p) (tmap r t)
def cmap {D E} (r : Ren D E) : Con D → Con E
  | .eqn a b => .eqn (tmap r a) (tmap r b)
end
def shift (j) (t : Ty D k) := tmap (weaken D j) t
def shiftC (j) (p : Con D) := cmap (weaken D j) p
abbrev TSub (D E : Ctx) := ∀ x : D.dom, Ty E (D.kind x)
def upSub (r : TSub D E) (j) : TSub (ext D j) (ext E j)
  | none => .var none rfl
  | some x => shift j (r x)
mutual
def tbind {D E k} (r : TSub D E) : Ty D k → Ty E k
  | .var x h => h ▸ r x
  | .lam t => .lam (tbind (upSub r _) t)
  | .app a b => .app (tbind r a) (tbind r b)
  | .ctor c => .ctor c
  | .carr p t => .carr (cbind r p) (tbind r t)
  | .cprod p t => .cprod (cbind r p) (tbind r t)
def cbind {D E} (r : TSub D E) : Con D → Con E
  | .eqn a b => .eqn (tbind r a) (tbind r b)
end
def single (s : Ty D k) : TSub (ext D k) D
  | none => s
  | some x => .var x rfl
def substT (t : Ty (ext D j) k) (s : Ty D j) := tbind (single s) t
inductive rel_app {D k} (s t : Ty D k) : {j : Kind} → Ty D j → Ty D j → Prop where
  | refl : rel_app s t s t
  | app : rel_app s t a b → rel_app s t (.app a u) (.app b u)
inductive tctd {D} : {k j : Kind} → Ty D k → TC j → Prop where
  | ctor : tctd (.ctor c) c
  | app : tctd s c → tctd (.app s t) c
inductive cdiscr : {k : Kind} → TC k → TC k → Prop where
  | d0 : cdiscr .unit .void
  | d1 : cdiscr .void .unit
  | d2 : cdiscr (TC.all k) (TC.ex k)
  | d3 : cdiscr (TC.ex k) (TC.all k)
  | d4 : cdiscr (TC.all star) (TC.recTy star)
  | d5 : cdiscr (TC.recTy star) (TC.all star)
  | d6 : cdiscr (TC.ex star) (TC.recTy star)
  | d7 : cdiscr (TC.recTy star) (TC.ex star)
  | d8 : cdiscr .arrow .sum
  | d9 : cdiscr .sum .arrow
  | d10 : cdiscr .arrow .prod
  | d11 : cdiscr .prod .arrow
  | d12 : cdiscr .prod .sum
  | d13 : cdiscr .sum .prod
def cdiscrK {k j} (a : TC k) (b : TC j) := if h : k = j then cdiscr (h ▸ a) b else True
inductive tdiscr {D} : Con D → Prop where
  | heads : tctd a c → tctd b d → cdiscrK c d → tdiscr (.eqn a b)
  | arrHead : tctd s c → tdiscr (.eqn (.carr p t) s)
  | headArr : tctd s c → tdiscr (.eqn s (.carr p t))
  | prodHead : tctd s c → tdiscr (.eqn (.cprod p t) s)
  | headProd : tctd s c → tdiscr (.eqn s (.cprod p t))
  | arrProd : tdiscr (.eqn (.carr p t) (.cprod q s))
  | prodArr : tdiscr (.eqn (.cprod q s) (.carr p t))
end FOmegaEq
