namespace RFJ

inductive Nom where | TClass (c : Nat) | TInterface (i : Nat)
open Nom
inductive FTy where | TAny | TBool | TInt | TNom (t : Nom)
open FTy
inductive UnOp where | neg
inductive BinOp where | andOp | orOp | equal
inductive Expr where
  | Bc (b : Bool) | Ic (i : Int) | BV (i : Nat) | FV (x : Nat)
  | ExpUnOp (op : UnOp) (e : Expr)
  | ExpBinOp (op : BinOp) (a b : Expr)
  | ExpFieldAccess (e : Expr) (f : Nat)
  | ExpMethodInvoc (a : Expr) (m : Nat) (b : Expr)
  | ExpNew (c : Nat) (args : List Expr)
  | ExpLet (a b : Expr)
open Expr
abbrev Preds := List Expr
inductive Ty where | TRefn (b : FTy) (ps : Preds)
open Ty
def erase : Ty → FTy | TRefn b _ => b

mutual
def isValue : Expr → Prop
  | Bc _ | Ic _ => True
  | ExpNew _ es => values es
  | BV _ | FV _ | ExpUnOp _ _ | ExpBinOp _ _ _ | ExpFieldAccess _ _ | ExpMethodInvoc _ _ _ | ExpLet _ _ => False
def values : List Expr → Prop
  | [] => True
  | e::es => isValue e ∧ values es
end

mutual
def lcAt (k : Nat) : Expr → Prop
  | Bc _ | Ic _ | FV _ => True
  | BV i => i < k
  | ExpUnOp _ e | ExpFieldAccess e _ => lcAt k e
  | ExpBinOp _ a b | ExpMethodInvoc a _ b => lcAt k a ∧ lcAt k b
  | ExpLet a b => lcAt k a ∧ lcAt (k+1) b
  | ExpNew _ es => lcList k es
def lcList (k : Nat) : List Expr → Prop
  | [] => True
  | e::es => lcAt k e ∧ lcList k es
end
def isLC := lcAt 0

-- Walk under let and through constructor argument lists.
mutual
def replaceVars (bound : Nat → Nat → Expr) (freeVar : Nat → Expr) (k : Nat) : Expr → Expr
  | Bc b => Bc b
  | Ic n => Ic n
  | BV i => bound k i
  | FV x => freeVar x
  | ExpUnOp op e => ExpUnOp op (replaceVars bound freeVar k e)
  | ExpBinOp op a b => ExpBinOp op (replaceVars bound freeVar k a) (replaceVars bound freeVar k b)
  | ExpFieldAccess e f => ExpFieldAccess (replaceVars bound freeVar k e) f
  | ExpMethodInvoc a m b => ExpMethodInvoc (replaceVars bound freeVar k a) m (replaceVars bound freeVar k b)
  | ExpLet a b => ExpLet (replaceVars bound freeVar k a) (replaceVars bound freeVar (k+1) b)
  | ExpNew c es => ExpNew c (replaceList bound freeVar k es)
def replaceList (bound : Nat → Nat → Expr) (freeVar : Nat → Expr) (k : Nat) : List Expr → List Expr
  | [] => []
  | e::es => replaceVars bound freeVar k e :: replaceList bound freeVar k es
end

def subBV_at (k : Nat) (v : Expr) := replaceVars (fun j i => if j = i then v else BV i) FV k
def open_at (k x : Nat) := subBV_at k (FV x)
def subFV (x : Nat) (v : Expr) := replaceVars (fun _ i => BV i) (fun y => if x = y then v else FV y) 0
def subBV := subBV_at 0
def unbind := open_at 0
def psubFV (x : Nat) (v : Expr) (ps : Preds) := ps.map (subFV x v)
def psubBV (v : Expr) (ps : Preds) := ps.map (subBV v)
def unbindP (x : Nat) (ps : Preds) := ps.map (unbind x)
def tsubBV_at (k : Nat) (v : Expr) : Ty → Ty
  | TRefn b ps => TRefn b (ps.map (subBV_at (k+1) v))
def tsubBV := tsubBV_at 0
def openT_at (k x : Nat) := tsubBV_at k (FV x)
def unbindT := openT_at 0
def tsubFV (x : Nat) (v : Expr) : Ty → Ty
  | TRefn b ps => TRefn b (psubFV x v ps)
def selfTy : Ty → Expr → Ty
  | TRefn b ps, e => TRefn b (ExpBinOp .equal e (BV 0) :: ps)

abbrev Env := List (Nat × Ty)
abbrev FEnv := List (Nat × FTy)
def bound_in {α} (x : Nat) (t : α) (g : List (Nat × α)) := (x,t) ∈ g
def in_env (x : Nat) (g : Env) := x ∈ g.map Prod.fst
def erase_env (g : Env) : FEnv := g.map fun (x,t) => (x,erase t)

structure Field where
  ty : Ty
  name : Nat
structure Assign where
  lhs : Expr
  rhs : Expr
structure Ctor where
  name : Nat
  fields : List Field
  args : List Nat
  assigns : List Assign
structure Method where
  result : Ty
  name : Nat
  pre : Preds
  arg : Ty
structure MethodDef where
  decl : Method
  body : Expr
structure Cls where
  name : Nat
  parent : Nat
  interfaces : List Nat
  fields : List Field
  uniqueFields : (fields.map Field.name).Nodup
  ctor : Ctor
  methods : List MethodDef
  uniqueMethods : (methods.map (fun m => m.decl.name)).Nodup
structure Iface where
  name : Nat
  methods : List Method
  uniqueMethods : (methods.map Method.name).Nodup
structure Tables where
  object : Nat
  ct : List Cls
  it : List Iface

def findRef (key : α → Nat) (n : Nat) : List α → Option α
  | [] => none
  | x::xs => if n = key x then some x else findRef key n xs
def cls (w : Tables) := fun c => findRef Cls.name c w.ct
def iface (w : Tables) := fun i => findRef Iface.name i w.it
def method (c : Cls) := fun m => findRef (fun d => d.decl.name) m c.methods
def imethod (i : Iface) := fun m => findRef Method.name m i.methods

def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, n+1 => nth xs n

inductive Fields (w : Tables) : Nat → List Field → Prop where
  | obj : Fields w w.object []
  | decl : cls w c = some d → d.name = c → Fields w d.parent fs →
      ((fs ++ d.fields).map Field.name).Nodup → Fields w c (fs ++ d.fields)

inductive MType (w : Tables) : Nat → Nat → Preds → Ty → Ty → Prop where
  | here : cls w c = some d → d.name = c → method d m = some ⟨⟨r,m,ps,t⟩,e⟩ → MType w m c ps t r
  | parent : cls w c = some d → d.name = c → method d m = none → MType w m d.parent ps t r →
      MType w m c ps t r
def MIType (w : Tables) (m i : Nat) (ps : Preds) (t r : Ty) :=
  ∃ d, iface w i = some d ∧ d.name = i ∧ imethod d m = some ⟨r,m,ps,t⟩
inductive MBody (w : Tables) : Nat → Nat → Expr → Prop where
  | here : cls w c = some d → d.name = c → method d m = some ⟨⟨r,m,ps,t⟩,e⟩ → MBody w m c e
  | parent : cls w c = some d → d.name = c → method d m = none → MBody w m d.parent e → MBody w m c e

mutual
def veq (v : Expr) (u : Expr) : Bool :=
  match v with
  | Ic a => match u with | Ic b => a == b | Bc _ | BV _ | FV _ | ExpUnOp _ _ | ExpBinOp _ _ _ | ExpFieldAccess _ _ | ExpMethodInvoc _ _ _ | ExpNew _ _ | ExpLet _ _ => false
  | Bc a => match u with | Bc b => a == b | Ic _ | BV _ | FV _ | ExpUnOp _ _ | ExpBinOp _ _ _ | ExpFieldAccess _ _ | ExpMethodInvoc _ _ _ | ExpNew _ _ | ExpLet _ _ => false
  | ExpNew c xs => match u with | ExpNew d ys => c == d && veqList xs ys | Bc _ | Ic _ | BV _ | FV _ | ExpUnOp _ _ | ExpBinOp _ _ _ | ExpFieldAccess _ _ | ExpMethodInvoc _ _ _ | ExpLet _ _ => false
  | BV _ | FV _ | ExpUnOp _ _ | ExpBinOp _ _ _ | ExpFieldAccess _ _ | ExpMethodInvoc _ _ _ | ExpLet _ _ => false
termination_by structural v
def veqList (xs ys : List Expr) : Bool :=
  match xs with
  | [] => ys.isEmpty
  | a::as_ => match ys with | [] => false | b::bs => veq a b && veqList as_ bs
termination_by structural xs
end

inductive Step (w : Tables) : Expr → Expr → Prop where
  | unCong : Step w e e' → Step w (ExpUnOp op e) (ExpUnOp op e')
  | neg : Step w (ExpUnOp .neg (Bc b)) (Bc (!b))
  | binLeft : Step w e e' → Step w (ExpBinOp op e f) (ExpBinOp op e' f)
  | binRight : isValue v → Step w e e' → Step w (ExpBinOp op v e) (ExpBinOp op v e')
  | andOp : Step w (ExpBinOp .andOp (Bc a) (Bc b)) (Bc (a && b))
  | orOp : Step w (ExpBinOp .orOp (Bc a) (Bc b)) (Bc (a || b))
  | equal : isValue a → isValue b → Step w (ExpBinOp .equal a b) (Bc (veq a b))
  | invoke1 : Step w e e' → Step w (ExpMethodInvoc e m f) (ExpMethodInvoc e' m f)
  | invoke2 : isValue v → Step w e e' → Step w (ExpMethodInvoc v m e) (ExpMethodInvoc v m e')
  | invoke3 : MBody w m c e → isValue v → isValue (ExpNew c es) →
      Step w (ExpMethodInvoc (ExpNew c es) m v) (subBV_at 1 (ExpNew c es) (subBV v e))
  | field {es : List Expr} {i : Nat} : Fields w c fs → nth fs i = some f → nth es i = some e → isValue (ExpNew c es) →
      Step w (ExpFieldAccess (ExpNew c es) f.name) e
  | fieldCong : Step w a b → Step w (ExpFieldAccess a f) (ExpFieldAccess b f)
  | newArg {i : Nat} {es es' : List Expr} : Step w e e' → nth es i = some e → nth es' i = some e' →
      (∀ j : Nat, j ≠ i → nth es j = nth es' j) → es.length = es'.length → Step w (ExpNew c es) (ExpNew c es')
  | letCong : Step w a b → Step w (ExpLet a e) (ExpLet b e)
  | letVal : isValue v → Step w (ExpLet v e) (subBV v e)

inductive EvalsTo (w : Tables) : Expr → Expr → Prop where
  | refl : EvalsTo w e e
  | step : Step w e f → EvalsTo w f g → EvalsTo w e g

inductive SubClass (w : Tables) : Nom → Nom → Prop where
  | refl : SubClass w a a
  | trans : SubClass w a b → SubClass w b c → SubClass w a c
  | inherit : cls w c = some d → d.name = c → SubClass w (TClass c) (TClass d.parent)
  | impl {i : Nat} : cls w c = some d → d.name = c → nth d.interfaces i = some j →
      SubClass w (TClass c) (TInterface j)
inductive FJSubtype (w : Tables) : FTy → FTy → Prop where
  | any : FJSubtype w t TAny
  | int : FJSubtype w TInt TInt
  | bool : FJSubtype w TBool TBool
  | nominal : SubClass w a b → FJSubtype w (TNom a) (TNom b)

abbrev CSub := List (Nat × Expr)
def cpsubst : CSub → Preds → Preds
  | [], ps => ps
  | (x,v)::rest, ps => cpsubst rest (psubFV x v ps)
def ctsubst : CSub → Ty → Ty
  | [], t => t
  | (x,v)::rest, t => ctsubst rest (tsubFV x v t)
inductive PEvalsTrue (w : Tables) : Preds → Prop where
  | nil : PEvalsTrue w []
  | cons : EvalsTo w p (Bc true) → PEvalsTrue w ps → PEvalsTrue w (p::ps)
inductive Each₂ (P : α → β → Prop) : List α → List β → Prop where
  | nil : Each₂ P [] []
  | cons : P a b → Each₂ P xs ys → Each₂ P (a::xs) (b::ys)
inductive Denotes (w : Tables) : Ty → Expr → Prop where
  | int : PEvalsTrue w (psubBV (Ic i) ps) → Denotes w (TRefn TInt ps) (Ic i)
  | bool : PEvalsTrue w (psubBV (Bc b) ps) → Denotes w (TRefn TBool ps) (Bc b)
  | obj : isValue (ExpNew c es) → PEvalsTrue w (psubBV (ExpNew c es) ps) →
      Fields w c fs → Each₂ (Denotes w) ((fs.map Field.ty).map (tsubBV (ExpNew c es))) es →
      Denotes w (TRefn (TNom (TClass c)) ps) (ExpNew c es)
  | cast : Denotes w (TRefn b₁ ps) v → FJSubtype w b₁ b → Denotes w (TRefn b ps) v
inductive DenotesEnv (w : Tables) : Env → CSub → Prop where
  | nil : DenotesEnv w [] []
  | cons : DenotesEnv w g th → ¬ in_env x g → Denotes w (ctsubst th t) v →
      DenotesEnv w ((x,t)::g) ((x,v)::th)
def LImplies (w : Tables) (g : Env) (ps qs : Preds) :=
  ∀ th, DenotesEnv w g th → PEvalsTrue w (cpsubst th ps) → PEvalsTrue w (cpsubst th qs)
inductive Subtype (w : Tables) : Env → Ty → Ty → Prop where
  | base {xs : List Nat} : FJSubtype w b₁ b₂ →
      (∀ y, y ∉ xs → LImplies w ((y,TRefn b₁ [])::g) (unbindP y p₁) (unbindP y p₂)) →
      Subtype w g (TRefn b₁ p₁) (TRefn b₂ p₂)

def tybc (b : Bool) := TRefn TBool [ExpBinOp .equal (Bc b) (BV 0)]
def tyic (i : Int) := TRefn TInt [ExpBinOp .equal (Ic i) (BV 0)]
def inTy (_ : UnOp) := TRefn TBool []
def outTy (op : UnOp) := TRefn TBool [ExpBinOp .equal (ExpUnOp op (BV 1)) (BV 0)]
def inTy₂ : BinOp → Ty × Ty
  | .equal => (TRefn TAny [],TRefn TAny [])
  | .andOp | .orOp => (TRefn TBool [],TRefn TBool [])
def outTy₂ (op : BinOp) := TRefn TBool [ExpBinOp .equal (ExpBinOp op (BV 2) (BV 1)) (BV 0)]

mutual
inductive HasFJtype (w : Tables) : FEnv → Expr → FTy → Prop where
  | bool : HasFJtype w g (Bc b) TBool
  | int : HasFJtype w g (Ic i) TInt
  | var : bound_in x b g → HasFJtype w g (FV x) b
  | unary : HasFJtype w g e (erase (inTy op)) → HasFJtype w g (ExpUnOp op e) (erase (outTy op))
  | binary : HasFJtype w g a (erase (inTy₂ op).1) → HasFJtype w g b (erase (inTy₂ op).2) →
      HasFJtype w g (ExpBinOp op a b) (erase (outTy₂ op))
  | invoke : HasFJtype w g a (TNom (TClass c)) → MType w m c ps t r → HasFJtype w g b (erase t) →
      HasFJtype w g (ExpMethodInvoc a m b) (erase r)
  | invokeI : HasFJtype w g a (TNom (TInterface c)) → MIType w m c ps t r → HasFJtype w g b (erase t) →
      HasFJtype w g (ExpMethodInvoc a m b) (erase r)
  | field {i : Nat} : HasFJtype w g e (TNom (TClass c)) → Fields w c fs → nth fs i = some f →
      HasFJtype w g (ExpFieldAccess e f.name) (erase f.ty)
  | newObj : Fields w c fs → HasFJtypeList w g es ((fs.map Field.ty).map erase) →
      HasFJtype w g (ExpNew c es) (TNom (TClass c))
  | letE {xs : List Nat} : HasFJtype w g a t →
      (∀ y, y ∉ xs → HasFJtype w ((y,t)::g) (unbind y e) u) → HasFJtype w g (ExpLet a e) u
  | sub : HasFJtype w g e a → FJSubtype w a b → HasFJtype w g e b

inductive HasFJtypeList (w : Tables) : FEnv → List Expr → List FTy → Prop where
  | nil : HasFJtypeList w g [] []
  | cons : HasFJtype w g e t → HasFJtypeList w g es ts → HasFJtypeList w g (e::es) (t::ts)
end

inductive PIsBool (w : Tables) : FEnv → Preds → Prop where
  | nil : PIsBool w g []
  | cons : HasFJtype w g p TBool → PIsBool w g ps → PIsBool w g (p::ps)
inductive WFtype (w : Tables) : Env → Ty → Prop where
  | base : WFtype w g (TRefn b [])
  | refn {xs : List Nat} : WFtype w g (TRefn b []) → ps ≠ [] →
      (∀ y, y ∉ xs → PIsBool w ((y,b)::erase_env g) (unbindP y ps)) → WFtype w g (TRefn b ps)
mutual
inductive Hastype (w : Tables) : Env → Expr → Ty → Prop where
  | bool : Hastype w g (Bc b) (tybc b)
  | int : Hastype w g (Ic i) (tyic i)
  | unary : Hastype w g e t → Subtype w g t (inTy op) → isLC e →
      Hastype w g (ExpUnOp op e) (tsubBV e (outTy op))
  | binary : Hastype w g a t → Subtype w g t (inTy₂ op).1 → Hastype w g b u →
      Subtype w g u (tsubBV a (inTy₂ op).2) → isLC a → isLC b →
      Hastype w g (ExpBinOp op a b) (tsubBV_at 1 a (tsubBV b (outTy₂ op)))
  | var : bound_in x t g → WFtype w g t → Hastype w g (FV x) (selfTy t (FV x))
  | invoke : Hastype w g a (TRefn (TNom (TClass c)) ps') → MType w m c ps t r →
      Subtype w g (TRefn (TNom (TClass c)) ps') (TRefn (TNom (TClass c)) ps) →
      Hastype w g b u → Subtype w g u (tsubBV a t) → isLC b → isLC a →
      Hastype w g (ExpMethodInvoc a m b) (selfTy (tsubBV_at 1 a (tsubBV b r)) (ExpMethodInvoc a m b))
  | invokeI : Hastype w g a (TRefn (TNom (TInterface i)) ps') → MIType w m i ps t r →
      Subtype w g (TRefn (TNom (TInterface i)) ps') (TRefn (TNom (TInterface i)) ps) →
      Hastype w g b u → Subtype w g u (tsubBV a t) → isLC b → isLC a →
      Hastype w g (ExpMethodInvoc a m b) (selfTy (tsubBV_at 1 a (tsubBV b r)) (ExpMethodInvoc a m b))
  | field {i : Nat} : isLC e → Hastype w g e (TRefn (TNom (TClass c)) ps) →
      Fields w c fs → nth fs i = some f →
      Hastype w g (ExpFieldAccess e f.name) (selfTy (tsubBV e f.ty) (ExpFieldAccess e f.name))
  | newObj : (∀ e ∈ es, isLC e) → Fields w c fs → HastypeList w g es ts →
      Each₂ (Subtype w g) ts ((fs.map Field.ty).map (tsubBV (ExpNew c es))) →
      Hastype w g (ExpNew c es) (selfTy (TRefn (TNom (TClass c)) []) (ExpNew c es))
  | letE {xs : List Nat} : WFtype w g u → Hastype w g a t →
      (∀ y, y ∉ xs → Hastype w ((y,t)::g) (unbind y e) (unbindT y u)) →
      Hastype w g (ExpLet a e) (selfTy u (ExpLet a e))
  | sub : Hastype w g e t → WFtype w g u → Subtype w g t u → Hastype w g e u

inductive HastypeList (w : Tables) : Env → List Expr → List Ty → Prop where
  | nil : HastypeList w g [] []
  | cons : Hastype w g e t → HastypeList w g es ts → HastypeList w g (e::es) (t::ts)
end

-- The class-table assumptions test whether the free-name set is empty.
mutual
def noFree : Expr → Prop
  | Bc _ | Ic _ | BV _ => True
  | FV _ => False
  | ExpUnOp _ e | ExpFieldAccess e _ => noFree e
  | ExpBinOp _ a b | ExpMethodInvoc a _ b | ExpLet a b => noFree a ∧ noFree b
  | ExpNew _ es => noFreeList es
def noFreeList : List Expr → Prop
  | [] => True
  | e::es => noFree e ∧ noFreeList es
end
def noFreeTy : Ty → Prop | TRefn _ ps => noFreeList ps

def wf_under (w : Tables) (C D : Ty) :=
  ∀ y, WFtype w [(y,C)] (openT_at 0 y D)
def wf_under2 (w : Tables) (C A D : Ty) :=
  ∀ y z, y ≠ z → WFtype w [(z,openT_at 0 y A),(y,C)] (openT_at 1 y (openT_at 0 z D))
def subtype_under (w : Tables) (C A B : Ty) :=
  ∀ y, Subtype w [(y,C)] (openT_at 0 y A) (openT_at 0 y B)
def subtype_under2 (w : Tables) (C A B D : Ty) :=
  ∀ y z, y ≠ z → Subtype w [(z,openT_at 0 y A),(y,C)]
    (openT_at 1 y (openT_at 0 z B)) (openT_at 1 y (openT_at 0 z D))
def classTy (c : Nat) (ps : Preds) := TRefn (TNom (TClass c)) ps

def overrideOK (w : Tables) (m c d : Nat) (ps : Preds) (a r : Ty) :=
  ∀ ds d₀ ps', MType w m d ps' ds d₀ →
    Subtype w [] (classTy c ps') (classTy c ps) ∧
    subtype_under w (classTy c ps') ds a ∧ subtype_under2 w (classTy c ps') ds r d₀
def implementOK (w : Tables) (c m : Nat) (r : Ty) (ps : Preds) (t : Ty) :=
  ∃ ds d₀ ps', MType w m c ps' ds d₀ ∧
    Subtype w [] (classTy c ps) (classTy c ps') ∧
    subtype_under w (classTy c ps) t ds ∧ subtype_under2 w (classTy c ps) t d₀ r
inductive MTypeOK (w : Tables) : Nat → MethodDef → Prop where
  | methodOK : cls w c = some d → d.name = c → method d m = some ⟨⟨r,m,ps,t⟩,e⟩ →
      overrideOK w m c d.parent ps t r → WFtype w [] (classTy c ps) →
      wf_under w (classTy c ps) t → wf_under2 w (classTy c ps) t r →
      (∀ y z, y ≠ z → Hastype w [(z,openT_at 0 y t),(y,classTy c ps)]
        (open_at 1 y (open_at 0 z e)) (openT_at 1 y (openT_at 0 z r))) →
      noFree e → noFreeTy t → noFreeTy r → MTypeOK w c ⟨⟨r,m,ps,t⟩,e⟩

def fieldOK (w : Tables) (c : Nat) (f : Field) :=
  noFreeTy f.ty ∧ wf_under w (classTy c []) f.ty
def classImplements (w : Tables) (c i : Nat) :=
  ∃ d, iface w i = some d ∧ d.name = i ∧ ∀ m r ps t,
    imethod d m = some ⟨r,m,ps,t⟩ → implementOK w c m r ps t
def classOK (w : Tables) (d : Cls) :=
  ∃ inherited : List Field,
    d.ctor = ⟨d.name,d.fields ++ inherited,inherited.map Field.name,
      (d.fields.map (fun f => ExpFieldAccess (BV 0) f.name)).zipWith Assign.mk
        (d.fields.map (fun f => FV f.name))⟩ ∧
    Fields w d.parent inherited ∧ ((inherited ++ d.fields).map Field.name).Nodup ∧
    (∀ m ∈ d.methods, MTypeOK w d.name m) ∧ (∀ f ∈ d.fields, fieldOK w d.name f) ∧
    cls w d.name = some d ∧ (∀ (i j : Nat), nth d.interfaces i = some j → classImplements w d.name j)
def methodOKI (w : Tables) (i : Nat) (m : Method) :=
  let t := TRefn (TNom (TInterface i)) m.pre
  WFtype w [] t ∧ wf_under w t m.arg ∧ wf_under2 w t m.arg m.result ∧
    noFreeTy m.arg ∧ noFreeTy m.result
def ifaceOK (w : Tables) (d : Iface) :=
  (∀ m ∈ d.methods, methodOKI w d.name m) ∧ iface w d.name = some d

structure TableLaws (w : Tables) : Prop where
  cok : ∀ d, cls w d.name = some d → classOK w d
  obj_notin_dom : cls w w.object = none
  iok : ∀ d, iface w d.name = some d → ifaceOK w d

inductive WFEnv (w : Tables) : Env → Prop where
  | nil : WFEnv w []
  | cons : WFEnv w g → ¬ in_env x g → WFtype w g t → WFEnv w ((x,t)::g)
def csubst : CSub → Expr → Expr
  | [], e => e
  | (x,v)::th, e => csubst th (subFV x v e)
def Terminating (w : Tables) (g : Env) (e : Expr) :=
  ∀ th, DenotesEnv w g th → ∃ e', EvalsTo w (csubst th e) e' ∧ isValue e'
def LEntails (w : Tables) (g : Env) (ps : Preds) :=
  ∀ th, DenotesEnv w g th → PEvalsTrue w (cpsubst th ps)

theorem logical_soundness (w : Tables) (_ : TableLaws w) (e _e' : Expr) (_t : Ty)
    (g : Env) (b : FTy) (ps : Preds) :
    Hastype w g e (TRefn b ps) → WFEnv w g → Terminating w g e → LEntails w g (psubBV e ps) := by
  sorry

end RFJ
