namespace P4Cub

-- offset n denotes the strictly positive width n+1.
structure Pos where
  offset : Nat
  deriving BEq
def Pos.width (w : Pos) := w.offset+1
def Pos.add (w v : Pos) : Pos := ⟨w.offset + v.offset + 1⟩
abbrev Name := List UInt8

inductive Typ
  | bool | error
  | bit : Nat → Typ
  | int : Pos → Typ
  | varBit : Nat → Typ
  | array : Nat → Typ → Typ
  | struct : Bool → List Typ → Typ
  | var : Nat → Typ
  deriving BEq
inductive Una
  | not | bitNot | minus | isValid | setValidity : Bool → Una
inductive Bin
  | plus | plusSat | minus | minusSat | times | shl | shr | le | ge | lt | gt
  | eq | notEq | bitAnd | bitXor | bitOr | concat | and | or
inductive Lst
  | struct | array : Typ → Lst | header : Bool → Lst
  deriving BEq
inductive Exp
  | bool : Bool → Exp
  | varBit : Nat → Nat → Int → Exp
  | bit : Nat → Int → Exp
  | int : Pos → Int → Exp
  | var : Typ → Name → Nat → Exp
  | slice : Pos → Pos → Exp → Exp
  | cast : Typ → Exp → Exp
  | uop : Typ → Una → Exp → Exp
  | bop : Typ → Bin → Exp → Exp → Exp
  | lists : Lst → List Exp → Exp
  | index : Typ → Exp → Exp → Exp
  | member : Typ → Nat → Exp → Exp
  | error : Name → Exp
inductive Val
  | bool : Bool → Val
  | bit : Nat → Int → Val
  | int : Pos → Int → Val
  | varBit : Nat → Nat → Int → Val
  | lists : Lst → List Val → Val
  | error : Name → Val
  deriving BEq

inductive All (p : α → Prop) : List α → Prop
  | nil : All p []
  | cons : p x → All p xs → All p (x::xs)
inductive All₂ (p : α → β → Prop) : List α → List β → Prop
  | nil : All₂ p [] []
  | cons : p x y → All₂ p xs ys → All₂ p (x::xs) (y::ys)
def nth? : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, n+1 => nth? xs n

def upper (w : Nat) : Int := 2^w
def bitBound (w : Nat) (n : Int) := -1 < n ∧ n < upper w
def intBound (w : Pos) (n : Int) := -(upper w.offset) ≤ n ∧ n ≤ upper w.offset - 1

inductive NumericWidth : Nat → Typ → Prop
  | bit : NumericWidth w (.bit w)
  | int : NumericWidth w.width (.int w)
def Numeric (t : Typ) := ∃ w, NumericWidth w t

inductive UnaType : Una → Typ → Typ → Prop
  | not : UnaType .not .bool .bool
  | bitNot : Numeric t → UnaType .bitNot t t
  | minus : Numeric t → UnaType .minus t t
  | isValid : UnaType .isValid (.struct true ts) .bool
  | setValidity : UnaType (.setValidity b) (.struct true ts) (.struct true ts)

inductive BinType : Bin → Typ → Typ → Typ → Prop
  | plus : Numeric t → BinType .plus t t t
  | plusSat : Numeric t → BinType .plusSat t t t
  | minus : Numeric t → BinType .minus t t t
  | minusSat : Numeric t → BinType .minusSat t t t
  | times : Numeric t → BinType .times t t t
  | bitAnd : Numeric t → BinType .bitAnd t t t
  | bitXor : Numeric t → BinType .bitXor t t t
  | bitOr : Numeric t → BinType .bitOr t t t
  | le : Numeric t → BinType .le t t .bool
  | lt : Numeric t → BinType .lt t t .bool
  | ge : Numeric t → BinType .ge t t .bool
  | gt : Numeric t → BinType .gt t t .bool
  | shl : Numeric t → BinType .shl t (.bit w) t
  | shr : Numeric t → BinType .shr t (.bit w) t
  | and : BinType .and .bool .bool .bool
  | or : BinType .or .bool .bool .bool
  | eq : BinType .eq t t .bool
  | notEq : BinType .notEq t t .bool
  | concatBit : NumericWidth v t → BinType .concat (.bit w) t (.bit (w+v))
  | concatInt : NumericWidth v.width t → BinType .concat (.int w) t (.int (w.add v))
  | concatIntZero : NumericWidth 0 t → BinType .concat (.int w) t (.int w)

inductive ProperCast : Typ → Typ → Prop
  | boolBit : ProperCast .bool (.bit 1)
  | bitBool : ProperCast (.bit 1) .bool
  | bitInt : ProperCast (.bit w.width) (.int w)
  | intBit : ProperCast (.int w) (.bit w.width)
  | bitBit : ProperCast (.bit w) (.bit v)
  | intInt : ProperCast (.int w) (.int v)
  | header : ProperCast (.struct true ts) (.struct false ts)

inductive TypOK (δ : Nat) : Typ → Prop
  | bool : TypOK δ .bool
  | bit : TypOK δ (.bit w)
  | int : TypOK δ (.int w)
  | varBit : TypOK δ (.varBit w)
  | error : TypOK δ .error
  | array : TypOK δ t → TypOK δ (.array n t)
  | struct : All (TypOK δ) ts → TypOK δ (.struct b ts)
  | var : x < δ → TypOK δ (.var x)

inductive TypOKLists (δ : Nat) : Lst → Prop
  | array : TypOK δ t → TypOKLists δ (.array t)
  | struct : TypOKLists δ .struct
  | header : TypOKLists δ (.header b)
inductive TypeLstOK : Lst → Typ → List Typ → Prop
  | array : TypeLstOK (.array t) (.array w t) (List.replicate w t)
  | struct : TypeLstOK .struct (.struct false ts) ts
  | header : TypeLstOK (.header b) (.struct true ts) ts

inductive TypeVal : Val → Typ → Prop
  | bool : TypeVal (.bool b) .bool
  | bit : bitBound w n → TypeVal (.bit w n) (.bit w)
  | int : intBound w n → TypeVal (.int w n) (.int w)
  | varBit : w ≤ m → bitBound w n → TypeVal (.varBit m w n) (.varBit m)
  | lists : TypeLstOK ls t ts → All₂ TypeVal vs ts → TypeVal (.lists ls vs) t
  | error : TypeVal (.error err) .error

inductive TypeExp (δ : Nat) (Γ : List Typ) : Exp → Typ → Prop
  | bool : TypeExp δ Γ (.bool b) .bool
  | bit : bitBound w n → TypeExp δ Γ (.bit w n) (.bit w)
  | int : intBound w n → TypeExp δ Γ (.int w n) (.int w)
  | varBit : w ≤ m → bitBound w n → TypeExp δ Γ (.varBit m w n) (.varBit m)
  | var : nth? Γ x = some t → TypOK δ t → TypeExp δ Γ (.var t og x) t
  | slice : lo.width ≤ hi.width ∧ hi.width < w → NumericWidth w t →
      TypeExp δ Γ e t → TypeExp δ Γ (.slice hi lo e) (.bit (hi.width-lo.width+1))
  | cast : ProperCast s t → TypOK δ t → TypeExp δ Γ e s → TypeExp δ Γ (.cast t e) t
  | uop : UnaType op s t → TypOK δ t → TypeExp δ Γ e s → TypeExp δ Γ (.uop t op e) t
  | bop : BinType op s u t → TypOK δ t → TypeExp δ Γ e s → TypeExp δ Γ f u → TypeExp δ Γ (.bop t op e f) t
  | index : TypOK δ t → TypeExp δ Γ e (.array (upper w).toNat t) → TypeExp δ Γ f (.bit w) →
      TypeExp δ Γ (.index t e f) t
  | member : nth? ts x = some t → TypOK δ t → TypeExp δ Γ e (.struct b ts) → TypeExp δ Γ (.member t x e) t
  | lists : TypOKLists δ ls → TypeLstOK ls t ts → All₂ (TypeExp δ Γ) es ts → TypeExp δ Γ (.lists ls es) t
  | error : TypeExp δ Γ (.error err) .error

end P4Cub
