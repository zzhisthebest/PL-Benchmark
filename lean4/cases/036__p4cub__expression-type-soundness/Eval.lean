import Syntax
namespace P4Cub

def unsigned (w : Nat) (x : Int) := x % upper w
def signed (w : Pos) (x : Int) :=
  let m := unsigned w.width x
  if m < upper w.offset then m else m - upper w.width
def satUnsigned (w : Nat) (x : Int) := min (upper w - 1) (max 0 x)
def satSigned (w : Pos) (x : Int) := min (upper w.offset - 1) (max (-(upper w.offset)) x)

def toBits : Nat → Int → List Bool → List Bool
  | 0, _, acc => acc
  | n+1, x, acc => toBits n (x / 2) ((x % 2 == 1)::acc)
def sliceBits : List Bool → Nat → Nat → List Bool → List Bool
  | [], _, _, acc => acc
  | _::xs, lo+1, hi+1, acc => sliceBits xs lo hi acc
  | _::_, _+1, 0, acc => acc
  | b::xs, 0, hi+1, acc => sliceBits xs 0 hi (b::acc)
  | b::_, 0, 0, acc => b::acc
def sliceNum (hi lo : Pos) (w : Nat) (x : Int) : Val :=
  let bits := sliceBits (toBits w x []).reverse lo.width hi.width []
  .bit bits.length (bits.foldl (fun n b => 2*n + if b then 1 else 0) 0)
def sliceVal (hi lo : Pos) : Val → Option Val
  | .bit w n => some (sliceNum hi lo w n)
  | .int w n => some (sliceNum hi lo w.width n)
  | .bool _ | .lists _ _ | .varBit _ _ _ | .error _ => none

private def boolView : Val → Option (Bool)
  | .bool b => some b
  | .int _ _ => none
  | .bit _ _ => none
  | .varBit _ _ _ => none
  | .lists _ _ => none
  | .error _ => none
private def bitView : Val → Option (Nat × Int)
  | .bool _ => none
  | .int _ _ => none
  | .bit w n => some (w,n)
  | .varBit _ _ _ => none
  | .lists _ _ => none
  | .error _ => none
private def intView : Val → Option (Pos × Int)
  | .bool _ => none
  | .int w n => some (w,n)
  | .bit _ _ => none
  | .varBit _ _ _ => none
  | .lists _ _ => none
  | .error _ => none
private def listsView : Val → Option (Lst × List Val)
  | .bool _ => none
  | .int _ _ => none
  | .bit _ _ => none
  | .varBit _ _ _ => none
  | .lists ls vs => some (ls,vs)
  | .error _ => none
private def headerFlag : Lst → Option Bool
  | .struct | .array _ => none
  | .header b => some b

def evalUna (op : Una) (v : Val) : Option Val :=
  match op with
  | .not => return .bool (!(← boolView v))
  | .bitNot | .minus => match v with
    | .bit w n => some (.bit w (unsigned w (if isMinus op then -n else upper w - 1 - n)))
    | .int w n => some (.int w (signed w (if isMinus op then -n else -(n+1))))
    | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none
  | .isValid => do
    let (ls, _) ← listsView v
    return .bool (← headerFlag ls)
  | .setValidity b => return .lists (.header b) (← listsView v).2
where
  isMinus : Una → Bool
    | .minus => true
    | .not | .bitNot | .isValid | .setValidity _ => false

def evalCast (t : Typ) (v : Val) : Option Val :=
  match t with
  | .bit w => match v with
    | .int _ n | .bit _ n => some (.bit w (unsigned w n))
    | .bool b => if w = 1 then some (.bit 1 (if b then 1 else 0)) else none
    | .varBit _ _ _ | .lists _ _ | .error _ => none
  | .int w => match v with
    | .int _ n | .bit _ n => some (.int w (signed w n))
    | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none
  | .bool => do
    let (w,n) ← bitView v
    if w = 1 then some (.bool (n != 0)) else none
  | .struct b _ => do
    let (ls,vs) ← listsView v
    let _ ← headerFlag ls
    if b then none else some (.lists .struct vs)
  | .varBit _ | .var _ | .error | .array _ _ => none

def shiftL (a b : Int) := if b < 0 then a / upper (-b).toNat else a * upper b.toNat
def shiftR (a b : Int) := shiftL a (-b)
def lowOp (f : Bool → Bool → Bool) : Nat → Int → Int → Int
  | 0, _, _ => 0
  | w+1, a, b => 2 * lowOp f w (a / 2) (b / 2) +
      (if f (a % 2 == 1) (b % 2 == 1) then 1 else 0)

private def sameNumeric (v u : Val) (f : Nat → Int → Int → Val) (g : Pos → Int → Int → Val) : Option Val :=
  match v with
  | .bit w n => return f w n (← bitView u).2
  | .int w n => return g w n (← intView u).2
  | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none

private def shiftNum (f : Int → Int → Int) (v u : Val) : Option Val := do
  let (_,b) ← bitView u
  match v with
  | .bit w a => return .bit w (unsigned w (f a b))
  | .int w a => return .int w (signed w (f a b))
  | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none

def evalBin (op : Bin) (v u : Val) : Option Val :=
  match op with
  | .plus => sameNumeric v u (fun w a b => .bit w (unsigned w (a+b)))
      (fun w a b => .int w (signed w (a+b)))
  | .minus => sameNumeric v u (fun w a b => .bit w (unsigned w (a-b)))
      (fun w a b => .int w (signed w (a-b)))
  | .times => sameNumeric v u (fun w a b => .bit w (unsigned w (a*b)))
      (fun w a b => .int w (signed w (a*b)))
  | .plusSat => sameNumeric v u (fun w a b => .bit w (satUnsigned w (a+b)))
      (fun w a b => .int w (satSigned w (a+b)))
  | .minusSat => sameNumeric v u (fun w a b => .bit w (satUnsigned w (a-b)))
      (fun w a b => .int w (satSigned w (a-b)))
  | .bitAnd => sameNumeric v u (fun w a b => .bit w (unsigned w (lowOp (· && ·) w a b)))
      (fun w a b => .int w (signed w (lowOp (· && ·) w.width a b)))
  | .bitXor => sameNumeric v u (fun w a b => .bit w (unsigned w (lowOp (· != ·) w a b)))
      (fun w a b => .int w (signed w (lowOp (· != ·) w.width a b)))
  | .bitOr => sameNumeric v u (fun w a b => .bit w (unsigned w (lowOp (· || ·) w a b)))
      (fun w a b => .int w (signed w (lowOp (· || ·) w.width a b)))
  | .lt => sameNumeric v u (fun _ a b => .bool (decide (a < b))) (fun _ a b => .bool (decide (a < b)))
  | .le => sameNumeric v u (fun _ a b => .bool (decide (a ≤ b))) (fun _ a b => .bool (decide (a ≤ b)))
  | .gt => sameNumeric v u (fun _ a b => .bool (decide (a > b))) (fun _ a b => .bool (decide (a > b)))
  | .ge => sameNumeric v u (fun _ a b => .bool (decide (a ≥ b))) (fun _ a b => .bool (decide (a ≥ b)))
  | .shl => shiftNum shiftL v u
  | .shr => shiftNum shiftR v u
  | .eq => some (.bool (v == u))
  | .notEq => some (.bool (v != u))
  | .and => return .bool ((← boolView v) && (← boolView u))
  | .or => return .bool ((← boolView v) || (← boolView u))
  | .concat =>
    match v with
    | .bit w a =>
      match u with
      | .bit k b => some (.bit (w+k) (unsigned (w+k) (shiftL a k + unsigned k b)))
      | .int k b => some (.bit (w+k.width) (unsigned (w+k.width) (shiftL a k.width + unsigned k.width b)))
      | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none
    | .int w a =>
      match u with
      | .int k b => some (.int (w.add k) (signed (w.add k) (shiftL a k.width + unsigned k.width b)))
      | .bit 0 _ => some (.int w a)
      | .bit (n+1) b =>
        let k : Pos := ⟨n⟩
        some (.int (w.add k) (signed (w.add k) (shiftL a k.width + unsigned k.width b)))
      | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none
    | .bool _ | .varBit _ _ _ | .lists _ _ | .error _ => none

inductive Eval (ε : List Val) : Exp → Val → Prop
  | bool : Eval ε (.bool b) (.bool b)
  | bit : Eval ε (.bit w n) (.bit w n)
  | int : Eval ε (.int w n) (.int w n)
  | varBit : Eval ε (.varBit m w n) (.varBit m w n)
  | var : nth? ε x = some v → Eval ε (.var t og x) v
  | slice : sliceVal hi lo v = some v' → Eval ε e v → Eval ε (.slice hi lo e) v'
  | cast : evalCast t v = some v' → Eval ε e v → Eval ε (.cast t e) v'
  | error : Eval ε (.error err) (.error err)
  | uop : evalUna op v = some v' → Eval ε e v → Eval ε (.uop t op e) v'
  | bop : evalBin op v₁ v₂ = some v → Eval ε e v₁ → Eval ε f v₂ → Eval ε (.bop t op e f) v
  | member : nth? vs x = some v → Eval ε e (.lists ls vs) → Eval ε (.member t x e) v
  | index : nth? vs n.toNat = some v → Eval ε e (.lists ls vs) → Eval ε f (.bit w n) → Eval ε (.index t e f) v
  | lists : All₂ (Eval ε) es vs → Eval ε (.lists ls es) (.lists ls vs)
end P4Cub
