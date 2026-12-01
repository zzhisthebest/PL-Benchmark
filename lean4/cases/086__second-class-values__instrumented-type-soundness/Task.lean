namespace SecondClass

inductive Cl where
  | first | second

def subcl : Cl → Cl → Bool
  | .second, .first => false
  | .first, _ => true
  | .second, .second => true

inductive Ty where
  | bool | fn (a : Ty) (m : Cl) (b : Ty) (ret : Cl)
inductive Var where
  | v (scope : Cl) (idx : Nat)
inductive Tm where
  | ttrue | tfalse | var (x : Var) | app (f a : Tm) | abs (m : Cl) (y : Tm) (ret : Cl)
inductive Env (α : Type) where
  | mk (fc sc : List α) (scMin : Nat)
inductive Val where
  | bool (v : Bool)
  | abs (captured : Env Val) (m : Cl) (y : Tm) (ret : Cl)

def index (i : Nat) : List α → Option α
  | [] => none
  | a :: as => if i = as.length then some a else index i as

def lookup : Var → Env α → Option α
  | .v .first i, .mk fc _ _ => index i fc
  | .v .second i, .mk _ sc m => if m ≤ i then index i sc else none

def sanitizeAny : Env α → Nat → Env α
  | .mk fc sc _, n => .mk fc sc n
def sanitize : Cl → Env α → Env α
  | .first, e@(.mk _ sc _) => sanitizeAny e sc.length
  | .second, e => e
def expand : Env α → α → Cl → Env α
  | .mk fc sc m, x, .first => .mk (x :: fc) sc m
  | .mk fc sc m, x, .second => .mk fc (x :: sc) m
def invIdx : Env α → Nat
  | .mk _ _ n => n

inductive HasType : Env Ty → Tm → Cl → Ty → Prop where
  | ttrue : HasType g .ttrue n .bool
  | tfalse : HasType g .tfalse n .bool
  | var : lookup x (sanitize n g) = some a → HasType g (.var x) n a
  | app : HasType g f .second (.fn a m b ret) → HasType g x m a →
      subcl ret q = true → HasType g (.app f x) q b
  | abs : HasType (expand (expand (sanitize n g) (.fn a m b ret) .second) a m) y ret b →
      HasType g (.abs m y ret) n (.fn a m b ret)

def teval : Nat → Env Val → Tm → Cl → Option (Option Val)
  | 0, _, _, _ => none
  | _+1, _, .ttrue, _ => some (some (.bool true))
  | _+1, _, .tfalse, _ => some (some (.bool false))
  | _+1, e, .var x, n => some (lookup x (sanitize n e))
  | _+1, e, .abs m y ret, n => some (some (.abs (sanitize n e) m y ret))
  | k+1, e, .app f x, n =>
    match teval k e f .second with
    | none => none
    | some none | some (some (.bool _)) => some none
    | some (some (.abs cap m y ret)) =>
      if subcl ret n then
        match teval k e x m with
        | none => none
        | some none => some none
        | some (some v) => teval k (expand (expand cap (.abs cap m y ret) .second) v m) y ret
      else some none

mutual
inductive WfEnv : Env Val → Env Ty → Prop where
  | nil : WfEnv (.mk [] [] n) (.mk [] [] n)
  | cons : ValType (expand vs v n) v t → WfEnv vs ts → invIdx vs = invIdx ts →
      WfEnv (expand vs v n) (expand ts t n)
inductive ValType : Env Val → Val → Ty → Prop where
  | bool : ValType env (.bool b) .bool
  | abs : WfEnv vs ts →
      HasType (expand (expand ts (.fn a m b ret) .second) a m) y ret b →
      ValType env (.abs vs m y ret) (.fn a m b ret)
end

inductive ResType : Env Val → Option Val → Ty → Prop where
  | notStuck : ValType env v t → ResType env (some v) t

theorem full_safety : ∀ k e n ts vs res t,
    teval k vs e n = some res → HasType ts e n t → WfEnv vs ts → ResType vs res t := by
  sorry

end SecondClass
