namespace SecondClass

inductive Cl where
  | first | second

def subcl : Cl → Cl → Bool
  | .second, .first => false
  | .first, _ => true
  | .second, .second => true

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

abbrev Frame (α : Type) := List α × Nat
abbrev Stack (α : Type) := List (Frame α)
abbrev StackEnv (α : Type) := List α × Frame α
inductive Ptr where
  | s0 (i : Nat) | si (i : Nat)
inductive SVal where
  | bool (b : Bool) | abs (heap : List SVal) (ptr : Ptr) (m : Cl) (y : Tm) (ret : Cl)

def lookupStack : Var → List α → Stack α → Option α
  | .v .first i, h, _ => index i h
  | .v .second i, _, (fr,off) :: _ => if off ≤ i then index (i-off) fr else none
  | .v .second _, _, [] => none

def expandStack : StackEnv α → α → Cl → StackEnv α
  | (h,fr), x, .first => (x :: h,fr)
  | (h,l,off), x, .second => (h,x :: l,off)

def frameAt (st : Stack α) : Ptr → Option (Frame α)
  | .s0 i => some ([],i)
  | .si i => index i st

mutual
inductive WfVal : Cl → SVal → Prop where
  | bool : WfVal c (.bool b)
  | first : FcEnv h → WfVal .first (.abs h (.s0 i) m t ret)
  | second : FcEnv h → WfVal .second (.abs h ptr m t ret)
inductive FcEnv : List SVal → Prop where
  | nil : FcEnv []
  | cons : WfVal .first v → FcEnv h → FcEnv (v :: h)
end

inductive ScEnv : Stack SVal → Prop where
  | nil : ScEnv []
  | cons : ScEnv s → (∀ v ∈ fr, WfVal .second v) → ScEnv ((fr,i) :: s)

def stackSplit : Stack SVal → Nat → Option (Stack SVal × Stack SVal)
  | [], _ => none
  | fr :: s, n => if (fr :: s).length = n then some ([],fr :: s)
      else (stackSplit s n).map (fun (l,r) => (fr :: l,r))

abbrev SResult := Option (Option SVal) × Stack SVal

def tevalStack : Nat → Nat → Stack SVal → List SVal → Tm → Cl → SResult
  | 0, _, over, _, _, _ => (none,over)
  | k+1, maxLen, over, h, t, n =>
    match stackSplit over maxLen with
    | none => (some none,over)
    | some (_,st) =>
      match t,n with
      | .ttrue,_ => (some (some (.bool true)),over)
      | .tfalse,_ => (some (some (.bool false)),over)
      | .var (.v .second _),.first => (some none,over)
      | .var (.v .first i),_ => (some (lookupStack (.v .first i) h st),over)
      | .var (.v .second i),.second => (some (lookupStack (.v .second i) h st),over)
      | .abs m y ret,.first =>
        match st with
        | [] => (some none,over)
        | (fr,i) :: _ => (some (some (.abs h (.s0 (i+fr.length)) m y ret)),over)
      | .abs m y ret,.second =>
        match st with
        | [] => (some none,over)
        | _ :: tl => (some (some (.abs h (.si tl.length) m y ret)),over)
      | .app f x,c =>
        match tevalStack k maxLen over h f .second with
        | (none,_) => (none,over)
        | (some none,_) | (some (some (.bool _)),_) => (some none,over)
        | (some (some (.abs cap i m y ret)),st') =>
          if subcl ret c then
            match tevalStack k maxLen st' h x m with
            | (none,_) => (none,over)
            | (some none,_) => (some none,over)
            | (some (some vx),st'') =>
              match frameAt st' i with
              | none => (some none,over)
              | some fr =>
                let (h',fr') := expandStack (expandStack (cap,fr) (.abs cap i m y ret) .second) vx m
                let frames := fr' :: st''
                let (v,finalSt) := tevalStack k frames.length frames h' y ret
                match v,ret with
                | some (some val),.second => (some (some val),finalSt)
                | _,.first => (v,over)
                | none,.second | some none,.second => (v,over)
          else (some none,over)

mutual
inductive EquivVal (s : Stack SVal) : Val → SVal → Prop where
  | bool : EquivVal s (.bool b) (.bool b)
  | abs : frameAt s ptr = some (fr,idx) → EquivEnv s (.mk h₁ h₂ idx) (h,fr,idx) →
      EquivVal s (.abs (.mk h₁ h₂ idx) m t ret) (.abs h ptr m t ret)
inductive EquivEnv (s : Stack SVal) : Env Val → StackEnv SVal → Prop where
  | mk : RelatedList s h₁ h₁s → RelatedList s h₂ h₂s →
      EquivEnv s (.mk h₁ (h₂ ++ old) old.length) (h₁s,h₂s,old.length)
inductive RelatedList (s : Stack SVal) : List Val → List SVal → Prop where
  | nil : RelatedList s [] []
  | cons : EquivVal s a b → RelatedList s as bs → RelatedList s (a :: as) (b :: bs)
end

inductive EquivOpt (st : Stack SVal) : Option Val → Option SVal → Prop where
  | stuck : EquivOpt st none none
  | val : EquivVal st v w → EquivOpt st (some v) (some w)

inductive EquivRes (st : Stack SVal) : Option (Option Val) → Option (Option SVal) → Prop where
  | time : EquivRes st none none
  | res : EquivOpt st v w → EquivRes st (some v) (some w)

theorem teval_equiv (k : Nat) (n : Cl) (t : Tm) (env : Env Val) (v : Option (Option Val))
    (s pre : Stack SVal) (fr : Frame SVal) (h : List SVal) (w : Option (Option SVal)) (st : Stack SVal) :
    teval k env t n = v →
    tevalStack k (fr :: s).length (pre ++ fr :: s) h t n = (w,st) →
    EquivEnv (fr :: s) env (h,fr) → FcEnv h → ScEnv (pre ++ fr :: s) → EquivRes st v w := by
  sorry

end SecondClass
