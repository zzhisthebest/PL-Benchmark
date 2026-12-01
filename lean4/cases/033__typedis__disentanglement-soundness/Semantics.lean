import Syntax
namespace TypeDis

deriving instance BEq for Loc, IntOp, IntCmp, BoolOp, Prim
deriving instance BEq for Expr, Func, Val

def execInt : IntOp → Int → Int → Int
  | .IntAdd => (· + ·)
  | .IntMul => (· * ·)
  | .IntSub => (· - ·)
  | .IntDiv => Int.fdiv
  | .IntMod => Int.fmod
  | .IntMin => min
  | .IntMax => max

def execCmp : IntCmp → Int → Int → Bool
  | .IntLt => fun a b => decide (a < b)
  | .IntLe => fun a b => decide (a ≤ b)
  | .IntGt => fun a b => decide (a > b)
  | .IntGe => fun a b => decide (a ≥ b)

private def asBool : Val → Option Bool
  | .VUnit => none
  | .VBool b => some b
  | .VInt _ => none
  | .VLoc _ => none
  | .VFold _ => none
  | .VCode _ => none
private def asInt : Val → Option Int
  | .VUnit => none
  | .VBool _ => none
  | .VInt i => some i
  | .VLoc _ => none
  | .VFold _ => none
  | .VCode _ => none
def evalPrim (p : Prim) (a b : Val) : Option Val :=
  match p with
  | .PrimEq => some (.VBool (a == b))
  | .PrimBoolOp op => do
    let x ← asBool a
    let y ← asBool b
    return .VBool (match op with | .BoolAnd => x && y | .BoolOr => x || y)
  | .PrimIntOp op => return .VInt (execInt op (← asInt a) (← asInt b))
  | .PrimIntCmp op => return .VBool (execCmp op (← asInt a) (← asInt b))

private def putEntry (h : List (Loc × α)) (l : Loc) (v : α) : List (Loc × α) :=
  match h with
  | [] => [(l,v)]
  | (k,w)::xs =>
    if l.address < k.address then (l,v)::(k,w)::xs
    else if l = k then (l,v)::xs else (k,w)::putEntry xs l v

private def heapEntries (xs : List (Loc × α)) := xs.foldr (fun (k,v) h => putEntry h k v) []
abbrev Heap (α : Type) := {m : List (Loc × α) // ∃ xs, m = heapEntries xs}
def emptyHeap : Heap α := ⟨[], [], rfl⟩
def heapGet (h : Heap α) (l : Loc) := h.val.lookup l
def heapPut (h : Heap α) (l : Loc) (v : α) : Heap α :=
  ⟨putEntry h.val l v, by
    obtain ⟨xs, hx⟩ := h.property
    exact ⟨(l,v)::xs, congrArg (fun m => putEntry m l v) hx⟩⟩

abbrev Store := Heap Storable
abbrev AMap := Heap Timestamp
abbrev Edge := Timestamp × Timestamp
def locE (l : Loc) := Expr.Val (.VLoc l)
def intE (i : Int) := Expr.Val (.VInt i)
def inBounds (i : Int) (xs : List Val) := 0 ≤ i ∧ i < Int.ofNat xs.length

def blockGet : List Val → Nat → Option Val
  | [], _ => none
  | v::_, 0 => some v
  | _::xs, n+1 => blockGet xs n

inductive HeadStep (G : Graph) (t : Timestamp) :
    Store → AMap → Expr → Store → AMap → Expr → Prop
  | ite (b : Bool) : HeadStep G t h a (.If (.Val (.VBool b)) e f) h a (if b then e else f)
  | letE : HeadStep G t h a (.Let x (.Val v) e) h a (substBinder x v e)
  | call : ts = vs.map Expr.Val → args.length = ts.length → locsExpr code = [] →
      HeadStep G t h a (.Call (.Val (.VCode (.Lam self args code))) ts) h a
        (substs ((self::args).zip (.VCode (.Lam self args code)::vs)) code)
  | callClo : heapGet h l = some (.SClo self args body) → ts = vs.map Expr.Val → args.length = ts.length →
      HeadStep G t h a (.Call (locE l) ts) h a (substs ((self::args).zip (.VLoc l::vs)) body)
  | prim : evalPrim p v w = some r → HeadStep G t h a (.CallPrim p (.Val v) (.Val w)) h a (.Val r)
  | func : heapGet h l = none → heapGet a l = none →
      HeadStep G t h a (.Clo (.Lam self args code)) (heapPut h l (.SClo self args code)) (heapPut a l t) (locE l)
  | alloc : 0 < n → heapGet h l = none → heapGet a l = none →
      HeadStep G t h a (.Alloc (intE n) (.Val v)) (heapPut h l (.SBlock (List.replicate n.toNat v))) (heapPut a l t) (locE l)
  | load : heapGet h l = some (.SBlock bs) → inBounds i bs → blockGet bs i.toNat = some v →
      HeadStep G t h a (.Load (locE l) (intE i)) h a (.Val v)
  | store : heapGet h l = some (.SBlock bs) → inBounds i bs →
      HeadStep G t h a (.Store (locE l) (intE i) (.Val v)) (heapPut h l (.SBlock (bs.set i.toNat v))) a (.Val .VUnit)
  | prod : heapGet h l = none → heapGet a l = none →
      HeadStep G t h a (.Prod (.Val v) (.Val w)) (heapPut h l (.SProd v w)) (heapPut a l t) (locE l)
  | proj (b : Bool) : heapGet h l = some (.SProd v w) →
      HeadStep G t h a (if b then .Fst (locE l) else .Snd (locE l)) h a (.Val (if b then v else w))
  | length : heapGet h l = some (.SBlock bs) → HeadStep G t h a (.Length (locE l)) h a (intE bs.length)
  | cas : inBounds i bs → heapGet h l = some (.SBlock bs) → blockGet bs i.toNat = some v₀ →
      HeadStep G t h a (.CAS (locE l) (intE i) (.Val v) (.Val w))
        (if v == v₀ then heapPut h l (.SBlock (bs.set i.toNat w)) else h) a (.Val (.VBool (v == v₀)))
  | fold : HeadStep G t h a (.Fold (.Val v)) h a (.Val (.VFold v))
  | unfoldFold : HeadStep G t h a (.Unfold (.Val (.VFold v))) h a (.Val v)
  | inj (b : Bool) : heapGet h l = none → heapGet a l = none →
      HeadStep G t h a (if b then .InL (.Val v) else .InR (.Val v))
        (heapPut h l (if b then .SInL v else .SInR v)) (heapPut a l t) (locE l)
  | caseE (b : Bool) : heapGet h l = some (if b then .SInL vl else .SInR vr) →
      HeadStep G t h a (.Case (locE l) xl el xr er) h a (if b then substBinder xl vl el else substBinder xr vr er)

inductive RTC (r : α → α → Prop) : α → α → Prop
  | refl : RTC r x x
  | step : r x y → RTC r y z → RTC r x z

private def insertEdge (e : Edge) : List Edge → List Edge
  | [] => [e]
  | f::fs =>
    if e = f then f::fs
    else if (e.1.index < f.1.index ∨ (e.1 = f.1 ∧ e.2.index < f.2.index)) then e::f::fs
    else f::insertEdge e fs

private def graphEdges (xs : List Edge) := xs.foldr insertEdge []
abbrev Graph := {es : List Edge // ∃ xs, es = graphEdges xs}
def singletonEdge (e : Edge) : Graph := ⟨[e], [e], rfl⟩
def addEdge (e : Edge) (g : Graph) : Graph :=
  ⟨insertEdge e g.val, by
    obtain ⟨xs,hx⟩ := g.property
    exact ⟨e::xs, congrArg (insertEdge e) hx⟩⟩

def vertex (g : Graph) (t : Timestamp) := ∃ e ∈ g.val, e.1 = t ∨ e.2 = t
def reachable (g : Graph) := RTC (fun u v => (u,v) ∈ g.val)
inductive Tree
  | leaf : Timestamp → Tree
  | node : Timestamp → Tree → Tree → Tree

def frontier : Tree → List Timestamp
  | .leaf t => [t]
  | .node _ l r => frontier l ++ frontier r

def isLeaf : Tree → Bool
  | .leaf _ => true
  | .node _ _ _ => false

structure State where
  store : Store
  alloc : AMap
  graph : Graph
  tree : Tree
  expr : Expr

inductive Sched : State → State → Prop
  | head : HeadStep g t h a e h' a' e' → Sched ⟨h,a,g,.leaf t,e⟩ ⟨h',a',g,.leaf t,e'⟩
  | fork : ¬ vertex g l → ¬ vertex g r → l ≠ r →
      Sched ⟨h,a,g,.leaf t,.Par (.Val v) (.Val w)⟩
        ⟨h,a,addEdge (t,l) (addEdge (t,r) g),.node t (.leaf l) (.leaf r),
          .RunPar (.Call (.Val v) [.Val .VUnit]) (.Call (.Val w) [.Val .VUnit])⟩
  | join : heapGet h p = none → heapGet a p = none →
      Sched ⟨h,a,g,.node t (.leaf l) (.leaf r),.RunPar (.Val v) (.Val w)⟩
        ⟨heapPut h p (.SProd v w),heapPut a p t,addEdge (r,t) (addEdge (l,t) g),.leaf t,locE p⟩

inductive Step : State → State → Prop
  | head : Sched s s' → Step s s'
  | bind : Step ⟨h,a,g,t,e⟩ ⟨h',a',g',t',e'⟩ →
      Step ⟨h,a,g,t,fillItem k e⟩ ⟨h',a',g',t',fillItem k e'⟩
  | parL : Step ⟨h,a,g,l,e⟩ ⟨h',a',g',l',e'⟩ →
      Step ⟨h,a,g,.node t l r,.RunPar e f⟩ ⟨h',a',g',.node t l' r,.RunPar e' f⟩
  | parR : Step ⟨h,a,g,r,f⟩ ⟨h',a',g',r',f'⟩ →
      Step ⟨h,a,g,.node t l r,.RunPar e f⟩ ⟨h',a',g',.node t l r',.RunPar e f'⟩

inductive OOB (h : Store) : Expr → Prop
  | alloc : ¬ 0 < i → OOB h (.Alloc (intE i) (.Val v))
  | load : heapGet h l = some (.SBlock bs) → ¬ inBounds i bs → OOB h (.Load (locE l) (intE i))
  | cas : heapGet h l = some (.SBlock bs) → ¬ inBounds i bs → OOB h (.CAS (locE l) (intE i) (.Val v) (.Val w))
  | store : heapGet h l = some (.SBlock bs) → ¬ inBounds i bs → OOB h (.Store (locE l) (intE i) (.Val v))

inductive Reducible : Bool → State → Prop
  | sched : Sched s s' → Reducible b s
  | oob : OOB h e → Reducible true ⟨h,a,g,.leaf t,e⟩
  | ctx : Reducible b ⟨h,a,g,t,e⟩ → Reducible b ⟨h,a,g,t,fillItem k e⟩
  | par : (¬ isVal e ∨ ¬ isVal f) →
      (¬ isVal e → Reducible b ⟨h,a,g,l,e⟩) → (¬ isVal f → Reducible b ⟨h,a,g,r,f⟩) →
      Reducible b ⟨h,a,g,.node t l r,.RunPar e f⟩

def allAbef (g : Graph) (a : AMap) (t : Timestamp) (ls : List Loc) :=
  ∀ l ∈ ls, ∃ v, heapGet a l = some v ∧ reachable g v t

inductive Disentangled (g : Graph) (a : AMap) : Tree → Expr → Prop
  | leaf : allAbef g a t (locsExpr e) → Disentangled g a (.leaf t) e
  | bind : Disentangled g a (.node t l r) e →
      (∀ v ∈ frontier l ++ frontier r, allAbef g a v (locsCtx k)) →
      Disentangled g a (.node t l r) (fillItem k e)
  | par : Disentangled g a l e → Disentangled g a r f → Disentangled g a (.node t l r) (.RunPar e f)

def safe (b : Bool) (s : State) := (isVal s.expr ∧ isLeaf s.tree) ∨ Reducible b s
def alwaysSafeAndDisentangled (b : Bool) (e : Expr) := ∀ t s,
  RTC Step ⟨emptyHeap,emptyHeap,singletonEdge (t,t),.leaf t,e⟩ s → safe b s ∧ Disentangled s.graph s.alloc s.tree s.expr

end TypeDis
