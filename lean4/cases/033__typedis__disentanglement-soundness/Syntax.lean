namespace TypeDis

abbrev Name := List UInt8
abbrev Binder := Option Name
structure Loc where
  address : Int
  deriving DecidableEq
structure Timestamp where
  index : Nat
  deriving DecidableEq
inductive IntOp
  | IntAdd | IntMul | IntSub | IntDiv | IntMod | IntMin | IntMax
  deriving DecidableEq
inductive IntCmp
  | IntLt | IntLe | IntGt | IntGe
  deriving DecidableEq
inductive BoolOp
  | BoolAnd | BoolOr
  deriving DecidableEq
inductive Prim
  | PrimEq
  | PrimBoolOp : BoolOp → Prim
  | PrimIntOp : IntOp → Prim
  | PrimIntCmp : IntCmp → Prim
  deriving DecidableEq

mutual
  inductive Expr
    | Val : Val → Expr
    | Clo : Func → Expr
    | Var : Name → Expr
    | Call : Expr → List Expr → Expr
    | CallPrim : Prim → Expr → Expr → Expr
    | If : Expr → Expr → Expr → Expr
    | Let : Binder → Expr → Expr → Expr
    | Prod : Expr → Expr → Expr
    | Fst : Expr → Expr
    | Snd : Expr → Expr
    | InL : Expr → Expr
    | InR : Expr → Expr
    | Case : Expr → Binder → Expr → Binder → Expr → Expr
    | Alloc : Expr → Expr → Expr
    | Load : Expr → Expr → Expr
    | Store : Expr → Expr → Expr → Expr
    | Length : Expr → Expr
    | Par : Expr → Expr → Expr
    | RunPar : Expr → Expr → Expr
    | CAS : Expr → Expr → Expr → Expr → Expr
    | Fold : Expr → Expr
    | Unfold : Expr → Expr
  inductive Func
    | Lam : Binder → List Binder → Expr → Func
  inductive Val
    | VUnit : Val
    | VBool : Bool → Val
    | VInt : Int → Val
    | VLoc : Loc → Val
    | VFold : Val → Val
    | VCode : Func → Val
end

inductive Ctx
  | CtxCall1 : Val → List Val → List Expr → Ctx
  | CtxCall2 : List Expr → Ctx
  | CtxCallPrim1 : Prim → Expr → Ctx
  | CtxCallPrim2 : Prim → Val → Ctx
  | CtxIf : Expr → Expr → Ctx
  | CtxLet : Binder → Expr → Ctx
  | CtxAlloc1 : Expr → Ctx
  | CtxAlloc2 : Val → Ctx
  | CtxLoad1 : Expr → Ctx
  | CtxLoad2 : Val → Ctx
  | CtxStore1 : Expr → Expr → Ctx
  | CtxStore2 : Val → Expr → Ctx
  | CtxStore3 : Val → Val → Ctx
  | CtxLength : Ctx
  | CtxPair1 : Expr → Ctx
  | CtxPair2 : Val → Ctx
  | CtxFst : Ctx
  | CtxSnd : Ctx
  | CtxInL : Ctx
  | CtxInR : Ctx
  | CtxCase : Binder → Expr → Binder → Expr → Ctx
  | CtxCas1 : Expr → Expr → Expr → Ctx
  | CtxCas2 : Val → Expr → Expr → Ctx
  | CtxCas3 : Val → Val → Expr → Ctx
  | CtxCas4 : Val → Val → Val → Ctx
  | CtxPar1 : Expr → Ctx
  | CtxPar2 : Val → Ctx
  | CtxFold : Ctx
  | CtxUnfold : Ctx

inductive Storable
  | SBlock : List Val → Storable
  | SProd : Val → Val → Storable
  | SInL : Val → Storable
  | SInR : Val → Storable
  | SClo : Binder → List Binder → Expr → Storable

def isVal : Expr → Bool
  | .Val _ => true
  | .Clo _ => false
  | .Var _ => false
  | .Call _ _ => false
  | .CallPrim _ _ _ => false
  | .If _ _ _ => false
  | .Let _ _ _ => false
  | .Prod _ _ => false
  | .Fst _ => false
  | .Snd _ => false
  | .InL _ => false
  | .InR _ => false
  | .Case _ _ _ _ _ => false
  | .Alloc _ _ => false
  | .Load _ _ => false
  | .Store _ _ _ => false
  | .Length _ => false
  | .Par _ _ => false
  | .RunPar _ _ => false
  | .CAS _ _ _ _ => false
  | .Fold _ => false
  | .Unfold _ => false

def fillItem (k : Ctx) (e : Expr) : Expr :=
  match k with
  | .CtxCall1 e' vs ts => .Call (.Val e') (vs.map Expr.Val ++ e :: ts)
  | .CtxCall2 ts => .Call e ts
  | .CtxCallPrim1 p e2 => .CallPrim p e e2
  | .CtxCallPrim2 p v => .CallPrim p (.Val v) e
  | .CtxIf e2 e3 => .If e e2 e3
  | .CtxLet x e2 => .Let x e e2
  | .CtxAlloc1 e' => .Alloc e e'
  | .CtxAlloc2 v => .Alloc (.Val v) e
  | .CtxLoad1 e2 => .Load e e2
  | .CtxLoad2 v => .Load (.Val v) e
  | .CtxStore1 e1 e2 => .Store e e1 e2
  | .CtxStore2 v e2 => .Store (.Val v) e e2
  | .CtxStore3 v1 v2 => .Store (.Val v1) (.Val v2) e
  | .CtxLength => .Length e
  | .CtxPair1 e2 => .Prod e e2
  | .CtxPair2 v1 => .Prod (.Val v1) e
  | .CtxFst => .Fst e
  | .CtxSnd => .Snd e
  | .CtxInL => .InL e
  | .CtxInR => .InR e
  | .CtxCase xl el xr er => .Case e xl el xr er
  | .CtxCas1 e1 e2 e3 => .CAS e e1 e2 e3
  | .CtxCas2 v e2 e3 => .CAS (.Val v) e e2 e3
  | .CtxCas3 v1 v2 e3 => .CAS (.Val v1) (.Val v2) e e3
  | .CtxCas4 v1 v2 v3 => .CAS (.Val v1) (.Val v2) (.Val v3) e
  | .CtxPar1 e1 => .Par e e1
  | .CtxPar2 v1 => .Par (.Val v1) e
  | .CtxFold => .Fold e
  | .CtxUnfold => .Unfold e

def locsVal : Val → List Loc
  | .VLoc l => [l]
  | .VFold v => locsVal v
  | .VUnit => []
  | .VBool _ => []
  | .VInt _ => []
  | .VCode _ => []

mutual
  def locsExpr : Expr → List Loc
    | .Val a0 => locsVal a0
    | .Clo a0 => locsFunc a0
    | .Var a0 => []
    | .Call a0 a1 => locsExpr a0 ++ locsList a1
    | .CallPrim a0 a1 a2 => locsExpr a1 ++ locsExpr a2
    | .If a0 a1 a2 => locsExpr a0 ++ locsExpr a1 ++ locsExpr a2
    | .Let a0 a1 a2 => locsExpr a1 ++ locsExpr a2
    | .Prod a0 a1 => locsExpr a0 ++ locsExpr a1
    | .Fst a0 => locsExpr a0
    | .Snd a0 => locsExpr a0
    | .InL a0 => locsExpr a0
    | .InR a0 => locsExpr a0
    | .Case a0 a1 a2 a3 a4 => locsExpr a0 ++ locsExpr a2 ++ locsExpr a4
    | .Alloc a0 a1 => locsExpr a0 ++ locsExpr a1
    | .Load a0 a1 => locsExpr a0 ++ locsExpr a1
    | .Store a0 a1 a2 => locsExpr a0 ++ locsExpr a1 ++ locsExpr a2
    | .Length a0 => locsExpr a0
    | .Par a0 a1 => locsExpr a0 ++ locsExpr a1
    | .RunPar a0 a1 => locsExpr a0 ++ locsExpr a1
    | .CAS a0 a1 a2 a3 => locsExpr a0 ++ locsExpr a1 ++ locsExpr a2 ++ locsExpr a3
    | .Fold a0 => locsExpr a0
    | .Unfold a0 => locsExpr a0
  def locsFunc : Func → List Loc
    | .Lam _ _ e => locsExpr e
  def locsList : List Expr → List Loc
    | [] => []
    | e::es => locsExpr e ++ locsList es
end

def locsCtx : Ctx → List Loc
  | .CtxCall1 a0 a1 a2 => locsVal a0 ++ List.flatMap locsVal a1 ++ locsList a2
  | .CtxCall2 a0 => locsList a0
  | .CtxCallPrim1 _ a1 => locsExpr a1
  | .CtxCallPrim2 _ a1 => locsVal a1
  | .CtxIf a0 a1 => locsExpr a0 ++ locsExpr a1
  | .CtxLet _ a1 => locsExpr a1
  | .CtxAlloc1 a0 => locsExpr a0
  | .CtxAlloc2 a0 => locsVal a0
  | .CtxLoad1 a0 => locsExpr a0
  | .CtxLoad2 a0 => locsVal a0
  | .CtxStore1 a0 a1 => locsExpr a0 ++ locsExpr a1
  | .CtxStore2 a0 a1 => locsVal a0 ++ locsExpr a1
  | .CtxStore3 a0 a1 => locsVal a0 ++ locsVal a1
  | .CtxLength  => []
  | .CtxPair1 a0 => locsExpr a0
  | .CtxPair2 a0 => locsVal a0
  | .CtxFst  => []
  | .CtxSnd  => []
  | .CtxInL  => []
  | .CtxInR  => []
  | .CtxCase _ a1 _ a3 => locsExpr a1 ++ locsExpr a3
  | .CtxCas1 a0 a1 a2 => locsExpr a0 ++ locsExpr a1 ++ locsExpr a2
  | .CtxCas2 a0 a1 a2 => locsVal a0 ++ locsExpr a1 ++ locsExpr a2
  | .CtxCas3 a0 a1 a2 => locsVal a0 ++ locsVal a1 ++ locsExpr a2
  | .CtxCas4 a0 a1 a2 => locsVal a0 ++ locsVal a1 ++ locsVal a2
  | .CtxPar1 a0 => locsExpr a0
  | .CtxPar2 a0 => locsVal a0
  | .CtxFold  => []
  | .CtxUnfold  => []

mutual
  def subst (x : Name) (v : Val) : Expr → Expr
    | .Val a0 => .Val a0
    | .Clo a0 => .Clo (substFunc x v a0)
    | .Var a0 => if x = a0 then .Val v else .Var a0
    | .Call a0 a1 => .Call (subst x v a0) (substList x v a1)
    | .CallPrim a0 a1 a2 => .CallPrim a0 (subst x v a1) (subst x v a2)
    | .If a0 a1 a2 => .If (subst x v a0) (subst x v a1) (subst x v a2)
    | .Let a0 a1 a2 => .Let a0 (subst x v a1) (if a0 = some x then a2 else subst x v a2)
    | .Prod a0 a1 => .Prod (subst x v a0) (subst x v a1)
    | .Fst a0 => .Fst (subst x v a0)
    | .Snd a0 => .Snd (subst x v a0)
    | .InL a0 => .InL (subst x v a0)
    | .InR a0 => .InR (subst x v a0)
    | .Case a0 a1 a2 a3 a4 => .Case (subst x v a0) a1 (if a1 = some x then a2 else subst x v a2) a3 (if a3 = some x then a4 else subst x v a4)
    | .Alloc a0 a1 => .Alloc (subst x v a0) (subst x v a1)
    | .Load a0 a1 => .Load (subst x v a0) (subst x v a1)
    | .Store a0 a1 a2 => .Store (subst x v a0) (subst x v a1) (subst x v a2)
    | .Length a0 => .Length (subst x v a0)
    | .Par a0 a1 => .Par (subst x v a0) (subst x v a1)
    | .RunPar a0 a1 => .RunPar (subst x v a0) (subst x v a1)
    | .CAS a0 a1 a2 a3 => .CAS (subst x v a0) (subst x v a1) (subst x v a2) (subst x v a3)
    | .Fold a0 => .Fold (subst x v a0)
    | .Unfold a0 => .Unfold (subst x v a0)
  def substFunc (x : Name) (v : Val) : Func → Func
    | .Lam f ys e => if (f::ys).any (· == some x) then .Lam f ys e else .Lam f ys (subst x v e)
  def substList (x : Name) (v : Val) : List Expr → List Expr
    | [] => []
    | e::es => subst x v e :: substList x v es
end

def substBinder (b : Binder) (v : Val) (e : Expr) := b.elim e (fun x => subst x v e)
def substs (xs : List (Binder × Val)) (e : Expr) :=
  xs.foldr (fun (b,v) acc => substBinder b v acc) e

end TypeDis
