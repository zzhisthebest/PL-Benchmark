Require Import RFJ.Lists.

Require Import RFJ.Utils.

Require Import Nat.

Require Import ZArith.

Notation "'[' X ']'" := (list X) (at level 40).

Definition index := nat.

Definition vname := nat.

Definition ClassName := nat.

Definition InterfaceName := nat.

Definition FieldName := nat.

Definition MethodName := nat.

Inductive nomtype: Type :=
| TClass: ClassName -> nomtype
| TInterface: InterfaceName -> nomtype.

Inductive fjtype : Type :=
  | TAny
  | TBool
  | TInt
  | TNom: nomtype -> fjtype.

Inductive UnOp :=
  | Not.

Inductive BinOp :=
  | And
  | Or
  | Eq.

From Stdlib Require Import Lists.ListSet List PeanoNat Lia Bool Arith.
Definition names := set vname.

Definition empty := empty_set vname.

Definition singleton (x:vname) := @set_add vname Nat.eq_dec x empty.

Definition names_add := @set_add vname Nat.eq_dec.

Definition union := @set_union vname Nat.eq_dec.

Definition Elem := @set_In vname.

Inductive formE (E P BE BP:Type) : Type :=
| sBc : bool -> formE E P BE BP
| sIc : Z -> formE E P BE BP
| sBV : index -> formE E P BE BP
| sFV : vname -> formE E P BE BP
| sExpUnOp : UnOp -> E -> formE E P BE BP
| sExpBinOp : BinOp -> E -> E -> formE E P BE BP
| sExpFieldAccess : E -> FieldName -> formE E P BE BP
| sExpMethodInvoc : E -> MethodName -> E -> formE E P BE BP
| sExpNew : ClassName -> list E -> formE E P BE BP
| sExpLet : E -> BE -> formE E P BE BP.
Arguments sBc {E P BE BP} _.
Arguments sIc {E P BE BP} _.
Arguments sBV {E P BE BP} _.
Arguments sFV {E P BE BP} _.
Arguments sExpUnOp {E P BE BP} _ _.
Arguments sExpBinOp {E P BE BP} _ _ _.
Arguments sExpFieldAccess {E P BE BP} _ _.
Arguments sExpMethodInvoc {E P BE BP} _ _ _.
Arguments sExpNew {E P BE BP} _ _.
Arguments sExpLet {E P BE BP} _ _.
Inductive formP (E P BE BP:Type) : Type :=
| sPEmpty : formP E P BE BP
| sPCons : E -> P -> formP E P BE BP.
Arguments sPEmpty {E P BE BP} .
Arguments sPCons {E P BE BP} _ _.
Inductive formT (E P BE BP:Type) : Type :=
| sTRefn : fjtype -> BP -> formT E P BE BP.
Arguments sTRefn {E P BE BP} _ _.
Module Type Interface.
Parameter expr preds type ebody pbody tbody method_body return_body : Set.
Parameter Bc : bool -> expr.
Parameter Ic : Z -> expr.
Parameter BV : index -> expr.
Parameter FV : vname -> expr.
Parameter ExpUnOp : UnOp -> expr -> expr.
Parameter ExpBinOp : BinOp -> expr -> expr -> expr.
Parameter ExpFieldAccess : expr -> FieldName -> expr.
Parameter ExpMethodInvoc : expr -> MethodName -> expr -> expr.
Parameter ExpNew : ClassName -> (list expr) -> expr.
Parameter ExpLet : expr -> ebody -> expr.
Parameter viewE : expr->formE expr preds ebody pbody.
Parameter PEmpty : preds.
Parameter PCons : expr -> preds -> preds.
Parameter viewP : preds->formP expr preds ebody pbody.
Parameter TRefn : fjtype -> pbody -> type.
Parameter viewT : type->formT expr preds ebody pbody.
Parameter bindE : ((vname->expr) -> expr -> expr)->ebody.
Parameter runE : ebody->(vname->expr) -> expr -> expr.
Definition applyE b := runE b FV.
Parameter inspectE : ebody->expr.
Parameter asBodyE : expr->ebody.
Definition BodyE (f:(vname->expr) -> expr -> expr) := exists b,forall env u, f env u=runE b env u.
Parameter bind_runE : forall b,bindE (runE b)=b.
Parameter run_bindE : forall f,BodyE f -> forall env u,runE (bindE f) env u=f env u.
Parameter inspect_asBodyE : forall e,inspectE (asBodyE e)=e.
Parameter asBody_inspectE : forall b,asBodyE (inspectE b)=b.
Parameter bindP : ((vname->expr) -> expr -> preds)->pbody.
Parameter runP : pbody->(vname->expr) -> expr -> preds.
Definition applyP b := runP b FV.
Parameter inspectP : pbody->preds.
Parameter asBodyP : preds->pbody.
Definition BodyP (f:(vname->expr) -> expr -> preds) := exists b,forall env u, f env u=runP b env u.
Parameter bind_runP : forall b,bindP (runP b)=b.
Parameter run_bindP : forall f,BodyP f -> forall env u,runP (bindP f) env u=f env u.
Parameter inspect_asBodyP : forall e,inspectP (asBodyP e)=e.
Parameter asBody_inspectP : forall b,asBodyP (inspectP b)=b.
Parameter bindT : ((vname->expr) -> expr -> type)->tbody.
Parameter runT : tbody->(vname->expr) -> expr -> type.
Definition applyT b := runT b FV.
Parameter inspectT : tbody->type.
Parameter asBodyT : type->tbody.
Definition BodyT (f:(vname->expr) -> expr -> type) := exists b,forall env u, f env u=runT b env u.
Parameter bind_runT : forall b,bindT (runT b)=b.
Parameter run_bindT : forall f,BodyT f -> forall env u,runT (bindT f) env u=f env u.
Parameter inspect_asBodyT : forall e,inspectT (asBodyT e)=e.
Parameter asBody_inspectT : forall b,asBodyT (inspectT b)=b.
Parameter bindE2 : ((vname->expr) -> expr -> expr -> expr)->method_body.
Parameter runE2 : method_body->(vname->expr) -> expr -> expr -> expr.
Definition applyE2 b := runE2 b FV.
Parameter inspectE2 : method_body->expr.
Parameter asBodyE2 : expr->method_body.
Definition BodyE2 (f:(vname->expr) -> expr -> expr -> expr) := exists b,forall env u self, f env u self=runE2 b env u self.
Parameter bind_runE2 : forall b,bindE2 (runE2 b)=b.
Parameter run_bindE2 : forall f,BodyE2 f -> forall env u self,runE2 (bindE2 f) env u self=f env u self.
Parameter inspect_asBodyE2 : forall e,inspectE2 (asBodyE2 e)=e.
Parameter asBody_inspectE2 : forall b,asBodyE2 (inspectE2 b)=b.
Parameter bindT2 : ((vname->expr) -> expr -> expr -> type)->return_body.
Parameter runT2 : return_body->(vname->expr) -> expr -> expr -> type.
Definition applyT2 b := runT2 b FV.
Parameter inspectT2 : return_body->type.
Parameter asBodyT2 : type->return_body.
Definition BodyT2 (f:(vname->expr) -> expr -> expr -> type) := exists b,forall env u self, f env u self=runT2 b env u self.
Parameter bind_runT2 : forall b,bindT2 (runT2 b)=b.
Parameter run_bindT2 : forall f,BodyT2 f -> forall env u self,runT2 (bindT2 f) env u self=f env u self.
Parameter inspect_asBodyT2 : forall e,inspectT2 (asBodyT2 e)=e.
Parameter asBody_inspectT2 : forall b,asBodyT2 (inspectT2 b)=b.
Parameter isValue : expr->Prop.
Parameter isLC_at : index->expr->Prop.
Parameter isLCP_at : index->preds->Prop.
Parameter isLCT_at : index->type->Prop.
Parameter subFV : vname->expr->expr->expr.
Parameter psubFV : vname->expr->preds->preds.
Parameter tsubFV : vname->expr->type->type.
Parameter self : type->expr->type.
Parameter fv : expr->names.
Parameter free : type->names.
Parameter fvP : preds->names.
Parameter erase : type->fjtype.
Parameter veq : expr->expr->bool.
Parameter embed : (vname->expr)->expr->expr.
Definition packE (v:formE expr preds ebody pbody) : expr := match v with
| sBc p0 => Bc p0
| sIc p0 => Ic p0
| sBV p0 => BV p0
| sFV p0 => FV p0
| sExpUnOp p0 p1 => ExpUnOp p0 p1
| sExpBinOp p0 p1 p2 => ExpBinOp p0 p1 p2
| sExpFieldAccess p0 p1 => ExpFieldAccess p0 p1
| sExpMethodInvoc p0 p1 p2 => ExpMethodInvoc p0 p1 p2
| sExpNew p0 p1 => ExpNew p0 p1
| sExpLet p0 p1 => ExpLet p0 p1
end.
Parameter restoreE : forall e,packE(viewE e)=e.
Parameter view_Bc : forall p0,viewE (Bc p0)=sBc p0.
Parameter view_Ic : forall p0,viewE (Ic p0)=sIc p0.
Parameter view_BV : forall p0,viewE (BV p0)=sBV p0.
Parameter view_FV : forall p0,viewE (FV p0)=sFV p0.
Parameter view_ExpUnOp : forall p0 p1,viewE (ExpUnOp p0 p1)=sExpUnOp p0 p1.
Parameter view_ExpBinOp : forall p0 p1 p2,viewE (ExpBinOp p0 p1 p2)=sExpBinOp p0 p1 p2.
Parameter view_ExpFieldAccess : forall p0 p1,viewE (ExpFieldAccess p0 p1)=sExpFieldAccess p0 p1.
Parameter view_ExpMethodInvoc : forall p0 p1 p2,viewE (ExpMethodInvoc p0 p1 p2)=sExpMethodInvoc p0 p1 p2.
Parameter view_ExpNew : forall p0 p1,viewE (ExpNew p0 p1)=sExpNew p0 p1.
Parameter view_ExpLet : forall p0 p1,viewE (ExpLet p0 p1)=sExpLet p0 p1.
Definition packP (v:formP expr preds ebody pbody) : preds := match v with
| sPEmpty  => PEmpty 
| sPCons p0 p1 => PCons p0 p1
end.
Parameter restoreP : forall e,packP(viewP e)=e.
Parameter view_PEmpty : viewP (PEmpty )=sPEmpty .
Parameter view_PCons : forall p0 p1,viewP (PCons p0 p1)=sPCons p0 p1.
Definition packT (v:formT expr preds ebody pbody) : type := match v with
| sTRefn p0 p1 => TRefn p0 p1
end.
Parameter restoreT : forall e,packT(viewT e)=e.
Parameter view_TRefn : forall p0 p1,viewT (TRefn p0 p1)=sTRefn p0 p1.
Parameter mapE : (nat->nat->expr)->(nat->vname->expr)->nat->expr->expr.
Parameter mapP : (nat->nat->expr)->(nat->vname->expr)->nat->preds->preds.
Parameter mapT : (nat->nat->expr)->(nat->vname->expr)->nat->type->type.
Definition keepSlot (_ i:nat) := BV i.
Definition decodeName (arity d x:nat) := if x <? arity then BV (d+x) else FV (x-arity).
Definition protectName (arity x:nat) := FV (arity+x).
Definition fillSlot (u:expr) d i := if d =? i then u else BV i.
Parameter map_Bc : forall b f d p0, mapE b f d (Bc p0) = Bc p0.
Parameter names_Bc : forall p0, fv (Bc p0) = empty.
Parameter scope_Bc : forall d p0, isLC_at d (Bc p0) <-> True.
Parameter value_Bc : forall p0, isValue (Bc p0) <-> True.
Parameter map_Ic : forall b f d p0, mapE b f d (Ic p0) = Ic p0.
Parameter names_Ic : forall p0, fv (Ic p0) = empty.
Parameter scope_Ic : forall d p0, isLC_at d (Ic p0) <-> True.
Parameter value_Ic : forall p0, isValue (Ic p0) <-> True.
Parameter map_BV : forall b f d p0, mapE b f d (BV p0) = b d p0.
Parameter names_BV : forall p0, fv (BV p0) = empty.
Parameter scope_BV : forall d p0, isLC_at d (BV p0) <-> p0 < d.
Parameter value_BV : forall p0, isValue (BV p0) <-> False.
Parameter map_FV : forall b f d p0, mapE b f d (FV p0) = f d p0.
Parameter names_FV : forall p0, fv (FV p0) = singleton p0.
Parameter scope_FV : forall d p0, isLC_at d (FV p0) <-> True.
Parameter value_FV : forall p0, isValue (FV p0) <-> False.
Parameter map_ExpUnOp : forall b f d p0 p1, mapE b f d (ExpUnOp p0 p1) = ExpUnOp p0 (mapE b f d p1).
Parameter names_ExpUnOp : forall p0 p1, fv (ExpUnOp p0 p1) = fv p1.
Parameter scope_ExpUnOp : forall d p0 p1, isLC_at d (ExpUnOp p0 p1) <-> isLC_at d p1.
Parameter value_ExpUnOp : forall p0 p1, isValue (ExpUnOp p0 p1) <-> False.
Parameter map_ExpBinOp : forall b f d p0 p1 p2, mapE b f d (ExpBinOp p0 p1 p2) = ExpBinOp p0 (mapE b f d p1) (mapE b f d p2).
Parameter names_ExpBinOp : forall p0 p1 p2, fv (ExpBinOp p0 p1 p2) = union (fv p1) (fv p2).
Parameter scope_ExpBinOp : forall d p0 p1 p2, isLC_at d (ExpBinOp p0 p1 p2) <-> isLC_at d p1 /\ isLC_at d p2.
Parameter value_ExpBinOp : forall p0 p1 p2, isValue (ExpBinOp p0 p1 p2) <-> False.
Parameter map_ExpFieldAccess : forall b f d p0 p1, mapE b f d (ExpFieldAccess p0 p1) = ExpFieldAccess (mapE b f d p0) p1.
Parameter names_ExpFieldAccess : forall p0 p1, fv (ExpFieldAccess p0 p1) = fv p0.
Parameter scope_ExpFieldAccess : forall d p0 p1, isLC_at d (ExpFieldAccess p0 p1) <-> isLC_at d p0.
Parameter value_ExpFieldAccess : forall p0 p1, isValue (ExpFieldAccess p0 p1) <-> False.
Parameter map_ExpMethodInvoc : forall b f d p0 p1 p2, mapE b f d (ExpMethodInvoc p0 p1 p2) = ExpMethodInvoc (mapE b f d p0) p1 (mapE b f d p2).
Parameter names_ExpMethodInvoc : forall p0 p1 p2, fv (ExpMethodInvoc p0 p1 p2) = union (fv p0) (fv p2).
Parameter scope_ExpMethodInvoc : forall d p0 p1 p2, isLC_at d (ExpMethodInvoc p0 p1 p2) <-> isLC_at d p0 /\ isLC_at d p2.
Parameter value_ExpMethodInvoc : forall p0 p1 p2, isValue (ExpMethodInvoc p0 p1 p2) <-> False.
Parameter map_ExpNew : forall b f d p0 p1, mapE b f d (ExpNew p0 p1) = ExpNew p0 (List.map (mapE b f d) p1).
Parameter names_ExpNew : forall p0 p1, fv (ExpNew p0 p1) = List.fold_right (fun e rest=>union (fv e) rest) empty p1.
Parameter scope_ExpNew : forall d p0 p1, isLC_at d (ExpNew p0 p1) <-> Forall (isLC_at d) p1.
Parameter value_ExpNew : forall p0 p1, isValue (ExpNew p0 p1) <-> Forall isValue p1.
Parameter map_ExpLet : forall b f d p0 p1, mapE b f d (ExpLet p0 p1) = ExpLet (mapE b f d p0) (asBodyE (mapE b f (d+1) (inspectE p1))).
Parameter names_ExpLet : forall p0 p1, fv (ExpLet p0 p1) = union (fv p0) (fv (inspectE p1)).
Parameter scope_ExpLet : forall d p0 p1, isLC_at d (ExpLet p0 p1) <-> isLC_at d p0 /\ isLC_at (d+1) (inspectE p1).
Parameter value_ExpLet : forall p0 p1, isValue (ExpLet p0 p1) <-> False.
Parameter map_PEmpty : forall b f d , mapP b f d (PEmpty) = PEmpty.
Parameter names_PEmpty : fvP (PEmpty) = empty.
Parameter scope_PEmpty : forall d , isLCP_at d (PEmpty) <-> True.
Parameter map_PCons : forall b f d p0 p1, mapP b f d (PCons p0 p1) = PCons (mapE b f d p0) (mapP b f d p1).
Parameter names_PCons : forall p0 p1, fvP (PCons p0 p1) = union (fv p0) (fvP p1).
Parameter scope_PCons : forall d p0 p1, isLCP_at d (PCons p0 p1) <-> isLC_at d p0 /\ isLCP_at d p1.
Parameter map_TRefn : forall b f d p0 p1, mapT b f d (TRefn p0 p1) = TRefn p0 (asBodyP (mapP b f (d+1) (inspectP p1))).
Parameter names_TRefn : forall p0 p1, free (TRefn p0 p1) = fvP (inspectP p1).
Parameter scope_TRefn : forall d p0 p1, isLCT_at d (TRefn p0 p1) <-> isLCP_at (d+1) (inspectP p1).
Parameter quote_E : forall f, inspectE (bindE f) = mapE keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Parameter run_E : forall b env u, runE b env u=mapE (fillSlot u) (fun _=>env) 0 (inspectE b).
Parameter quote_P : forall f, inspectP (bindP f) = mapP keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Parameter run_P : forall b env u, runP b env u=mapP (fillSlot u) (fun _=>env) 0 (inspectP b).
Parameter quote_T : forall f, inspectT (bindT f) = mapT keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Parameter run_T : forall b env u, runT b env u=mapT (fillSlot u) (fun _=>env) 0 (inspectT b).
Parameter quote_E2 : forall f, inspectE2 (bindE2 f) = mapE keepSlot (decodeName 2) 0 (f (protectName 2) (FV 0) (FV 1)).
Parameter run_E2 : forall b env u self, runE2 b env u self=mapE (fun k i => if k =? i then mapE (fun d j=> if d+1 =? j then self else BV j) (fun _=>FV) k u else if k+1 =? i then self else BV i) (fun _=>env) 0 (inspectE2 b).
Parameter quote_T2 : forall f, inspectT2 (bindT2 f) = mapT keepSlot (decodeName 2) 0 (f (protectName 2) (FV 0) (FV 1)).
Parameter run_T2 : forall b env u self, runT2 b env u self=mapT (fun k i => if k =? i then mapE (fun d j=> if d+1 =? j then self else BV j) (fun _=>FV) k u else if k+1 =? i then self else BV i) (fun _=>env) 0 (inspectT2 b).
Parameter embed_map : forall env e, embed env e=mapE keepSlot (fun _=>env) 0 e.
Parameter erase_refn : forall b p,erase (TRefn b p)=b.
Parameter inductE : forall Q : expr->Prop,
 (forall (p0:bool), Q (Bc p0)) ->
 (forall (p0:Z), Q (Ic p0)) ->
 (forall (p0:index), Q (BV p0)) ->
 (forall (p0:vname), Q (FV p0)) ->
 (forall (p0:UnOp) (p1:expr), Q p1 -> Q (ExpUnOp p0 p1)) ->
 (forall (p0:BinOp) (p1:expr) (p2:expr), Q p1 -> Q p2 -> Q (ExpBinOp p0 p1 p2)) ->
 (forall (p0:expr) (p1:FieldName), Q p0 -> Q (ExpFieldAccess p0 p1)) ->
 (forall (p0:expr) (p1:MethodName) (p2:expr), Q p0 -> Q p2 -> Q (ExpMethodInvoc p0 p1 p2)) ->
 (forall (p0:ClassName) (p1:list expr), Forall Q p1 -> Q (ExpNew p0 p1)) ->
 (forall (p0:expr) (p1:ebody), Q p0 -> Q (inspectE p1) -> Q (ExpLet p0 p1)) -> forall e,Q e.
Parameter free_subst_E : forall x u e, subFV x u e=mapE keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Parameter inductP : forall Q : preds->Prop,
 (Q (PEmpty)) ->
 (forall (p0:expr) (p1:preds), Q p1 -> Q (PCons p0 p1)) -> forall e,Q e.
Parameter free_subst_P : forall x u e, psubFV x u e=mapP keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Parameter inductT : forall Q : type->Prop,
 (forall (p0:fjtype) (p1:pbody), Q (TRefn p0 p1)) -> forall e,Q e.
Parameter free_subst_T : forall x u e, tsubFV x u e=mapT keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Fixpoint equalArgs (equal:expr->expr->bool) (a b:list expr) :=
 match a,b with nil,nil => true | x::xs,y::ys => andb (equal x y) (equalArgs equal xs ys) | _,_=>false end.
Parameter veq_view : forall e a,veq e a = match viewE e,viewE a with
 | sIc i,sIc j => Z.eqb i j | sBc i,sBc j => Bool.eqb i j
 | sExpNew c es,sExpNew d fs => andb (c =? d) (equalArgs veq es fs)
 | _,_ => false end.
Parameter self_refn : forall b ps e,self (TRefn b ps) e=TRefn b (asBodyP (PCons (ExpBinOp Eq e (BV 0)) (inspectP ps))).
End Interface.
Module Export H : Interface.
Module R.
Inductive expr : Type :=
  | Bc (b : bool)
  | Ic (n : Z)
  | BV (i : index)
  | FV (x : vname)
  | ExpUnOp (o:UnOp) (e:expr)
  | ExpBinOp (o:BinOp) (e1:expr) (e2:expr)
  | ExpFieldAccess : expr -> FieldName -> expr
  | ExpMethodInvoc : expr -> MethodName -> expr -> expr
  | ExpNew : ClassName -> [expr] -> expr
  | ExpLet (e1 : expr) (e2 : expr)


with type:Type :=
  | TRefn   (b : fjtype) (ps : preds)


with preds : Type :=
  | PEmpty: preds
  | PCons (p : expr) (ps : preds).

Fixpoint erase (t0 : type) : fjtype :=
  match t0 with
  | (TRefn b r)     => b
  end.

Fixpoint isValue (e: expr) : Prop :=
  match e with
  | Bc _          => True
  | Ic _          => True
  | ExpNew c es => (fix f (es': [expr]) := match es' with | nil => True | e::es''=> isValue e /\ (f es'') end) es
  | _             => False
  end.

Fixpoint isLC_at (j_x : index) (e : expr) {struct e}: Prop  :=
  match e with
  | (Bc _)         => True
  | (Ic _)         => True
  | (BV i)         => i < j_x
  | (FV _)         => True
  | (ExpUnOp _ e1)         => isLC_at j_x e1
  | (ExpBinOp _ e1 e2)         => isLC_at j_x e1 /\ isLC_at j_x e2
  | (ExpMethodInvoc e1 m e2)         => isLC_at j_x e1 /\ isLC_at j_x e2
  | (ExpFieldAccess e1 f) => isLC_at j_x e1
  | (ExpNew c es) => (fix f (es': [expr]) := match es' with | nil => True | e::es''=> isLC_at j_x e /\ (f es'') end) es
  | (ExpLet ex e')    => isLC_at j_x ex    /\ isLC_at (j_x+1) e'
  end

with isLCT_at (j_x : index) (t0 : type) {struct t0}: Prop :=
  match t0 with
  | (TRefn   b  rs) =>  match b with
                        | _       =>            isLCP_at (j_x+1) rs
                        end
  end

with isLCP_at (j_x : index) (ps0 : preds) {struct ps0}: Prop :=
  match ps0 with
  | PEmpty       => True
  | (PCons p ps) => isLC_at j_x p /\ isLCP_at j_x ps
  end.

Definition isLC  (e  : expr)  : Prop := isLC_at  0 e.

Fixpoint open_at (j : index) (y : vname) (e : expr) {struct e} : expr :=
    match e with
    | (Bc b)             => Bc b
    | (Ic n)             => Ic n
    | (BV i)             => if j =? i then FV y else BV i
    | (FV x)             => FV x
    | (ExpUnOp op e')        => ExpUnOp op (open_at j y e')
    | (ExpBinOp op e1 e2)        => ExpBinOp op  (open_at j y e1)  (open_at j y e2)
    | (ExpMethodInvoc e1 m e2)        => ExpMethodInvoc (open_at j y e1) m (open_at j y e2)
    | (ExpFieldAccess e1 f) => ExpFieldAccess (open_at j y e1) f
    | (ExpNew c es) => ExpNew c ((fix f (es': [expr]) := match es' with | nil => nil | e::es''=> (open_at j y e) :: (f es'') end) es)
    | (ExpLet ex e')        => ExpLet   (open_at j y ex) (open_at (j+1) y e')
    end

with openT_at (j : index) (y : vname) (t0 : type)  {struct t0} : type :=
    match t0 with
    | (TRefn b ps)    => TRefn b (openP_at (j+1) y ps)
    end

with openP_at (j : index) (y : vname) (ps0 : preds)  {struct ps0} : preds  :=
    match ps0 with
    | PEmpty       => PEmpty
    | (PCons p ps) => PCons (open_at j y p) (openP_at j y ps)
    end.

Definition unbind  (y : vname) (e : expr)   : expr  :=  open_at 0 y e.

Definition unbindT (y : vname) (t : type)   : type  :=  openT_at 0 y t.

Definition unbindP (y : vname) (ps : preds) : preds :=  openP_at 0 y ps.

Fixpoint subFV (x : vname) (v_x : expr) (e0 : expr) : expr :=
  match e0 with
  | (Bc b)                    => Bc b
  | (Ic n)                    => Ic n
  | (BV i)                    => BV i
  | (FV y)                    => if x =? y then v_x else FV y
  | (ExpUnOp op e)              => ExpUnOp op (subFV x v_x e)
  | (ExpBinOp op e e')                => ExpBinOp op (subFV x v_x e)  (subFV x v_x e')
  | (ExpMethodInvoc e m e')                => ExpMethodInvoc (subFV x v_x e) m (subFV x v_x e')
  | (ExpFieldAccess e1 f) => ExpFieldAccess (subFV x v_x e1) f
  | (ExpNew c es) => ExpNew c ((fix f (es': [expr]) := match es' with | nil => nil | e::es''=> (subFV x v_x e) :: (f es'') end) es)
  | (ExpLet   e1 e2)             => ExpLet   (subFV x v_x e1) (subFV x v_x e2)
  end

with tsubFV (x : vname) (v_x : expr) (t0 : type) : type :=
    match t0 with
    | (TRefn  b r)     => TRefn b   (psubFV x v_x r)
    end

with psubFV (x : vname) (v_x : expr) (ps0 : preds) : preds :=
    match ps0 with
    | PEmpty       => PEmpty
    | (PCons p ps) => PCons (subFV x v_x p) (psubFV x v_x ps)
    end.

Fixpoint subBV_at (j : index) (v : expr)  (e : expr) {struct e} : expr :=
  match e with
  | (Bc b)             => Bc b
  | (Ic n)             => Ic n
  | (BV i)             => if j =? i then v else BV i
  | (FV x)             => FV x
  | (ExpUnOp op e)         => ExpUnOp op (subBV_at j v e)
  | (ExpBinOp op e e')         => ExpBinOp op (subBV_at j v e)  (subBV_at j v e')
  | (ExpMethodInvoc e m e')         => ExpMethodInvoc (subBV_at j v e) m (subBV_at j v e')
  | (ExpFieldAccess e1 f) => ExpFieldAccess (subBV_at j v e1) f
  | (ExpNew c es) => ExpNew c ((fix f (es': [expr]) := match es' with | nil => nil | e::es''=> (subBV_at j v e) :: (f es'') end) es)
  | (ExpLet ex e)         => ExpLet   (subBV_at j v ex) (subBV_at (j+1) v e)
  end
with tsubBV_at (j : index) (v_x : expr) (t0 : type)  {struct t0} : type :=
    match t0 with
    | (TRefn b ps)    => TRefn b (psubBV_at (j+1) v_x ps)
    end

with psubBV_at (j : index) (v_x : expr) (ps0 : preds)  {struct ps0} : preds  :=
    match ps0 with
    | PEmpty       => PEmpty
    | (PCons p ps) => PCons (subBV_at j v_x p) (psubBV_at j v_x ps)
    end.

Definition subBV  (v : expr) (e : expr)   : expr  :=  subBV_at 0 v e.

Definition tsubBV (v_x : expr) (t : type) : type  :=  tsubBV_at 0 v_x t.

Definition psubBV (v : expr) (ps : preds) : preds :=  psubBV_at 0 v ps.

Definition eqlPred (e : expr) :=  ExpBinOp (Eq) e (BV 0).

Fixpoint self (t0 : type) (e : expr) : type :=
  match t0 with
  | (TRefn b ps)      =>  TRefn b (PCons  (eqlPred e)  ps)
  end.


Fixpoint fv (e0:expr) : names :=
    match e0 with
    | (Bc _)          => empty
    | (Ic _)          => empty
    | (BV _)          => empty
    | (FV x)          => singleton x
    | (ExpUnOp op e)     => fv e
    | (ExpBinOp op e1 e2)=> union (fv e1) (fv e2)
    | (ExpMethodInvoc e1 m e2)=> union (fv e1) (fv e2)
    | (ExpFieldAccess e1 f) => fv e1
    | (ExpNew c es) => (fix f (es': [expr]) := match es' with | nil => empty | e::es''=> union (fv e) (f es'') end) es
    | (ExpLet   ex e)    => union (fv ex) (fv e)
    end

with free (t0:type) : names :=
    match t0 with
    | (TRefn b   rs)     => fvP rs
    end

with fvP (ps0:preds) : names :=
    match ps0 with
    | PEmpty       => empty
    | (PCons p ps) => union (fv p) (fvP ps)
    end.


Fixpoint veq v1 v2 :=
    match v1, v2 with
    | (Ic n1), (Ic n2) => Z.eqb n1 n2
    | (Bc n1), (Bc n2) => Bool.eqb n1 n2
    | (ExpNew c1 es1), (ExpNew c2 es2) => andb (c1 =? c2) ((fix ff es1' es2' :=
                                                    match es1' with
                                                    | nil => (match es2' with | nil => true | e2:: es2'' => false end)
                                                    | e1 :: es1'' => (match es2' with | nil => false | e2:: es2'' => andb (veq e1 e2) (ff es1'' es2'') end)
                                                    end) es1 es2)
    | _, _ => false
    end.


(* The two callbacks see the current depth. Traversal follows exactly the
   scopes of the source, including every argument of a constructor. *)
Definition action := nat -> nat -> expr.
Fixpoint mapE (b f:action) k (e:expr) : expr := match e with
| Bc x => Bc x | Ic x => Ic x | BV i => b k i | FV x => f k x
| ExpUnOp o e => ExpUnOp o (mapE b f k e)
| ExpBinOp o e a => ExpBinOp o (mapE b f k e) (mapE b f k a)
| ExpFieldAccess e n => ExpFieldAccess (mapE b f k e) n
| ExpMethodInvoc e n a => ExpMethodInvoc (mapE b f k e) n (mapE b f k a)
| ExpNew n es => ExpNew n (List.map (mapE b f k) es)
| ExpLet e a => ExpLet (mapE b f k e) (mapE b f (k+1) a)
end.
Fixpoint mapP (b f:action) k (p:preds) := match p with
| PEmpty => PEmpty | PCons e ps => PCons (mapE b f k e) (mapP b f k ps)
end.
Definition mapT (b f:action) k (t:type) := match t with
| TRefn base p => TRefn base (mapP b f (k+1) p)
end.
Definition keepB : action := fun _ i => BV i.
Definition keepF : action := fun _ x => FV x.
Definition decF (n:nat) : action := fun k x =>
 if x <? n then BV (k+x) else FV (x-n).
Definition freeProbe (n:nat) x := FV (n+x).
Definition hole1 (u:expr) : action := fun k i =>
 if k =? i then u else BV i.
Definition hole2 (u receiver:expr) : action := fun k i =>
 if k =? i then subBV_at (k+1) receiver u
 else if k+1 =? i then receiver else BV i.
Lemma fusionE e : forall k b f c g h j,
 (forall k i, mapE c g k (b k i)=h k i) ->
 (forall k x, mapE c g k (f k x)=j k x) ->
 mapE c g k (mapE b f k e) = mapE h j k e.
Proof.
  revert e; fix IH 1; intros e k b f c g h j B F; destruct e; cbn;
    try reflexivity; try apply B; try apply F; f_equal;
    try solve [apply IH; assumption].
  induction l as [|v vs Hvs]; cbn; [reflexivity|].
  f_equal; [apply IH; assumption|exact Hvs].
Qed.
Lemma fusionP p : forall k b f c g h j,
 (forall k i, mapE c g k (b k i)=h k i) ->
 (forall k x, mapE c g k (f k x)=j k x) ->
 mapP c g k (mapP b f k p) = mapP h j k p.
Proof. induction p; intros; cbn; [reflexivity|]; f_equal; eauto using fusionE. Qed.
Lemma fusionT t : forall k b f c g h j,
 (forall k i, mapE c g k (b k i)=h k i) ->
 (forall k x, mapE c g k (f k x)=j k x) ->
 mapT c g k (mapT b f k t)=mapT h j k t.
Proof. destruct t; intros; cbn; f_equal; eauto using fusionP. Qed.
Lemma idE e : forall k, mapE keepB keepF k e=e.
Proof. revert e; fix IH 1; intros e k; destruct e; cbn; try reflexivity;
 f_equal; try apply IH. induction l; cbn; [reflexivity|]; f_equal; auto. Qed.
Lemma idP p : forall k, mapP keepB keepF k p=p.
Proof. induction p; intros; cbn; [reflexivity|]; f_equal; auto using idE. Qed.
Lemma idT t : forall k, mapT keepB keepF k t=t.
Proof. destruct t; intros; cbn; f_equal; apply idP. Qed.
Lemma probe1 k i : mapE keepB (decF 1) k (hole1 (FV 0) k i)=keepB k i.
Proof. unfold hole1. destruct (Nat.eqb_spec k i); [subst i | reflexivity].
 change (BV (k+0) = BV k); f_equal; lia. Qed.
Lemma probe2 k i : mapE keepB (decF 2) k (hole2 (FV 0) (FV 1) k i)=keepB k i.
Proof. unfold hole2. destruct (Nat.eqb_spec k i); [subst i | destruct (Nat.eqb_spec (k+1) i); subst i || idtac].
 - change (BV (k+0) = BV k); f_equal; lia.
 - reflexivity.
 - reflexivity.
Qed.
Lemma probe_free n k x : mapE keepB (decF n) k (freeProbe n x)=keepF k x.
Proof. unfold freeProbe,keepF; cbn [mapE]; unfold decF.
 destruct (Nat.ltb_spec (n+x) n); [lia|f_equal;lia]. Qed.
Definition slot (n:nat) (u:expr) : action := fun k i =>
 if k+n =? i then u else BV i.
Lemma map_slot_E e : forall k n u, mapE (slot n u) keepF k e=subBV_at (k+n) u e.
Proof.
 revert e; fix IH 1; intros e k n u; destruct e; cbn; try reflexivity;
   f_equal; try solve [apply IH | rewrite IH; f_equal; lia].
 induction l as [|a l H]; cbn; [reflexivity|]; f_equal; auto.
Qed.
Lemma map_slot_P p : forall k n u, mapP (slot n u) keepF k p=psubBV_at (k+n) u p.
Proof. induction p; intros; cbn; [reflexivity|]; f_equal; auto using map_slot_E. Qed.
Lemma map_slot_T t : forall k n u, mapT (slot n u) keepF k t=tsubBV_at (k+n) u t.
Proof. destruct t; intros; cbn; f_equal; rewrite map_slot_P; f_equal; lia. Qed.
Lemma map_one_E e : forall k u, mapE (hole1 u) keepF k e=subBV_at k u e.
Proof. revert e; fix IH 1; intros e k u; destruct e; cbn; try reflexivity;
 f_equal; try apply IH. induction l; cbn; [reflexivity|]; f_equal; auto. Qed.
Lemma map_one_P p : forall k u, mapP (hole1 u) keepF k p=psubBV_at k u p.
Proof. induction p; intros; cbn; [reflexivity|]; f_equal; auto using map_one_E. Qed.
Lemma map_one_T t : forall k u, mapT (hole1 u) keepF k t=tsubBV_at k u t.
Proof. destruct t; intros; cbn; f_equal; apply map_one_P. Qed.
Lemma two_B arg self k i :
 mapE (slot 1 self) keepF k (hole1 arg k i)=hole2 arg self k i.
Proof. unfold hole1,hole2. destruct (Nat.eqb k i); [apply map_slot_E|reflexivity]. Qed.
Lemma two_F arg k x : mapE (slot 1 arg) keepF k (keepF k x)=keepF k x.
Proof. reflexivity. Qed.
Lemma map_two_E b k arg self : mapE (hole2 arg self) keepF k b =
 subBV_at (k+1) self (subBV_at k arg b).
Proof. rewrite <- map_slot_E, <- map_one_E; symmetry; apply fusionE; [apply two_B|apply two_F]. Qed.
Lemma map_two_T b k arg self : mapT (hole2 arg self) keepF k b =
 tsubBV_at (k+1) self (tsubBV_at k arg b).
Proof. rewrite <- map_slot_T, <- map_one_T; symmetry; apply fusionT; [apply two_B|apply two_F]. Qed.
Lemma open_E e : forall k x, open_at k x e=subBV_at k (FV x) e.
Proof. revert e; fix IH 1; intros e k x; destruct e; cbn; try reflexivity; f_equal; try apply IH.
 induction l; cbn; [reflexivity|]; f_equal; auto. Qed.
Lemma open_P ps : forall k x, openP_at k x ps=psubBV_at k (FV x) ps.
Proof. induction ps; intros; cbn; [reflexivity|]; f_equal; auto using open_E. Qed.
Lemma open_T t : forall k x, openT_at k x t=tsubBV_at k (FV x) t.
Proof. destruct t; intros; cbn; f_equal; apply open_P. Qed.
Definition replaceF x u : action := fun _ y=>if x =? y then u else FV y.
Lemma free_map_E e : forall k x u, mapE keepB (replaceF x u) k e=subFV x u e.
Proof. revert e; fix IH 1; intros e k x u; destruct e; cbn; try reflexivity;
 f_equal; try apply IH. induction l; cbn; [reflexivity|]; f_equal; auto. Qed.
Lemma free_map_P p : forall k x u, mapP keepB (replaceF x u) k p=psubFV x u p.
Proof. induction p; intros; cbn; [reflexivity|]; f_equal; auto using free_map_E. Qed.
Lemma free_map_T t : forall k x u, mapT keepB (replaceF x u) k t=tsubFV x u t.
Proof. destruct t; intros; cbn; f_equal; apply free_map_P. Qed.
End R.
Definition expr := R.expr. Definition preds := R.preds. Definition type := R.type.
Definition ebody := expr. Definition pbody := preds. Definition tbody := type.
Definition method_body := expr. Definition return_body := type.
Definition Bc:=R.Bc.
Definition Ic:=R.Ic.
Definition BV:=R.BV.
Definition FV:=R.FV.
Definition ExpUnOp:=R.ExpUnOp.
Definition ExpBinOp:=R.ExpBinOp.
Definition ExpFieldAccess:=R.ExpFieldAccess.
Definition ExpMethodInvoc:=R.ExpMethodInvoc.
Definition ExpNew:=R.ExpNew.
Definition ExpLet:=R.ExpLet.
Definition viewE (e:expr) : formE expr preds ebody pbody := match e with
| R.Bc p0 => sBc p0
| R.Ic p0 => sIc p0
| R.BV p0 => sBV p0
| R.FV p0 => sFV p0
| R.ExpUnOp p0 p1 => sExpUnOp p0 p1
| R.ExpBinOp p0 p1 p2 => sExpBinOp p0 p1 p2
| R.ExpFieldAccess p0 p1 => sExpFieldAccess p0 p1
| R.ExpMethodInvoc p0 p1 p2 => sExpMethodInvoc p0 p1 p2
| R.ExpNew p0 p1 => sExpNew p0 p1
| R.ExpLet p0 p1 => sExpLet p0 p1
end.
Definition PEmpty:=R.PEmpty.
Definition PCons:=R.PCons.
Definition viewP (e:preds) : formP expr preds ebody pbody := match e with
| R.PEmpty  => sPEmpty 
| R.PCons p0 p1 => sPCons p0 p1
end.
Definition TRefn:=R.TRefn.
Definition viewT (e:type) : formT expr preds ebody pbody := match e with
| R.TRefn p0 p1 => sTRefn p0 p1
end.
Definition bindE (f:(vname->expr) -> expr -> expr) : ebody := R.mapE R.keepB (R.decF 1) 0 (f (R.freeProbe 1) (FV 0)).
Definition runE (b:ebody) (env:vname->expr) u := R.mapE (R.hole1 u) (fun _ => env) 0 b.
Definition applyE b := runE b FV.
Definition inspectE (b:ebody) : expr := b.
Definition asBodyE (e:expr) : ebody := e.
Definition BodyE (f:(vname->expr) -> expr -> expr) := exists b,forall env u, f env u=runE b env u.
Definition bindP (f:(vname->expr) -> expr -> preds) : pbody := R.mapP R.keepB (R.decF 1) 0 (f (R.freeProbe 1) (FV 0)).
Definition runP (b:pbody) (env:vname->expr) u := R.mapP (R.hole1 u) (fun _ => env) 0 b.
Definition applyP b := runP b FV.
Definition inspectP (b:pbody) : preds := b.
Definition asBodyP (e:preds) : pbody := e.
Definition BodyP (f:(vname->expr) -> expr -> preds) := exists b,forall env u, f env u=runP b env u.
Definition bindT (f:(vname->expr) -> expr -> type) : tbody := R.mapT R.keepB (R.decF 1) 0 (f (R.freeProbe 1) (FV 0)).
Definition runT (b:tbody) (env:vname->expr) u := R.mapT (R.hole1 u) (fun _ => env) 0 b.
Definition applyT b := runT b FV.
Definition inspectT (b:tbody) : type := b.
Definition asBodyT (e:type) : tbody := e.
Definition BodyT (f:(vname->expr) -> expr -> type) := exists b,forall env u, f env u=runT b env u.
Definition bindE2 (f:(vname->expr) -> expr -> expr -> expr) : method_body := R.mapE R.keepB (R.decF 2) 0 (f (R.freeProbe 2) (FV 0) (FV 1)).
Definition runE2 (b:method_body) (env:vname->expr) u self := R.mapE (R.hole2 u self) (fun _ => env) 0 b.
Definition applyE2 b := runE2 b FV.
Definition inspectE2 (b:method_body) : expr := b.
Definition asBodyE2 (e:expr) : method_body := e.
Definition BodyE2 (f:(vname->expr) -> expr -> expr -> expr) := exists b,forall env u self, f env u self=runE2 b env u self.
Definition bindT2 (f:(vname->expr) -> expr -> expr -> type) : return_body := R.mapT R.keepB (R.decF 2) 0 (f (R.freeProbe 2) (FV 0) (FV 1)).
Definition runT2 (b:return_body) (env:vname->expr) u self := R.mapT (R.hole2 u self) (fun _ => env) 0 b.
Definition applyT2 b := runT2 b FV.
Definition inspectT2 (b:return_body) : type := b.
Definition asBodyT2 (e:type) : return_body := e.
Definition BodyT2 (f:(vname->expr) -> expr -> expr -> type) := exists b,forall env u self, f env u self=runT2 b env u self.
Definition isValue := R.isValue.
Definition isLC_at := R.isLC_at.
Definition isLCP_at := R.isLCP_at.
Definition isLCT_at := R.isLCT_at.
Definition subFV := R.subFV.
Definition psubFV := R.psubFV.
Definition tsubFV := R.tsubFV.
Definition self := R.self.
Definition fv := R.fv.
Definition free := R.free.
Definition fvP := R.fvP.
Definition erase := R.erase.
Definition veq := R.veq.
Definition embed (env:vname->expr) := R.mapE R.keepB (fun _=>env) 0.
Definition packE (v:formE expr preds ebody pbody) : expr := match v with
| sBc p0 => Bc p0
| sIc p0 => Ic p0
| sBV p0 => BV p0
| sFV p0 => FV p0
| sExpUnOp p0 p1 => ExpUnOp p0 p1
| sExpBinOp p0 p1 p2 => ExpBinOp p0 p1 p2
| sExpFieldAccess p0 p1 => ExpFieldAccess p0 p1
| sExpMethodInvoc p0 p1 p2 => ExpMethodInvoc p0 p1 p2
| sExpNew p0 p1 => ExpNew p0 p1
| sExpLet p0 p1 => ExpLet p0 p1
end.
Definition packP (v:formP expr preds ebody pbody) : preds := match v with
| sPEmpty  => PEmpty 
| sPCons p0 p1 => PCons p0 p1
end.
Definition packT (v:formT expr preds ebody pbody) : type := match v with
| sTRefn p0 p1 => TRefn p0 p1
end.
Lemma bind_runE : forall b,bindE (runE b)=b.
Proof. intro b. unfold bindE,runE. rewrite <- (R.idE b 0) at 2. apply R.fusionE; [apply R.probe1|apply R.probe_free]. Qed.
Lemma run_bindE : forall f,BodyE f -> forall env u,runE (bindE f) env u=f env u.
Proof. intros f [b E] env u; unfold bindE at 1. rewrite E. change (runE (bindE (runE b)) env u=f env u). rewrite bind_runE; symmetry; apply E. Qed.
Lemma inspect_asBodyE : forall e,inspectE (asBodyE e)=e.
Proof. reflexivity. Qed.
Lemma asBody_inspectE : forall b,asBodyE (inspectE b)=b.
Proof. reflexivity. Qed.
Lemma bind_runP : forall b,bindP (runP b)=b.
Proof. intro b. unfold bindP,runP. rewrite <- (R.idP b 0) at 2. apply R.fusionP; [apply R.probe1|apply R.probe_free]. Qed.
Lemma run_bindP : forall f,BodyP f -> forall env u,runP (bindP f) env u=f env u.
Proof. intros f [b E] env u; unfold bindP at 1. rewrite E. change (runP (bindP (runP b)) env u=f env u). rewrite bind_runP; symmetry; apply E. Qed.
Lemma inspect_asBodyP : forall e,inspectP (asBodyP e)=e.
Proof. reflexivity. Qed.
Lemma asBody_inspectP : forall b,asBodyP (inspectP b)=b.
Proof. reflexivity. Qed.
Lemma bind_runT : forall b,bindT (runT b)=b.
Proof. intro b. unfold bindT,runT. rewrite <- (R.idT b 0) at 2. apply R.fusionT; [apply R.probe1|apply R.probe_free]. Qed.
Lemma run_bindT : forall f,BodyT f -> forall env u,runT (bindT f) env u=f env u.
Proof. intros f [b E] env u; unfold bindT at 1. rewrite E. change (runT (bindT (runT b)) env u=f env u). rewrite bind_runT; symmetry; apply E. Qed.
Lemma inspect_asBodyT : forall e,inspectT (asBodyT e)=e.
Proof. reflexivity. Qed.
Lemma asBody_inspectT : forall b,asBodyT (inspectT b)=b.
Proof. reflexivity. Qed.
Lemma bind_runE2 : forall b,bindE2 (runE2 b)=b.
Proof. intro b. unfold bindE2,runE2. rewrite <- (R.idE b 0) at 2. apply R.fusionE; [apply R.probe2|apply R.probe_free]. Qed.
Lemma run_bindE2 : forall f,BodyE2 f -> forall env u self,runE2 (bindE2 f) env u self=f env u self.
Proof. intros f [b E] env u self; unfold bindE2 at 1. rewrite E. change (runE2 (bindE2 (runE2 b)) env u self=f env u self). rewrite bind_runE2; symmetry; apply E. Qed.
Lemma inspect_asBodyE2 : forall e,inspectE2 (asBodyE2 e)=e.
Proof. reflexivity. Qed.
Lemma asBody_inspectE2 : forall b,asBodyE2 (inspectE2 b)=b.
Proof. reflexivity. Qed.
Lemma bind_runT2 : forall b,bindT2 (runT2 b)=b.
Proof. intro b. unfold bindT2,runT2. rewrite <- (R.idT b 0) at 2. apply R.fusionT; [apply R.probe2|apply R.probe_free]. Qed.
Lemma run_bindT2 : forall f,BodyT2 f -> forall env u self,runT2 (bindT2 f) env u self=f env u self.
Proof. intros f [b E] env u self; unfold bindT2 at 1. rewrite E. change (runT2 (bindT2 (runT2 b)) env u self=f env u self). rewrite bind_runT2; symmetry; apply E. Qed.
Lemma inspect_asBodyT2 : forall e,inspectT2 (asBodyT2 e)=e.
Proof. reflexivity. Qed.
Lemma asBody_inspectT2 : forall b,asBodyT2 (inspectT2 b)=b.
Proof. reflexivity. Qed.
Lemma restoreE : forall e,packE(viewE e)=e.
Proof. intros []; reflexivity. Qed.
Lemma view_Bc : forall p0,viewE (Bc p0)=sBc p0.
Proof. reflexivity. Qed.
Lemma view_Ic : forall p0,viewE (Ic p0)=sIc p0.
Proof. reflexivity. Qed.
Lemma view_BV : forall p0,viewE (BV p0)=sBV p0.
Proof. reflexivity. Qed.
Lemma view_FV : forall p0,viewE (FV p0)=sFV p0.
Proof. reflexivity. Qed.
Lemma view_ExpUnOp : forall p0 p1,viewE (ExpUnOp p0 p1)=sExpUnOp p0 p1.
Proof. reflexivity. Qed.
Lemma view_ExpBinOp : forall p0 p1 p2,viewE (ExpBinOp p0 p1 p2)=sExpBinOp p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_ExpFieldAccess : forall p0 p1,viewE (ExpFieldAccess p0 p1)=sExpFieldAccess p0 p1.
Proof. reflexivity. Qed.
Lemma view_ExpMethodInvoc : forall p0 p1 p2,viewE (ExpMethodInvoc p0 p1 p2)=sExpMethodInvoc p0 p1 p2.
Proof. reflexivity. Qed.
Lemma view_ExpNew : forall p0 p1,viewE (ExpNew p0 p1)=sExpNew p0 p1.
Proof. reflexivity. Qed.
Lemma view_ExpLet : forall p0 p1,viewE (ExpLet p0 p1)=sExpLet p0 p1.
Proof. reflexivity. Qed.
Lemma restoreP : forall e,packP(viewP e)=e.
Proof. intros []; reflexivity. Qed.
Lemma view_PEmpty : viewP (PEmpty )=sPEmpty .
Proof. reflexivity. Qed.
Lemma view_PCons : forall p0 p1,viewP (PCons p0 p1)=sPCons p0 p1.
Proof. reflexivity. Qed.
Lemma restoreT : forall e,packT(viewT e)=e.
Proof. intros []; reflexivity. Qed.
Lemma view_TRefn : forall p0 p1,viewT (TRefn p0 p1)=sTRefn p0 p1.
Proof. reflexivity. Qed.
Definition mapE := R.mapE.
Definition mapP := R.mapP.
Definition mapT := R.mapT.
Definition keepSlot (_ i:nat) := BV i.
Definition decodeName (arity d x:nat) := if x <? arity then BV (d+x) else FV (x-arity).
Definition protectName (arity x:nat) := FV (arity+x).
Definition fillSlot (u:expr) d i := if d =? i then u else BV i.
Lemma map_Bc : forall b f d p0, mapE b f d (Bc p0) = Bc p0.
Proof. reflexivity. Qed.
Lemma names_Bc : forall p0, fv (Bc p0) = empty.
Proof. reflexivity. Qed.
Lemma scope_Bc : forall d p0, isLC_at d (Bc p0) <-> True.
Proof. reflexivity. Qed.
Lemma value_Bc : forall p0, isValue (Bc p0) <-> True.
Proof. reflexivity. Qed.
Lemma map_Ic : forall b f d p0, mapE b f d (Ic p0) = Ic p0.
Proof. reflexivity. Qed.
Lemma names_Ic : forall p0, fv (Ic p0) = empty.
Proof. reflexivity. Qed.
Lemma scope_Ic : forall d p0, isLC_at d (Ic p0) <-> True.
Proof. reflexivity. Qed.
Lemma value_Ic : forall p0, isValue (Ic p0) <-> True.
Proof. reflexivity. Qed.
Lemma map_BV : forall b f d p0, mapE b f d (BV p0) = b d p0.
Proof. reflexivity. Qed.
Lemma names_BV : forall p0, fv (BV p0) = empty.
Proof. reflexivity. Qed.
Lemma scope_BV : forall d p0, isLC_at d (BV p0) <-> p0 < d.
Proof. reflexivity. Qed.
Lemma value_BV : forall p0, isValue (BV p0) <-> False.
Proof. reflexivity. Qed.
Lemma map_FV : forall b f d p0, mapE b f d (FV p0) = f d p0.
Proof. reflexivity. Qed.
Lemma names_FV : forall p0, fv (FV p0) = singleton p0.
Proof. reflexivity. Qed.
Lemma scope_FV : forall d p0, isLC_at d (FV p0) <-> True.
Proof. reflexivity. Qed.
Lemma value_FV : forall p0, isValue (FV p0) <-> False.
Proof. reflexivity. Qed.
Lemma map_ExpUnOp : forall b f d p0 p1, mapE b f d (ExpUnOp p0 p1) = ExpUnOp p0 (mapE b f d p1).
Proof. reflexivity. Qed.
Lemma names_ExpUnOp : forall p0 p1, fv (ExpUnOp p0 p1) = fv p1.
Proof. reflexivity. Qed.
Lemma scope_ExpUnOp : forall d p0 p1, isLC_at d (ExpUnOp p0 p1) <-> isLC_at d p1.
Proof. reflexivity. Qed.
Lemma value_ExpUnOp : forall p0 p1, isValue (ExpUnOp p0 p1) <-> False.
Proof. reflexivity. Qed.
Lemma map_ExpBinOp : forall b f d p0 p1 p2, mapE b f d (ExpBinOp p0 p1 p2) = ExpBinOp p0 (mapE b f d p1) (mapE b f d p2).
Proof. reflexivity. Qed.
Lemma names_ExpBinOp : forall p0 p1 p2, fv (ExpBinOp p0 p1 p2) = union (fv p1) (fv p2).
Proof. reflexivity. Qed.
Lemma scope_ExpBinOp : forall d p0 p1 p2, isLC_at d (ExpBinOp p0 p1 p2) <-> isLC_at d p1 /\ isLC_at d p2.
Proof. reflexivity. Qed.
Lemma value_ExpBinOp : forall p0 p1 p2, isValue (ExpBinOp p0 p1 p2) <-> False.
Proof. reflexivity. Qed.
Lemma map_ExpFieldAccess : forall b f d p0 p1, mapE b f d (ExpFieldAccess p0 p1) = ExpFieldAccess (mapE b f d p0) p1.
Proof. reflexivity. Qed.
Lemma names_ExpFieldAccess : forall p0 p1, fv (ExpFieldAccess p0 p1) = fv p0.
Proof. reflexivity. Qed.
Lemma scope_ExpFieldAccess : forall d p0 p1, isLC_at d (ExpFieldAccess p0 p1) <-> isLC_at d p0.
Proof. reflexivity. Qed.
Lemma value_ExpFieldAccess : forall p0 p1, isValue (ExpFieldAccess p0 p1) <-> False.
Proof. reflexivity. Qed.
Lemma map_ExpMethodInvoc : forall b f d p0 p1 p2, mapE b f d (ExpMethodInvoc p0 p1 p2) = ExpMethodInvoc (mapE b f d p0) p1 (mapE b f d p2).
Proof. reflexivity. Qed.
Lemma names_ExpMethodInvoc : forall p0 p1 p2, fv (ExpMethodInvoc p0 p1 p2) = union (fv p0) (fv p2).
Proof. reflexivity. Qed.
Lemma scope_ExpMethodInvoc : forall d p0 p1 p2, isLC_at d (ExpMethodInvoc p0 p1 p2) <-> isLC_at d p0 /\ isLC_at d p2.
Proof. reflexivity. Qed.
Lemma value_ExpMethodInvoc : forall p0 p1 p2, isValue (ExpMethodInvoc p0 p1 p2) <-> False.
Proof. reflexivity. Qed.
Lemma map_ExpNew : forall b f d p0 p1, mapE b f d (ExpNew p0 p1) = ExpNew p0 (List.map (mapE b f d) p1).
Proof. reflexivity. Qed.
Lemma names_ExpNew : forall p0 p1, fv (ExpNew p0 p1) = List.fold_right (fun e rest=>union (fv e) rest) empty p1.
Proof. intros c es; induction es; cbn in *; [reflexivity|rewrite IHes;reflexivity]. Qed.
Lemma scope_ExpNew : forall d p0 p1, isLC_at d (ExpNew p0 p1) <-> Forall (isLC_at d) p1.
Proof. intros d c es; induction es as [|a es IH]; cbn in *; [split;auto|]. rewrite IH; split; [intros [? ?];constructor;assumption|intro H; inversion H; auto]. Qed.
Lemma value_ExpNew : forall p0 p1, isValue (ExpNew p0 p1) <-> Forall isValue p1.
Proof. intros c es; induction es as [|a es IH]; cbn in *; [split;auto|]. rewrite IH; split; [intros [? ?];constructor;assumption|intro H; inversion H; auto]. Qed.
Lemma map_ExpLet : forall b f d p0 p1, mapE b f d (ExpLet p0 p1) = ExpLet (mapE b f d p0) (asBodyE (mapE b f (d+1) (inspectE p1))).
Proof. reflexivity. Qed.
Lemma names_ExpLet : forall p0 p1, fv (ExpLet p0 p1) = union (fv p0) (fv (inspectE p1)).
Proof. reflexivity. Qed.
Lemma scope_ExpLet : forall d p0 p1, isLC_at d (ExpLet p0 p1) <-> isLC_at d p0 /\ isLC_at (d+1) (inspectE p1).
Proof. reflexivity. Qed.
Lemma value_ExpLet : forall p0 p1, isValue (ExpLet p0 p1) <-> False.
Proof. reflexivity. Qed.
Lemma map_PEmpty : forall b f d , mapP b f d (PEmpty) = PEmpty.
Proof. reflexivity. Qed.
Lemma names_PEmpty : fvP (PEmpty) = empty.
Proof. reflexivity. Qed.
Lemma scope_PEmpty : forall d , isLCP_at d (PEmpty) <-> True.
Proof. reflexivity. Qed.
Lemma map_PCons : forall b f d p0 p1, mapP b f d (PCons p0 p1) = PCons (mapE b f d p0) (mapP b f d p1).
Proof. reflexivity. Qed.
Lemma names_PCons : forall p0 p1, fvP (PCons p0 p1) = union (fv p0) (fvP p1).
Proof. reflexivity. Qed.
Lemma scope_PCons : forall d p0 p1, isLCP_at d (PCons p0 p1) <-> isLC_at d p0 /\ isLCP_at d p1.
Proof. reflexivity. Qed.
Lemma map_TRefn : forall b f d p0 p1, mapT b f d (TRefn p0 p1) = TRefn p0 (asBodyP (mapP b f (d+1) (inspectP p1))).
Proof. reflexivity. Qed.
Lemma names_TRefn : forall p0 p1, free (TRefn p0 p1) = fvP (inspectP p1).
Proof. reflexivity. Qed.
Lemma scope_TRefn : forall d p0 p1, isLCT_at d (TRefn p0 p1) <-> isLCP_at (d+1) (inspectP p1).
Proof. reflexivity. Qed.
Lemma quote_E : forall f, inspectE (bindE f) = mapE keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Proof. reflexivity. Qed.
Lemma run_E : forall b env u, runE b env u=mapE (fillSlot u) (fun _=>env) 0 (inspectE b).
Proof. reflexivity. Qed.
Lemma quote_P : forall f, inspectP (bindP f) = mapP keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Proof. reflexivity. Qed.
Lemma run_P : forall b env u, runP b env u=mapP (fillSlot u) (fun _=>env) 0 (inspectP b).
Proof. reflexivity. Qed.
Lemma quote_T : forall f, inspectT (bindT f) = mapT keepSlot (decodeName 1) 0 (f (protectName 1) (FV 0)).
Proof. reflexivity. Qed.
Lemma run_T : forall b env u, runT b env u=mapT (fillSlot u) (fun _=>env) 0 (inspectT b).
Proof. reflexivity. Qed.
Lemma quote_E2 : forall f, inspectE2 (bindE2 f) = mapE keepSlot (decodeName 2) 0 (f (protectName 2) (FV 0) (FV 1)).
Proof. reflexivity. Qed.
Lemma run_E2 : forall b env u self, runE2 b env u self=mapE (fun k i => if k =? i then mapE (fun d j=> if d+1 =? j then self else BV j) (fun _=>FV) k u else if k+1 =? i then self else BV i) (fun _=>env) 0 (inspectE2 b).
Proof. intros b env u receiver. unfold runE2, mapE,inspectE2. symmetry. rewrite <- (R.idE (R.mapE (R.hole2 u receiver) (fun _=>env) 0 b) 0). symmetry. apply R.fusionE; [|intros;apply R.idE]. intros d i. unfold R.hole2. rewrite R.idE. destruct (Nat.eqb d i); [symmetry;apply R.map_slot_E|reflexivity]. Qed.
Lemma quote_T2 : forall f, inspectT2 (bindT2 f) = mapT keepSlot (decodeName 2) 0 (f (protectName 2) (FV 0) (FV 1)).
Proof. reflexivity. Qed.
Lemma run_T2 : forall b env u self, runT2 b env u self=mapT (fun k i => if k =? i then mapE (fun d j=> if d+1 =? j then self else BV j) (fun _=>FV) k u else if k+1 =? i then self else BV i) (fun _=>env) 0 (inspectT2 b).
Proof. intros b env u receiver. unfold runT2, mapT,inspectT2. symmetry. rewrite <- (R.idT (R.mapT (R.hole2 u receiver) (fun _=>env) 0 b) 0). symmetry. apply R.fusionT; [|intros;apply R.idE]. intros d i. unfold R.hole2. rewrite R.idE. destruct (Nat.eqb d i); [symmetry;apply R.map_slot_E|reflexivity]. Qed.
Lemma embed_map : forall env e, embed env e=mapE keepSlot (fun _=>env) 0 e.
Proof. reflexivity. Qed.
Lemma erase_refn : forall b p,erase (TRefn b p)=b.
Proof. reflexivity. Qed.
Lemma inductE : forall Q : expr->Prop,
 (forall (p0:bool), Q (Bc p0)) ->
 (forall (p0:Z), Q (Ic p0)) ->
 (forall (p0:index), Q (BV p0)) ->
 (forall (p0:vname), Q (FV p0)) ->
 (forall (p0:UnOp) (p1:expr), Q p1 -> Q (ExpUnOp p0 p1)) ->
 (forall (p0:BinOp) (p1:expr) (p2:expr), Q p1 -> Q p2 -> Q (ExpBinOp p0 p1 p2)) ->
 (forall (p0:expr) (p1:FieldName), Q p0 -> Q (ExpFieldAccess p0 p1)) ->
 (forall (p0:expr) (p1:MethodName) (p2:expr), Q p0 -> Q p2 -> Q (ExpMethodInvoc p0 p1 p2)) ->
 (forall (p0:ClassName) (p1:list expr), Forall Q p1 -> Q (ExpNew p0 p1)) ->
 (forall (p0:expr) (p1:ebody), Q p0 -> Q (inspectE p1) -> Q (ExpLet p0 p1)) -> forall e,Q e.
Proof. intros Q HBc HIc HBV HFV HExpUnOp HExpBinOp HExpFieldAccess HExpMethodInvoc HExpNew HExpLet. fix IH 1; intros [].
- apply HBc.
- apply HIc.
- apply HBV.
- apply HFV.
- apply HExpUnOp. all: apply IH.
- apply HExpBinOp. all: apply IH.
- apply HExpFieldAccess. all: apply IH.
- apply HExpMethodInvoc. all: apply IH.
- apply HExpNew. induction l; constructor; [apply IH | assumption].
- apply HExpLet. all: apply IH.
Qed.
Lemma free_subst_E : forall x u e, subFV x u e=mapE keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Proof. intros; symmetry; apply R.free_map_E. Qed.
Lemma inductP : forall Q : preds->Prop,
 (Q (PEmpty)) ->
 (forall (p0:expr) (p1:preds), Q p1 -> Q (PCons p0 p1)) -> forall e,Q e.
Proof. intros Q H0 H1 p; induction p; auto. Qed.
Lemma free_subst_P : forall x u e, psubFV x u e=mapP keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Proof. intros; symmetry; apply R.free_map_P. Qed.
Lemma inductT : forall Q : type->Prop,
 (forall (p0:fjtype) (p1:pbody), Q (TRefn p0 p1)) -> forall e,Q e.
Proof. intros Q H t; destruct t; auto. Qed.
Lemma free_subst_T : forall x u e, tsubFV x u e=mapT keepSlot (fun _ y=> if x =? y then u else FV y) 0 e.
Proof. intros; symmetry; apply R.free_map_T. Qed.
Fixpoint equalArgs (equal:expr->expr->bool) (a b:list expr) :=
 match a,b with nil,nil => true | x::xs,y::ys => andb (equal x y) (equalArgs equal xs ys) | _,_=>false end.
Lemma veq_view : forall e a,veq e a = match viewE e,viewE a with
 | sIc i,sIc j => Z.eqb i j | sBc i,sBc j => Bool.eqb i j
 | sExpNew c es,sExpNew d fs => andb (c =? d) (equalArgs veq es fs)
 | _,_ => false end.
Proof. intros [] []; try reflexivity. cbn. f_equal.
 revert l0; induction l; intros []; cbn; try reflexivity. f_equal; auto. Qed.
Lemma self_refn : forall b ps e,self (TRefn b ps) e=TRefn b (asBodyP (PCons (ExpBinOp Eq e (BV 0)) (inspectP ps))).
Proof. reflexivity. Qed.
End H.
Definition isLC := isLC_at 0.
Definition emptyP := bindP (fun _ _ => PEmpty).
