Require Import RFJ.Lists RFJ.Utils.



Require Import Nat.

Require Import ZArith.

Notation "'[' X ']'" := (list X) (at level 40).

Definition index := nat.

Definition vname := nat.

Definition ClassName := nat.

Definition InterfaceName := nat.

Definition FieldName := nat.

Definition MethodName := nat.

Parameter this: vname.

Parameter v: vname.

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

Inductive expr : Type :=
  | Bc (b : bool)
  | Ic (n : Z)
  | Var (i : index)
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
  | (Var i)        => i < j_x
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

Definition lift_index (r : nat -> nat) i :=
  match i with 0 => 0 | S j => S (r j) end.

Fixpoint rename (r : nat -> nat) (e : expr) : expr :=
  match e with
  | Bc b => Bc b
  | Ic n => Ic n
  | Var i => Var (r i)
  | ExpUnOp op a => ExpUnOp op (rename r a)
  | ExpBinOp op a b => ExpBinOp op (rename r a) (rename r b)
  | ExpFieldAccess a f => ExpFieldAccess (rename r a) f
  | ExpMethodInvoc a m b => ExpMethodInvoc (rename r a) m (rename r b)
  | ExpNew c es => ExpNew c (map (rename r) es)
  | ExpLet a b => ExpLet (rename r a) (rename (lift_index r) b)
  end.

Definition lift_sub (s : nat -> expr) i :=
  match i with 0 => Var 0 | S j => rename S (s j) end.

Fixpoint inst (s : nat -> expr) (e : expr) : expr :=
  match e with
  | Bc b => Bc b
  | Ic n => Ic n
  | Var i => s i
  | ExpUnOp op a => ExpUnOp op (inst s a)
  | ExpBinOp op a b => ExpBinOp op (inst s a) (inst s b)
  | ExpFieldAccess a f => ExpFieldAccess (inst s a) f
  | ExpMethodInvoc a m b => ExpMethodInvoc (inst s a) m (inst s b)
  | ExpNew c es => ExpNew c (map (inst s) es)
  | ExpLet a b => ExpLet (inst s a) (inst (lift_sub s) b)
  end.

Fixpoint pinst (s : nat -> expr) (ps : preds) : preds :=
  match ps with
  | PEmpty => PEmpty
  | PCons p qs => PCons (inst s p) (pinst s qs)
  end.

Definition tinst s t :=
  match t with TRefn b ps => TRefn b (pinst (lift_sub s) ps) end.

Definition one (v : expr) i :=
  match i with 0 => v | S j => Var j end.

Definition method_slots (receiver argument : expr) i :=
  match i with 0 => argument | 1 => receiver | S (S j) => Var j end.

Definition eqlPred (e : expr) :=  ExpBinOp Eq (rename S e) (Var 0).

Fixpoint self (t0 : type) (e : expr) : type :=
  match t0 with
  | (TRefn b ps)      =>  TRefn b (PCons  (eqlPred e)  ps)
  end.

Inductive RefFieldDecl :=
| RefFDecl : type -> FieldName -> RefFieldDecl.

#[export] Instance RefFieldRef: Referable RefFieldDecl :={
  ref fdecl :=
    match fdecl with
    | RefFDecl _ fn => fn end
}.

Definition ReffieldType (f: RefFieldDecl): type :=
  match f with RefFDecl t _ => t end.

Definition ReffieldName (f: RefFieldDecl): FieldName :=
  match f with RefFDecl _ n => n end.

Inductive Assignment :=
  | Assgnmt : expr -> expr -> Assignment.

Inductive Constructor :=
(* The third list contains the actual variables passed to the superclass
   constructor. Slot 0 is the receiver; formals follow in declaration order. *)
| KDecl : ClassName -> [RefFieldDecl] -> [index] -> [Assignment] -> Constructor.

Inductive MethodDecl :=
| MDecl : type -> MethodName -> preds -> type -> MethodDecl.

#[export] Instance MDeclRef : Referable MethodDecl :={
  ref mdecl :=
    match mdecl with
   | MDecl _ var _ _ => var end
}.

Inductive MethodDefn :=
| MDefn : MethodDecl -> expr -> MethodDefn.

#[export] Instance MDefnRef : Referable MethodDefn :={
  ref mdecl :=
    match mdecl with
   | MDefn (MDecl _ var _ _) _ => var end
}.

Inductive RefClassDecl:=
| RefCDecl: ClassName -> ClassName -> [InterfaceName] ->
  forall (fDecls:[RefFieldDecl]), NoDup (refs fDecls) -> Constructor ->
  forall (mDefns:[MethodDefn]), NoDup (refs mDefns) -> RefClassDecl.

Inductive RefInterfaceDecl:=
| RefIDecl: InterfaceName ->
  forall (mDecls:[MethodDecl]), NoDup (refs mDecls) -> RefInterfaceDecl.

#[export] Instance RefCDeclRef : Referable RefClassDecl :={
  ref cdecl :=
    match cdecl with
    | RefCDecl var _ _ _ _ _ _ _ => var end
}.

#[export] Instance RefIDeclRef : Referable RefInterfaceDecl :={
  ref cdecl :=
    match cdecl with
   | RefIDecl var _ _ => var end
}.

Parameter Object: ClassName.

Parameter RefCT: [RefClassDecl].

Parameter RefIT: [RefInterfaceDecl].
