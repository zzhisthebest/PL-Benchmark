Require Import RFJ.Lists.

Require Import RFJ.Utils.

Require Import Nat.

Require Import ZArith.

Notation "'[' X ']'" := (list X) (at level 40).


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

Require Export Definitions.Binding.
Module Symbols <: RFJSymbols.
 Definition unop := UnOp. Definition binop := BinOp. Definition base := fjtype.
End Symbols.
Module Export Terms := RFJBinding Symbols.
Definition FV x := Var (use x).
Definition formalVar f := Var (interface_name f).
Definition erase (t:type) := match t with TRefn b _ _=>b end.

Fixpoint isValue (e: expr) : Prop :=
  match e with
  | Bc _          => True
  | Ic _          => True
  | ExpNew c es => (fix f (es': [expr]) := match es' with | nil => True | e::es''=> isValue e /\ (f es'') end) es
  | _             => False
  end.

Fixpoint isLC (e:expr) : Prop := match e with
 | Var (use _) => True | Var (interface_name _) => False
 | Bc a0 => True
 | Ic a0 => True
 | ExpUnOp a0 a1 => isLC a1
 | ExpBinOp a0 a1 a2 => isLC a1 /\ isLC a2
 | ExpFieldAccess a0 a1 => isLC a0
 | ExpMethodInvoc a0 a1 a2 => isLC a0 /\ isLC a2
 | ExpNew a0 a1 => (fix go (l:list expr) : Prop := match l with nil=>True | h::tl=>isLC h /\ go tl end) a1
 | ExpLet a0 x a1 => isLC a0 /\ isLC a1
 end.
(* Compare concrete representatives up to alpha. Canonical labels depend on free
   names only; class, field, method and interface names are never renamed. *)
Fixpoint support_hi (s:list nat) (e:expr) {struct e} : nat := match e with
 | Var (use x)=>if existsb (Nat.eqb x) s then 0 else x
 | Var (interface_name _)=>0
 | Bc a0 => 0
 | Ic a0 => 0
 | ExpUnOp a0 a1 => (support_hi s a1)
 | ExpBinOp a0 a1 a2 => (Nat.max (support_hi s a1) (support_hi s a2))
 | ExpFieldAccess a0 a1 => (support_hi s a0)
 | ExpMethodInvoc a0 a1 a2 => (Nat.max (support_hi s a0) (support_hi s a2))
 | ExpNew a0 a1 => ((fix go (l:list expr) : nat := match l with nil=>0 | h::tl=>Nat.max (support_hi s h) (go tl) end) a1)
 | ExpLet a0 x a1 => (Nat.max (support_hi s a0) (support_hi (x::s) a1))
 end.
Definition rename_one x fresh (f:nat->nat) z := if Nat.eqb z x then fresh else f z.
Fixpoint spell (f:nat->nat) next (e:expr) {struct e} : expr := match e with
 | Var (use x)=>FV (f x) | Var (interface_name k)=>formalVar k
 | Bc a0 => Bc a0
 | Ic a0 => Ic a0
 | ExpUnOp a0 a1 => ExpUnOp a0 (spell f next a1)
 | ExpBinOp a0 a1 a2 => ExpBinOp a0 (spell f next a1) (spell f next a2)
 | ExpFieldAccess a0 a1 => ExpFieldAccess (spell f next a0) a1
 | ExpMethodInvoc a0 a1 a2 => ExpMethodInvoc (spell f next a0) a1 (spell f next a2)
 | ExpNew a0 a1 => ExpNew a0 ((fix go (l:list expr) : list expr := match l with nil=>nil | h::tl=>spell f next h::go tl end) a1)
 | ExpLet a0 x a1 => ExpLet (spell f next a0) next (spell (rename_one x next f) (S next) a1)
 end.
Fixpoint supportP s ps := match ps with PEmpty=>0 | PCons h tl=>Nat.max (support_hi s h) (supportP s tl) end.
Fixpoint spellP f next ps := match ps with PEmpty=>PEmpty | PCons h tl=>PCons (spell f next h) (spellP f next tl) end.
Definition canonE e := spell (fun z=>z) (S (support_hi nil e)) e.
Definition canonP ps := spellP (fun z=>z) (S (supportP nil ps)) ps.
Definition canonT t := match t with TRefn b x ps =>
 let fresh := S (supportP (x::nil) ps) in
 TRefn b fresh (spellP (rename_one x fresh (fun z=>z)) (S fresh) ps) end.
Definition alphaE e e' := canonE e=canonE e'.
Definition alphaP ps qs := canonP ps=canonP qs.
Definition alphaT t t' := canonT t=canonT t'.

(* A method supplies its receiver predicates separately from a refinement.
   Bind their first formal as the result. Do not capture free program names. *)
Definition refine b ps := let x:=S (upperP ps) in
 TRefn b x (map_roles ps x).
Definition instantiate_argument := instantiate_formal first.
Definition instantiate_receiver := instantiate_formal second.
Definition argument_type := instantiate_formal_type first.
Definition receiver_type := instantiate_formal_type second.
Definition open_argument_type y := argument_type (FV y).
Definition open_receiver_type y := receiver_type (FV y).
Definition positive_self t e := match t with TRefn b x ps =>
 (* e is inserted under the result binder by the original syntax. *)
 let result:=S (Nat.max (upper e) (Nat.max x (upperP ps))) in
 let old:=alpha_body x result ps in
 TRefn b result (PCons (ExpBinOp Eq (embed (result::nil) e) (FV result)) old)
 end.
Definition self := positive_self.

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
  | KDecl : ClassName -> [RefFieldDecl] -> [vname] -> [Assignment] -> Constructor.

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
