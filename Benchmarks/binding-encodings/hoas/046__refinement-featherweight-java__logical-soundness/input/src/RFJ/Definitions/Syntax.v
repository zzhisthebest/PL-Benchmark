Require Export Definitions.Binding.
Require Import RFJ.Lists RFJ.Utils.

Parameter this: vname.
Parameter v: vname.
Inductive RefFieldDecl :=
| RefFDecl : tbody -> FieldName -> RefFieldDecl.

#[export] Instance RefFieldRef: Referable RefFieldDecl :={
  ref fdecl :=
    match fdecl with
    | RefFDecl _ fn => fn end
}.

Definition ReffieldType (f: RefFieldDecl): tbody :=
  match f with RefFDecl t _ => t end.

Definition ReffieldName (f: RefFieldDecl): FieldName :=
  match f with RefFDecl _ n => n end.

Inductive Assignment :=
  | Assgnmt : ebody -> ebody -> Assignment.

Inductive Constructor :=
  | KDecl : ClassName -> [RefFieldDecl] -> [vname] -> [Assignment] -> Constructor.

Inductive MethodDecl :=
| MDecl : return_body -> MethodName -> pbody -> tbody -> MethodDecl.

#[export] Instance MDeclRef : Referable MethodDecl :={
  ref mdecl :=
    match mdecl with
   | MDecl _ var _ _ => var end
}.

Inductive MethodDefn :=
| MDefn : MethodDecl -> method_body -> MethodDefn.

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
