Require Import Lists.

Require Import Program.

Require Import Arith.

Require Import ZArith.

Require Import RFJ.Utils.

Require Import Definitions.Syntax.

Require Import Definitions.Names.

Require Import Definitions.Semantics.

Inductive SubClass: nomtype -> nomtype -> Prop :=
| SubCRefl : forall b, SubClass b b
| SubCTrans: forall b1 b2 b3, SubClass b1 b2 -> SubClass b2 b3 -> SubClass b1 b3
| SubCInh:   forall (C D:ClassName) Is fs noDupfs K mds noDupMds,
            find C RefCT = Some (RefCDecl C D Is fs noDupfs K mds noDupMds ) ->
            SubClass  (TClass C) (TClass D)
| SubIInh:   forall (C D:ClassName) Is I fs noDupfs K mds noDupMds i,
            find C RefCT = Some (RefCDecl C D Is fs noDupfs K mds noDupMds ) ->
            nth_error Is i = Some I ->
            SubClass (TClass C) (TInterface I).

Inductive FJSubtype: fjtype -> fjtype -> Prop :=
| SubBAny : forall t, FJSubtype t TAny
| SubBInt : FJSubtype TInt TInt
| SubBBool : FJSubtype TBool TBool
| SubBClass: forall C D, SubClass C D -> FJSubtype (TNom C) (TNom D).

Inductive csub : Set :=
    | CEmpty
    | CCons (v : expr) (th : csub).

Fixpoint csubst th e :=
  match th with CEmpty => e | CCons v rest => csubst rest (inst (one v) e) end.
Fixpoint cpsubst th ps :=
  match th with CEmpty => ps | CCons v rest => cpsubst rest (pinst (one v) ps) end.
Fixpoint ctsubst th t :=
  match th with CEmpty => t | CCons v rest => ctsubst rest (tinst (one v) t) end.

Inductive PEvalsTrue : preds -> Prop :=
    | PEEmp  : PEvalsTrue PEmpty
    | PECons : forall (p : expr) (ps : preds),
        EvalsTo p (Bc true) -> PEvalsTrue ps -> PEvalsTrue (PCons p ps).

Inductive Denotes: type -> expr -> Prop :=
| DenotesInt: forall ps i,
    PEvalsTrue (pinst (one (Ic i)) ps) -> Denotes (TRefn TInt ps) (Ic i)
| DenotesBool: forall ps bol,
    PEvalsTrue (pinst (one (Bc bol)) ps) -> Denotes (TRefn TBool ps) (Bc bol)
| DenotesClass: forall ps c es Fs, isValue (ExpNew c es) ->
    PEvalsTrue (pinst (one (ExpNew c es)) ps) ->
    Reffields c Fs -> Forall2 Denotes (map (tinst (one (ExpNew c es))) (map ReffieldType Fs)) (es) ->
    Denotes (TRefn (TNom (TClass c)) ps) (ExpNew c es)
| DenotesUpcast: forall b1 b ps v,
    Denotes (TRefn b1 ps) v -> FJSubtype b1 b ->
    Denotes (TRefn b ps) v.

Inductive DenotesEnv : env -> csub -> Prop :=
    | DEmp  : DenotesEnv Empty CEmpty
    | DExt  : forall (g:env) (th:csub) (t:type) (v:expr),
        DenotesEnv g th -> Denotes (ctsubst th t) v
              -> DenotesEnv (Cons t g) (CCons v th).

Inductive LImplies : env -> preds -> preds -> Prop :=
    | SImp : forall (g:env) (ps qs : preds),
        (forall (th:csub), DenotesEnv g th -> PEvalsTrue (cpsubst th ps)
                                           -> PEvalsTrue (cpsubst th qs) )
            -> LImplies g ps qs.

Definition LEntails g ps:= forall th, DenotesEnv g th -> PEvalsTrue (cpsubst th ps).

Reserved Notation "Gamma '|-s' T '<::' S" (at level 41).

Inductive Subtype: env-> type -> type -> Prop :=
    | SBase : forall (g:env) (b1 b2:fjtype) (p1:preds) (p2:preds),
    FJSubtype b1 b2 ->
    LImplies (Cons (TRefn b1 PEmpty) g) p1 p2
        -> Subtype g (TRefn b1 p1) (TRefn b2 p2)

  where "Gamma '|-s' T '<::' S" := (Subtype Gamma T S).
