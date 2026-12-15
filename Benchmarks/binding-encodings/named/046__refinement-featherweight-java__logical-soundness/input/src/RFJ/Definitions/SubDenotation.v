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
    | CCons  (x : vname) (v_x : expr) (th : csub).

Fixpoint csubst (th : csub) (e : expr) : expr :=
    match th with
    | CEmpty            => e
    | (CCons  x v_x th) => csubst th (subst_free x v_x e)
    end.

Fixpoint cpsubst (th : csub) (ps : preds) : preds :=
    match th with
    | CEmpty            => ps
    | (CCons  x v_x th) => cpsubst th (subst_free_preds x v_x ps)
    end.

Fixpoint ctsubst (th : csub) (t : type) : type :=
    match th with
    | CEmpty           => t
    | (CCons  x v  th) => ctsubst th (subst_free_type x v t)
    end.

Inductive PEvalsTrue : preds -> Prop :=
    | PEEmp  : PEvalsTrue PEmpty
    | PECons : forall (p : expr) (ps : preds),
        EvalsTo p (Bc true) -> PEvalsTrue ps -> PEvalsTrue (PCons p ps).

Inductive Denotes: type -> expr -> Prop :=
| DenotesInt: forall result ps i,
    PEvalsTrue (instantiate_result result (Ic i) ps) -> Denotes (TRefn TInt result ps) (Ic i)
| DenotesBool: forall result ps bol,
    PEvalsTrue (instantiate_result result (Bc bol) ps) -> Denotes (TRefn TBool result ps) (Bc bol)
| DenotesClass: forall result ps c es Fs, isValue (ExpNew c es) ->
    PEvalsTrue (instantiate_result result (ExpNew c es) ps) ->
    Reffields c Fs -> Forall2 Denotes (map (argument_type (ExpNew c es)) (map ReffieldType Fs)) (es) ->
    Denotes (TRefn (TNom (TClass c)) result ps) (ExpNew c es)
| DenotesUpcast: forall result b1 b ps v,
    Denotes (TRefn b1 result ps) v -> FJSubtype b1 b ->
    Denotes (TRefn b result ps) v
| DenotesRepresent : forall t t' e e', alphaT t t' -> alphaE e e' -> Denotes t' e' -> Denotes t e.

Inductive DenotesEnv : env -> csub -> Prop :=
    | DEmp  : DenotesEnv Empty CEmpty
    | DExt  : forall (g:env) (th:csub) (x:vname) (t:type) (v:expr),
        DenotesEnv g th -> ~ in_env x g -> Denotes (ctsubst th t) v
              -> DenotesEnv (Cons x t g) (CCons x v th).

Inductive LImplies : env -> preds -> preds -> Prop :=
    | SImp : forall (g:env) (ps qs : preds),
        (forall (th:csub), DenotesEnv g th -> PEvalsTrue (cpsubst th ps)
                                           -> PEvalsTrue (cpsubst th qs) )
            -> LImplies g ps qs.

Definition LEntails g ps:= forall th, DenotesEnv g th -> PEvalsTrue (cpsubst th ps).

Reserved Notation "Gamma '|-s' T '<::' S" (at level 41).

Inductive Subtype: env-> type -> type -> Prop :=
    | SBase : forall x1 x2 (g:env) (b1 b2:fjtype) (p1:preds) (p2:preds) (nms:names),
    FJSubtype b1 b2 ->
    (forall (y:vname), ~ Elem y nms
                    -> LImplies (Cons y (refine b1 PEmpty) g) (instantiate_result x1 (FV y) p1) (instantiate_result x2 (FV y) p2))
        -> Subtype g (TRefn b1 x1 p1) (TRefn b2 x2 p2)

  where "Gamma '|-s' T '<::' S" := (Subtype Gamma T S).
