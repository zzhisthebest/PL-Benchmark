Require Import Relations Decidable.

Require Import Lists.

Require Import Forall2.

Require Import ZArith.

Require Import Coq.Program.Equality.

Require Import RFJ.Utils.

Require Export Definitions.Syntax.

Require Export Definitions.Names.

Require Import Definitions.Semantics.

Require Import Definitions.SubDenotation.

Definition tybc (b:bool) : type :=
refine TBool (PCons (ExpBinOp (Eq) (Bc b) (formalVar first))  PEmpty).

Definition tyic (n:Z) : type :=
refine TInt  (PCons (ExpBinOp (Eq) (Ic n) (formalVar first))  PEmpty).

Definition refn_pred (c:UnOp) : expr :=
match c with
| Not      => (ExpBinOp (Eq) (ExpUnOp (Not) (formalVar second)) (formalVar first))
end.

Definition intype (c:UnOp) : type :=
match c with
| Not     => refine TBool   PEmpty
end.

Definition ty' (c:UnOp) : type :=
match c with
| Not      =>  refine TBool (PCons (refn_pred Not) PEmpty)
end.

Definition refn_pred2 (c:BinOp) : expr :=
match c with
| And      => (ExpBinOp (Eq) (ExpBinOp (And) (formalVar (outer 0)) (formalVar second)) (formalVar first))
| Or       => (ExpBinOp (Eq) (ExpBinOp (Or) (formalVar (outer 0)) (formalVar second)) (formalVar first))
| Eq       => (ExpBinOp (Eq) (ExpBinOp (Eq) (formalVar (outer 0)) (formalVar second)) (formalVar first))
end.

Definition intype2 (c:BinOp) : (type*type) :=
match c with
| And     => (refine TBool PEmpty, refine TBool PEmpty)
| Or      => (refine TBool PEmpty, refine TBool PEmpty)
| Eq      => (refine TAny PEmpty, refine TAny PEmpty)
end.

Definition ty'2 (c:BinOp) : type :=
match c with
| And      => (refine TBool (PCons (refn_pred2 And) PEmpty))
| Or       => (refine TBool (PCons (refn_pred2 Or)  PEmpty))
| Eq       => (refine TBool (PCons (refn_pred2 Eq)  PEmpty))
end.

Inductive HasFJtype : fjenv -> expr -> fjtype -> Prop :=
    | FTBC   : forall (g:fjenv) (b:bool),  HasFJtype g (Bc b) (TBool)
    | FTIC   : forall (g:fjenv) (n:Z),   HasFJtype g (Ic n) (TInt)
    | FTVar  : forall (g:fjenv) (x:vname) (b:fjtype),
        bound_inF x b g -> HasFJtype g (FV x) b
    | FTUnOP : forall (g:fjenv) (e:expr) (op: UnOp),
        HasFJtype g e (erase (intype op)) ->
        HasFJtype g (ExpUnOp op e) (erase (ty' op))
    | FTBinOP : forall (g:fjenv) (e1 e2:expr) (op: BinOp),
        HasFJtype g e1 (erase (fst (intype2 op))) -> HasFJtype g e2 (erase (snd (intype2 op))) ->
        HasFJtype g (ExpBinOp op e1 e2) (erase (ty'2 op))
    | FTInvok: forall (g:fjenv) (e1 :expr) (e2: expr) (m: MethodName) t rt C ps,
        HasFJtype g e1  (TNom (TClass C)) ->
        mtype(m, C) = ps ~> t ~> rt ->
        HasFJtype (g) e2 (erase t) ->
        HasFJtype g (ExpMethodInvoc e1 m e2) (erase rt)
    | FTInvokI: forall (g:fjenv) (e1 :expr) (e2: expr) (m: MethodName) t rt C ps,
        HasFJtype g e1 ((TNom (TInterface C))) ->
        mtypei(m, C) = ps ~> t ~> rt ->
        HasFJtype (g) e2 (erase t) ->
        HasFJtype g (ExpMethodInvoc e1 m e2) (erase rt)
    | FTField: forall g e f T C F i ff,
        HasFJtype g e ( (TNom (TClass C))) ->
        Reffields C F ->
        nth_error F i = Some ff ->
        ref ff = f ->
        ReffieldType ff = T ->
        HasFJtype g (ExpFieldAccess e f) (erase T)
    | FTNew:    forall g es C Fs Us fs,
        Us = map erase (map ReffieldType Fs) ->
        fs = map ReffieldName Fs ->
        Reffields C Fs ->
        Forall2 (HasFJtype g) es Us ->
        HasFJtype g (ExpNew C es) ((TNom (TClass C)))
    | FTLet  : forall x (g:fjenv) (e_x:expr) (b:fjtype) (e:expr) (b':fjtype) (nms:names),
        HasFJtype g e_x b
            -> (forall (y:vname), ~ Elem y nms -> HasFJtype (FCons y b g) (instantiate_binder x (FV y) e) b' )
            -> HasFJtype g (ExpLet e_x x e) b'
    | FTSub  : forall (g:fjenv) (e:expr) (s:fjtype) (t:fjtype),
        HasFJtype g e s -> FJSubtype s t -> HasFJtype g e t
    | FTRepresent : forall g e e' b, alphaE e e' -> HasFJtype g e' b -> HasFJtype g e b.

Inductive PIsBool : fjenv -> preds -> Prop :=
    | PFTEmp  : forall (g:fjenv), PIsBool g PEmpty
    | PFTCons : forall (g:fjenv) (p:expr) (ps:preds),
        HasFJtype g p (TBool) -> PIsBool g ps -> PIsBool g (PCons p ps).
