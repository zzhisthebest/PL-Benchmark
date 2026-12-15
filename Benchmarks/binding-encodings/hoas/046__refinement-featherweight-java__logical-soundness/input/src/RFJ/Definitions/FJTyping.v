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
  TRefn TBool (bindP (fun _ result => PCons (ExpBinOp Eq (Bc b) result) PEmpty)).
Definition tyic (n:Z) : type :=
  TRefn TInt (bindP (fun _ result => PCons (ExpBinOp Eq (Ic n) result) PEmpty)).
Definition intype (op:UnOp) : type :=
  match op with Not => TRefn TBool emptyP end.
Definition ty' (op:UnOp) : tbody :=
  bindT (fun _ arg => TRefn TBool (bindP (fun env result =>
    PCons (ExpBinOp Eq (ExpUnOp op (embed env arg)) result) PEmpty))).
Definition intype2 (op:BinOp) : type * tbody :=
  let b := match op with Eq => TAny | _ => TBool end in
  (TRefn b emptyP, bindT (fun _ _ => TRefn b emptyP)).
Definition ty'2 (op:BinOp) : return_body :=
  bindT2 (fun _ right left => TRefn TBool (bindP (fun env result =>
    PCons (ExpBinOp Eq (ExpBinOp op (embed env left) (embed env right)) result) PEmpty))).

Inductive HasFJtype : fjenv -> expr -> fjtype -> Prop :=
    | FTBC   : forall (g:fjenv) (b:bool),  HasFJtype g (Bc b) (TBool)
    | FTIC   : forall (g:fjenv) (n:Z),   HasFJtype g (Ic n) (TInt)
    | FTVar  : forall (g:fjenv) (x:vname) (b:fjtype),
        bound_inF x b g -> HasFJtype g (FV x) b
    | FTUnOP : forall (g:fjenv) (e:expr) (op: UnOp),
        HasFJtype g e (erase (intype op)) ->
        HasFJtype g (ExpUnOp op e) (erase (inspectT (ty' op)))
    | FTBinOP : forall (g:fjenv) (e1 e2:expr) (op: BinOp),
        HasFJtype g e1 (erase (fst (intype2 op))) -> HasFJtype g e2 (erase (inspectT (snd (intype2 op)))) ->
        HasFJtype g (ExpBinOp op e1 e2) (erase (inspectT2 (ty'2 op)))
    | FTInvok: forall (g:fjenv) (e1 :expr) (e2: expr) (m: MethodName) t rt C ps,
        HasFJtype g e1  (TNom (TClass C)) ->
        mtype(m, C) = ps ~> t ~> rt ->
        HasFJtype (g) e2 (erase (inspectT t)) ->
        HasFJtype g (ExpMethodInvoc e1 m e2) (erase (inspectT2 rt))
    | FTInvokI: forall (g:fjenv) (e1 :expr) (e2: expr) (m: MethodName) t rt C ps,
        HasFJtype g e1 ((TNom (TInterface C))) ->
        mtypei(m, C) = ps ~> t ~> rt ->
        HasFJtype (g) e2 (erase (inspectT t)) ->
        HasFJtype g (ExpMethodInvoc e1 m e2) (erase (inspectT2 rt))
    | FTField: forall g e f T C F i ff,
        HasFJtype g e ( (TNom (TClass C))) ->
        Reffields C F ->
        nth_error F i = Some ff ->
        ref ff = f ->
        ReffieldType ff = T ->
        HasFJtype g (ExpFieldAccess e f) (erase (inspectT T))
    | FTNew:    forall g es C Fs Us fs,
        Us = map (fun b=>erase (inspectT b)) (map ReffieldType Fs) ->
        fs = map ReffieldName Fs ->
        Reffields C Fs ->
        Forall2 (HasFJtype g) es Us ->
        HasFJtype g (ExpNew C es) ((TNom (TClass C)))
    | FTLet  : forall (g:fjenv) (e_x:expr) (b:fjtype) (e:ebody) (b':fjtype) (nms:names),
        HasFJtype g e_x b
            -> (forall (y:vname), ~ Elem y nms -> HasFJtype (FCons y b g) (applyE e (FV y)) b' )
            -> HasFJtype g (ExpLet e_x e) b'
    | FTSub  : forall (g:fjenv) (e:expr) (s:fjtype) (t:fjtype),
        HasFJtype g e s -> FJSubtype s t -> HasFJtype g e t
.

Inductive PIsBool : fjenv -> preds -> Prop :=
    | PFTEmp  : forall (g:fjenv), PIsBool g PEmpty
    | PFTCons : forall (g:fjenv) (p:expr) (ps:preds),
        HasFJtype g p (TBool) -> PIsBool g ps -> PIsBool g (PCons p ps).
