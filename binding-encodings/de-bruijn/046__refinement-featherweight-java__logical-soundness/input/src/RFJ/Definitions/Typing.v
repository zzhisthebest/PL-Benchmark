Require Import Relations Decidable.

Require Import RFJ.Utils.

Require Export Definitions.Syntax.

Require Import Forall2.

Require Import Lists.

Require Import RFJ.Utils.Referable.

Require Export Definitions.Names.

Require Import ZArith.

Require Import Definitions.FJTyping.

Require Import Definitions.Semantics.

Require Import Definitions.SubDenotation.

Inductive WFtype : env -> type -> Prop :=
    | WFBase : forall (g : env) (b : fjtype),
           WFtype g (TRefn b PEmpty)
    | WFRefn : forall (g : env) (b : fjtype) (ps : preds),
          WFtype g (TRefn b PEmpty) -> ps <> PEmpty
              -> PIsBool (FCons b (erase_env g)) ps
              -> WFtype g (TRefn b ps).

Inductive WFEnv : env -> Prop :=
    | WFEEmpty : WFEnv Empty
    | WFEBind  : forall (g : env) (t : type),
          WFEnv g -> WFtype g t -> WFEnv (Cons t g).

Reserved Notation "Gamma '|---' x ':' C" (at level 60, x at next level).

Inductive Hastype: env -> expr -> type -> Prop :=

  | TBC   : forall (g:env) (b:bool), Hastype g (Bc b) (tybc b)
  | TIC   : forall (g:env) (m:Z),  Hastype g (Ic m) (tyic m)
  | TUnOP  : forall (g:env) (e:expr) (op: UnOp) t,
        Hastype g e t -> Subtype g t (intype op) -> isLC_at (depth g) e -> Hastype g (ExpUnOp op e) (tinst (one e) (ty' op))
  | TBinOP : forall (g:env) (e1 e2:expr) (op: BinOp) t t',
        Hastype g e1 t ->
        (Subtype g t (fst (intype2 op))) ->
        Hastype g e2 t'->
        (Subtype g t' (tinst (one e1) (snd (intype2 op)))) ->
        isLC_at (depth g) e1 -> isLC_at (depth g) e2 ->
        Hastype g (ExpBinOp op e1 e2) (tinst (method_slots e1 e2) (ty'2 op))
  | TVar  : forall (g:env) (x:vname) (t:type),
    lookup_type x g = Some t -> WFtype g t -> Hastype g (Var x) (self t (Var x))
  | TInvok: forall (g:env) (e1:expr) (e2: expr) (m: MethodName) t t' rt C ps ps',
        Hastype g e1 (TRefn (TNom (TClass C)) ps') ->
        mtype(m, C) = ps ~> t ~> rt ->
        (Subtype g (TRefn (TNom (TClass C)) ps') (TRefn (TNom (TClass C)) ps)) ->
        (Hastype g e2 t') -> (Subtype g t' (tinst (one e1) t)) -> isLC_at (depth g) e2 -> isLC_at (depth g) e1 ->
        Hastype g (ExpMethodInvoc e1 m e2) (self (tinst (method_slots e1 e2) rt) (ExpMethodInvoc e1 m e2))
  | TInvokI: forall (g:env) (e1:expr) (e2: expr) (m: MethodName) t t' rt I ps ps',
        Hastype g e1 (TRefn (TNom (TInterface I)) ps') ->
        mtypei(m, I) = ps ~> t ~> rt ->
        (Subtype g (TRefn (TNom (TInterface I)) ps') (TRefn (TNom (TInterface I)) ps)) ->
        (Hastype g e2 t') -> (Subtype g t' (tinst (one e1) t)) -> isLC_at (depth g) e2 -> isLC_at (depth g) e1 ->
        Hastype g (ExpMethodInvoc e1 m e2) (self (tinst (method_slots e1 e2) rt) (ExpMethodInvoc e1 m e2))
  | TField: forall g e f C Fs i fi ps,
                     isLC_at (depth g) e ->
                    Hastype g e (TRefn (TNom (TClass C)) ps) ->
                    Reffields C Fs ->
                    nth_error Fs i = Some fi ->
                    ref fi = f ->
                    Hastype g (ExpFieldAccess e f) (self (tinst (one e) (ReffieldType fi)) (ExpFieldAccess e f))
  | TNew:    forall g es Ts C Fs Us fs,
                Us = map ReffieldType Fs ->
                fs = map ref Fs ->
                (Forall (isLC_at (depth g)) es) ->
                Reffields C Fs ->
                Forall2 (Hastype g) es Ts ->
                Forall2 (Subtype g) Ts (map (tinst (one (ExpNew C es))) Us) ->
                Hastype g (ExpNew C es) (self (TRefn (TNom (TClass C)) PEmpty) (ExpNew C es))
  | TLet  : forall (g:env) (e_x:expr) (b:type) (e:expr) (b':type),
    WFtype g b' -> Hastype g e_x b -> Hastype (Cons b g) e (weaken_type b')
    -> Hastype g (ExpLet e_x e) (self b' (ExpLet e_x e))

  | TSub  : forall (g:env) (e:expr) (s:type) (t:type),
                Hastype g e s -> WFtype g t -> Subtype g s t -> Hastype g e t

where " g '|---' e ':' C " := (Hastype g e C).

Definition Terminating g e:= forall th, DenotesEnv g th -> exists e', EvalsTo (csubst th e) e' /\ isValue e'.

Definition wf_under C Ds := WFtype (Cons C Empty) Ds.
Definition wf_under2 C Cs Ds := WFtype (Cons Cs (Cons C Empty)) Ds.
Definition subtype_under C Ds Cs := Subtype (Cons C Empty) Ds Cs.
Definition subtype_under2 C Cs C0 D0 := Subtype (Cons Cs (Cons C Empty)) C0 D0.
