Require Import Arith.

Require Import Lists.ListSet.

Require Import List.

Require Import Definitions.Syntax.

Definition names := set vname.

Definition empty := empty_set vname.

Definition singleton (x:vname) := @set_add vname Nat.eq_dec x empty.

Definition names_add := @set_add vname Nat.eq_dec.

Definition union := @set_union vname Nat.eq_dec.

Definition Elem := @set_In vname.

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

Inductive env : Set :=
    | Empty
    | Cons  (x : vname) (t : type) (g : env).

Fixpoint binds (g : env) : names :=
    match g with
    | Empty         => empty
    | (Cons  x t g) => names_add x (binds g)
    end.

Definition in_env (x : vname) (g : env) : Prop := Elem x (binds g).

Fixpoint bound_in (x : vname) (t : type) (g0 : env) : Prop :=
    match g0 with
    | Empty          => False
    | (Cons  y t' g) => (x = y /\ t = t') \/ bound_in x t g
    end.

Inductive fjenv :=
    | FEmpty
    | FCons  (x : vname) (t : fjtype) (g : fjenv).

Fixpoint bound_inF (x : vname) (t : fjtype) (g0 : fjenv) : Prop :=
    match g0 with
    | FEmpty          => False
    | (FCons  y t' g) => (x = y /\ t = t') \/ bound_inF x t g
    end.

Fixpoint erase_env (g0 : env) : fjenv :=
    match g0 with
    | Empty         => FEmpty
    | (Cons  x t g) => FCons  x (erase t) (erase_env g)
    end.
