Require Import Arith.

Require Import Lists.ListSet.

Require Import List.

Require Import Definitions.Syntax.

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
