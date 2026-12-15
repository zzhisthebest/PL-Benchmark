Set Implicit Arguments.

Require Import LibExtra SyntaxClasses.

Inductive avar : Set :=
  | avar_b : nat -> avar
  | avar_f : var -> avar.

Instance VarFreeVar : FreeVar var := singleton (A:=var).

Instance AvarOpenable : Openable avar :=
  fun n x a =>
    match a with
    | avar_b i => If n = i then avar_f x else avar_b i
    | avar_f y => avar_f y
    end.

Instance AvarFreeVar : FreeVar avar :=
  fun a =>
    match a with
    | avar_b i => \{}
    | avar_f x => \{x}
    end.

Instance AvarSubstVar : SubstVar avar :=
  fun (x: var) (y: var) (a: avar) =>
    match a with
    | avar_b i => avar_b i
    | avar_f z => (avar_f (If z = x then y else z))
    end.

Instance AvarSealable : Sealable avar :=
  fun n x a =>
    match a with
    | avar_b i => If n <= i then avar_f x else avar_b i
    | avar_f y => avar_f y
    end.

Inductive varkind: Set :=
| v_loc: varkind
| v_ref: varkind
| v_par: varkind
| v_self: varkind
| v_let: varkind
| v_recv: varkind
.
