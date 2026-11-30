Set Implicit Arguments.

Require Import LibExtra SyntaxClasses.

Inductive avar : Set :=
  | avar_b : nat -> avar
  | avar_f : var -> avar.

Notation avars := (list avar).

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

Inductive vars_of_avars : list var -> list avar -> Prop :=
| vars_of_avars_nil : vars_of_avars nil nil
| vars_of_avars_cons : forall x vs avs,
    vars_of_avars vs avs ->
    vars_of_avars (cons x vs) (cons (avar_f x) avs).
