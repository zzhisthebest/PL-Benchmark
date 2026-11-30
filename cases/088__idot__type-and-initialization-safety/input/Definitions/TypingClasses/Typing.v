Set Implicit Arguments.

Require Import LibExtra AbstractSyntax.

Class DecTyping (A : Set) := dec_typing : ctx -> A -> dec -> Prop.

Notation "Gamma ⊢ d '∶d' D" := (dec_typing Gamma d D) (at level 40, d at level 59).

Class Typing (A : Set) := typing : ctx -> A -> typ -> Prop.

Notation "Gamma ⊢ t '∶' T" := (typing Gamma t T) (at level 40, t at level 59).

Class Typings (A : Set) := typings : ctx -> A -> typs -> Prop.

Notation "Gamma ⊢ t '::' Ts" := (typings Gamma t Ts) (at level 40, t at level 59).

Class Subtyping := subtyping : ctx -> typ -> typ -> Prop.

Notation "Gamma ⊢ T '<:' U" := (subtyping Gamma T U) (at level 40, T at level 59).

Inductive ty_defs {A : Set} `{LabelOf A} `{DecTyping A} : Typing (list A) :=

| ty_defs_one : forall Gamma d D,
    Gamma ⊢ d ∶d D ->
    Gamma ⊢ cons d nil ∶ typ_rcd D

| ty_defs_cons : forall Gamma ds d T D,
    Gamma ⊢ ds ∶ T ->
    Gamma ⊢ d ∶d D ->
    labels_hasnt ds (label_of d) ->
    Gamma ⊢ cons d ds ∶ typ_and T (typ_rcd D).

Existing Instance ty_defs | 1.
