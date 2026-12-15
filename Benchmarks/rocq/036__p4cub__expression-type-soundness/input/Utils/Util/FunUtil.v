Require Export Poulet4.Monads.Option Coq.Classes.EquivDec.

Require Import Basics.

Infix "∘" := compose (at level 40, left associativity).

Infix "$" := apply (at level 41, right associativity).

Section OptionEffect.
Polymorphic Universes a b c.

Polymorphic Context {A : Type@{a}} {B : Type@{b}} {C : Type@{a}}.

Polymorphic Variable default : C.

Polymorphic Variable f : A -> B * C.

Polymorphic Variable R : A -> B -> C -> Prop.

End OptionEffect.

Section Forall_Sum.
Polymorphic Universes a b.

Polymorphic Context {A : Type@{a}} {B : Type@{b}}.

Polymorphic Variables (P : A -> Prop) (Q : B -> Prop).

End Forall_Sum.

Reserved Infix "`^" (at level 10, left associativity).
