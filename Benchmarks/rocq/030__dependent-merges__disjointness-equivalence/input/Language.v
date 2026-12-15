Require Import Program.Equality.

Require Import Lia.

Inductive typ :=
  | int : typ
  | top : typ
  | and : typ -> typ -> typ
  | rcd : nat -> typ -> typ
  | arr : typ -> typ -> typ.

Inductive sub : typ -> typ -> Prop :=
  | sint  : sub int int
  | stop  : forall A, sub A top
  | sand  : forall A B C, sub A B -> sub A C -> sub A (and B C)
  | sandl : forall A B C, sub A C -> sub (and A B) C
  | sandr : forall A B C, sub B C -> sub (and A B) C
  | srcd  : forall x A B, sub A B -> sub (rcd x A) (rcd x B)
  | sarr  : forall A B C D, sub C A -> sub B D -> sub (arr A B) (arr C D).

Inductive gord : typ -> Prop :=
  | GO_int :
      gord int
  | GO_arrow : forall A B,
      gord B ->
      gord (arr A B)
  | GO_rcd : forall x B,
      gord B ->
      gord (rcd x B).

Definition cost_spec A B := exists C, gord C /\ sub A C /\ sub B C.

Definition disjoint A B := ~ (cost_spec A B).
