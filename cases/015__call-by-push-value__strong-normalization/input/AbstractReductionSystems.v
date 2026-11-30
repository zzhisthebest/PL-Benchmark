Set Implicit Arguments.

Require Import Morphisms FinFun Base.

Notation "R <<= S" := (forall x y, R x y -> S x y) (at level 70).

Notation "R === S" := (R <<= S /\ S <<= R) (at level 70).

Section StrongNormalisation.

Variables (X A: Type).

Variables (R: X -> X -> Prop) (S: A -> A -> Prop).

Inductive SN {X} (R: X -> X -> Prop) : X -> Prop :=
  | SNC x : (forall y, R x y -> SN R y) -> SN R x.

End StrongNormalisation.
