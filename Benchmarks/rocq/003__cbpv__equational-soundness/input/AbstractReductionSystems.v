Set Implicit Arguments.

Require Import Morphisms FinFun Base.

Notation "R <<= S" := (forall x y, R x y -> S x y) (at level 70).

Notation "R === S" := (R <<= S /\ S <<= R) (at level 70).

Section ClosureRelations.

Variables (X: Type) (R: X -> X -> Prop).

Implicit Types x y z : X.

Inductive star : X -> X -> Prop :=
  | starRefl x     : star x x
  | starStep x x' y : R x x' -> star x' y -> star x y.

Inductive sym: X -> X -> Prop :=
  | symId x y: R x y -> sym x y
  | symInv x y: R y x -> sym x y.

End ClosureRelations.

Definition equiv X (R: X -> X -> Prop) := star (sym R).
