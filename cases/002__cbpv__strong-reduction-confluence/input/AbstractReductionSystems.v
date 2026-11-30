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

End ClosureRelations.

Section Confluence.

Variable X: Type.

Implicit Types (x y z : X) (R S : X -> X -> Prop).

Definition joinable R x y := exists2 z, R x z & R y z.

Definition diamond R := forall x y z, R x y -> R x z -> joinable R y z.

Definition confluent R := diamond (star R).

End Confluence.
