Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Language.

Definition relation (X:Type) := X -> X -> Prop.

Section Star.

Variable A : Type.

Variable R : relation A.

Hypothesis R_functional:
  forall a b c, R a b -> R a c -> b = c.

End Star.
