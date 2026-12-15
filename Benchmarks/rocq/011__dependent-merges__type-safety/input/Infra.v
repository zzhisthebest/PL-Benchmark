Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Lia.

Require Import Language.

Definition relation (X:Type) := X -> X -> Prop.

Section Star.

Variable A : Type.

Variable R : relation A.

Inductive star: relation A:=
  | star_refl: forall a,
      star a a
  | star_step: forall a b c,
      R a b -> star b c -> star a c.

End Star.
