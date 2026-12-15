Set Implicit Arguments.

Section SEQUENCES.

Variable A: Type.

Variable R: A -> A -> Prop.

Inductive star: A -> A -> Prop :=
  | star_refl: forall a,
      star a a
  | star_step: forall a b c,
      R a b -> star b c -> star a c.

CoInductive infseq: A -> Prop :=
  | infseq_step: forall a b,
      R a b -> infseq b -> infseq a.

End SEQUENCES.
