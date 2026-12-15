Set Implicit Arguments.

Require Import Logic List Classes.Morphisms.

Import List Notations.

Require Export CBPV.Terms CBPV.Base CBPV.AbstractReductionSystems.

Import CommaNotation.

Reserved Notation "A '≽' B" (at level 80).

Reserved Notation "A '⇝' B" (at level 80).

Inductive pstep {n: nat}: comp n -> comp n -> Prop :=
| pstepForce (c: comp n):
    <{c}>! ≽ c
| pstepApp (c: one_body n) (c': comp n) v:
    run1 c n (same_env n) v = c' -> (lambda c) v ≽ c'
| pstepProj (b: bool) (c c1 c2: comp n) :
    (c = if b then c1 else c2) -> proj b (tuple c1 c2) ≽ c
| pstepLetin (c: one_body n) c' v:
    run1 c n (same_env n) v = c' -> $ <- (ret v); c ≽ c'
| pstepCaseS v (b: bool) c (c1 c2: one_body n):
    run1 (if b then c1 else c2) n (same_env n) v = c -> caseS (inj b v) c1 c2 ≽ c
| pstepCaseP v1 v2 (c: two_body n) c':
    run2 c n (same_env n) v1 v2 = c' -> caseP (pair v1 v2) c ≽ c'
where "A '≽' B" := (pstep A B).

Reserved Notation "A ▷ B" (at level 80).
