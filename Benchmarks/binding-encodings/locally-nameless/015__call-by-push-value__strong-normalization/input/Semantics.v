Set Implicit Arguments.

Require Import Logic List Classes.Morphisms.

Import List Notations.

Require Export CBPV.Terms CBPV.Base CBPV.AbstractReductionSystems.

Import CommaNotation.

Reserved Notation "A '≽' B" (at level 80).

Reserved Notation "A '⇝' B" (at level 80).

Inductive pstep {n: Set}: comp n -> comp n -> Prop :=
| pstepForce (c: comp n):
    <{c}>! ≽ c
| pstepApp (c: comp (option n)) (c': comp n) v:
    c[v..] = c' -> (lambda c) v ≽ c'
| pstepProj (b: bool) (c c1 c2: comp n) :
    (c = if b then c1 else c2) -> proj b (tuple c1 c2) ≽ c
| pstepLetin (c: comp (option n)) c' v:
    c[v..] = c' -> $ <- (ret v); c ≽ c'
| pstepCaseS v (b: bool) c (c1 c2: comp (option n)):
    (if b then c1 else c2)[v..] = c -> caseS (inj b v) c1 c2 ≽ c
| pstepCaseP v1 v2 (c: comp (option (option n))) c':
    c[v2,v1..] = c' -> caseP (pair v1 v2) c ≽ c'
where "A '≽' B" := (pstep A B).

Reserved Notation "A ▷ B" (at level 80).
