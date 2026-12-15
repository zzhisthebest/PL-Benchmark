Set Implicit Arguments.

Require Import LibExtra DotTactics AbstractSyntax.

Require Import Context Equivalence Indep GeneralTyping.

Unset Auto Template Polymorphism.
Inductive TypedElement (AC AT A: Type): Type := typed_elem (G: AC) (T: AT) (a: A).
Set Auto Template Polymorphism.

Notation "'〈' G '⊢' a '∶' T '〉'" :=
  (typed_elem G T a) (at level 41, G at level 32).

Definition Transform (AC AT A: Type) := (TypedElement AC AT A) -> (TypedElement AC AT A) -> Prop.

Definition transform (AC AT A: Type) (Tr: Transform AC AT A) a b := Tr a b.

Notation " TEa '∼' trf '∼>' TEb " :=
  (transform trf TEa TEb) (at level 42).

Definition trf_union TC T A (trf1 trf2: Transform TC T A): Transform TC T A :=
    fun TEa TEb =>
      TEa ∼trf1∼> TEb \/
      TEa ∼trf2∼> TEb.

Inductive trf_iterate TC T A (Cond: _ -> Prop) (trf: Transform TC T A): Transform TC T A :=
| trf_iterate_0 TEa:
  Cond TEa ->
  TEa ∼(trf_iterate Cond trf)∼> TEa
| trf_iterate_S TEa TEb TEc:
  TEa ∼(trf_iterate Cond trf)∼> TEb ->
  TEb ∼trf∼> TEc ->
  TEa ∼(trf_iterate Cond trf)∼> TEc.

Notation " TEa '∼' Cond '∼∼' trf '∼>' TEb " :=
  ((Cond TEa TEb) -> (transform trf TEa TEb)) (at level 42, no associativity).
