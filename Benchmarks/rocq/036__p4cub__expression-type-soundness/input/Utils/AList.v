Require Import Coq.Classes.EquivDec.

Require Import Coq.Lists.List.

Require Import Coq.Sorting.Permutation.

Require Import Stdlib.Init.Sumbool.

Require Coq.ssr.ssrbool.

Require Coq.Strings.String.

Require Import Coq.Classes.Morphisms.

Import ListNotations.

Definition AList
    (K V: Type)
    (R: Relation_Definitions.relation K)
    `{Equivalence K R} :=
  list (K * V)
.

Definition StringAList V := AList String.string V eq.
