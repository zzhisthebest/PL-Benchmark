Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Coq.Relations.Relation_Operators.

Require Export LibTactics.

Require Export progress.

Notation "e1 '==>*' e2" := (clos_refl_trans exp Reduction e1 e2) (at level 40).

Notation "e1 '==>+' e2" := (clos_trans exp Reduction e1 e2) (at level 40).
