Require Import Program.Equality.

Require Import Metalib.Metatheory.

Require Import Language Infra.

Theorem gen_step_unique: forall e m A G,
  has_type G e m A -> forall v e1 e2,
  has_type top v inf G ->
  step v e e1 ->
  step v e e2 ->
  e1 = e2.
