Require Import Rules.

Set Implicit Arguments.

Require Import Metalib.Metatheory.

Require Import Program.Equality.

Require Export Coq.micromega.Lia.

Theorem decidability : forall A B E,
{sub E A B} + {~ sub E A B}.
