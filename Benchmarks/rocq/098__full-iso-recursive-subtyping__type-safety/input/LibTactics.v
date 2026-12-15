Set Implicit Arguments.

Require Import Coq.Lists.List.

Declare Scope ltac_scope.

Open Scope ltac_scope.

Require Coq.Numbers.BinNums Coq.ZArith.BinInt.

Notation "'nosimpl' t" := (match tt with tt => t end)
(at level 10).

Require Import Coq.Logic.ProofIrrelevance.

Require Import Coq.Program.Equality.

Require Import Coq.Arith.Compare_dec.

Require Import Coq.micromega.Lia.

Module LibTacticsCompatibility.

End LibTacticsCompatibility.

Open Scope nat_scope.
