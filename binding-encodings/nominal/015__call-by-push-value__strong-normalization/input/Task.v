From CBPV Require Import SyntacticTyping AbstractReductionSystems StrongReduction.
From Stdlib Require Import List.

(* In the source, fin n restricts the entire program and its successors
   to the n external slots. Here they are the distinct names in Gamma. *)
Definition scoped_step {s:list atom} (P Q:computation_in s) :=
  sstep (proj1_sig P) (proj1_sig Q).

Theorem strong_normalisation_cbpv (Gamma:ctx)
 (P:computation_in (map fst (entries Gamma))) B :
  computation_typing (entries Gamma) (proj1_sig P) B -> SN scoped_step P.
