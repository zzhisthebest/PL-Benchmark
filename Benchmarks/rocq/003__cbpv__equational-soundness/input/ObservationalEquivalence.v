Set Implicit Arguments.

Require Import Logic List Classes.Morphisms.

Import List Notations.

Require Export CBPV.ProgramContexts.

Record CBPVc {n: nat} (Gamma: ctx n) (B: comptype) :=
  mkCBPVc { CBPVc_c :> comp n; CBPVc_H :> Gamma ⊢ CBPVc_c : B }.

Definition comp_obseq {n: nat} {B: comptype} {Gamma: ctx n} (H1 H2: CBPVc Gamma B) :=
  forall (G: groundtype) (C: cctx false 0 n),
    null [[Gamma]] ⊢ C : F G; B -> forall v, (fillc C H1 >* ret v) <-> (fillc C H2 >* ret v).

Notation "C1 ≃ C2" := (comp_obseq C1 C2) (at level 50).
