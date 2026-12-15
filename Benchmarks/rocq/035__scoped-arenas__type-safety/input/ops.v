Require Export Arith.EqNat.

Require Export PeanoNat.

Require Import Coq.Arith.Arith.

Require Import Coq.Bool.Bool.

Require Import Coq.Program.Equality.

Require Import Coq.Lists.List.

Require Import Psatz.

Require Import ZArith.

Require Import Coq.Arith.Compare_dec.

Import ListNotations.

Require Import vars.

Require Import env.

Require Import nats.

Require Import qualifiers.

Require Import lang.

Require Import qenv.

Import QualNotations.

Local Open Scope qualifiers.

Import OpeningNotations.

Local Open Scope opening.

Module SplicingNotations.

Declare Scope splicing.

End SplicingNotations.

Import SplicingNotations.

Local Open Scope splicing.

Module SubstitutionNotations.

Declare Scope substitutions.

End SubstitutionNotations.

Import SubstitutionNotations.

Local Open Scope substitutions.

Fixpoint q_trans_one {p : Type} `{qenv p} (E : env p) (q : qual) :=
  match E with
  | a :: E' => if (qenv_qn q (length E'))
      then qor (q_trans_one E' q) (qenv_q a)
      else (q_trans_one E' q)
  | [] => q
  end.

Fixpoint q_trans'' {p : Type} `{qenv p} (E : env p) (q : qual) (fuel : nat) {struct fuel} :=
  match fuel with
  | 0 => q
  | S fuel' => q_trans'' E (q_trans_one E q) fuel'
  end.

Definition q_trans_tenv (Γ : tenv) (q : qual) := q_trans'' Γ q (‖Γ‖).

Definition extends_2D (Σ' Σ : senv) := forall l c, indexr l Σ = Some c -> exists c', indexr l Σ' = Some c' /\ c' ⊇ c.

Notation "x ⊇₂ y" := (extends_2D x y) (at level 75).
