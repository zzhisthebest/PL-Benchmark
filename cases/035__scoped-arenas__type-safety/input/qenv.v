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

Import QualNotations.

Local Open Scope qualifiers.

Definition env := fun (p : Type) => list p.

Definition tenv := env (binding * bool * ty * qual).

Definition senvs := env (ty * qual).

Definition senv := env (senvs).

Class qenv {p : Type} : Type := {

  qenv_q : p -> qual;

  qenv_qn : qual -> nats;
  qenv_Qn : Qual -> Nats;
}.

#[export] Instance tenv_qenv : @qenv (binding * bool * ty * qual) := {
  qenv_q := snd; qenv_qn := qfvs; qenv_Qn := qfvs;
}.

Definition wf_senvs (L : nat) (c : senvs) : Prop :=
  forall x T q, indexr x c = Some (T, q) -> ♦∉ q /\ closed_ty 0 0 L T /\ closed_Qual 0 0 L q↑
.

Definition wf_senvc (L : nat) (c : senvs) : Prop := ‖ c ‖ > 0 /\ wf_senvs L c.

Definition wf_senv (Σ : senv) : Prop := forall l c,
  indexr l Σ = Some c -> wf_senvc (‖Σ‖) c
.
