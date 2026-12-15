Require Import Coq.Lists.List.

Require Import Psatz.

Require Import Coq.Arith.Compare_dec.

Require Import Coq.Arith.Peano_dec.

Require Import Coq.Arith.PeanoNat.

Require Import Coq.Bool.Bool.

Require Import FunctionalExtensionality.

Require Import Coq.Logic.PropExtensionality.

Import ListNotations.

Require Import env.

Definition nats := nat -> bool.

Definition n_empty: nats := fun x => false.

Definition n_one (x:nat): nats := fun x' => x' =? x.

Definition n_and q1 q2 (x:nat) := (q1 x) && q2 x.

Definition n_or q1 q2 (x:nat) := (q1 x) || q2 x.

Definition n_diff q1 q2 (x: nat) := (q1 x) && (negb (q2 x)).

Definition n_dom {X} (H: list X) := fun x' =>  x' <? (length H).

Definition n_dom' {X} (H: list (option X)) := fun x' => (x' <? length H) &&
  match indexr x' H with | Some (Some _) => true | _ => false end.

Definition Nats := nat -> Prop.

Definition N_sub (p1 p2: Nats): Prop := forall x:nat, p1 x -> p2 x.

Definition N_lift (b: nats): Nats := fun x => b x = true.

Definition closed_Nats m (p: nat -> Prop) := (forall x, p x -> x < m).
